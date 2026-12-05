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

public import PaperLib.NumberTheory.SchlesingerZudilin.StuffleHomomorphism
public import Papers.arxiv_2409_16966.CaseStrictBijections

/-!
# Combinatorial Interpretation of the Schlesinger–Zudilin Stuffle Product (Main Theorem)

This module proves the Case `=` minimal-block peeling bijection, establishes the main theorem
$m_{W_1, W_2; \widehat{p}} = m_{W_1, W_2; W}$ (Theorem 1.9) together with its marked-partition
independence corollary by minimal-block peeling induction on $\mathrm{depth}(W)$, and records the
resulting links to Schlesinger–Zudilin $q$MZVs and Bachmann's stuffle–duality and positive-span
conjectures (Remark 3.4), in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_16966.partitionStuffleMult_eq_stuffleMult`,
  `Papers.arxiv_2409_16966.partitionStuffleMult_eq_of_mpType_eq`:
  Theorem 1.9 proving $m_{W_1, W_2; \widehat{p}} = m_{W_1, W_2; W}$ for all
  $\widehat{p} \in \mathcal{MP}_W$ and independence of the representative $\widehat{p}$.
- `Papers.arxiv_2409_16966.admissibleWordAlg_mul_eq_sum_partitionStuffleMult`,
  `Papers.arxiv_2409_16966.szZetaAlgHom_mul_eq_sum_partitionStuffleMult`,
  `Papers.arxiv_2409_16966.bachmannStuffleDuality_combinatorial_generators`,
  `Papers.arxiv_2409_16966.isPositiveSZWord_mpType_iff`:
  Section 1 and Remark 3.4 consequences linking Theorem 1.9 to `szZetaAlgHom`, conjugation duality,
  and Bachmann's conjectures.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`):
- Section 1: Theorem 1.9 (`\label{thm:mainMP}`, `partitionStuffleMult_eq_stuffleMult`,
  `partitionStuffleMult_eq_of_mpType_eq`)
- Section 3: Case $\mathrm{sm}(\widehat{p}_1) = \mathrm{sm}(\widehat{p}_2)$
  (`\eqref{eq:MPproof3}`), full inductive proof of Theorem 1.9, and Remark 3.4 conjecture
  connections

## Formalization Notes

None in the statement of Theorem 1.9 or its recursion steps
`\eqref{eq:MPproof1}`–`\eqref{eq:MPproof3}`; see `Examples.lean` and `README.md#formalization-notes`
for the numerical
discrepancy in Example 1.10 and the minor $-\varepsilon$ typographical omission in the summary
display on line 1033.
-/

public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Section 3: Equal Minimal-Part Case (`sm(p₁) = sm(p₂)`) and Theorem 1.9 -/

private lemma card_preimage_eq_zero (w₁ w₂ : SZWord) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition) (hp_type : mpType p = w)
    (hj_ne : admissibleLastPos w₁ + admissibleLastPos w₂ ≠ admissibleLastPos w) :
    ((finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
        fun q ↦ smPart q.1 = smPart q.2).card =
      Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
        intBinom (admissibleTrailingZeros w₁)
          ((admissibleTrailingZeros w₂ : ℤ) -
            ((admissibleTrailingZeros w : ℤ) - (admissibleTrailingZeros w₁ : ℤ))) *
        partitionStuffleMult (admissibleInit w₁) (admissibleInit w₂) (dropMinBlock p) *
        kroneckerDelta (admissibleLastPos w₁ + admissibleLastPos w₂ = admissibleLastPos w) := by
  have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
  rw [kroneckerDelta_of_false hj_ne, mul_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p₁, p₂⟩ hp_mem heq
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage] at hp_mem
  rcases hp_mem with ⟨hp₁_t, hp₂_t, hphi⟩
  have hp₁_ne : p₁ ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hp₁_t, h0, mpType_empty])
  have hp₂_ne : p₂ ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hp₂_t, h0, mpType_empty])
  have hne₁_b := mt toHorizontalBlocks_eq_nil_iff.mp hp₁_ne
  have hne₂_b := mt toHorizontalBlocks_eq_nil_iff.mp hp₂_ne
  have hne_b := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
  let b₁ := (toHorizontalBlocks p₁).getLast hne₁_b
  let b₂ := (toHorizontalBlocks p₂).getLast hne₂_b
  have happ₁ : (toHorizontalBlocks p₁).dropLast ++ [b₁] = toHorizontalBlocks p₁ :=
    List.dropLast_append_getLast hne₁_b
  have happ₂ : (toHorizontalBlocks p₂).dropLast ++ [b₂] = toHorizontalBlocks p₂ :=
    List.dropLast_append_getLast hne₂_b
  have hgt₁ : ∀ b ∈ (toHorizontalBlocks p₁).dropLast, b₁.len < b.len := fun b hb ↦ by
    rw [lastBlock_len_eq_smPart hp₁_ne]; exact blocks_mem_gt_smPart hb
  have hgt₂ : ∀ b ∈ (toHorizontalBlocks p₂).dropLast, b₂.len < b.len := fun b hb ↦ by
    rw [lastBlock_len_eq_smPart hp₂_ne]; exact blocks_mem_gt_smPart hb
  have hlen₁₂ : b₁.len = b₂.len := by
    rw [lastBlock_len_eq_smPart hp₁_ne, lastBlock_len_eq_smPart hp₂_ne, heq]
  have hbl_eq : toHorizontalBlocks p =
      mergeHorizontalBlocks (toHorizontalBlocks p₁).dropLast (toHorizontalBlocks p₂).dropLast ++
        [glueEqualWidthBlocks b₁ b₂] := by
    rw [← hphi, toHorizontalBlocks_phi]
    conv_lhs => rw [← happ₁, ← happ₂]
    exact mergeHorizontalBlocks_append_singleton_both _ _ b₁ b₂ hgt₁ hgt₂ hlen₁₂
  have hlast_eq : (toHorizontalBlocks p).getLast hne_b = glueEqualWidthBlocks b₁ b₂ := by
    have hgl : (toHorizontalBlocks p).getLast? = some (glueEqualWidthBlocks b₁ b₂) := by
      rw [hbl_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    rw [List.getLast?_eq_some_getLast hne_b] at hgl
    exact Option.some.inj hgl
  have hj_contra : admissibleLastPos w₁ + admissibleLastPos w₂ = admissibleLastPos w := by
    have h1 := minBlock_rowMarks_card_of_mpType hp₁_ne
    have h2 := minBlock_rowMarks_card_of_mpType hp₂_ne
    have h3 := minBlock_rowMarks_card_of_mpType hp_ne
    rw [hp₁_t] at h1; rw [hp₂_t] at h2; rw [hp_type] at h3
    rw [← h1, ← h2, ← h3, hlast_eq, glueEqualWidthBlocks_rowMarks, Finset.card_union_of_disjoint,
      card_shiftFinset]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases mem_shiftFinset.mp hr₂ with ⟨_, _, rfl⟩
    exact absurd (b₁.rowMarks_lt _ hr₁) (by omega)
  exact hj_ne hj_contra

private lemma preimage_eq_fwd_mem (w₁ w₂ : SZWord) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    (p : MarkedPartition)
    (q : MarkedPartition × MarkedPartition)
    (hq : q ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      fun q ↦ smPart q.1 = smPart q.2) :
    let C_rem := (minColMarks p).erase (smPart p - 1)
    q.1 ≠ ∅ ∧ q.2 ≠ ∅ ∧ smPart q.1 = smPart q.2 ∧ phi q.1 q.2 = p ∧
    smPart q.1 = smPart p ∧
    (minColMarks q.1).erase (smPart p - 1) ∈ C_rem.powersetCard (admissibleTrailingZeros w₁) ∧
    (minColMarks q.2).erase (smPart p - 1) ∈ C_rem.powersetCard (admissibleTrailingZeros w₂) ∧
    (minColMarks q.1).erase (smPart p - 1) ∪ (minColMarks q.2).erase (smPart p - 1) = C_rem := by
  intro C_rem
  rcases Finset.mem_filter.mp hq with ⟨hq_mem, heq⟩
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage] at hq_mem
  rcases hq_mem with ⟨hp₁_t, hp₂_t, hphi⟩
  have hp₁_ne : q.1 ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hp₁_t, h0, mpType_empty])
  have hp₂_ne : q.2 ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hp₂_t, h0, mpType_empty])
  have hsm_eq : smPart q.1 = smPart p := by
    rw [← hphi, smPart_phi_eq_min hp₁_ne hp₂_ne, heq, min_self]
  have hmc_eq : minColMarks p = minColMarks q.1 ∪ minColMarks q.2 := by
    rw [← hphi, minColMarks_def, smPart_phi_eq_min hp₁_ne hp₂_ne, heq, min_self,
      colMarks_phi, minColMarks_def, minColMarks_def, ← heq, hsm_eq]
    ext c; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hmc₁_sub : minColMarks q.1 ⊆ minColMarks p := fun c hc ↦ by
    rw [hmc_eq]; exact Finset.mem_union_left _ hc
  have hmc₂_sub : minColMarks q.2 ⊆ minColMarks p := fun c hc ↦ by
    rw [hmc_eq]; exact Finset.mem_union_right _ hc
  have hsm1_in : smPart p - 1 ∈ minColMarks q.1 := by
    rw [← hsm_eq]; exact sm_sub_one_mem_minColMarks hp₁_ne
  have hsm2_in : smPart p - 1 ∈ minColMarks q.2 := by
    rw [← hsm_eq, heq]; exact sm_sub_one_mem_minColMarks hp₂_ne
  have hA_in : (minColMarks q.1).erase (smPart p - 1) ∈
      C_rem.powersetCard (admissibleTrailingZeros w₁) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ hmc₁_sub, ?_⟩
    rw [Finset.card_erase_of_mem hsm1_in, minColMarks_card_of_mpType hp₁_ne, hp₁_t]; rfl
  have hB_in : (minColMarks q.2).erase (smPart p - 1) ∈
      C_rem.powersetCard (admissibleTrailingZeros w₂) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ hmc₂_sub, ?_⟩
    rw [Finset.card_erase_of_mem hsm2_in, minColMarks_card_of_mpType hp₂_ne, hp₂_t]; rfl
  have hU : (minColMarks q.1).erase (smPart p - 1) ∪
      (minColMarks q.2).erase (smPart p - 1) = C_rem := by
    rw [← Finset.erase_union_distrib, ← hmc_eq]
  exact ⟨hp₁_ne, hp₂_ne, heq, hphi, hsm_eq, hA_in, hB_in, hU⟩

private lemma preimage_eq_bwd_mem (w₁ w₂ : SZWord) (hw₁ : IsAdmissibleSZWord w₁)
    (hw₂ : IsAdmissibleSZWord w₂) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition) (hp_type : mpType p = w)
    (b₁_0 b₂_0 : HorizontalBlock)
    (hb₁_len : b₁_0.len = smPart p) (hb₂_len : b₂_0.len = smPart p)
    (hb₁_card : b₁_0.rowMarks.card = admissibleLastPos w₁)
    (hb₂_card : b₂_0.rowMarks.card = admissibleLastPos w₂)
    (hglue : glueEqualWidthBlocks b₁_0 b₂_0 =
      (toHorizontalBlocks p).getLast (mt toHorizontalBlocks_eq_nil_iff.mp
        (fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty]))))
    (A B : Finset ℕ) (q₁ q₂ : MarkedPartition)
    (hA_sc : A ∈ ((minColMarks p).erase (smPart p - 1)).powersetCard (admissibleTrailingZeros w₁))
    (hB_sc : B ∈ ((minColMarks p).erase (smPart p - 1)).powersetCard (admissibleTrailingZeros w₂))
    (hU : A ∪ B = (minColMarks p).erase (smPart p - 1))
    (hq_pre : q₁ ∈ markedPartitionsOfType (admissibleInit w₁) ∧
      q₂ ∈ markedPartitionsOfType (admissibleInit w₂) ∧
      phi q₁ q₂ = dropMinBlock p) :
    have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
    have hgt₁ : ∀ b ∈ toHorizontalBlocks q₁, smPart p < b.len := fun b hb ↦ by
      have hbl : toHorizontalBlocks (dropMinBlock p) =
          mergeHorizontalBlocks (toHorizontalBlocks q₁) (toHorizontalBlocks q₂) := by
        rw [← hq_pre.2.2, toHorizontalBlocks_phi]
      obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_left
        (toHorizontalBlocks q₁) (toHorizontalBlocks q₂) hb
      rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
      rw [← hlen]; exact blocks_mem_gt_smPart hb'
    have hgt₂ : ∀ b ∈ toHorizontalBlocks q₂, smPart p < b.len := fun b hb ↦ by
      have hbl : toHorizontalBlocks (dropMinBlock p) =
          mergeHorizontalBlocks (toHorizontalBlocks q₁) (toHorizontalBlocks q₂) := by
        rw [← hq_pre.2.2, toHorizontalBlocks_phi]
      obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_right
        (toHorizontalBlocks q₁) (toHorizontalBlocks q₂) hb
      rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
      rw [← hlen]; exact blocks_mem_gt_smPart hb'
    have hA_lt : ∀ c ∈ insert (smPart p - 1) A, c < smPart p := fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hcA
      · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
      · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
          ((Finset.mem_powersetCard.mp hA_sc).1 hcA))
    have hB_lt : ∀ c ∈ insert (smPart p - 1) B, c < smPart p := fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hcB
      · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
      · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
          ((Finset.mem_powersetCard.mp hB_sc).1 hcB))
    let p₁ := appendBlockToMP q₁ b₁_0 hb₁_len hgt₁
      (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
    let p₂ := appendBlockToMP q₂ b₂_0 hb₂_len hgt₂
      (insert (smPart p - 1) B) hB_lt (Finset.mem_insert_self _ _)
    (p₁, p₂) ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      (fun q ↦ smPart q.1 = smPart q.2) ∧
    (minColMarks p₁).erase (smPart p - 1) = A ∧
    (minColMarks p₂).erase (smPart p - 1) = B ∧
    dropMinBlock p₁ = q₁ ∧
    dropMinBlock p₂ = q₂ := by
  intro hp_ne hgt₁ hgt₂ hA_lt hB_lt p₁ p₂
  have hq₁_col : ∀ c ∈ q₁.colMarks, smPart p ≤ c := fun c hc ↦ by
    have hmem_p : c ∈ (dropMinBlock p).colMarks := by
      rw [← hq_pre.2.2, colMarks_phi]; exact Finset.mem_union_left _ hc
    rw [colMarks_dropMinBlock] at hmem_p
    exact (Finset.mem_filter.mp hmem_p).2
  have hq₂_col : ∀ c ∈ q₂.colMarks, smPart p ≤ c := fun c hc ↦ by
    have hmem_p : c ∈ (dropMinBlock p).colMarks := by
      rw [← hq_pre.2.2, colMarks_phi]; exact Finset.mem_union_right _ hc
    rw [colMarks_dropMinBlock] at hmem_p
    exact (Finset.mem_filter.mp hmem_p).2
  have hspec1 := appendBlockToMP_spec q₁ b₁_0 hb₁_len hgt₁ hq₁_col
    (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
  have hspec2 := appendBlockToMP_spec q₂ b₂_0 hb₂_len hgt₂ hq₂_col
    (insert (smPart p - 1) B) hB_lt (Finset.mem_insert_self _ _)
  have hA_card := Finset.mem_powersetCard.mp hA_sc
  have hB_card := Finset.mem_powersetCard.mp hB_sc
  have hneq_sm : smPart p - 1 ∉ (minColMarks p).erase (smPart p - 1) := Finset.notMem_erase _ _
  have hw₁_eq : mpType p₁ = w₁ := by
    have hmt := mpType_appendBlockToMP q₁ b₁_0 hb₁_len hgt₁ hq₁_col
      (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
    rw [mem_markedPartitionsOfType.mp hq_pre.1, hb₁_card,
      Finset.card_insert_of_notMem (fun h ↦ hneq_sm (hA_card.1 h)), hA_card.2,
      Nat.add_sub_cancel] at hmt
    exact hmt.trans (eq_szSnoc_admissibleInit hw₁ hne₁).symm
  have hw₂_eq : mpType p₂ = w₂ := by
    have hmt := mpType_appendBlockToMP q₂ b₂_0 hb₂_len hgt₂ hq₂_col
      (insert (smPart p - 1) B) hB_lt (Finset.mem_insert_self _ _)
    rw [mem_markedPartitionsOfType.mp hq_pre.2.1, hb₂_card,
      Finset.card_insert_of_notMem (fun h ↦ hneq_sm (hB_card.1 h)), hB_card.2,
      Nat.add_sub_cancel] at hmt
    exact hmt.trans (eq_szSnoc_admissibleInit hw₂ hne₂).symm
  have hphi_eq : phi p₁ p₂ = p := by
    have hne_p := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
    have hp_rec := phi_dropMinBlock_minBlock p
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (phi p₁ p₂) = toHorizontalBlocks p
      rw [toHorizontalBlocks_phi, hspec1.1, hspec2.1,
        mergeHorizontalBlocks_append_singleton_both _ _ b₁_0 b₂_0
          (fun b hb ↦ by rw [hb₁_len]; exact hgt₁ b hb)
          (fun b hb ↦ by rw [hb₂_len]; exact hgt₂ b hb)
          (hb₁_len.trans hb₂_len.symm),
        hglue, ← toHorizontalBlocks_phi, hq_pre.2.2, toHorizontalBlocks_dropMinBlock]
      exact List.dropLast_append_getLast hne_p
    · change (phi p₁ p₂).colMarks = p.colMarks
      rw [colMarks_phi, hspec1.2.1, hspec2.2.1]
      have hq_u : q₁.colMarks ∪ q₂.colMarks = (dropMinBlock p).colMarks := by
        rw [← colMarks_phi, hq_pre.2.2]
      have hC_u : insert (smPart p - 1) A ∪ insert (smPart p - 1) B = minColMarks p := by
        ext c; simp only [Finset.mem_union, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ((rfl | hcA) | (rfl | hcB))
          · exact sm_sub_one_mem_minColMarks hp_ne
          · exact Finset.mem_of_mem_erase (hA_card.1 hcA)
          · exact sm_sub_one_mem_minColMarks hp_ne
          · exact Finset.mem_of_mem_erase (hB_card.1 hcB)
        · intro hcp
          by_cases hceq : c = smPart p - 1
          · exact Or.inl (Or.inl hceq)
          · have hc_rem : c ∈ (minColMarks p).erase (smPart p - 1) :=
              Finset.mem_erase.mpr ⟨hceq, hcp⟩
            rw [← hU, Finset.mem_union] at hc_rem
            exact hc_rem.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inr h))
      calc (q₁.colMarks ∪ insert (smPart p - 1) A) ∪ (q₂.colMarks ∪ insert (smPart p - 1) B)
          = (q₁.colMarks ∪ q₂.colMarks) ∪ (insert (smPart p - 1) A ∪ insert (smPart p - 1) B) := by
            ext c; simp only [Finset.mem_union]; tauto
        _ = (dropMinBlock p).colMarks ∪ minColMarks p := by rw [hq_u, hC_u]
        _ = (phi (dropMinBlock p) (minBlock p)).colMarks := by
            rw [colMarks_phi, colMarks_minBlock]
        _ = p.colMarks := congrArg MarkedPartition.colMarks hp_rec
  have hA_eq : (minColMarks p₁).erase (smPart p - 1) = A := by
    rw [hspec1.2.2.2.2.2]
    exact Finset.erase_insert fun h ↦ hneq_sm (hA_card.1 h)
  have hB_eq : (minColMarks p₂).erase (smPart p - 1) = B := by
    rw [hspec2.2.2.2.2.2]
    exact Finset.erase_insert fun h ↦ hneq_sm (hB_card.1 h)
  exact ⟨Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hw₁_eq, hw₂_eq, hphi_eq⟩,
      hspec1.2.2.2.1.trans hspec2.2.2.2.1.symm⟩,
    hA_eq, hB_eq, hspec1.2.2.2.2.1, hspec2.2.2.2.2.1⟩

private lemma card_preimage_eq (w₁ w₂ : SZWord) (hw₁ : IsAdmissibleSZWord w₁)
    (hw₂ : IsAdmissibleSZWord w₂) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition)
    (hp_type : mpType p = w) :
    ((finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
        fun q ↦ smPart q.1 = smPart q.2).card =
      Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
        intBinom (admissibleTrailingZeros w₁)
          ((admissibleTrailingZeros w₂ : ℤ) -
            ((admissibleTrailingZeros w : ℤ) - (admissibleTrailingZeros w₁ : ℤ))) *
        partitionStuffleMult (admissibleInit w₁) (admissibleInit w₂) (dropMinBlock p) *
        kroneckerDelta (admissibleLastPos w₁ + admissibleLastPos w₂ = admissibleLastPos w) := by
  let S_eq := (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
    fun q ↦ smPart q.1 = smPart q.2
  have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
  let n₁ := admissibleTrailingZeros w₁
  let n₂ := admissibleTrailingZeros w₂
  let n₃ := admissibleTrailingZeros w
  let j₁ := admissibleLastPos w₁
  let j₂ := admissibleLastPos w₂
  let j₃ := admissibleLastPos w
  let w₁' := admissibleInit w₁
  let w₂' := admissibleInit w₂
  by_cases hj_eq : j₁ + j₂ = j₃
  · rw [kroneckerDelta_of_true hj_eq, mul_one]
    let C_rem := (minColMarks p).erase (smPart p - 1)
    have hC_card : C_rem.card = n₃ := by
      rw [Finset.card_erase_of_mem (sm_sub_one_mem_minColMarks hp_ne),
        minColMarks_card_of_mpType hp_ne, hp_type]
      omega
    let hne_p := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
    let b_p := (toHorizontalBlocks p).getLast hne_p
    have hb_p_len : b_p.len = smPart p := lastBlock_len_eq_smPart hp_ne
    have hb_p_card : b_p.rowMarks.card = j₁ + j₂ := by
      rw [hj_eq]
      change b_p.rowMarks.card = admissibleLastPos w
      rw [← hp_type]
      exact minBlock_rowMarks_card_of_mpType hp_ne
    have hj₁_pos : 0 < j₁ := admissibleLastPos_pos hw₁ hne₁
    have hj₂_pos : 0 < j₂ := admissibleLastPos_pos hw₂ hne₂
    have hex_glue := exists_glueEqualWidthBlocks_of_card hj₁_pos hj₂_pos hb_p_card
    let countSet :=
      (C_rem.powersetCard n₁ ×ˢ C_rem.powersetCard n₂).filter (fun AB ↦ AB.1 ∪ AB.2 = C_rem) ×ˢ
        (finite_partitionStufflePreimage w₁' w₂' (dropMinBlock p)).toFinset
    have hcard_rhs : countSet.card =
        Nat.choose n₃ n₁ * intBinom n₁ ((n₂ : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ))) *
          partitionStuffleMult w₁' w₂' (dropMinBlock p) := by
      rw [Finset.card_product, card_powersetCard_union_eq, hC_card, partitionStuffleMult_def]
    rw [← hcard_rhs]
    let b₁_0 := hex_glue.choose
    have hsp1 := hex_glue.choose_spec
    let b₂_0 := hsp1.choose
    have hb_spec := hsp1.choose_spec
    let fwdFun (q : MarkedPartition × MarkedPartition) (_ : q ∈ S_eq) :
        ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition)) :=
      (((minColMarks q.1).erase (smPart p - 1), (minColMarks q.2).erase (smPart p - 1)),
        (dropMinBlock q.1, dropMinBlock q.2))
    let bwdFun (y : (Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition))
        (hy : y ∈ countSet) : MarkedPartition × MarkedPartition :=
      have hy_prod := Finset.mem_product.mp hy
      have hy_AB := Finset.mem_filter.mp hy_prod.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hy_prod.2
      have hgt₁ : ∀ b ∈ toHorizontalBlocks y.2.1, smPart p < b.len := fun b hb ↦ by
        have hbl : toHorizontalBlocks (dropMinBlock p) =
            mergeHorizontalBlocks (toHorizontalBlocks y.2.1) (toHorizontalBlocks y.2.2) := by
          rw [← hq_pre.2.2, toHorizontalBlocks_phi]
        obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_left
          (toHorizontalBlocks y.2.1) (toHorizontalBlocks y.2.2) hb
        rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
        rw [← hlen]; exact blocks_mem_gt_smPart hb'
      have hgt₂ : ∀ b ∈ toHorizontalBlocks y.2.2, smPart p < b.len := fun b hb ↦ by
        have hbl : toHorizontalBlocks (dropMinBlock p) =
            mergeHorizontalBlocks (toHorizontalBlocks y.2.1) (toHorizontalBlocks y.2.2) := by
          rw [← hq_pre.2.2, toHorizontalBlocks_phi]
        obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_right
          (toHorizontalBlocks y.2.1) (toHorizontalBlocks y.2.2) hb
        rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
        rw [← hlen]; exact blocks_mem_gt_smPart hb'
      have hA_lt : ∀ c ∈ insert (smPart p - 1) y.1.1, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hcA
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
            ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hy_AB.1).1).1 hcA))
      have hB_lt : ∀ c ∈ insert (smPart p - 1) y.1.2, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hcB
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
            ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hy_AB.1).2).1 hcB))
      (appendBlockToMP y.2.1 b₁_0 (hb_spec.1.trans hb_p_len) hgt₁
          (insert (smPart p - 1) y.1.1) hA_lt (Finset.mem_insert_self _ _),
        appendBlockToMP y.2.2 b₂_0 (hb_spec.2.1.trans hb_p_len) hgt₂
          (insert (smPart p - 1) y.1.2) hB_lt (Finset.mem_insert_self _ _))
    refine Finset.card_bij' fwdFun bwdFun ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hp₁_ne, hp₂_ne, heq, hphi, _, hA_in, hB_in, hU⟩ :=
        preimage_eq_fwd_mem w₁ w₂ hne₁ hne₂ p q hq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        mem_partitionStufflePreimage]
      have hmem_pre := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hq).1
      refine ⟨⟨⟨hA_in, hB_in⟩, hU⟩, ?_, ?_, ?_⟩
      · rw [mpType_dropMinBlock hp₁_ne, hmem_pre.1]
      · rw [mpType_dropMinBlock hp₂_ne, hmem_pre.2.1]
      · rw [← dropMinBlock_phi_of_eq hp₁_ne hp₂_ne heq, hphi]
    · intro y hy
      have hy_prod := Finset.mem_product.mp hy
      have hy_AB := Finset.mem_filter.mp hy_prod.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hy_prod.2
      exact (preimage_eq_bwd_mem w₁ w₂ hw₁ hw₂ hne₁ hne₂ hne p hp_type b₁_0 b₂_0
        (hb_spec.1.trans hb_p_len) (hb_spec.2.1.trans hb_p_len) hb_spec.2.2.1 hb_spec.2.2.2.1
        hb_spec.2.2.2.2 y.1.1 y.1.2 y.2.1 y.2.2 (Finset.mem_product.mp hy_AB.1).1
        (Finset.mem_product.mp hy_AB.1).2 hy_AB.2
        ⟨mem_markedPartitionsOfType.mpr hq_pre.1, mem_markedPartitionsOfType.mpr hq_pre.2.1,
          hq_pre.2.2⟩).1
    · intro q hq
      obtain ⟨hp₁_ne, hp₂_ne, heq, hphi, hsm_eq, _, _, _⟩ :=
        preimage_eq_fwd_mem w₁ w₂ hne₁ hne₂ p q hq
      have hne₁_q := mt toHorizontalBlocks_eq_nil_iff.mp hp₁_ne
      have hne₂_q := mt toHorizontalBlocks_eq_nil_iff.mp hp₂_ne
      let b₁ := (toHorizontalBlocks q.1).getLast hne₁_q
      let b₂ := (toHorizontalBlocks q.2).getLast hne₂_q
      have happ₁ : (toHorizontalBlocks q.1).dropLast ++ [b₁] = toHorizontalBlocks q.1 :=
        List.dropLast_append_getLast hne₁_q
      have happ₂ : (toHorizontalBlocks q.2).dropLast ++ [b₂] = toHorizontalBlocks q.2 :=
        List.dropLast_append_getLast hne₂_q
      have hgt₁ : ∀ b ∈ (toHorizontalBlocks q.1).dropLast, b₁.len < b.len := fun b hb ↦ by
        rw [lastBlock_len_eq_smPart hp₁_ne]; exact blocks_mem_gt_smPart hb
      have hgt₂ : ∀ b ∈ (toHorizontalBlocks q.2).dropLast, b₂.len < b.len := fun b hb ↦ by
        rw [lastBlock_len_eq_smPart hp₂_ne]; exact blocks_mem_gt_smPart hb
      have hlen₁₂ : b₁.len = b₂.len := by
        rw [lastBlock_len_eq_smPart hp₁_ne, lastBlock_len_eq_smPart hp₂_ne, heq]
      have hbl_p : toHorizontalBlocks p =
          mergeHorizontalBlocks (toHorizontalBlocks q.1).dropLast
            (toHorizontalBlocks q.2).dropLast ++ [glueEqualWidthBlocks b₁ b₂] := by
        rw [← hphi, toHorizontalBlocks_phi]
        conv_lhs => rw [← happ₁, ← happ₂]
        exact mergeHorizontalBlocks_append_singleton_both _ _ b₁ b₂ hgt₁ hgt₂ hlen₁₂
      have hglue_eq : glueEqualWidthBlocks b₁ b₂ = b_p := by
        have hgl : (toHorizontalBlocks p).getLast? = some (glueEqualWidthBlocks b₁ b₂) := by
          rw [hbl_p, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        rw [List.getLast?_eq_some_getLast hne_p] at hgl
        exact (Option.some.inj hgl).symm
      have hmem_pre := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hq).1
      have hc₁ : b₁.rowMarks.card = j₁ := by
        have h := minBlock_rowMarks_card_of_mpType hp₁_ne; rwa [hmem_pre.1] at h
      have hc₂ : b₂.rowMarks.card = j₂ := by
        have h := minBlock_rowMarks_card_of_mpType hp₂_ne; rwa [hmem_pre.2.1] at h
      have hl₁ : b₁.len = b_p.len := by
        rw [hb_p_len, lastBlock_len_eq_smPart hp₁_ne, hsm_eq]
      have hl₂ : b₂.len = b_p.len := by
        rw [hb_p_len, lastBlock_len_eq_smPart hp₂_ne, ← heq, hsm_eq]
      obtain ⟨_, _, hht1, hb1_eq, hb2_eq⟩ :=
        glueEqualWidthBlocks_inj_of_card b_p hj₁_pos b₁ b₂ hl₁ hl₂ hc₁ hc₂ hglue_eq
      obtain ⟨_, _, hht2, hb1_0_eq, hb2_0_eq⟩ :=
        glueEqualWidthBlocks_inj_of_card b_p hj₁_pos b₁_0 b₂_0
          hb_spec.1 hb_spec.2.1 hb_spec.2.2.1 hb_spec.2.2.2.1 hb_spec.2.2.2.2
      have hheight_eq : b₁.height = b₁_0.height := hht1.trans hht2.symm
      have hb₁_id : b₁_0 = b₁ := by rw [hb1_0_eq, hb1_eq]; simp_rw [hheight_eq]
      have hb₂_id : b₂_0 = b₂ := by rw [hb2_0_eq, hb2_eq]; simp_rw [hheight_eq]
      dsimp only [bwdFun, fwdFun]
      have hA_lt1 : ∀ c ∈ insert (smPart p - 1) ((minColMarks q.1).erase (smPart p - 1)),
          c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact hsm_eq ▸ minColMarks_lt_smPart (Finset.mem_of_mem_erase hc')
      have hB_lt2 : ∀ c ∈ insert (smPart p - 1) ((minColMarks q.2).erase (smPart p - 1)),
          c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact (hsm_eq ▸ heq) ▸ minColMarks_lt_smPart (Finset.mem_of_mem_erase hc')
      have hsp_b1 := appendBlockToMP_spec (dropMinBlock q.1) b₁_0 (hb_spec.1.trans hb_p_len)
        (fun b hb ↦ by
          rw [toHorizontalBlocks_dropMinBlock] at hb; rw [← hsm_eq]; exact blocks_mem_gt_smPart hb)
        (fun c hc ↦ by rw [colMarks_dropMinBlock, hsm_eq] at hc; exact (Finset.mem_filter.mp hc).2)
        (insert (smPart p - 1) ((minColMarks q.1).erase (smPart p - 1))) hA_lt1
        (Finset.mem_insert_self _ _)
      have hsp_b2 := appendBlockToMP_spec (dropMinBlock q.2) b₂_0 (hb_spec.2.1.trans hb_p_len)
        (fun b hb ↦ by
          rw [toHorizontalBlocks_dropMinBlock] at hb
          rw [← hsm_eq, heq]; exact blocks_mem_gt_smPart hb)
        (fun c hc ↦ by
          rw [colMarks_dropMinBlock, ← heq, hsm_eq] at hc; exact (Finset.mem_filter.mp hc).2)
        (insert (smPart p - 1) ((minColMarks q.2).erase (smPart p - 1))) hB_lt2
        (Finset.mem_insert_self _ _)
      apply Prod.ext
      · apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ ?_
        · change toHorizontalBlocks (appendBlockToMP _ _ _ _ _ _ _) = toHorizontalBlocks q.1
          rw [hsp_b1.1, toHorizontalBlocks_dropMinBlock, hb₁_id, happ₁]
        · change (appendBlockToMP _ _ _ _ _ _ _).colMarks = q.1.colMarks
          rw [hsp_b1.2.1]
          have hsm1_in : smPart p - 1 ∈ minColMarks q.1 := by
            rw [← hsm_eq]; exact sm_sub_one_mem_minColMarks hp₁_ne
          rw [Finset.insert_erase hsm1_in, colMarks_dropMinBlock, minColMarks_def, hsm_eq]
          ext c; simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hc ↦ hc.elim (fun h ↦ h.1) (fun h ↦ h.1), fun hc ↦ ?_⟩
          rcases lt_or_ge c (smPart p) with hlt_c | hge_c
          · exact Or.inr ⟨hc, hlt_c⟩
          · exact Or.inl ⟨hc, hge_c⟩
      · apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ ?_
        · change toHorizontalBlocks (appendBlockToMP _ _ _ _ _ _ _) = toHorizontalBlocks q.2
          rw [hsp_b2.1, toHorizontalBlocks_dropMinBlock, hb₂_id, happ₂]
        · change (appendBlockToMP _ _ _ _ _ _ _).colMarks = q.2.colMarks
          rw [hsp_b2.2.1]
          have hsm2_in : smPart p - 1 ∈ minColMarks q.2 := by
            rw [← hsm_eq, heq]; exact sm_sub_one_mem_minColMarks hp₂_ne
          rw [Finset.insert_erase hsm2_in, colMarks_dropMinBlock, minColMarks_def, ← heq, hsm_eq]
          ext c; simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hc ↦ hc.elim (fun h ↦ h.1) (fun h ↦ h.1), fun hc ↦ ?_⟩
          rcases lt_or_ge c (smPart p) with hlt_c | hge_c
          · exact Or.inr ⟨hc, hlt_c⟩
          · exact Or.inl ⟨hc, hge_c⟩
    · intro y hy
      have hy_prod := Finset.mem_product.mp hy
      have hy_AB := Finset.mem_filter.mp hy_prod.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hy_prod.2
      have hspec := preimage_eq_bwd_mem w₁ w₂ hw₁ hw₂ hne₁ hne₂ hne p hp_type b₁_0 b₂_0
        (hb_spec.1.trans hb_p_len) (hb_spec.2.1.trans hb_p_len) hb_spec.2.2.1 hb_spec.2.2.2.1
        hb_spec.2.2.2.2 y.1.1 y.1.2 y.2.1 y.2.2 (Finset.mem_product.mp hy_AB.1).1
        (Finset.mem_product.mp hy_AB.1).2 hy_AB.2
        ⟨mem_markedPartitionsOfType.mpr hq_pre.1, mem_markedPartitionsOfType.mpr hq_pre.2.1,
          hq_pre.2.2⟩
      obtain ⟨_, hA_eq, hB_eq, hq₁_eq, hq₂_eq⟩ := hspec
      dsimp only [fwdFun, bwdFun]
      exact Prod.ext (Prod.ext hA_eq hB_eq) (Prod.ext hq₁_eq hq₂_eq)
  · exact card_preimage_eq_zero w₁ w₂ hne₁ hne₂ hne p hp_type hj_eq

/-- **Theorem 1.9** (`\label{thm:mainMP}` of `Brindle_Rev2_Paper.tex`): For all admissible words
$W_1, W_2, W \in \mathcal{U}^{\ast,\circ}$ and every marked partition
$\widehat{p} \in \mathcal{MP}_W$, the combinatorial stuffle multiplicity
$m_{W_1, W_2; \widehat{p}}$ equals the algebraic stuffle multiplicity $m_{W_1, W_2; W}$. -/
theorem partitionStuffleMult_eq_stuffleMult (w₁ w₂ w : SZWord)
    (hw₁ : IsAdmissibleSZWord w₁) (hw₂ : IsAdmissibleSZWord w₂) (hw : IsAdmissibleSZWord w)
    (p : MarkedPartition) (hp : p ∈ markedPartitionsOfType w) :
    partitionStuffleMult w₁ w₂ p = stuffleMult w₁ w₂ w := by
  induction hd : wordDepth w using Nat.strong_induction_on generalizing w₁ w₂ w p with
  | ind d ih =>
    rw [mem_markedPartitionsOfType] at hp
    by_cases hw₁_1 : w₁ = 1
    · rw [partitionStuffleMult_empty_left w₂ p hw₁_1, stuffleMult_empty_left w₂ w hw₁_1, hp]
    · by_cases hw₂_1 : w₂ = 1
      · rw [partitionStuffleMult_empty_right w₁ p hw₂_1, stuffleMult_empty_right w₁ w hw₂_1, hp]
      · by_cases hw_1 : w = 1
        · have hp_empty : p = ∅ := mpType_eq_one_iff.mp (hp.trans hw_1)
          rw [hp_empty, partitionStuffleMult_empty_target, stuffleMult_empty_target w₁ w₂ hw_1]
        · have hp_ne : p ≠ ∅ := fun h0 ↦ hw_1 (by rw [← hp, h0, mpType_empty])
          let S := (finite_partitionStufflePreimage w₁ w₂ p).toFinset
          let S_lt := S.filter fun q ↦ smPart q.1 < smPart q.2
          let S_gt := S.filter fun q ↦ smPart q.2 < smPart q.1
          let S_eq := S.filter fun q ↦ smPart q.1 = smPart q.2
          have hdisj_lt_gt : Disjoint S_lt S_gt := by
            rw [Finset.disjoint_left]
            intro q hq₁ hq₂
            have h1 := (Finset.mem_filter.mp hq₁).2
            have h2 := (Finset.mem_filter.mp hq₂).2
            omega
          have hdisj_lg_eq : Disjoint (S_lt ∪ S_gt) S_eq := by
            rw [Finset.disjoint_left]
            intro q hq₁ hq₂
            have h2 := (Finset.mem_filter.mp hq₂).2
            rcases Finset.mem_union.mp hq₁ with hlt | hgt
            · have h1 := (Finset.mem_filter.mp hlt).2; omega
            · have h1 := (Finset.mem_filter.mp hgt).2; omega
          have hS_split : S = (S_lt ∪ S_gt) ∪ S_eq := by
            ext q
            simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun hq ↦ ?_, ?_⟩
            · rcases lt_trichotomy (smPart q.1) (smPart q.2) with hlt | heq | hgt
              · exact Or.inl (Or.inl ⟨hq, hlt⟩)
              · exact Or.inr ⟨hq, heq⟩
              · exact Or.inl (Or.inr ⟨hq, hgt⟩)
            · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
          have hcard_split : partitionStuffleMult w₁ w₂ p =
              S_lt.card + S_gt.card + S_eq.card := by
            rw [partitionStuffleMult_def]
            change S.card = _
            rw [hS_split, Finset.card_union_of_disjoint hdisj_lg_eq,
              Finset.card_union_of_disjoint hdisj_lt_gt]
          have hlt_eq := card_preimage_lt w₁ w₂ hw₁ hw₂ hw₁_1 hw₂_1 hw_1 p hp
          have hgt_eq := card_preimage_gt w₁ w₂ hw₁ hw₂ hw₁_1 hw₂_1 hw_1 p hp
          have heq_eq := card_preimage_eq w₁ w₂ hw₁ hw₂ hw₁_1 hw₂_1 hw_1 p hp
          have hd_sub : wordDepth (admissibleInit w) < d := by
            rw [← hd, ← wordDepth_admissibleInit hw hw_1]; omega
          have hw'_adm : IsAdmissibleSZWord (admissibleInit w) :=
            isAdmissibleSZWord_admissibleInit hw hw_1
          have hdrop_mem : dropMinBlock p ∈ markedPartitionsOfType (admissibleInit w) := by
            rw [mem_markedPartitionsOfType, ← hp]; exact mpType_dropMinBlock hp_ne
          have hw₁'_adm : IsAdmissibleSZWord (admissibleInit w₁) :=
            isAdmissibleSZWord_admissibleInit hw₁ hw₁_1
          have hw₂'_adm : IsAdmissibleSZWord (admissibleInit w₂) :=
            isAdmissibleSZWord_admissibleInit hw₂ hw₂_1
          have hrec_lt :
              S_lt.card =
                ∑ j ∈ Finset.Iic (admissibleTrailingZeros w₂),
                  ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₂ - j)),
                    Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
                      intBinom (admissibleTrailingZeros w₁)
                        ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                          (admissibleTrailingZeros w₁ : ℤ))) *
                      stuffleMult (admissibleInit w₁)
                        (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
                          (admissibleTrailingZeros w₂ - j - ε))
                        (admissibleInit w) *
                      kroneckerDelta (admissibleLastPos w₁ = admissibleLastPos w) := by
            rw [hlt_eq]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ε _ ↦ ?_
            have ih1 := ih (wordDepth (admissibleInit w)) hd_sub (admissibleInit w₁)
              (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
                (admissibleTrailingZeros w₂ - j - ε))
              (admissibleInit w) hw₁'_adm
              (isAdmissibleSZWord_szSnoc hw₂'_adm (admissibleLastPos_pos hw₂ hw₂_1) _)
              hw'_adm (dropMinBlock p) hdrop_mem rfl
            rw [ih1]
          have hrec_gt :
              S_gt.card =
                ∑ j ∈ Finset.Iic (admissibleTrailingZeros w₁),
                  ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₁ - j)),
                    Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₂) *
                      intBinom (admissibleTrailingZeros w₂)
                        ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                          (admissibleTrailingZeros w₂ : ℤ))) *
                      stuffleMult
                        (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
                          (admissibleTrailingZeros w₁ - j - ε))
                        (admissibleInit w₂)
                        (admissibleInit w) *
                      kroneckerDelta (admissibleLastPos w₂ = admissibleLastPos w) := by
            rw [hgt_eq]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ε _ ↦ ?_
            have ih2 := ih (wordDepth (admissibleInit w)) hd_sub
              (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
                (admissibleTrailingZeros w₁ - j - ε))
              (admissibleInit w₂) (admissibleInit w)
              (isAdmissibleSZWord_szSnoc hw₁'_adm (admissibleLastPos_pos hw₁ hw₁_1) _)
              hw₂'_adm hw'_adm (dropMinBlock p) hdrop_mem rfl
            rw [ih2]
          have hrec_eq :
              S_eq.card =
                Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
                  intBinom (admissibleTrailingZeros w₁)
                    ((admissibleTrailingZeros w₂ : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                      (admissibleTrailingZeros w₁ : ℤ))) *
                  stuffleMult (admissibleInit w₁) (admissibleInit w₂) (admissibleInit w) *
                  kroneckerDelta (admissibleLastPos w₁ + admissibleLastPos w₂ =
                    admissibleLastPos w) := by
            rw [heq_eq]
            have ih3 := ih (wordDepth (admissibleInit w)) hd_sub (admissibleInit w₁)
              (admissibleInit w₂) (admissibleInit w) hw₁'_adm hw₂'_adm hw'_adm
              (dropMinBlock p) hdrop_mem rfl
            rw [ih3]
          rw [hcard_split, hrec_lt, hrec_gt, hrec_eq,
            stuffleMult_admissible_ne_one_eq_intBinom_sum hw₁ hw₂ hw hw₁_1 hw₂_1 hw_1]

/-- Second claim of **Theorem 1.9**: Given $W_1, W_2 \in \mathcal{U}^{\ast,\circ}$, the
partition stuffle multiplicity $m_{W_1, W_2; \widehat{p}}$ depends only on the word type
$W(\widehat{p})$ and not on the particular representative marked partition
$\widehat{p} \in \mathcal{MP}_W$. -/
theorem partitionStuffleMult_eq_of_mpType_eq (w₁ w₂ : SZWord)
    (hw₁ : IsAdmissibleSZWord w₁) (hw₂ : IsAdmissibleSZWord w₂)
    {p q : MarkedPartition} (hpq : mpType p = mpType q) :
    partitionStuffleMult w₁ w₂ p = partitionStuffleMult w₁ w₂ q := by
  have hp : p ∈ markedPartitionsOfType (mpType p) := mem_markedPartitionsOfType.mpr rfl
  have hq : q ∈ markedPartitionsOfType (mpType p) := mem_markedPartitionsOfType.mpr hpq.symm
  rw [partitionStuffleMult_eq_stuffleMult w₁ w₂ (mpType p) hw₁ hw₂
      (isAdmissibleSZWord_mpType p) p hp,
    partitionStuffleMult_eq_stuffleMult w₁ w₂ (mpType p) hw₁ hw₂
      (isAdmissibleSZWord_mpType p) q hq]

/-! ### Section 4: Consequences for `SZ`-qMZVs, Conjugation Duality, and Bachmann's Conjectures -/

/-- Stuffle product of admissible basis elements in `AdmissibleSZAlgebra` expressed directly via the
marked-partition stuffle multiplicities on the canonical representatives $\widehat{p}_w \in
\mathcal{MP}_w$. -/
theorem admissibleWordAlg_mul_eq_sum_partitionStuffleMult
    (w₁ w₂ : {w : SZWord // IsAdmissibleSZWord w}) :
    admissibleWordAlg w₁ * admissibleWordAlg w₂ =
      ∑ w ∈ (wordStuffle w₁.1 w₂.1).toFinset.attach,
        (partitionStuffleMult w₁.1 w₂.1 (canonicalMarkedPartition ⟨w.1,
          isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2
            (List.mem_toFinset.mp w.2)⟩) : ℚ) •
          admissibleWordAlg ⟨w.1, isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2
            (List.mem_toFinset.mp w.2)⟩ := by
  ext1; apply SZStuffleAlgebra.ext
  have hcoe : ∀ (s : Finset {w // w ∈ (wordStuffle w₁.1 w₂.1).toFinset})
      (g : {w // w ∈ (wordStuffle w₁.1 w₂.1).toFinset} → AdmissibleSZAlgebra),
      (∑ u ∈ s, g u).1.toRaw = ∑ u ∈ s, (g u).1.toRaw := by
    classical intro s g; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  change szStuffle (MonoidAlgebra.single w₁.1 1) (MonoidAlgebra.single w₂.1 1) =
    (∑ w ∈ (wordStuffle w₁.1 w₂.1).toFinset.attach,
      (partitionStuffleMult w₁.1 w₂.1 (canonicalMarkedPartition ⟨w.1,
        isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2
          (List.mem_toFinset.mp w.2)⟩) : ℚ) •
        admissibleWordAlg ⟨w.1, isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2
          (List.mem_toFinset.mp w.2)⟩).1.toRaw
  rw [hcoe, szStuffle_single_eq_sum_stuffleMult,
    ← Finset.sum_attach (wordStuffle w₁.1 w₂.1).toFinset]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hadm : IsAdmissibleSZWord w.1 :=
    isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2 (List.mem_toFinset.mp w.2)
  have hmem : canonicalMarkedPartition ⟨w.1, hadm⟩ ∈ markedPartitionsOfType w.1 :=
    mem_markedPartitionsOfType.mpr (mpType_canonicalMarkedPartition ⟨w.1, hadm⟩)
  rw [partitionStuffleMult_eq_stuffleMult w₁.1 w₂.1 w.1 w₁.2 w₂.2 hadm _ hmem]
  rfl

/-- Series multiplication of Schlesinger–Zudilin $q$MZVs (`Remark 3.4`):
$\zeta_q^{\mathrm{SZ}}(W_1) \cdot \zeta_q^{\mathrm{SZ}}(W_2)$ expressed as a
marked-partition-weighted linear combination of $\zeta_q^{\mathrm{SZ}}(W)$. -/
theorem szZetaAlgHom_mul_eq_sum_partitionStuffleMult
    (w₁ w₂ : {w : SZWord // IsAdmissibleSZWord w}) :
    szZetaAlgHom (admissibleWordAlg w₁) * szZetaAlgHom (admissibleWordAlg w₂) =
      ∑ w ∈ (wordStuffle w₁.1 w₂.1).toFinset.attach,
        (partitionStuffleMult w₁.1 w₂.1 (canonicalMarkedPartition ⟨w.1,
          isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2
            (List.mem_toFinset.mp w.2)⟩) : ℚ) •
          szZetaAlgHom (admissibleWordAlg ⟨w.1, isAdmissibleSZWord_of_mem_wordStuffle w₁.2 w₂.2
            (List.mem_toFinset.mp w.2)⟩) := by
  rw [← map_mul, admissibleWordAlg_mul_eq_sum_partitionStuffleMult w₁ w₂, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul]

/-- Under Bachmann's stuffle–duality conjecture (`Remark 3.4`), every $\mathbb{Q}$-linear
relation among Schlesinger–Zudilin $q$MZVs lies in the ideal generated combinatorially by
conjugation duality (`mpType_conjugate`) and the marked-partition stuffle pairing $\Phi$. -/
theorem bachmannStuffleDuality_combinatorial_generators (h : BachmannStuffleDualityConjecture)
    {x : AdmissibleSZAlgebra} (hx : szZetaAlgHom x = 0) :
    ∃ (n : ℕ) (a : Fin n → AdmissibleSZAlgebra)
        (w : Fin n → {w : SZWord // IsAdmissibleSZWord w}),
      x = ∑ i : Fin n, a i *
        (admissibleWordAlg ⟨mpType (conjugateMarkedPartition (canonicalMarkedPartition (w i))),
            isAdmissibleSZWord_mpType _⟩ -
          admissibleWordAlg ⟨mpType (canonicalMarkedPartition (w i)),
            isAdmissibleSZWord_mpType _⟩) := by
  have hx_ker : x ∈ RingHom.ker szZetaAlgHom.toRingHom := hx
  rw [bachmannStuffleDualityConjecture_iff.mp h] at hx_ker
  have hx_span : x ∈ szStuffleDualityIdeal.restrictScalars ℚ := hx_ker
  rw [szStuffleDualityIdeal_eq_span_mul_dual_sub] at hx_span
  classical
  have hgen_single : ∀ u : {u : SZWord // IsAdmissibleSZWord u},
      szDualAlg (admissibleWordAlg u) - admissibleWordAlg u =
        admissibleWordAlg ⟨mpType (conjugateMarkedPartition (canonicalMarkedPartition u)),
            isAdmissibleSZWord_mpType _⟩ -
          admissibleWordAlg ⟨mpType (canonicalMarkedPartition u),
            isAdmissibleSZWord_mpType _⟩ := by
    intro u
    rw [szDualAlg_admissibleWordAlg]
    congr 1
    · congr 1
      ext1
      change (szDualWord u).1 = mpType (conjugateMarkedPartition (canonicalMarkedPartition u))
      rw [mpType_conjugate]
      exact congrArg (fun z : {w // IsAdmissibleSZWord w} ↦ (szDualWord z).1)
        (Subtype.ext (mpType_canonicalMarkedPartition u).symm)
    · congr 1
      ext1
      exact (mpType_canonicalMarkedPartition u).symm
  have hx_fin : ∃ (S : Finset AdmissibleSZAlgebra),
      x ∈ Submodule.span ℚ (S : Set AdmissibleSZAlgebra) ∧
        ∀ s ∈ S, ∃ a w, s = a *
          (admissibleWordAlg ⟨mpType (conjugateMarkedPartition (canonicalMarkedPartition w)),
              isAdmissibleSZWord_mpType _⟩ -
            admissibleWordAlg ⟨mpType (canonicalMarkedPartition w),
              isAdmissibleSZWord_mpType _⟩) := by
    refine Submodule.span_induction (fun z hz ↦ ?_) ⟨∅, by simp, fun _ h ↦ by cases h⟩
      (fun u v _ _ hu hv ↦ ?_) (fun q u _ hu ↦ ?_) hx_span
    · rcases hz with ⟨r, y, rfl⟩
      let mkW (w : {w // w ∈ r.1.toRaw.coeff.support}) : {u : SZWord // IsAdmissibleSZWord u} :=
        ⟨w.1, mem_admissibleSZSubmodule_iff.mp r.2 w.1 (Finsupp.mem_support_iff.mp w.2)⟩
      have hr_sum : r = ∑ w ∈ r.1.toRaw.coeff.support.attach,
          r.1.toRaw.coeff w.1 • admissibleWordAlg (mkW w) := by
        ext1; apply SZStuffleAlgebra.ext
        have hcoe : ∀ (s : Finset {w // w ∈ r.1.toRaw.coeff.support})
            (g : {w // w ∈ r.1.toRaw.coeff.support} → AdmissibleSZAlgebra),
            (∑ u ∈ s, g u).1.toRaw = ∑ u ∈ s, (g u).1.toRaw := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        change r.1.toRaw = (∑ w ∈ r.1.toRaw.coeff.support.attach,
          r.1.toRaw.coeff w.1 • admissibleWordAlg (mkW w)).1.toRaw
        rw [hcoe]; conv_lhs => rw [← MonoidAlgebra.sum_coeff_single r.1.toRaw]
        rw [Finsupp.sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun w _ ↦ by
          change MonoidAlgebra.single w.1 _ = r.1.toRaw.coeff w.1 • MonoidAlgebra.single w.1 1
          simp [MonoidAlgebra.smul_single]
      let g : {w // w ∈ r.1.toRaw.coeff.support} → AdmissibleSZAlgebra := fun w ↦
        (r.1.toRaw.coeff w.1 • y) *
          (admissibleWordAlg ⟨mpType (conjugateMarkedPartition (canonicalMarkedPartition (mkW w))),
              isAdmissibleSZWord_mpType _⟩ -
            admissibleWordAlg ⟨mpType (canonicalMarkedPartition (mkW w)),
              isAdmissibleSZWord_mpType _⟩)
      refine ⟨r.1.toRaw.coeff.support.attach.image g, ?_, ?_⟩
      · have hz_eq : y * (szDualAlg r - r) = ∑ w ∈ r.1.toRaw.coeff.support.attach, g w := by
          conv_lhs => rw [hr_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_smul, ← smul_sub, mul_smul_comm, hgen_single (mkW w)]
          exact (smul_mul_assoc _ _ _).symm
        rw [hz_eq]
        exact Submodule.sum_mem _ fun w hw ↦
          Submodule.subset_span (Finset.mem_image_of_mem g hw)
      · intro s hs
        rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
        exact ⟨r.1.toRaw.coeff w.1 • y, mkW w, rfl⟩
    · rcases hu with ⟨S₁, hS₁, hg₁⟩
      rcases hv with ⟨S₂, hS₂, hg₂⟩
      refine ⟨S₁ ∪ S₂, Submodule.add_mem _ (Submodule.span_mono Finset.subset_union_left hS₁)
        (Submodule.span_mono Finset.subset_union_right hS₂), fun s hs ↦ ?_⟩
      rcases Finset.mem_union.mp hs with h1 | h2
      · exact hg₁ s h1
      · exact hg₂ s h2
    · rcases hu with ⟨S₁, hS₁, hg₁⟩
      exact ⟨S₁, Submodule.smul_mem _ q hS₁, hg₁⟩
  rcases hx_fin with ⟨S, hxS, hgS⟩
  rw [Submodule.mem_span_finset] at hxS
  rcases hxS with ⟨c, _, rfl⟩
  let e := S.equivFin
  refine ⟨S.card, fun i ↦ c (e.symm i) • (hgS _ (e.symm i).2).choose,
    fun i ↦ (hgS _ (e.symm i).2).choose_spec.choose, ?_⟩
  rw [← Finset.sum_attach S]
  have hterm : ∀ s : {s // s ∈ S},
      c s.1 • s.1 =
        (c (e.symm (e s)) • (hgS _ (e.symm (e s)).2).choose) *
          (admissibleWordAlg
              ⟨mpType (conjugateMarkedPartition (canonicalMarkedPartition
                (hgS _ (e.symm (e s)).2).choose_spec.choose)), isAdmissibleSZWord_mpType _⟩ -
            admissibleWordAlg
              ⟨mpType (canonicalMarkedPartition (hgS _ (e.symm (e s)).2).choose_spec.choose),
                isAdmissibleSZWord_mpType _⟩) := fun s ↦ by
    have hs := (hgS s.1 s.2).choose_spec.choose_spec
    rw [Equiv.symm_apply_apply]
    conv_lhs => rhs; rw [hs]
    exact (smul_mul_assoc _ _ _).symm
  simp_rw [hterm]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Combinatorial characterization of purely positive-index words (`Remark 3.4` & Bachmann's
positive-span conjecture): `mpType p` has no `u_0` letters iff every horizontal block of `p`
has second entry `0` in `mpWordBlocks p` (equivalently, each column-mark interval has size `1`). -/
theorem isPositiveSZWord_mpType_iff (p : MarkedPartition) :
    IsPositiveSZWord (mpType p) ↔
      ∀ kz ∈ mpWordBlocks p, kz.2 = 0 := by
  rw [isPositiveSZWord_iff, mpType_def]
  have haux : ∀ bs : List (ℕ+ × ℕ),
      (∀ j ∈ (szWordOfBlocks bs).toList, 0 < j) ↔ ∀ kz ∈ bs, kz.2 = 0 := by
    intro bs
    induction bs with
    | nil => simp
    | cons kz bs ih =>
      rcases kz with ⟨k, z⟩
      rw [szWordOfBlocks_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_szLetter,
        toList_szLetter_pow]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate,
        forall_eq_or_imp]
      constructor
      · intro h
        refine ⟨?_, (ih.mp fun j hj ↦ h j (Or.inr hj))⟩
        by_contra hz0
        have := h 0 (Or.inl (Or.inr ⟨hz0, rfl⟩))
        omega
      · rintro ⟨rfl, hbs⟩ j ((rfl | ⟨hne, h0⟩) | hj)
        · exact k.pos
        · exact absurd rfl hne
        · exact ih.mpr hbs j hj
  exact haux (mpWordBlocks p)

/-- Combinatorial reformulation of Bachmann's positive-index spanning conjecture (`Remark 3.4`,
citing Bachmann 2019, Conjecture 4.3): $\mathcal{Z}_q$ is spanned over $\mathbb{Q}$ by
$\zeta_q^{\mathrm{SZ}}(W(\widehat{p}))$ as $\widehat{p}$ ranges over marked partitions whose
horizontal blocks each have a unique column mark (`kz.2 = 0`). -/
theorem bachmannPositiveSpanConjecture_iff_markedPartitions :
    BachmannPositiveSpanConjecture ↔
      Subalgebra.toSubmodule szQMZVSubalgebra =
        Submodule.span ℚ
          {f : PowerSeries ℚ | ∃ (p : MarkedPartition),
            (∀ kz ∈ mpWordBlocks p, kz.2 = 0) ∧
            f = szZetaAlgHom (admissibleWordAlg ⟨mpType p, isAdmissibleSZWord_mpType p⟩)} := by
  rw [bachmannPositiveSpanConjecture_iff]
  suffices hset :
      {f : PowerSeries ℚ | ∃ (w : SZWord) (hw : IsPositiveSZWord w),
        f = szZetaAlgHom (admissibleWordAlg ⟨w, isAdmissibleSZWord_of_isPositiveSZWord hw⟩)} =
      {f : PowerSeries ℚ | ∃ (p : MarkedPartition),
        (∀ kz ∈ mpWordBlocks p, kz.2 = 0) ∧
        f = szZetaAlgHom (admissibleWordAlg ⟨mpType p, isAdmissibleSZWord_mpType p⟩)} by
    rw [hset]
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hadm := isAdmissibleSZWord_of_isPositiveSZWord hw
    let p := canonicalMarkedPartition ⟨w, hadm⟩
    have hp_type : mpType p = w := mpType_canonicalMarkedPartition ⟨w, hadm⟩
    refine ⟨p, (isPositiveSZWord_mpType_iff p).mp (hp_type ▸ hw), ?_⟩
    congr 1
    exact congrArg admissibleWordAlg (Subtype.ext hp_type.symm)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mpType p, (isPositiveSZWord_mpType_iff p).mpr hp, rfl⟩

end Papers.arxiv_2409_16966
