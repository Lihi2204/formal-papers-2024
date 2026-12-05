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

public import Papers.arxiv_2409_16966.PartitionBridge

/-!
# Case Bijections (<, >) for the Combinatorial Stuffle Multiplicity

This module establishes the minimal-block peeling bijections for the two strict cases
$\mathrm{sm}(\widehat{p}_1) < \mathrm{sm}(\widehat{p}_2)$ and
$\mathrm{sm}(\widehat{p}_2) < \mathrm{sm}(\widehat{p}_1)$ in Section 3 of Brindle's
`arXiv:2409.16966v2`, reducing their fiber cardinalities to the exact binomial-weighted
recursive sums over `(dropMinBlock p)`, in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_16966.card_preimage_lt`:
  exact cardinality formula for preimage pairs $(\widehat{p}_1, \widehat{p}_2)$ with
  $\mathrm{sm}(\widehat{p}_1) < \mathrm{sm}(\widehat{p}_2)$.
- `Papers.arxiv_2409_16966.card_preimage_gt`:
  exact cardinality formula for preimage pairs $(\widehat{p}_1, \widehat{p}_2)$ with
  $\mathrm{sm}(\widehat{p}_2) < \mathrm{sm}(\widehat{p}_1)$.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`):
- Section 3: Case $\mathrm{sm}(\widehat{p}_1) < \mathrm{sm}(\widehat{p}_2)$
  (`\eqref{eq:MPproof1}`) and Case $\mathrm{sm}(\widehat{p}_1) > \mathrm{sm}(\widehat{p}_2)$
  (`\eqref{eq:MPproof2}`) in the proof of Theorem 1.9.

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Common Constructions for the Strict Minimal-Part Cases (< and >) -/

private lemma card_preimage_lt_zero (w₁ w₂ : SZWord)
    (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1) {w : SZWord} (hne : w ≠ 1)
    (p : MarkedPartition) (hp_type : mpType p = w)
    (hj_ne : admissibleLastPos w₁ ≠ admissibleLastPos w) :
    ((finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
        fun q ↦ smPart q.1 < smPart q.2).card =
      ∑ j ∈ Finset.Iic (admissibleTrailingZeros w₂),
        ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₂ - j)),
          Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
            intBinom (admissibleTrailingZeros w₁)
              ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                (admissibleTrailingZeros w₁ : ℤ))) *
            partitionStuffleMult (admissibleInit w₁)
              (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
                (admissibleTrailingZeros w₂ - j - ε))
              (dropMinBlock p) *
            kroneckerDelta (admissibleLastPos w₁ = admissibleLastPos w) := by
  have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
  rw [kroneckerDelta_of_false hj_ne]
  simp_rw [mul_zero, Finset.sum_const_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p₁, p₂⟩ hp_mem hlt
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage] at hp_mem
  rcases hp_mem with ⟨hp₁_t, hp₂_t, hphi⟩
  have hp₁_ne : p₁ ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hp₁_t, h0, mpType_empty])
  have hp₂_ne : p₂ ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hp₂_t, h0, mpType_empty])
  have hne₁_b := mt toHorizontalBlocks_eq_nil_iff.mp hp₁_ne
  have hne_b := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
  let b₁ := (toHorizontalBlocks p₁).getLast hne₁_b
  have happ₁ : (toHorizontalBlocks p₁).dropLast ++ [b₁] = toHorizontalBlocks p₁ :=
    List.dropLast_append_getLast hne₁_b
  have hgt₁ : ∀ b ∈ (toHorizontalBlocks p₁).dropLast, b₁.len < b.len := fun b hb ↦ by
    rw [lastBlock_len_eq_smPart hp₁_ne]; exact blocks_mem_gt_smPart hb
  have hgt₂ : ∀ b ∈ toHorizontalBlocks p₂, b₁.len < b.len := fun b hb ↦ by
    have hsm_le := smPart_le_of_mem_toHorizontalBlocks hp₂_ne hb
    have hsm_lt : smPart p₁ < smPart p₂ := hlt
    rw [lastBlock_len_eq_smPart hp₁_ne]
    omega
  have hbl_eq : toHorizontalBlocks p =
      mergeHorizontalBlocks (toHorizontalBlocks p₁).dropLast (toHorizontalBlocks p₂) ++ [b₁] := by
    rw [← hphi, toHorizontalBlocks_phi]
    conv_lhs => rw [← happ₁]
    exact mergeHorizontalBlocks_append_singleton_left _ _ b₁ hgt₁ hgt₂
  have hlast_eq : (toHorizontalBlocks p).getLast hne_b = b₁ := by
    have hgl : (toHorizontalBlocks p).getLast? = some b₁ := by
      rw [hbl_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    rw [List.getLast?_eq_some_getLast hne_b] at hgl
    exact Option.some.inj hgl
  have hj_contra : admissibleLastPos w₁ = admissibleLastPos w := by
    have h1 := minBlock_rowMarks_card_of_mpType hp₁_ne
    have h3 := minBlock_rowMarks_card_of_mpType hp_ne
    rw [hp₁_t] at h1
    rw [hp_type] at h3
    rw [← h1, ← h3, hlast_eq]
  exact hj_ne hj_contra

private lemma card_preimage_gt_zero (w₁ w₂ : SZWord)
    (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1) {w : SZWord} (hne : w ≠ 1)
    (p : MarkedPartition) (hp_type : mpType p = w)
    (hj_ne : admissibleLastPos w₂ ≠ admissibleLastPos w) :
    ((finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
        fun q ↦ smPart q.2 < smPart q.1).card =
      ∑ j ∈ Finset.Iic (admissibleTrailingZeros w₁),
        ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₁ - j)),
          Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₂) *
            intBinom (admissibleTrailingZeros w₂)
              ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                (admissibleTrailingZeros w₂ : ℤ))) *
            partitionStuffleMult
              (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
                (admissibleTrailingZeros w₁ - j - ε))
              (admissibleInit w₂)
              (dropMinBlock p) *
            kroneckerDelta (admissibleLastPos w₂ = admissibleLastPos w) := by
  have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
  rw [kroneckerDelta_of_false hj_ne]
  simp_rw [mul_zero, Finset.sum_const_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p₁, p₂⟩ hp_mem hlt
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage] at hp_mem
  rcases hp_mem with ⟨hp₁_t, hp₂_t, hphi⟩
  have hp₁_ne : p₁ ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hp₁_t, h0, mpType_empty])
  have hp₂_ne : p₂ ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hp₂_t, h0, mpType_empty])
  have hne₂_b := mt toHorizontalBlocks_eq_nil_iff.mp hp₂_ne
  have hne_b := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
  let b₂ := (toHorizontalBlocks p₂).getLast hne₂_b
  have happ₂ : (toHorizontalBlocks p₂).dropLast ++ [b₂] = toHorizontalBlocks p₂ :=
    List.dropLast_append_getLast hne₂_b
  have hgt₂ : ∀ b ∈ (toHorizontalBlocks p₂).dropLast, b₂.len < b.len := fun b hb ↦ by
    rw [lastBlock_len_eq_smPart hp₂_ne]; exact blocks_mem_gt_smPart hb
  have hgt₁ : ∀ b ∈ toHorizontalBlocks p₁, b₂.len < b.len := fun b hb ↦ by
    have hsm_le := smPart_le_of_mem_toHorizontalBlocks hp₁_ne hb
    have hsm_lt : smPart p₂ < smPart p₁ := hlt
    rw [lastBlock_len_eq_smPart hp₂_ne]
    omega
  have hbl_eq : toHorizontalBlocks p =
      mergeHorizontalBlocks (toHorizontalBlocks p₁) (toHorizontalBlocks p₂).dropLast ++ [b₂] := by
    rw [← hphi, toHorizontalBlocks_phi]
    conv_lhs => rw [← happ₂]
    exact mergeHorizontalBlocks_append_singleton_right _ _ b₂ hgt₁ hgt₂
  have hlast_eq : (toHorizontalBlocks p).getLast hne_b = b₂ := by
    have hgl : (toHorizontalBlocks p).getLast? = some b₂ := by
      rw [hbl_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    rw [List.getLast?_eq_some_getLast hne_b] at hgl
    exact Option.some.inj hgl
  have hj_contra : admissibleLastPos w₂ = admissibleLastPos w := by
    have h2 := minBlock_rowMarks_card_of_mpType hp₂_ne
    have h3 := minBlock_rowMarks_card_of_mpType hp_ne
    rw [hp₂_t] at h2
    rw [hp_type] at h3
    rw [← h2, ← h3, hlast_eq]
  exact hj_ne hj_contra

private lemma colMarks_inter_minColMarks_card {q₂ p : MarkedPartition}
    (hp_ne : p ≠ ∅) :
    (q₂.colMarks ∩ minColMarks p).card =
      (q₂.colMarks ∩ (minColMarks p).erase (smPart p - 1)).card +
        (if smPart p - 1 ∈ q₂.colMarks then 1 else 0) := by
  let C_rem := (minColMarks p).erase (smPart p - 1)
  have hsm_p : smPart p - 1 ∈ minColMarks p := sm_sub_one_mem_minColMarks hp_ne
  have hneq_sm : smPart p - 1 ∉ C_rem := Finset.notMem_erase _ _
  have hpart : q₂.colMarks ∩ minColMarks p =
      (q₂.colMarks ∩ C_rem) ∪ (if smPart p - 1 ∈ q₂.colMarks then {smPart p - 1} else ∅) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_inter, C_rem, Finset.mem_erase]
    split_ifs with hsm2
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨hc2, hcp⟩ ↦ if hceq : c = smPart p - 1 then Or.inr hceq
          else Or.inl ⟨hc2, hceq, hcp⟩,
        fun hc ↦ hc.elim (fun h ↦ ⟨h.1, h.2.2⟩) (fun h ↦ h ▸ ⟨hsm2, hsm_p⟩)⟩
    · simp only [Finset.notMem_empty, or_false]
      exact ⟨fun ⟨hc2, hcp⟩ ↦ ⟨hc2, fun heq ↦ hsm2 (heq ▸ hc2), hcp⟩,
        fun ⟨hc2, _, hcp⟩ ↦ ⟨hc2, hcp⟩⟩
  rw [hpart, Finset.card_union_of_disjoint]
  · split_ifs <;> simp [C_rem]
  · rw [Finset.disjoint_left]
    intro c hc1 hc2
    split_ifs at hc2 with hsm2
    · rw [Finset.mem_singleton] at hc2; subst hc2
      exact hneq_sm (Finset.mem_inter.mp hc1).2
    · simp at hc2

private lemma sm_sub_one_mem_union_eq {p₁ p₂ p : MarkedPartition}
    (hp_ne : p ≠ ∅)
    {C_rem A B : Finset ℕ} (hC_rem : C_rem = (minColMarks p).erase (smPart p - 1))
    (hA : A ⊆ C_rem) (hB : B ⊆ C_rem) (hU : A ∪ B = C_rem) (ε : ℕ) :
    (p₁.colMarks ∪ insert (smPart p - 1) A) ∪
        (p₂.colMarks ∪ (B ∪ (if ε = 1 then {smPart p - 1} else ∅))) =
      (p₁.colMarks ∪ p₂.colMarks) ∪ minColMarks p := by
  have hsm_p : smPart p - 1 ∈ minColMarks p := sm_sub_one_mem_minColMarks hp_ne
  let C_add := B ∪ (if ε = 1 then {smPart p - 1} else ∅)
  have hC_u : insert (smPart p - 1) A ∪ C_add = minColMarks p := by
    ext c
    simp only [Finset.mem_union, Finset.mem_insert, C_add]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | hcA) | (hcB | hcε))
      · exact hsm_p
      · exact Finset.mem_of_mem_erase (hC_rem ▸ hA hcA)
      · exact Finset.mem_of_mem_erase (hC_rem ▸ hB hcB)
      · split_ifs at hcε with h1
        · rw [Finset.mem_singleton] at hcε; subst hcε; exact hsm_p
        · simp at hcε
    · intro hcp
      by_cases hceq : c = smPart p - 1
      · exact Or.inl (Or.inl hceq)
      · have hc_rem : c ∈ C_rem := hC_rem ▸ Finset.mem_erase.mpr ⟨hceq, hcp⟩
        rw [← hU, Finset.mem_union] at hc_rem
        rcases hc_rem with hcA | hcB
        · exact Or.inl (Or.inr hcA)
        · exact Or.inr (Or.inl hcB)
  calc (p₁.colMarks ∪ insert (smPart p - 1) A) ∪ (p₂.colMarks ∪ C_add)
      = (p₁.colMarks ∪ p₂.colMarks) ∪ (insert (smPart p - 1) A ∪ C_add) := by
        ext c; simp only [Finset.mem_union]; tauto
    _ = (p₁.colMarks ∪ p₂.colMarks) ∪ minColMarks p := by rw [hC_u]

private lemma preimage_lt_fwd_mem (w₁ w₂ : SZWord) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition) (hp_type : mpType p = w)
    (q : MarkedPartition × MarkedPartition)
    (hq : q ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      fun q ↦ smPart q.1 < smPart q.2) :
    let C_rem := (minColMarks p).erase (smPart p - 1)
    let j := (q.2.colMarks ∩ C_rem).card
    let ε := if smPart p - 1 ∈ q.2.colMarks then 1 else 0
    have hp₁_ne : q.1 ≠ ∅ := fun h0 ↦
      hne₁ (by rw [← ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hq).1).1,
        h0, mpType_empty])
    have hp₂_ne : q.2 ≠ ∅ := fun h0 ↦
      hne₂ (by rw [← ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hq).1).2.1,
        h0, mpType_empty])
    have hsm_lt : smPart p < smPart q.2 := by
      have hmem := Finset.mem_filter.mp hq
      have hq_pre := (Set.Finite.mem_toFinset _).mp hmem.1
      have := smPart_phi_eq_min hp₁_ne hp₂_ne
      rw [hq_pre.2.2] at this
      omega
    let hcor := corners_lt_sdiff_erase hp₂_ne hsm_lt fun _ hc ↦ minColMarks_lt_smPart hc
    j ≤ admissibleTrailingZeros w₂ ∧
    ε ≤ min 1 (admissibleTrailingZeros w₂ - j) ∧
    (minColMarks q.1).erase (smPart p - 1) ∈ C_rem.powersetCard (admissibleTrailingZeros w₁) ∧
    q.2.colMarks ∩ C_rem ∈ C_rem.powersetCard j ∧
    (minColMarks q.1).erase (smPart p - 1) ∪ (q.2.colMarks ∩ C_rem) = C_rem ∧
    (dropMinBlock q.1, eraseColMarks q.2 (minColMarks p) hcor) ∈
      (finite_partitionStufflePreimage (admissibleInit w₁)
        (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
          (admissibleTrailingZeros w₂ - j - ε))
        (dropMinBlock p)).toFinset := by
  intro C_rem j ε hp₁_ne hp₂_ne hsm_lt hcor
  have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
  rcases Finset.mem_filter.mp hq with ⟨hq_mem, hlt⟩
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage] at hq_mem
  rcases hq_mem with ⟨hp₁_t, hp₂_t, hphi⟩
  have hsm_eq : smPart q.1 = smPart p := by
    rw [← hphi, smPart_phi_eq_min hp₁_ne hp₂_ne, min_eq_left hlt.le]
  have hmc_eq : minColMarks p = minColMarks q.1 ∪ (q.2.colMarks.filter (· < smPart p)) := by
    rw [← hphi, minColMarks_phi_eq_of_lt hp₁_ne hp₂_ne hlt, hsm_eq, hphi]
  have hmc_sub : minColMarks q.1 ⊆ minColMarks p := fun c hc ↦ by
    rw [hmc_eq]; exact Finset.mem_union_left _ hc
  have hsm1_in : smPart p - 1 ∈ minColMarks q.1 := by
    rw [← hsm_eq]; exact sm_sub_one_mem_minColMarks hp₁_ne
  have hA_in : (minColMarks q.1).erase (smPart p - 1) ∈
      C_rem.powersetCard (admissibleTrailingZeros w₁) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ hmc_sub, ?_⟩
    rw [Finset.card_erase_of_mem hsm1_in, minColMarks_card_of_mpType hp₁_ne, hp₁_t]; rfl
  have hB_in : (q.2.colMarks ∩ C_rem) ∈ C_rem.powersetCard j :=
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩
  have hU : (minColMarks q.1).erase (smPart p - 1) ∪ (q.2.colMarks ∩ C_rem) = C_rem := by
    ext c
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, C_rem]
    refine ⟨?_, ?_⟩
    · rintro (⟨hne_c, hc⟩ | ⟨_, hne_c, hc⟩)
      · exact ⟨hne_c, hmc_sub hc⟩
      · exact ⟨hne_c, hc⟩
    · rintro ⟨hne_c, hc_p⟩
      rw [hmc_eq, Finset.mem_union] at hc_p
      rcases hc_p with hc1 | hc2
      · exact Or.inl ⟨hne_c, hc1⟩
      · exact Or.inr ⟨(Finset.mem_filter.mp hc2).1, hne_c, by
          rw [← hphi, minColMarks_def, colMarks_phi, smPart_phi_eq_min hp₁_ne hp₂_ne,
            min_eq_left hlt.le, hsm_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hc2).1,
            (Finset.mem_filter.mp hc2).2⟩⟩
  have hsub_min2 : (q.2.colMarks ∩ minColMarks p) ⊆ (minColMarks q.2).erase (smPart q.2 - 1) := by
    intro c hc
    rcases Finset.mem_inter.mp hc with ⟨hc2, hcp⟩
    have hlt_c := minColMarks_lt_smPart hcp
    have hlt_q2 : c < smPart q.2 := lt_trans hlt_c (hsm_eq ▸ hlt)
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨hc2, hlt_q2⟩⟩
  have hcard_disj := colMarks_inter_minColMarks_card (q₂ := q.2) hp_ne
  have hle_n2 : (q.2.colMarks ∩ minColMarks p).card ≤ admissibleTrailingZeros w₂ := by
    have hle := Finset.card_le_card hsub_min2
    rw [Finset.card_erase_of_mem (sm_sub_one_mem_minColMarks hp₂_ne),
      minColMarks_card_of_mpType hp₂_ne, hp₂_t] at hle
    omega
  have hj_le : j ≤ admissibleTrailingZeros w₂ := by dsimp only [j, C_rem]; omega
  have hε_le : ε ≤ min 1 (admissibleTrailingZeros w₂ - j) := by
    by_cases hsm : smPart p - 1 ∈ q.2.colMarks
    · simp only [ε, hsm, ↓reduceIte] at hcard_disj ⊢
      dsimp only [j, C_rem] at hle_n2 ⊢
      omega
    · simp only [ε, hsm, ↓reduceIte]
      exact Nat.zero_le _
  refine ⟨hj_le, hε_le, hA_in, hB_in, hU, ?_⟩
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage]
  refine ⟨?_, ?_, ?_⟩
  · rw [mpType_dropMinBlock hp₁_ne, hp₁_t]
  · have hS_lt2 : ∀ c ∈ minColMarks p, c < smPart q.2 := fun c hc ↦
      lt_trans (minColMarks_lt_smPart hc) hsm_lt
    rw [mpType_eraseColMarks_of_lt hp₂_ne hS_lt2 hcor, hp₂_t, hcard_disj]
    change szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
        (admissibleTrailingZeros w₂ - (j + ε)) = _
    rw [Nat.sub_sub]
  · have hdrop_phi := dropMinBlock_phi_of_lt hp₁_ne hp₂_ne hlt
    have heq_erase : eraseColMarks q.2 (q.2.colMarks.filter (· < smPart q.1))
        (corners_lt_sdiff_erase hp₂_ne hlt fun _ h ↦ (Finset.mem_filter.mp h).2) =
        eraseColMarks q.2 (minColMarks p) hcor := by
      apply markedPartitionBlocksEquiv.injective
      refine MarkedPartitionBlockData.ext (by
        change toHorizontalBlocks _ = toHorizontalBlocks _
        rw [toHorizontalBlocks_eraseColMarks, toHorizontalBlocks_eraseColMarks]) ?_
      change q.2.colMarks \ (q.2.colMarks.filter (· < smPart q.1)) = q.2.colMarks \ minColMarks p
      ext c; simp only [Finset.mem_sdiff, Finset.mem_filter, minColMarks_def]
      refine ⟨fun ⟨hc2, hnot⟩ ↦ ⟨hc2, fun ⟨_, hlt_c⟩ ↦ hnot ⟨hc2, hsm_eq.symm ▸ hlt_c⟩⟩,
        fun ⟨hc2, hnot⟩ ↦ ⟨hc2, fun ⟨_, hlt_c⟩ ↦ ?_⟩⟩
      rw [hsm_eq] at hlt_c
      exact hnot ⟨by rw [← hphi, colMarks_phi]; exact Finset.mem_union_right _ hc2, hlt_c⟩
    rw [← heq_erase, ← hdrop_phi, hphi]

private lemma preimage_lt_bwd_mem (w₁ w₂ : SZWord) (hw₁ : IsAdmissibleSZWord w₁)
    (hw₂ : IsAdmissibleSZWord w₂) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition) (hp_type : mpType p = w)
    (hj_eq : admissibleLastPos w₁ = admissibleLastPos w)
    (j ε : ℕ) (A B : Finset ℕ) (q₁ q₂_tilde : MarkedPartition)
    (hj_le : j ≤ admissibleTrailingZeros w₂)
    (hε_le : ε ≤ min 1 (admissibleTrailingZeros w₂ - j))
    (hA_sc : A ∈ ((minColMarks p).erase (smPart p - 1)).powersetCard (admissibleTrailingZeros w₁))
    (hB_sc : B ∈ ((minColMarks p).erase (smPart p - 1)).powersetCard j)
    (hU : A ∪ B = (minColMarks p).erase (smPart p - 1))
    (hq_pre : q₁ ∈ markedPartitionsOfType (admissibleInit w₁) ∧
      q₂_tilde ∈ markedPartitionsOfType
        (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
          (admissibleTrailingZeros w₂ - j - ε)) ∧
      phi q₁ q₂_tilde = dropMinBlock p) :
    have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
    let hne_p := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
    let b_p := (toHorizontalBlocks p).getLast hne_p
    let C_rem := (minColMarks p).erase (smPart p - 1)
    have hgt₁ : ∀ b ∈ toHorizontalBlocks q₁, smPart p < b.len := fun b hb ↦ by
      have hbl : toHorizontalBlocks (dropMinBlock p) =
          mergeHorizontalBlocks (toHorizontalBlocks q₁) (toHorizontalBlocks q₂_tilde) := by
        rw [← hq_pre.2.2, toHorizontalBlocks_phi]
      obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_left
        (toHorizontalBlocks q₁) (toHorizontalBlocks q₂_tilde) hb
      rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
      rw [← hlen]; exact blocks_mem_gt_smPart hb'
    have hA_lt : ∀ c ∈ insert (smPart p - 1) A, c < smPart p := fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hcA
      · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
      · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
          ((Finset.mem_powersetCard.mp hA_sc).1 hcA))
    let p₁ := appendBlockToMP q₁ b_p (lastBlock_len_eq_smPart hp_ne) hgt₁
      (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
    have hq₂_ne : q₂_tilde ≠ ∅ := fun h0 ↦ by
      have ht := mem_markedPartitionsOfType.mp hq_pre.2.1
      rw [h0, mpType_empty] at ht
      have := congrArg wordDepth ht
      rw [wordDepth_one, wordDepth_szSnoc _ (admissibleLastPos_pos hw₂ hne₂)] at this
      omega
    have hq₂_sm : smPart p < smPart q₂_tilde :=
      smPart_gt_of_phi_eq_dropMinBlock hq₂_ne hq_pre.2.2
    let C_add := B ∪ (if ε = 1 then {smPart p - 1} else ∅)
    have hC_add_lt : ∀ c ∈ C_add, c < smPart p := fun c hc ↦ by
      rcases Finset.mem_union.mp hc with hcB | hcε
      · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
          ((Finset.mem_powersetCard.mp hB_sc).1 hcB))
      · split_ifs at hcε with h1
        · rw [Finset.mem_singleton] at hcε; subst hcε
          exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · simp at hcε
    let p₂ := addMinColMarks q₂_tilde hq₂_ne hq₂_sm C_add hC_add_lt
    (p₁, p₂) ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      (fun q ↦ smPart q.1 < smPart q.2) ∧
    p₁ ≠ ∅ ∧ p₂ ≠ ∅ ∧
    (minColMarks p₁).erase (smPart p - 1) = A ∧
    p₂.colMarks ∩ C_rem = B ∧
    (if smPart p - 1 ∈ p₂.colMarks then 1 else 0) = ε ∧
    dropMinBlock p₁ = q₁ ∧
    ∀ (hcor : ∀ b ∈ toHorizontalBlocks p₂, b.len - 1 ∈ p₂.colMarks \ minColMarks p),
      eraseColMarks p₂ (minColMarks p) hcor = q₂_tilde := by
  intro hp_ne hne_p b_p C_rem hgt₁ hA_lt p₁ hq₂_ne hq₂_sm C_add hC_add_lt p₂
  have hq₁_col : ∀ c ∈ q₁.colMarks, smPart p ≤ c := fun c hc ↦ by
    have hmem_p : c ∈ (dropMinBlock p).colMarks := by
      rw [← hq_pre.2.2, colMarks_phi]; exact Finset.mem_union_left _ hc
    rw [colMarks_dropMinBlock] at hmem_p
    exact (Finset.mem_filter.mp hmem_p).2
  have hspec1 := appendBlockToMP_spec q₁ b_p (lastBlock_len_eq_smPart hp_ne) hgt₁ hq₁_col
    (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
  have hspec2 := addMinColMarks_spec q₂_tilde hq₂_ne hq₂_sm C_add hC_add_lt
  have hA_card := Finset.mem_powersetCard.mp hA_sc
  have hB_card := Finset.mem_powersetCard.mp hB_sc
  have hneq_sm : smPart p - 1 ∉ C_rem := Finset.notMem_erase _ _
  have hsm_lt : smPart p₁ < smPart p₂ := by
    rw [hspec1.2.2.2.1, hspec2.2.2.2.1]; exact hq₂_sm
  have hb_p_card : b_p.rowMarks.card = admissibleLastPos w := by
    rw [← hp_type]; exact minBlock_rowMarks_card_of_mpType hp_ne
  have hp₁_t : mpType p₁ = w₁ := by
    have hmt := mpType_appendBlockToMP q₁ b_p (lastBlock_len_eq_smPart hp_ne) hgt₁ hq₁_col
      (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
    rw [mem_markedPartitionsOfType.mp hq_pre.1, hb_p_card, ← hj_eq] at hmt
    have hnot_sm : smPart p - 1 ∉ A := fun hmem ↦ hneq_sm (hA_card.1 hmem)
    rw [Finset.card_insert_of_notMem hnot_sm, hA_card.2, Nat.add_sub_cancel] at hmt
    exact hmt.trans (eq_szSnoc_admissibleInit hw₁ hne₁).symm
  have hq₂_col_ge : ∀ c ∈ q₂_tilde.colMarks, smPart p ≤ c := fun c hc ↦ by
    have hmem_p : c ∈ (dropMinBlock p).colMarks := by
      rw [← hq_pre.2.2, colMarks_phi]; exact Finset.mem_union_right _ hc
    rw [colMarks_dropMinBlock] at hmem_p
    exact (Finset.mem_filter.mp hmem_p).2
  have hdisj_c : Disjoint q₂_tilde.colMarks C_add := Finset.disjoint_left.mpr fun c hc1 hc2 ↦
    absurd (hC_add_lt c hc2) (not_lt_of_ge (hq₂_col_ge c hc1))
  have hp₂_t : mpType p₂ = w₂ := by
    have hmt := mpType_addMinColMarks_disjoint q₂_tilde hq₂_ne hq₂_sm C_add hC_add_lt hdisj_c
    rw [mem_markedPartitionsOfType.mp hq_pre.2.1,
      admissibleInit_szSnoc (admissibleLastPos_pos hw₂ hne₂),
      admissibleLastPos_szSnoc (admissibleLastPos_pos hw₂ hne₂),
      admissibleTrailingZeros_szSnoc (admissibleLastPos_pos hw₂ hne₂)] at hmt
    have hdisj_b : Disjoint B (if ε = 1 then {smPart p - 1} else ∅) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2; split_ifs at hc2 with h1
      · rw [Finset.mem_singleton] at hc2; subst hc2; exact hneq_sm (hB_card.1 hc1)
      · simp at hc2
    have hC_card_eq : C_add.card = j + ε := by
      rw [Finset.card_union_of_disjoint hdisj_b, hB_card.2]
      split_ifs with h1
      · rw [Finset.card_singleton, h1]
      · rw [Finset.card_empty]; omega
    rw [hC_card_eq] at hmt
    have hadd_sub : admissibleTrailingZeros w₂ - j - ε + (j + ε) =
        admissibleTrailingZeros w₂ := by
      have := hj_le; have := hε_le; omega
    rw [hadd_sub] at hmt
    exact hmt.trans (eq_szSnoc_admissibleInit hw₂ hne₂).symm
  have hphi_eq : phi p₁ p₂ = p := by
    have hp_rec := phi_dropMinBlock_minBlock p
    have hgt_q₁ : ∀ b ∈ toHorizontalBlocks q₁, b_p.len < b.len := fun b hb ↦ by
      rw [lastBlock_len_eq_smPart hp_ne]; exact hgt₁ b hb
    have hgt_q₂ : ∀ b ∈ toHorizontalBlocks q₂_tilde, b_p.len < b.len := fun b hb ↦ by
      have hbl_d : toHorizontalBlocks (dropMinBlock p) =
          mergeHorizontalBlocks (toHorizontalBlocks q₁) (toHorizontalBlocks q₂_tilde) := by
        rw [← hq_pre.2.2, toHorizontalBlocks_phi]
      obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_right
        (toHorizontalBlocks q₁) (toHorizontalBlocks q₂_tilde) hb
      rw [← hbl_d, toHorizontalBlocks_dropMinBlock] at hb'
      rw [lastBlock_len_eq_smPart hp_ne, ← hlen]; exact blocks_mem_gt_smPart hb'
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (phi p₁ p₂) = toHorizontalBlocks p
      rw [toHorizontalBlocks_phi, hspec1.1, hspec2.1,
        mergeHorizontalBlocks_append_singleton_left _ _ b_p hgt_q₁ hgt_q₂,
        ← toHorizontalBlocks_phi, hq_pre.2.2, toHorizontalBlocks_dropMinBlock]
      exact List.dropLast_append_getLast hne_p
    · change (phi p₁ p₂).colMarks = p.colMarks
      rw [colMarks_phi, hspec1.2.1, hspec2.2.1]
      have hq_u : q₁.colMarks ∪ q₂_tilde.colMarks = (dropMinBlock p).colMarks := by
        rw [← colMarks_phi, hq_pre.2.2]
      rw [sm_sub_one_mem_union_eq hp_ne rfl hA_card.1 hB_card.1 hU ε, hq_u,
        ← colMarks_minBlock p, ← colMarks_phi, hp_rec]
  have hA_eq : (minColMarks p₁).erase (smPart p - 1) = A := by
    rw [hspec1.2.2.2.2.2]
    exact Finset.erase_insert fun hmem ↦ hneq_sm (hA_card.1 hmem)
  have hB_eq : p₂.colMarks ∩ C_rem = B := by
    rw [hspec2.2.1]; ext c; simp only [Finset.mem_inter, Finset.mem_union, C_add]
    refine ⟨?_, fun hcB ↦ ⟨Or.inr (Or.inl hcB), hB_card.1 hcB⟩⟩
    rintro ⟨hc2 | hcB | hcε, hc_rem⟩
    · exact absurd (minColMarks_lt_smPart (Finset.mem_of_mem_erase hc_rem))
        (not_lt_of_ge (hq₂_col_ge c hc2))
    · exact hcB
    · split_ifs at hcε with h1
      · rw [Finset.mem_singleton] at hcε; subst hcε; exact absurd hc_rem hneq_sm
      · simp at hcε
  have hε_cases : ε = 0 ∨ ε = 1 := by omega
  have hε_eq : (if smPart p - 1 ∈ p₂.colMarks then 1 else 0) = ε := by
    have hmem_sm : smPart p - 1 ∈ p₂.colMarks ↔ ε = 1 := by
      rw [hspec2.2.1]; simp only [Finset.mem_union, C_add]
      refine ⟨?_, fun h1 ↦ Or.inr (Or.inr (by simp [h1]))⟩
      rintro (hc2 | hcB | hcε)
      · exact absurd (Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos)
          (not_lt_of_ge (hq₂_col_ge _ hc2))
      · exact absurd (hB_card.1 hcB) hneq_sm
      · split_ifs at hcε with h1
        · exact h1
        · simp at hcε
    split_ifs with h
    · exact (hmem_sm.mp h).symm
    · rcases hε_cases with h0 | h1
      · exact h0.symm
      · exact absurd (hmem_sm.mpr h1) h
  refine ⟨Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hp₁_t, hp₂_t, hphi_eq⟩,
      hsm_lt⟩,
    hspec1.2.2.1, hspec2.2.2.1, hA_eq, hB_eq, hε_eq, hspec1.2.2.2.2.1, fun hcor ↦ ?_⟩
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (eraseColMarks p₂ (minColMarks p) hcor) =
      toHorizontalBlocks q₂_tilde
    rw [toHorizontalBlocks_eraseColMarks, hspec2.1]
  · change (eraseColMarks p₂ (minColMarks p) hcor).colMarks = q₂_tilde.colMarks
    rw [colMarks_eraseColMarks, hspec2.2.1]
    ext c; simp only [Finset.mem_sdiff, Finset.mem_union, C_add]
    refine ⟨?_, fun hc2 ↦ ⟨Or.inl hc2, fun hcp ↦
      absurd (minColMarks_lt_smPart hcp) (not_lt_of_ge (hq₂_col_ge c hc2))⟩⟩
    rintro ⟨hc2 | hcB | hcε, hnot⟩
    · exact hc2
    · exact absurd (Finset.mem_of_mem_erase (hB_card.1 hcB)) hnot
    · split_ifs at hcε with h1
      · rw [Finset.mem_singleton] at hcε; subst hcε
        exact absurd (sm_sub_one_mem_minColMarks hp_ne) hnot
      · simp at hcε

private lemma preimage_gt_fwd_mem (w₁ w₂ : SZWord) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition) (hp_type : mpType p = w)
    (q : MarkedPartition × MarkedPartition)
    (hq : q ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      fun q ↦ smPart q.2 < smPart q.1) :
    let C_rem := (minColMarks p).erase (smPart p - 1)
    let j := (q.1.colMarks ∩ C_rem).card
    let ε := if smPart p - 1 ∈ q.1.colMarks then 1 else 0
    have hp₁_ne : q.1 ≠ ∅ := fun h0 ↦
      hne₁ (by rw [← ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hq).1).1,
        h0, mpType_empty])
    have hp₂_ne : q.2 ≠ ∅ := fun h0 ↦
      hne₂ (by rw [← ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hq).1).2.1,
        h0, mpType_empty])
    have hsm_lt : smPart p < smPart q.1 := by
      have hmem := Finset.mem_filter.mp hq
      have hq_pre := (Set.Finite.mem_toFinset _).mp hmem.1
      have := smPart_phi_eq_min hp₁_ne hp₂_ne
      rw [hq_pre.2.2] at this
      omega
    let hcor := corners_lt_sdiff_erase hp₁_ne hsm_lt fun _ hc ↦ minColMarks_lt_smPart hc
    j ≤ admissibleTrailingZeros w₁ ∧
    ε ≤ min 1 (admissibleTrailingZeros w₁ - j) ∧
    (minColMarks q.2).erase (smPart p - 1) ∈ C_rem.powersetCard (admissibleTrailingZeros w₂) ∧
    q.1.colMarks ∩ C_rem ∈ C_rem.powersetCard j ∧
    (minColMarks q.2).erase (smPart p - 1) ∪ (q.1.colMarks ∩ C_rem) = C_rem ∧
    (eraseColMarks q.1 (minColMarks p) hcor, dropMinBlock q.2) ∈
      (finite_partitionStufflePreimage
        (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
          (admissibleTrailingZeros w₁ - j - ε))
        (admissibleInit w₂)
        (dropMinBlock p)).toFinset := by
  intro C_rem j ε hp₁_ne hp₂_ne hsm_lt hcor
  have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
  rcases Finset.mem_filter.mp hq with ⟨hq_mem, hlt⟩
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage] at hq_mem
  rcases hq_mem with ⟨hp₁_t, hp₂_t, hphi⟩
  have hsm_eq : smPart q.2 = smPart p := by
    rw [← hphi, smPart_phi_eq_min hp₁_ne hp₂_ne, min_eq_right hlt.le]
  have hmc_eq : minColMarks p = minColMarks q.2 ∪ (q.1.colMarks.filter (· < smPart p)) := by
    rw [← hphi, minColMarks_def, smPart_phi_eq_min hp₁_ne hp₂_ne, min_eq_right hlt.le,
      colMarks_phi, minColMarks_def, hsm_eq]
    ext c; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases h1 : c ∈ q.1.colMarks <;> by_cases h2 : c ∈ q.2.colMarks <;>
      by_cases hc : c < smPart p <;> simp [h1, h2, hc]
  have hmc_sub : minColMarks q.2 ⊆ minColMarks p := fun c hc ↦ by
    rw [hmc_eq]; exact Finset.mem_union_left _ hc
  have hsm2_in : smPart p - 1 ∈ minColMarks q.2 := by
    rw [← hsm_eq]; exact sm_sub_one_mem_minColMarks hp₂_ne
  have hA_in : (minColMarks q.2).erase (smPart p - 1) ∈
      C_rem.powersetCard (admissibleTrailingZeros w₂) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ hmc_sub, ?_⟩
    rw [Finset.card_erase_of_mem hsm2_in, minColMarks_card_of_mpType hp₂_ne, hp₂_t]; rfl
  have hB_in : (q.1.colMarks ∩ C_rem) ∈ C_rem.powersetCard j :=
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩
  have hU : (minColMarks q.2).erase (smPart p - 1) ∪ (q.1.colMarks ∩ C_rem) = C_rem := by
    ext c
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, C_rem]
    refine ⟨?_, ?_⟩
    · rintro (⟨hne_c, hc⟩ | ⟨_, hne_c, hc⟩)
      · exact ⟨hne_c, hmc_sub hc⟩
      · exact ⟨hne_c, hc⟩
    · rintro ⟨hne_c, hc_p⟩
      rw [hmc_eq, Finset.mem_union] at hc_p
      rcases hc_p with hc2 | hc1
      · exact Or.inl ⟨hne_c, hc2⟩
      · exact Or.inr ⟨(Finset.mem_filter.mp hc1).1, hne_c, by
          rw [← hphi, minColMarks_def, colMarks_phi, smPart_phi_eq_min hp₁_ne hp₂_ne,
            min_eq_right hlt.le, hsm_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hc1).1,
            (Finset.mem_filter.mp hc1).2⟩⟩
  have hsub_min1 : (q.1.colMarks ∩ minColMarks p) ⊆ (minColMarks q.1).erase (smPart q.1 - 1) := by
    intro c hc
    rcases Finset.mem_inter.mp hc with ⟨hc1, hcp⟩
    have hlt_c := minColMarks_lt_smPart hcp
    have hlt_q1 : c < smPart q.1 := lt_trans hlt_c (hsm_eq ▸ hlt)
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨hc1, hlt_q1⟩⟩
  have hcard_disj := colMarks_inter_minColMarks_card (q₂ := q.1) hp_ne
  have hle_n1 : (q.1.colMarks ∩ minColMarks p).card ≤ admissibleTrailingZeros w₁ := by
    have hle := Finset.card_le_card hsub_min1
    rw [Finset.card_erase_of_mem (sm_sub_one_mem_minColMarks hp₁_ne),
      minColMarks_card_of_mpType hp₁_ne, hp₁_t] at hle
    omega
  have hj_le : j ≤ admissibleTrailingZeros w₁ := by dsimp only [j, C_rem]; omega
  have hε_le : ε ≤ min 1 (admissibleTrailingZeros w₁ - j) := by
    by_cases hsm : smPart p - 1 ∈ q.1.colMarks
    · simp only [ε, hsm, ↓reduceIte] at hcard_disj ⊢
      dsimp only [j, C_rem] at hle_n1 ⊢
      omega
    · simp only [ε, hsm, ↓reduceIte]
      exact Nat.zero_le _
  refine ⟨hj_le, hε_le, hA_in, hB_in, hU, ?_⟩
  rw [Set.Finite.mem_toFinset, mem_partitionStufflePreimage]
  refine ⟨?_, ?_, ?_⟩
  · have hS_lt1 : ∀ c ∈ minColMarks p, c < smPart q.1 := fun c hc ↦
      lt_trans (minColMarks_lt_smPart hc) hsm_lt
    rw [mpType_eraseColMarks_of_lt hp₁_ne hS_lt1 hcor, hp₁_t, hcard_disj]
    change szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
        (admissibleTrailingZeros w₁ - (j + ε)) = _
    rw [Nat.sub_sub]
  · rw [mpType_dropMinBlock hp₂_ne, hp₂_t]
  · have hdrop_phi := dropMinBlock_phi_of_gt hp₁_ne hp₂_ne hlt
    have heq_erase : eraseColMarks q.1 (q.1.colMarks.filter (· < smPart q.2))
        (corners_lt_sdiff_erase hp₁_ne hlt fun _ h ↦ (Finset.mem_filter.mp h).2) =
        eraseColMarks q.1 (minColMarks p) hcor := by
      apply markedPartitionBlocksEquiv.injective
      refine MarkedPartitionBlockData.ext (by
        change toHorizontalBlocks _ = toHorizontalBlocks _
        rw [toHorizontalBlocks_eraseColMarks, toHorizontalBlocks_eraseColMarks]) ?_
      change q.1.colMarks \ (q.1.colMarks.filter (· < smPart q.2)) = q.1.colMarks \ minColMarks p
      ext c; simp only [Finset.mem_sdiff, Finset.mem_filter, minColMarks_def]
      refine ⟨fun ⟨hc1, hnot⟩ ↦ ⟨hc1, fun ⟨_, hlt_c⟩ ↦ hnot ⟨hc1, hsm_eq.symm ▸ hlt_c⟩⟩,
        fun ⟨hc1, hnot⟩ ↦ ⟨hc1, fun ⟨_, hlt_c⟩ ↦ ?_⟩⟩
      rw [hsm_eq] at hlt_c
      exact hnot ⟨by rw [← hphi, colMarks_phi]; exact Finset.mem_union_left _ hc1, hlt_c⟩
    rw [← heq_erase, ← hdrop_phi, hphi]

private lemma preimage_gt_bwd_mem (w₁ w₂ : SZWord) (hw₁ : IsAdmissibleSZWord w₁)
    (hw₂ : IsAdmissibleSZWord w₂) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition) (hp_type : mpType p = w)
    (hj_eq : admissibleLastPos w₂ = admissibleLastPos w)
    (j ε : ℕ) (A B : Finset ℕ) (q₁_tilde q₂ : MarkedPartition)
    (hj_le : j ≤ admissibleTrailingZeros w₁)
    (hε_le : ε ≤ min 1 (admissibleTrailingZeros w₁ - j))
    (hA_sc : A ∈ ((minColMarks p).erase (smPart p - 1)).powersetCard (admissibleTrailingZeros w₂))
    (hB_sc : B ∈ ((minColMarks p).erase (smPart p - 1)).powersetCard j)
    (hU : A ∪ B = (minColMarks p).erase (smPart p - 1))
    (hq_pre : q₁_tilde ∈ markedPartitionsOfType
        (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
          (admissibleTrailingZeros w₁ - j - ε)) ∧
      q₂ ∈ markedPartitionsOfType (admissibleInit w₂) ∧
      phi q₁_tilde q₂ = dropMinBlock p) :
    have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
    let hne_p := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
    let b_p := (toHorizontalBlocks p).getLast hne_p
    let C_rem := (minColMarks p).erase (smPart p - 1)
    have hgt₂ : ∀ b ∈ toHorizontalBlocks q₂, smPart p < b.len := fun b hb ↦ by
      have hbl : toHorizontalBlocks (dropMinBlock p) =
          mergeHorizontalBlocks (toHorizontalBlocks q₁_tilde) (toHorizontalBlocks q₂) := by
        rw [← hq_pre.2.2, toHorizontalBlocks_phi]
      obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_right
        (toHorizontalBlocks q₁_tilde) (toHorizontalBlocks q₂) hb
      rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
      rw [← hlen]; exact blocks_mem_gt_smPart hb'
    have hA_lt : ∀ c ∈ insert (smPart p - 1) A, c < smPart p := fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hcA
      · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
      · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
          ((Finset.mem_powersetCard.mp hA_sc).1 hcA))
    let p₂ := appendBlockToMP q₂ b_p (lastBlock_len_eq_smPart hp_ne) hgt₂
      (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
    have hq₁_ne : q₁_tilde ≠ ∅ := fun h0 ↦ by
      have ht := mem_markedPartitionsOfType.mp hq_pre.1
      rw [h0, mpType_empty] at ht
      have := congrArg wordDepth ht
      rw [wordDepth_one, wordDepth_szSnoc _ (admissibleLastPos_pos hw₁ hne₁)] at this
      omega
    have hq₁_sm : smPart p < smPart q₁_tilde :=
      smPart_gt_of_phi_eq_dropMinBlock_left hq₁_ne hq_pre.2.2
    let C_add := B ∪ (if ε = 1 then {smPart p - 1} else ∅)
    have hC_add_lt : ∀ c ∈ C_add, c < smPart p := fun c hc ↦ by
      rcases Finset.mem_union.mp hc with hcB | hcε
      · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
          ((Finset.mem_powersetCard.mp hB_sc).1 hcB))
      · split_ifs at hcε with h1
        · rw [Finset.mem_singleton] at hcε; subst hcε
          exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · simp at hcε
    let p₁ := addMinColMarks q₁_tilde hq₁_ne hq₁_sm C_add hC_add_lt
    (p₁, p₂) ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      (fun q ↦ smPart q.2 < smPart q.1) ∧
    p₁ ≠ ∅ ∧ p₂ ≠ ∅ ∧
    (minColMarks p₂).erase (smPart p - 1) = A ∧
    p₁.colMarks ∩ C_rem = B ∧
    (if smPart p - 1 ∈ p₁.colMarks then 1 else 0) = ε ∧
    dropMinBlock p₂ = q₂ ∧
    ∀ (hcor : ∀ b ∈ toHorizontalBlocks p₁, b.len - 1 ∈ p₁.colMarks \ minColMarks p),
      eraseColMarks p₁ (minColMarks p) hcor = q₁_tilde := by
  intro hp_ne hne_p b_p C_rem hgt₂ hA_lt p₂ hq₁_ne hq₁_sm C_add hC_add_lt p₁
  have hq₂_col : ∀ c ∈ q₂.colMarks, smPart p ≤ c := fun c hc ↦ by
    have hmem_p : c ∈ (dropMinBlock p).colMarks := by
      rw [← hq_pre.2.2, colMarks_phi]; exact Finset.mem_union_right _ hc
    rw [colMarks_dropMinBlock] at hmem_p
    exact (Finset.mem_filter.mp hmem_p).2
  have hspec2 := appendBlockToMP_spec q₂ b_p (lastBlock_len_eq_smPart hp_ne) hgt₂ hq₂_col
    (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
  have hspec1 := addMinColMarks_spec q₁_tilde hq₁_ne hq₁_sm C_add hC_add_lt
  have hA_card := Finset.mem_powersetCard.mp hA_sc
  have hB_card := Finset.mem_powersetCard.mp hB_sc
  have hneq_sm : smPart p - 1 ∉ C_rem := Finset.notMem_erase _ _
  have hsm_lt : smPart p₂ < smPart p₁ := by
    rw [hspec2.2.2.2.1, hspec1.2.2.2.1]; exact hq₁_sm
  have hb_p_card : b_p.rowMarks.card = admissibleLastPos w := by
    rw [← hp_type]; exact minBlock_rowMarks_card_of_mpType hp_ne
  have hp₂_t : mpType p₂ = w₂ := by
    have hmt := mpType_appendBlockToMP q₂ b_p (lastBlock_len_eq_smPart hp_ne) hgt₂ hq₂_col
      (insert (smPart p - 1) A) hA_lt (Finset.mem_insert_self _ _)
    rw [mem_markedPartitionsOfType.mp hq_pre.2.1, hb_p_card, ← hj_eq] at hmt
    have hnot_sm : smPart p - 1 ∉ A := fun hmem ↦ hneq_sm (hA_card.1 hmem)
    rw [Finset.card_insert_of_notMem hnot_sm, hA_card.2, Nat.add_sub_cancel] at hmt
    exact hmt.trans (eq_szSnoc_admissibleInit hw₂ hne₂).symm
  have hq₁_col_ge : ∀ c ∈ q₁_tilde.colMarks, smPart p ≤ c := fun c hc ↦ by
    have hmem_p : c ∈ (dropMinBlock p).colMarks := by
      rw [← hq_pre.2.2, colMarks_phi]; exact Finset.mem_union_left _ hc
    rw [colMarks_dropMinBlock] at hmem_p
    exact (Finset.mem_filter.mp hmem_p).2
  have hdisj_c : Disjoint q₁_tilde.colMarks C_add := Finset.disjoint_left.mpr fun c hc1 hc2 ↦
    absurd (hC_add_lt c hc2) (not_lt_of_ge (hq₁_col_ge c hc1))
  have hp₁_t : mpType p₁ = w₁ := by
    have hmt := mpType_addMinColMarks_disjoint q₁_tilde hq₁_ne hq₁_sm C_add hC_add_lt hdisj_c
    rw [mem_markedPartitionsOfType.mp hq_pre.1,
      admissibleInit_szSnoc (admissibleLastPos_pos hw₁ hne₁),
      admissibleLastPos_szSnoc (admissibleLastPos_pos hw₁ hne₁),
      admissibleTrailingZeros_szSnoc (admissibleLastPos_pos hw₁ hne₁)] at hmt
    have hdisj_b : Disjoint B (if ε = 1 then {smPart p - 1} else ∅) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2; split_ifs at hc2 with h1
      · rw [Finset.mem_singleton] at hc2; subst hc2; exact hneq_sm (hB_card.1 hc1)
      · simp at hc2
    have hC_card_eq : C_add.card = j + ε := by
      rw [Finset.card_union_of_disjoint hdisj_b, hB_card.2]
      split_ifs with h1
      · rw [Finset.card_singleton, h1]
      · rw [Finset.card_empty]; omega
    rw [hC_card_eq] at hmt
    have hadd_sub : admissibleTrailingZeros w₁ - j - ε + (j + ε) =
        admissibleTrailingZeros w₁ := by
      have := hj_le; have := hε_le; omega
    rw [hadd_sub] at hmt
    exact hmt.trans (eq_szSnoc_admissibleInit hw₁ hne₁).symm
  have hphi_eq : phi p₁ p₂ = p := by
    have hp_rec := phi_dropMinBlock_minBlock p
    have hgt_q₁ : ∀ b ∈ toHorizontalBlocks q₁_tilde, b_p.len < b.len := fun b hb ↦ by
      have hbl_d : toHorizontalBlocks (dropMinBlock p) =
          mergeHorizontalBlocks (toHorizontalBlocks q₁_tilde) (toHorizontalBlocks q₂) := by
        rw [← hq_pre.2.2, toHorizontalBlocks_phi]
      obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_left
        (toHorizontalBlocks q₁_tilde) (toHorizontalBlocks q₂) hb
      rw [← hbl_d, toHorizontalBlocks_dropMinBlock] at hb'
      rw [lastBlock_len_eq_smPart hp_ne, ← hlen]; exact blocks_mem_gt_smPart hb'
    have hgt_q₂ : ∀ b ∈ toHorizontalBlocks q₂, b_p.len < b.len := fun b hb ↦ by
      rw [lastBlock_len_eq_smPart hp_ne]; exact hgt₂ b hb
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (phi p₁ p₂) = toHorizontalBlocks p
      rw [toHorizontalBlocks_phi, hspec1.1, hspec2.1,
        mergeHorizontalBlocks_append_singleton_right _ _ b_p hgt_q₁ hgt_q₂,
        ← toHorizontalBlocks_phi, hq_pre.2.2, toHorizontalBlocks_dropMinBlock]
      exact List.dropLast_append_getLast hne_p
    · change (phi p₁ p₂).colMarks = p.colMarks
      rw [colMarks_phi, hspec1.2.1, hspec2.2.1]
      have hq_u : q₂.colMarks ∪ q₁_tilde.colMarks = (dropMinBlock p).colMarks := by
        rw [Finset.union_comm, ← colMarks_phi, hq_pre.2.2]
      have hsw : (q₁_tilde.colMarks ∪ C_add) ∪ (q₂.colMarks ∪ insert (smPart p - 1) A) =
          (q₂.colMarks ∪ insert (smPart p - 1) A) ∪ (q₁_tilde.colMarks ∪ C_add) := by
        ext c; simp only [Finset.mem_union]; tauto
      rw [hsw, sm_sub_one_mem_union_eq hp_ne rfl hA_card.1 hB_card.1 hU ε]
      rw [hq_u, ← colMarks_minBlock p, ← colMarks_phi, hp_rec]
  have hA_eq : (minColMarks p₂).erase (smPart p - 1) = A := by
    rw [hspec2.2.2.2.2.2]
    exact Finset.erase_insert fun hmem ↦ hneq_sm (hA_card.1 hmem)
  have hB_eq : p₁.colMarks ∩ C_rem = B := by
    rw [hspec1.2.1]; ext c; simp only [Finset.mem_inter, Finset.mem_union, C_add]
    refine ⟨?_, fun hcB ↦ ⟨Or.inr (Or.inl hcB), hB_card.1 hcB⟩⟩
    rintro ⟨hc1 | hcB | hcε, hc_rem⟩
    · exact absurd (minColMarks_lt_smPart (Finset.mem_of_mem_erase hc_rem))
        (not_lt_of_ge (hq₁_col_ge c hc1))
    · exact hcB
    · split_ifs at hcε with h1
      · rw [Finset.mem_singleton] at hcε; subst hcε; exact absurd hc_rem hneq_sm
      · simp at hcε
  have hε_cases : ε = 0 ∨ ε = 1 := by omega
  have hε_eq : (if smPart p - 1 ∈ p₁.colMarks then 1 else 0) = ε := by
    have hmem_sm : smPart p - 1 ∈ p₁.colMarks ↔ ε = 1 := by
      rw [hspec1.2.1]; simp only [Finset.mem_union, C_add]
      refine ⟨?_, fun h1 ↦ Or.inr (Or.inr (by simp [h1]))⟩
      rintro (hc1 | hcB | hcε)
      · exact absurd (Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos)
          (not_lt_of_ge (hq₁_col_ge _ hc1))
      · exact absurd (hB_card.1 hcB) hneq_sm
      · split_ifs at hcε with h1
        · exact h1
        · simp at hcε
    split_ifs with h
    · exact (hmem_sm.mp h).symm
    · rcases hε_cases with h0 | h1
      · exact h0.symm
      · exact absurd (hmem_sm.mpr h1) h
  refine ⟨Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hp₁_t, hp₂_t, hphi_eq⟩,
      hsm_lt⟩,
    hspec1.2.2.1, hspec2.2.2.1, hA_eq, hB_eq, hε_eq, hspec2.2.2.2.2.1, fun hcor ↦ ?_⟩
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (eraseColMarks p₁ (minColMarks p) hcor) =
      toHorizontalBlocks q₁_tilde
    rw [toHorizontalBlocks_eraseColMarks, hspec1.1]
  · change (eraseColMarks p₁ (minColMarks p) hcor).colMarks = q₁_tilde.colMarks
    rw [colMarks_eraseColMarks, hspec1.2.1]
    ext c; simp only [Finset.mem_sdiff, Finset.mem_union, C_add]
    refine ⟨?_, fun hc1 ↦ ⟨Or.inl hc1, fun hcp ↦
      absurd (minColMarks_lt_smPart hcp) (not_lt_of_ge (hq₁_col_ge c hc1))⟩⟩
    rintro ⟨hc1 | hcB | hcε, hnot⟩
    · exact hc1
    · exact absurd (Finset.mem_of_mem_erase (hB_card.1 hcB)) hnot
    · split_ifs at hcε with h1
      · rw [Finset.mem_singleton] at hcε; subst hcε
        exact absurd (sm_sub_one_mem_minColMarks hp_ne) hnot
      · simp at hcε

/-! ### Case < and Case > Bijection Proofs -/

/-- Exact preimage count in the case $\mathrm{sm}(\widehat{p}_1) < \mathrm{sm}(\widehat{p}_2)$. -/
theorem card_preimage_lt (w₁ w₂ : SZWord) (hw₁ : IsAdmissibleSZWord w₁)
    (hw₂ : IsAdmissibleSZWord w₂) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition)
    (hp_type : mpType p = w) :
    ((finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
        fun q ↦ smPart q.1 < smPart q.2).card =
      ∑ j ∈ Finset.Iic (admissibleTrailingZeros w₂),
        ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₂ - j)),
          Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
            intBinom (admissibleTrailingZeros w₁)
              ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                (admissibleTrailingZeros w₁ : ℤ))) *
            partitionStuffleMult (admissibleInit w₁)
              (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
                (admissibleTrailingZeros w₂ - j - ε))
              (dropMinBlock p) *
            kroneckerDelta (admissibleLastPos w₁ = admissibleLastPos w) := by
  by_cases hj_eq : admissibleLastPos w₁ = admissibleLastPos w
  · rw [kroneckerDelta_of_true hj_eq]
    simp_rw [mul_one]
    have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
    let n₁ := admissibleTrailingZeros w₁
    let n₂ := admissibleTrailingZeros w₂
    let n₃ := admissibleTrailingZeros w
    let j₂ := admissibleLastPos w₂
    let w₁' := admissibleInit w₁
    let w₂' := admissibleInit w₂
    let C_rem := (minColMarks p).erase (smPart p - 1)
    have hC_card : C_rem.card = n₃ := by
      rw [Finset.card_erase_of_mem (sm_sub_one_mem_minColMarks hp_ne),
        minColMarks_card_of_mpType hp_ne, hp_type]; omega
    let S_lt := (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      fun q ↦ smPart q.1 < smPart q.2
    let countSet (j ε : ℕ) :=
      (C_rem.powersetCard n₁ ×ˢ C_rem.powersetCard j).filter (fun AB ↦ AB.1 ∪ AB.2 = C_rem) ×ˢ
        (finite_partitionStufflePreimage w₁' (szSnoc w₂' j₂ (n₂ - j - ε))
          (dropMinBlock p)).toFinset
    let idxSet : Finset (ℕ × ℕ) := (Finset.Iic n₂).biUnion fun j ↦
      (Finset.Iic (min 1 (n₂ - j))).image (j, ·)
    let totalFin : Finset ((ℕ × ℕ) × ((Finset ℕ × Finset ℕ) ×
        (MarkedPartition × MarkedPartition))) :=
      idxSet.biUnion fun jε ↦ (countSet jε.1 jε.2).image (jε, ·)
    have hcard_rhs : totalFin.card =
        ∑ j ∈ Finset.Iic n₂, ∑ ε ∈ Finset.Iic (min 1 (n₂ - j)),
          Nat.choose n₃ n₁ * intBinom n₁ ((j : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ))) *
            partitionStuffleMult w₁' (szSnoc w₂' j₂ (n₂ - j - ε)) (dropMinBlock p) := by
      rw [Finset.card_biUnion]
      · have hidx : ∑ jε ∈ idxSet, ((countSet jε.1 jε.2).image (jε, ·)).card =
            ∑ jε ∈ idxSet, (countSet jε.1 jε.2).card :=
          Finset.sum_congr rfl fun jε _ ↦
            Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
        rw [hidx, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [Finset.card_product, card_powersetCard_union_eq, hC_card, partitionStuffleMult_def]
        · intro a _ b _ hab
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
          exact hab (congrArg Prod.fst heq).symm
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hab (congrArg Prod.fst heq).symm
    have hmem_total : ∀ x : (ℕ × ℕ) × ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition)),
        x ∈ totalFin ↔ x.1.1 ∈ Finset.Iic n₂ ∧ x.1.2 ∈ Finset.Iic (min 1 (n₂ - x.1.1)) ∧
          x.2 ∈ countSet x.1.1 x.1.2 := by
      intro x
      simp only [totalFin, idxSet, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨jε, ⟨j, hj, ε, hε, rfl⟩, y, hy, rfl⟩
        exact ⟨hj, hε, hy⟩
      · rintro ⟨hj, hε, hy⟩
        exact ⟨x.1, ⟨x.1.1, hj, x.1.2, hε, rfl⟩, x.2, hy, rfl⟩
    rw [← hcard_rhs]
    let fwdFun (q : MarkedPartition × MarkedPartition) (hq : q ∈ S_lt) :
        ((ℕ × ℕ) × ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition))) :=
      have hmem := Finset.mem_filter.mp hq
      have hq_pre := (Set.Finite.mem_toFinset _).mp hmem.1
      let hp₂_ne : q.2 ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hq_pre.2.1, h0, mpType_empty])
      let hp₁_ne : q.1 ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hq_pre.1, h0, mpType_empty])
      have hsm_lt : smPart p < smPart q.2 := by
        have := smPart_phi_eq_min hp₁_ne hp₂_ne
        rw [hq_pre.2.2] at this
        have := hmem.2; omega
      let hcor := corners_lt_sdiff_erase hp₂_ne hsm_lt fun _ hc ↦ minColMarks_lt_smPart hc
      (((q.2.colMarks ∩ C_rem).card, if smPart p - 1 ∈ q.2.colMarks then 1 else 0),
        (((minColMarks q.1).erase (smPart p - 1), q.2.colMarks ∩ C_rem),
          (dropMinBlock q.1, eraseColMarks q.2 (minColMarks p) hcor)))
    let bwdFun
        (x : (ℕ × ℕ) × ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition)))
        (hx : x ∈ totalFin) : MarkedPartition × MarkedPartition :=
      have hx_tot := (hmem_total x).mp hx
      have hx_cnt := Finset.mem_product.mp hx_tot.2.2
      have hq_pre := (Set.Finite.mem_toFinset _).mp hx_cnt.2
      have hgt₁ : ∀ b ∈ toHorizontalBlocks x.2.2.1, smPart p < b.len := fun b hb ↦ by
        have hbl : toHorizontalBlocks (dropMinBlock p) =
            mergeHorizontalBlocks (toHorizontalBlocks x.2.2.1)
              (toHorizontalBlocks x.2.2.2) := by
          rw [← hq_pre.2.2, toHorizontalBlocks_phi]
        obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_left
          (toHorizontalBlocks x.2.2.1) (toHorizontalBlocks x.2.2.2) hb
        rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
        rw [← hlen]; exact blocks_mem_gt_smPart hb'
      have hA_lt : ∀ c ∈ insert (smPart p - 1) x.2.1.1, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hcA
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
            ((Finset.mem_powersetCard.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hx_cnt.1).1).1).1 hcA))
      let p₁ := appendBlockToMP x.2.2.1
        ((toHorizontalBlocks p).getLast (mt toHorizontalBlocks_eq_nil_iff.mp hp_ne))
        (lastBlock_len_eq_smPart hp_ne) hgt₁ (insert (smPart p - 1) x.2.1.1)
        hA_lt (Finset.mem_insert_self _ _)
      have hq₂_ne : x.2.2.2 ≠ ∅ := fun h0 ↦ by
        have ht := hq_pre.2.1
        rw [h0, mpType_empty] at ht
        have := congrArg wordDepth ht
        rw [wordDepth_one, wordDepth_szSnoc _ (admissibleLastPos_pos hw₂ hne₂)] at this
        omega
      have hq₂_sm : smPart p < smPart x.2.2.2 :=
        smPart_gt_of_phi_eq_dropMinBlock hq₂_ne hq_pre.2.2
      let C_add := x.2.1.2 ∪ (if x.1.2 = 1 then {smPart p - 1} else ∅)
      have hC_add_lt : ∀ c ∈ C_add, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with hcB | hcε
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
            ((Finset.mem_powersetCard.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hx_cnt.1).1).2).1 hcB))
        · split_ifs at hcε with h1
          · rw [Finset.mem_singleton] at hcε; subst hcε
            exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
          · simp at hcε
      let p₂ := addMinColMarks x.2.2.2 hq₂_ne hq₂_sm C_add hC_add_lt
      (p₁, p₂)
    refine Finset.card_bij' fwdFun bwdFun ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hj_le, hε_le, hA_in, hB_in, hU, hmem_d⟩ :=
        preimage_lt_fwd_mem w₁ w₂ hne₁ hne₂ hne p hp_type q hq
      exact (hmem_total _).mpr ⟨Finset.mem_Iic.mpr hj_le, Finset.mem_Iic.mpr hε_le,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA_in, hB_in⟩, hU⟩,
          hmem_d⟩⟩
    · intro x hx
      have hx_tot := (hmem_total x).mp hx
      have hx_cnt := Finset.mem_product.mp hx_tot.2.2
      have hx_ab := Finset.mem_filter.mp hx_cnt.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hx_cnt.2
      exact (preimage_lt_bwd_mem w₁ w₂ hw₁ hw₂ hne₁ hne₂ hne p hp_type hj_eq x.1.1 x.1.2
        x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 (Finset.mem_Iic.mp hx_tot.1)
        (Finset.mem_Iic.mp hx_tot.2.1) (Finset.mem_product.mp hx_ab.1).1
        (Finset.mem_product.mp hx_ab.1).2 hx_ab.2
        ⟨mem_markedPartitionsOfType.mpr hq_pre.1, mem_markedPartitionsOfType.mpr hq_pre.2.1,
          hq_pre.2.2⟩).1
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hlt⟩
      have hq_pre := (Set.Finite.mem_toFinset _).mp hq_mem
      have hp₁_ne : q.1 ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hq_pre.1, h0, mpType_empty])
      have hp₂_ne : q.2 ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hq_pre.2.1, h0, mpType_empty])
      have hne_p := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
      have hne₁_q := mt toHorizontalBlocks_eq_nil_iff.mp hp₁_ne
      have hsm_eq : smPart q.1 = smPart p := by
        rw [← hq_pre.2.2, smPart_phi_eq_min hp₁_ne hp₂_ne, min_eq_left hlt.le]
      have hgt₁ : ∀ b ∈ (toHorizontalBlocks q.1).dropLast,
          ((toHorizontalBlocks q.1).getLast hne₁_q).len < b.len := fun b hb ↦ by
        rw [lastBlock_len_eq_smPart hp₁_ne]; exact blocks_mem_gt_smPart hb
      have hgt₂ : ∀ b ∈ toHorizontalBlocks q.2,
          ((toHorizontalBlocks q.1).getLast hne₁_q).len < b.len := fun b hb ↦ by
        have hsm_le := smPart_le_of_mem_toHorizontalBlocks hp₂_ne hb
        have hsm_lt : smPart q.1 < smPart q.2 := hlt
        rw [lastBlock_len_eq_smPart hp₁_ne]; omega
      have happ₁ : (toHorizontalBlocks q.1).dropLast ++ [(toHorizontalBlocks q.1).getLast hne₁_q] =
          toHorizontalBlocks q.1 := List.dropLast_append_getLast hne₁_q
      have hbl_last : (toHorizontalBlocks q.1).getLast hne₁_q =
          (toHorizontalBlocks p).getLast hne_p := by
        have hbl_p : toHorizontalBlocks p =
            mergeHorizontalBlocks (toHorizontalBlocks q.1).dropLast (toHorizontalBlocks q.2) ++
              [(toHorizontalBlocks q.1).getLast hne₁_q] := by
          rw [← hq_pre.2.2, toHorizontalBlocks_phi]
          conv_lhs => rw [← happ₁]
          exact mergeHorizontalBlocks_append_singleton_left _ _ _ hgt₁ hgt₂
        have hgl : (toHorizontalBlocks p).getLast? =
            some ((toHorizontalBlocks q.1).getLast hne₁_q) := by
          rw [hbl_p, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        rw [List.getLast?_eq_some_getLast hne_p] at hgl
        exact (Option.some.inj hgl).symm
      dsimp only [bwdFun, fwdFun]
      have hcol_ge1 : ∀ c ∈ (dropMinBlock q.1).colMarks, smPart p ≤ c := fun c hc ↦ by
        rw [colMarks_dropMinBlock, hsm_eq] at hc; exact (Finset.mem_filter.mp hc).2
      have hA_lt1 : ∀ c ∈ insert (smPart p - 1) ((minColMarks q.1).erase (smPart p - 1)),
          c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact hsm_eq ▸ minColMarks_lt_smPart (Finset.mem_of_mem_erase hc')
      have hsp1 := appendBlockToMP_spec (dropMinBlock q.1) ((toHorizontalBlocks p).getLast hne_p)
        (lastBlock_len_eq_smPart hp_ne) (fun b hb ↦ by
          rw [toHorizontalBlocks_dropMinBlock] at hb
          rw [← hsm_eq]; exact blocks_mem_gt_smPart hb)
        hcol_ge1 (insert (smPart p - 1) ((minColMarks q.1).erase (smPart p - 1))) hA_lt1
        (Finset.mem_insert_self _ _)
      have hsm_lt2 : smPart p < smPart q.2 := hsm_eq ▸ hlt
      have hcor2 := corners_lt_sdiff_erase hp₂_ne hsm_lt2 fun _ hc ↦ minColMarks_lt_smPart hc
      have hq₂'_ne : eraseColMarks q.2 (minColMarks p) hcor2 ≠ ∅ := by
        intro h0
        have := congrArg toHorizontalBlocks h0
        rw [toHorizontalBlocks_eraseColMarks, toHorizontalBlocks_empty,
          toHorizontalBlocks_eq_nil_iff] at this
        exact hp₂_ne this
      have hq₂'_sm : smPart p < smPart (eraseColMarks q.2 (minColMarks p) hcor2) := by
        rw [smPart_eraseColMarks]; exact hsm_lt2
      let C2 := (q.2.colMarks ∩ C_rem) ∪
        (if (if smPart p - 1 ∈ q.2.colMarks then 1 else 0) = 1 then {smPart p - 1} else ∅)
      have hC2_lt : ∀ c ∈ C2, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with hc' | hcε
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase (Finset.mem_inter.mp hc').2)
        · by_cases hsm : smPart p - 1 ∈ q.2.colMarks
          · simp only [hsm, ↓reduceIte, Finset.mem_singleton] at hcε
            rw [hcε]; exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
          · simp [hsm] at hcε
      have hsp2 := addMinColMarks_spec (eraseColMarks q.2 (minColMarks p) hcor2)
        hq₂'_ne hq₂'_sm C2 hC2_lt
      apply Prod.ext
      · apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ ?_
        · change toHorizontalBlocks (appendBlockToMP _ _ _ _ _ _ _) = toHorizontalBlocks q.1
          rw [hsp1.1, toHorizontalBlocks_dropMinBlock, ← hbl_last, happ₁]
        · change (appendBlockToMP _ _ _ _ _ _ _).colMarks = q.1.colMarks
          rw [hsp1.2.1]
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
        · change toHorizontalBlocks (addMinColMarks _ _ _ _ _) = toHorizontalBlocks q.2
          rw [hsp2.1, toHorizontalBlocks_eraseColMarks]
        · change (addMinColMarks _ _ _ _ _).colMarks = q.2.colMarks
          rw [hsp2.2.1, colMarks_eraseColMarks]
          ext c; simp only [C2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
            C_rem, Finset.mem_erase]
          by_cases hsm2 : smPart p - 1 ∈ q.2.colMarks
          · simp only [hsm2, ↓reduceIte, Finset.mem_singleton]
            refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ h1.elim (fun h2 ↦ h2.1)
                (fun heq ↦ heq ▸ hsm2)),
              fun hc2 ↦ ?_⟩
            by_cases hcp : c ∈ minColMarks p
            · by_cases hceq : c = smPart p - 1
              · exact Or.inr (Or.inr hceq)
              · exact Or.inr (Or.inl ⟨hc2, hceq, hcp⟩)
            · exact Or.inl ⟨hc2, hcp⟩
          · simp only [hsm2, ↓reduceIte, Nat.zero_ne_one, Finset.notMem_empty, or_false]
            refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ h1.1), fun hc2 ↦ ?_⟩
            by_cases hcp : c ∈ minColMarks p
            · exact Or.inr ⟨hc2, fun heq ↦ hsm2 (heq ▸ hc2), hcp⟩
            · exact Or.inl ⟨hc2, hcp⟩
    · intro x hx
      have hx_tot := (hmem_total x).mp hx
      have hx_cnt := Finset.mem_product.mp hx_tot.2.2
      have hx_ab := Finset.mem_filter.mp hx_cnt.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hx_cnt.2
      have hspec := preimage_lt_bwd_mem w₁ w₂ hw₁ hw₂ hne₁ hne₂ hne p hp_type hj_eq
        x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
        (Finset.mem_Iic.mp hx_tot.1) (Finset.mem_Iic.mp hx_tot.2.1)
        (Finset.mem_product.mp hx_ab.1).1 (Finset.mem_product.mp hx_ab.1).2 hx_ab.2
        ⟨mem_markedPartitionsOfType.mpr hq_pre.1, mem_markedPartitionsOfType.mpr hq_pre.2.1,
          hq_pre.2.2⟩
      obtain ⟨hmem_b, hp1_ne, hp2_ne, hA_eq, hB_eq, hε_eq, hq₁_eq, hq₂_eq_fn⟩ := hspec
      dsimp only [fwdFun]
      have hmem_pre_b := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hmem_b).1
      have hsm_lt_b : smPart p < smPart (bwdFun x hx).2 := by
        have hmin_p := smPart_phi_eq_min hp1_ne hp2_ne
        rw [hmem_pre_b.2.2] at hmin_p
        have hlt_b : smPart (bwdFun x hx).1 < smPart (bwdFun x hx).2 :=
          (Finset.mem_filter.mp hmem_b).2
        dsimp only [bwdFun] at hmin_p hlt_b ⊢
        omega
      have hq₂_eq := hq₂_eq_fn
        (corners_lt_sdiff_erase hp2_ne hsm_lt_b fun _ hc ↦ minColMarks_lt_smPart hc)
      have hj_eq_x : ((bwdFun x hx).2.colMarks ∩ C_rem).card = x.1.1 := by
        dsimp only [bwdFun] at hB_eq ⊢
        rw [hB_eq, (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx_ab.1).2).2]
      exact Prod.ext (Prod.ext hj_eq_x hε_eq) (Prod.ext (Prod.ext hA_eq hB_eq)
        (Prod.ext hq₁_eq hq₂_eq))
  · exact card_preimage_lt_zero w₁ w₂ hne₁ hne₂ hne p hp_type hj_eq

/-- Exact preimage count in the case $\mathrm{sm}(\widehat{p}_2) < \mathrm{sm}(\widehat{p}_1)$. -/
theorem card_preimage_gt (w₁ w₂ : SZWord) (hw₁ : IsAdmissibleSZWord w₁)
    (hw₂ : IsAdmissibleSZWord w₂) (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1)
    {w : SZWord} (hne : w ≠ 1) (p : MarkedPartition)
    (hp_type : mpType p = w) :
    ((finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
        fun q ↦ smPart q.2 < smPart q.1).card =
      ∑ j ∈ Finset.Iic (admissibleTrailingZeros w₁),
        ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₁ - j)),
          Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₂) *
            intBinom (admissibleTrailingZeros w₂)
              ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) -
                (admissibleTrailingZeros w₂ : ℤ))) *
            partitionStuffleMult
              (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
                (admissibleTrailingZeros w₁ - j - ε))
              (admissibleInit w₂)
              (dropMinBlock p) *
            kroneckerDelta (admissibleLastPos w₂ = admissibleLastPos w) := by
  by_cases hj_eq : admissibleLastPos w₂ = admissibleLastPos w
  · rw [kroneckerDelta_of_true hj_eq]
    simp_rw [mul_one]
    have hp_ne : p ≠ ∅ := fun h0 ↦ hne (by rw [← hp_type, h0, mpType_empty])
    let n₁ := admissibleTrailingZeros w₁
    let n₂ := admissibleTrailingZeros w₂
    let n₃ := admissibleTrailingZeros w
    let j₁ := admissibleLastPos w₁
    let w₁' := admissibleInit w₁
    let w₂' := admissibleInit w₂
    let C_rem := (minColMarks p).erase (smPart p - 1)
    have hC_card : C_rem.card = n₃ := by
      rw [Finset.card_erase_of_mem (sm_sub_one_mem_minColMarks hp_ne),
        minColMarks_card_of_mpType hp_ne, hp_type]; omega
    let S_gt := (finite_partitionStufflePreimage w₁ w₂ p).toFinset.filter
      fun q ↦ smPart q.2 < smPart q.1
    let countSet (j ε : ℕ) :=
      (C_rem.powersetCard n₂ ×ˢ C_rem.powersetCard j).filter (fun AB ↦ AB.1 ∪ AB.2 = C_rem) ×ˢ
        (finite_partitionStufflePreimage (szSnoc w₁' j₁ (n₁ - j - ε)) w₂'
          (dropMinBlock p)).toFinset
    let idxSet : Finset (ℕ × ℕ) := (Finset.Iic n₁).biUnion fun j ↦
      (Finset.Iic (min 1 (n₁ - j))).image (j, ·)
    let totalFin : Finset ((ℕ × ℕ) × ((Finset ℕ × Finset ℕ) ×
        (MarkedPartition × MarkedPartition))) :=
      idxSet.biUnion fun jε ↦ (countSet jε.1 jε.2).image (jε, ·)
    have hcard_rhs : totalFin.card =
        ∑ j ∈ Finset.Iic n₁, ∑ ε ∈ Finset.Iic (min 1 (n₁ - j)),
          Nat.choose n₃ n₂ * intBinom n₂ ((j : ℤ) - ((n₃ : ℤ) - (n₂ : ℤ))) *
            partitionStuffleMult (szSnoc w₁' j₁ (n₁ - j - ε)) w₂' (dropMinBlock p) := by
      rw [Finset.card_biUnion]
      · have hidx : ∑ jε ∈ idxSet, ((countSet jε.1 jε.2).image (jε, ·)).card =
            ∑ jε ∈ idxSet, (countSet jε.1 jε.2).card :=
          Finset.sum_congr rfl fun jε _ ↦
            Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
        rw [hidx, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [Finset.card_product, card_powersetCard_union_eq, hC_card, partitionStuffleMult_def]
        · intro a _ b _ hab
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
          exact hab (congrArg Prod.fst heq).symm
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hab (congrArg Prod.fst heq).symm
    have hmem_total : ∀ x : (ℕ × ℕ) × ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition)),
        x ∈ totalFin ↔ x.1.1 ∈ Finset.Iic n₁ ∧ x.1.2 ∈ Finset.Iic (min 1 (n₁ - x.1.1)) ∧
          x.2 ∈ countSet x.1.1 x.1.2 := by
      intro x
      simp only [totalFin, idxSet, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨jε, ⟨j, hj, ε, hε, rfl⟩, y, hy, rfl⟩
        exact ⟨hj, hε, hy⟩
      · rintro ⟨hj, hε, hy⟩
        exact ⟨x.1, ⟨x.1.1, hj, x.1.2, hε, rfl⟩, x.2, hy, rfl⟩
    rw [← hcard_rhs]
    let fwdFun (q : MarkedPartition × MarkedPartition) (hq : q ∈ S_gt) :
        ((ℕ × ℕ) × ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition))) :=
      have hmem := Finset.mem_filter.mp hq
      have hq_pre := (Set.Finite.mem_toFinset _).mp hmem.1
      let hp₁_ne : q.1 ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hq_pre.1, h0, mpType_empty])
      let hp₂_ne : q.2 ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hq_pre.2.1, h0, mpType_empty])
      have hsm_lt : smPart p < smPart q.1 := by
        have := smPart_phi_eq_min hp₁_ne hp₂_ne
        rw [hq_pre.2.2] at this
        have := hmem.2; omega
      let hcor := corners_lt_sdiff_erase hp₁_ne hsm_lt fun _ hc ↦ minColMarks_lt_smPart hc
      (((q.1.colMarks ∩ C_rem).card, if smPart p - 1 ∈ q.1.colMarks then 1 else 0),
        (((minColMarks q.2).erase (smPart p - 1), q.1.colMarks ∩ C_rem),
          (eraseColMarks q.1 (minColMarks p) hcor, dropMinBlock q.2)))
    let bwdFun
        (x : (ℕ × ℕ) × ((Finset ℕ × Finset ℕ) × (MarkedPartition × MarkedPartition)))
        (hx : x ∈ totalFin) : MarkedPartition × MarkedPartition :=
      have hx_tot := (hmem_total x).mp hx
      have hx_cnt := Finset.mem_product.mp hx_tot.2.2
      have hq_pre := (Set.Finite.mem_toFinset _).mp hx_cnt.2
      have hgt₂ : ∀ b ∈ toHorizontalBlocks x.2.2.2, smPart p < b.len := fun b hb ↦ by
        have hbl : toHorizontalBlocks (dropMinBlock p) =
            mergeHorizontalBlocks (toHorizontalBlocks x.2.2.1)
              (toHorizontalBlocks x.2.2.2) := by
          rw [← hq_pre.2.2, toHorizontalBlocks_phi]
        obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_right
          (toHorizontalBlocks x.2.2.1) (toHorizontalBlocks x.2.2.2) hb
        rw [← hbl, toHorizontalBlocks_dropMinBlock] at hb'
        rw [← hlen]; exact blocks_mem_gt_smPart hb'
      have hA_lt : ∀ c ∈ insert (smPart p - 1) x.2.1.1, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hcA
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
            ((Finset.mem_powersetCard.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hx_cnt.1).1).1).1 hcA))
      let p₂ := appendBlockToMP x.2.2.2
        ((toHorizontalBlocks p).getLast (mt toHorizontalBlocks_eq_nil_iff.mp hp_ne))
        (lastBlock_len_eq_smPart hp_ne) hgt₂ (insert (smPart p - 1) x.2.1.1)
        hA_lt (Finset.mem_insert_self _ _)
      have hq₁_ne : x.2.2.1 ≠ ∅ := fun h0 ↦ by
        have ht := hq_pre.1
        rw [h0, mpType_empty] at ht
        have := congrArg wordDepth ht
        rw [wordDepth_one, wordDepth_szSnoc _ (admissibleLastPos_pos hw₁ hne₁)] at this
        omega
      have hq₁_sm : smPart p < smPart x.2.2.1 :=
        smPart_gt_of_phi_eq_dropMinBlock_left hq₁_ne hq_pre.2.2
      let C_add := x.2.1.2 ∪ (if x.1.2 = 1 then {smPart p - 1} else ∅)
      have hC_add_lt : ∀ c ∈ C_add, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with hcB | hcε
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase
            ((Finset.mem_powersetCard.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hx_cnt.1).1).2).1 hcB))
        · split_ifs at hcε with h1
          · rw [Finset.mem_singleton] at hcε; subst hcε
            exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
          · simp at hcε
      let p₁ := addMinColMarks x.2.2.1 hq₁_ne hq₁_sm C_add hC_add_lt
      (p₁, p₂)
    refine Finset.card_bij' fwdFun bwdFun ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hj_le, hε_le, hA_in, hB_in, hU, hmem_d⟩ :=
        preimage_gt_fwd_mem w₁ w₂ hne₁ hne₂ hne p hp_type q hq
      exact (hmem_total _).mpr ⟨Finset.mem_Iic.mpr hj_le, Finset.mem_Iic.mpr hε_le,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA_in, hB_in⟩, hU⟩,
          hmem_d⟩⟩
    · intro x hx
      have hx_tot := (hmem_total x).mp hx
      have hx_cnt := Finset.mem_product.mp hx_tot.2.2
      have hx_ab := Finset.mem_filter.mp hx_cnt.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hx_cnt.2
      exact (preimage_gt_bwd_mem w₁ w₂ hw₁ hw₂ hne₁ hne₂ hne p hp_type hj_eq x.1.1 x.1.2
        x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 (Finset.mem_Iic.mp hx_tot.1)
        (Finset.mem_Iic.mp hx_tot.2.1) (Finset.mem_product.mp hx_ab.1).1
        (Finset.mem_product.mp hx_ab.1).2 hx_ab.2
        ⟨mem_markedPartitionsOfType.mpr hq_pre.1, mem_markedPartitionsOfType.mpr hq_pre.2.1,
          hq_pre.2.2⟩).1
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hlt⟩
      have hq_pre := (Set.Finite.mem_toFinset _).mp hq_mem
      have hp₁_ne : q.1 ≠ ∅ := fun h0 ↦ hne₁ (by rw [← hq_pre.1, h0, mpType_empty])
      have hp₂_ne : q.2 ≠ ∅ := fun h0 ↦ hne₂ (by rw [← hq_pre.2.1, h0, mpType_empty])
      have hne_p := mt toHorizontalBlocks_eq_nil_iff.mp hp_ne
      have hne₂_q := mt toHorizontalBlocks_eq_nil_iff.mp hp₂_ne
      have hsm_eq : smPart q.2 = smPart p := by
        rw [← hq_pre.2.2, smPart_phi_eq_min hp₁_ne hp₂_ne, min_eq_right hlt.le]
      have hgt₂ : ∀ b ∈ (toHorizontalBlocks q.2).dropLast,
          ((toHorizontalBlocks q.2).getLast hne₂_q).len < b.len := fun b hb ↦ by
        rw [lastBlock_len_eq_smPart hp₂_ne]; exact blocks_mem_gt_smPart hb
      have hgt₁ : ∀ b ∈ toHorizontalBlocks q.1,
          ((toHorizontalBlocks q.2).getLast hne₂_q).len < b.len := fun b hb ↦ by
        have hsm_le := smPart_le_of_mem_toHorizontalBlocks hp₁_ne hb
        have hsm_lt : smPart q.2 < smPart q.1 := hlt
        rw [lastBlock_len_eq_smPart hp₂_ne]; omega
      have happ₂ : (toHorizontalBlocks q.2).dropLast ++ [(toHorizontalBlocks q.2).getLast hne₂_q] =
          toHorizontalBlocks q.2 := List.dropLast_append_getLast hne₂_q
      have hbl_last : (toHorizontalBlocks q.2).getLast hne₂_q =
          (toHorizontalBlocks p).getLast hne_p := by
        have hbl_p : toHorizontalBlocks p =
            mergeHorizontalBlocks (toHorizontalBlocks q.1) (toHorizontalBlocks q.2).dropLast ++
              [(toHorizontalBlocks q.2).getLast hne₂_q] := by
          rw [← hq_pre.2.2, toHorizontalBlocks_phi]
          conv_lhs => rw [← happ₂]
          exact mergeHorizontalBlocks_append_singleton_right _ _ _ hgt₁ hgt₂
        have hgl : (toHorizontalBlocks p).getLast? =
            some ((toHorizontalBlocks q.2).getLast hne₂_q) := by
          rw [hbl_p, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        rw [List.getLast?_eq_some_getLast hne_p] at hgl
        exact (Option.some.inj hgl).symm
      dsimp only [bwdFun, fwdFun]
      have hsm_lt1 : smPart p < smPart q.1 := hsm_eq ▸ hlt
      have hcor1 := corners_lt_sdiff_erase hp₁_ne hsm_lt1 fun _ hc ↦ minColMarks_lt_smPart hc
      have hq₁'_ne : eraseColMarks q.1 (minColMarks p) hcor1 ≠ ∅ := by
        intro h0
        have := congrArg toHorizontalBlocks h0
        rw [toHorizontalBlocks_eraseColMarks, toHorizontalBlocks_empty,
          toHorizontalBlocks_eq_nil_iff] at this
        exact hp₁_ne this
      have hq₁'_sm : smPart p < smPart (eraseColMarks q.1 (minColMarks p) hcor1) := by
        rw [smPart_eraseColMarks]; exact hsm_lt1
      let C1 := (q.1.colMarks ∩ C_rem) ∪
        (if (if smPart p - 1 ∈ q.1.colMarks then 1 else 0) = 1 then {smPart p - 1} else ∅)
      have hC1_lt : ∀ c ∈ C1, c < smPart p := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with hc' | hcε
        · exact minColMarks_lt_smPart (Finset.mem_of_mem_erase (Finset.mem_inter.mp hc').2)
        · by_cases hsm : smPart p - 1 ∈ q.1.colMarks
          · simp only [hsm, ↓reduceIte, Finset.mem_singleton] at hcε
            rw [hcε]; exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
          · simp [hsm] at hcε
      have hsp1 := addMinColMarks_spec (eraseColMarks q.1 (minColMarks p) hcor1)
        hq₁'_ne hq₁'_sm C1 hC1_lt
      have hcol_ge2 : ∀ c ∈ (dropMinBlock q.2).colMarks, smPart p ≤ c := fun c hc ↦ by
        rw [colMarks_dropMinBlock, hsm_eq] at hc; exact (Finset.mem_filter.mp hc).2
      have hA_lt2 : ∀ c ∈ insert (smPart p - 1) ((minColMarks q.2).erase (smPart p - 1)),
          c < smPart p := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Nat.sub_lt (smPart_pos_iff.mpr hp_ne) Nat.one_pos
        · exact hsm_eq ▸ minColMarks_lt_smPart (Finset.mem_of_mem_erase hc')
      have hsp2 := appendBlockToMP_spec (dropMinBlock q.2) ((toHorizontalBlocks p).getLast hne_p)
        (lastBlock_len_eq_smPart hp_ne) (fun b hb ↦ by
          rw [toHorizontalBlocks_dropMinBlock] at hb
          rw [← hsm_eq]; exact blocks_mem_gt_smPart hb)
        hcol_ge2 (insert (smPart p - 1) ((minColMarks q.2).erase (smPart p - 1))) hA_lt2
        (Finset.mem_insert_self _ _)
      apply Prod.ext
      · apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ ?_
        · change toHorizontalBlocks (addMinColMarks _ _ _ _ _) = toHorizontalBlocks q.1
          rw [hsp1.1, toHorizontalBlocks_eraseColMarks]
        · change (addMinColMarks _ _ _ _ _).colMarks = q.1.colMarks
          rw [hsp1.2.1, colMarks_eraseColMarks]
          ext c; simp only [C1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
            C_rem, Finset.mem_erase]
          by_cases hsm1 : smPart p - 1 ∈ q.1.colMarks
          · simp only [hsm1, ↓reduceIte, Finset.mem_singleton]
            refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ h1.elim (fun h2 ↦ h2.1)
                (fun heq ↦ heq ▸ hsm1)),
              fun hc1 ↦ ?_⟩
            by_cases hcp : c ∈ minColMarks p
            · by_cases hceq : c = smPart p - 1
              · exact Or.inr (Or.inr hceq)
              · exact Or.inr (Or.inl ⟨hc1, hceq, hcp⟩)
            · exact Or.inl ⟨hc1, hcp⟩
          · simp only [hsm1, ↓reduceIte, Nat.zero_ne_one, Finset.notMem_empty, or_false]
            refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ h1.1), fun hc1 ↦ ?_⟩
            by_cases hcp : c ∈ minColMarks p
            · exact Or.inr ⟨hc1, fun heq ↦ hsm1 (heq ▸ hc1), hcp⟩
            · exact Or.inl ⟨hc1, hcp⟩
      · apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ ?_
        · change toHorizontalBlocks (appendBlockToMP _ _ _ _ _ _ _) = toHorizontalBlocks q.2
          rw [hsp2.1, toHorizontalBlocks_dropMinBlock, ← hbl_last, happ₂]
        · change (appendBlockToMP _ _ _ _ _ _ _).colMarks = q.2.colMarks
          rw [hsp2.2.1]
          have hsm2_in : smPart p - 1 ∈ minColMarks q.2 := by
            rw [← hsm_eq]; exact sm_sub_one_mem_minColMarks hp₂_ne
          rw [Finset.insert_erase hsm2_in, colMarks_dropMinBlock, minColMarks_def, hsm_eq]
          ext c; simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hc ↦ hc.elim (fun h ↦ h.1) (fun h ↦ h.1), fun hc ↦ ?_⟩
          rcases lt_or_ge c (smPart p) with hlt_c | hge_c
          · exact Or.inr ⟨hc, hlt_c⟩
          · exact Or.inl ⟨hc, hge_c⟩
    · intro x hx
      have hx_tot := (hmem_total x).mp hx
      have hx_cnt := Finset.mem_product.mp hx_tot.2.2
      have hx_ab := Finset.mem_filter.mp hx_cnt.1
      have hq_pre := (Set.Finite.mem_toFinset _).mp hx_cnt.2
      have hspec := preimage_gt_bwd_mem w₁ w₂ hw₁ hw₂ hne₁ hne₂ hne p hp_type hj_eq
        x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
        (Finset.mem_Iic.mp hx_tot.1) (Finset.mem_Iic.mp hx_tot.2.1)
        (Finset.mem_product.mp hx_ab.1).1 (Finset.mem_product.mp hx_ab.1).2 hx_ab.2
        ⟨mem_markedPartitionsOfType.mpr hq_pre.1, mem_markedPartitionsOfType.mpr hq_pre.2.1,
          hq_pre.2.2⟩
      obtain ⟨hmem_b, hp1_ne, hp2_ne, hA_eq, hB_eq, hε_eq, hq₂_eq, hq₁_eq_fn⟩ := hspec
      dsimp only [fwdFun]
      have hmem_pre_b := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hmem_b).1
      have hsm_lt_b : smPart p < smPart (bwdFun x hx).1 := by
        have hmin_p := smPart_phi_eq_min hp1_ne hp2_ne
        rw [hmem_pre_b.2.2] at hmin_p
        have hlt_b : smPart (bwdFun x hx).2 < smPart (bwdFun x hx).1 :=
          (Finset.mem_filter.mp hmem_b).2
        dsimp only [bwdFun] at hmin_p hlt_b ⊢
        omega
      have hq₁_eq := hq₁_eq_fn
        (corners_lt_sdiff_erase hp1_ne hsm_lt_b fun _ hc ↦ minColMarks_lt_smPart hc)
      have hj_eq_x : ((bwdFun x hx).1.colMarks ∩ C_rem).card = x.1.1 := by
        dsimp only [bwdFun] at hB_eq ⊢
        rw [hB_eq, (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx_ab.1).2).2]
      exact Prod.ext (Prod.ext hj_eq_x hε_eq) (Prod.ext (Prod.ext hA_eq hB_eq)
        (Prod.ext hq₁_eq hq₂_eq))
  · exact card_preimage_gt_zero w₁ w₂ hne₁ hne₂ hne p hp_type hj_eq

end Papers.arxiv_2409_16966
