module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.LastRemainderDeletion
public import Papers.arxiv_2407_16043.PartitionReduce
public import Papers.arxiv_2407_16043.RemainderDiagram

/-!
# Partition-to-Remainder-Diagram Construction and Statistics (`arXiv:2407.16043`)

Associates an extended remainder diagram $\nu^+_s(\lambda)$ to every partition $\lambda \vdash n$
and characterizes its statistics and yellow/green cell coloring via iterated last-remainder
deletions (`rc.tex`).

## Main declarations

- `RemainderDiagram.ofPartitionCell`, `RemainderDiagram.ofPartitionIsYellow`,
  `RemainderDiagram.ofPartition` ($\nu^+_s(\lambda)$).
- `RemainderDiagram.isCompatible_ofPartition`, `RemainderDiagram.outer_of_strictMono_remSeq`
  (`\label{outer}`).
- `RemainderDiagram.rStat_ofPartition`, `RemainderDiagram.cStat_ofPartition`,
  `RemainderDiagram.cStat_ofPartition_of_yellow_eq_empty` (`\label{lem:increasing}`,
  `\label{lem:statistics-remainder-diagram}`).
- `RemainderDiagram.remLastStep`, `RemainderDiagram.mem_yellow_ofPartition_iff_sCellCount_remLast`,
  `RemainderDiagram.mem_green_ofPartition_iff_sCellCount_remLast`.

## Source correspondence

- `Proposition \ref{outer}` (`rc.tex:776-781`): `RemainderDiagram.outer_of_strictMono_remSeq`.
- `Lemma \ref{lem:increasing}` (`rc.tex:809-821`):
  `RemainderDiagram.rStat_ofPartition`, `RemainderDiagram.cStat_ofPartition_of_yellow_eq_empty`.
- `rc.tex:1050-1071`: `RemainderDiagram.ofPartition`,
  `RemainderDiagram.mem_yellow_ofPartition_iff_sCellCount_remLast`,
  `RemainderDiagram.mem_green_ofPartition_iff_sCellCount_remLast`.
- `Lemma \ref{lem:statistics-remainder-diagram}` (`rc.tex:1109-1120`):
  `RemainderDiagram.rStat_ofPartition`, `RemainderDiagram.cStat_ofPartition`.
-/

public section

namespace Papers.arxiv_2407_16043

open YoungDiagram hiding ofPartition transpose

namespace RemainderDiagram

private lemma sort_le_toFinset_eq {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  (List.toFinset_sort (· ≤ ·) (hl.imp fun h ↦ h.ne)).mpr (hl.imp fun h ↦ h.le)

private lemma sum_range_rowLen_sub_succ (D : YoungDiagram) {N : ℕ} (hN : D.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, (D.rowLen i - D.rowLen (i + 1)) = D.rowLen 0 := by
  have htele : ∀ k, ∑ i ∈ Finset.range k, (D.rowLen i - D.rowLen (i + 1)) =
      D.rowLen 0 - D.rowLen k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 := D.rowLen_anti k (k + 1) (Nat.le_succ k)
      have h2 := D.rowLen_anti 0 k (Nat.zero_le k); omega
  rw [htele N, rowLen_eq_zero_of_colLen_le hN, Nat.sub_zero]

private lemma getD_remSeq_eq_mod {s n : ℕ} (lam : Nat.Partition n) {k : ℕ}
    (hk : k < (rowIdxSeq s lam).length) :
    (remSeq s lam).getD k 0 = (partsList lam).getD ((rowIdxSeq s lam).getD k 0) 0 % s := by
  rw [remSeq_eq_map_rowIdxSeq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
    List.getElem_map, ← List.getD_eq_getElem _ 0 hk]

private lemma div_sub_div_of_le {s a b : ℕ} (hs : 0 < s) (hba : b ≤ a) :
    (a - b) / s = if b % s ≤ a % s then a / s - b / s else a / s - b / s - 1 := by
  have ha := Nat.div_add_mod a s; have hb := Nat.div_add_mod b s
  have hdiv_ge := Nat.div_le_div_right (c := s) hba
  have hmul := Nat.mul_le_mul_left s hdiv_ge
  have ha_lt := Nat.mod_lt a hs; have hb_lt := Nat.mod_lt b hs
  split_ifs with hle
  · have heq : a - b = s * (a / s - b / s) + (a % s - b % s) := by
      rw [Nat.mul_sub_left_distrib]; omega
    rw [heq, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : a % s - b % s < s), add_zero]
  · have hq : b / s + 1 ≤ a / s := by
      by_contra! hge; have := Nat.mul_le_mul_left s (by omega : a / s ≤ b / s); omega
    have hmul_sub : s * (a / s) - s * (b / s) = s * (a / s - b / s - 1) + s := by
      conv_lhs => rw [← Nat.mul_sub_left_distrib, show a / s - b / s = a / s - b / s - 1 + 1 by
        omega, mul_add, mul_one]
    have heq : a - b = s * (a / s - b / s - 1) + (s + a % s - b % s) := by omega
    rw [heq, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : s + a % s - b % s < s), add_zero]

private lemma pred_idx_of_pairwise_lt {l : List ℕ} (hl : l.Pairwise (· < ·))
    {k j r : ℕ} (hk : k < l.length) (hj : j < l.length)
    (hk_get : l[k] = r + 1) (hj_get : l[j] = r) : j + 1 = k := by
  have hpw := List.pairwise_iff_getElem.mp hl
  have hjk : j < k := by
    by_contra! hkj; rcases eq_or_lt_of_le hkj with rfl | hlt
    · omega
    · have := hpw k j hk hj hlt; omega
  by_contra hne
  have hj1 : j + 1 < l.length := by omega
  have h1 := hpw j (j + 1) hj hj1 (Nat.lt_succ_self j)
  have h2 := hpw (j + 1) k hj1 hk (by omega)
  omega

/-! ### Partition-to-Remainder-Diagram Construction (`ofPartition`) -/

/-- The `k`-th coloured cell of `ofPartition s lam`, sitting at the end of row
`(rowIdxSeq s lam).getD k 0` of `sReduceYD s lam`. -/
@[expose] def ofPartitionCell (s : ℕ) {n : ℕ} (lam : Nat.Partition n) (k : ℕ) : ℕ × ℕ :=
  let r := (rowIdxSeq s lam).getD k 0
  (r, (sReduceYD s lam).rowLen r)

/-- Explicit unfolding of `RemainderDiagram.ofPartitionCell`. -/
theorem ofPartitionCell_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) (k : ℕ) :
    ofPartitionCell s lam k =
      ((rowIdxSeq s lam).getD k 0, (sReduceYD s lam).rowLen ((rowIdxSeq s lam).getD k 0)) := rfl

/-- Boolean indicator determining whether the `k`-th coloured cell of `ofPartition s lam` is
yellow rather than green. -/
@[expose] def ofPartitionIsYellow (s : ℕ) {n : ℕ} (lam : Nat.Partition n) (k : ℕ) : Bool :=
  decide (0 < k ∧ (remSeq s lam).getD (k - 1) 0 ≥ (remSeq s lam).getD k 0 ∧
    (rowIdxSeq s lam).getD (k - 1) 0 + 1 = (rowIdxSeq s lam).getD k 0)

/-- Explicit unfolding of `RemainderDiagram.ofPartitionIsYellow`. -/
theorem ofPartitionIsYellow_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) (k : ℕ) :
    ofPartitionIsYellow s lam k = decide (0 < k ∧
      (remSeq s lam).getD (k - 1) 0 ≥ (remSeq s lam).getD k 0 ∧
      (rowIdxSeq s lam).getD (k - 1) 0 + 1 = (rowIdxSeq s lam).getD k 0) := rfl

private lemma rowIdxSeq_zero_eq_range {n : ℕ} (lam : Nat.Partition n) :
    rowIdxSeq 0 lam = List.range (partsList lam).length := by
  rw [rowIdxSeq_def, List.filter_eq_self]
  intro i hi
  have hi_lt : i < (partsList lam).length := List.mem_range.mp hi
  have hpos := pos_of_mem_partsList (List.getElem_mem hi_lt)
  rw [List.getD_eq_getElem _ _ hi_lt]
  simpa using hpos.ne'

/-- Extended remainder diagram $\nu^+_s(\lambda)$ associated with a partition $\lambda \vdash n$. -/
def ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : RemainderDiagram where
  interior := sReduceYD s lam
  green := ((Finset.range (rowIdxSeq s lam).length).filter
    fun k ↦ !ofPartitionIsYellow s lam k).image (ofPartitionCell s lam)
  yellow := ((Finset.range (rowIdxSeq s lam).length).filter
    fun k ↦ ofPartitionIsYellow s lam k).image (ofPartitionCell s lam)
  green_mem_addables := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true'] at hk
    rcases hk with ⟨hk, hnot⟩
    have hr_mem : (rowIdxSeq s lam).getD k 0 ∈ rowIdxSeq s lam := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨hr_len, hr_nd⟩ := mem_rowIdxSeq.mp hr_mem
    rw [ofPartitionCell_def, isAddable_iff_rowLen]
    refine ⟨rfl, fun r' hr' ↦ ?_⟩
    rw [rowLen_sReduceYD, rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList,
      rowLen_ofPartition_eq_getD_partsList]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hidx0 := rowIdxSeq_zero_eq_range lam
      have hk_lt' : k < (List.range (partsList lam).length).length := hidx0 ▸ hk
      have hk_eq : (rowIdxSeq 0 lam).getD k 0 = k := by
        rw [hidx0, List.getD_eq_getElem _ _ hk_lt', List.getElem_range]
      have hk_pos : 0 < k := by omega
      have hk1_lt' : k - 1 < (List.range (partsList lam).length).length := by
        rw [List.length_range] at hk_lt' ⊢; omega
      have hprev_idx : (rowIdxSeq 0 lam).getD (k - 1) 0 + 1 = (rowIdxSeq 0 lam).getD k 0 := by
        rw [hidx0, List.getD_eq_getElem _ _ hk1_lt', List.getD_eq_getElem _ _ hk_lt',
          List.getElem_range, List.getElem_range]; omega
      have hprev_rem : (remSeq 0 lam).getD (k - 1) 0 ≥ (remSeq 0 lam).getD k 0 := by
        rw [remSeq_zero]; exact partsList_antitone_getD lam (by omega)
      have htrue : ofPartitionIsYellow 0 lam k = true := by
        rw [ofPartitionIsYellow_def, decide_eq_true_eq]; exact ⟨hk_pos, hprev_rem, hprev_idx⟩
      exact absurd (hnot.symm.trans htrue) Bool.false_ne_true
    · set a := (partsList lam).getD r' 0
      set b := (partsList lam).getD ((rowIdxSeq s lam).getD k 0) 0
      have hba : b ≤ a := partsList_antitone_getD lam (by omega)
      have hb_pos : 0 < b % s := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hr_nd)
      have hlt_mod : a % s < b % s → b / s < a / s := fun hmod ↦ by
        have ha_div := Nat.div_add_mod a s; have hb_div := Nat.div_add_mod b s
        by_contra! hge; have := Nat.mul_le_mul_left s hge; omega
      by_cases hd_prev : s ∣ a
      · exact hlt_mod (by rw [Nat.mod_eq_zero_of_dvd hd_prev]; exact hb_pos)
      · obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp (mem_rowIdxSeq.mpr ⟨by omega, hd_prev⟩)
        have hjk1 := pred_idx_of_pairwise_lt (pairwise_lt_rowIdxSeq s lam) hk hj
          (by rw [← List.getD_eq_getElem _ 0 hk]; exact hr') hgetj
        have hprev_idx : (rowIdxSeq s lam).getD (k - 1) 0 + 1 = (rowIdxSeq s lam).getD k 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), hr']
          simp only [show k - 1 = j by omega, hgetj]
        have hrem_lt : (remSeq s lam).getD (k - 1) 0 < (remSeq s lam).getD k 0 := by
          rw [ofPartitionIsYellow_def, decide_eq_false_iff_not] at hnot
          by_contra! hge; exact hnot ⟨by omega, hge, hprev_idx⟩
        have hidx_prev : (rowIdxSeq s lam).getD (k - 1) 0 = r' := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [show k - 1 = j by omega, hgetj]
        have hrem_prev := getD_remSeq_eq_mod (s := s) lam (k := k - 1) (by omega)
        rw [hidx_prev] at hrem_prev
        rw [hrem_prev, getD_remSeq_eq_mod (s := s) lam hk] at hrem_lt
        exact hlt_mod hrem_lt
  yellow_notMem := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
    rw [ofPartitionCell_def, mem_iff_lt_rowLen]; exact lt_irrefl _
  yellow_snd_eq_rowLen := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩; rfl
  yellow_fst_pos := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, ofPartitionIsYellow_def,
      decide_eq_true_eq] at hk
    have hstep := hk.2.2.2; rw [ofPartitionCell_def]; dsimp only; omega
  yellow_prev_coloured := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, ofPartitionIsYellow_def,
      decide_eq_true_eq] at hk
    rcases hk with ⟨hk_lt, hk_pos, _, hprev⟩
    rw [show (ofPartitionCell s lam k).1 - 1 = (rowIdxSeq s lam).getD (k - 1) 0 by
      rw [ofPartitionCell_def]; dsimp only; omega]
    have hprev_lt : k - 1 ∈ Finset.range (rowIdxSeq s lam).length :=
      Finset.mem_range.mpr (by omega)
    by_cases hy : ofPartitionIsYellow s lam (k - 1)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨k - 1, Finset.mem_filter.mpr ⟨hprev_lt, hy⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨k - 1, Finset.mem_filter.mpr ⟨hprev_lt, by simp [hy]⟩, rfl⟩)
  green_yellow_disjoint := by
    rw [Finset.disjoint_left]; intro c hg hy
    rcases Finset.mem_image.mp hg with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, hk₂, heq⟩
    simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true'] at hk₁ hk₂
    have hfst := congrArg Prod.fst heq
    rw [ofPartitionCell_def, ofPartitionCell_def] at hfst; dsimp only at hfst
    rw [List.getD_eq_getElem _ _ hk₂.1, List.getD_eq_getElem _ _ hk₁.1] at hfst
    have hk_eq := (pairwise_lt_rowIdxSeq s lam).nodup.getElem_inj_iff.mp hfst
    subst hk_eq; simp [hk₁.2] at hk₂

@[simp, grind =]
theorem interior_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).interior = sReduceYD s lam := by rfl

/-- The green cells of `ofPartition s lam`. -/
theorem green_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).green = ((Finset.range (rowIdxSeq s lam).length).filter
      fun k ↦ !ofPartitionIsYellow s lam k).image (ofPartitionCell s lam) := by rfl

/-- The yellow cells of `ofPartition s lam`. -/
theorem yellow_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).yellow = ((Finset.range (rowIdxSeq s lam).length).filter
      fun k ↦ ofPartitionIsYellow s lam k).image (ofPartitionCell s lam) := by rfl

private lemma mem_green_ofPartition_iff (s : ℕ) {n : ℕ} (lam : Nat.Partition n) {c : ℕ × ℕ} :
    c ∈ (ofPartition s lam).green ↔
      ∃ k < (rowIdxSeq s lam).length,
        ofPartitionIsYellow s lam k = false ∧ ofPartitionCell s lam k = c := by
  rw [green_ofPartition]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Bool.not_eq_true']
  exact ⟨fun ⟨k, hk, hc⟩ ↦ ⟨k, hk.1, hk.2, hc⟩, fun ⟨k, hk1, hk2, hc⟩ ↦ ⟨k, ⟨hk1, hk2⟩, hc⟩⟩

private lemma mem_yellow_ofPartition_iff (s : ℕ) {n : ℕ} (lam : Nat.Partition n) {c : ℕ × ℕ} :
    c ∈ (ofPartition s lam).yellow ↔
      ∃ k < (rowIdxSeq s lam).length,
        ofPartitionIsYellow s lam k = true ∧ ofPartitionCell s lam k = c := by
  rw [yellow_ofPartition]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨k, hk, hc⟩ ↦ ⟨k, hk.1, hk.2, hc⟩, fun ⟨k, hk1, hk2, hc⟩ ↦ ⟨k, ⟨hk1, hk2⟩, hc⟩⟩

/-- Membership characterization for coloured cells of `ofPartition s lam`. -/
theorem mem_coloured_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) {c : ℕ × ℕ} :
    c ∈ (ofPartition s lam).coloured ↔
      ∃ k < (rowIdxSeq s lam).length, ofPartitionCell s lam k = c := by
  rw [mem_coloured, mem_green_ofPartition_iff, mem_yellow_ofPartition_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨k, hk, _, hc⟩ ↦ ⟨k, hk, hc⟩) fun ⟨k, hk, _, hc⟩ ↦ ⟨k, hk, hc⟩,
    ?_⟩
  rintro ⟨k, hk, rfl⟩
  cases hy : ofPartitionIsYellow s lam k
  · exact .inl ⟨k, hk, hy, rfl⟩
  · exact .inr ⟨k, hk, hy, rfl⟩

@[simp, grind =]
theorem colouredRows_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).colouredRows = (rowIdxSeq s lam).toFinset := by
  ext r; rw [mem_colouredRows, mem_coloured_ofPartition, List.mem_toFinset]
  constructor
  · rintro ⟨k, hk, hcell⟩
    have hfst := congrArg Prod.fst hcell
    rw [ofPartitionCell_def] at hfst; dsimp only at hfst; rw [List.getD_eq_getElem _ _ hk] at hfst
    exact hfst ▸ List.getElem_mem hk
  · intro hr; obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hr
    exact ⟨k, hk, by
      rw [ofPartitionCell_def, interior_ofPartition, List.getD_eq_getElem _ _ hk, hget]⟩

@[simp, grind =]
theorem colouredRowsList_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).colouredRowsList = rowIdxSeq s lam := by
  rw [colouredRowsList_def, colouredRows_ofPartition]
  exact sort_le_toFinset_eq (pairwise_lt_rowIdxSeq s lam)

@[simp, grind =]
theorem coloured_card_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).coloured.card = (remSeq s lam).length := by
  rw [← length_colouredRowsList, colouredRowsList_ofPartition, length_rowIdxSeq]

/-- `ofPartition s lam` is compatible with `remSeq s lam`. -/
theorem isCompatible_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).IsCompatible (remSeq s lam) := by
  rw [isCompatible_def, coloured_card_ofPartition]
  refine ⟨rfl, fun k hk ↦ ?_⟩
  simp only [colouredRowsList_ofPartition] at hk ⊢
  rw [mem_yellow_ofPartition_iff]; constructor
  · rintro ⟨j, hj, hy, hcell⟩
    have hfst := congrArg Prod.fst hcell
    rw [ofPartitionCell_def] at hfst; dsimp only at hfst; rw [List.getD_eq_getElem _ _ hj] at hfst
    have hjk := (pairwise_lt_rowIdxSeq s lam).nodup.getElem_inj_iff.mp hfst
    subst hjk
    rwa [ofPartitionIsYellow_def, decide_eq_true_eq, List.getD_eq_getElem _ _ hk] at hy
  · intro hcond
    exact ⟨k, hk, by rwa [ofPartitionIsYellow_def, decide_eq_true_eq, List.getD_eq_getElem _ _ hk],
      by rw [ofPartitionCell_def, List.getD_eq_getElem _ _ hk]; rfl⟩

/-- Outer-corner property: when `remSeq s lam` is strictly increasing,
`(ofPartition s lam).yellow = ∅` and all remainder cells are addable to `sReduceYD s lam`. -/
theorem outer_of_strictMono_remSeq {s n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    (ofPartition s lam).yellow = ∅ ∧
      ∀ c ∈ (ofPartition s lam).coloured, (sReduceYD s lam).IsAddable c := by
  have hy : (ofPartition s lam).yellow = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
    obtain ⟨k, hk, hcond, _⟩ := (mem_yellow_ofPartition_iff s lam).mp hc
    rw [ofPartitionIsYellow_def, decide_eq_true_eq] at hcond
    have hk_rem : k < (remSeq s lam).length := by rwa [← length_rowIdxSeq]
    have hlt := List.pairwise_iff_getElem.mp hinc (k - 1) k (by omega) hk_rem (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk_rem] at hcond; omega
  refine ⟨hy, fun c hc ↦ ?_⟩
  rw [mem_coloured, hy] at hc
  exact (ofPartition s lam).green_mem_addables c (hc.resolve_right (Finset.notMem_empty c))

/-- The full diagram of `ofPartition s lam` has the same number of rows as `lam`. -/
theorem colLen_zero_fullDiagram_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).fullDiagram.colLen 0 = lam.parts.card := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_fullDiagram_iff_mem_interior_or_coloured, interior_ofPartition,
    mem_iff_lt_rowLen, rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList]
  constructor
  · rintro (hi | hcol)
    · by_contra! hle; rw [← length_partsList lam] at hle
      rw [List.getD_eq_default _ _ hle, Nat.zero_div] at hi; exact (Nat.lt_irrefl 0 hi).elim
    · have hi_mem : i ∈ rowIdxSeq s lam := by
        rw [← List.mem_toFinset, ← colouredRows_ofPartition, mem_colouredRows]
        rwa [← snd_eq_rowLen_of_mem_coloured hcol]
      rw [← length_partsList lam]; exact (mem_rowIdxSeq.mp hi_mem).1
  · intro hi; rw [← length_partsList lam] at hi
    by_cases hdvd : s ∣ (partsList lam).getD i 0
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · have hpos := lam.parts_pos (mem_partsList.mp (List.getElem_mem hi))
        rw [List.getD_eq_getElem _ _ hi] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) hpos.ne'
      · have hpos := lam.parts_pos (mem_partsList.mp (List.getElem_mem hi))
        rw [← List.getD_eq_getElem _ 0 hi] at hpos
        exact .inl (Nat.div_pos (Nat.le_of_dvd hpos hdvd) hs)
    · have hsnd := mem_colouredRows.mp (by
        rw [colouredRows_ofPartition, List.mem_toFinset]
        exact mem_rowIdxSeq.mpr ⟨hi, hdvd⟩)
      by_cases h0 : 0 < (partsList lam).getD i 0 / s
      · exact .inl h0
      · have hz : (ofPartition s lam).interior.rowLen i = 0 := by
          rw [interior_ofPartition, rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList]
          exact Nat.eq_zero_of_not_pos h0
        rw [hz] at hsnd; exact .inr hsnd

/-- Row-count formula: `rStat (ofPartition s lam) = partDivCount s lam`. -/
theorem rStat_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).rStat = partDivCount s lam := by
  have h1 := (ofPartition s lam).rStat_add_coloured_card
  rw [colLen_zero_fullDiagram_ofPartition, coloured_card_ofPartition] at h1
  have h2 := partDivCount_add_length_remSeq s lam
  omega

private lemma row_diff_ofPartition {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) (i : ℕ) :
    ((YoungDiagram.ofPartition lam).rowLen i - (YoungDiagram.ofPartition lam).rowLen (i + 1)) / s +
        (if i ∈ (ofPartition s lam).colouredRows then 1 else 0) =
      ((ofPartition s lam).fullDiagram.rowLen i -
          (ofPartition s lam).fullDiagram.rowLen (i + 1)) +
        if (i + 1, (ofPartition s lam).interior.rowLen (i + 1)) ∈ (ofPartition s lam).yellow then 1
        else 0 := by
  obtain ⟨a, ha⟩ : ∃ a, (YoungDiagram.ofPartition lam).rowLen i = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (YoungDiagram.ofPartition lam).rowLen (i + 1) = b := ⟨_, rfl⟩
  have hba : b ≤ a := ha ▸ hb ▸ (YoungDiagram.ofPartition lam).rowLen_anti i (i + 1) (Nat.le_succ i)
  have hcol_mod : ∀ j, j ∈ (ofPartition s lam).colouredRows ↔
      0 < (YoungDiagram.ofPartition lam).rowLen j % s := fun j ↦ by
    rw [colouredRows_ofPartition, List.mem_toFinset, mem_rowIdxSeq,
      rowLen_ofPartition_eq_getD_partsList]
    refine ⟨fun h ↦ Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h.2), fun h ↦ ⟨?_, fun hd ↦
      h.ne' (Nat.mod_eq_zero_of_dvd hd)⟩⟩
    by_contra! hle; rw [List.getD_eq_default _ _ hle, Nat.zero_mod] at h; exact (Nat.lt_irrefl 0 h)
  have hyel_iff : (i + 1, (ofPartition s lam).interior.rowLen (i + 1)) ∈
        (ofPartition s lam).yellow ↔
      i ∈ (ofPartition s lam).colouredRows ∧ i + 1 ∈ (ofPartition s lam).colouredRows ∧
        b % s ≤ a % s := by
    constructor
    · intro hy
      have hprev := (ofPartition s lam).yellow_prev_coloured _ hy
      rw [← coloured_def, show i + 1 - 1 = i by omega, ← mem_colouredRows] at hprev
      have hi1 : i + 1 ∈ (ofPartition s lam).colouredRows :=
        mem_colouredRows.mpr (mem_coloured.mpr (.inr hy))
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hi1)
      have hiff := ((isCompatible_def (ofPartition s lam) (remSeq s lam)).mp
        (isCompatible_ofPartition s lam)).2 k hk
      dsimp only at hiff; rw [hget] at hiff
      obtain ⟨hk_pos, hge, hprev_k⟩ := hiff.mp hy
      have hk_lt : k < (rowIdxSeq s lam).length := (colouredRowsList_ofPartition s lam) ▸ hk
      have hidx_k : (rowIdxSeq s lam).getD k 0 = i + 1 := by
        rw [← colouredRowsList_ofPartition, List.getD_eq_getElem _ _ hk]; exact hget
      have hidx_p : (rowIdxSeq s lam).getD (k - 1) 0 = i := by
        rw [← colouredRowsList_ofPartition]; omega
      have hk1 := getD_remSeq_eq_mod (s := s) lam hk_lt
      have hp1 := getD_remSeq_eq_mod (s := s) lam (k := k - 1) (by omega)
      rw [hidx_k, ← rowLen_ofPartition_eq_getD_partsList, hb] at hk1
      rw [hidx_p, ← rowLen_ofPartition_eq_getD_partsList, ha] at hp1
      exact ⟨hprev, hi1, hk1 ▸ hp1 ▸ hge⟩
    · rintro ⟨hi_col, hi1_col, hle⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hi1_col)
      obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hi_col)
      have hjk1 := pred_idx_of_pairwise_lt (ofPartition s lam).colouredRowsList_pairwise_lt
        hk hj hget hgetj
      have hiff := ((isCompatible_def (ofPartition s lam) (remSeq s lam)).mp
        (isCompatible_ofPartition s lam)).2 k hk
      dsimp only at hiff; rw [hget] at hiff
      have hprev_idx : (ofPartition s lam).colouredRowsList.getD (k - 1) 0 = i := by
        rw [List.getD_eq_getElem _ _ (by omega)]; simp only [show k - 1 = j by omega, hgetj]
      refine hiff.mpr ⟨by omega, ?_, by rw [hprev_idx]⟩
      have hk_lt : k < (rowIdxSeq s lam).length := (colouredRowsList_ofPartition s lam) ▸ hk
      have hk1 := getD_remSeq_eq_mod (s := s) lam hk_lt
      have hp1 := getD_remSeq_eq_mod (s := s) lam (k := k - 1) (by omega)
      rw [← colouredRowsList_ofPartition, List.getD_eq_getElem _ _ hk, hget,
        ← rowLen_ofPartition_eq_getD_partsList, hb] at hk1
      rw [← colouredRowsList_ofPartition, hprev_idx,
        ← rowLen_ofPartition_eq_getD_partsList, ha] at hp1
      rwa [hp1, hk1]
  have hdiv_ge : (b / s ≤ a / s) ∧ (a % s < b % s → b / s + 1 ≤ a / s) := by
    refine ⟨Nat.div_le_div_right hba, fun hlt ↦ ?_⟩
    have ha_div := Nat.div_add_mod a s; have hb_div := Nat.div_add_mod b s
    by_contra! hle; have := Nat.mul_le_mul_left s (by omega : a / s ≤ b / s); omega
  have hrf : ∀ j, (ofPartition s lam).fullDiagram.rowLen j =
      (YoungDiagram.ofPartition lam).rowLen j / s +
        if j ∈ (ofPartition s lam).colouredRows then 1 else 0 := fun j ↦ by
    rw [RemainderDiagram.rowLen_fullDiagram, interior_ofPartition, rowLen_sReduceYD]
  rw [hrf i, hrf (i + 1), ha, hb, div_sub_div_of_le hs hba]
  have hca := ha ▸ hcol_mod i; have hcb := hb ▸ hcol_mod (i + 1)
  by_cases hi : i ∈ (ofPartition s lam).colouredRows <;>
    by_cases hi1 : i + 1 ∈ (ofPartition s lam).colouredRows <;> simp only [hi, hi1, ↓reduceIte]
  · by_cases hle : b % s ≤ a % s
    · have hy := hyel_iff.mpr ⟨hi, hi1, hle⟩; simp only [hle, ↓reduceIte, hy]; omega
    · have hy : (i + 1, (ofPartition s lam).interior.rowLen (i + 1)) ∉ (ofPartition s lam).yellow :=
        fun h ↦ hle (hyel_iff.mp h).2.2
      have hq := hdiv_ge.2 (Nat.lt_of_not_le hle); simp only [hle, ↓reduceIte, hy]; omega
  · have hpi1 : b % s = 0 := by have := hcb.not.mp hi1; omega
    have hle : b % s ≤ a % s := by omega
    have hy : (i + 1, (ofPartition s lam).interior.rowLen (i + 1)) ∉ (ofPartition s lam).yellow :=
      fun h ↦ hi1 (hyel_iff.mp h).2.1
    simp only [hle, ↓reduceIte, hy]; have := hdiv_ge.1; omega
  · have hpi : a % s = 0 := by have := hca.not.mp hi; omega
    have hpi1 : 0 < b % s := hcb.mp hi1
    have hnot_le : ¬ (b % s ≤ a % s) := by omega
    have hq := hdiv_ge.2 (Nat.lt_of_not_le hnot_le)
    have hy : (i + 1, (ofPartition s lam).interior.rowLen (i + 1)) ∉ (ofPartition s lam).yellow :=
      fun h ↦ hi (hyel_iff.mp h).1
    simp only [hnot_le, ↓reduceIte, hy]; omega
  · have hpi : a % s = 0 := by have := hca.not.mp hi; omega
    have hpi1 : b % s = 0 := by have := hcb.not.mp hi1; omega
    have hle : b % s ≤ a % s := by omega
    have hy : (i + 1, (ofPartition s lam).interior.rowLen (i + 1)) ∉ (ofPartition s lam).yellow :=
      fun h ↦ hi (hyel_iff.mp h).1
    simp only [hle, ↓reduceIte, hy]; have := hdiv_ge.1; omega

/-- Column-count formula: `cStat (ofPartition s lam) = sCellCount s lam`. -/
theorem cStat_ofPartition (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (ofPartition s lam).cStat = sCellCount s lam := by
  set D := ofPartition s lam
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [sCellCount_zero, cStat_def]
    have hrow0 : D.fullDiagram.rowLen 0 = if 0 ∈ D.colouredRows then 1 else 0 := by
      rw [D.rowLen_fullDiagram 0, interior_ofPartition, sReduceYD_zero, rowLen_bot, zero_add]
    by_cases h0 : 0 ∈ D.colouredRows
    · have hgreen0 : (0, 0) ∈ D.green := by
        have hcol0 := mem_colouredRows.mp h0; have hy0 := D.zero_snd_notMem_yellow
        rw [interior_ofPartition, sReduceYD_zero, rowLen_bot] at hcol0 hy0
        exact (mem_coloured.mp hcol0).resolve_right hy0
      have hpos : 0 < D.green.card := Finset.card_pos.mpr ⟨(0, 0), hgreen0⟩
      rw [hrow0, ite_eq_left h0]; omega
    · have hcol0 := D.green_card_le_rowLen_fullDiagram
      rw [hrow0, ite_eq_right h0] at hcol0 ⊢; omega
  · set N := lam.parts.card
    have hcolN : D.fullDiagram.colLen 0 ≤ N := (colLen_zero_fullDiagram_ofPartition s lam).le
    have hsum := Finset.sum_congr (s₁ := Finset.range N) (s₂ := Finset.range N) rfl
      fun i _ ↦ row_diff_ofPartition hs lam i
    simp only [Finset.sum_add_distrib] at hsum
    have hsc : ∑ i ∈ Finset.range N, ((YoungDiagram.ofPartition lam).rowLen i -
        (YoungDiagram.ofPartition lam).rowLen (i + 1)) / s = sCellCount s lam :=
      (sCellCount_eq_sum_range hs lam).symm
    have hcol_sum : ∑ i ∈ Finset.range N, (if i ∈ D.colouredRows then 1 else 0) =
        D.coloured.card := by
      have hsub : D.colouredRows ⊆ Finset.range N := fun r hr ↦ by
        rw [Finset.mem_range]; dsimp only [N]; rw [← colLen_zero_fullDiagram_ofPartition s lam]
        exact lt_colLen_fullDiagram_of_mem_colouredRows hr
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, colouredRows_card]
    have hfull_sum : ∑ i ∈ Finset.range N,
        (D.fullDiagram.rowLen i - D.fullDiagram.rowLen (i + 1)) = D.fullDiagram.rowLen 0 :=
      sum_range_rowLen_sub_succ D.fullDiagram hcolN
    have hyel_sum : ∑ i ∈ Finset.range N,
        (if (i + 1, D.interior.rowLen (i + 1)) ∈ D.yellow then 1 else 0) = D.yellow.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_nbij (fun i ↦ (i + 1, D.interior.rowLen (i + 1)))
        (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Nat.succ.inj (congrArg Prod.fst h)) fun c hc ↦ ?_
      have hr : c.1 ∈ D.colouredRows := mem_colouredRows.mpr (by
        rw [← snd_eq_rowLen_of_mem_coloured (mem_coloured.mpr (.inr hc))]
        exact mem_coloured.mpr (.inr hc))
      have hlt_N : c.1 < N := by
        dsimp only [N]; rw [← colLen_zero_fullDiagram_ofPartition s lam]
        exact lt_colLen_fullDiagram_of_mem_colouredRows hr
      have hc_pos := D.yellow_fst_pos c hc
      have hsnd := D.yellow_snd_eq_rowLen c hc
      refine ⟨c.1 - 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rwa [show c.1 - 1 + 1 = c.1 by omega, ← hsnd]⟩),
        Prod.ext (by dsimp only; omega) (by dsimp only; rw [show c.1 - 1 + 1 = c.1 by omega, hsnd])⟩
    rw [hsc, hcol_sum, hfull_sum, hyel_sum, D.coloured_card, ← D.cStat_add_green_card] at hsum
    omega

/-- Specialization of `cStat_ofPartition` to the yellow-free case:
`D.fullDiagram.rowLen 0 - D.coloured.card = sCellCount s lam`. -/
theorem cStat_ofPartition_of_yellow_eq_empty (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hy : (ofPartition s lam).yellow = ∅) :
    (ofPartition s lam).fullDiagram.rowLen 0 - (ofPartition s lam).coloured.card =
      sCellCount s lam := by
  have hcol : (ofPartition s lam).coloured.card = (ofPartition s lam).green.card := by
    rw [coloured_card, hy, Finset.card_empty, add_zero]
  rw [hcol, ← cStat_def, cStat_ofPartition]

/-! ### Link Between Yellow Cells and Iterated Last-Remainder Deletions -/

/-- Single deletion step on sized partitions `(m, μ) ↦ (m - ρ_last, Δ_s μ)` used to iterate
last-remainder deletion $\Delta_s^i \lambda$. -/
def remLastStep (s : ℕ) (p : Σ m : ℕ, Nat.Partition m) : Σ m : ℕ, Nat.Partition m :=
  ⟨p.1 - lastRem s p.2, remLast s p.2⟩

/-- Explicit unfolding of `RemainderDiagram.remLastStep`. -/
theorem remLastStep_def (s : ℕ) (p : Σ m : ℕ, Nat.Partition m) :
    remLastStep s p = ⟨p.1 - lastRem s p.2, remLast s p.2⟩ := by rfl

private lemma iterate_dropLast {α : Type*} (l : List α) (i : ℕ) :
    List.dropLast^[i] l = l.take (l.length - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, List.dropLast_eq_take, List.length_take,
      List.take_take]
    congr 1; omega

private lemma iterate_remLastStep_seq {s : ℕ} (f : ∀ {m}, Nat.Partition m → List ℕ)
    (hf : ∀ {m} (μ : Nat.Partition m), f (remLast s μ) = (f μ).dropLast)
    {n : ℕ} (lam : Nat.Partition n) (i : ℕ) :
    f ((remLastStep s)^[i] ⟨n, lam⟩).2 = (f lam).take ((f lam).length - i) := by
  rw [← iterate_dropLast]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', remLastStep_def, hf, ih]

/-- Remaining remainder sequence after `i` applications of `remLastStep s`. -/
theorem remSeq_remLastStep_iterate {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) (i : ℕ) :
    remSeq s ((remLastStep s)^[i] ⟨n, lam⟩).2 =
      (remSeq s lam).take ((remSeq s lam).length - i) :=
  iterate_remLastStep_seq (fun μ ↦ remSeq s μ) (remSeq_remLast hs) lam i

/-- Remaining row-index sequence after `i` applications of `remLastStep s`. -/
theorem rowIdxSeq_remLastStep_iterate {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) (i : ℕ) :
    rowIdxSeq s ((remLastStep s)^[i] ⟨n, lam⟩).2 =
      (rowIdxSeq s lam).take ((rowIdxSeq s lam).length - i) :=
  iterate_remLastStep_seq (fun μ ↦ rowIdxSeq s μ) (rowIdxSeq_remLast hs) lam i

/-- Remaining 1-based position sequence after `i` applications of `remLastStep s`. -/
theorem posSeq_remLastStep_iterate {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) (i : ℕ) :
    posSeq s ((remLastStep s)^[i] ⟨n, lam⟩).2 =
      (posSeq s lam).take ((posSeq s lam).length - i) :=
  iterate_remLastStep_seq (fun μ ↦ posSeq s μ) (posSeq_remLast hs) lam i

/-- Iterated-deletion characterization of yellow cells: for `0 < s` and
`i < m = (remSeq s lam).length`, the remainder at position `k = m - 1 - i` (the `(i + 1)`-th from
the bottom) is marked yellow in `ofPartition s lam` iff its row index is positive and removing it
from $\Delta_s^i \lambda$ leaves $c_s$ unchanged. -/
theorem mem_yellow_ofPartition_iff_sCellCount_remLast {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) {i : ℕ} (hi : i < (remSeq s lam).length) :
    let k := (remSeq s lam).length - 1 - i
    let r := (rowIdxSeq s lam).getD k 0
    let μ := ((remLastStep s)^[i] ⟨n, lam⟩).2
    (r, (ofPartition s lam).interior.rowLen r) ∈ (ofPartition s lam).yellow ↔
      0 < r ∧ sCellCount s (remLast s μ) = sCellCount s μ := by
  intro k r μ
  set m := (remSeq s lam).length
  have hk_lt : k < m := by omega
  have hrow_len : (rowIdxSeq s lam).length = m := length_rowIdxSeq s lam
  have hpos_len : (posSeq s lam).length = m := length_posSeq s lam
  have hrem_μ : remSeq s μ = (remSeq s lam).take (k + 1) := by
    dsimp only [μ]; rw [remSeq_remLastStep_iterate hs]; congr 1; omega
  have hpos_μ : posSeq s μ = (posSeq s lam).take (k + 1) := by
    dsimp only [μ]; rw [posSeq_remLastStep_iterate hs]; congr 1; omega
  have hlen_μ : (remSeq s μ).length = k + 1 := by
    rw [hrem_μ, List.length_take, Nat.min_eq_left (by omega)]
  have hne_μ : remSeq s μ ≠ [] := fun h ↦ by rw [h, List.length_nil] at hlen_μ; omega
  have hdel := sCellCount_remLast hs μ hne_μ
  dsimp only at hdel; rw [hlen_μ] at hdel
  have hcompat := ((isCompatible_def (ofPartition s lam) (remSeq s lam)).mp
    (isCompatible_ofPartition s lam)).2 k
    (by rw [colouredRowsList_ofPartition, hrow_len]; exact hk_lt)
  dsimp only at hcompat
  have hr_eq : (ofPartition s lam).colouredRowsList[k]'(by
      rw [colouredRowsList_ofPartition, hrow_len]; exact hk_lt) = r := by
    simp only [colouredRowsList_ofPartition]
    exact (List.getD_eq_getElem (rowIdxSeq s lam) 0 (by rw [hrow_len]; exact hk_lt)).symm
  rw [hr_eq] at hcompat
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hnot_y : (r, (ofPartition s lam).interior.rowLen r) ∉ (ofPartition s lam).yellow := by
      rw [hcompat]; omega
    have hpos_μ1 : posSeq s μ = [r + 1] := by
      have hk_idx : 0 < (rowIdxSeq s lam).length := by omega
      have hr0' : r = (rowIdxSeq s lam)[0]'hk_idx := by
        dsimp only [r]; rw [hk0, List.getD_eq_getElem _ _ hk_idx]
      have htake1 : (rowIdxSeq s lam).take 1 = [r] := by
        rw [List.take_one, List.head?_eq_some_head (List.ne_nil_of_length_pos hk_idx),
          Option.toList_some, List.head_eq_getElem, hr0']
      rw [hpos_μ, hk0, Nat.zero_add, posSeq_def, ← List.map_take, htake1, List.map_singleton]
    rw [hdel]; rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · simp only [hr0, Nat.lt_irrefl, false_and, iff_false]; exact fun h ↦ hnot_y (by rwa [hr0])
    · have hneq : posSeq s μ ≠ [1] := by
        rw [hpos_μ1]; simp only [ne_eq, List.cons.injEq, and_true]; omega
      simp only [hk0, hneq, and_false, Nat.succ_ne_zero, false_and, or_self, ↓reduceIte,
        Nat.add_eq_left, iff_false]; exact hnot_y
  · have hr_pos : 0 < r := by
      have h0k := List.pairwise_iff_getElem.mp (pairwise_lt_rowIdxSeq s lam)
        0 k (by rw [hrow_len]; omega) (by rw [hrow_len]; exact hk_lt) hk_pos
      have hr' : r = (rowIdxSeq s lam)[k]'(by rw [hrow_len]; exact hk_lt) :=
        List.getD_eq_getElem _ _ (by rw [hrow_len]; exact hk_lt)
      omega
    have hrem_get_k : (remSeq s μ).getD (k + 1 - 1) 0 = (remSeq s lam).getD k 0 := by
      rw [Nat.add_sub_cancel, hrem_μ, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
        List.getElem_take, List.getD_eq_getElem _ _ hk_lt]
    have hrem_get_prev : (remSeq s μ).getD (k + 1 - 2) 0 = (remSeq s lam).getD (k - 1) 0 := by
      rw [hrem_μ, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
        List.getElem_take, List.getD_eq_getElem _ _ (by omega)]; congr 1
    have hpos_get_k : (posSeq s μ).getD (k + 1 - 1) 0 = r + 1 := by
      rw [Nat.add_sub_cancel, hpos_μ, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
        List.getElem_take]; simp only [posSeq_def, List.getElem_map]
      congr 1; exact (List.getD_eq_getElem _ _ (by rw [hrow_len]; exact hk_lt)).symm
    have hpos_get_prev :
        (posSeq s μ).getD (k + 1 - 2) 0 = (rowIdxSeq s lam).getD (k - 1) 0 + 1 := by
      rw [hpos_μ, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by rw [hpos_len]; omega), show k + 1 - 2 = k - 1 by omega,
        posSeq_def, List.getD_eq_getElem _ _ (by rw [List.length_map, hrow_len]; omega),
        List.getElem_map, List.getD_eq_getElem _ _ (by rw [hrow_len]; omega)]
    rw [hcompat, hdel]; simp only [hk_pos, true_and, hr_pos, colouredRowsList_ofPartition]
    rw [hrem_get_k, hrem_get_prev, hpos_get_k, hpos_get_prev]
    have hadd_inj : (rowIdxSeq s lam).getD (k - 1) 0 + 1 + 1 = r + 1 ↔
        (rowIdxSeq s lam).getD (k - 1) 0 + 1 = r := by omega
    simp only [show k + 1 ≠ 1 by omega, false_and, show 1 < k + 1 by omega, true_and, false_or,
      hadd_inj]
    by_cases hcond : (rowIdxSeq s lam).getD (k - 1) 0 + 1 = r ∧
        (remSeq s lam).getD (k - 1) 0 ≥ (remSeq s lam).getD k 0
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    · simp only [hcond, ↓reduceIte, Nat.add_eq_left, Nat.add_one_ne_zero, iff_false]; tauto

/-- Green companion of `mem_yellow_ofPartition_iff_sCellCount_remLast`: a remainder cell is green
iff it lies in the top row `0` or removing it increases $c_s$ by `1`. -/
theorem mem_green_ofPartition_iff_sCellCount_remLast {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) {i : ℕ} (hi : i < (remSeq s lam).length) :
    let k := (remSeq s lam).length - 1 - i
    let r := (rowIdxSeq s lam).getD k 0
    let μ := ((remLastStep s)^[i] ⟨n, lam⟩).2
    (r, (ofPartition s lam).interior.rowLen r) ∈ (ofPartition s lam).green ↔
      r = 0 ∨ sCellCount s (remLast s μ) = sCellCount s μ + 1 := by
  intro k r μ
  set m := (remSeq s lam).length
  have hk_lt : k < m := by omega
  have hrow_len : (rowIdxSeq s lam).length = m := length_rowIdxSeq s lam
  have hrem_μ : remSeq s μ = (remSeq s lam).take (k + 1) := by
    dsimp only [μ]; rw [remSeq_remLastStep_iterate hs]; congr 1; omega
  have hlen_μ : (remSeq s μ).length = k + 1 := by
    rw [hrem_μ, List.length_take, Nat.min_eq_left (by omega)]
  have hne_μ : remSeq s μ ≠ [] := fun h ↦ by rw [h, List.length_nil] at hlen_μ; omega
  have hdel := sCellCount_remLast hs μ hne_μ
  have hcol : (r, (ofPartition s lam).interior.rowLen r) ∈ (ofPartition s lam).coloured :=
    (mem_coloured_ofPartition s lam).mpr ⟨k, by rw [hrow_len]; exact hk_lt, rfl⟩
  have hy := mem_yellow_ofPartition_iff_sCellCount_remLast hs lam hi
  dsimp only at hy hdel
  have hdisj := Finset.disjoint_left.mp (ofPartition s lam).green_yellow_disjoint
  rw [mem_coloured] at hcol
  split_ifs at hdel with hcond
  · have heq : sCellCount s (remLast s μ) = sCellCount s μ := hdel
    have hnot1 : sCellCount s (remLast s μ) ≠ sCellCount s μ + 1 := by
      rw [heq]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
    simp only [hnot1, or_false]
    refine ⟨fun hg ↦ by_contra fun hr0 ↦ hdisj hg (hy.mpr ⟨Nat.pos_of_ne_zero hr0, heq⟩), ?_⟩
    intro hr0
    exact hcol.resolve_right (by rw [hr0]; exact (ofPartition s lam).zero_snd_notMem_yellow)
  · have hsucc : sCellCount s (remLast s μ) = sCellCount s μ + 1 := hdel
    simp only [hsucc, or_true, iff_true]
    exact hcol.resolve_right fun hy' ↦ by
      have h2 := (hy.mp hy').2; dsimp only [μ] at hsucc; omega

end RemainderDiagram

end Papers.arxiv_2407_16043
