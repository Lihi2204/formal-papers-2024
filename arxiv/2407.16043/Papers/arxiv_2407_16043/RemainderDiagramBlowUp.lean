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

public import Papers.arxiv_2407_16043.RemainderDiagramPartition

/-!
# Blow-Up Insertion $\leftarrow_s$ and Compatible Diagram Equivalence (`arXiv:2407.16043`)

Reconstructs a partition from an extended remainder diagram and remainder sequence via
$\nu^+ \leftarrow_s \boldsymbol{\rho}$, establishes the canonical bijection with compatible
remainder diagrams, and verifies the benchmark partition $(17, 16, 14, 12, 8, 7) \vdash 74$
(`rc.tex`).

## Main declarations

- `RemainderDiagram.rowRem`, `RemainderDiagram.antitone_rowLen_insert`,
  `RemainderDiagram.blowUpInsertYD`, `RemainderDiagram.blowUpInsert` ($\leftarrow_s$).
- `RemainderDiagram.remSeq_blowUpInsert`, `RemainderDiagram.sReduceYD_blowUpInsert`,
  `RemainderDiagram.ofPartition_blowUpInsert`, `RemainderDiagram.blowUpInsert_ofPartition`,
  `RemainderDiagram.compatibleRemainderDiagramEquiv`.
- Benchmark $(17, 16, 14, 12, 8, 7) \vdash 74$ at $s = 4$: `lam74`, `rowIdxSeq_four_lam74`,
  `remSeq_four_lam74`, `posSeq_four_lam74`, `colPosSeq_four_lam74`,
  `RemainderDiagram.green_ofPartition_four_lam74`, `RemainderDiagram.yellow_ofPartition_four_lam74`,
  `RemainderDiagram.rStat_ofPartition_four_lam74`,
  `RemainderDiagram.cStat_ofPartition_four_lam74`.

## Source correspondence

- `rc.tex:828-830`, `1343`: `RemainderDiagram.blowUpInsertYD`,
  `RemainderDiagram.blowUpInsert`, `RemainderDiagram.compatibleRemainderDiagramEquiv`.
- `\label{fig:5}`, `\label{fig:6}` (`rc.tex:740-805`): `lam74` and its $s = 4$ remainder-diagram
  evaluations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

open YoungDiagram hiding ofPartition transpose

namespace RemainderDiagram

private lemma sort_ge_coe_list_eq {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

private lemma sort_le_toFinset_eq {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  (List.toFinset_sort (· ≤ ·) (hl.imp fun h ↦ h.ne)).mpr (hl.imp fun h ↦ h.le)

private lemma sum_list_getD_eq_sum {l : List ℕ} {m : ℕ} (hm : m = l.length) :
    ∑ k ∈ Finset.range m, l.getD k 0 = l.sum := by
  subst hm; induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    simpa [List.getD_cons_succ] using ih

private lemma ofPartition_equivCast {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) μ) =
      YoungDiagram.ofPartition μ := by
  subst h; rfl

private lemma remSeq_equivCast (s : ℕ) {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    remSeq s (Equiv.cast (congrArg Nat.Partition h) μ) = remSeq s μ := by
  subst h; rfl

private lemma getD_remSeq_eq_mod {s n : ℕ} (lam : Nat.Partition n) {k : ℕ}
    (hk : k < (rowIdxSeq s lam).length) :
    (remSeq s lam).getD k 0 = (partsList lam).getD ((rowIdxSeq s lam).getD k 0) 0 % s := by
  rw [remSeq_eq_map_rowIdxSeq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
    List.getElem_map, ← List.getD_eq_getElem _ 0 hk]

/-! ### Blow-Up Insertion (`←_s`, `blowUpInsertYD`, `blowUpInsert`) -/

/-- Remainder inserted into row `i` of `D.interior` by `blowUpInsertYD` (`0` if
`i ∉ D.colouredRows`). -/
@[expose] def rowRem (D : RemainderDiagram) (rem : List ℕ) (i : ℕ) : ℕ :=
  if i ∈ D.colouredRows then rem.getD (D.colouredRowsList.idxOf i) 0 else 0

/-- Explicit unfolding of `RemainderDiagram.rowRem`. -/
theorem rowRem_def (D : RemainderDiagram) (rem : List ℕ) (i : ℕ) :
    rowRem D rem i = if i ∈ D.colouredRows then rem.getD (D.colouredRowsList.idxOf i) 0 else 0 :=
  rfl

/-- `rowRem D rem i = 0` when `i ∉ D.colouredRows`. -/
theorem rowRem_of_notMem {D : RemainderDiagram} (rem : List ℕ) {i : ℕ} (hi : i ∉ D.colouredRows) :
    rowRem D rem i = 0 := by
  rw [rowRem_def, ite_eq_right hi]

/-- At `i = D.colouredRowsList[k]`, `rowRem D rem i` equals `rem.getD k 0`. -/
theorem rowRem_colouredRowsList_getElem (D : RemainderDiagram) (rem : List ℕ) {k : ℕ}
    (hk : k < D.colouredRowsList.length) :
    rowRem D rem D.colouredRowsList[k] = rem.getD k 0 := by
  have hmem : D.colouredRowsList[k] ∈ D.colouredRows :=
    mem_colouredRowsList.mp (List.getElem_mem hk)
  rw [rowRem_def, ite_eq_left hmem,
    (D.colouredRowsList_pairwise_lt.nodup).idxOf_getElem k hk]

private lemma rowRem_lt_of_mem {D : RemainderDiagram} {rem : List ℕ}
    (hlen : rem.length = D.coloured.card) {s : ℕ} (hlt : ∀ r ∈ rem, r < s)
    {i : ℕ} (hi : i ∈ D.colouredRows) : rowRem D rem i < s := by
  rw [rowRem_def, ite_eq_left hi]
  have hidx : D.colouredRowsList.idxOf i < rem.length := by
    rw [hlen, ← D.length_colouredRowsList, List.idxOf_lt_length_iff, mem_colouredRowsList]
    exact hi
  rw [List.getD_eq_getElem _ _ hidx]
  exact hlt _ (List.getElem_mem hidx)

private lemma rowRem_pos_of_mem {D : RemainderDiagram} {rem : List ℕ}
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    {i : ℕ} (hi : i ∈ D.colouredRows) : 0 < rowRem D rem i := by
  rw [rowRem_def, ite_eq_left hi]
  have hidx : D.colouredRowsList.idxOf i < rem.length := by
    rw [hlen, ← D.length_colouredRowsList, List.idxOf_lt_length_iff, mem_colouredRowsList]
    exact hi
  rw [List.getD_eq_getElem _ _ hidx]
  exact hpos _ (List.getElem_mem hidx)

private lemma sum_range_rowRem {D : RemainderDiagram} {rem : List ℕ}
    (hlen : rem.length = D.coloured.card) {N : ℕ} (hN : D.fullDiagram.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, rowRem D rem i = rem.sum := by
  have hsub : D.colouredRows ⊆ Finset.range N := fun _ hr ↦
    Finset.mem_range.mpr ((D.lt_colLen_fullDiagram_of_mem_colouredRows hr).trans_le hN)
  have hsplit : ∑ i ∈ Finset.range N, rowRem D rem i =
      ∑ i ∈ D.colouredRows, rem.getD (D.colouredRowsList.idxOf i) 0 := by
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ rowRem_of_notMem rem hi)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [rowRem_def, ite_eq_left hi]
  rw [hsplit, ← sum_list_getD_eq_sum (m := D.colouredRowsList.length)
    (by rw [D.length_colouredRowsList, hlen])]
  exact (Finset.sum_bij (fun k hk ↦ D.colouredRowsList[k]'(Finset.mem_range.mp hk))
    (fun k hk ↦ mem_colouredRowsList.mp (List.getElem_mem (Finset.mem_range.mp hk)))
    (fun _ _ _ _ h ↦ (D.colouredRowsList_pairwise_lt.nodup).getElem_inj_iff.mp h)
    (fun _ hi ↦ let ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hi)
      ⟨k, Finset.mem_range.mpr hk, hget⟩)
    (fun k hk ↦ by rw [(D.colouredRowsList_pairwise_lt.nodup).idxOf_getElem k
      (Finset.mem_range.mp hk)])).symm

/-- Antitonicity of `s * D.interior.rowLen i + rowRem D rem i` under `D.IsRowCompatible rem`. -/
theorem antitone_rowLen_insert (s : ℕ) {D : RemainderDiagram} {rem : List ℕ}
    (hlen : rem.length = D.coloured.card) (hlt : ∀ r ∈ rem, r < s)
    (hcompat : D.IsRowCompatible rem) :
    Antitone (fun i : Fin (D.fullDiagram.colLen 0) ↦
      s * D.interior.rowLen i + rowRem D rem i) := by
  have hnat : Antitone (fun i ↦ s * D.interior.rowLen i + rowRem D rem i) := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    by_cases hi1 : i + 1 ∈ D.colouredRows
    · have hr1_lt := rowRem_lt_of_mem hlen hlt hi1
      rcases mem_coloured.mp (mem_colouredRows.mp hi1) with hg | hy
      · have hmul := Nat.mul_le_mul_left s
          ((isAddable_iff_rowLen.mp (D.green_mem_addables _ hg)).2 i rfl)
        rw [Nat.succ_eq_add_one, mul_add, mul_one] at hmul; omega
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hi1)
        have hrc := (isRowCompatible_def D rem).mp hcompat k hk
        dsimp only at hrc; rw [hget] at hrc
        obtain ⟨hk_pos, hge, hprev⟩ := hrc hy
        have hk1_lt : k - 1 < D.colouredRowsList.length := by omega
        have hget_prev : D.colouredRowsList[k - 1] = i := by
          rw [← List.getD_eq_getElem _ 0 hk1_lt]; omega
        have hrem_i : rowRem D rem i = rem.getD (k - 1) 0 := by
          simpa [hget_prev] using D.rowRem_colouredRowsList_getElem rem hk1_lt
        have hrem_i1 : rowRem D rem (i + 1) = rem.getD k 0 := by
          simpa [hget] using D.rowRem_colouredRowsList_getElem rem hk
        have hmul := Nat.mul_le_mul_left s (D.interior.rowLen_anti i (i + 1) (Nat.le_succ i))
        omega
    · rw [rowRem_of_notMem rem hi1, add_zero]
      exact (Nat.mul_le_mul_left s (D.interior.rowLen_anti i (i + 1) (Nat.le_succ i))).trans
        (Nat.le_add_right _ _)
  exact fun _ _ hij ↦ hnat hij

/-- The Young diagram obtained from a row-compatible remainder diagram `D` and remainder list `rem`
by $s$-blowing up `D.interior` and adding `rem[k]` cells to row `D.colouredRowsList[k]`. -/
def blowUpInsertYD (s : ℕ) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hlt : ∀ r ∈ rem, r < s)
    (hcompat : D.IsRowCompatible rem) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (D.fullDiagram.colLen 0) ↦ s * D.interior.rowLen i + rowRem D rem i)
    (antitone_rowLen_insert s hlen hlt hcompat)

/-- Explicit unfolding of `RemainderDiagram.blowUpInsertYD`. -/
theorem blowUpInsertYD_def (s : ℕ) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hlt : ∀ r ∈ rem, r < s)
    (hcompat : D.IsRowCompatible rem) :
    blowUpInsertYD s D rem hlen hlt hcompat =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (D.fullDiagram.colLen 0) ↦ s * D.interior.rowLen i + rowRem D rem i)
        (antitone_rowLen_insert s hlen hlt hcompat) := by rfl

/-- Row lengths of `blowUpInsertYD s D rem ...`. -/
theorem rowLen_blowUpInsertYD (s : ℕ) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hlt : ∀ r ∈ rem, r < s)
    (hcompat : D.IsRowCompatible rem) (i : ℕ) :
    (blowUpInsertYD s D rem hlen hlt hcompat).rowLen i =
      s * D.interior.rowLen i + rowRem D rem i := by
  rw [blowUpInsertYD_def]
  by_cases hi : i < D.fullDiagram.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hle : D.fullDiagram.colLen 0 ≤ i := Nat.not_lt.mp hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hle]
    have hnot_col : i ∉ D.colouredRows := fun hmem ↦
      hi (lt_colLen_fullDiagram_of_mem_colouredRows hmem)
    have hint_le : D.interior.colLen 0 ≤ D.fullDiagram.colLen 0 :=
      colLen_le_of_le (fun _ hc ↦ mem_fullDiagram.mpr (.inl hc)) 0
    rw [rowLen_eq_zero_of_colLen_le (hint_le.trans hle), rowRem_of_notMem rem hnot_col,
      mul_zero, zero_add]

/-- Total cell count of `blowUpInsertYD s D rem ...` is `s * D.interior.card + rem.sum`. -/
theorem card_blowUpInsertYD (s : ℕ) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hlt : ∀ r ∈ rem, r < s)
    (hcompat : D.IsRowCompatible rem) :
    (blowUpInsertYD s D rem hlen hlt hcompat).card = s * D.interior.card + rem.sum := by
  rw [blowUpInsertYD_def, card_ofRowLensFin,
    Fin.sum_univ_eq_sum_range (fun i ↦ s * D.interior.rowLen i + rowRem D rem i),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint_le : D.interior.colLen 0 ≤ D.fullDiagram.colLen 0 :=
    colLen_le_of_le (fun _ hc ↦ mem_fullDiagram.mpr (.inl hc)) 0
  rw [← card_eq_sum_range_rowLen D.interior hint_le, sum_range_rowRem hlen le_rfl]

/-- Blow-up insertion $\nu^+ \leftarrow_s \boldsymbol{\rho}$: reconstructs a partition of
`s * D.interior.card + rem.sum` from a row-compatible remainder diagram `D` and remainder list
`rem` with entries in `{1, ..., s - 1}`. -/
def blowUpInsert {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    Nat.Partition (s * D.interior.card + rem.sum) :=
  ⟨((List.ofFn fun i : Fin (D.fullDiagram.colLen 0) ↦
      (blowUpInsertYD s D rem hlen hlt hcompat).rowLen i : List ℕ) : Multiset ℕ),
    by
      intro p hp; rw [Multiset.mem_coe, List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp; rw [rowLen_blowUpInsertYD]
      rcases mem_fullDiagram_iff_mem_interior_or_coloured.mp (mem_iff_lt_colLen.mpr i.isLt) with
        hi | hcol
      · exact Nat.lt_of_lt_of_le (Nat.mul_pos hs (mem_iff_lt_rowLen.mp hi)) (Nat.le_add_right _ _)
      · have hr : i.1 ∈ D.colouredRows := mem_colouredRows.mpr (by
          rwa [← snd_eq_rowLen_of_mem_coloured hcol])
        exact Nat.lt_of_lt_of_le (rowRem_pos_of_mem hlen hpos hr) (Nat.le_add_left _ _)
    , by
      rw [Multiset.sum_coe, List.sum_ofFn, ← card_blowUpInsertYD s D rem hlen hlt hcompat,
        blowUpInsertYD_def, card_ofRowLensFin]
      exact Finset.sum_congr rfl fun i _ ↦ rowLen_ofRowLensFin _ _ i⟩

/-- Explicit parts formula for `RemainderDiagram.blowUpInsert`. -/
theorem blowUpInsert_def {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    (blowUpInsert hs D rem hlen hpos hlt hcompat).parts =
      ((List.ofFn fun i : Fin (D.fullDiagram.colLen 0) ↦
        (blowUpInsertYD s D rem hlen hlt hcompat).rowLen i : List ℕ) : Multiset ℕ) := by rfl

/-- Sorted parts list of `blowUpInsert`. -/
theorem partsList_blowUpInsert {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    partsList (blowUpInsert hs D rem hlen hpos hlt hcompat) =
      List.ofFn fun i : Fin (D.fullDiagram.colLen 0) ↦
        (blowUpInsertYD s D rem hlen hlt hcompat).rowLen i := by
  rw [partsList_def, blowUpInsert_def]
  refine sort_ge_coe_list_eq ?_
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij; rw [List.length_ofFn] at hi hj; rw [List.getElem_ofFn, List.getElem_ofFn]
  exact (blowUpInsertYD s D rem hlen hlt hcompat).rowLen_anti i j hij.le

/-- Young diagram of `blowUpInsert` coincides with `blowUpInsertYD`. -/
theorem ofPartition_blowUpInsert_eq_blowUpInsertYD {s : ℕ} (hs : 0 < s) (D : RemainderDiagram)
    (rem : List ℕ) (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    YoungDiagram.ofPartition (blowUpInsert hs D rem hlen hpos hlt hcompat) =
      blowUpInsertYD s D rem hlen hlt hcompat := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_ofPartition_eq_getD_partsList, partsList_blowUpInsert]
  by_cases hi : i < D.fullDiagram.colLen 0
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact Nat.not_lt.mp hi),
      blowUpInsertYD_def, rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]

/-- Row-index sequence of `blowUpInsert` matches `D.colouredRowsList`. -/
theorem rowIdxSeq_blowUpInsert {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    rowIdxSeq s (blowUpInsert hs D rem hlen hpos hlt hcompat) = D.colouredRowsList := by
  set lam := blowUpInsert hs D rem hlen hpos hlt hcompat
  have hlen_parts : (partsList lam).length = D.fullDiagram.colLen 0 := by
    dsimp only [lam]; rw [partsList_blowUpInsert, List.length_ofFn]
  have hdvd_iff : ∀ i, i < (partsList lam).length →
      (¬ s ∣ (partsList lam).getD i 0 ↔ i ∈ D.colouredRows) := by
    intro i hi
    rw [← rowLen_ofPartition_eq_getD_partsList,
      ofPartition_blowUpInsert_eq_blowUpInsertYD, rowLen_blowUpInsertYD]
    by_cases hcr : i ∈ D.colouredRows
    · have hpos_i := rowRem_pos_of_mem hlen hpos hcr
      have hmod : (s * D.interior.rowLen i + rowRem D rem i) % s = rowRem D rem i := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (rowRem_lt_of_mem hlen hlt hcr)]
      exact ⟨fun _ ↦ hcr, fun _ hd ↦ by rw [Nat.dvd_iff_mod_eq_zero, hmod] at hd; omega⟩
    · rw [rowRem_of_notMem rem hcr, add_zero]
      exact ⟨fun h ↦ absurd (dvd_mul_right s _) h, fun h ↦ absurd h hcr⟩
  have htoFin : (rowIdxSeq s lam).toFinset = D.colouredRows := by
    ext i; rw [List.mem_toFinset, mem_rowIdxSeq]
    exact ⟨fun ⟨hi, hnd⟩ ↦ (hdvd_iff i hi).mp hnd, fun hcr ↦
      ⟨by rw [hlen_parts]; exact lt_colLen_fullDiagram_of_mem_colouredRows hcr,
        (hdvd_iff i (by rw [hlen_parts]; exact lt_colLen_fullDiagram_of_mem_colouredRows hcr)).mpr
          hcr⟩⟩
  rw [← sort_le_toFinset_eq (pairwise_lt_rowIdxSeq s lam), htoFin, colouredRowsList_def]

@[simp, grind =]
theorem remSeq_blowUpInsert {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    remSeq s (blowUpInsert hs D rem hlen hpos hlt hcompat) = rem := by
  rw [remSeq_eq_map_rowIdxSeq, rowIdxSeq_blowUpInsert]
  refine List.ext_getElem (by rw [List.length_map, D.length_colouredRowsList, hlen]) fun k hk₁ hk₂ ↦
    ?_
  rw [List.length_map] at hk₁
  rw [List.getElem_map, ← rowLen_ofPartition_eq_getD_partsList,
    ofPartition_blowUpInsert_eq_blowUpInsertYD, rowLen_blowUpInsertYD,
    D.rowRem_colouredRowsList_getElem rem hk₁, Nat.mul_add_mod_self_left,
    List.getD_eq_getElem _ _ hk₂, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hk₂))]

@[simp, grind =]
theorem sReduceYD_blowUpInsert {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hlen : rem.length = D.coloured.card) (hpos : ∀ r ∈ rem, 0 < r)
    (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsRowCompatible rem) :
    sReduceYD s (blowUpInsert hs D rem hlen hpos hlt hcompat) = D.interior := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_sReduceYD, ofPartition_blowUpInsert_eq_blowUpInsertYD, rowLen_blowUpInsertYD]
  have hlt_i : rowRem D rem i < s := by
    by_cases hcr : i ∈ D.colouredRows
    · exact rowRem_lt_of_mem hlen hlt hcr
    · rw [rowRem_of_notMem rem hcr]; exact hs
  rw [Nat.mul_add_div hs, Nat.div_eq_of_lt hlt_i, add_zero]

/-- Right-inverse law `ofPartition s (D ←_s rem) = D` for compatible `D`. -/
theorem ofPartition_blowUpInsert {s : ℕ} (hs : 0 < s) (D : RemainderDiagram) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s) (hcompat : D.IsCompatible rem) :
    ofPartition s (blowUpInsert hs D rem hcompat.1.symm hpos hlt hcompat.isRowCompatible) = D := by
  set lam := blowUpInsert hs D rem hcompat.1.symm hpos hlt hcompat.isRowCompatible
  have hrem_eq := remSeq_blowUpInsert hs D rem hcompat.1.symm hpos hlt hcompat.isRowCompatible
  have hcompat_lam : (ofPartition s lam).IsCompatible rem := by
    have h1 := isCompatible_ofPartition s lam; rwa [hrem_eq] at h1
  refine eq_of_isCompatible hcompat_lam hcompat ?_ ?_
  · rw [interior_ofPartition, sReduceYD_blowUpInsert]
  · rw [colouredRows_ofPartition, rowIdxSeq_blowUpInsert, colouredRowsList_def,
      Finset.sort_toFinset]

private lemma rowLen_ofPartition_equivCast_eq {a₁ a₂ b : ℕ} (h : a₂ = b)
    (μ₁ : Nat.Partition a₁) (μ₂ : Nat.Partition a₂)
    (hdef : YoungDiagram.ofPartition μ₁ = YoungDiagram.ofPartition μ₂) (i : ℕ) :
    (YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) μ₂)).rowLen i =
      (YoungDiagram.ofPartition μ₁).rowLen i := by
  rw [ofPartition_equivCast h μ₂, ← hdef]

/-- Size invariant `s * (ofPartition s lam).interior.card + (remSeq s lam).sum = n`. -/
theorem mul_interior_card_ofPartition_add_sum_remSeq (s : ℕ) {n : ℕ}
    (lam : Nat.Partition n) :
    s * (ofPartition s lam).interior.card + (remSeq s lam).sum = n := by
  rw [interior_ofPartition, ← sReduceSize_def, mul_sReduceSize_add_sum_remSeq]

/-- Left-inverse law `(ofPartition s lam ←_s remSeq s lam) = lam` up to size cast. -/
theorem blowUpInsert_ofPartition {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    Equiv.cast (congrArg Nat.Partition (mul_interior_card_ofPartition_add_sum_remSeq s lam))
      (blowUpInsert hs (ofPartition s lam) (remSeq s lam)
        (coloured_card_ofPartition s lam).symm
        (fun _ hr ↦ pos_of_mem_remSeq hr)
        (fun _ hr ↦ lt_of_mem_remSeq hs hr)
        (isCompatible_ofPartition s lam).isRowCompatible) = lam := by
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  set μ := blowUpInsert hs (ofPartition s lam) (remSeq s lam)
    (coloured_card_ofPartition s lam).symm (fun _ hr ↦ pos_of_mem_remSeq hr)
    (fun _ hr ↦ lt_of_mem_remSeq hs hr)
    (isCompatible_ofPartition s lam).isRowCompatible
  refine (rowLen_ofPartition_equivCast_eq
    (mul_interior_card_ofPartition_add_sum_remSeq s lam) μ _ rfl i).trans ?_
  dsimp only [μ]
  rw [ofPartition_blowUpInsert_eq_blowUpInsertYD, rowLen_blowUpInsertYD,
    interior_ofPartition, rowLen_sReduceYD]
  by_cases hi : i ∈ (ofPartition s lam).colouredRows
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (by
      rwa [colouredRows_ofPartition, List.mem_toFinset] at hi)
    have hrem_i : rowRem (ofPartition s lam) (remSeq s lam) i = (remSeq s lam).getD k 0 := by
      have h1 := (ofPartition s lam).rowRem_colouredRowsList_getElem (remSeq s lam)
        (by rw [colouredRowsList_ofPartition]; exact hk)
      simp only [colouredRowsList_ofPartition] at h1; rwa [hget] at h1
    have hrem_k : (remSeq s lam).getD k 0 = (YoungDiagram.ofPartition lam).rowLen i % s := by
      have h1 := getD_remSeq_eq_mod (s := s) lam hk
      rw [List.getD_eq_getElem _ _ hk, hget, ← rowLen_ofPartition_eq_getD_partsList] at h1
      exact h1
    rw [hrem_i, hrem_k, Nat.div_add_mod]
  · have hi_not_idx : i ∉ rowIdxSeq s lam := by
      rwa [colouredRows_ofPartition, List.mem_toFinset] at hi
    have hdvd : s ∣ (YoungDiagram.ofPartition lam).rowLen i := by
      rw [rowLen_ofPartition_eq_getD_partsList]
      by_cases hil : i < (partsList lam).length
      · exact by_contra fun hnd ↦ hi_not_idx (mem_rowIdxSeq.mpr ⟨hil, hnd⟩)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hil)]; exact dvd_zero s
    rw [rowRem_of_notMem _ hi, add_zero, Nat.mul_div_cancel' hdvd]

private lemma ofPartition_equivCast_rem (s : ℕ) {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    ofPartition s (Equiv.cast (congrArg Nat.Partition h) μ) = ofPartition s μ := by subst h; rfl

/-- Canonical bijection between partitions `lam ⊢ n` with `remSeq s lam = rem` and remainder
diagrams `D` compatible with `rem` satisfying `s * D.interior.card + rem.sum = n`. -/
def compatibleRemainderDiagramEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s) :
    {lam : Nat.Partition n // remSeq s lam = rem} ≃
      {D : RemainderDiagram // D.IsCompatible rem ∧ s * D.interior.card + rem.sum = n} where
  toFun lam :=
    ⟨ofPartition s lam.1,
      by have h := lam.2; have hc := isCompatible_ofPartition s lam.1; rwa [h] at hc,
      by
        have hsum := mul_sReduceSize_add_sum_remSeq s lam.1
        rwa [lam.2, sReduceSize_def, ← interior_ofPartition] at hsum⟩
  invFun D :=
    ⟨Equiv.cast (congrArg Nat.Partition D.2.2)
        (blowUpInsert hs D.1 rem D.2.1.card_eq.symm hpos hlt D.2.1.isRowCompatible),
      by rw [remSeq_equivCast s D.2.2, remSeq_blowUpInsert]⟩
  left_inv lam := by rcases lam with ⟨lam, rfl⟩; exact Subtype.ext (blowUpInsert_ofPartition hs lam)
  right_inv D := by
    rcases D with ⟨D, hcompat, hsum⟩
    refine Subtype.ext ?_; dsimp only; rw [ofPartition_equivCast_rem s hsum]
    exact ofPartition_blowUpInsert hs D rem hpos hlt hcompat

@[simp, grind =]
theorem compatibleRemainderDiagramEquiv_apply {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s)
    (lam : {lam : Nat.Partition n // remSeq s lam = rem}) :
    (compatibleRemainderDiagramEquiv hs rem hpos hlt lam).1 = ofPartition s lam.1 := by rfl

@[simp, grind =]
theorem compatibleRemainderDiagramEquiv_symm_apply {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s)
    (D : {D : RemainderDiagram // D.IsCompatible rem ∧ s * D.interior.card + rem.sum = n}) :
    ((compatibleRemainderDiagramEquiv hs rem hpos hlt).symm D).1 =
      Equiv.cast (congrArg Nat.Partition D.2.2)
        (blowUpInsert hs D.1 rem D.2.1.card_eq.symm hpos hlt D.2.1.isRowCompatible) := by rfl

end RemainderDiagram

/-! ### Benchmark Example $(17, 16, 14, 12, 8, 7) \vdash 74$ -/

private lemma sort_ge_coe_list_eq' {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

/-- Benchmark partition $(17, 16, 14, 12, 8, 7) \vdash 74$. -/
@[expose] def lam74 : Nat.Partition 74 :=
  Nat.Partition.ofSums 74 {17, 16, 14, 12, 8, 7} (by decide)

/-- Explicit unfolding of `lam74`. -/
theorem lam74_def : lam74 = Nat.Partition.ofSums 74 {17, 16, 14, 12, 8, 7} (by decide) := rfl

@[simp, grind =]
theorem lam74_parts : lam74.parts = {17, 16, 14, 12, 8, 7} := by
  rw [lam74_def]; simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]

@[simp, grind =]
theorem partsList_lam74 : partsList lam74 = [17, 16, 14, 12, 8, 7] := by
  rw [partsList_def, lam74_parts]; exact sort_ge_coe_list_eq' (by decide)

/-- Zero-based row indices of remainders modulo `4` in `lam74`. -/
theorem rowIdxSeq_four_lam74 : rowIdxSeq 4 lam74 = [0, 2, 5] := by
  rw [rowIdxSeq_def, partsList_lam74]; decide

/-- Remainder sequence modulo `4` of `lam74`. -/
theorem remSeq_four_lam74 : remSeq 4 lam74 = [1, 2, 3] := by
  rw [remSeq_def, partsList_lam74]; decide

/-- One-based row position sequence modulo `4` of `lam74`. -/
theorem posSeq_four_lam74 : posSeq 4 lam74 = [1, 3, 6] := by
  rw [posSeq_def, rowIdxSeq_four_lam74]; decide

/-- One-based column position sequence modulo `4` of `lam74`. -/
theorem colPosSeq_four_lam74 : colPosSeq 4 lam74 = [5, 4, 2] := by
  rw [colPosSeq_def, rowIdxSeq_four_lam74, partsList_lam74]; decide

namespace RemainderDiagram

/-- Green cells of `ofPartition 4 lam74`. -/
theorem green_ofPartition_four_lam74 :
    (ofPartition 4 lam74).green = {(0, 4), (2, 3), (5, 1)} := by
  rw [green_ofPartition, rowIdxSeq_four_lam74]
  have hcell : ofPartitionCell 4 lam74 = fun k ↦
      (([0, 2, 5] : List ℕ).getD k 0, ([17, 16, 14, 12, 8, 7] : List ℕ).getD
        (([0, 2, 5] : List ℕ).getD k 0) 0 / 4) := funext fun k ↦ by
    rw [ofPartitionCell_def, rowIdxSeq_four_lam74, rowLen_sReduceYD,
      rowLen_ofPartition_eq_getD_partsList, partsList_lam74]
  have hyel : ofPartitionIsYellow 4 lam74 = fun _ ↦ false := funext fun k ↦ by
    rw [ofPartitionIsYellow_def, remSeq_four_lam74, rowIdxSeq_four_lam74]
    rcases k with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · rw [List.getD_eq_default [0, 2, 5] 0 (by simp),
        List.getD_eq_default [0, 2, 5] 0 (by simp)]; simp
  rw [hcell, hyel]; decide

/-- `ofPartition 4 lam74` has no yellow cells. -/
theorem yellow_ofPartition_four_lam74 : (ofPartition 4 lam74).yellow = ∅ :=
  (outer_of_strictMono_remSeq lam74 (by rw [remSeq_four_lam74]; decide)).1

/-- Verification of `rStat (ofPartition 4 lam74) = 3`. -/
theorem rStat_ofPartition_four_lam74 : (ofPartition 4 lam74).rStat = 3 := by
  rw [rStat_ofPartition, partDivCount_def, lam74_parts]; decide

/-- Verification of `cStat (ofPartition 4 lam74) = 2`. -/
theorem cStat_ofPartition_four_lam74 : (ofPartition 4 lam74).cStat = 2 := by
  rw [cStat_ofPartition, sCellCount_eq_sum_range (by decide : 0 < 4)]
  simp only [rowLen_ofPartition_eq_getD_partsList, partsList_lam74, lam74_parts]
  decide

end RemainderDiagram

end Papers.arxiv_2407_16043
