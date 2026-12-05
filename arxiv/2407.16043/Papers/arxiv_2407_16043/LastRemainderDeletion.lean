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

public import Papers.arxiv_2407_16043.PartitionStats

/-!
# Last-Remainder Deletion $\Delta_s$ and the Deletion Lemma (`arXiv:2407.16043`)

The operation $\Delta_s \lambda$ removing the final nonzero remainder modulo $s$ and its effect on
the statistics `partDivCount` ($r_s$) and `sCellCount` ($c_s$), together with small partition
benchmarks (`rc.tex`).

## Main declarations

- `lastRem`, `remLastParts`, `remLast` ($\Delta_s$).
- `rowLen_ofPartition_remLast`, `rowIdxSeq_remLast`, `remSeq_remLast`, `posSeq_remLast`,
  `partDivCount_remLast`.
- `sCellCount_remLast`: deletion lemma characterizing when $c_s(\Delta_s \lambda)$ equals
  $c_s(\lambda)$ versus $c_s(\lambda) + 1$.
- Concrete partition benchmarks: `lam6441`, `lam9753`, `lam9843`.

## Source correspondence

- `rc.tex:669-673`: `lastRem`, `remLast`.
- `Lemma \ref{delete}` (`rc.tex:674-688`): `sCellCount_remLast`.
- `\label{fig:1}` (`rc.tex:230-271`): `lam6441`, `partDivCount_two_lam6441`,
  `sCellCount_two_lam6441`, `sCellSet_two_lam6441`.
- `\label{fig:4}` (`rc.tex:690-711`): `lam9753`, `lam9843`, `sCellCount_three_remLast_lam9753`,
  `sCellCount_three_remLast_lam9843`.
-/

public section

namespace Papers.arxiv_2407_16043

private theorem sort_coe_list_eq {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

private theorem list_getLastD_eq_getLast {α : Type*} {l : List α} (d : α) (h : l ≠ []) :
    l.getLastD d = l.getLast h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some]

/-! ### Last-remainder deletion `\Delta_s` and the deletion lemma -/

/-- The last nonzero remainder $\rho_m$ in `remSeq s lam`, or `0` when `remSeq s lam = []`. -/
@[expose] def lastRem (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  (remSeq s lam).getLastD 0

/-- Explicit unfolding of `lastRem`. -/
theorem lastRem_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    lastRem s lam = (remSeq s lam).getLastD 0 := rfl

/-- When `remSeq s lam = []`, `lastRem s lam = 0`. -/
theorem lastRem_eq_zero_of_remSeq_eq_nil {s n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) : lastRem s lam = 0 := by simp [lastRem_def, hrem]

@[simp, grind =] theorem lastRem_one {n : ℕ} (lam : Nat.Partition n) : lastRem 1 lam = 0 :=
  lastRem_eq_zero_of_remSeq_eq_nil lam (remSeq_one lam)

/-- When `remSeq s lam ≠ []`, `lastRem s lam` is positive. -/
theorem pos_lastRem {s n : ℕ} {lam : Nat.Partition n} (hrem : remSeq s lam ≠ []) :
    0 < lastRem s lam := by
  rw [lastRem_def, list_getLastD_eq_getLast 0 hrem]; exact pos_of_mem_remSeq (List.getLast_mem hrem)

/-- For `0 < s` and `remSeq s lam ≠ []`, `lastRem s lam < s`. -/
theorem lastRem_lt {s n : ℕ} (hs : 0 < s) {lam : Nat.Partition n} (hrem : remSeq s lam ≠ []) :
    lastRem s lam < s := by
  rw [lastRem_def, list_getLastD_eq_getLast 0 hrem]
  exact lt_of_mem_remSeq hs (List.getLast_mem hrem)

/-- `lastRem s lam` never exceeds `n`. -/
theorem lastRem_le_size (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : lastRem s lam ≤ n := by
  by_cases hrem : remSeq s lam = []
  · simp [lastRem_eq_zero_of_remSeq_eq_nil lam hrem]
  · rw [lastRem_def, list_getLastD_eq_getLast 0 hrem]
    exact (List.le_sum_of_mem (List.getLast_mem hrem)).trans (sum_remSeq_le s lam)

private theorem getLast_rowIdxSeq_mem {s n : ℕ} {lam : Nat.Partition n} (hrem : remSeq s lam ≠ []) :
    (rowIdxSeq s lam).getLastD 0 ∈ rowIdxSeq s lam := by
  have hrow : rowIdxSeq s lam ≠ [] := mt rowIdxSeq_eq_nil_iff.mp hrem
  rw [list_getLastD_eq_getLast 0 hrow]; exact List.getLast_mem hrow

private theorem lastRem_eq_mod_getLast_rowIdxSeq {s n : ℕ} {lam : Nat.Partition n}
    (hrem : remSeq s lam ≠ []) :
    lastRem s lam = (partsList lam).getD ((rowIdxSeq s lam).getLastD 0) 0 % s := by
  have hrow : rowIdxSeq s lam ≠ [] := mt rowIdxSeq_eq_nil_iff.mp hrem
  rw [lastRem_def, list_getLastD_eq_getLast 0 hrem]
  simp only [remSeq_eq_map_rowIdxSeq, List.getLast_map, list_getLastD_eq_getLast 0 hrow]

private theorem dvd_getD_of_gt_getLast_rowIdxSeq {s n : ℕ} {lam : Nat.Partition n}
    (hrem : remSeq s lam ≠ []) {j : ℕ} (hj : (rowIdxSeq s lam).getLastD 0 < j) :
    s ∣ (partsList lam).getD j 0 := by
  by_cases hjlen : j < (partsList lam).length
  · by_contra hnd
    have hmem : j ∈ rowIdxSeq s lam := mem_rowIdxSeq.mpr ⟨hjlen, hnd⟩
    have hrow : rowIdxSeq s lam ≠ [] := mt rowIdxSeq_eq_nil_iff.mp hrem
    have hle : j ≤ (rowIdxSeq s lam).getLastD 0 := by
      rw [list_getLastD_eq_getLast 0 hrow]
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [← hget, List.getLast_eq_getElem]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | heq
      · have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_rowIdxSeq s lam)
        have hpos_len : 0 < (rowIdxSeq s lam).length := List.length_pos_of_ne_nil hrow
        exact (hpw k ((rowIdxSeq s lam).length - 1) hk (Nat.sub_lt hpos_len Nat.one_pos) hlt).le
      · simp [heq]
    omega
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hjlen)]; exact dvd_zero s

private theorem getLast_rowIdxSeq_add_one_eq_length {s n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam ≠ [])
    (hp_lt : (partsList lam).getD ((rowIdxSeq s lam).getLastD 0) 0 < s) :
    (rowIdxSeq s lam).getLastD 0 + 1 = (partsList lam).length := by
  set idx := (rowIdxSeq s lam).getLastD 0
  have hidx : idx < (partsList lam).length := (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
  by_contra hne; have hj : idx + 1 < (partsList lam).length := by omega
  have hdvd := dvd_getD_of_gt_getLast_rowIdxSeq hrem (Nat.lt_succ_self idx)
  rw [List.getD_eq_getElem _ _ hj] at hdvd
  have hpos : 0 < (partsList lam)[idx + 1] := lam.parts_pos (mem_partsList.mp (List.getElem_mem _))
  have hle : (partsList lam)[idx + 1] ≤ (partsList lam).getD idx 0 := by
    rw [List.getD_eq_getElem _ _ hidx]
    exact (partsList_sortedGE lam).getElem_ge_getElem_of_le (Nat.le_succ idx)
  have hge : s ≤ (partsList lam)[idx + 1] := Nat.le_of_dvd hpos hdvd; omega

private theorem list_sum_set_add_getElem (l : List ℕ) (idx : ℕ) (hidx : idx < l.length) (x : ℕ) :
    (l.set idx x).sum + l[idx] = l.sum + x := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a l ih =>
    cases idx with
    | zero => simp; omega
    | succ idx =>
      have h := ih idx (Nat.lt_of_succ_lt_succ hidx)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; omega

/-- Multiset of parts before zero-filtering for `remLast`. -/
def remLastParts (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : Multiset ℕ :=
  if remSeq s lam = [] then lam.parts
  else let idx := (rowIdxSeq s lam).getLastD 0; let p := (partsList lam).getD idx 0
    (((partsList lam).set idx (p - lastRem s lam) : List ℕ) : Multiset ℕ)

/-- Explicit unfolding of `remLastParts`. -/
theorem remLastParts_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    remLastParts s lam = if remSeq s lam = [] then lam.parts
      else let idx := (rowIdxSeq s lam).getLastD 0; let p := (partsList lam).getD idx 0
        (((partsList lam).set idx (p - lastRem s lam) : List ℕ) : Multiset ℕ) := by rfl

/-- Sum invariant `(remLastParts s lam).sum = n - lastRem s lam`. -/
theorem sum_remLastParts (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (remLastParts s lam).sum = n - lastRem s lam := by
  by_cases hrem : remSeq s lam = []
  · simp [remLastParts_def, hrem, lastRem_eq_zero_of_remSeq_eq_nil lam hrem, lam.parts_sum]
  · simp only [remLastParts_def, hrem, ↓reduceIte, Multiset.sum_coe]
    set idx := (rowIdxSeq s lam).getLastD 0; set p := (partsList lam).getD idx 0
    have hidx : idx < (partsList lam).length := (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
    have hsum := list_sum_set_add_getElem (partsList lam) idx hidx (p - lastRem s lam)
    have hpeq : (partsList lam)[idx] = p := (List.getD_eq_getElem _ _ hidx).symm
    have hmod_le : lastRem s lam ≤ p := by
      rw [lastRem_eq_mod_getLast_rowIdxSeq hrem]; exact Nat.mod_le _ s
    rw [hpeq, sum_partsList] at hsum; omega

/-- Last-remainder deletion $\Delta_s \lambda \vdash n - \rho_m$: deletes the last nonzero
remainder $\rho_m$ from row $\gamma_m$ of $\lambda$, leaving $\lambda$ unchanged when
`remSeq s lam = []`. -/
def remLast (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : Nat.Partition (n - lastRem s lam) :=
  Nat.Partition.ofSums (n - lastRem s lam) (remLastParts s lam) (sum_remLastParts s lam)

/-- Explicit unfolding of `remLast`. -/
theorem remLast_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    remLast s lam = Nat.Partition.ofSums (n - lastRem s lam) (remLastParts s lam)
      (sum_remLastParts s lam) := by rfl

private theorem sortedGE_set_sub_lastRem {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hrem : remSeq s lam ≠ []) :
    let idx := (rowIdxSeq s lam).getLastD 0; let p := (partsList lam).getD idx 0
    ((partsList lam).set idx (p - lastRem s lam)).SortedGE := by
  intro idx p
  have hidx : idx < (partsList lam).length := (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij; rw [List.length_set] at hi hj; rw [List.getElem_set, List.getElem_set]
  split_ifs with hi_eq hj_eq hj_eq
  · omega
  · have hdvd : s ∣ (partsList lam).getD j 0 := dvd_getD_of_gt_getLast_rowIdxSeq hrem (by omega)
    rw [List.getD_eq_getElem _ _ hj] at hdvd; rcases hdvd with ⟨q, hq⟩
    have hle : s * q ≤ p := by
      dsimp only [p]; rw [← hq, List.getD_eq_getElem _ _ hidx]
      exact (partsList_sortedGE lam).getElem_ge_getElem_of_le (by omega)
    have hr_eq : lastRem s lam = p % s := lastRem_eq_mod_getLast_rowIdxSeq hrem
    have hr_lt : p % s < s := Nat.mod_lt p hs
    have hdiv : p = s * (p / s) + p % s := (Nat.div_add_mod p s).symm
    have hq_le : q ≤ p / s := by
      by_contra! hgt; have h1 : s * (p / s + 1) ≤ s * q := Nat.mul_le_mul_left s hgt
      rw [mul_add, mul_one] at h1; omega
    have hmul : s * q ≤ s * (p / s) := Nat.mul_le_mul_left s hq_le; rw [hq]; omega
  · have hle : p ≤ (partsList lam)[i] := by
      dsimp only [p]; rw [List.getD_eq_getElem _ _ hidx]
      exact (partsList_sortedGE lam).getElem_ge_getElem_of_le (by omega)
    omega
  · exact (partsList_sortedGE lam).getElem_ge_getElem_of_le hij.le

private theorem list_set_eq_take_append_singleton {α : Type*} (l : List α) (i : ℕ)
    (hi : i + 1 = l.length) (x : α) : l.set i x = l.take i ++ [x] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rw [List.length_cons] at hi; have hl : l = [] :=
        List.length_eq_zero_iff.mp (by omega); subst hl; simp
    | succ i => rw [List.length_cons] at hi; simp only [List.set_cons_succ, List.take_succ_cons,
        List.cons_append]; congr 1; exact ih i (by omega)

private theorem set_filter_ne_zero_eq {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hrem : remSeq s lam ≠ []) :
    let idx := (rowIdxSeq s lam).getLastD 0
    let p := (partsList lam).getD idx 0
    ((partsList lam).set idx (p - lastRem s lam)).filter (· != 0) =
      if s ≤ p then (partsList lam).set idx (p - lastRem s lam) else (partsList lam).take idx := by
  intro idx p
  have hidx : idx < (partsList lam).length := (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
  have hr_eq : lastRem s lam = p % s := lastRem_eq_mod_getLast_rowIdxSeq hrem
  split_ifs with hsp
  · rw [List.filter_eq_self]; intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_set] at hj; rw [List.getElem_set]; split_ifs with hji
    · have hdiv : p = s * (p / s) + p % s := (Nat.div_add_mod p s).symm
      have hdiv_pos : 0 < p / s := Nat.div_pos hsp hs
      have hr_lt : p % s < s := Nat.mod_lt p hs
      have : 0 < p - lastRem s lam := by omega
      simpa using this.ne'
    · simpa using (lam.parts_pos (mem_partsList.mp (List.getElem_mem _))).ne'
  · have hp_lt : p < s := Nat.lt_of_not_le hsp
    have hp_sub_zero : p - lastRem s lam = 0 := by rw [hr_eq, Nat.mod_eq_of_lt hp_lt, Nat.sub_self]
    have hidx_last : idx + 1 = (partsList lam).length :=
      getLast_rowIdxSeq_add_one_eq_length lam hrem hp_lt
    rw [list_set_eq_take_append_singleton _ _ hidx_last, hp_sub_zero, List.filter_append]
    have htake : ((partsList lam).take idx).filter (· != 0) = (partsList lam).take idx := by
      rw [List.filter_eq_self]
      exact fun x hx ↦ by simpa using (pos_of_mem_partsList (List.mem_of_mem_take hx)).ne'
    rw [htake]; simp

/-- Sorted parts list of `remLast s lam`. -/
theorem partsList_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    partsList (remLast s lam) =
      if remSeq s lam = [] then partsList lam
      else let idx := (rowIdxSeq s lam).getLastD 0; let p := (partsList lam).getD idx 0
        ((partsList lam).set idx (p - lastRem s lam)).filter (· != 0) := by
  by_cases hrem : remSeq s lam = []
  · simp only [hrem, ↓reduceIte]
    have hparts : (remLast s lam).parts = lam.parts := by
      rw [remLast_def, Nat.Partition.ofSums_parts]
      simp only [remLastParts_def, hrem, ↓reduceIte, Multiset.filter_eq_self]
      exact fun x hx ↦ (lam.parts_pos hx).ne'
    rw [partsList_def, partsList_def, hparts]
  · simp only [hrem, ↓reduceIte]
    have hparts : (remLast s lam).parts = ((((partsList lam).set ((rowIdxSeq s lam).getLastD 0)
        ((partsList lam).getD ((rowIdxSeq s lam).getLastD 0) 0 - lastRem s lam)).filter
        (· != 0) : List ℕ) : Multiset ℕ) := by
      rw [remLast_def, Nat.Partition.ofSums_parts]
      simp only [remLastParts_def, hrem, ↓reduceIte, Multiset.filter_coe]
      exact congrArg ((↑) : List ℕ → Multiset ℕ)
        (List.filter_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx])
    rw [partsList_def, hparts]
    exact sort_coe_list_eq ((sortedGE_set_sub_lastRem hs lam hrem).pairwise.filter _).sortedGE

/-- Row lengths of `remLast s lam` reduce the last nonzero-remainder row by `lastRem s lam`. -/
theorem rowLen_ofPartition_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) (i : ℕ) :
    (YoungDiagram.ofPartition (remLast s lam)).rowLen i =
      if remSeq s lam = [] then (YoungDiagram.ofPartition lam).rowLen i
      else if i = (rowIdxSeq s lam).getLastD 0 then
        (YoungDiagram.ofPartition lam).rowLen i - lastRem s lam
      else (YoungDiagram.ofPartition lam).rowLen i := by
  rw [rowLen_ofPartition_eq_getD_partsList, partsList_remLast hs lam]
  by_cases hrem : remSeq s lam = []
  · simp only [hrem, ↓reduceIte, rowLen_ofPartition_eq_getD_partsList]
  · simp only [hrem, ↓reduceIte]
    set idx := (rowIdxSeq s lam).getLastD 0; set p := (partsList lam).getD idx 0
    have hidx : idx < (partsList lam).length := (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
    rw [set_filter_ne_zero_eq hs lam hrem]
    by_cases hsp : s ≤ p
    · dsimp only [idx, p] at hsp; simp only [hsp, ↓reduceIte]
      by_cases heq : i = idx <;> simp only [heq, ↓reduceIte, rowLen_ofPartition_eq_getD_partsList]
      · subst heq
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx), List.getElem_set_self]
      · by_cases hi : i < (partsList lam).length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi),
            List.getElem_set_ne (Ne.symm heq), List.getD_eq_getElem _ _ hi]
        · rw [List.getD_eq_default _ _ (by rw [List.length_set]; exact Nat.not_lt.mp hi),
            List.getD_eq_default _ _ (Nat.not_lt.mp hi)]
    · dsimp only [idx, p] at hsp; simp only [hsp, ↓reduceIte]
      have hp_lt : p < s := Nat.lt_of_not_le hsp
      by_cases heq : i = idx <;> simp only [heq, ↓reduceIte, rowLen_ofPartition_eq_getD_partsList]
      · have hr_eq : lastRem s lam = p % s := lastRem_eq_mod_getLast_rowIdxSeq hrem
        subst heq
        rw [List.getD_eq_default _ _ (by rw [List.length_take]; exact Nat.min_le_left _ _),
          hr_eq, Nat.mod_eq_of_lt hp_lt, Nat.sub_self]
      · have hidx_last : idx + 1 = (partsList lam).length :=
          getLast_rowIdxSeq_add_one_eq_length lam hrem hp_lt
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
            List.getD_eq_getElem _ _ (by omega)]
        · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
            List.getD_eq_default _ _ (by omega)]

private theorem filter_range_eq_of_false {a b : ℕ} (hab : a ≤ b) (p : ℕ → Bool)
    (h : ∀ j, a ≤ j → j < b → p j = false) :
    (List.range b).filter p = (List.range a).filter p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, List.range_succ, List.filter_append, ih (fun j hj1 hj2 ↦ h j hj1 (by omega))]
    simp [h (a + d) (by omega) (by omega)]

@[simp, grind =] theorem rowIdxSeq_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    rowIdxSeq s (remLast s lam) = (rowIdxSeq s lam).dropLast := by
  by_cases hrem : remSeq s lam = []
  · have hrow : rowIdxSeq s lam = [] := rowIdxSeq_eq_nil_iff.mpr hrem
    have hrem' : remSeq s (remLast s lam) = [] := by
      rw [remSeq_def, partsList_remLast hs lam]; simp only [hrem, ↓reduceIte]
      rw [← remSeq_def, hrem]
    rw [rowIdxSeq_eq_nil_iff.mpr hrem', hrow, List.dropLast_nil]
  · set idx := (rowIdxSeq s lam).getLastD 0
    have hidx_mem := getLast_rowIdxSeq_mem hrem
    have hidx : idx < (partsList lam).length := (mem_rowIdxSeq.mp hidx_mem).1
    have hnd : ¬ s ∣ (partsList lam).getD idx 0 := (mem_rowIdxSeq.mp hidx_mem).2
    have hsub_len : idx ≤ (partsList (remLast s lam)).length := by
      rw [partsList_remLast hs lam]; simp only [hrem, ↓reduceIte]
      rw [set_filter_ne_zero_eq hs lam hrem]; split_ifs
      · rw [List.length_set]; exact hidx.le
      · rw [List.length_take]; exact Nat.le_min.mpr ⟨le_rfl, hidx.le⟩
    have hleft : rowIdxSeq s (remLast s lam) =
        (List.range idx).filter (fun i ↦ !decide (s ∣ (partsList lam).getD i 0)) := by
      rw [rowIdxSeq_def, filter_range_eq_of_false hsub_len _ fun j hj _ ↦ ?_]
      · refine List.filter_congr fun i hi ↦ ?_
        have hne : i ≠ (rowIdxSeq s lam).getLastD 0 := (List.mem_range.mp hi).ne
        rw [← rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_remLast hs lam i]
        simp only [hrem, hne, ↓reduceIte, rowLen_ofPartition_eq_getD_partsList]
      · rw [← rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_remLast hs lam j]
        simp only [hrem, ↓reduceIte]; split_ifs with heq
        · subst heq
          rw [rowLen_ofPartition_eq_getD_partsList, lastRem_eq_mod_getLast_rowIdxSeq hrem]
          simp [Nat.dvd_sub_mod]
        · rw [rowLen_ofPartition_eq_getD_partsList]
          simpa using dvd_getD_of_gt_getLast_rowIdxSeq hrem (lt_of_le_of_ne hj (Ne.symm heq))
    have hright : (rowIdxSeq s lam).dropLast =
        (List.range idx).filter (fun i ↦ !decide (s ∣ (partsList lam).getD i 0)) := by
      rw [rowIdxSeq_def, filter_range_eq_of_false (by omega : idx + 1 ≤ (partsList lam).length)
          _ fun j hj _ ↦ by simpa using dvd_getD_of_gt_getLast_rowIdxSeq hrem (by omega),
        List.range_succ, List.filter_append]
      have hmid : ([idx].filter fun i ↦ !decide (s ∣ (partsList lam).getD i 0)) = [idx] := by
        simpa using hnd
      rw [hmid]; simp
    rw [hleft, hright]

@[simp, grind =] theorem remSeq_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    remSeq s (remLast s lam) = (remSeq s lam).dropLast := by
  by_cases hrem : remSeq s lam = []
  · simp only [hrem, List.dropLast_nil]
    rw [remSeq_def, partsList_remLast hs lam]; simp only [hrem, ↓reduceIte]; rw [← remSeq_def, hrem]
  · rw [remSeq_eq_map_rowIdxSeq, remSeq_eq_map_rowIdxSeq, rowIdxSeq_remLast hs, ← List.map_dropLast]
    refine List.map_congr_left fun i hi ↦ ?_
    have hrow_ne : rowIdxSeq s lam ≠ [] := mt rowIdxSeq_eq_nil_iff.mp hrem
    have hi_ne : i ≠ (rowIdxSeq s lam).getLastD 0 := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
      have hk_len : k < (rowIdxSeq s lam).length - 1 := by rw [← List.length_dropLast]; exact hk
      rw [List.getElem_dropLast hk] at hget
      have hlt : i < (rowIdxSeq s lam).getLastD 0 := by
        rw [← hget, list_getLastD_eq_getLast 0 hrow_ne, List.getLast_eq_getElem]
        exact List.pairwise_iff_getElem.mp (pairwise_lt_rowIdxSeq s lam) k
          ((rowIdxSeq s lam).length - 1) (by omega)
          (Nat.sub_lt (List.length_pos_of_ne_nil hrow_ne) Nat.one_pos) hk_len
      exact hlt.ne
    rw [← rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_remLast hs lam i]
    simp only [hrem, hi_ne, ↓reduceIte, rowLen_ofPartition_eq_getD_partsList]

@[simp, grind =] theorem posSeq_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    posSeq s (remLast s lam) = (posSeq s lam).dropLast := by
  rw [posSeq_def, posSeq_def, rowIdxSeq_remLast hs, List.map_dropLast]

/-- Change in `partDivCount s` under last-remainder deletion `remLast s lam`. -/
theorem partDivCount_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    partDivCount s (remLast s lam) =
      if remSeq s lam = [] then partDivCount s lam
      else if s ≤ (partsList lam).getD ((rowIdxSeq s lam).getLastD 0) 0 then
        partDivCount s lam + 1
      else partDivCount s lam := by
  have h1 := partDivCount_add_length_remSeq s lam
  have h2 := partDivCount_add_length_remSeq s (remLast s lam)
  rw [remSeq_remLast hs, List.length_dropLast] at h2
  split_ifs with hrem hsp
  · rw [hrem, List.length_nil, add_zero] at h1; rw [hrem, List.length_nil] at h2
    have hcard : (remLast s lam).parts.card = lam.parts.card := by
      rw [← length_partsList, ← length_partsList, partsList_remLast hs lam]
      simp only [hrem, ↓reduceIte]
    omega
  · have hpos : 0 < (remSeq s lam).length := List.length_pos_of_ne_nil hrem
    have hcard : (remLast s lam).parts.card = lam.parts.card := by
      rw [← length_partsList, ← length_partsList, partsList_remLast hs lam]
      simp only [hrem, ↓reduceIte]; rw [set_filter_ne_zero_eq hs lam hrem]
      simp only [hsp, ↓reduceIte, List.length_set]
    omega
  · have hpos : 0 < (remSeq s lam).length := List.length_pos_of_ne_nil hrem
    have hidx_last : (rowIdxSeq s lam).getLastD 0 + 1 = (partsList lam).length :=
      getLast_rowIdxSeq_add_one_eq_length lam hrem (Nat.lt_of_not_le hsp)
    have hcard : (remLast s lam).parts.card + 1 = lam.parts.card := by
      rw [← length_partsList, ← length_partsList, partsList_remLast hs lam]
      simp only [hrem, ↓reduceIte]; rw [set_filter_ne_zero_eq hs lam hrem]
      simp only [hsp, ↓reduceIte, List.length_take]; omega
    omega

private theorem nat_div_sub_rem_eq {s a b r : ℕ} (hs : 0 < s) (hr0 : 0 < r) (hrs : r < s)
    (hba : b ≤ a) (hmod : b % s = r) :
    (a - (b - r)) / s = if r ≤ a % s then (a - b) / s else (a - b) / s + 1 := by
  set l := a / s; set rp := a % s; set k := b / s
  have ha : a = s * l + rp := (Nat.div_add_mod a s).symm
  have hb : b = s * k + r := by rw [← hmod]; exact (Nat.div_add_mod b s).symm
  have hrp : rp < s := Nat.mod_lt a hs
  split_ifs with hge
  · have hkl : k ≤ l := by
      by_contra! hgt; have h1 : s * (l + 1) ≤ s * k := Nat.mul_le_mul_left s hgt
      rw [mul_add, mul_one] at h1; omega
    have hm : s * k ≤ s * l := Nat.mul_le_mul_left s hkl
    have h1 : a - (b - r) = s * (l - k) + rp := by rw [ha, hb, Nat.mul_sub_left_distrib]; omega
    have h2 : a - b = s * (l - k) + (rp - r) := by rw [ha, hb, Nat.mul_sub_left_distrib]; omega
    rw [h1, h2, Nat.mul_add_div hs, Nat.mul_add_div hs, Nat.div_eq_of_lt hrp,
      Nat.div_eq_of_lt (by omega : rp - r < s)]
  · have hkl : k < l := by
      by_contra! hle; have h1 : s * l ≤ s * k := Nat.mul_le_mul_left s hle; omega
    have hm : s * k ≤ s * l := Nat.mul_le_mul_left s hkl.le
    have h1 : a - (b - r) = s * (l - k) + rp := by rw [ha, hb, Nat.mul_sub_left_distrib]; omega
    have hmul : s * l - s * k = s * (l - k - 1) + s := by
      have hlk : l - k = (l - k - 1) + 1 := by omega
      rw [← Nat.mul_sub_left_distrib]; conv_lhs => rw [hlk, mul_add, mul_one]
    have h2 : a - b = s * (l - k - 1) + (s + rp - r) := by rw [ha, hb]; omega
    rw [h1, h2, Nat.mul_add_div hs, Nat.mul_add_div hs, Nat.div_eq_of_lt hrp,
      Nat.div_eq_of_lt (by omega : s + rp - r < s), add_zero, add_zero]; omega

private theorem rowIdxSeq_getD_last {s n : ℕ} {lam : Nat.Partition n} (hrem : remSeq s lam ≠ []) :
    (rowIdxSeq s lam).getD ((remSeq s lam).length - 1) 0 = (rowIdxSeq s lam).getLastD 0 := by
  have hrow_ne : rowIdxSeq s lam ≠ [] := mt rowIdxSeq_eq_nil_iff.mp hrem
  rw [← length_rowIdxSeq s lam, List.getD_eq_getElem _ _
      (Nat.sub_lt (List.length_pos_of_ne_nil hrow_ne) Nat.one_pos),
    ← List.getLast_eq_getElem hrow_ne, ← list_getLastD_eq_getLast 0 hrow_ne]

private theorem posSeq_getD_last {s n : ℕ} {lam : Nat.Partition n} (hrem : remSeq s lam ≠ []) :
    (posSeq s lam).getD ((remSeq s lam).length - 1) 0 = (rowIdxSeq s lam).getLastD 0 + 1 := by
  have hpos : 0 < (remSeq s lam).length := List.length_pos_of_ne_nil hrem
  rw [posSeq_def, List.getD_eq_getElem _ _ (by rw [List.length_map, length_rowIdxSeq]; omega),
    List.getElem_map, ← List.getD_eq_getElem _ 0 (by rw [length_rowIdxSeq]; omega),
    rowIdxSeq_getD_last hrem]

private theorem sCellCount_remLast_term_idx {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hrem : remSeq s lam ≠ []) :
    let idx := (rowIdxSeq s lam).getLastD 0
    let D := YoungDiagram.ofPartition lam; let D' := YoungDiagram.ofPartition (remLast s lam)
    (D'.rowLen idx - D'.rowLen (idx + 1)) / s = (D.rowLen idx - D.rowLen (idx + 1)) / s := by
  intro idx D D'
  have h1 : D'.rowLen idx = D.rowLen idx - lastRem s lam := by
    dsimp only [D', D, idx]; rw [rowLen_ofPartition_remLast hs lam]; simp only [hrem, ↓reduceIte]
  have h2 : D'.rowLen (idx + 1) = D.rowLen (idx + 1) := by
    dsimp only [D', D, idx]; rw [rowLen_ofPartition_remLast hs lam]
    have hne : (rowIdxSeq s lam).getLastD 0 + 1 ≠ (rowIdxSeq s lam).getLastD 0 := by omega
    simp only [hrem, hne, ↓reduceIte]
  rw [h1, h2]
  have hdvd_b : s ∣ D.rowLen (idx + 1) := by
    rw [rowLen_ofPartition_eq_getD_partsList]
    exact dvd_getD_of_gt_getLast_rowIdxSeq hrem (Nat.lt_succ_self idx)
  rcases hdvd_b with ⟨l', hl'⟩
  have hanti : D.rowLen (idx + 1) ≤ D.rowLen idx := D.rowLen_anti idx (idx + 1) (Nat.le_succ idx)
  have hr_eq : lastRem s lam = D.rowLen idx % s := by
    rw [lastRem_eq_mod_getLast_rowIdxSeq hrem, rowLen_ofPartition_eq_getD_partsList]
  have hr_lt : lastRem s lam < s := lastRem_lt hs hrem; set k := D.rowLen idx / s
  have hdiv_a : D.rowLen idx = s * k + lastRem s lam := by
    rw [hr_eq]; exact (Nat.div_add_mod (D.rowLen idx) s).symm
  have hl'_le : l' ≤ k := by
    by_contra! hgt; have h1' : s * (k + 1) ≤ s * l' := Nat.mul_le_mul_left s hgt
    rw [mul_add, mul_one] at h1'; omega
  have hmul : s * l' ≤ s * k := Nat.mul_le_mul_left s hl'_le
  have hsub1 : D.rowLen idx - lastRem s lam - D.rowLen (idx + 1) = s * (k - l') := by
    rw [hdiv_a, hl', Nat.mul_sub_left_distrib]; omega
  have hsub2 : D.rowLen idx - D.rowLen (idx + 1) = s * (k - l') + lastRem s lam := by
    rw [hdiv_a, hl', Nat.mul_sub_left_distrib]; omega
  rw [hsub1, hsub2, Nat.mul_div_cancel_left _ hs, Nat.mul_add_div hs,
    Nat.div_eq_of_lt hr_lt, add_zero]

private theorem sCellCount_remLast_prev_iff {s n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam ≠ []) (hidx_pos : 0 < (rowIdxSeq s lam).getLastD 0) :
    let m := (remSeq s lam).length; let idx := (rowIdxSeq s lam).getLastD 0
    (1 < m ∧ (posSeq s lam).getD (m - 2) 0 + 1 = (posSeq s lam).getD (m - 1) 0 ∧
      (remSeq s lam).getD (m - 2) 0 ≥ (remSeq s lam).getD (m - 1) 0) ↔
    (YoungDiagram.ofPartition lam).rowLen (idx - 1) % s ≥ lastRem s lam := by
  intro m idx
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hrem
  have hrow_len : (rowIdxSeq s lam).length = m := length_rowIdxSeq s lam
  have hidx_lt : idx < (partsList lam).length := (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
  have hrow_last : (rowIdxSeq s lam).getD (m - 1) 0 = idx := rowIdxSeq_getD_last hrem
  have hpos_last : (posSeq s lam).getD (m - 1) 0 = idx + 1 := posSeq_getD_last hrem
  have hrem_last : (remSeq s lam).getD (m - 1) 0 = lastRem s lam := by
    rw [lastRem_def, list_getLastD_eq_getLast 0 hrem, List.getLast_eq_getElem hrem,
      List.getD_eq_getElem _ _ (by omega)]
  have hpos_prev_eq : ∀ (hm : 1 < m),
      (posSeq s lam).getD (m - 2) 0 = (rowIdxSeq s lam).getD (m - 2) 0 + 1 := fun hm ↦ by
    rw [posSeq_def, List.getD_eq_getElem _ _ (by rw [List.length_map, hrow_len]; omega),
      List.getElem_map, List.getD_eq_getElem _ _ (by rw [hrow_len]; omega)]
  have hrem_prev_eq : ∀ (hm : 1 < m), (rowIdxSeq s lam).getD (m - 2) 0 = idx - 1 →
      (remSeq s lam).getD (m - 2) 0 = (YoungDiagram.ofPartition lam).rowLen (idx - 1) % s :=
    fun hm h ↦ by
      rw [remSeq_eq_map_rowIdxSeq,
        List.getD_eq_getElem _ _ (by rw [List.length_map, hrow_len]; omega),
        List.getElem_map, ← List.getD_eq_getElem _ 0 (by rw [hrow_len]; omega),
        h, rowLen_ofPartition_eq_getD_partsList]
  constructor
  · rintro ⟨hm_gt, hpos_eq, hrem_ge⟩
    have hidx_prev : (rowIdxSeq s lam).getD (m - 2) 0 = idx - 1 := by
      rw [hpos_prev_eq hm_gt, hpos_last] at hpos_eq; omega
    rwa [← hrem_prev_eq hm_gt hidx_prev, ← hrem_last]
  · intro hge
    have hmod_pos : 0 < (YoungDiagram.ofPartition lam).rowLen (idx - 1) % s :=
      lt_of_lt_of_le (pos_lastRem hrem) hge
    have hnd_prev : ¬ s ∣ (partsList lam).getD (idx - 1) 0 := by
      rw [← rowLen_ofPartition_eq_getD_partsList]; exact mt Nat.mod_eq_zero_of_dvd hmod_pos.ne'
    have hmem_prev : idx - 1 ∈ rowIdxSeq s lam := mem_rowIdxSeq.mpr ⟨by omega, hnd_prev⟩
    have hlt_m : 1 < m := by
      by_contra hm_le; have hm1 : m = 1 := by omega
      have hrow_eq : rowIdxSeq s lam = [idx] := by
        refine List.ext_getElem (by rw [hrow_len, hm1, List.length_singleton]) fun j hj _ ↦ ?_
        have hj0 : j = 0 := by rw [hrow_len, hm1] at hj; omega
        subst hj0; have h0 := hrow_last; rw [hm1, Nat.sub_self] at h0
        rw [← h0, List.getD_eq_getElem _ _ (by rw [hrow_len, hm1]; omega)]; rfl
      rw [hrow_eq, List.mem_singleton] at hmem_prev; omega
    obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hmem_prev
    have hpw := pairwise_lt_rowIdxSeq s lam
    have hk_lt : k < m - 1 := by
      have hk_ne : k ≠ m - 1 := fun hkm ↦ by
        have h0 := hrow_last; rw [List.getD_eq_getElem _ _ (by rw [hrow_len]; omega)] at h0
        subst hkm; rw [h0] at hgetk; omega
      rw [hrow_len] at hk; omega
    have hk_eq : k = m - 2 := by
      by_contra hk_ne
      have hlt1 := List.pairwise_iff_getElem.mp hpw k (m - 2) hk (by rw [hrow_len]; omega)
        (by omega : k < m - 2)
      have hlt2 := List.pairwise_iff_getElem.mp hpw (m - 2) (m - 1) (by rw [hrow_len]; omega)
        (by rw [hrow_len]; omega) (by omega)
      have h0 := hrow_last; rw [List.getD_eq_getElem _ _ (by rw [hrow_len]; omega)] at h0; omega
    have hidx_prev : (rowIdxSeq s lam).getD (m - 2) 0 = idx - 1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hrow_len]; omega)]; simpa [hk_eq] using hgetk
    have hpos_eq : (posSeq s lam).getD (m - 2) 0 + 1 = (posSeq s lam).getD (m - 1) 0 := by
      rw [hpos_prev_eq hlt_m, hidx_prev, hpos_last]; omega
    refine ⟨hlt_m, hpos_eq, ?_⟩; rw [hrem_prev_eq hlt_m hidx_prev, hrem_last]; exact hge

/-- Deletion lemma: for `0 < s` and `remSeq s lam ≠ []`, removing the last nonzero remainder
preserves $c_s$ if either $m = 1$ and $\gamma_1 = 1$, or $1 < m$, $\gamma_{m-1} + 1 = \gamma_m$,
and $\rho_{m-1} \ge \rho_m$; otherwise $c_s$ increases by $1$. -/
theorem sCellCount_remLast {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hrem : remSeq s lam ≠ []) :
    let m := (remSeq s lam).length
    sCellCount s (remLast s lam) =
      if (m = 1 ∧ posSeq s lam = [1]) ∨
          (1 < m ∧ (posSeq s lam).getD (m - 2) 0 + 1 = (posSeq s lam).getD (m - 1) 0 ∧
            (remSeq s lam).getD (m - 2) 0 ≥ (remSeq s lam).getD (m - 1) 0) then
        sCellCount s lam
      else sCellCount s lam + 1 := by
  intro m; have hm_pos : 0 < m := List.length_pos_of_ne_nil hrem
  set D := YoungDiagram.ofPartition lam; set D' := YoungDiagram.ofPartition (remLast s lam)
  set N := lam.parts.card; set idx := (rowIdxSeq s lam).getLastD 0
  have hidx_lt : idx < N := by
    dsimp only [N]; rw [← length_partsList]; exact (mem_rowIdxSeq.mp (getLast_rowIdxSeq_mem hrem)).1
  have hcard_le : (remLast s lam).parts.card ≤ N := by
    dsimp only [N]; rw [← length_partsList, ← length_partsList, partsList_remLast hs lam]
    simp only [hrem, ↓reduceIte]; rw [set_filter_ne_zero_eq hs lam hrem]
    split_ifs <;> simp [List.length_set, List.length_take]
  rw [sCellCount_eq_sum_range_of_le hs lam le_rfl,
    sCellCount_eq_sum_range_of_le hs (remLast s lam) hcard_le]
  have hD' : ∀ i, D'.rowLen i =
      if i = idx then D.rowLen i - lastRem s lam else D.rowLen i := fun i ↦ by
    dsimp only [D', D, idx]; rw [rowLen_ofPartition_remLast hs lam i]; simp only [hrem, ↓reduceIte]
  have hterm_other : ∀ i, i ≠ idx → i + 1 ≠ idx →
      (D'.rowLen i - D'.rowLen (i + 1)) / s = (D.rowLen i - D.rowLen (i + 1)) / s :=
    fun i hi1 hi2 ↦ by rw [hD' i, hD' (i + 1)]; simp only [hi1, hi2, ↓reduceIte]
  have hterm_idx := sCellCount_remLast_term_idx hs lam hrem
  have hrow_len : (rowIdxSeq s lam).length = m := length_rowIdxSeq s lam
  have hpos_len : (posSeq s lam).length = m := length_posSeq s lam
  have hrow_last : (rowIdxSeq s lam).getD (m - 1) 0 = idx := rowIdxSeq_getD_last hrem
  have hpos_last : (posSeq s lam).getD (m - 1) 0 = idx + 1 := posSeq_getD_last hrem
  rcases Nat.eq_zero_or_pos idx with hidx0 | hidx_pos
  · have hm1 : m = 1 := by
      by_contra hm_ne
      have h0_lt := List.pairwise_iff_getElem.mp (pairwise_lt_rowIdxSeq s lam) 0 (m - 1)
        (by rw [hrow_len]; omega) (by rw [hrow_len]; omega) (by omega)
      have hget_last : (rowIdxSeq s lam)[m - 1]'(by rw [hrow_len]; omega) = idx := by
        rw [← hrow_last, List.getD_eq_getElem _ _ (by rw [hrow_len]; omega)]
      omega
    have hpos1 : posSeq s lam = [1] := by
      refine List.ext_getElem (by rw [hpos_len, hm1, List.length_singleton]) fun j hj _ ↦ ?_
      have hj0 : j = 0 := by rw [hpos_len, hm1] at hj; omega
      subst hj0; have h0 := hpos_last; rw [hm1, Nat.sub_self, hidx0] at h0
      rw [← List.getD_eq_getElem _ 0 (by rw [hpos_len, hm1]; omega), h0]; rfl
    have hcond : (m = 1 ∧ posSeq s lam = [1]) ∨
        (1 < m ∧ (posSeq s lam).getD (m - 2) 0 + 1 = (posSeq s lam).getD (m - 1) 0 ∧
          (remSeq s lam).getD (m - 2) 0 ≥ (remSeq s lam).getD (m - 1) 0) := Or.inl ⟨hm1, hpos1⟩
    simp only [hcond, ↓reduceIte]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = idx
    · subst hi; exact hterm_idx
    · exact hterm_other i hi (by omega)
  · have hnot_fst : ¬ (m = 1 ∧ posSeq s lam = [1]) := by
      rintro ⟨hm1, hpos1⟩; have h0 := hpos_last; rw [hm1, Nat.sub_self, hpos1] at h0
      simp only [List.getD_cons_zero] at h0; omega
    have hprev_rem_iff := sCellCount_remLast_prev_iff lam hrem hidx_pos
    have hsplit_sum : ∀ (f : ℕ → ℕ), ∑ i ∈ Finset.range N, f i =
        (∑ i ∈ (Finset.range N).erase (idx - 1), f i) + f (idx - 1) := fun f ↦
      (Finset.add_sum_erase (Finset.range N) f (Finset.mem_range.mpr (by omega))).symm.trans
        (add_comm _ _)
    have hother_erase :
        ∑ i ∈ (Finset.range N).erase (idx - 1), (D'.rowLen i - D'.rowLen (i + 1)) / s =
          ∑ i ∈ (Finset.range N).erase (idx - 1), (D.rowLen i - D.rowLen (i + 1)) / s := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ idx - 1 := (Finset.mem_erase.mp hi).1
      by_cases hi_idx : i = idx
      · subst hi_idx; exact hterm_idx
      · exact hterm_other i hi_idx (by omega)
    rw [hsplit_sum (fun i ↦ (D'.rowLen i - D'.rowLen (i + 1)) / s),
      hsplit_sum (fun i ↦ (D.rowLen i - D.rowLen (i + 1)) / s), hother_erase]
    have hidx_succ : idx - 1 + 1 = idx := by omega
    have hD'_prev : (D'.rowLen (idx - 1) - D'.rowLen (idx - 1 + 1)) / s =
        (D.rowLen (idx - 1) - (D.rowLen idx - lastRem s lam)) / s := by
      rw [hidx_succ, hD' (idx - 1), hD' idx]; simp only [show idx - 1 ≠ idx by omega, ↓reduceIte]
    have hD_prev : (D.rowLen (idx - 1) - D.rowLen (idx - 1 + 1)) / s =
        (D.rowLen (idx - 1) - D.rowLen idx) / s := by rw [hidx_succ]
    have hr_eq : D.rowLen idx % s = lastRem s lam := by
      dsimp only [D, idx]
      rw [lastRem_eq_mod_getLast_rowIdxSeq hrem, rowLen_ofPartition_eq_getD_partsList]
    have hdiv := nat_div_sub_rem_eq hs (pos_lastRem hrem) (lastRem_lt hs hrem)
      (D.rowLen_anti (idx - 1) idx (by omega)) hr_eq
    rw [hD'_prev, hD_prev, hdiv]
    by_cases hge : lastRem s lam ≤ D.rowLen (idx - 1) % s
    · have hcond : (m = 1 ∧ posSeq s lam = [1]) ∨
          (1 < m ∧ (posSeq s lam).getD (m - 2) 0 + 1 = (posSeq s lam).getD (m - 1) 0 ∧
            (remSeq s lam).getD (m - 2) 0 ≥ (remSeq s lam).getD (m - 1) 0) :=
        Or.inr (hprev_rem_iff.mpr hge)
      simp only [hge, hcond, ↓reduceIte]
    · have hfalse : ¬ ((m = 1 ∧ posSeq s lam = [1]) ∨
          (1 < m ∧ (posSeq s lam).getD (m - 2) 0 + 1 = (posSeq s lam).getD (m - 1) 0 ∧
            (remSeq s lam).getD (m - 2) 0 ≥ (remSeq s lam).getD (m - 1) 0)) := by
        rintro (h | h)
        · exact hnot_fst h
        · exact hge (hprev_rem_iff.mp h)
      simp only [hge, hfalse, ↓reduceIte, add_assoc]

/-! ### Benchmark Examples -/

private theorem sCellCount_of_partsList_four {s n a b c d : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) (hparts : lam.parts = {a, b, c, d})
    (hlist : partsList lam = [a, b, c, d]) :
    sCellCount s lam = (a - b) / s + (b - c) / s + (c - d) / s + d / s := by
  rw [sCellCount_eq_sum_range hs lam, hparts]
  have hcard : ({a, b, c, d} : Multiset ℕ).card = 4 := by simp
  rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [rowLen_ofPartition_eq_getD_partsList, hlist, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_nil, zero_add, Nat.sub_zero]

/-- Benchmark partition $\lambda = (6, 4, 4, 1) \vdash 15$. -/
@[expose] def lam6441 : Nat.Partition 15 := Nat.Partition.ofSums 15 {6, 4, 4, 1} (by decide)

/-- Explicit unfolding of `lam6441`. -/
theorem lam6441_def : lam6441 = Nat.Partition.ofSums 15 {6, 4, 4, 1} (by decide) := rfl

@[simp, grind =] theorem lam6441_parts : lam6441.parts = {6, 4, 4, 1} := by
  simp [lam6441_def, Multiset.filter_eq_self]

@[simp, grind =] theorem partsList_lam6441 : partsList lam6441 = [6, 4, 4, 1] := by
  rw [partsList_def, lam6441_parts]
  exact sort_coe_list_eq (by decide : [6, 4, 4, 1].Pairwise (· ≥ ·)).sortedGE

/-- Verification of $r_2((6, 4, 4, 1)) = 3$. -/
theorem partDivCount_two_lam6441 : partDivCount 2 lam6441 = 3 := by
  rw [partDivCount_eq_countP_partsList, partsList_lam6441]; decide

/-- Verification of $c_2((6, 4, 4, 1)) = 2$. -/
theorem sCellCount_two_lam6441 : sCellCount 2 lam6441 = 2 := by
  rw [sCellCount_of_partsList_four (by decide : 0 < 2) lam6441 lam6441_parts partsList_lam6441]

/-- Exact $2$-cells of $(6, 4, 4, 1)$ (`(0, 4)` and `(2, 2)` in $0$-based coordinates). -/
theorem sCellSet_two_lam6441 : sCellSet 2 lam6441 = {(0, 4), (2, 2)} := by
  ext ⟨i, j⟩
  rw [mem_sCellSet, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.legLength_eq_zero_iff,
    YoungDiagram.mem_iff_lt_rowLen, not_lt, YoungDiagram.armLength_def,
    rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_eq_getD_partsList, partsList_lam6441]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi
  · change (j < 6 ∧ 4 ≤ j ∧ 2 ∣ 6 - j - 1 + 1) ↔ (0 = 0 ∧ j = 4) ∨ (0 = 2 ∧ j = 2); omega
  · change (j < 4 ∧ 4 ≤ j ∧ 2 ∣ 4 - j - 1 + 1) ↔ (1 = 0 ∧ j = 4) ∨ (1 = 2 ∧ j = 2); omega
  · change (j < 4 ∧ 1 ≤ j ∧ 2 ∣ 4 - j - 1 + 1) ↔ (2 = 0 ∧ j = 4) ∨ (2 = 2 ∧ j = 2); omega
  · change (j < 1 ∧ 0 ≤ j ∧ 2 ∣ 1 - j - 1 + 1) ↔ (3 = 0 ∧ j = 4) ∨ (3 = 2 ∧ j = 2); omega
  · have h1 : [6, 4, 4, 1].getD i 0 = 0 := List.getD_eq_default _ _ (by simp; omega); rw [h1]; omega

/-- Benchmark partition $\lambda_1 = (9, 7, 5, 3) \vdash 24$. -/
@[expose] def lam9753 : Nat.Partition 24 := Nat.Partition.ofSums 24 {9, 7, 5, 3} (by decide)

/-- Explicit unfolding of `lam9753`. -/
theorem lam9753_def : lam9753 = Nat.Partition.ofSums 24 {9, 7, 5, 3} (by decide) := rfl

@[simp, grind =] theorem lam9753_parts : lam9753.parts = {9, 7, 5, 3} := by
  simp [lam9753_def, Multiset.filter_eq_self]

@[simp, grind =] theorem partsList_lam9753 : partsList lam9753 = [9, 7, 5, 3] := by
  rw [partsList_def, lam9753_parts]
  exact sort_coe_list_eq (by decide : [9, 7, 5, 3].Pairwise (· ≥ ·)).sortedGE

/-- Benchmark partition $\lambda_2 = (9, 8, 4, 3) \vdash 24$. -/
@[expose] def lam9843 : Nat.Partition 24 := Nat.Partition.ofSums 24 {9, 8, 4, 3} (by decide)

/-- Explicit unfolding of `lam9843`. -/
theorem lam9843_def : lam9843 = Nat.Partition.ofSums 24 {9, 8, 4, 3} (by decide) := rfl

@[simp, grind =] theorem lam9843_parts : lam9843.parts = {9, 8, 4, 3} := by
  simp [lam9843_def, Multiset.filter_eq_self]

@[simp, grind =] theorem partsList_lam9843 : partsList lam9843 = [9, 8, 4, 3] := by
  rw [partsList_def, lam9843_parts]
  exact sort_coe_list_eq (by decide : [9, 8, 4, 3].Pairwise (· ≥ ·)).sortedGE

/-- Deletion increases `sCellCount 3` by `1` on `(9, 7, 5, 3)`: `1 ↦ 2`. -/
theorem sCellCount_three_remLast_lam9753 :
    sCellCount 3 (remLast 3 lam9753) = sCellCount 3 lam9753 + 1 ∧ sCellCount 3 lam9753 = 1 := by
  have hrem : remSeq 3 lam9753 = [1, 2] := by rw [remSeq_def, partsList_lam9753]; decide
  have hpos : posSeq 3 lam9753 = [2, 3] := by
    rw [posSeq_def, rowIdxSeq_def, partsList_lam9753]; decide
  have hdel := sCellCount_remLast (by decide : 0 < 3) lam9753 (by rw [hrem]; decide)
  dsimp only at hdel; rw [hrem, hpos] at hdel
  have hcond : ¬ ((2 = 1 ∧ [2, 3] = [1]) ∨
      (1 < 2 ∧ [2, 3].getD (2 - 2) 0 + 1 = [2, 3].getD (2 - 1) 0 ∧
        [1, 2].getD (2 - 2) 0 ≥ [1, 2].getD (2 - 1) 0)) := by decide
  rw [List.length_cons, List.length_singleton] at hdel
  simp only [show 1 + 1 = 2 from rfl, hcond, ↓reduceIte] at hdel; refine ⟨hdel, ?_⟩
  rw [sCellCount_of_partsList_four (by decide : 0 < 3) lam9753 lam9753_parts partsList_lam9753]

/-- Deletion preserves `sCellCount 3 = 2` on `(9, 8, 4, 3)`. -/
theorem sCellCount_three_remLast_lam9843 :
    sCellCount 3 (remLast 3 lam9843) = sCellCount 3 lam9843 ∧ sCellCount 3 lam9843 = 2 := by
  have hrem : remSeq 3 lam9843 = [2, 1] := by rw [remSeq_def, partsList_lam9843]; decide
  have hpos : posSeq 3 lam9843 = [2, 3] := by
    rw [posSeq_def, rowIdxSeq_def, partsList_lam9843]; decide
  have hdel := sCellCount_remLast (by decide : 0 < 3) lam9843 (by rw [hrem]; decide)
  dsimp only at hdel; rw [hrem, hpos] at hdel
  have hcond : (2 = 1 ∧ [2, 3] = [1]) ∨
      (1 < 2 ∧ [2, 3].getD (2 - 2) 0 + 1 = [2, 3].getD (2 - 1) 0 ∧
        [2, 1].getD (2 - 2) 0 ≥ [2, 1].getD (2 - 1) 0) := by decide
  rw [List.length_cons, List.length_singleton] at hdel
  simp only [show 1 + 1 = 2 from rfl, hcond, ↓reduceIte] at hdel; refine ⟨hdel, ?_⟩
  rw [sCellCount_of_partsList_four (by decide : 0 < 3) lam9843 lam9843_parts partsList_lam9843]

end Papers.arxiv_2407_16043
