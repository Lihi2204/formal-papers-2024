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

public import Papers.arxiv_2407_16043.GeneralInvolution
public import Papers.arxiv_2407_16043.LastRemainderDeletion

/-!
# Concrete Benchmarks for the General $s$-Conjugation Involution (`arXiv:2407.16043`)

Machine-verified benchmarks for the examples, figures, and remarks accompanying the general
$s$-conjugation involution (`rc.tex`).

## Main declarations
- **Introductory examples**: `partsList_conjugate_lam6441`, `lam39`, `remSeq_four_lam39`.
- **Classification and involution order at $n = 37, s = 3$**: `ex1Fig2_1`--`ex1Fig2_5`,
  `ex1Fig3_1`--`ex1Fig3_5`, `nodup_ex1Fig2`, `nodup_ex1Fig3`, `stats_of_mem_ex1Fig2`,
  `stats_of_mem_ex1Fig3`, `filter_ex1Fig2_eq`, `filter_ex1Fig3_eq`, `partCount_ex1_two_three`,
  `partCount_ex1_three_two`, `generalInvolution_ex1Fig2_1`--`generalInvolution_ex1Fig2_5`,
  `map_generalInvolution_ex1Fig2`.
- **Full trace at $n = 80, s = 3$**: `lamFig7`, `lamFig30`, `muPlusFig9`, `muPlusTransFig20`,
  `kappaPlusFig20`, `generalInvolution_three_lamFig7`.

## Source correspondence
- `\label{fig:1}` (`rc.tex:248-251`): `partsList_conjugate_lam6441`.
- `rc.tex:279`: `lam39`, `remSeq_four_lam39`.
- `Example \ref{ex:1}`, `\label{fig:2}`, `\label{fig:3}` (`rc.tex:288-463`):
  `ex1Fig2_1`--`ex1Fig2_5`, `ex1Fig3_1`--`ex1Fig3_5`, `filter_ex1Fig2_eq`, `filter_ex1Fig3_eq`,
  `partCount_ex1_two_three`, `partCount_ex1_three_two`.
- `Remark` (`rc.tex:1375-1381`): `generalInvolution_ex1Fig2_1`--`generalInvolution_ex1Fig2_5`,
  `map_generalInvolution_ex1Fig2`.
- `\label{fig:7}`--`\label{fig:9}`, `\label{fig:20}`, `\label{fig:30}`
  (`rc.tex:1033-1088, 1180-1331, 1350-1373`): `lamFig7`, `lamFig30`, `muPlusFig9`,
  `muPlusTransFig20`, `kappaPlusFig20`, `generalInvolution_three_lamFig7`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2407_16043
open Nat (Partition)
open YoungDiagram hiding ofPartition transpose

/-! ### Fast Pure-`Bool` Combinatorial Evaluators -/

private lemma parts_ofSums_coe {n : ℕ} {l : List ℕ} (hsum : (l : Multiset ℕ).sum = n)
    (hpos : ∀ x ∈ l, 0 < x) :
    (Partition.ofSums n (l : Multiset ℕ) hsum).parts = (l : Multiset ℕ) := by
  rw [Partition.ofSums_parts]
  exact Multiset.filter_eq_self.mpr fun x hx ↦ ne_of_gt (hpos x (Multiset.mem_coe.mp hx))
private lemma partsList_ofSums_coe {n : ℕ} (l : List ℕ)
    (hsum : (l : Multiset ℕ).sum = n := by decide) (hpos : ∀ x ∈ l, 0 < x := by decide)
    (hl : l.Pairwise (· ≥ ·) := by decide) :
    partsList (Partition.ofSums n (l : Multiset ℕ) hsum) = l := by
  rw [partsList_def, parts_ofSums_coe hsum hpos, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hl
private lemma sum_finset_range_eq_list (N : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range N, f i = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
private def listSCellCount (s : ℕ) (L : List ℕ) : ℕ :=
  ((List.range L.length).map fun i ↦ (L.getD i 0 - L.getD (i + 1) 0) / s).sum
private lemma sCellCount_eq_listSCellCount {s n : ℕ} (hs : 0 < s) (lam : Partition n) :
    sCellCount s lam = listSCellCount s (partsList lam) := by
  rw [sCellCount_eq_sum_range hs, ← length_partsList, sum_finset_range_eq_list, listSCellCount]
  exact congrArg List.sum (List.map_congr_left fun i _ ↦ by
    rw [rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_eq_getD_partsList])
private lemma lt_countP_iff_lt_getD {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i r : ℕ) :
    r < (l.countP fun x ↦ decide (i < x)) ↔ i < l.getD r 0 := by
  induction l generalizing r with
  | nil => simp
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hl with ⟨ha_ge, htl⟩
    by_cases hia : i < a
    · rw [List.countP_cons_of_pos (p := fun x ↦ decide (i < x)) (decide_eq_true hia)]
      rcases r with _ | r <;> [simp [hia]; simp [ih htl _]]
    · have hzero : (a :: tl).countP (fun x ↦ decide (i < x)) = 0 :=
        List.countP_eq_zero.mpr fun x hx ↦ by
          simp only [decide_eq_true_eq]; rcases List.mem_cons.mp hx with rfl | hxtl
          exacts [hia, by have := ha_ge x hxtl; omega]
      rw [hzero]; simp only [Nat.not_lt_zero, false_iff, not_lt]
      rcases r with _ | r
      · simp only [List.getD_cons_zero]; omega
      · simp only [List.getD_cons_succ]
        by_cases hlt : r < tl.length
        · rw [List.getD_eq_getElem _ _ hlt]; have := ha_ge tl[r] (List.getElem_mem hlt); omega
        · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlt)]; exact Nat.zero_le _
private lemma colLen_eq_countP_of_rowLen_eq_getD (D : YoungDiagram) {l : List ℕ}
    (hrow : ∀ r, D.rowLen r = l.getD r 0) (i : ℕ) :
    D.colLen i = l.countP (fun x ↦ decide (i < x)) := by
  have hl : l.Pairwise (· ≥ ·) := List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
    have h1 := hrow a; rw [List.getD_eq_getElem _ _ ha] at h1
    have h2 := hrow b; rw [List.getD_eq_getElem _ _ hb] at h2
    exact h1 ▸ h2 ▸ D.rowLen_anti a b hab.le
  exact eq_of_forall_lt_iff fun r ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hrow, lt_countP_iff_lt_getD hl]
private lemma countP_eq_getD_of_all {l₁ l₂ : List ℕ}
    (hall : ((List.range (max l₂.length (l₁.getD 0 0))).all
      fun i ↦ l₂.getD i 0 == l₁.countP fun x ↦ decide (i < x)) = true)
    (hl₁ : l₁.Pairwise (· ≥ ·)) (i : ℕ) :
    l₁.countP (fun x ↦ decide (i < x)) = l₂.getD i 0 := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hall
  by_cases hi : i < max l₂.length (l₁.getD 0 0)
  · exact (hall i hi).symm
  · rw [List.getD_eq_default _ _ (by omega), List.countP_eq_zero]
    intro x hx; simp only [decide_eq_true_eq, not_lt]
    rcases l₁ with _ | ⟨a, tl⟩
    · cases hx
    · rcases List.pairwise_cons.mp hl₁ with ⟨ha, _⟩; simp only [List.getD_cons_zero] at hi
      rcases List.mem_cons.mp hx with rfl | hxtl <;> [omega; (have := ha x hxtl; omega)]
private def MatchesState (D : RemainderDiagram) (st : List ℕ × List ℕ) : Prop :=
  (∀ i, D.interior.rowLen i = st.1.getD i 0) ∧ D.colouredRowsList = st.2
private def simIsYellow (rem γ : List ℕ) (k idx : ℕ) : Bool :=
  Nat.blt k idx && Nat.ble (rem.getD idx 0) (rem.getD (idx - 1) 0) &&
    (γ.getD (idx - 1) 0 + 1 == γ.getD idx 0)
private def simGreenList (rem rows γ : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range γ.length).filter fun idx ↦ !simIsYellow rem γ k idx).map
    fun idx ↦ (γ.getD idx 0, rows.getD (γ.getD idx 0) 0)
private def simYellowList (rem rows γ : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range γ.length).filter fun idx ↦ simIsYellow rem γ k idx).map
    fun idx ↦ (γ.getD idx 0, rows.getD (γ.getD idx 0) 0)
private lemma green_and_yellow_of_matchesState {D : RemainderDiagram} {rem rows γ : List ℕ}
    {k : ℕ} (hD : D.IsPartiallyReduced rem k) (hm : MatchesState D (rows, γ)) :
    D.green = (simGreenList rem rows γ k).toFinset ∧
      D.yellow = (simYellowList rem rows γ k).toFinset := by
  rcases hm with ⟨hrow, hγ⟩; dsimp only at hrow hγ
  have hyel_iff : ∀ idx (hidx : idx < γ.length),
      (γ[idx], rows.getD γ[idx] 0) ∈ D.yellow ↔ simIsYellow rem γ k idx = true := fun idx hidx ↦ by
    have h1 := hD.2 idx (hγ ▸ hidx); simp only [hγ] at h1; rw [hrow] at h1
    simp only [h1, simIsYellow, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq, ge_iff_le,
      and_assoc, List.getD_eq_getElem _ _ hidx]
  refine ⟨?_, ?_⟩ <;> ext c
  · simp only [simGreenList, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      Bool.not_eq_true']
    refine ⟨fun hg ↦ ?_, fun ⟨idx, ⟨hidx, hf⟩, hce⟩ ↦ ?_⟩
    · have hcol := RemainderDiagram.mem_coloured.mpr (.inl hg)
      have hsnd := RemainderDiagram.snd_eq_rowLen_of_mem_coloured hcol
      have hcr := RemainderDiagram.mem_colouredRows.mpr (by rwa [← hsnd])
      have hmem_γ : c.1 ∈ γ := by rw [← hγ]; exact RemainderDiagram.mem_colouredRowsList.mpr hcr
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_γ
      have hc_eq : c = (γ[idx], rows.getD γ[idx] 0) :=
        Prod.ext hget.symm (hsnd.trans (by rw [hrow, hget]))
      have hny := Finset.disjoint_left.mp D.green_yellow_disjoint hg; rw [hc_eq] at hny
      exact ⟨idx, ⟨hidx, Bool.eq_false_iff.mpr fun ht ↦ hny ((hyel_iff idx hidx).mpr ht)⟩,
        by rw [List.getD_eq_getElem _ _ hidx, hc_eq]⟩
    · subst hce; rw [List.getD_eq_getElem _ _ hidx]
      have hmem_γ : γ[idx] ∈ D.colouredRowsList := by rw [hγ]; exact List.getElem_mem hidx
      have hcol : (γ[idx], rows.getD γ[idx] 0) ∈ D.coloured := by
        rw [← hrow]; exact RemainderDiagram.mem_colouredRows.mp
          (RemainderDiagram.mem_colouredRowsList.mp hmem_γ)
      exact (RemainderDiagram.mem_coloured.mp hcol).resolve_right fun hy ↦ by
        rw [(hyel_iff idx hidx).mp hy] at hf; cases hf
  · simp only [simYellowList, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨fun hc ↦ ?_, fun ⟨idx, ⟨hidx, hy⟩, hce⟩ ↦ ?_⟩
    · have hcr := RemainderDiagram.mem_colouredRows.mpr (by
        rw [← D.yellow_snd_eq_rowLen c hc]; exact RemainderDiagram.mem_coloured.mpr (.inr hc))
      have hmem_γ : c.1 ∈ γ := by rw [← hγ]; exact RemainderDiagram.mem_colouredRowsList.mpr hcr
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_γ
      have hc_eq : c = (γ[idx], rows.getD γ[idx] 0) :=
        Prod.ext hget.symm ((D.yellow_snd_eq_rowLen c hc).trans (by rw [hrow, hget]))
      have hc' := hc; rw [hc_eq] at hc'
      exact ⟨idx, ⟨hidx, (hyel_iff idx hidx).mp hc'⟩,
        by rw [List.getD_eq_getElem _ _ hidx, hc_eq]⟩
    · subst hce; rw [List.getD_eq_getElem _ _ hidx]; exact (hyel_iff idx hidx).mpr hy
private def simShift3A (γ : List ℕ) (j : ℕ) : List ℕ :=
  (List.range γ.length).map fun i ↦ if Nat.ble i j then γ.getD i 0 + 1 else γ.getD i 0
private def simShift3B (γ : List ℕ) (j : ℕ) : List ℕ :=
  (List.range γ.length).map fun i ↦
    if i == 0 then 0 else if Nat.ble i (j + 1) then γ.getD (i - 1) 0 + 1 else γ.getD i 0
private lemma simShift3A_eq (γ : List ℕ) (j : ℕ) :
    simShift3A γ j = RemainderDiagram.shiftRows3A γ j := by
  refine List.ext_getElem (by simp [simShift3A]) fun i hi₁ _ ↦ ?_
  have hi : i < γ.length := by simpa [simShift3A] using hi₁
  have hget : (RemainderDiagram.shiftRows3A γ j)[i] = if i ≤ j then γ[i] + 1 else γ[i] :=
    List.getElem_ofFn _
  rw [hget]
  simp only [simShift3A, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  by_cases hij : i ≤ j <;> simp [hij, Nat.ble_eq]
private lemma simShift3B_eq (γ : List ℕ) (j : ℕ) :
    simShift3B γ j = RemainderDiagram.shiftRows3B γ j := by
  refine List.ext_getElem (by simp [simShift3B]) fun i hi₁ _ ↦ ?_
  have hi : i < γ.length := by simpa [simShift3B] using hi₁
  have hget : (RemainderDiagram.shiftRows3B γ j)[i] =
      if i = 0 then 0 else if i ≤ j + 1 then γ.getD (i - 1) 0 + 1 else γ[i] := List.getElem_ofFn _
  rw [hget]
  simp only [simShift3B, List.getElem_map, List.getElem_range, List.getD_eq_getElem γ 0 hi]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · by_cases hij : i ≤ j + 1 <;> simp [hi0, hij, Nat.ble_eq]
private def simReduceStep (rem : List ℕ) (st : List ℕ × List ℕ) (j : ℕ) : List ℕ × List ℕ :=
  if Nat.blt (j + 1) rem.length && Nat.ble (rem.getD (j + 1) 0) (rem.getD j 0) then
    let N := max st.1.length (st.2.getD j 0 + 1)
    ((List.range N).map fun i ↦ st.1.getD i 0 + if (st.2.take (j + 1)).elem i then 1 else 0,
      if st.2.getD j 0 + 1 == st.2.getD (j + 1) 0 then simShift3B st.2 j else simShift3A st.2 j)
  else st
private lemma matchesState_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) {st : List ℕ × List ℕ}
    (hm : MatchesState D st) :
    MatchesState (RemainderDiagram.reduceStep rem j D) (simReduceStep rem st j) := by
  rcases st with ⟨rows, γ⟩; rcases hm with ⟨hrow, hγ⟩; dsimp only at hrow hγ
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · obtain ⟨hrow_step, hlist_step⟩ :=
      RemainderDiagram.colouredRowsList_and_rowLen_reduceStep hj hdesc hD
    have hbcond : (Nat.blt (j + 1) rem.length &&
        Nat.ble (rem.getD (j + 1) 0) (rem.getD j 0)) = true := by
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hj, hdesc⟩
    simp only [MatchesState, simReduceStep, hbcond, ↓reduceIte]
    have hj_γ : j + 1 < D.colouredRowsList.length :=
      (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
    have hj_γ' : j + 1 < γ.length := hγ ▸ hj_γ
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hrow_step i, hrow i, hγ]
      set N := max rows.length (γ.getD j 0 + 1)
      set R := (List.range N).map fun idx ↦
        rows.getD idx 0 + if (γ.take (j + 1)).elem idx then 1 else 0
      by_cases hi : i < N
      · rw [List.getD_eq_getElem R 0 (by simp [R, hi])]
        simp only [R, List.getElem_map, List.getElem_range, List.mem_toFinset]
        by_cases hm_i : i ∈ γ.take (j + 1) <;> simp [hm_i]
      · rw [List.getD_eq_default R 0 (by simp [R]; omega), List.getD_eq_default rows 0 (by omega)]
        have hnot : i ∉ (γ.take (j + 1)).toFinset := by
          rw [List.mem_toFinset, List.mem_iff_getElem]; rintro ⟨k, hk, rfl⟩
          rw [List.length_take] at hk; rw [List.getElem_take] at hi
          have hpw : γ.Pairwise (· < ·) := by rw [← hγ]; exact D.colouredRowsList_pairwise_lt
          have hle : γ[k]'(by omega) ≤ γ[j]'(by omega) :=
            (eq_or_lt_of_le (by omega : k ≤ j)).elim (fun e ↦ by subst e; exact le_rfl)
              fun hlt ↦ (List.pairwise_iff_getElem.mp hpw k j (by omega) (by omega) hlt).le
          have := List.getD_eq_getElem γ 0 (by omega : j < γ.length); omega
        simp [hnot]
    · rw [hlist_step]
      have hy_iff : (D.colouredRowsList.getD (j + 1) 0,
          D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow ↔
          γ.getD j 0 + 1 = γ.getD (j + 1) 0 := by
        rw [List.getD_eq_getElem _ _ hj_γ, hD.2 (j + 1) hj_γ, Nat.add_sub_cancel]
        simp only [Nat.lt_succ_self, hdesc, true_and, hγ]
        rw [List.getD_eq_getElem γ 0 (by omega : j < γ.length), List.getD_eq_getElem γ 0 hj_γ']
      by_cases hadj : γ.getD j 0 + 1 = γ.getD (j + 1) 0
      · rw [ite_eq_left (hy_iff.mpr hadj), ite_eq_left (beq_iff_eq.mpr hadj), simShift3B_eq, hγ]
      · have hbeq : ¬ (γ.getD j 0 + 1 == γ.getD (j + 1) 0) = true := by rwa [beq_iff_eq]
        rw [ite_eq_right (mt hy_iff.mp hadj), ite_eq_right hbeq, simShift3A_eq, hγ]
  · have hbcond : (Nat.blt (j + 1) rem.length &&
        Nat.ble (rem.getD (j + 1) 0) (rem.getD j 0)) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hdesc (by
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h; exact h.2)
    simp only [MatchesState, simReduceStep, hbcond, Bool.false_eq_true, ↓reduceIte]
    rw [RemainderDiagram.reduceStep_of_lt hdesc]; exact ⟨hrow, hγ⟩
private def simReduce (rem rows γ : List ℕ) : List ℕ × List ℕ :=
  (List.range (rem.length - 1)).foldl (simReduceStep rem) (rows, γ)
private lemma matchesState_reduceDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) {rows γ : List ℕ}
    (hm : MatchesState D.1 (rows, γ)) :
    MatchesState (RemainderDiagram.reduceDiagramEquiv rem D).1 (simReduce rem rows γ) := by
  rw [RemainderDiagram.val_reduceDiagramEquiv_eq_foldl, simReduce]
  suffices ∀ k ≤ rem.length - 1,
      ((List.range k).foldl (fun acc j ↦ RemainderDiagram.reduceStep rem j acc)
        D.1).IsPartiallyReduced rem k ∧
      MatchesState ((List.range k).foldl (fun acc j ↦ RemainderDiagram.reduceStep rem j acc) D.1)
        ((List.range k).foldl (simReduceStep rem) (rows, γ)) from (this _ le_rfl).2
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨(RemainderDiagram.isPartiallyReduced_zero_iff D.1 rem).mpr D.2, hm⟩
  | succ k ih =>
    intro hk; obtain ⟨hpr, hms⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨RemainderDiagram.isPartiallyReduced_reduceStep (by omega) hpr,
      matchesState_reduceStep (by omega) hpr hms⟩
private lemma matchesState_ofPartition {s n : ℕ} (lam : Partition n) :
    MatchesState (RemainderDiagram.ofPartition s lam)
      ((partsList lam).map (· / s), rowIdxSeq s lam) := by
  refine ⟨fun i ↦ ?_, RemainderDiagram.colouredRowsList_ofPartition s lam⟩; dsimp only
  rw [RemainderDiagram.interior_ofPartition, rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList]
  by_cases hi : i < (partsList lam).length
  · rw [List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi),
      List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.not_lt.mp hi), Nat.zero_div]
private lemma rowIdxSeq_eq_mod_filter (s : ℕ) {n : ℕ} (lam : Partition n) {L : List ℕ}
    (hL : partsList lam = L) :
    rowIdxSeq s lam = (List.range L.length).filter fun i ↦ L.getD i 0 % s != 0 := by
  rw [rowIdxSeq_def, hL]; refine List.filter_congr fun i _ ↦ ?_
  simp only [Nat.dvd_iff_mod_eq_zero]; cases h : L.getD i 0 % s == 0 <;> simp_all
private lemma ofPartition_green_yellow {s n : ℕ} (lam : Partition n) {L : List ℕ}
    (hL : partsList lam = L) :
    let rem := (L.map (· % s)).filter (· != 0)
    let idx := (List.range L.length).filter fun i ↦ L.getD i 0 % s != 0
    (RemainderDiagram.ofPartition s lam).green = (simGreenList rem (L.map (· / s)) idx 0).toFinset ∧
      (RemainderDiagram.ofPartition s lam).yellow =
        (simYellowList rem (L.map (· / s)) idx 0).toFinset := by
  intro rem idx
  have hm := matchesState_ofPartition (s := s) lam; rw [hL, rowIdxSeq_eq_mod_filter s lam hL] at hm
  have hpr : (RemainderDiagram.ofPartition s lam).IsPartiallyReduced rem 0 := by
    rw [RemainderDiagram.isPartiallyReduced_zero_iff,
      show rem = remSeq s lam by rw [remSeq_def, hL]]
    exact RemainderDiagram.isCompatible_ofPartition s lam
  exact green_and_yellow_of_matchesState hpr hm
private lemma ofPartition_green_eq {s n : ℕ} {lam : Partition n} {L : List ℕ}
    {G : List (ℕ × ℕ)} (hL : partsList lam = L)
    (h : simGreenList ((L.map (· % s)).filter (· != 0)) (L.map (· / s))
      ((List.range L.length).filter fun i ↦ L.getD i 0 % s != 0) 0 = G) :
    (RemainderDiagram.ofPartition s lam).green = G.toFinset := by
  rw [(ofPartition_green_yellow lam hL).1, h]
private lemma ofPartition_yellow_eq {s n : ℕ} {lam : Partition n} {L : List ℕ}
    {Y : List (ℕ × ℕ)} (hL : partsList lam = L)
    (h : simYellowList ((L.map (· % s)).filter (· != 0)) (L.map (· / s))
      ((List.range L.length).filter fun i ↦ L.getD i 0 % s != 0) 0 = Y) :
    (RemainderDiagram.ofPartition s lam).yellow = Y.toFinset := by
  rw [(ofPartition_green_yellow lam hL).2, h]
private def simInvolutionCheck (s : ℕ) (L₁ L₂ : List ℕ) : Bool :=
  let rem₁ := (L₁.map (· % s)).filter (· != 0)
  let rem₂ := (L₂.map (· % s)).filter (· != 0)
  let idx₁ := (List.range L₁.length).filter fun i ↦ L₁.getD i 0 % s != 0
  let idx₂ := (List.range L₂.length).filter fun i ↦ L₂.getD i 0 % s != 0
  let st₁ := simReduce rem₁ (L₁.map (· / s)) idx₁
  let st₂ := simReduce rem₁ (L₂.map (· / s)) idx₂
  let M := max st₂.1.length (st₁.1.getD 0 0)
  let g₁Swap := (simGreenList rem₁ st₁.1 st₁.2 (rem₁.length - 1)).map Prod.swap
  let g₂ := simGreenList rem₁ st₂.1 st₂.2 (rem₁.length - 1)
  (rem₂ == rem₁) &&
    ((List.range M).all fun i ↦ st₂.1.getD i 0 == st₁.1.countP fun x ↦ decide (i < x)) &&
    (g₂.all fun x ↦ g₁Swap.elem x) && (g₁Swap.all fun x ↦ g₂.elem x)
private lemma generalInvolution_eq_of_sim {s n : ℕ} (hs : 0 < s) {lam μ : Partition n}
    {L₁ L₂ : List ℕ} (hL₁ : partsList lam = L₁) (hL₂ : partsList μ = L₂)
    (hcheck : simInvolutionCheck s L₁ L₂ = true) :
    generalInvolution hs lam = μ := by
  dsimp only [simInvolutionCheck] at hcheck; simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hrem_eq, hrows_all⟩, hg_sub₁⟩, hg_sub₂⟩
  set rem₁ := (L₁.map (· % s)).filter (· != 0)
  set idx₁ := (List.range L₁.length).filter fun i ↦ L₁.getD i 0 % s != 0
  set idx₂ := (List.range L₂.length).filter fun i ↦ L₂.getD i 0 % s != 0
  set st₁ := simReduce rem₁ (L₁.map (· / s)) idx₁
  set st₂ := simReduce rem₁ (L₂.map (· / s)) idx₂
  have hremL₁ : remSeq s lam = rem₁ := by rw [remSeq_def, hL₁]
  have hremL₂ : remSeq s μ = rem₁ := by rw [remSeq_def, hL₂, hrem_eq]
  have hrem : remSeq s μ = remSeq s lam := hremL₂.trans hremL₁.symm
  rw [generalInvolution_eq_iff_reduceDiagramEquiv hs]; refine ⟨hrem, ?_⟩
  set D₁ := RemainderDiagram.reduceDiagramEquiv (remSeq s lam)
    ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩
  set D₂ := RemainderDiagram.reduceDiagramEquiv (remSeq s lam)
    ⟨RemainderDiagram.ofPartition s μ, hrem ▸ RemainderDiagram.isCompatible_ofPartition s μ⟩
  have hm₁ : MatchesState D₁.1 st₁ := by
    have h0 := matchesState_ofPartition (s := s) lam
    rw [hL₁, rowIdxSeq_eq_mod_filter s lam hL₁] at h0
    have hr := matchesState_reduceDiagramEquiv (remSeq s lam)
      ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩ h0
    rwa [show simReduce (remSeq s lam) (L₁.map (· / s)) idx₁ = st₁ by rw [hremL₁]] at hr
  have hm₂ : MatchesState D₂.1 st₂ := by
    have h0 := matchesState_ofPartition (s := s) μ
    rw [hL₂, rowIdxSeq_eq_mod_filter s μ hL₂] at h0
    have hr := matchesState_reduceDiagramEquiv (remSeq s lam)
      ⟨RemainderDiagram.ofPartition s μ, hrem ▸ RemainderDiagram.isCompatible_ofPartition s μ⟩ h0
    rwa [show simReduce (remSeq s lam) (L₂.map (· / s)) idx₂ = st₂ by rw [hremL₁]] at hr
  have hpr₁ : D₁.1.IsPartiallyReduced rem₁ (rem₁.length - 1) := by
    rw [← hremL₁, RemainderDiagram.isPartiallyReduced_length_sub_one_iff]; exact D₁.2
  have hpr₂ : D₂.1.IsPartiallyReduced rem₁ (rem₁.length - 1) := by
    rw [← hremL₁, RemainderDiagram.isPartiallyReduced_length_sub_one_iff]; exact D₂.2
  have hpw₁ : st₁.1.Pairwise (· ≥ ·) := List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
    have h1 := hm₁.1 a; rw [List.getD_eq_getElem _ _ ha] at h1
    have h2 := hm₁.1 b; rw [List.getD_eq_getElem _ _ hb] at h2
    exact h1 ▸ h2 ▸ D₁.1.interior.rowLen_anti a b hab.le
  apply RemainderDiagram.ext
  · refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [RemainderDiagram.interior_transpose, YoungDiagram.rowLen_transpose,
      hm₂.1 i, colLen_eq_countP_of_rowLen_eq_getD D₁.1.interior hm₁.1 i]
    exact (countP_eq_getD_of_all hrows_all hpw₁ i).symm
  · have himg : ∀ l : List (ℕ × ℕ), l.toFinset.image Prod.swap = (l.map Prod.swap).toFinset :=
      fun l ↦ by ext x; simp
    rw [RemainderDiagram.green_transpose, (green_and_yellow_of_matchesState hpr₂ hm₂).1,
      (green_and_yellow_of_matchesState hpr₁ hm₁).1, himg]
    simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hg_sub₁ hg_sub₂
    ext x; simp only [List.mem_toFinset]; exact ⟨fun hx ↦ hg_sub₁ x hx, fun hx ↦ hg_sub₂ x hx⟩
  · rw [D₂.2.1, RemainderDiagram.yellow_transpose]

/-! ### Introductory Examples: Conjugation of $(6, 4, 4, 1)$ and Remainder Sequence at $n = 39$ -/

/-- Conjugate parts verification $(6, 4, 4, 1)' = (4, 3, 3, 3, 1, 1)$. -/
theorem partsList_conjugate_lam6441 : partsList lam6441.conjugate = [4, 3, 3, 3, 1, 1] := by
  let μ : Partition 15 := Partition.ofSums 15 {4, 3, 3, 3, 1, 1} (by decide)
  have hμ : partsList μ = [4, 3, 3, 3, 1, 1] := partsList_ofSums_coe [4, 3, 3, 3, 1, 1]
  rw [← generalInvolution_one, generalInvolution_eq_of_sim Nat.one_pos partsList_lam6441 hμ rfl, hμ]
/-- Benchmark partition $\lambda = (12, 9, 5, 4, 4, 3, 2) \vdash 39$. -/
@[expose] def lam39 : Partition 39 := Partition.ofSums 39 {12, 9, 5, 4, 4, 3, 2} (by decide)
/-- Explicit unfolding of `lam39`. -/
theorem lam39_def : lam39 = Partition.ofSums 39 {12, 9, 5, 4, 4, 3, 2} (by decide) := rfl
@[simp, grind =] theorem lam39_parts : lam39.parts = {12, 9, 5, 4, 4, 3, 2} :=
  parts_ofSums_coe (l := [12, 9, 5, 4, 4, 3, 2]) (by decide) (by decide)
@[simp, grind =] theorem partsList_lam39 : partsList lam39 = [12, 9, 5, 4, 4, 3, 2] :=
  partsList_ofSums_coe [12, 9, 5, 4, 4, 3, 2]
/-- Verification of $\boldsymbol{\rho}_4(12, 9, 5, 4, 4, 3, 2) = (1, 1, 3, 2)$. -/
theorem remSeq_four_lam39 : remSeq 4 lam39 = [1, 1, 3, 2] := by
  rw [remSeq_def, partsList_lam39]; rfl

/-! ### Complete Classification and Involution Order at $n = 37, s = 3$ -/

/-- First partition $(15, 6, 5, 4, 4, 2, 1) \vdash 37$ with $(r_3, c_3) = (2, 3)$. -/
@[expose] def ex1Fig2_1 : Partition 37 := Partition.ofSums 37 {15, 6, 5, 4, 4, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig2_1`. -/
theorem ex1Fig2_1_def : ex1Fig2_1 = Partition.ofSums 37 {15, 6, 5, 4, 4, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig2_1 : partsList ex1Fig2_1 = [15, 6, 5, 4, 4, 2, 1] :=
  partsList_ofSums_coe [15, 6, 5, 4, 4, 2, 1]
/-- Second partition $(15, 8, 4, 4, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (2, 3)$. -/
@[expose] def ex1Fig2_2 : Partition 37 := Partition.ofSums 37 {15, 8, 4, 4, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig2_2`. -/
theorem ex1Fig2_2_def : ex1Fig2_2 = Partition.ofSums 37 {15, 8, 4, 4, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig2_2 : partsList ex1Fig2_2 = [15, 8, 4, 4, 3, 2, 1] :=
  partsList_ofSums_coe [15, 8, 4, 4, 3, 2, 1]
/-- Third partition $(14, 10, 4, 3, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (2, 3)$. -/
@[expose] def ex1Fig2_3 : Partition 37 := Partition.ofSums 37 {14, 10, 4, 3, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig2_3`. -/
theorem ex1Fig2_3_def : ex1Fig2_3 = Partition.ofSums 37 {14, 10, 4, 3, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig2_3 : partsList ex1Fig2_3 = [14, 10, 4, 3, 3, 2, 1] :=
  partsList_ofSums_coe [14, 10, 4, 3, 3, 2, 1]
/-- Fourth partition $(17, 6, 4, 4, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (2, 3)$. -/
@[expose] def ex1Fig2_4 : Partition 37 := Partition.ofSums 37 {17, 6, 4, 4, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig2_4`. -/
theorem ex1Fig2_4_def : ex1Fig2_4 = Partition.ofSums 37 {17, 6, 4, 4, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig2_4 : partsList ex1Fig2_4 = [17, 6, 4, 4, 3, 2, 1] :=
  partsList_ofSums_coe [17, 6, 4, 4, 3, 2, 1]
/-- Fifth partition $(14, 7, 7, 3, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (2, 3)$. -/
@[expose] def ex1Fig2_5 : Partition 37 := Partition.ofSums 37 {14, 7, 7, 3, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig2_5`. -/
theorem ex1Fig2_5_def : ex1Fig2_5 = Partition.ofSums 37 {14, 7, 7, 3, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig2_5 : partsList ex1Fig2_5 = [14, 7, 7, 3, 3, 2, 1] :=
  partsList_ofSums_coe [14, 7, 7, 3, 3, 2, 1]
/-- First partition $(11, 10, 4, 3, 3, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (3, 2)$. -/
@[expose] def ex1Fig3_1 : Partition 37 := Partition.ofSums 37 {11, 10, 4, 3, 3, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig3_1`. -/
theorem ex1Fig3_1_def :
    ex1Fig3_1 = Partition.ofSums 37 {11, 10, 4, 3, 3, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig3_1 : partsList ex1Fig3_1 = [11, 10, 4, 3, 3, 3, 2, 1] :=
  partsList_ofSums_coe [11, 10, 4, 3, 3, 3, 2, 1]
/-- Second partition $(12, 8, 4, 4, 3, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (3, 2)$. -/
@[expose] def ex1Fig3_2 : Partition 37 := Partition.ofSums 37 {12, 8, 4, 4, 3, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig3_2`. -/
theorem ex1Fig3_2_def : ex1Fig3_2 = Partition.ofSums 37 {12, 8, 4, 4, 3, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig3_2 : partsList ex1Fig3_2 = [12, 8, 4, 4, 3, 3, 2, 1] :=
  partsList_ofSums_coe [12, 8, 4, 4, 3, 3, 2, 1]
/-- Third partition $(12, 6, 5, 4, 4, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (3, 2)$. -/
@[expose] def ex1Fig3_3 : Partition 37 := Partition.ofSums 37 {12, 6, 5, 4, 4, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig3_3`. -/
theorem ex1Fig3_3_def : ex1Fig3_3 = Partition.ofSums 37 {12, 6, 5, 4, 4, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig3_3 : partsList ex1Fig3_3 = [12, 6, 5, 4, 4, 3, 2, 1] :=
  partsList_ofSums_coe [12, 6, 5, 4, 4, 3, 2, 1]
/-- Fourth partition $(11, 7, 7, 3, 3, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (3, 2)$. -/
@[expose] def ex1Fig3_4 : Partition 37 := Partition.ofSums 37 {11, 7, 7, 3, 3, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig3_4`. -/
theorem ex1Fig3_4_def : ex1Fig3_4 = Partition.ofSums 37 {11, 7, 7, 3, 3, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig3_4 : partsList ex1Fig3_4 = [11, 7, 7, 3, 3, 3, 2, 1] :=
  partsList_ofSums_coe [11, 7, 7, 3, 3, 3, 2, 1]
/-- Fifth partition $(14, 6, 4, 4, 3, 3, 2, 1) \vdash 37$ with $(r_3, c_3) = (3, 2)$. -/
@[expose] def ex1Fig3_5 : Partition 37 := Partition.ofSums 37 {14, 6, 4, 4, 3, 3, 2, 1} (by decide)
/-- Explicit unfolding of `ex1Fig3_5`. -/
theorem ex1Fig3_5_def : ex1Fig3_5 = Partition.ofSums 37 {14, 6, 4, 4, 3, 3, 2, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_ex1Fig3_5 : partsList ex1Fig3_5 = [14, 6, 4, 4, 3, 3, 2, 1] :=
  partsList_ofSums_coe [14, 6, 4, 4, 3, 3, 2, 1]
/-- Pairwise distinctness of the five $(r_3, c_3) = (2, 3)$ partitions of $37$. -/
theorem nodup_ex1Fig2 : [ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5].Nodup :=
  List.Nodup.of_map partsList (by simp)
/-- Pairwise distinctness of the five $(r_3, c_3) = (3, 2)$ partitions of $37$. -/
theorem nodup_ex1Fig3 : [ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5].Nodup :=
  List.Nodup.of_map partsList (by simp)
private lemma check_stats_three {n : ℕ} {lam : Partition n} {L rem : List ℕ} {r c : ℕ}
    (hL : partsList lam = L)
    (h : ((L.map (· % 3)).filter (· != 0) == rem &&
      (L.countP fun p ↦ p % 3 == 0) == r && (listSCellCount 3 L == c)) = true) :
    remSeq 3 lam = rem ∧ partDivCount 3 lam = r ∧ sCellCount 3 lam = c := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [remSeq_def, partDivCount_eq_countP_partsList,
    sCellCount_eq_listSCellCount (by decide : 0 < 3), hL]
  exact ⟨h.1.1, h.1.2 ▸ List.countP_congr fun p _ ↦ by simp [Nat.dvd_iff_mod_eq_zero], h.2⟩
/-- Every partition in `[ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5]` has remainder
sequence `[2, 1, 1, 2, 1]`, $r_3(\lambda) = 2$, and $c_3(\lambda) = 3$. -/
theorem stats_of_mem_ex1Fig2 {lam : Partition 37}
    (hlam : lam ∈ [ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5]) :
    remSeq 3 lam = [2, 1, 1, 2, 1] ∧ partDivCount 3 lam = 2 ∧ sCellCount 3 lam = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam
  rcases hlam with rfl | rfl | rfl | rfl | rfl
  exacts [check_stats_three partsList_ex1Fig2_1 rfl, check_stats_three partsList_ex1Fig2_2 rfl,
    check_stats_three partsList_ex1Fig2_3 rfl, check_stats_three partsList_ex1Fig2_4 rfl,
    check_stats_three partsList_ex1Fig2_5 rfl]
/-- Every partition in `[ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5]` has remainder
sequence `[2, 1, 1, 2, 1]`, $r_3(\lambda) = 3$, and $c_3(\lambda) = 2$. -/
theorem stats_of_mem_ex1Fig3 {lam : Partition 37}
    (hlam : lam ∈ [ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5]) :
    remSeq 3 lam = [2, 1, 1, 2, 1] ∧ partDivCount 3 lam = 3 ∧ sCellCount 3 lam = 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam
  rcases hlam with rfl | rfl | rfl | rfl | rfl
  exacts [check_stats_three partsList_ex1Fig3_1 rfl, check_stats_three partsList_ex1Fig3_2 rfl,
    check_stats_three partsList_ex1Fig3_3 rfl, check_stats_three partsList_ex1Fig3_4 rfl,
    check_stats_three partsList_ex1Fig3_5 rfl]
private def validSuffix3 : List (ℕ × ℕ × ℕ) :=
  ([1, 2, 3, 4, 5, 6, 7].flatMap fun p₄ ↦ [1, 2, 3, 4, 5, 6].flatMap fun p₅ ↦
    [1, 2, 3, 4, 5].map fun p₆ ↦ (p₄, p₅, p₆)).filter fun ⟨p₄, p₅, p₆⟩ ↦
    Nat.ble p₅ p₄ && Nat.ble p₆ p₅ && Nat.ble (5 * p₄ + p₅ + p₆) 37 &&
      ((List.range 6).any fun k ↦
        (([p₄, p₅, p₆].map (· % 3)).filter (· != 0)) == ([2, 1, 1, 2, 1] : List ℕ).drop k)
private def validPair23 : List (ℕ × ℕ) :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap fun p₂ ↦
    [1, 2, 3, 4, 5, 6, 7, 8, 9].map fun p₃ ↦ (p₂, p₃)).filter fun ⟨p₂, p₃⟩ ↦
    Nat.ble p₃ p₂ && Nat.ble (3 * p₂ + p₃) 35
private def validSuffix5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (validPair23.flatMap fun ⟨p₂, p₃⟩ ↦ validSuffix3.map fun ⟨p₄, p₅, p₆⟩ ↦
    (p₂, p₃, p₄, p₅, p₆)).filter fun ⟨p₂, p₃, p₄, p₅, p₆⟩ ↦
    Nat.ble p₄ p₃ && Nat.ble (3 * p₂ + p₃ + p₄ + p₅ + p₆) 37 &&
      ((List.range 6).any fun k ↦
        (([p₂, p₃, p₄, p₅, p₆].map (· % 3)).filter (· != 0)) == ([2, 1, 1, 2, 1] : List ℕ).drop k)
private def ex1Fig2PartsLists : List (List ℕ) :=
  [[15, 6, 5, 4, 4, 2, 1], [15, 8, 4, 4, 3, 2, 1], [14, 10, 4, 3, 3, 2, 1],
   [17, 6, 4, 4, 3, 2, 1], [14, 7, 7, 3, 3, 2, 1]]
private def checkEx1Candidate (p₁ p₂ p₃ p₄ p₅ p₆ : ℕ) : Bool :=
  let s := p₁ + p₂ + p₃ + p₄ + p₅ + p₆
  let p₀ := 37 - s
  let L := [p₀, p₁, p₂, p₃, p₄, p₅, p₆]
  if Nat.ble s 37 && Nat.ble p₁ p₀ && Nat.ble p₂ p₁ &&
      (((L.map (· % 3)).filter (· != 0)) == [2, 1, 1, 2, 1]) && (listSCellCount 3 L == 3) then
    ex1Fig2PartsLists.elem L
  else true
private lemma checkEx1Candidates_all :
    (validSuffix5.all fun ⟨p₂, p₃, p₄, p₅, p₆⟩ ↦
      (List.range 18).all fun p₁ ↦ checkEx1Candidate p₁ p₂ p₃ p₄ p₅ p₆) = true := rfl
private lemma mem_ex1Fig2_of_stats {lam : Partition 37}
    (hrem : remSeq 3 lam = [2, 1, 1, 2, 1]) (hr : partDivCount 3 lam = 2)
    (hc : sCellCount 3 lam = 3) :
    lam ∈ [ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5] := by
  have hlen : (partsList lam).length = 7 := by
    have hcard := partDivCount_add_length_remSeq 3 lam
    rw [hr, hrem, ← length_partsList] at hcard; simpa using hcard.symm
  obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅, p₆, hL⟩ :
      ∃ p₀ p₁ p₂ p₃ p₄ p₅ p₆, partsList lam = [p₀, p₁, p₂, p₃, p₄, p₅, p₆] := by
    match hp : partsList lam with
    | [p₀, p₁, p₂, p₃, p₄, p₅, p₆] => exact ⟨p₀, p₁, p₂, p₃, p₄, p₅, p₆, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [hp] at hlen
  have hpw : [p₀, p₁, p₂, p₃, p₄, p₅, p₆].Pairwise (· ≥ ·) := hL ▸ partsList_pairwise_ge lam
  have hp6 : 0 < p₆ := pos_of_mem_partsList (lam := lam) (by rw [hL]; simp)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have hge : p₀ ≥ p₁ ∧ p₁ ≥ p₂ ∧ p₂ ≥ p₃ ∧ p₃ ≥ p₄ ∧ p₄ ≥ p₅ ∧ p₅ ≥ p₆ ∧ p₆ ≥ 1 :=
    ⟨hpw.1.1, hpw.2.1.1, hpw.2.2.1.1, hpw.2.2.2.1.1, hpw.2.2.2.2.1.1, hpw.2.2.2.2.2.1, hp6⟩
  have hsum : p₀ + p₁ + p₂ + p₃ + p₄ + p₅ + p₆ = 37 := by
    have hs := sum_partsList lam; rw [hL] at hs; simpa [Nat.add_assoc] using hs
  have hremL : (([p₀, p₁, p₂, p₃, p₄, p₅, p₆].map (· % 3)).filter (· != 0)) = [2, 1, 1, 2, 1] := by
    have h := hrem; rwa [remSeq_def, hL] at h
  have hsuf3 : (p₄, p₅, p₆) ∈ validSuffix3 := by
    have hsp : (([p₀, p₁, p₂, p₃].map (· % 3)).filter (· != 0)) ++
        (([p₄, p₅, p₆].map (· % 3)).filter (· != 0)) = [2, 1, 1, 2, 1] := by
      rw [← List.filter_append, ← List.map_append]; exact hremL
    set k := (([p₀, p₁, p₂, p₃].map (· % 3)).filter (· != 0)).length
    have hk : k < 6 := by
      have hl := congrArg List.length hsp
      simp only [List.length_append, List.length_cons, List.length_nil] at hl; dsimp [k]; omega
    rw [validSuffix3, List.mem_filter]; refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨p₄, by simp; omega, p₅, by simp; omega, p₆, by simp; omega, rfl⟩
    · simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, k, hk, by rw [← hsp, List.drop_left]⟩
  have hpair23 : (p₂, p₃) ∈ validPair23 := by
    rw [validPair23, List.mem_filter]
    refine ⟨?_, by simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨by omega, by omega⟩⟩
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p₂, by simp; omega, p₃, by simp; omega, rfl⟩
  have hsuf5 : (p₂, p₃, p₄, p₅, p₆) ∈ validSuffix5 := by
    have hsp : (([p₀, p₁].map (· % 3)).filter (· != 0)) ++
        (([p₂, p₃, p₄, p₅, p₆].map (· % 3)).filter (· != 0)) = [2, 1, 1, 2, 1] := by
      rw [← List.filter_append, ← List.map_append]; exact hremL
    set k := (([p₀, p₁].map (· % 3)).filter (· != 0)).length
    have hk : k < 6 := by
      have hl := congrArg List.length hsp
      simp only [List.length_append, List.length_cons, List.length_nil] at hl; dsimp [k]; omega
    rw [validSuffix5, List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨(p₂, p₃), hpair23, List.mem_map.mpr ⟨(p₄, p₅, p₆), hsuf3, rfl⟩⟩,
      ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨⟨by omega, by omega⟩, k, hk, by rw [← hsp, List.drop_left]⟩
  have hall := checkEx1Candidates_all; simp only [List.all_eq_true, List.mem_range] at hall
  have hchk := hall (p₂, p₃, p₄, p₅, p₆) hsuf5 p₁ (by omega); dsimp only [checkEx1Candidate] at hchk
  have hp0 : 37 - (p₁ + p₂ + p₃ + p₄ + p₅ + p₆) = p₀ := by omega
  have hcL : listSCellCount 3 [p₀, p₁, p₂, p₃, p₄, p₅, p₆] = 3 := by
    rw [← hL, ← sCellCount_eq_listSCellCount (by decide : 0 < 3), hc]
  rw [hp0] at hchk
  have hcond : (Nat.ble (p₁ + p₂ + p₃ + p₄ + p₅ + p₆) 37 && Nat.ble p₁ p₀ && Nat.ble p₂ p₁ &&
      ((([p₀, p₁, p₂, p₃, p₄, p₅, p₆].map (· % 3)).filter (· != 0)) == [2, 1, 1, 2, 1]) &&
      (listSCellCount 3 [p₀, p₁, p₂, p₃, p₄, p₅, p₆] == 3)) = true := by
    rw [hremL, hcL]; simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, and_true]; omega
  rw [hcond] at hchk; simp only [↓reduceIte, List.elem_eq_mem, decide_eq_true_eq] at hchk
  rw [← List.mem_map_of_injective partsList_injective, hL]
  simpa [ex1Fig2PartsLists] using hchk
/-- Exact finite-set classification of the partitions of $37$ with
$\boldsymbol{\rho}_3(\lambda) = (2, 1, 1, 2, 1)$, $r_3(\lambda) = 2$, and $c_3(\lambda) = 3$. -/
theorem filter_ex1Fig2_eq :
    ((Finset.univ : Finset (Partition 37)).filter fun lam ↦
      remSeq 3 lam = [2, 1, 1, 2, 1] ∧ partDivCount 3 lam = 2 ∧ sCellCount 3 lam = 3) =
      {ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5} := by
  ext lam; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨hrem, hr, hc⟩ ↦ by simpa using mem_ex1Fig2_of_stats hrem hr hc,
    fun hmem ↦ stats_of_mem_ex1Fig2 (by simpa using hmem)⟩
/-- Exact count `partCount 3 [2, 1, 1, 2, 1] 37 2 3 = 5`. -/
theorem partCount_ex1_two_three : partCount 3 [2, 1, 1, 2, 1] 37 2 3 = 5 := by
  have htoFin : [ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5].toFinset =
      ({ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5} : Finset _) := by simp
  rw [partCount_def, filter_ex1Fig2_eq, ← htoFin, List.toFinset_card_of_nodup nodup_ex1Fig2]; rfl
/-- Symmetric count `partCount 3 [2, 1, 1, 2, 1] 37 3 2 = 5`. -/
theorem partCount_ex1_three_two : partCount 3 [2, 1, 1, 2, 1] 37 3 2 = 5 := by
  rw [partCount_symm (by decide : 0 < 3), partCount_ex1_two_three]
/-- Exact finite-set classification of the partitions of $37$ with
$\boldsymbol{\rho}_3(\lambda) = (2, 1, 1, 2, 1)$, $r_3(\lambda) = 3$, and $c_3(\lambda) = 2$. -/
theorem filter_ex1Fig3_eq :
    ((Finset.univ : Finset (Partition 37)).filter fun lam ↦
      remSeq 3 lam = [2, 1, 1, 2, 1] ∧ partDivCount 3 lam = 3 ∧ sCellCount 3 lam = 2) =
      {ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun lam hlam ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, stats_of_mem_ex1Fig3 (by simpa using hlam)⟩) ?_
  have htoFin : [ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5].toFinset =
      ({ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5} : Finset _) := by simp
  rw [← partCount_def, partCount_ex1_three_two, ← htoFin,
    List.toFinset_card_of_nodup nodup_ex1Fig3]; decide
/-- First pair under `generalInvolution` at $s = 3, n = 37$: `ex1Fig2_1 ↦ ex1Fig3_1`. -/
theorem generalInvolution_ex1Fig2_1 :
    generalInvolution (by decide : 0 < 3) ex1Fig2_1 = ex1Fig3_1 :=
  generalInvolution_eq_of_sim (by decide : 0 < 3) partsList_ex1Fig2_1 partsList_ex1Fig3_1 rfl
/-- Second pair under `generalInvolution` at $s = 3, n = 37$: `ex1Fig2_2 ↦ ex1Fig3_2`. -/
theorem generalInvolution_ex1Fig2_2 :
    generalInvolution (by decide : 0 < 3) ex1Fig2_2 = ex1Fig3_2 :=
  generalInvolution_eq_of_sim (by decide : 0 < 3) partsList_ex1Fig2_2 partsList_ex1Fig3_2 rfl
/-- Third pair under `generalInvolution` at $s = 3, n = 37$: `ex1Fig2_3 ↦ ex1Fig3_3`. -/
theorem generalInvolution_ex1Fig2_3 :
    generalInvolution (by decide : 0 < 3) ex1Fig2_3 = ex1Fig3_3 :=
  generalInvolution_eq_of_sim (by decide : 0 < 3) partsList_ex1Fig2_3 partsList_ex1Fig3_3 rfl
/-- Fourth pair under `generalInvolution` at $s = 3, n = 37$: `ex1Fig2_4 ↦ ex1Fig3_4`. -/
theorem generalInvolution_ex1Fig2_4 :
    generalInvolution (by decide : 0 < 3) ex1Fig2_4 = ex1Fig3_4 :=
  generalInvolution_eq_of_sim (by decide : 0 < 3) partsList_ex1Fig2_4 partsList_ex1Fig3_4 rfl
/-- Fifth pair under `generalInvolution` at $s = 3, n = 37$: `ex1Fig2_5 ↦ ex1Fig3_5`. -/
theorem generalInvolution_ex1Fig2_5 :
    generalInvolution (by decide : 0 < 3) ex1Fig2_5 = ex1Fig3_5 :=
  generalInvolution_eq_of_sim (by decide : 0 < 3) partsList_ex1Fig2_5 partsList_ex1Fig3_5 rfl
/-- Applying `generalInvolution` at $s = 3$ to the five $(2, 3)$ partitions of $37$ produces the
five $(3, 2)$ partitions in the exact listed order. -/
theorem map_generalInvolution_ex1Fig2 :
    [ex1Fig2_1, ex1Fig2_2, ex1Fig2_3, ex1Fig2_4, ex1Fig2_5].map
      (generalInvolution (by decide : 0 < 3)) =
      [ex1Fig3_1, ex1Fig3_2, ex1Fig3_3, ex1Fig3_4, ex1Fig3_5] := by
  simp [generalInvolution_ex1Fig2_1, generalInvolution_ex1Fig2_2, generalInvolution_ex1Fig2_3,
    generalInvolution_ex1Fig2_4, generalInvolution_ex1Fig2_5]

/-! ### Full Trace of `generalInvolution` on $(19, 16, 14, 12, 7, 5, 4, 3) \vdash 80$ at $s = 3$ -/

/-- Benchmark partition $\lambda = (19, 16, 14, 12, 7, 5, 4, 3) \vdash 80$. -/
@[expose] def lamFig7 : Partition 80 := Partition.ofSums 80 {19, 16, 14, 12, 7, 5, 4, 3} (by decide)
/-- Explicit unfolding of `lamFig7`. -/
theorem lamFig7_def : lamFig7 = Partition.ofSums 80 {19, 16, 14, 12, 7, 5, 4, 3} (by decide) := rfl
@[simp, grind =] theorem partsList_lamFig7 : partsList lamFig7 = [19, 16, 14, 12, 7, 5, 4, 3] :=
  partsList_ofSums_coe [19, 16, 14, 12, 7, 5, 4, 3]
/-- Dual benchmark partition $(16, 13, 12, 11, 10, 8, 6, 3, 1) \vdash 80$. -/
@[expose] def lamFig30 : Partition 80 :=
  Partition.ofSums 80 {16, 13, 12, 11, 10, 8, 6, 3, 1} (by decide)
/-- Explicit unfolding of `lamFig30`. -/
theorem lamFig30_def :
    lamFig30 = Partition.ofSums 80 {16, 13, 12, 11, 10, 8, 6, 3, 1} (by decide) := rfl
@[simp, grind =] theorem partsList_lamFig30 :
    partsList lamFig30 = [16, 13, 12, 11, 10, 8, 6, 3, 1] :=
  partsList_ofSums_coe [16, 13, 12, 11, 10, 8, 6, 3, 1]
/-- Remainder sequence $\boldsymbol{\rho}_3(\lambda) = (1, 1, 2, 1, 2, 1)$ of `lamFig7`. -/
theorem remSeq_three_lamFig7 : remSeq 3 lamFig7 = [1, 1, 2, 1, 2, 1] := by
  rw [remSeq_def, partsList_lamFig7]; rfl
/-- One-based row position sequence $\boldsymbol{\gamma}_3(\lambda) = (1, 2, 3, 5, 6, 7)$ of
`lamFig7`. -/
theorem posSeq_three_lamFig7 : posSeq 3 lamFig7 = [1, 2, 3, 5, 6, 7] := by
  rw [posSeq_def, rowIdxSeq_eq_mod_filter 3 lamFig7 partsList_lamFig7]; rfl
/-- Interior row lengths `[6, 5, 4, 4, 2, 1, 1, 1]` of `ofPartition 3 lamFig7`. -/
theorem rowLen_interior_ofPartition_three_lamFig7 (i : ℕ) :
    (RemainderDiagram.ofPartition 3 lamFig7).interior.rowLen i =
      ([6, 5, 4, 4, 2, 1, 1, 1] : List ℕ).getD i 0 := by
  have hm := (matchesState_ofPartition (s := 3) lamFig7).1 i
  dsimp only at hm; rw [hm, partsList_lamFig7]; rfl
/-- Green cells `{(0, 6), (2, 4), (4, 2), (5, 1)}` of `ofPartition 3 lamFig7`. -/
theorem green_ofPartition_three_lamFig7 :
    (RemainderDiagram.ofPartition 3 lamFig7).green = {(0, 6), (2, 4), (4, 2), (5, 1)} := by
  rw [ofPartition_green_eq (G := [(0, 6), (2, 4), (4, 2), (5, 1)]) partsList_lamFig7 rfl]; simp
/-- Yellow cells `{(1, 5), (6, 1)}` of `ofPartition 3 lamFig7`. -/
theorem yellow_ofPartition_three_lamFig7 :
    (RemainderDiagram.ofPartition 3 lamFig7).yellow = {(1, 5), (6, 1)} := by
  rw [ofPartition_yellow_eq (Y := [(1, 5), (6, 1)]) partsList_lamFig7 rfl]; simp
/-- Reduced yellow-free remainder diagram $\mu^+$ of `ofPartition 3 lamFig7`. -/
noncomputable def muPlusFig9 : RemainderDiagram :=
  (RemainderDiagram.reduceDiagramEquiv (remSeq 3 lamFig7)
    ⟨RemainderDiagram.ofPartition 3 lamFig7, RemainderDiagram.isCompatible_ofPartition 3 lamFig7⟩).1
/-- Explicit unfolding of `muPlusFig9`. -/
theorem muPlusFig9_def :
    muPlusFig9 = (RemainderDiagram.reduceDiagramEquiv (remSeq 3 lamFig7)
      ⟨RemainderDiagram.ofPartition 3 lamFig7,
        RemainderDiagram.isCompatible_ofPartition 3 lamFig7⟩).1 := by delta muPlusFig9; rfl
private lemma matchesState_muPlusFig9 :
    MatchesState muPlusFig9 ([8, 7, 6, 5, 3, 2, 1, 1], [0, 2, 3, 4, 5, 6]) := by
  have h0 := matchesState_ofPartition (s := 3) lamFig7
  have hidx : rowIdxSeq 3 lamFig7 = [0, 1, 2, 4, 5, 6] := by
    rw [rowIdxSeq_eq_mod_filter 3 lamFig7 partsList_lamFig7]; rfl
  rw [partsList_lamFig7, hidx] at h0
  have hr := matchesState_reduceDiagramEquiv (remSeq 3 lamFig7)
    ⟨RemainderDiagram.ofPartition 3 lamFig7,
      RemainderDiagram.isCompatible_ofPartition 3 lamFig7⟩ h0
  have hst : simReduce (remSeq 3 lamFig7)
      (([19, 16, 14, 12, 7, 5, 4, 3] : List ℕ).map (· / 3)) [0, 1, 2, 4, 5, 6] =
      ([8, 7, 6, 5, 3, 2, 1, 1], [0, 2, 3, 4, 5, 6]) := by rw [remSeq_three_lamFig7]; rfl
  rw [muPlusFig9_def]; rwa [hst] at hr
/-- `muPlusFig9` has no yellow cells (`yellow = ∅`). -/
theorem yellow_muPlusFig9 : muPlusFig9.yellow = ∅ := (RemainderDiagram.reduceDiagramEquiv _ _).2.1
/-- Interior row lengths `[8, 7, 6, 5, 3, 2, 1, 1]` of `muPlusFig9`. -/
theorem rowLen_interior_muPlusFig9 (i : ℕ) :
    muPlusFig9.interior.rowLen i = ([8, 7, 6, 5, 3, 2, 1, 1] : List ℕ).getD i 0 :=
  matchesState_muPlusFig9.1 i
/-- Green cells `{(0, 8), (2, 6), (3, 5), (4, 3), (5, 2), (6, 1)}` of `muPlusFig9`. -/
theorem green_muPlusFig9 :
    muPlusFig9.green = {(0, 8), (2, 6), (3, 5), (4, 3), (5, 2), (6, 1)} := by
  have hpr : muPlusFig9.IsPartiallyReduced [1, 1, 2, 1, 2, 1] 5 := by
    rw [RemainderDiagram.isPartiallyReduced_of_ge_iff _ _
      (by decide : ([1, 1, 2, 1, 2, 1] : List ℕ).length - 1 ≤ 5)]
    refine ⟨yellow_muPlusFig9, ?_⟩
    have hc : muPlusFig9.coloured.card = (remSeq 3 lamFig7).length :=
      (RemainderDiagram.reduceDiagramEquiv _ _).2.2
    rwa [remSeq_three_lamFig7] at hc
  rw [(green_and_yellow_of_matchesState hpr matchesState_muPlusFig9).1]
  have h : simGreenList [1, 1, 2, 1, 2, 1] [8, 7, 6, 5, 3, 2, 1, 1] [0, 2, 3, 4, 5, 6] 5 =
      [(0, 8), (2, 6), (3, 5), (4, 3), (5, 2), (6, 1)] := rfl
  rw [h]; simp
/-- Transposed yellow-free remainder diagram $[\mu^+]'$ of `muPlusFig9`. -/
noncomputable def muPlusTransFig20 : RemainderDiagram := muPlusFig9.transpose yellow_muPlusFig9
/-- Explicit unfolding of `muPlusTransFig20`. -/
theorem muPlusTransFig20_def : muPlusTransFig20 = muPlusFig9.transpose yellow_muPlusFig9 := by
  delta muPlusTransFig20; rfl
/-- `muPlusTransFig20` has no yellow cells (`yellow = ∅`). -/
theorem yellow_muPlusTransFig20 : muPlusTransFig20.yellow = ∅ :=
  RemainderDiagram.yellow_transpose _ _
/-- Interior row lengths `[8, 6, 5, 4, 4, 3, 2, 1]` of `muPlusTransFig20`. -/
theorem rowLen_interior_muPlusTransFig20 (i : ℕ) :
    muPlusTransFig20.interior.rowLen i = ([8, 6, 5, 4, 4, 3, 2, 1] : List ℕ).getD i 0 := by
  rw [muPlusTransFig20_def, RemainderDiagram.interior_transpose, YoungDiagram.rowLen_transpose,
    colLen_eq_countP_of_rowLen_eq_getD muPlusFig9.interior rowLen_interior_muPlusFig9 i]
  exact countP_eq_getD_of_all rfl (by decide) i
/-- Green cells `{(1, 6), (2, 5), (3, 4), (5, 3), (6, 2), (8, 0)}` of `muPlusTransFig20`. -/
theorem green_muPlusTransFig20 :
    muPlusTransFig20.green = {(1, 6), (2, 5), (3, 4), (5, 3), (6, 2), (8, 0)} := by
  rw [muPlusTransFig20_def, RemainderDiagram.green_transpose, green_muPlusFig9]; decide
/-- Evaluation of `generalInvolution` at $s = 3$ on `lamFig7`, yielding `lamFig30`. -/
theorem generalInvolution_three_lamFig7 :
    generalInvolution (by decide : 0 < 3) lamFig7 = lamFig30 :=
  generalInvolution_eq_of_sim (by decide : 0 < 3) partsList_lamFig7 partsList_lamFig30 rfl
/-- Unreduced compatible remainder diagram $\kappa^+$ of $[\mu^+]'$. -/
noncomputable def kappaPlusFig20 : RemainderDiagram :=
  (RemainderDiagram.generalDiagramEquiv (remSeq 3 lamFig7)
    ⟨RemainderDiagram.ofPartition 3 lamFig7, RemainderDiagram.isCompatible_ofPartition 3 lamFig7⟩).1
/-- Explicit unfolding of `kappaPlusFig20`. -/
theorem kappaPlusFig20_def :
    kappaPlusFig20 = (RemainderDiagram.generalDiagramEquiv (remSeq 3 lamFig7)
      ⟨RemainderDiagram.ofPartition 3 lamFig7,
        RemainderDiagram.isCompatible_ofPartition 3 lamFig7⟩).1 := by delta kappaPlusFig20; rfl
private lemma kappaPlusFig20_eq_ofPartition_lamFig30 :
    kappaPlusFig20 = RemainderDiagram.ofPartition 3 lamFig30 := by
  rw [kappaPlusFig20_def, ← ofPartition_generalInvolution (by decide : 0 < 3) lamFig7,
    generalInvolution_three_lamFig7]
/-- Interior row lengths `[5, 4, 4, 3, 3, 2, 2, 1]` of `kappaPlusFig20`. -/
theorem rowLen_interior_kappaPlusFig20 (i : ℕ) :
    kappaPlusFig20.interior.rowLen i = ([5, 4, 4, 3, 3, 2, 2, 1] : List ℕ).getD i 0 := by
  rw [kappaPlusFig20_eq_ofPartition_lamFig30]
  have hm := (matchesState_ofPartition (s := 3) lamFig30).1 i
  dsimp only at hm; rw [hm, partsList_lamFig30]
  have h9 : ∀ j < 9, (([16, 13, 12, 11, 10, 8, 6, 3, 1] : List ℕ).map (· / 3)).getD j 0 =
      ([5, 4, 4, 3, 3, 2, 2, 1] : List ℕ).getD j 0 := by decide
  by_cases hi : i < 9
  · exact h9 i hi
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
/-- Green cells `{(0, 5), (3, 3), (5, 2), (8, 0)}` of `kappaPlusFig20`. -/
theorem green_kappaPlusFig20 :
    kappaPlusFig20.green = {(0, 5), (3, 3), (5, 2), (8, 0)} := by
  rw [kappaPlusFig20_eq_ofPartition_lamFig30,
    ofPartition_green_eq (G := [(0, 5), (3, 3), (5, 2), (8, 0)]) partsList_lamFig30 rfl]; simp
/-- Yellow cells `{(1, 4), (4, 3)}` of `kappaPlusFig20`. -/
theorem yellow_kappaPlusFig20 :
    kappaPlusFig20.yellow = {(1, 4), (4, 3)} := by
  rw [kappaPlusFig20_eq_ofPartition_lamFig30,
    ofPartition_yellow_eq (Y := [(1, 4), (4, 3)]) partsList_lamFig30 rfl]; simp

end Papers.arxiv_2407_16043
