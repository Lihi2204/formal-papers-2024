module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Alexander N. Wilson,
   "Centralizers in the plactic monoid", arXiv:2410.20460 (v1), https://arxiv.org/abs/2410.20460.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20460.Necessary
public import Papers.arxiv_2410_20460.ShortWords
public import Papers.arxiv_2410_20460.LongWords
public import PaperLib.Combinatorics.Plactic.PPartition
public import TauCeti.Combinatorics.Young.BenderKnuth

/-!
# Enumeration of Plactic Centralizers: Single-Letter Words and Two-Letter Alphabets

This module formalizes the first half of Section 5 (`\label{e}`: *Enumeration*) of Bruce E. Sagan
and Alexander N. Wilson, *"Centralizers in the plactic monoid"*, `arXiv:2410.20460`
(`arXiv:2410.20460v1`, lines 978--1101), establishing:

- **Kronecker delta**: `kroneckerDelta`, `kroneckerDelta_def`, `kroneckerDelta_self`,
  `kroneckerDelta_of_ne`.
- **Single-letter centralizer counts**: `centralizerCount_singleton`, proving via
  RSK and the Bender--Knuth involution `SemistandardYoungTableau.benderKnuth` that
  `centralizerCount n m [a]` equals `centralizerCount n m [(1 : ℕ+)]` for `(a : ℕ) ≤ m` and
  `kroneckerDelta n 0` for `m < (a : ℕ)`.
- **Repeated-letter centralizer counts**: `centralizerCount_replicate` and
  `centralizerCount_wordPow_singleton`.
- **Two-letter alphabet centralizer counts**: `centralizerCount_two_one_eq_centralBinom` and
  `centralizerCount_two_two_eq_centralBinom`, proving `centralizerCount n 2 [1] =
  centralizerCount n 2 [2] = Nat.choose n (n / 2)` by counting binary Yamanouchi words via the
  ballot-number recurrence.
- **Stanley's $(P, \omega)$-partition generating function**:
  `pPartitionSeries_mul_one_sub_X_pow` and the Young-diagram SSYT bridge
  `card_ssyt_Icc_eq_pPartitionCount`.
- **Concrete witnesses**: `centralizerCount_three_four_two`, `centralizerCount_four_two_one`,
  `centralizerCount_three_two_five`, `centralizerCount_zero_two_five`,
  `centralizerCount_four_two_replicate_three_two`.

## Main declarations

- `kroneckerDelta`, `kroneckerDelta_def`, `kroneckerDelta_self`, `kroneckerDelta_of_ne`.
- `centralizerCount_singleton`.
- `centralizerCount_replicate`, `centralizerCount_wordPow_singleton`.
- `centralizerCount_two_one_eq_centralBinom`, `centralizerCount_two_two_eq_centralBinom`.
- `pPartitionSeries_mul_one_sub_X_pow`, `card_ssyt_Icc_eq_pPartitionCount`.
- `centralizerCount_three_four_two`, `centralizerCount_four_two_one`,
  `centralizerCount_three_two_five`, `centralizerCount_zero_two_five`,
  `centralizerCount_four_two_replicate_three_two`.

## References

* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).
* E. A. Bender and D. E. Knuth, *Enumeration of plane partitions*, J. Combinatorial Theory **13**
  (1972), 40--54.
* R. P. Stanley, *Ordered Structures and Partitions*, Mem. Amer. Math. Soc. 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge (2012), Section 3.15.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.20460v1`, lines 978--1101)

- Kronecker delta (lines 985--988): `kroneckerDelta`, `kroneckerDelta_def`,
  `kroneckerDelta_self`, `kroneckerDelta_of_ne`.
- Theorem `\label{cnm1}` (lines 989--1016): `centralizerCount_singleton`.
- Corollary on $c_{n,m}(a^k)$ (lines 1021--1029): `centralizerCount_replicate`,
  `centralizerCount_wordPow_singleton`.
- Corollary on $c_{n,2}(1) = c_{n,2}(2) = \binom{n}{\lfloor n/2 \rfloor}$ (lines 1032--1060):
  `centralizerCount_two_one_eq_centralBinom`, `centralizerCount_two_two_eq_centralBinom`.
- Theorem `\label{Par_m}` (lines 1077--1101): `pPartitionSeries_mul_one_sub_X_pow`,
  `card_ssyt_Icc_eq_pPartitionCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_20460

open TauCeti Plactic

/-! ### Kronecker delta -/

section KroneckerDelta

/-- The **Kronecker delta** `\delta_{n, m}` on natural numbers, equal to `1` when `n = m` and `0`
otherwise. -/
def kroneckerDelta (n m : ℕ) : ℕ := if n = m then 1 else 0

/-- Unfolds `kroneckerDelta`. -/
theorem kroneckerDelta_def (n m : ℕ) : kroneckerDelta n m = if n = m then 1 else 0 := rfl

@[simp]
theorem kroneckerDelta_self (n : ℕ) : kroneckerDelta n n = 1 := ite_eq_left rfl

@[simp]
theorem kroneckerDelta_of_ne {n m : ℕ} (h : n ≠ m) : kroneckerDelta n m = 0 := ite_eq_right h

end KroneckerDelta

/-! ### Single-letter centralizer counts: Theorem `\label{cnm1}` -/

section SingletonEnumeration

private def HasSingletonRowCounts {YD : YoungDiagram}
    (P : SemistandardYoungTableau YD) (x : ℕ) : Prop :=
  P.rowCountLt 0 (x + 1) = YD.rowLen 0 ∧
    ∀ i : ℕ, P.rowCountLt i x = P.rowCountLt (i + 1) (x + 1)

private theorem getD_toRows_eq_map_of_eq {YD : YoungDiagram}
    {P : SemistandardYoungTableau YD} {w : List ℕ+}
    (hP : P.toRows = (insertionTableau w).map (List.map PNat.val)) (i : ℕ) :
    P.toRows.getD i [] = ((insertionTableau w).getD i []).map PNat.val := by
  rw [hP]
  by_cases hi : i < (insertionTableau w).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.mp hi),
      List.getD_eq_default _ _ (not_lt.mp hi), List.map_nil]

private theorem mem_centralizer_singleton_iff_hasSingletonRowCounts {YD : YoungDiagram}
    {P : SemistandardYoungTableau YD} {w : List ℕ+}
    (hP : P.toRows = (insertionTableau w).map (List.map PNat.val)) (u : ℕ+) :
    w ∈ centralizer [u] ↔ HasSingletonRowCounts P (u : ℕ) := by
  rw [mem_centralizer_singleton_iff_row, HasSingletonRowCounts]
  have hrow0 : (∀ x ∈ (insertionTableau w).getD 0 [], x ≤ u) ↔
      P.rowCountLt 0 ((u : ℕ) + 1) = YD.rowLen 0 := by
    have hget0 := getD_toRows_eq_map_of_eq hP 0
    rw [P.getD_toRows 0] at hget0
    constructor
    · intro hle
      refine le_antisymm (P.rowCountLt_le_rowLen 0 ((u : ℕ) + 1)) ?_
      by_contra hlt
      have hj : P.rowCountLt 0 ((u : ℕ) + 1) < YD.rowLen 0 := Nat.not_le.mp hlt
      have hmem_ofFn : P 0 (P.rowCountLt 0 ((u : ℕ) + 1)) ∈
          List.ofFn fun j : Fin (YD.rowLen 0) ↦ P 0 j :=
        List.mem_ofFn.mpr ⟨⟨P.rowCountLt 0 ((u : ℕ) + 1), hj⟩, rfl⟩
      rw [hget0, List.mem_map] at hmem_ofFn
      obtain ⟨x, hx, hxu⟩ := hmem_ofFn
      have hxu' : (x : ℕ) ≤ (u : ℕ) := hle x hx
      have hnot : ¬ (P 0 (P.rowCountLt 0 ((u : ℕ) + 1)) < (u : ℕ) + 1) := by
        intro hlt'
        have hlt'' := (P.lt_rowCountLt_iff hj).mpr hlt'
        omega
      omega
    · intro heq x hx
      have hmem_map : (x : ℕ) ∈ ((insertionTableau w).getD 0 []).map PNat.val :=
        List.mem_map_of_mem hx
      rw [← hget0, List.mem_ofFn] at hmem_map
      obtain ⟨j, hj⟩ := hmem_map
      have hjlt : (j : ℕ) < P.rowCountLt 0 ((u : ℕ) + 1) := by rw [heq]; exact j.isLt
      have hlt : (x : ℕ) < (u : ℕ) + 1 := hj ▸ (P.lt_rowCountLt_iff j.isLt).mp hjlt
      exact Subtype.mk_le_mk.mpr (Nat.lt_succ_iff.mp hlt)
  have hrows : (∀ i : ℕ, ((insertionTableau w).getD i []).countP (· < u) =
      ((insertionTableau w).getD (i + 1) []).countP (· ≤ u)) ↔
      ∀ i : ℕ, P.rowCountLt i (u : ℕ) = P.rowCountLt (i + 1) ((u : ℕ) + 1) := by
    refine forall_congr' fun i ↦ ?_
    have h1 : ((insertionTableau w).getD i []).countP (· < u) = P.rowCountLt i (u : ℕ) := by
      rw [← P.countP_lt_getD_toRows i (u : ℕ), getD_toRows_eq_map_of_eq hP i, List.countP_map]
      rfl
    have h2 : ((insertionTableau w).getD (i + 1) []).countP (· ≤ u) =
        P.rowCountLt (i + 1) ((u : ℕ) + 1) := by
      rw [← P.countP_lt_getD_toRows (i + 1) ((u : ℕ) + 1), getD_toRows_eq_map_of_eq hP (i + 1),
        List.countP_map]
      refine List.countP_congr fun x _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact ⟨fun h ↦ Nat.lt_succ_of_le (Subtype.mk_le_mk.mp h),
        fun h ↦ Subtype.mk_le_mk.mpr (Nat.lt_succ_iff.mp h)⟩
    rw [h1, h2]
  exact and_congr hrow0 hrows

private theorem hasSingletonRowCounts_benderKnuth_succ {YD : YoungDiagram}
    (P : SemistandardYoungTableau YD) (v : ℕ) (hP : HasSingletonRowCounts P v) :
    HasSingletonRowCounts (SemistandardYoungTableau.benderKnuth P v) (v + 1) := by
  set P' := SemistandardYoungTableau.benderKnuth P v
  obtain ⟨h0, hstep⟩ := hP
  have h0_v2 : P.rowCountLt 0 (v + 2) = YD.rowLen 0 :=
    le_antisymm (P.rowCountLt_le_rowLen 0 (v + 2))
      (h0 ▸ P.rowCountLt_mono 0 (Nat.le_succ (v + 1)))
  have hP'_0 : P'.rowCountLt 0 (v + 2) = YD.rowLen 0 := by
    rw [P.rowCountLt_benderKnuth_of_ge v 0 le_rfl, h0_v2]
  have hle_row (i : ℕ) : P.rowCountLt (i + 1) (v + 2) ≤ P'.rowCountLt i (v + 1) := by
    have h := P'.rowCountLt_succ_le i (v + 1)
    rwa [P.rowCountLt_benderKnuth_of_ge v (i + 1) le_rfl] at h
  have hle_base (i : ℕ) : P.rowCountLt i v ≤ P.rowCountLt (i + 1) (v + 2) := by
    rw [hstep i]; exact P.rowCountLt_mono (i + 1) (Nat.le_succ (v + 1))
  set M := YD.colLen 0 with hM_def
  have hsum_eq :
      ∑ i ∈ Finset.range M, (P'.rowCountLt i (v + 1) - P.rowCountLt i v) =
        ∑ i ∈ Finset.range M, (P.rowCountLt (i + 1) (v + 2) - P.rowCountLt i v) := by
    have hcont := P.content_benderKnuth_self v
    rw [P'.content_eq_sum v, P.content_succ_eq_sum v, ← hM_def] at hcont
    have hcast : ∀ i ∈ Finset.range M,
        P'.rowCountLt i (v + 1) - P'.rowCountLt i v =
          P'.rowCountLt i (v + 1) - P.rowCountLt i v := fun i _ ↦ by
      rw [P.rowCountLt_benderKnuth_of_le v i le_rfl]
    rw [Finset.sum_congr rfl hcast] at hcont
    rw [hcont]
    have hsum1 : ∑ i ∈ Finset.range M, (P.rowCountLt i (v + 2) - P.rowCountLt i (v + 1)) +
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 1) =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel (P.rowCountLt_mono i (Nat.le_succ (v + 1)))
    have hsum2 : ∑ i ∈ Finset.range M, (P.rowCountLt (i + 1) (v + 2) - P.rowCountLt i v) +
        ∑ i ∈ Finset.range M, P.rowCountLt i v =
        ∑ i ∈ Finset.range M, P.rowCountLt (i + 1) (v + 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_base i)
    have hshift_v1 : ∑ i ∈ Finset.range M, P.rowCountLt i v + P.rowCountLt 0 (v + 1) =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 1) := by
      rcases hM : M with _ | m
      · have hcol0 : YD.colLen 0 = 0 := hM_def.symm.trans hM
        have hlen0 : YD.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        simp [h0, hlen0]
      · rw [Finset.sum_range_succ' (fun i ↦ P.rowCountLt i (v + 1)) m]
        have hzero : P.rowCountLt (m + 1) (v + 1) = 0 :=
          P.rowCountLt_eq_zero_of_colLen_le (by omega) (v + 1)
        simp_rw [hstep]
        rw [Finset.sum_range_succ (fun i ↦ P.rowCountLt (i + 1) (v + 1)) m, hzero, add_zero,
          add_comm]
    have hshift_v2 : ∑ i ∈ Finset.range M, P.rowCountLt (i + 1) (v + 2) + P.rowCountLt 0 (v + 2) =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
      rcases hM : M with _ | m
      · have hcol0 : YD.colLen 0 = 0 := hM_def.symm.trans hM
        have hlen0 : YD.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        simp [h0_v2, hlen0]
      · rw [Finset.sum_range_succ' (fun i ↦ P.rowCountLt i (v + 2)) m]
        have hzero : P.rowCountLt (m + 1) (v + 2) = 0 :=
          P.rowCountLt_eq_zero_of_colLen_le (by omega) (v + 2)
        rw [Finset.sum_range_succ (fun i ↦ P.rowCountLt (i + 1) (v + 2)) m, hzero, add_zero,
          add_comm]
    omega
  have hterm_eq : ∀ i ∈ Finset.range M,
      P'.rowCountLt i (v + 1) - P.rowCountLt i v =
        P.rowCountLt (i + 1) (v + 2) - P.rowCountLt i v :=
    fun i hi ↦ ((Finset.sum_eq_sum_iff_of_le fun i _ ↦
      Nat.sub_le_sub_right (hle_row i) (P.rowCountLt i v)).mp hsum_eq.symm i hi).symm
  refine ⟨hP'_0, fun i ↦ ?_⟩
  rw [P.rowCountLt_benderKnuth_of_ge v (i + 1) le_rfl]
  by_cases hi : i < M
  · have hsub := hterm_eq i (Finset.mem_range.mpr hi)
    have hb1 := hle_base i
    have hb2 := hle_row i
    omega
  · have hge : YD.colLen 0 ≤ i := Nat.not_lt.mp hi
    rw [P'.rowCountLt_eq_zero_of_colLen_le hge (v + 1),
      P.rowCountLt_eq_zero_of_colLen_le (hge.trans (Nat.le_succ i)) (v + 2)]

private theorem hasSingletonRowCounts_benderKnuth_self {YD : YoungDiagram}
    (P : SemistandardYoungTableau YD) (v : ℕ) (hP : HasSingletonRowCounts P (v + 1)) :
    HasSingletonRowCounts (SemistandardYoungTableau.benderKnuth P v) v := by
  set P' := SemistandardYoungTableau.benderKnuth P v
  obtain ⟨h0, hstep⟩ := hP
  set M := YD.colLen 0 with hM_def
  have h0_le : P'.rowCountLt 0 (v + 1) ≤ YD.rowLen 0 := P'.rowCountLt_le_rowLen 0 (v + 1)
  have hstep_le (i : ℕ) : P'.rowCountLt (i + 1) (v + 1) ≤ P.rowCountLt i v := by
    rw [← P.rowCountLt_benderKnuth_of_le v i le_rfl]
    exact P'.rowCountLt_succ_le i v
  have hsum_v : P.content v + YD.rowLen 0 =
      ∑ i ∈ Finset.range M, (P.rowCountLt i (v + 2) - P.rowCountLt i v) := by
    rw [P.content_eq_sum v, ← hM_def]
    have hsum1 : ∑ i ∈ Finset.range M, (P.rowCountLt i (v + 1) - P.rowCountLt i v) +
        ∑ i ∈ Finset.range M, P.rowCountLt i v =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel (P.rowCountLt_mono i (Nat.le_succ v))
    have hsum2 : ∑ i ∈ Finset.range M, (P.rowCountLt i (v + 2) - P.rowCountLt i v) +
        ∑ i ∈ Finset.range M, P.rowCountLt i v =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel ((P.rowCountLt_mono i (Nat.le_succ v)).trans
          (P.rowCountLt_mono i (Nat.le_succ (v + 1))))
    have hshift : ∑ i ∈ Finset.range M, P.rowCountLt i (v + 1) + YD.rowLen 0 =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
      rcases hM : M with _ | m
      · have hcol0 : YD.colLen 0 = 0 := hM_def.symm.trans hM
        have hlen0 : YD.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        simp [hlen0]
      · rw [Finset.sum_range_succ' (fun i ↦ P.rowCountLt i (v + 2)) m, h0]
        have hzero : P.rowCountLt (m + 1) (v + 2) = 0 :=
          P.rowCountLt_eq_zero_of_colLen_le (by omega) (v + 2)
        simp_rw [hstep]
        rw [Finset.sum_range_succ (fun i ↦ P.rowCountLt (i + 1) (v + 2)) m, hzero, add_zero]
    omega
  have hsum_v1 : P'.content (v + 1) + P'.rowCountLt 0 (v + 1) +
      ∑ i ∈ Finset.range M, P'.rowCountLt (i + 1) (v + 1) =
      ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
    rw [P'.content_succ_eq_sum v, ← hM_def]
    have hcast : ∀ i ∈ Finset.range M,
        P'.rowCountLt i (v + 2) - P'.rowCountLt i (v + 1) =
          P.rowCountLt i (v + 2) - P'.rowCountLt i (v + 1) := fun i _ ↦ by
      rw [P.rowCountLt_benderKnuth_of_ge v i le_rfl]
    rw [Finset.sum_congr rfl hcast]
    have hsum1 : ∑ i ∈ Finset.range M, (P.rowCountLt i (v + 2) - P'.rowCountLt i (v + 1)) +
        ∑ i ∈ Finset.range M, P'.rowCountLt i (v + 1) =
        ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel ?_
      rw [← P.rowCountLt_benderKnuth_of_ge v i le_rfl]
      exact P'.rowCountLt_mono i (Nat.le_succ (v + 1))
    have hshift : P'.rowCountLt 0 (v + 1) + ∑ i ∈ Finset.range M, P'.rowCountLt (i + 1) (v + 1) =
        ∑ i ∈ Finset.range M, P'.rowCountLt i (v + 1) := by
      rcases hM : M with _ | m
      · have hcol0 : YD.colLen 0 = 0 := hM_def.symm.trans hM
        have hlen0 : YD.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        simp [show P'.rowCountLt 0 (v + 1) = 0 by omega]
      · rw [Finset.sum_range_succ' (fun i ↦ P'.rowCountLt i (v + 1)) m]
        have hzero : P'.rowCountLt (m + 1) (v + 1) = 0 :=
          P'.rowCountLt_eq_zero_of_colLen_le (by omega) (v + 1)
        rw [Finset.sum_range_succ (fun i ↦ P'.rowCountLt (i + 1) (v + 1)) m, hzero, add_zero,
          add_comm]
    omega
  have hsum_v_expand : P.content v + YD.rowLen 0 + ∑ i ∈ Finset.range M, P.rowCountLt i v =
      ∑ i ∈ Finset.range M, P.rowCountLt i (v + 2) := by
    rw [hsum_v, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      Nat.sub_add_cancel ((P.rowCountLt_mono i (Nat.le_succ v)).trans
        (P.rowCountLt_mono i (Nat.le_succ (v + 1))))
  have hcont_eq : P'.content (v + 1) = P.content v := P.content_benderKnuth_succ v
  have hsum_le : ∑ i ∈ Finset.range M, P'.rowCountLt (i + 1) (v + 1) ≤
      ∑ i ∈ Finset.range M, P.rowCountLt i v :=
    Finset.sum_le_sum fun i _ ↦ hstep_le i
  have h0_eq : P'.rowCountLt 0 (v + 1) = YD.rowLen 0 := by omega
  have hsum_eq : ∑ i ∈ Finset.range M, P'.rowCountLt (i + 1) (v + 1) =
      ∑ i ∈ Finset.range M, P.rowCountLt i v := by omega
  have hterm_eq : ∀ i ∈ Finset.range M, P'.rowCountLt (i + 1) (v + 1) = P.rowCountLt i v :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hstep_le i).mp hsum_eq
  refine ⟨h0_eq, fun i ↦ ?_⟩
  rw [P.rowCountLt_benderKnuth_of_le v i le_rfl]
  by_cases hi : i < M
  · exact (hterm_eq i (Finset.mem_range.mpr hi)).symm
  · have hge : YD.colLen 0 ≤ i := Nat.not_lt.mp hi
    rw [P.rowCountLt_eq_zero_of_colLen_le hge v,
      P'.rowCountLt_eq_zero_of_colLen_le (hge.trans (Nat.le_succ i)) (v + 1)]

private def benderKnuthSingletonEquiv (YD : YoungDiagram) (m v : ℕ) (hv1 : 1 ≤ v)
    (hvm : v + 1 ≤ m) :
    {P : SemistandardYoungTableau YD //
        (∀ c ∈ YD.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧ HasSingletonRowCounts P v} ≃
      {P : SemistandardYoungTableau YD //
        (∀ c ∈ YD.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧ HasSingletonRowCounts P (v + 1)} where
  toFun P :=
    ⟨SemistandardYoungTableau.benderKnuth P.1 v,
      fun c hc ↦ by
        rcases P.1.benderKnuth_apply_eq_or v c.1 c.2 with h | h | h
        · rw [h]; exact P.2.1 c hc
        · rw [h]; exact ⟨hv1, by omega⟩
        · rw [h]; exact ⟨by omega, hvm⟩,
      hasSingletonRowCounts_benderKnuth_succ P.1 v P.2.2⟩
  invFun P :=
    ⟨SemistandardYoungTableau.benderKnuth P.1 v,
      fun c hc ↦ by
        rcases P.1.benderKnuth_apply_eq_or v c.1 c.2 with h | h | h
        · rw [h]; exact P.2.1 c hc
        · rw [h]; exact ⟨hv1, by omega⟩
        · rw [h]; exact ⟨by omega, hvm⟩,
      hasSingletonRowCounts_benderKnuth_self P.1 v P.2.2⟩
  left_inv P := Subtype.ext (P.1.benderKnuth_benderKnuth v)
  right_inv P := Subtype.ext (P.1.benderKnuth_benderKnuth v)

private theorem centralizerCount_singleton_succ (n m v : ℕ) (hv1 : 1 ≤ v) (hvm : v + 1 ≤ m) :
    centralizerCount n m [Nat.toPNat v hv1] =
      centralizerCount n m [Nat.toPNat (v + 1) (by omega)] := by
  let u₁ : ℕ+ := Nat.toPNat v hv1
  let u₂ : ℕ+ := Nat.toPNat (v + 1) (by omega)
  rw [centralizerCount_eq_sum_partition_of_rows_iff n m [u₁]
      (fun μ P ↦ HasSingletonRowCounts P v) (fun w _ _ _ P hP ↦
        mem_centralizer_singleton_iff_hasSingletonRowCounts hP u₁),
    centralizerCount_eq_sum_partition_of_rows_iff n m [u₂]
      (fun μ P ↦ HasSingletonRowCounts P (v + 1)) (fun w _ _ _ P hP ↦
        mem_centralizer_singleton_iff_hasSingletonRowCounts hP u₂)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Nat.card_congr (benderKnuthSingletonEquiv (YoungDiagram.ofPartition μ) m v hv1 hvm)]

private theorem centralizerCount_singleton_gt (n m : ℕ) (a : ℕ+) (hgt : m < (a : ℕ)) :
    centralizerCount n m [a] = kroneckerDelta n 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [centralizerCount_zero, kroneckerDelta_self]
  · rw [kroneckerDelta_of_ne (Nat.ne_of_gt hn)]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun w ↦ ?_⟩)
    let T := insertionTableau w.1
    have hT : T.IsTableauRows := isTableauRows_insertionTableau w.1
    have hT_ne : T ≠ [] := by
      intro hnil
      have hlen := (flatten_insertionTableau_perm w.1).length_eq
      rw [show insertionTableau w.1 = [] from hnil, List.flatten_nil, List.length_nil,
        w.2.2.1] at hlen
      omega
    have hcol0 : 0 < (transposeTableau T).length := by
      rw [length_transposeTableau]
      cases hTeq : T with
      | nil => exact absurd hTeq hT_ne
      | cons r rs =>
        rw [List.headD_cons, List.length_pos_iff]
        exact fun hr ↦ hT.nil_notMem (hTeq ▸ hr ▸ List.mem_cons_self)
    have ha_col : a ∈ (transposeTableau T)[0] :=
      (mem_centralizer_singleton_iff_col a w.1).mp w.2.1 _ (List.getElem_mem hcol0)
    rw [getElem_transposeTableau, List.mem_filterMap] at ha_col
    obtain ⟨row, hrow, ha_row⟩ := ha_col
    have ha_mem : a ∈ row := by
      rcases row with _ | ⟨x, xs⟩
      · simp at ha_row
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha_row
        exact ha_row ▸ List.mem_cons_self
    have ha_w : a ∈ w.1 :=
      (flatten_insertionTableau_perm w.1).mem_iff.mp (List.mem_flatten.mpr ⟨row, hrow, ha_mem⟩)
    have hle := w.2.2.2 a ha_w
    omega

/-- **Theorem**: for every word length `n`, alphabet bound `m`, and single letter
`a : ℕ+`, the bounded centralizer count `centralizerCount n m [a]` equals
`centralizerCount n m [(1 : ℕ+)]` if `(a : ℕ) ≤ m`, and `kroneckerDelta n 0` if `m < (a : ℕ)`. -/
theorem centralizerCount_singleton (n m : ℕ) (a : ℕ+) :
    centralizerCount n m [a] =
      if (a : ℕ) ≤ m then centralizerCount n m [(1 : ℕ+)] else kroneckerDelta n 0 := by
  split_ifs with ham
  · have ha_pos := a.pos
    have haux : ∀ k : ℕ, k + 1 ≤ m →
        centralizerCount n m [Nat.toPNat (k + 1) (Nat.succ_pos k)] =
          centralizerCount n m [(1 : ℕ+)] := by
      intro k
      induction k with
      | zero =>
        intro _
        have h1 : Nat.toPNat 1 (Nat.succ_pos 0) = (1 : ℕ+) := PNat.eq rfl
        rw [h1]
      | succ k ih =>
        intro hk
        rw [← centralizerCount_singleton_succ n m (k + 1) (Nat.succ_pos k) hk, ih (by omega)]
    have ha_eq : a = Nat.toPNat (((a : ℕ) - 1) + 1) (Nat.succ_pos _) :=
      PNat.eq (show (a : ℕ) = ((a : ℕ) - 1) + 1 by omega)
    rw [ha_eq]
    exact haux ((a : ℕ) - 1) (by omega)
  · exact centralizerCount_singleton_gt n m a (Nat.not_le.mp ham)

end SingletonEnumeration

/-! ### Repeated-letter centralizer counts -/

section ReplicateEnumeration

/-- **Corollary (Section 5, p. 16)**: for all `n, m : ℕ`, `a : ℕ+`, and `1 ≤ k`,
`centralizerCount n m (List.replicate k a)` equals `centralizerCount n m [(1 : ℕ+)]` when
`(a : ℕ) ≤ m` and `kroneckerDelta n 0` otherwise. -/
theorem centralizerCount_replicate (n m : ℕ) (a : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    centralizerCount n m (List.replicate k a) =
      if (a : ℕ) ≤ m then centralizerCount n m [(1 : ℕ+)] else kroneckerDelta n 0 := by
  rw [centralizerCount_eq_of_centralizer_eq (centralizer_replicate_eq hk) n m,
    centralizerCount_singleton]

/-- Word-power form of `centralizerCount_replicate`: for all `1 ≤ k`,
`centralizerCount n m (wordPow [a] k)` equals `centralizerCount n m [(1 : ℕ+)]` when `(a : ℕ) ≤ m`
and `kroneckerDelta n 0` otherwise. -/
theorem centralizerCount_wordPow_singleton (n m : ℕ) (a : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    centralizerCount n m (wordPow [a] k) =
      if (a : ℕ) ≤ m then centralizerCount n m [(1 : ℕ+)] else kroneckerDelta n 0 := by
  rw [wordPow_singleton]; exact centralizerCount_replicate n m a hk

end ReplicateEnumeration

/-! ### Centralizer counts over `{1, 2}`: central binomial formula -/

section TwoLetterEnumeration

private def IsBinYamanouchi (w : List Bool) : Prop :=
  ∀ s : List Bool, s <:+ w → s.count true ≤ s.count false

@[simp]
private theorem isBinYamanouchi_nil : IsBinYamanouchi [] := fun s hs ↦ by
  rw [List.suffix_nil.mp hs]; simp

private theorem isBinYamanouchi_cons_iff {x : Bool} {w : List Bool} :
    IsBinYamanouchi (x :: w) ↔ IsBinYamanouchi w ∧ (x :: w).count true ≤ (x :: w).count false :=
  ⟨fun h ↦ ⟨fun s hs ↦ h s (hs.trans (List.suffix_cons x w)), h (x :: w) (List.suffix_refl _)⟩,
    fun ⟨hw, hself⟩ s hs ↦ (List.suffix_cons_iff.mp hs).elim (· ▸ hself) (fun hs' ↦ hw s hs')⟩

private theorem count_bool_add (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

private def pnatToBool (x : ℕ+) : Bool := decide ((x : ℕ) = 2)

private def boolToPNat (x : Bool) : ℕ+ := if x then 2 else 1

private theorem count_map_pnatToBool_true (l : List ℕ+) :
    (l.map pnatToBool).count true = l.count (2 : ℕ+) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, pnatToBool]
    by_cases hx : (x : ℕ) = 2
    · have hx2 : x = 2 := PNat.eq hx
      simp [hx2]
    · have hx2 : x ≠ 2 := fun h ↦ hx (congrArg PNat.val h)
      simp [hx, hx2]

private theorem count_map_pnatToBool_false {l : List ℕ+} (hl : ∀ x ∈ l, (x : ℕ) ≤ 2) :
    (l.map pnatToBool).count false = l.count (1 : ℕ+) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hxs := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    have hx2 := hl x List.mem_cons_self
    have hx1 := x.pos
    simp only [List.map_cons, List.count_cons, hxs, beq_iff_eq, pnatToBool]
    by_cases h2 : (x : ℕ) = 2
    · have hxeq2 : x = 2 := PNat.eq h2
      have hxne1 : x ≠ 1 := by intro h; rw [h] at h2; simp at h2
      simp [h2, hxne1]
    · have h1val : ((1 : ℕ+) : ℕ) = 1 := rfl
      have hxeq1 : x = 1 := PNat.eq (by rw [h1val]; omega)
      simp [hxeq1]

private theorem count_map_boolToPNat_two (l : List Bool) :
    (l.map boolToPNat).count (2 : ℕ+) = l.count true := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [boolToPNat, ih]

private theorem count_map_boolToPNat_one (l : List Bool) :
    (l.map boolToPNat).count (1 : ℕ+) = l.count false := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [boolToPNat, ih]

private def centralizerOneTwoEquivBinYamanouchi (n : ℕ) :
    {w : List ℕ+ // w ∈ centralizer [(1 : ℕ+)] ∧ w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ 2} ≃
      {w : List Bool // w.length = n ∧ IsBinYamanouchi w} where
  toFun w :=
    ⟨w.1.map pnatToBool, by simp [w.2.2.1], fun s hs ↦ by
      obtain ⟨t, ht⟩ := hs
      have hlen_le : s.length ≤ w.1.length := by
        have := congrArg List.length ht; simp at this; omega
      let s' : List ℕ+ := w.1.drop (w.1.length - s.length)
      have hs'_suf : s' <:+ w.1 := List.drop_suffix _ _
      have hs'_map : s'.map pnatToBool = s := by
        have hdrop := congrArg (List.drop t.length) ht
        rw [List.drop_left, ← List.map_drop] at hdrop
        have hlen_t : t.length = w.1.length - s.length := by
          have := congrArg List.length ht; simp at this; omega
        simpa [s', hlen_t] using hdrop.symm
      have hyam := (mem_centralizer_one_iff_isYamanouchi w.1 w.2.2.2).mp w.2.1 s' hs'_suf 1
      rw [← hs'_map, count_map_pnatToBool_true,
        count_map_pnatToBool_false fun x hx ↦ w.2.2.2 x (hs'_suf.subset hx)]
      exact hyam⟩
  invFun b :=
    ⟨b.1.map boolToPNat,
      (mem_centralizer_one_iff_isYamanouchi _ (fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; cases y <;> decide)).mpr (fun s hs i ↦ by
        obtain ⟨t, ht⟩ := hs
        have hlen_le : s.length ≤ b.1.length := by
          have := congrArg List.length ht; simp at this; omega
        let s' : List Bool := b.1.drop (b.1.length - s.length)
        have hs'_suf : s' <:+ b.1 := List.drop_suffix _ _
        have hs'_map : s'.map boolToPNat = s := by
          have hdrop := congrArg (List.drop t.length) ht
          rw [List.drop_left, ← List.map_drop] at hdrop
          have hlen_t : t.length = b.1.length - s.length := by
            have := congrArg List.length ht; simp at this; omega
          simpa [s', hlen_t] using hdrop.symm
        rcases lt_trichotomy i 1 with hlt | rfl | hgt
        · exact absurd hlt (not_lt.mpr i.pos)
        · rw [← hs'_map, show (1 : ℕ+) + 1 = 2 from rfl,
            count_map_boolToPNat_two, count_map_boolToPNat_one]
          exact b.2.2 s' hs'_suf
        · have hzero : s.count (i + 1) = 0 := List.count_eq_zero.mpr fun hmem ↦ by
            rw [← hs'_map, List.mem_map] at hmem
            obtain ⟨y, _, hy⟩ := hmem
            have hi1 : 1 < (i : ℕ) := hgt
            have hval := congrArg PNat.val hy
            cases y with
            | false => change (1 : ℕ) = (i : ℕ) + 1 at hval; omega
            | true => change (2 : ℕ) = (i : ℕ) + 1 at hval; omega
          rw [hzero]; exact Nat.zero_le _),
      by simp [b.2.1],
      fun x hx ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; cases y <;> decide⟩
  left_inv w := Subtype.ext <| List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    simp only [List.getElem_map]
    have hx2 := w.2.2.2 w.1[i] (List.getElem_mem hi₂)
    have hx1 := w.1[i].pos
    by_cases h2 : (w.1[i] : ℕ) = 2
    · simp only [pnatToBool, boolToPNat, h2, decide_true, ↓reduceIte]
      exact PNat.eq (show ((2 : ℕ+) : ℕ) = (w.1[i] : ℕ) from h2.symm)
    · simp only [pnatToBool, boolToPNat, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact PNat.eq (show ((1 : ℕ+) : ℕ) = (w.1[i] : ℕ) by simp; omega)
  right_inv b := Subtype.ext <| List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    simp only [List.getElem_map]
    cases b.1[i] <;> rfl

private abbrev BinYamCounts (a b : ℕ) : Type :=
  {w : List Bool // w.count false = a ∧ w.count true = b ∧ IsBinYamanouchi w}

private instance instFiniteBinYamCounts (a b : ℕ) : Finite (BinYamCounts a b) :=
  Finite.of_injective (β := Fin (a + b) → Bool)
    (fun w i ↦ w.1[i.1]'((by rw [← count_bool_add, w.2.1, w.2.2.1]; exact i.2)))
    fun w₁ w₂ h ↦ Subtype.ext <| List.ext_getElem
      (by rw [← count_bool_add, w₁.2.1, w₁.2.2.1, ← count_bool_add, w₂.2.1, w₂.2.2.1])
      fun i hi₁ _ ↦ congrFun h ⟨i, (by rw [← count_bool_add, w₁.2.1, w₁.2.2.1] at hi₁; exact hi₁)⟩

private theorem card_binYamCounts_zero_right (a : ℕ) : Nat.card (BinYamCounts a 0) = 1 :=
  @Nat.card_unique _
    ⟨⟨List.replicate a false, by simp, by simp [List.count_replicate],
      fun s hs ↦ by
      have hcnt : s.count true = 0 := List.count_eq_zero.mpr fun hmem ↦ by
        have h := List.mem_replicate.mp (hs.subset hmem)
        cases h.2
      rw [hcnt]; exact Nat.zero_le _⟩⟩
    ⟨fun w₁ w₂ ↦ Subtype.ext <| by
      have hall : ∀ w : BinYamCounts a 0, w.1 = List.replicate a false := fun w ↦ by
        have hlen : w.1.length = a := by rw [← count_bool_add, w.2.1, w.2.2.1, add_zero]
        refine List.eq_replicate_iff.mpr ⟨hlen, fun x hx ↦ ?_⟩
        cases x
        · rfl
        · have hpos : 0 < w.1.count true := List.count_pos_iff.mpr hx
          omega
      exact (hall w₁).trans (hall w₂).symm⟩

private theorem card_binYamCounts_of_lt {a b : ℕ} (h : a < b) : Nat.card (BinYamCounts a b) = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun w ↦ by
    have hle := w.2.2.2 w.1 (List.suffix_refl _)
    rw [w.2.1, w.2.2.1] at hle
    omega⟩)

private def binYamConsEquiv (a b : ℕ) (hba : b ≤ a) :
    BinYamCounts (a + 1) (b + 1) ≃ BinYamCounts a (b + 1) ⊕ BinYamCounts (a + 1) b where
  toFun
    | ⟨[], h1, _, _⟩ => absurd h1 (by simp)
    | ⟨false :: tail, h1, h2, hy⟩ =>
      Sum.inl ⟨tail, by simpa using h1, by simpa using h2, (isBinYamanouchi_cons_iff.mp hy).1⟩
    | ⟨true :: tail, h1, h2, hy⟩ =>
      Sum.inr ⟨tail, by simpa using h1, by simpa using h2, (isBinYamanouchi_cons_iff.mp hy).1⟩
  invFun
    | Sum.inl w =>
      ⟨false :: w.1, by simp [w.2.1], by simp [w.2.2.1],
        isBinYamanouchi_cons_iff.mpr ⟨w.2.2.2, by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
            Bool.false_eq_true, add_zero, w.2.1, w.2.2.1]
          omega⟩⟩
    | Sum.inr w =>
      ⟨true :: w.1, by simp [w.2.1], by simp [w.2.2.1],
        isBinYamanouchi_cons_iff.mpr ⟨w.2.2.2, by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
            Bool.true_eq_false, add_zero, w.2.1, w.2.2.1]
          omega⟩⟩
  left_inv
    | ⟨[], h1, _, _⟩ => absurd h1 (by simp)
    | ⟨false :: _, _, _, _⟩ => rfl
    | ⟨true :: _, _, _, _⟩ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

private theorem card_binYamCounts_succ_succ (a b : ℕ) (hba : b ≤ a) :
    Nat.card (BinYamCounts (a + 1) (b + 1)) =
      Nat.card (BinYamCounts a (b + 1)) + Nat.card (BinYamCounts (a + 1) b) := by
  rw [Nat.card_congr (binYamConsEquiv a b hba), Nat.card_sum]

private theorem choose_le_choose_succ_of_two_mul_lt {N k : ℕ} (hk : 2 * k + 1 ≤ N) :
    N.choose k ≤ N.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : k + 1 ≤ N - k := by omega
  nlinarith [Nat.choose_pos (show k ≤ N by omega)]

private theorem card_binYamCounts_eq_choose_sub :
    ∀ (s a b : ℕ), a + b = s → 1 ≤ b → b ≤ a →
      Nat.card (BinYamCounts a b) = (a + b).choose b - (a + b).choose (b - 1) := by
  intro s
  induction s with
  | zero => intro a b hab hb _; omega
  | succ s ih =>
    intro a b hab hb hba
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [card_binYamCounts_succ_succ a' b' (by omega)]
    rcases eq_or_lt_of_le hba with heq | hlt
    · have ha'_eq : a' = b' := by omega
      subst a'
      rw [card_binYamCounts_of_lt (Nat.lt_succ_self b'), zero_add]
      rcases Nat.eq_zero_or_pos b' with rfl | hb'_pos
      · rw [card_binYamCounts_zero_right]; decide
      · rw [ih (b' + 1) b' (by omega) hb'_pos (Nat.le_succ b')]
        have hpas1 : (b' + 1 + (b' + 1)).choose (b' + 1) =
            (b' + 1 + b').choose b' + (b' + 1 + b').choose (b' + 1) := by
          rw [show b' + 1 + (b' + 1) = (b' + 1 + b') + 1 by omega, Nat.choose_succ_succ]
        have hsymm : (b' + 1 + b').choose (b' + 1) = (b' + 1 + b').choose b' :=
          Nat.choose_symm_of_eq_add rfl
        have hb_eq : (b' - 1) + 1 = b' := by omega
        have hpas2 : (b' + 1 + (b' + 1)).choose b' =
            (b' + 1 + b').choose (b' - 1) + (b' + 1 + b').choose b' := by
          rw [show b' + 1 + (b' + 1) = (b' + 1 + b') + 1 by omega, ← hb_eq,
            Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hpas1 hsymm hpas2 ⊢
        omega
    · have hb'a' : b' + 1 ≤ a' := by omega
      have hpas1 : (a' + 1 + (b' + 1)).choose (b' + 1) =
          (a' + (b' + 1)).choose b' + (a' + (b' + 1)).choose (b' + 1) := by
        rw [show a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 by omega, Nat.choose_succ_succ]
      rcases Nat.eq_zero_or_pos b' with rfl | hb'_pos
      · rw [ih a' 1 (by omega) le_rfl hb'a', card_binYamCounts_zero_right]
        simp only [Nat.succ_eq_add_one, Nat.sub_self, Nat.choose_zero_right] at hpas1 ⊢
        rw [show a' + (0 + 1) = a' + 1 by omega, show (0 : ℕ) + 1 = 1 by rfl] at hpas1 ⊢
        simp only [Nat.choose_one_right] at hpas1 ⊢
        omega
      · rw [ih a' (b' + 1) (by omega) (by omega) hb'a',
          ih (a' + 1) b' (by omega) hb'_pos (by omega)]
        have hb_eq : (b' - 1) + 1 = b' := by omega
        have hpas2 : (a' + 1 + (b' + 1)).choose b' =
            (a' + (b' + 1)).choose (b' - 1) + (a' + (b' + 1)).choose b' := by
          rw [show a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 by omega, ← hb_eq,
            Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have hle1 : (a' + (b' + 1)).choose (b' - 1) ≤ (a' + (b' + 1)).choose b' := by
          have := choose_le_choose_succ_of_two_mul_lt (N := a' + (b' + 1)) (k := b' - 1) (by omega)
          rwa [hb_eq] at this
        have hle2 : (a' + (b' + 1)).choose b' ≤ (a' + (b' + 1)).choose (b' + 1) :=
          choose_le_choose_succ_of_two_mul_lt (N := a' + (b' + 1)) (k := b') (by omega)
        have hsum_eq : a' + 1 + b' = a' + (b' + 1) := by omega
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsum_eq] at hpas1 hpas2 ⊢
        omega

private def binYamanouchiLengthEquivSigma (n : ℕ) :
    {w : List Bool // w.length = n ∧ IsBinYamanouchi w} ≃
      Σ b : Fin (n / 2 + 1), BinYamCounts (n - b.1) b.1 where
  toFun w :=
    have hsum : w.1.count false + w.1.count true = n := by rw [count_bool_add, w.2.1]
    have hle : w.1.count true ≤ w.1.count false := w.2.2 w.1 (List.suffix_refl _)
    ⟨⟨w.1.count true, Nat.lt_succ_of_le (by omega)⟩,
      ⟨w.1, by dsimp only; omega, rfl, w.2.2⟩⟩
  invFun p :=
    ⟨p.2.1, by rw [← count_bool_add, p.2.2.1, p.2.2.2.1]; omega, p.2.2.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨b, hb⟩, ⟨w, hfa, htr, hy⟩⟩
    have hb_eq : b = w.count true := htr.symm
    subst hb_eq
    rfl

/-- **Corollary (Section 5, p. 16)**: for every `n : ℕ`, the number of length-`n` words over
`{1, 2}` commuting with `[1]` in the plactic monoid equals the central binomial coefficient
`Nat.choose n (n / 2)`. -/
theorem centralizerCount_two_one_eq_centralBinom (n : ℕ) :
    centralizerCount n 2 [(1 : ℕ+)] = n.choose (n / 2) := by
  rw [centralizerCount_def, Nat.card_congr (centralizerOneTwoEquivBinYamanouchi n),
    Nat.card_congr (binYamanouchiLengthEquivSigma n), Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card (BinYamCounts (n - k) k)),
    Finset.sum_range_succ', card_binYamCounts_zero_right]
  have hterms : ∀ k ∈ Finset.range (n / 2),
      Nat.card (BinYamCounts (n - (k + 1)) (k + 1)) = n.choose (k + 1) - n.choose k := by
    intro k hk
    have hk_lt : k < n / 2 := Finset.mem_range.mp hk
    rw [card_binYamCounts_eq_choose_sub n (n - (k + 1)) (k + 1) (by omega)
      (Nat.succ_pos k) (by omega), show n - (k + 1) + (k + 1) = n by omega, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterms]
  have htel : ∀ m ≤ n / 2,
      (∑ k ∈ Finset.range m, (n.choose (k + 1) - n.choose k)) + 1 = n.choose m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, Nat.add_right_comm, ih (Nat.le_of_succ_le hm)]
      have hle := choose_le_choose_succ_of_two_mul_lt (N := n) (k := m) (by omega)
      omega
  exact htel (n / 2) le_rfl

/-- **Corollary (Section 5, p. 16)**: for every `n : ℕ`, the number of length-`n` words over
`{1, 2}` commuting with `[2]` in the plactic monoid also equals `Nat.choose n (n / 2)`. -/
theorem centralizerCount_two_two_eq_centralBinom (n : ℕ) :
    centralizerCount n 2 [(2 : ℕ+)] = n.choose (n / 2) := by
  rw [centralizerCount_singleton, ite_eq_left (by decide), centralizerCount_two_one_eq_centralBinom]

end TwoLetterEnumeration

/-! ### Labeled $(P, \omega)$-partition generating series: Theorem `\label{Par_m}` -/

section PPartitionGeneratingFunction

/-- **Theorem (`\label{Par_m}`, Stanley)**: for any finite poset `P` equipped with a labeling
`ω : P ≃ Fin n`, multiplying the `(P, ω)`-partition generating series
`Order.pPartitionSeries P ω` by `(1 - PowerSeries.X) ^ (n + 1)` yields the poset Eulerian
polynomial `Order.posetEulerianPoly P ω`. -/
theorem pPartitionSeries_mul_one_sub_X_pow (P : Type*) [PartialOrder P]
    {n : ℕ} (ω : P ≃ Fin n) :
    (1 - PowerSeries.X) ^ (n + 1) * Order.pPartitionSeries P ω =
      (Order.posetEulerianPoly P ω : PowerSeries ℝ) :=
  Order.one_sub_X_pow_mul_pPartitionSeries_eq_posetEulerianPoly P ω

/-- **Young diagram $(P, \omega)$-partition bridge** (Section 5, p. 17): for every Young diagram
`μ` and every `m ≥ 1`, the number of semistandard Young tableaux of shape `μ` with cell entries
in `{1, …, m}` equals `Order.pPartitionCount (OrderDual ↥μ.cells)
(YoungDiagram.rowRightToLeftLabeling μ) (m - 1)`. -/
theorem card_ssyt_Icc_eq_pPartitionCount (μ : YoungDiagram) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m} =
      Order.pPartitionCount (OrderDual ↥μ.cells)
        (YoungDiagram.rowRightToLeftLabeling μ) (m - 1) := by
  have heq : {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m} =
      {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, 0 < P c.1 c.2 ∧ P c.1 c.2 ≤ m} := by
    simp only [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero]
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  rw [heq, Nat.card_congr (YoungDiagram.shiftedSSYTEquivBoundedSSYT μ 0 m), Nat.sub_zero]
  conv_lhs => rw [hm_eq, YoungDiagram.card_boundedSSYT_eq_pPartitionCount]

end PPartitionGeneratingFunction

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete witness for Theorem `\label{cnm1}` inside the alphabet:
`centralizerCount 3 4 [(2 : ℕ+)] = centralizerCount 3 4 [(1 : ℕ+)]`. -/
theorem centralizerCount_three_four_two :
    centralizerCount 3 4 [(2 : ℕ+)] = centralizerCount 3 4 [(1 : ℕ+)] := by
  rw [centralizerCount_singleton, ite_eq_left (by decide)]

/-- Concrete witness for the central binomial formula at `n = 4`:
`centralizerCount 4 2 [(1 : ℕ+)] = 6`. -/
theorem centralizerCount_four_two_one :
    centralizerCount 4 2 [(1 : ℕ+)] = 6 := by
  rw [centralizerCount_two_one_eq_centralBinom]; decide

/-- Concrete witness for Theorem `\label{cnm1}` above the alphabet bound with `n > 0`:
`centralizerCount 3 2 [(5 : ℕ+)] = 0`. -/
theorem centralizerCount_three_two_five :
    centralizerCount 3 2 [(5 : ℕ+)] = 0 := by
  rw [centralizerCount_singleton]; decide

/-- Concrete witness for Theorem `\label{cnm1}` above the alphabet bound with `n = 0`:
`centralizerCount 0 2 [(5 : ℕ+)] = 1`. -/
theorem centralizerCount_zero_two_five :
    centralizerCount 0 2 [(5 : ℕ+)] = 1 := by
  rw [centralizerCount_singleton]; decide

/-- Concrete witness for the repeated-letter corollary:
`centralizerCount 4 2 (List.replicate 3 (2 : ℕ+)) = 6`. -/
theorem centralizerCount_four_two_replicate_three_two :
    centralizerCount 4 2 (List.replicate 3 (2 : ℕ+)) = 6 := by
  rw [centralizerCount_replicate (hk := by decide), ite_eq_left (by decide),
    centralizerCount_two_one_eq_centralBinom]
  decide

end Witnesses

end Papers.arxiv_2410_20460
