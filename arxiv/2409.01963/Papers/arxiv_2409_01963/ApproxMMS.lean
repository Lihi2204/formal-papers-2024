module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Guaranteeing `2/3`-MMS via Threshold-Graph Matchings

This module formalizes Section 4 (`sec:mms`, `main.tex:475-568`) and Lemma `lem:matching_efx`
(`main.tex:635-642`) of Hannaneh Akrami and Nidhi Rathi, *Achieving Maximin Share and EFX/EF1
Guarantees Simultaneously* (`arXiv:2409.01963`).

## Main definitions

* `Papers.arxiv_2409_01963.approxMMS`: Algorithm 1 (`alg:approx-mms`, `main.tex:497-514`),
  computing a complete `2/3`-`MMS` allocation by iteratively partitioning remaining goods and
  matching bundles in the threshold graph.

## Main results

* `Papers.arxiv_2409_01963.exists_partition_of_lt_two_thirds_general`,
  `Papers.arxiv_2409_01963.lemma_reduction`: Lemma `lem:reduction` (`main.tex:525-546`).
* `Papers.arxiv_2409_01963.exists_nonempty_closed_matching`,
  `Papers.arxiv_2409_01963.lemma_matching_efx`, `Papers.arxiv_2409_01963.lemma_matching`:
  Lemmas `lem:matching_efx` (`main.tex:635-642`) and `lem:matching` (`main.tex:550-556`).
* `Papers.arxiv_2409_01963.approxMMS_spec`, `Papers.arxiv_2409_01963.thm_two_thirds_mms`:
  Theorem `thm:2-3-mms` (`main.tex:519-521`, `558-568`, Amanatidis et al. 2017) — Algorithm 1
  returns a complete `2/3`-`MMS` allocation.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section ReductionLemma

/-- Generalized form of **Lemma `lem:reduction` (`main.tex:525-546`)**: given any complete
`n`-partition `P` where every bundle has value at least `M` to agent `i`, and `k < n` bundles
`A_1, ..., A_k` each of value strictly less than `(2/3) * M` to agent `i`, the remaining items
`M \ ⋃ A_j` can be partitioned into `n - k` bundles each of value at least `(2/3) * M` to `i`. -/
theorem exists_partition_of_lt_two_thirds_general {n m k : ℕ}
    {W : AdditiveValuation n m ℝ} (i : Fin n) (hk : k < n)
    (P : BundleAllocation n m) (hPcomp : P.IsComplete)
    {M : ℝ} (hM : ∀ r : Fin n, M ≤ W.bundleVal i (P.bundle r))
    (A : Fin k → Finset (Fin m))
    (hA : ∀ j : Fin k, W.bundleVal i (A j) < (2 / 3 : ℝ) * M) :
    ∃ B : Fin (n - k) → Finset (Fin m),
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      Finset.univ.biUnion B = Finset.univ \ Finset.univ.biUnion A ∧
      ∀ j : Fin (n - k), (2 / 3 : ℝ) * M ≤ W.bundleVal i (B j) := by
  classical
  let U : Finset (Fin m) := Finset.univ.biUnion A
  let rem : Finset (Fin m) := Finset.univ \ U
  have hnk_pos : 0 < n - k := by omega
  by_cases hMle : M ≤ 0
  · refine ⟨fun j => if j.val = 0 then rem else ∅, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact absurd (Fin.ext (ha.trans hb.symm)) hab
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with hj0
        · exact hj
        · exact absurd hj (Finset.notMem_empty g)
      · intro hg
        exact ⟨⟨0, hnk_pos⟩, by simp only [ite_true]; exact hg⟩
    · intro j
      have h0 : 0 ≤ W.bundleVal i (if j.val = 0 then rem else ∅) := W.bundleVal_nonneg i _
      linarith
  · push Not at hMle
    let D : Fin n → Finset (Fin m) := fun r => P.bundle r ∩ U
    let C' : Fin n → Finset (Fin m) := fun r => P.bundle r \ U
    let C0 : Finset (Fin n) := Finset.univ.filter fun r => W.bundleVal i (D r) ≤ (1 / 3 : ℝ) * M
    let C1 : Finset (Fin n) := Finset.univ.filter fun r =>
      (1 / 3 : ℝ) * M < W.bundleVal i (D r) ∧ W.bundleVal i (D r) ≤ (2 / 3 : ℝ) * M
    let C2 : Finset (Fin n) := Finset.univ.filter fun r => (2 / 3 : ℝ) * M < W.bundleVal i (D r)
    have hdisj01 : Disjoint C0 C1 := Finset.disjoint_left.2 fun r h0 h1 => by
      have a := (Finset.mem_filter.1 h0).2
      have b := (Finset.mem_filter.1 h1).2.1
      linarith
    have hdisj02 : Disjoint C0 C2 := Finset.disjoint_left.2 fun r h0 h2 => by
      have a := (Finset.mem_filter.1 h0).2
      have b := (Finset.mem_filter.1 h2).2
      linarith
    have hdisj12 : Disjoint C1 C2 := Finset.disjoint_left.2 fun r h1 h2 => by
      have a := (Finset.mem_filter.1 h1).2.2
      have b := (Finset.mem_filter.1 h2).2
      linarith
    have hunion012 : C0 ∪ C1 ∪ C2 = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, C0, C1,
        C2]
      rcases le_or_gt (W.bundleVal i (D r)) ((1 / 3 : ℝ) * M) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt (W.bundleVal i (D r)) ((2 / 3 : ℝ) * M) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    have hcard_sum : C0.card + C1.card + C2.card = n := by
      have hdisj01_2 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩
      calc
        C0.card + C1.card + C2.card = (C0 ∪ C1).card + C2.card := by
          rw [Finset.card_union_of_disjoint hdisj01]
        _ = (C0 ∪ C1 ∪ C2).card := (Finset.card_union_of_disjoint hdisj01_2).symm
        _ = n := by rw [hunion012, Finset.card_univ, Fintype.card_fin]
    -- Count bound: `n - k ≤ C0.card + C1.card / 2`.
    have hcount : n - k ≤ C0.card + C1.card / 2 := by
      by_cases hk0 : k = 0
      · subst hk0
        have hU0 : U = ∅ := by
          ext g
          simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_exists]
          intro j; exact Fin.elim0 j
        have hC0_univ : C0 = Finset.univ := by
          ext r
          simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, D, hU0,
            Finset.inter_empty, W.bundleVal_empty]
          linarith
        rw [hC0_univ, Finset.card_univ, Fintype.card_fin]
        omega
      · have hsumD_eq : ∑ r : Fin n, W.bundleVal i (D r) = W.bundleVal i U := by
          have hdisjD : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) D :=
            fun a _ b _ hab =>
              (P.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left
          rw [← bundleVal_biUnion W i Finset.univ D hdisjD]
          congr 1
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, D, Finset.mem_inter]
          exact ⟨fun ⟨_, _, hgU⟩ => hgU, fun hgU => let ⟨r, hr⟩ := hPcomp g; ⟨r, hr, hgU⟩⟩
        have hsumD_lt : ∑ r : Fin n, W.bundleVal i (D r) < (k : ℝ) * ((2 / 3 : ℝ) * M) := by
          have hkne : (Finset.univ : Finset (Fin k)).Nonempty :=
            Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
          calc
            ∑ r : Fin n, W.bundleVal i (D r) = W.bundleVal i U := hsumD_eq
            _ ≤ ∑ j : Fin k, W.bundleVal i (A j) := bundleVal_biUnion_le W i Finset.univ A
            _ < ∑ _j : Fin k, ((2 / 3 : ℝ) * M) :=
              Finset.sum_lt_sum_of_nonempty hkne fun j _ => hA j
            _ = (k : ℝ) * ((2 / 3 : ℝ) * M) := by simp
        have hsumD_ge : (C1.card : ℝ) * ((1 / 3 : ℝ) * M) + (C2.card : ℝ) * ((2 / 3 : ℝ) * M) ≤
            ∑ r : Fin n, W.bundleVal i (D r) := by
          have hdisj01_2 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩
          rw [← hunion012, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
          have h0 : 0 ≤ ∑ r ∈ C0, W.bundleVal i (D r) :=
            Finset.sum_nonneg fun r _ => W.bundleVal_nonneg i (D r)
          have h1 : (C1.card : ℝ) * ((1 / 3 : ℝ) * M) ≤ ∑ r ∈ C1, W.bundleVal i (D r) := by
            calc
              (C1.card : ℝ) * ((1 / 3 : ℝ) * M) = ∑ _r ∈ C1, ((1 / 3 : ℝ) * M) := by simp
              _ ≤ ∑ r ∈ C1, W.bundleVal i (D r) :=
                Finset.sum_le_sum fun r hr => le_of_lt (Finset.mem_filter.1 hr).2.1
          have h2 : (C2.card : ℝ) * ((2 / 3 : ℝ) * M) ≤ ∑ r ∈ C2, W.bundleVal i (D r) := by
            calc
              (C2.card : ℝ) * ((2 / 3 : ℝ) * M) = ∑ _r ∈ C2, ((2 / 3 : ℝ) * M) := by simp
              _ ≤ ∑ r ∈ C2, W.bundleVal i (D r) :=
                Finset.sum_le_sum fun r hr => le_of_lt (Finset.mem_filter.1 hr).2
          linarith
        have hreal : (C1.card : ℝ) + 2 * (C2.card : ℝ) < 2 * (k : ℝ) := by
          have hlt : (C1.card : ℝ) * ((1 / 3 : ℝ) * M) + (C2.card : ℝ) * ((2 / 3 : ℝ) * M) <
              (k : ℝ) * ((2 / 3 : ℝ) * M) := lt_of_le_of_lt hsumD_ge hsumD_lt
          nlinarith
        have hnat : C1.card + 2 * C2.card < 2 * k := by
          exact_mod_cast hreal
        omega
    -- Construct `C0.card + C1.card / 2` pairwise disjoint subsets of `rem` each valued `≥ (2/3)*M`.
    let e0 : Fin C0.card ≃ C0 := C0.equivFin.symm
    let e1 : Fin C1.card ≃ C1 := C1.equivFin.symm
    let m0 := C0.card + C1.card / 2
    let base : Fin m0 → Finset (Fin m) := fun t =>
      if h : t.val < C0.card then C' (e0 ⟨t.val, h⟩).1
      else
        let p := t.val - C0.card
        C' (e1 ⟨2 * p, by omega⟩).1 ∪ C' (e1 ⟨2 * p + 1, by omega⟩).1
    have hbase_sub : ∀ t : Fin m0, base t ⊆ rem := by
      intro t g hg
      dsimp only [base] at hg
      split_ifs at hg with ht
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ g, (Finset.mem_sdiff.1 hg).2⟩
      · rcases Finset.mem_union.1 hg with hg1 | hg2
        · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ g, (Finset.mem_sdiff.1 hg1).2⟩
        · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ g, (Finset.mem_sdiff.1 hg2).2⟩
    have hbase_disj : Pairwise fun a b : Fin m0 => Disjoint (base a) (base b) := by
      intro a b hab
      have hC'_disj : ∀ {r₁ r₂ : Fin n}, r₁ ≠ r₂ → Disjoint (C' r₁) (C' r₂) := fun hne =>
        (P.pairwiseDisjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset
      dsimp only [base]
      split_ifs with ha hb hb
      · apply hC'_disj
        intro hEq
        have he := congrArg Fin.val (e0.injective (Subtype.ext hEq))
        dsimp only at he
        exact hab (Fin.ext he)
      · refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
        · exact hC'_disj fun hEq =>
            Finset.disjoint_left.1 hdisj01 (e0 ⟨a.val, ha⟩).2 (hEq ▸ (e1 _).2)
        · exact hC'_disj fun hEq =>
            Finset.disjoint_left.1 hdisj01 (e0 ⟨a.val, ha⟩).2 (hEq ▸ (e1 _).2)
      · refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
        · exact hC'_disj fun hEq =>
            Finset.disjoint_left.1 hdisj01 (e0 ⟨b.val, hb⟩).2 (hEq.symm ▸ (e1 _).2)
        · exact hC'_disj fun hEq =>
            Finset.disjoint_left.1 hdisj01 (e0 ⟨b.val, hb⟩).2 (hEq.symm ▸ (e1 _).2)
      · have hne_idx : a.val ≠ b.val := fun h => hab (Fin.ext h)
        refine Finset.disjoint_union_left.2
          ⟨Finset.disjoint_union_right.2 ⟨?_, ?_⟩, Finset.disjoint_union_right.2 ⟨?_, ?_⟩⟩
        all_goals
          apply hC'_disj
          intro hEq
          have hv := congrArg Fin.val (e1.injective (Subtype.ext hEq))
          dsimp only at hv
          omega
    have hbase_val : ∀ t : Fin m0, (2 / 3 : ℝ) * M ≤ W.bundleVal i (base t) := by
      intro t
      dsimp only [base]
      split_ifs with ht
      · set r := (e0 ⟨t.val, ht⟩).1
        have hDle : W.bundleVal i (D r) ≤ (1 / 3 : ℝ) * M :=
          (Finset.mem_filter.1 (e0 ⟨t.val, ht⟩).2).2
        have hsplit := bundleVal_inter_add_sdiff W i (P.bundle r) U
        have hPr := hM r
        linarith
      · set p := t.val - C0.card
        set r₁ := (e1 ⟨2 * p, by omega⟩).1
        set r₂ := (e1 ⟨2 * p + 1, by omega⟩).1
        have hr_ne : r₁ ≠ r₂ := by
          intro hEq
          have hv := congrArg Fin.val (e1.injective (Subtype.ext hEq))
          dsimp only at hv
          omega
        have hdisj : Disjoint (C' r₁) (C' r₂) :=
          (P.pairwiseDisjoint hr_ne).mono Finset.sdiff_subset Finset.sdiff_subset
        rw [bundleVal_union_of_disjoint W i hdisj]
        have hD1 : W.bundleVal i (D r₁) ≤ (2 / 3 : ℝ) * M :=
          (Finset.mem_filter.1 (e1 ⟨2 * p, by omega⟩).2).2.2
        have hD2 : W.bundleVal i (D r₂) ≤ (2 / 3 : ℝ) * M :=
          (Finset.mem_filter.1 (e1 ⟨2 * p + 1, by omega⟩).2).2.2
        have hs1 := bundleVal_inter_add_sdiff W i (P.bundle r₁) U
        have hs2 := bundleVal_inter_add_sdiff W i (P.bundle r₂) U
        linarith [hM r₁, hM r₂]
    -- Build the exact partition `B : Fin (n - k) → Finset (Fin m)` of `rem`, assigning
    -- all remaining items of `rem` into `B 0`.
    let j0 : Fin (n - k) := ⟨0, hnk_pos⟩
    let restUnion : Finset (Fin m) :=
      (Finset.univ.erase j0).biUnion fun j => base ⟨j.val, by omega⟩
    let B : Fin (n - k) → Finset (Fin m) := fun j =>
      if j = j0 then rem \ restUnion else base ⟨j.val, by omega⟩
    refine ⟨B, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [B]
      by_cases ha : a = j0 <;> by_cases hb : b = j0
      · exact absurd (ha.trans hb.symm) hab
      · rw [ite_eq_left ha, ite_eq_right hb]
        refine Finset.disjoint_left.2 fun g hg1 hg2 => (Finset.mem_sdiff.1 hg1).2 ?_
        exact Finset.mem_biUnion.2 ⟨b, Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩, hg2⟩
      · rw [ite_eq_right ha, ite_eq_left hb]
        refine Finset.disjoint_left.2 fun g hg1 hg2 => (Finset.mem_sdiff.1 hg2).2 ?_
        exact Finset.mem_biUnion.2 ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩, hg1⟩
      · rw [ite_eq_right ha, ite_eq_right hb]
        exact hbase_disj fun hEq =>
          hab (Fin.ext (by have := congrArg Fin.val hEq; simpa using this))
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        dsimp only [B] at hj
        split_ifs at hj with hj0
        · exact (Finset.mem_sdiff.1 hj).1
        · exact hbase_sub ⟨j.val, by omega⟩ hj
      · intro hg
        by_cases hgr : g ∈ restUnion
        · obtain ⟨j, hjne, hgj⟩ := Finset.mem_biUnion.1 hgr
          exact ⟨j, by dsimp only [B]; rw [ite_eq_right (Finset.mem_erase.1 hjne).1]; exact hgj⟩
        · exact ⟨j0, by dsimp only [B]; rw [ite_eq_left rfl]; exact Finset.mem_sdiff.2 ⟨hg, hgr⟩⟩
    · intro j
      dsimp only [B]
      split_ifs with hj0
      · have hbase0_sub : base ⟨0, by omega⟩ ⊆ rem \ restUnion := by
          intro g hg
          refine Finset.mem_sdiff.2 ⟨hbase_sub ⟨0, by omega⟩ hg, fun hgr => ?_⟩
          obtain ⟨t, htne, hgt⟩ := Finset.mem_biUnion.1 hgr
          have hne0 : (⟨0, by omega⟩ : Fin m0) ≠ ⟨t.val, by omega⟩ := fun hEq =>
            (Finset.mem_erase.1 htne).1 (Fin.ext (congrArg Fin.val hEq).symm)
          exact Finset.disjoint_left.1 (hbase_disj hne0) hg hgt
        exact (hbase_val ⟨0, by omega⟩).trans (bundleVal_mono W i hbase0_sub)
      · exact hbase_val ⟨j.val, by omega⟩

/-- **Lemma `lem:reduction` (`main.tex:525-546`)**: Fix an agent `i` and `k < n`. Given `k` bundles
`A_1, ..., A_k ⊆ M` with `v_i(A_j) < (2/3) * MMS^n_i(M)` for all `j`, there exists a partition
`(B_1, ..., B_{n - k})` of `M \ ⋃ A_j` into `n - k` bundles with
`v_i(B_j) ≥ (2/3) * MMS^n_i(M)` for all `j`. -/
theorem lemma_reduction {n m k : ℕ} {W : AdditiveValuation n m ℝ} (hn : 0 < n)
    (i : Fin n) (hk : k < n) (A : Fin k → Finset (Fin m))
    (hA : ∀ j : Fin k, W.bundleVal i (A j) < (2 / 3 : ℝ) * mmsValue W hn i) :
    ∃ B : Fin (n - k) → Finset (Fin m),
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      Finset.univ.biUnion B = Finset.univ \ Finset.univ.biUnion A ∧
      ∀ j : Fin (n - k), (2 / 3 : ℝ) * mmsValue W hn i ≤ W.bundleVal i (B j) := by
  obtain ⟨P, hP⟩ := exists_isMMSPartition W hn i
  obtain ⟨hPcomp, hPmms⟩ := (isMMSPartition_iff W hn i P).1 hP
  exact exists_partition_of_lt_two_thirds_general i hk P hPcomp hPmms A hA

end ReductionLemma

section ThresholdMatching

/-- Combinatorial core of **Lemma `lem:matching_efx` (`main.tex:635-642`)** and
**Lemma `lem:matching` (`main.tex:550-556`)**: in any `n × n` bipartite relation `adj` (agents on
left, bundles on right) where every bundle has at least one neighbor, there exists a nonempty
subset `S` of bundles and an injective matching `matchAgent : S → Fin n` into agents such that
every matched pair is an edge and `N(S) = matchAgent '' S`. -/
theorem exists_nonempty_closed_matching {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Prop)
    (hcover : ∀ j : Fin n, ∃ i : Fin n, adj i j) :
    ∃ (S : Finset (Fin n)) (matchAgent : Fin n → Fin n),
      S.Nonempty ∧
      Set.InjOn matchAgent S ∧
      (∀ j ∈ S, adj (matchAgent j) j) ∧
      ∀ i : Fin n, (∃ j ∈ S, adj i j) → ∃ j ∈ S, matchAgent j = i := by
  classical
  let nbr : Fin n → Finset (Fin n) := fun j => Finset.univ.filter fun i => adj i j
  have hmem_nbr : ∀ i j : Fin n, i ∈ nbr j ↔ adj i j := fun i j => by simp [nbr]
  by_cases hHall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion nbr).card
  · obtain ⟨f, hfinj, hfnbr⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).1 hHall
    have hfsurj : Function.Surjective f := (Finite.injective_iff_bijective.1 hfinj).2
    refine ⟨Finset.univ, f, Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩, fun _ _ _ _ h => hfinj h,
      fun j _ => (hmem_nbr (f j) j).1 (hfnbr j), fun i _ => ?_⟩
    obtain ⟨j, rfl⟩ := hfsurj i
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · push Not at hHall
    let violators : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S => (S.biUnion nbr).card < S.card
    have hvne : violators.Nonempty := by
      obtain ⟨S, hS⟩ := hHall
      exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩⟩
    obtain ⟨S₀, hS₀mem, hS₀min⟩ := Finset.exists_min_image violators Finset.card hvne
    have hS₀viol : (S₀.biUnion nbr).card < S₀.card := (Finset.mem_filter.1 hS₀mem).2
    have hS₀_ge2 : 2 ≤ S₀.card := by
      by_contra hlt
      have hcases : S₀.card = 0 ∨ S₀.card = 1 := by omega
      rcases hcases with h0 | h1
      · omega
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
        obtain ⟨i, hij⟩ := hcover j
        have hi : i ∈ ({j} : Finset (Fin n)).biUnion nbr :=
          Finset.mem_biUnion.2 ⟨j, Finset.mem_singleton_self j, (hmem_nbr i j).2 hij⟩
        have hpos : 1 ≤ (({j} : Finset (Fin n)).biUnion nbr).card := Finset.card_pos.2 ⟨i, hi⟩
        simp only [Finset.card_singleton] at hS₀viol
        omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (by omega : 0 < S₀.card)
    let S₁ : Finset (Fin n) := S₀.erase j₀
    have hS₁_card : S₁.card = S₀.card - 1 := Finset.card_erase_of_mem hj₀
    have hS₁_ne : S₁.Nonempty := Finset.card_pos.1 (by omega)
    have hS₁_hall : ∀ U : Finset (Fin n), U ⊆ S₁ → U.card ≤ (U.biUnion nbr).card := by
      intro U hU
      by_contra hlt
      push Not at hlt
      have hUmem : U ∈ violators := Finset.mem_filter.2 ⟨Finset.mem_univ U, hlt⟩
      have hle : S₀.card ≤ U.card := hS₀min U hUmem
      have hUle : U.card ≤ S₁.card := Finset.card_le_card hU
      omega
    have hS₁_eq : (S₁.biUnion nbr).card = S₁.card := by
      have hle1 : S₁.card ≤ (S₁.biUnion nbr).card := hS₁_hall S₁ Finset.Subset.rfl
      have hle2 : (S₁.biUnion nbr).card ≤ (S₀.biUnion nbr).card :=
        Finset.card_le_card
          (Finset.biUnion_subset_biUnion_of_subset_left nbr (Finset.erase_subset _ _))
      omega
    let t : {j : Fin n // j ∈ S₁} → Finset (Fin n) := fun j => nbr j.1
    have ht_hall : ∀ U : Finset {j : Fin n // j ∈ S₁}, U.card ≤ (U.biUnion t).card := by
      intro U
      let U' : Finset (Fin n) := U.map ⟨Subtype.val, Subtype.val_injective⟩
      have hU'sub : U' ⊆ S₁ := fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
        exact y.2
      have hbi : U'.biUnion nbr = U.biUnion t := by
        ext i
        simp [U', t]
      simpa only [U', Finset.card_map, hbi] using hS₁_hall U' hU'sub
    obtain ⟨g, hginj, hgnbr⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 ht_hall
    let matchAgent : Fin n → Fin n := fun j => if h : j ∈ S₁ then g ⟨j, h⟩ else j
    have hinj : Set.InjOn matchAgent S₁ := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have hj₁' : j₁ ∈ S₁ := hj₁
      have hj₂' : j₂ ∈ S₁ := hj₂
      simp only [matchAgent, hj₁', hj₂', ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hginj hEq)
    have hadj : ∀ j ∈ S₁, adj (matchAgent j) j := by
      intro j hj
      simp only [matchAgent, hj, ↓reduceDIte]
      exact (hmem_nbr _ _).1 (hgnbr ⟨j, hj⟩)
    have himg_sub : S₁.image matchAgent ⊆ S₁.biUnion nbr := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_biUnion.2 ⟨j, hj, (hmem_nbr _ _).2 (hadj j hj)⟩
    have himg_eq : S₁.image matchAgent = S₁.biUnion nbr :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj, hS₁_eq])
    refine ⟨S₁, matchAgent, hS₁_ne, hinj, hadj, fun i ⟨j, hj, hij⟩ => ?_⟩
    have hi_mem : i ∈ S₁.image matchAgent := by
      rw [himg_eq]
      exact Finset.mem_biUnion.2 ⟨j, hj, (hmem_nbr i j).2 hij⟩
    exact Finset.mem_image.1 hi_mem

/-- **Lemma `lem:matching_efx` (`main.tex:635-642`)**: In the threshold-graph `T_{⟨X, t⟩}`, if
every bundle `X_j` meets some agent's threshold `t_i`, then there exists a nonempty matching
covering a subset `S` of bundles whose matched agent set equals `N(S)`. -/
theorem lemma_matching_efx {n m : ℕ} (hn : 0 < n) (W : AdditiveValuation n m ℝ)
    (X : Fin n → Finset (Fin m)) (t : Fin n → ℝ)
    (hcover : ∀ j : Fin n, ∃ i : Fin n, t i ≤ W.bundleVal i (X j)) :
    ∃ (S : Finset (Fin n)) (matchAgent : Fin n → Fin n),
      S.Nonempty ∧
      Set.InjOn matchAgent S ∧
      (∀ j ∈ S, thresholdAdj W X t (matchAgent j) j) ∧
      thresholdNeighbors W X t S = S.image matchAgent := by
  obtain ⟨S, matchAgent, hSne, hinj, hadj, hclosed⟩ :=
    exists_nonempty_closed_matching hn (thresholdAdj W X t) fun j => by
      obtain ⟨i, hi⟩ := hcover j
      exact ⟨i, (thresholdAdj_iff W X t i j).2 hi⟩
  refine ⟨S, matchAgent, hSne, hinj, hadj, ?_⟩
  ext i
  rw [mem_thresholdNeighbors_iff, Finset.mem_image]
  exact ⟨hclosed i, fun ⟨j, hj, hEq⟩ => ⟨j, hj, hEq ▸ hadj j hj⟩⟩

/-- **Lemma `lem:matching` (`main.tex:550-556`)**: If there exists an agent `i` with
`v_i(X_j) ≥ t_i` for every bundle `X_j`, then `T_{⟨X, t⟩}` has a nonempty matching whose matched
agent set equals `N(S)`. -/
theorem lemma_matching {n m : ℕ} (hn : 0 < n) (W : AdditiveValuation n m ℝ)
    (X : Fin n → Finset (Fin m)) (t : Fin n → ℝ)
    (hi : ∃ i : Fin n, ∀ j : Fin n, t i ≤ W.bundleVal i (X j)) :
    ∃ (S : Finset (Fin n)) (matchAgent : Fin n → Fin n),
      S.Nonempty ∧
      Set.InjOn matchAgent S ∧
      (∀ j ∈ S, thresholdAdj W X t (matchAgent j) j) ∧
      thresholdNeighbors W X t S = S.image matchAgent := by
  obtain ⟨i, hi⟩ := hi
  exact lemma_matching_efx hn W X t fun j => ⟨i, hi j⟩

end ThresholdMatching

section AlgorithmOne

/-- Loop invariant for Algorithm 1 (`alg:approx-mms`, `main.tex:497-514`). -/
private structure ApproxMMSState {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) where
  remAgents : Finset (Fin n)
  alloc : BundleAllocation n m
  rem_empty : ∀ i ∈ remAgents, alloc.bundle i = ∅
  alloc_mms : ∀ a : Fin n, a ∉ remAgents →
    (2 / 3 : ℝ) * mmsValue W hn a ≤ W.bundleVal a (alloc.bundle a)
  rem_lt : ∀ i ∈ remAgents, ∀ a : Fin n, a ∉ remAgents →
    W.bundleVal i (alloc.bundle a) < (2 / 3 : ℝ) * mmsValue W hn i
  complete_if_done : remAgents = ∅ → alloc.IsComplete

/-- One iteration of the while-loop of Algorithm 1 (`alg:approx-mms`, `main.tex:503-511`),
strictly decreasing `remAgents.card`. -/
private noncomputable def approxMMSStep {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : ApproxMMSState W hn) (hne : st.remAgents.Nonempty) :
    { st' : ApproxMMSState W hn // st'.remAgents.card < st.remAgents.card } := by
  classical
  let allocAgents : Finset (Fin n) := Finset.univ \ st.remAgents
  let k := allocAgents.card
  let n' := st.remAgents.card
  have hn'_pos : 0 < n' := Finset.card_pos.2 hne
  have hsum_kn : k + n' = n := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ st.remAgents)
    simpa [allocAgents, k, n', Finset.card_univ, Fintype.card_fin] using hcard
  have hk_lt : k < n := by omega
  have hnk_eq : n - k = n' := by omega
  -- Pick a remaining agent `i₀ ∈ remAgents` and partition `pool st.alloc` via `lemma_reduction`.
  let i₀ : Fin n := hne.choose
  have hi₀ : i₀ ∈ st.remAgents := hne.choose_spec
  let eAlloc : Fin k ≃ {a : Fin n // a ∈ allocAgents} := allocAgents.equivFin.symm
  let A : Fin k → Finset (Fin m) := fun j => st.alloc.bundle (eAlloc j).1
  have hA_lt : ∀ j : Fin k, W.bundleVal i₀ (A j) < (2 / 3 : ℝ) * mmsValue W hn i₀ := fun j =>
    st.rem_lt i₀ hi₀ (eAlloc j).1 (Finset.mem_sdiff.1 (eAlloc j).2).2
  have hpart := lemma_reduction hn i₀ hk_lt A hA_lt
  let B₀ : Fin (n - k) → Finset (Fin m) := hpart.choose
  have hB₀_spec := hpart.choose_spec
  let B : Fin n' → Finset (Fin m) := fun j => B₀ ⟨j.val, by omega⟩
  have hU_eq : Finset.univ.biUnion A = st.alloc.allocatedGoods := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
      BundleAllocation.mem_allocatedGoods, A]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨(eAlloc j).1, hj⟩
    · rintro ⟨a, ha⟩
      have hanot : a ∉ st.remAgents := fun hmem => by
        rw [st.rem_empty a hmem] at ha
        exact Finset.notMem_empty g ha
      let haS : a ∈ allocAgents := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, hanot⟩
      refine ⟨eAlloc.symm ⟨a, haS⟩, ?_⟩
      simpa using ha
  have hB_disj : Pairwise fun a b : Fin n' => Disjoint (B a) (B b) := fun a b hab =>
    hB₀_spec.1 fun hEq => hab (Fin.ext (by have := congrArg Fin.val hEq; simpa using this))
  have hB_union : Finset.univ.biUnion B = pool st.alloc := by
    rw [pool_eq_sdiff_allocatedGoods, ← hU_eq, ← hB₀_spec.2.1]
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B]
    exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩⟩
  have hB_i₀ : ∀ j : Fin n', (2 / 3 : ℝ) * mmsValue W hn i₀ ≤ W.bundleVal i₀ (B j) := fun j =>
    hB₀_spec.2.2 ⟨j.val, by omega⟩
  -- Build the threshold graph on `Fin n'` (remaining agents vs `B_1, ..., B_{n'}`).
  let eRem : Fin n' ≃ {a : Fin n // a ∈ st.remAgents} := st.remAgents.equivFin.symm
  let adj : Fin n' → Fin n' → Prop := fun a j =>
    (2 / 3 : ℝ) * mmsValue W hn (eRem a).1 ≤ W.bundleVal (eRem a).1 (B j)
  have hcover : ∀ j : Fin n', ∃ a : Fin n', adj a j := fun j => by
    refine ⟨eRem.symm ⟨i₀, hi₀⟩, ?_⟩
    simpa [adj] using hB_i₀ j
  have hmatch := exists_nonempty_closed_matching hn'_pos adj hcover
  let S : Finset (Fin n') := hmatch.choose
  let matchIdx : Fin n' → Fin n' := hmatch.choose_spec.choose
  have hS_spec := hmatch.choose_spec.choose_spec
  have hSne : S.Nonempty := hS_spec.1
  have hinj : Set.InjOn matchIdx S := hS_spec.2.1
  have hadj : ∀ j ∈ S, adj (matchIdx j) j := hS_spec.2.2.1
  have hclosed : ∀ a : Fin n', (∃ j ∈ S, adj a j) → ∃ j ∈ S, matchIdx j = a := hS_spec.2.2.2
  -- Allocate each matched bundle `B j` (`j ∈ S`) to agent `eRem (matchIdx j)`.
  let matchedAgents : Finset (Fin n) := S.image fun j => (eRem (matchIdx j)).1
  have hmatched_sub : matchedAgents ⊆ st.remAgents := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
    exact (eRem (matchIdx j)).2
  let newBundle : Fin n → Finset (Fin m) := fun a =>
    if h : ∃ j ∈ S, (eRem (matchIdx j)).1 = a then B h.choose else st.alloc.bundle a
  have hnew_matched : ∀ j ∈ S, newBundle (eRem (matchIdx j)).1 = B j := by
    intro j hj
    have hex : ∃ j' ∈ S, (eRem (matchIdx j')).1 = (eRem (matchIdx j)).1 := ⟨j, hj, rfl⟩
    dsimp only [newBundle]
    rw [dite_eq_left hex]
    have hch := hex.choose_spec
    have hEq : hex.choose = j :=
      hinj hch.1 hj (eRem.injective (Subtype.ext hch.2))
    rw [hEq]
  have hnew_unmatched : ∀ a : Fin n, a ∉ matchedAgents → newBundle a = st.alloc.bundle a := by
    intro a ha
    have hnot : ¬ ∃ j ∈ S, (eRem (matchIdx j)).1 = a := fun hex =>
      ha (Finset.mem_image.2 hex)
    dsimp only [newBundle]
    rw [dite_eq_right hnot]
  have hB_disj_old : ∀ j : Fin n', ∀ a : Fin n, Disjoint (B j) (st.alloc.bundle a) := by
    intro j a
    have hsub : B j ⊆ pool st.alloc := by
      rw [← hB_union]
      exact Finset.subset_biUnion_of_mem B (Finset.mem_univ j)
    exact (disjoint_pool_bundle st.alloc a).mono_left hsub
  let newAlloc : BundleAllocation n m :=
    { bundle := newBundle
      pairwiseDisjoint := fun a b hab => by
        dsimp only
        by_cases ha : a ∈ matchedAgents <;> by_cases hb : b ∈ matchedAgents
        · obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.1 hb
          rw [hnew_matched ja hja, hnew_matched jb hjb]
          exact hB_disj fun hEq => hab (by rw [hEq])
        · obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.1 ha
          rw [hnew_matched ja hja, hnew_unmatched b hb]
          exact hB_disj_old ja b
        · obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.1 hb
          rw [hnew_unmatched a ha, hnew_matched jb hjb]
          exact (hB_disj_old jb a).symm
        · rw [hnew_unmatched a ha, hnew_unmatched b hb]
          exact st.alloc.pairwiseDisjoint hab }
  let newRem : Finset (Fin n) := st.remAgents \ matchedAgents
  have hcard_lt : newRem.card < st.remAgents.card := by
    obtain ⟨j, hj⟩ := hSne
    have hmem : (eRem (matchIdx j)).1 ∈ matchedAgents := Finset.mem_image.2 ⟨j, hj, rfl⟩
    have hpos : 0 < matchedAgents.card := Finset.card_pos.2 ⟨_, hmem⟩
    have hle : matchedAgents.card ≤ st.remAgents.card := Finset.card_le_card hmatched_sub
    have hsd : newRem.card = st.remAgents.card - matchedAgents.card :=
      Finset.card_sdiff_of_subset hmatched_sub
    omega
  refine ⟨⟨newRem, newAlloc, ?_, ?_, ?_, ?_⟩, hcard_lt⟩
  · intro i hi
    obtain ⟨hiold, hinot⟩ := Finset.mem_sdiff.1 hi
    change newBundle i = ∅
    rw [hnew_unmatched i hinot, st.rem_empty i hiold]
  · intro a hanot
    by_cases ham : a ∈ matchedAgents
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ham
      change (2 / 3 : ℝ) * mmsValue W hn (eRem (matchIdx j)).1 ≤
        W.bundleVal (eRem (matchIdx j)).1 (newBundle (eRem (matchIdx j)).1)
      rw [hnew_matched j hj]
      exact hadj j hj
    · have haold : a ∉ st.remAgents := fun hmem => hanot (Finset.mem_sdiff.2 ⟨hmem, ham⟩)
      change (2 / 3 : ℝ) * mmsValue W hn a ≤ W.bundleVal a (newBundle a)
      rw [hnew_unmatched a ham]
      exact st.alloc_mms a haold
  · intro i hi a hanot
    obtain ⟨hiold, hinot⟩ := Finset.mem_sdiff.1 hi
    by_cases ham : a ∈ matchedAgents
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ham
      change W.bundleVal i (newBundle (eRem (matchIdx j)).1) < (2 / 3 : ℝ) * mmsValue W hn i
      rw [hnew_matched j hj]
      by_contra hge
      push Not at hge
      have hadj_i : adj (eRem.symm ⟨i, hiold⟩) j := by simpa [adj] using hge
      obtain ⟨j', hj', hEq⟩ := hclosed (eRem.symm ⟨i, hiold⟩) ⟨j, hj, hadj_i⟩
      have him : i ∈ matchedAgents := by
        refine Finset.mem_image.2 ⟨j', hj', ?_⟩
        simp [hEq]
      exact hinot him
    · have haold : a ∉ st.remAgents := fun hmem => hanot (Finset.mem_sdiff.2 ⟨hmem, ham⟩)
      change W.bundleVal i (newBundle a) < (2 / 3 : ℝ) * mmsValue W hn i
      rw [hnew_unmatched a ham]
      exact st.rem_lt i hiold a haold
  · intro hdone g
    have hmatch_eq : matchedAgents = st.remAgents :=
      Finset.Subset.antisymm hmatched_sub (Finset.sdiff_eq_empty_iff_subset.1 hdone)
    have hS_card : S.card = n' := by
      have hinj' : Set.InjOn (fun j => (eRem (matchIdx j)).1) S := fun a ha b hb hEq =>
        hinj ha hb (eRem.injective (Subtype.ext hEq))
      have hc := Finset.card_image_of_injOn hinj'
      change matchedAgents.card = S.card at hc
      rw [hmatch_eq] at hc
      exact hc.symm
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS_card)
    by_cases hg : g ∈ st.alloc.allocatedGoods
    · obtain ⟨a, ha⟩ := BundleAllocation.mem_allocatedGoods.1 hg
      have hanot : a ∉ st.remAgents := fun hmem => by
        rw [st.rem_empty a hmem] at ha
        exact Finset.notMem_empty g ha
      have ham : a ∉ matchedAgents := fun hmem => hanot (hmatched_sub hmem)
      exact ⟨a, by change g ∈ newBundle a; rw [hnew_unmatched a ham]; exact ha⟩
    · have hgpool : g ∈ pool st.alloc := Finset.mem_sdiff.2 ⟨Finset.mem_univ g, hg⟩
      rw [← hB_union] at hgpool
      obtain ⟨j, -, hgj⟩ := Finset.mem_biUnion.1 hgpool
      have hjS : j ∈ S := hS_univ ▸ Finset.mem_univ j
      refine ⟨(eRem (matchIdx j)).1, ?_⟩
      change g ∈ newBundle (eRem (matchIdx j)).1
      rw [hnew_matched j hjS]
      exact hgj

private noncomputable def approxMMSRun {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : ApproxMMSState W hn) : BundleAllocation n m :=
  if hne : st.remAgents.Nonempty then
    approxMMSRun (approxMMSStep st hne).1
  else
    st.alloc
termination_by st.remAgents.card
decreasing_by exact (approxMMSStep st hne).2

private theorem approxMMSRun_spec {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : ApproxMMSState W hn) :
    (approxMMSRun st).IsComplete ∧ IsApproxMMS W hn (2 / 3) (approxMMSRun st) := by
  unfold approxMMSRun
  split_ifs with hne
  · exact approxMMSRun_spec (approxMMSStep st hne).1
  · have hemp : st.remAgents = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    refine ⟨st.complete_if_done hemp, ?_⟩
    rw [isApproxMMS_iff]
    intro i
    exact st.alloc_mms i (hemp ▸ Finset.notMem_empty i)
termination_by st.remAgents.card
decreasing_by exact (approxMMSStep st hne).2

/-- **Algorithm 1 (`alg:approx-mms`, `main.tex:497-514`)**: iteratively partitions remaining goods
and matches agents in the threshold graph to construct a complete `2/3`-`MMS` allocation. -/
noncomputable def approxMMS {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  approxMMSRun (W := W) (hn := hn)
    { remAgents := Finset.univ
      alloc := BundleAllocation.empty
      rem_empty := fun _ _ => rfl
      alloc_mms := fun a h => absurd (Finset.mem_univ a) h
      rem_lt := fun _ _ a h => absurd (Finset.mem_univ a) h
      complete_if_done := fun h => absurd h (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).ne_empty }

/-- **Theorem `thm:2-3-mms` (`main.tex:519-521`, `558-568`, Amanatidis et al. 2017)**: For any
fair division instance with additive valuations, Algorithm 1 (`approxMMS`) returns a complete
`2/3`-`MMS` allocation. -/
theorem approxMMS_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    (approxMMS W hn).IsComplete ∧ IsApproxMMS W hn (2 / 3) (approxMMS W hn) :=
  approxMMSRun_spec (W := W) (hn := hn) _

end AlgorithmOne

end Papers.arxiv_2409_01963
