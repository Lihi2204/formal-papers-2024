module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.TwoRowBallotBridge
public import Papers.arxiv_2410_04860.ExpectedColumns
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Set-Valued $q$-Catalan, $q$-Narayana Polynomials, and $q$-Expected Columns

This module formalizes Section 8.1 (`\label{qCatSect}`, lines 927–973) and Section 8.2 (eq. (983),
lines 981–984) of `arXiv:2410.04860`:
1. `Papers.arxiv_2410_04860.qCatalanPoly` ($\widetilde{\mathrm{Cat}}_n(q)$) and
   `Papers.arxiv_2410_04860.qNarayanaPoly` ($\widetilde{N}_{n, m}(q)$), together with structural
   identities `qCatalanPoly_zero`, `qNarayanaPoly_zero_right`, `qNarayanaPoly_eq_zero_of_gt`,
   `sum_qNarayanaPoly_Icc_eq_qCatalanPoly`, `eval_one_qCatalanPoly`, and
   `eval_one_qNarayanaPoly`.
2. Ballot-word and threshold coefficient computation (`fastQCatCoeff`, `fastQNarCoeff`,
   `qCatalanPoly_coeff_eq`, `qNarayanaPoly_coeff_eq`) and degree bound
   `comaj_twoRowRect_le_choose_two`.
3. Exact polynomial evaluations for Figure 6 ($n = 1..5$) and Figure 7 ($1 \le m \le n \le 4$),
   together with their $q = 1$ Catalan and Narayana specializations.
4. Section 8.2 $q$-expected columns `qExpectedColumnsNum`, `qExpectedColumns`, and the $q = 1$
   specialization `qExpectedColumns_eval_one` matching `expectedColumns (n + 1)`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`,
Section 8.1, lines 927–973, and Section 8.2, lines 975–984).

## Formalization Notes

None. (Note: Figure 6 lists the $5$ polynomials for $1 \le n \le 5$, while Figure 7 tabulates
$\widetilde{N}_{n, m}(q)$ for $1 \le m \le n \le 4$ matching the index convention of eq. (931).)
-/

public section

namespace Papers.arxiv_2410_04860

open Polynomial Order TauCeti

/-! ### Set-valued $q$-Catalan and $q$-Narayana polynomials (Section 8.1) -/

/-- The set-valued $q$-Catalan polynomial $\widetilde{\mathrm{Cat}}_n(q) =
\sum_{2b + k = n + 1} \sum_{S \in \mathrm{SYT}^{+k}(2 \times b)} q^{\mathrm{comaj}^{+k}(S)}$
(Section 8.1). -/
noncomputable def qCatalanPoly (n : ℕ) : Polynomial ℕ :=
  ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
    ∑ S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b), X ^ SetValuedSYT.comaj S

/-- Definitional characterization of `qCatalanPoly`. -/
theorem qCatalanPoly_def (n : ℕ) :
    qCatalanPoly n =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        ∑ S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b), X ^ SetValuedSYT.comaj S :=
  (rfl)

/-- The set-valued $q$-Narayana polynomial $\widetilde{N}_{n, m}(q) =
\sum_{2b + k = n + 1} \sum_{S \in \mathrm{SYT}^{+k}(2 \times b),\, \text{top row size } = m}
q^{\mathrm{comaj}^{+k}(S)}$ (Section 8.1). -/
noncomputable def qNarayanaPoly (n m : ℕ) : Polynomial ℕ :=
  ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
    ∑ S ∈ Finset.univ.filter
        (fun S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b) ↦ topRowEntryCount S = m),
      X ^ SetValuedSYT.comaj S

/-- Definitional characterization of `qNarayanaPoly`. -/
theorem qNarayanaPoly_def (n m : ℕ) :
    qNarayanaPoly n m =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        ∑ S ∈ Finset.univ.filter
            (fun S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b) ↦ topRowEntryCount S = m),
          X ^ SetValuedSYT.comaj S :=
  (rfl)

@[simp]
theorem qCatalanPoly_zero : qCatalanPoly 0 = 0 := by
  rw [qCatalanPoly_def, show Finset.range ((0 + 1) / 2 + 1) = {0} from rfl, Finset.sum_singleton]
  have : IsEmpty (SetValuedSYT (twoRowRect 0) 1) :=
    SetValuedSYT.isEmpty_twoRowRect_zero Nat.one_pos
  simp

@[simp]
theorem qNarayanaPoly_zero_right (n : ℕ) : qNarayanaPoly n 0 = 0 := by
  rw [qNarayanaPoly_def]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun S hS ↦ False.elim ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · exact (SetValuedSYT.isEmpty_twoRowRect_zero (Nat.succ_pos n)).false S
  · have h := (topRowEntryCount_bounds S).1
    have h0 := (Finset.mem_filter.mp hS).2
    omega

theorem qNarayanaPoly_eq_zero_of_gt {n m : ℕ} (hm : n < m) : qNarayanaPoly n m = 0 := by
  rw [qNarayanaPoly_def]
  refine Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun S hS ↦ False.elim ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · exact (SetValuedSYT.isEmpty_twoRowRect_zero (Nat.succ_pos n)).false S
  · have hb_le : 2 * b ≤ n + 1 := by have := Finset.mem_range.mp hb; omega
    have htop := (topRowEntryCount_bounds S).2
    have heq := (Finset.mem_filter.mp hS).2
    omega

/-- Summing $\widetilde{N}_{n, m}(q)$ over $1 \le m \le n$ recovers
$\widetilde{\mathrm{Cat}}_n(q)$. -/
theorem sum_qNarayanaPoly_Icc_eq_qCatalanPoly (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, qNarayanaPoly n m) = qCatalanPoly n := by
  rw [qCatalanPoly_def]
  simp_rw [qNarayanaPoly_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · have : IsEmpty (SetValuedSYT (twoRowRect 0) (n + 1 - 2 * 0)) :=
      SetValuedSYT.isEmpty_twoRowRect_zero (Nat.succ_pos n)
    simp
  · have hb_le : 2 * b ≤ n + 1 := by have := Finset.mem_range.mp hb; omega
    have hbi : (Finset.Icc 1 n).biUnion
        (fun m ↦ Finset.univ.filter
          (fun S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b) ↦ topRowEntryCount S = m)) =
        Finset.univ := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      have ⟨h1, h2⟩ := topRowEntryCount_bounds S
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨topRowEntryCount S, ⟨by omega, by omega⟩, rfl⟩⟩
    rw [← Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)), hbi]

/-- Specializing $\widetilde{\mathrm{Cat}}_n(q)$ at $q = 1$ counts set-valued tableaux
$\bigsqcup_{2b + k = n + 1} \mathrm{SYT}^{+k}(2 \times b)$. -/
theorem eval_one_qCatalanPoly (n : ℕ) :
    (qCatalanPoly n).eval 1 =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        Fintype.card (SetValuedSYT (twoRowRect b) (n + 1 - 2 * b)) := by
  rw [qCatalanPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_sum]; simp

/-- Specializing $\widetilde{N}_{n, m}(q)$ at $q = 1$ counts set-valued tableaux in
$\bigsqcup_{2b + k = n + 1} \mathrm{SYT}^{+k}(2 \times b)$ with $m$ entries in the top row. -/
theorem eval_one_qNarayanaPoly (n m : ℕ) :
    (qNarayanaPoly n m).eval 1 =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        (Finset.univ.filter (fun S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b) ↦
          topRowEntryCount S = m)).card := by
  rw [qNarayanaPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_sum]; simp

/-! ### Computable coefficients and polynomial evaluation via ballot words -/

/-- Computable coefficient of $q^d$ in $\widetilde{\mathrm{Cat}}_n(q)$. -/
def fastQCatCoeff (n d : ℕ) : ℕ :=
  ((List.range' 1 ((n + 1) / 2)).map fun b ↦
    let k := n + 1 - 2 * b
    ((ballotGen 0 b b).map fun w ↦
      ((threshLists 1 (2 * b) k).map fun t ↦
        if listComaj b w t = d then listChoiceCount w t else 0).sum).sum).sum

/-- Definitional characterization of `fastQCatCoeff`. -/
theorem fastQCatCoeff_def (n d : ℕ) :
    fastQCatCoeff n d =
      ((List.range' 1 ((n + 1) / 2)).map fun b ↦
        let k := n + 1 - 2 * b
        ((ballotGen 0 b b).map fun w ↦
          ((threshLists 1 (2 * b) k).map fun t ↦
            if listComaj b w t = d then listChoiceCount w t else 0).sum).sum).sum :=
  (rfl)

/-- Computable coefficient of $q^d$ in $\widetilde{N}_{n, m}(q)$. -/
def fastQNarCoeff (n m d : ℕ) : ℕ :=
  ((List.range' 1 ((n + 1) / 2)).map fun b ↦
    if b ≤ m ∧ m ≤ n + 1 - b then
      let k := n + 1 - 2 * b
      ((ballotGen 0 b b).map fun w ↦
        ((threshLists 1 (2 * b) k).map fun t ↦
          if listComaj b w t = d then listSubsetChoice w t (m - b) else 0).sum).sum
    else 0).sum

/-- Definitional characterization of `fastQNarCoeff`. -/
theorem fastQNarCoeff_def (n m d : ℕ) :
    fastQNarCoeff n m d =
      ((List.range' 1 ((n + 1) / 2)).map fun b ↦
        if b ≤ m ∧ m ≤ n + 1 - b then
          let k := n + 1 - 2 * b
          ((ballotGen 0 b b).map fun w ↦
            ((threshLists 1 (2 * b) k).map fun t ↦
              if listComaj b w t = d then listSubsetChoice w t (m - b) else 0).sum).sum
        else 0).sum :=
  (rfl)

lemma sum_filter_setValuedSYT_twoRowRect (b k d : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ S ∈ Finset.univ.filter (fun S : SetValuedSYT (twoRowRect b) k ↦ P (topRowEntryCount S)),
      if SetValuedSYT.comaj S = d then 1 else 0) =
    ((ballotGen 0 b b).map fun w ↦
      ((threshLists 1 (2 * b) k).map fun t ↦
        if listComaj b w t = d then
          ∑ r : Fin k → Bool,
            (if P (b + (Finset.univ.filter fun i : Fin k ↦ r i = false).card) then 1 else 0) *
              ∏ i : Fin k,
                if r i = false
                then (if listPrefCount w true (t.getD i.val 0) <
                    listPrefCount w false (t.getD i.val 0) then 1 else 0)
                else (if 0 < listPrefCount w true (t.getD i.val 0) then 1 else 0)
        else 0).sum).sum := by
  let eS := (SetValuedSYT.tripleEquiv (twoRowRect b) k).trans (twoRowRectTripleEquivWTR b k)
  rw [Finset.sum_filter]
  have h1 :
      (∑ S : SetValuedSYT (twoRowRect b) k,
        if P (topRowEntryCount S) then (if SetValuedSYT.comaj S = d then 1 else 0) else 0) =
      ∑ p : ValidWTR b k,
        if P (b + (Finset.univ.filter fun i : Fin k ↦ p.1.2 i = false).card) then
          (if listComaj b p.1.1.1.1 p.1.1.2.1 = d then 1 else 0)
        else 0 := by
    refine Fintype.sum_equiv eS _ _ fun S ↦ ?_
    have htop := topRowEntryCount_twoRowRect S
    have hcom := comaj_twoRowRect_eq_listComaj S
    dsimp only [eS, Equiv.trans_apply] at htop hcom ⊢
    rw [htop, hcom]
    congr
  let P_wtr : ({w : List Bool // w ∈ ballotGen 0 b b} ×
      {t : List ℕ // t ∈ threshLists 1 (2 * b) k}) × (Fin k → Bool) → Prop :=
    fun q ↦ ∀ i : Fin k,
      if q.2 i = false
      then listPrefCount q.1.1.1 true (q.1.2.1.getD i.val 0) <
        listPrefCount q.1.1.1 false (q.1.2.1.getD i.val 0)
      else 0 < listPrefCount q.1.1.1 true (q.1.2.1.getD i.val 0)
  let f_wtr : ({w : List Bool // w ∈ ballotGen 0 b b} ×
      {t : List ℕ // t ∈ threshLists 1 (2 * b) k}) × (Fin k → Bool) → ℕ :=
    fun q ↦ if P (b + (Finset.univ.filter fun i : Fin k ↦ q.2 i = false).card) then
      (if listComaj b q.1.1.1 q.1.2.1 = d then 1 else 0) else 0
  have h2 : (∑ p : ValidWTR b k, f_wtr p.1) = ∑ q, if P_wtr q then f_wtr q else 0 := by
    classical exact sum_subtype_eq_sum_ite P_wtr f_wtr
  change _ = ∑ p : ValidWTR b k, f_wtr p.1 at h1
  rw [h1, h2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsub : ∀ (w : {w : List Bool // w ∈ ballotGen 0 b b})
      (t : {t : List ℕ // t ∈ threshLists 1 (2 * b) k}),
      (∑ r : Fin k → Bool,
        if P_wtr ((w, t), r) then f_wtr ((w, t), r) else 0) =
      if listComaj b w.1 t.1 = d then
        ∑ r : Fin k → Bool,
          (if P (b + (Finset.univ.filter fun i : Fin k ↦ r i = false).card) then 1 else 0) *
            ∏ i : Fin k,
              if r i = false
              then (if listPrefCount w.1 true (t.1.getD i.val 0) <
                  listPrefCount w.1 false (t.1.getD i.val 0) then 1 else 0)
              else (if 0 < listPrefCount w.1 true (t.1.getD i.val 0) then 1 else 0)
      else 0 := fun w t ↦ by
    dsimp only [P_wtr, f_wtr]
    by_cases hcom : listComaj b w.1 t.1 = d
    · simp_rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcom h']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hP : P (b + (Finset.univ.filter fun i : Fin k ↦ r i = false).card)
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hP h', one_mul, boolChoiceIte_eq_prod]
      · simp [ite_eq_right_iff.mpr fun h' ↦ absurd h' hP]
    · simp_rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hcom]; simp
  simp_rw [hsub]
  rw [sum_subtype_list_nodup (nodup_ballotGen 0 b b) (fun w : List Bool ↦
    ∑ t : {t : List ℕ // t ∈ threshLists 1 (2 * b) k},
      if listComaj b w t.1 = d then
        ∑ r : Fin k → Bool,
          (if P (b + (Finset.univ.filter fun i : Fin k ↦ r i = false).card) then 1 else 0) *
            ∏ i : Fin k,
              if r i = false
              then (if listPrefCount w true (t.1.getD i.val 0) <
                  listPrefCount w false (t.1.getD i.val 0) then 1 else 0)
              else (if 0 < listPrefCount w true (t.1.getD i.val 0) then 1 else 0)
      else 0)]
  congr 1; refine List.map_congr_left fun w _ ↦ ?_
  exact sum_subtype_list_nodup (nodup_threshLists 1 (2 * b) k) (fun t : List ℕ ↦
    if listComaj b w t = d then
      ∑ r : Fin k → Bool,
        (if P (b + (Finset.univ.filter fun i : Fin k ↦ r i = false).card) then 1 else 0) *
          ∏ i : Fin k,
            if r i = false
            then (if listPrefCount w true (t.getD i.val 0) <
                listPrefCount w false (t.getD i.val 0) then 1 else 0)
            else (if 0 < listPrefCount w true (t.getD i.val 0) then 1 else 0)
    else 0)

private lemma sum_coeff_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (d : ℕ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [ha]

private lemma range_split_Icc (n : ℕ) :
    Finset.range ((n + 1) / 2 + 1) = insert 0 (Finset.Icc 1 ((n + 1) / 2)) := by
  ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma Icc_eq_toFinset_range' (m : ℕ) :
    (Finset.Icc 1 m : Finset ℕ) = (List.range' 1 m).toFinset := by
  ext x; simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_range', one_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨i, _, heq⟩ ↦ ⟨by omega, by omega⟩⟩

lemma qNarayanaPoly_coeff_eq (n m d : ℕ) :
    (qNarayanaPoly n m).coeff d = fastQNarCoeff n m d := by
  rw [qNarayanaPoly_def, fastQNarCoeff_def, sum_coeff_eq, range_split_Icc,
    Finset.sum_insert (by simp)]
  have h0 : IsEmpty (SetValuedSYT (twoRowRect 0) (n + 1 - 2 * 0)) :=
    SetValuedSYT.isEmpty_twoRowRect_zero (Nat.succ_pos n)
  rw [Finset.filter_eq_empty_iff.mpr (fun S _ ↦ False.elim (h0.false S)), Finset.sum_empty,
    Polynomial.coeff_zero, zero_add, Icc_eq_toFinset_range',
    sum_toFinset_of_nodup List.nodup_range']
  congr 1; refine List.map_congr_left fun b hb ↦ ?_
  have hb_le : 2 * b ≤ n + 1 := by obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hb; omega
  rw [sum_coeff_eq]
  simp_rw [Polynomial.coeff_X_pow, show ∀ x : ℕ, (if d = x then (1 : ℕ) else 0) =
    if x = d then 1 else 0 from fun x ↦ by congr 1; apply propext eq_comm]
  by_cases hbm : b ≤ m ∧ m ≤ n + 1 - b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbm h),
      sum_filter_setValuedSYT_twoRowRect b (n + 1 - 2 * b) d (fun x ↦ x = m)]
    congr 1; refine List.map_congr_left fun w _ ↦ ?_
    congr 1; refine List.map_congr_left fun t ht ↦ ?_
    by_cases hcom : listComaj b w t = d
    · simp only [hcom, ↓reduceIte]
      have htlen := ((mem_threshLists_iff 1 (2 * b) (n + 1 - 2 * b) t).mp ht).1
      rw [listSubsetChoice_def, subsetChoiceList_eq t htlen]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heq : (b + (Finset.univ.filter fun i : Fin (n + 1 - 2 * b) ↦ r i = false).card = m) ↔
          (Finset.univ.filter fun i : Fin (n + 1 - 2 * b) ↦ r i = false).card = m - b := by omega
      simp [heq]
    · simp only [hcom, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbm)]
    refine Finset.sum_eq_zero fun S hS ↦ False.elim ?_
    have hbounds := topRowEntryCount_bounds S; have heq := (Finset.mem_filter.mp hS).2; omega

lemma qCatalanPoly_coeff_eq (n d : ℕ) :
    (qCatalanPoly n).coeff d = fastQCatCoeff n d := by
  rw [qCatalanPoly_def, fastQCatCoeff_def, sum_coeff_eq, range_split_Icc,
    Finset.sum_insert (by simp)]
  have h0 : IsEmpty (SetValuedSYT (twoRowRect 0) (n + 1 - 2 * 0)) :=
    SetValuedSYT.isEmpty_twoRowRect_zero (Nat.succ_pos n)
  rw [Fintype.sum_empty, Polynomial.coeff_zero, zero_add, Icc_eq_toFinset_range',
    sum_toFinset_of_nodup List.nodup_range']
  congr 1; refine List.map_congr_left fun b _ ↦ ?_
  rw [sum_coeff_eq]
  simp_rw [Polynomial.coeff_X_pow, show ∀ x : ℕ, (if d = x then (1 : ℕ) else 0) =
    if x = d then 1 else 0 from fun x ↦ by congr 1; apply propext eq_comm]
  have hfilt := sum_filter_setValuedSYT_twoRowRect b (n + 1 - 2 * b) d (fun _ ↦ True)
  simp only [Finset.filter_true, ↓reduceIte, one_mul] at hfilt; rw [hfilt]
  congr 1; refine List.map_congr_left fun w _ ↦ ?_
  congr 1; refine List.map_congr_left fun t ht ↦ ?_
  by_cases hcom : listComaj b w t = d
  · simp only [hcom, ↓reduceIte]
    have htlen := ((mem_threshLists_iff 1 (2 * b) (n + 1 - 2 * b) t).mp ht).1
    rw [listChoiceCount_def, ← sum_prod_bool_list t htlen]
  · simp only [hcom, ↓reduceIte]

/-! ### Degree bound and exact values in Figures 6 and 7 (Section 8.1) -/

lemma sum_fin_sub_val (m : ℕ) : (∑ j : Fin m, (m - 1 - j.val)) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hsub : ∀ x : Fin m, m + 1 - 1 - (x.val + 1) = m - 1 - x.val := fun x ↦ by omega
    have h0 : m + 1 - 1 - 0 = m := by omega
    simp only [Fin.val_zero, Fin.val_succ, hsub, h0]
    rw [ih, show 2 = 1 + 1 from rfl, Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

lemma comaj_twoRowRect_le_choose_two {b k : ℕ} (S : SetValuedSYT (twoRowRect b) k) :
    SetValuedSYT.comaj S ≤ (2 * b + k).choose 2 := by
  rw [SetValuedSYT.comaj_def, SetValuedLinearExtension.comaj_def, ← SetValuedSYT.descentSet_def]
  have hcard : Fintype.card ↥(twoRowRect b).cells + k = 2 * b + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRowRect]
  have hsub :
      (∑ j ∈ SetValuedSYT.descentSet S, (Fintype.card ↥(twoRowRect b).cells + k - 1 - j.val)) ≤
      ∑ j : Fin (Fintype.card ↥(twoRowRect b).cells + k),
        (Fintype.card ↥(twoRowRect b).cells + k - 1 - j.val) := by
    rw [← Finset.sdiff_union_of_subset (Finset.subset_univ _),
      Finset.sum_union Finset.sdiff_disjoint]
    exact Nat.le_add_left _ _
  refine hsub.trans_eq ?_; rw [sum_fin_sub_val, hcard]

private lemma coeff_X_pow_comaj_eq_zero {n b d : ℕ} (hb : b ∈ Finset.range ((n + 1) / 2 + 1))
    (hd : (n + 1).choose 2 < d) (S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b)) :
    ((X ^ SetValuedSYT.comaj S : Polynomial ℕ)).coeff d = 0 := by
  have hb_le : 2 * b ≤ n + 1 := by have := Finset.mem_range.mp hb; omega
  have hsum : 2 * b + (n + 1 - 2 * b) = n + 1 := by omega
  have hle := (comaj_twoRowRect_le_choose_two S).trans_eq (congrArg (·.choose 2) hsum)
  rw [Polynomial.coeff_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma qCatalanPoly_coeff_eq_zero_of_gt {n d : ℕ} (hd : (n + 1).choose 2 < d) :
    (qCatalanPoly n).coeff d = 0 := by
  rw [qCatalanPoly_def, sum_coeff_eq]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [sum_coeff_eq]; exact Finset.sum_eq_zero fun S _ ↦ coeff_X_pow_comaj_eq_zero hb hd S

private lemma qNarayanaPoly_coeff_eq_zero_of_gt {n m d : ℕ} (hd : (n + 1).choose 2 < d) :
    (qNarayanaPoly n m).coeff d = 0 := by
  rw [qNarayanaPoly_def, sum_coeff_eq]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [sum_coeff_eq]; exact Finset.sum_eq_zero fun S _ ↦ coeff_X_pow_comaj_eq_zero hb hd S

private noncomputable def polyOfCoeffs : List ℕ → Polynomial ℕ
  | [] => 0
  | a :: as => C a + X * polyOfCoeffs as

private lemma coeff_polyOfCoeffs (c : List ℕ) (d : ℕ) :
    (polyOfCoeffs c).coeff d = c.getD d 0 := by
  induction c generalizing d with
  | nil => simp [polyOfCoeffs]
  | cons a as ih =>
    cases d with
    | zero => simp [polyOfCoeffs]
    | succ d => simp only [polyOfCoeffs, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]; rfl

private lemma qCatalanPoly_eq_polyOfCoeffs {n : ℕ} {c : List ℕ}
    (hlen : c.length ≤ (n + 1).choose 2 + 1)
    (hcoeff : ∀ d : Fin ((n + 1).choose 2 + 1), fastQCatCoeff n d.val = c.getD d.val 0) :
    qCatalanPoly n = polyOfCoeffs c := by
  ext d; rw [coeff_polyOfCoeffs]
  by_cases hd : d ≤ (n + 1).choose 2
  · rw [qCatalanPoly_coeff_eq]; exact hcoeff ⟨d, Nat.lt_succ_of_le hd⟩
  · rw [qCatalanPoly_coeff_eq_zero_of_gt (Nat.lt_of_not_ge hd),
      List.getD_eq_default _ _ (by omega)]

private lemma qNarayanaPoly_eq_polyOfCoeffs {n m : ℕ} {c : List ℕ}
    (hlen : c.length ≤ (n + 1).choose 2 + 1)
    (hcoeff : ∀ d : Fin ((n + 1).choose 2 + 1), fastQNarCoeff n m d.val = c.getD d.val 0) :
    qNarayanaPoly n m = polyOfCoeffs c := by
  ext d; rw [coeff_polyOfCoeffs]
  by_cases hd : d ≤ (n + 1).choose 2
  · rw [qNarayanaPoly_coeff_eq]; exact hcoeff ⟨d, Nat.lt_succ_of_le hd⟩
  · rw [qNarayanaPoly_coeff_eq_zero_of_gt (Nat.lt_of_not_ge hd),
      List.getD_eq_default _ _ (by omega)]

/-- Exact value $\widetilde{\mathrm{Cat}}_1(q) = 1$ (Figure 6). -/
theorem qCatalanPoly_one : qCatalanPoly 1 = 1 := by
  rw [qCatalanPoly_eq_polyOfCoeffs (c := [1]) (by decide) (by decide)]; simp [polyOfCoeffs]

/-- Exact value $\widetilde{\mathrm{Cat}}_2(q) = q + 1$ (Figure 6). -/
theorem qCatalanPoly_two : qCatalanPoly 2 = X + 1 := by
  rw [qCatalanPoly_eq_polyOfCoeffs (c := [1, 1]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{\mathrm{Cat}}_3(q) = q^3 + 2q^2 + q + 1$ (Figure 6). -/
theorem qCatalanPoly_three : qCatalanPoly 3 = X ^ 3 + 2 * X ^ 2 + X + 1 := by
  rw [qCatalanPoly_eq_polyOfCoeffs (c := [1, 1, 2, 1]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{\mathrm{Cat}}_4(q) = q^6 + 2q^5 + 3q^4 + 3q^3 + 2q^2 + 2q + 1$
(Figure 6). -/
theorem qCatalanPoly_four :
    qCatalanPoly 4 = X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1 := by
  rw [qCatalanPoly_eq_polyOfCoeffs (c := [1, 2, 2, 3, 3, 2, 1]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{\mathrm{Cat}}_5(q) = q^{10} + 2q^9 + 3q^8 + 7q^7 + 6q^6 + 5q^5 +
6q^4 + 7q^3 + 3q^2 + q + 1$ (Figure 6). -/
theorem qCatalanPoly_five :
    qCatalanPoly 5 = X ^ 10 + 2 * X ^ 9 + 3 * X ^ 8 + 7 * X ^ 7 + 6 * X ^ 6 + 5 * X ^ 5 +
      6 * X ^ 4 + 7 * X ^ 3 + 3 * X ^ 2 + X + 1 := by
  rw [qCatalanPoly_eq_polyOfCoeffs (c := [1, 1, 3, 7, 6, 5, 6, 7, 3, 2, 1])
    (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Specializations $\widetilde{\mathrm{Cat}}_n(1) = C_n$ for $n = 1, 2, 3, 4, 5$. -/
theorem eval_one_qCatalanPoly_small :
    (qCatalanPoly 1).eval 1 = 1 ∧ (qCatalanPoly 2).eval 1 = 2 ∧
      (qCatalanPoly 3).eval 1 = 5 ∧ (qCatalanPoly 4).eval 1 = 14 ∧
      (qCatalanPoly 5).eval 1 = 42 := by
  simp [qCatalanPoly_one, qCatalanPoly_two, qCatalanPoly_three, qCatalanPoly_four,
    qCatalanPoly_five]

/-- Exact value $\widetilde{N}_{1, 1}(q) = 1$ (Figure 7). -/
theorem qNarayanaPoly_one_one : qNarayanaPoly 1 1 = 1 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [1]) (by decide) (by decide)]; simp [polyOfCoeffs]

/-- Exact value $\widetilde{N}_{2, 1}(q) = 1$ (Figure 7). -/
theorem qNarayanaPoly_two_one : qNarayanaPoly 2 1 = 1 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [1]) (by decide) (by decide)]; simp [polyOfCoeffs]

/-- Exact value $\widetilde{N}_{2, 2}(q) = q$ (Figure 7). -/
theorem qNarayanaPoly_two_two : qNarayanaPoly 2 2 = X := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [0, 1]) (by decide) (by decide)]; simp [polyOfCoeffs]

/-- Exact value $\widetilde{N}_{3, 1}(q) = q$ (Figure 7). -/
theorem qNarayanaPoly_three_one : qNarayanaPoly 3 1 = X := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [0, 1]) (by decide) (by decide)]; simp [polyOfCoeffs]

/-- Exact value $\widetilde{N}_{3, 2}(q) = 2q^2 + 1$ (Figure 7). -/
theorem qNarayanaPoly_three_two : qNarayanaPoly 3 2 = 2 * X ^ 2 + 1 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [1, 0, 2]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{N}_{3, 3}(q) = q^3$ (Figure 7). -/
theorem qNarayanaPoly_three_three : qNarayanaPoly 3 3 = X ^ 3 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [0, 0, 0, 1]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{N}_{4, 1}(q) = q^3$ (Figure 7). -/
theorem qNarayanaPoly_four_one : qNarayanaPoly 4 1 = X ^ 3 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [0, 0, 0, 1]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{N}_{4, 2}(q) = 2q^4 + q^3 + q^2 + q + 1$ (Figure 7). -/
theorem qNarayanaPoly_four_two : qNarayanaPoly 4 2 = 2 * X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [1, 1, 1, 1, 2]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{N}_{4, 3}(q) = 2q^5 + q^4 + q^3 + q^2 + q$ (Figure 7). -/
theorem qNarayanaPoly_four_three : qNarayanaPoly 4 3 = 2 * X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [0, 1, 1, 1, 1, 2]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Exact value $\widetilde{N}_{4, 4}(q) = q^6$ (Figure 7). -/
theorem qNarayanaPoly_four_four : qNarayanaPoly 4 4 = X ^ 6 := by
  rw [qNarayanaPoly_eq_polyOfCoeffs (c := [0, 0, 0, 0, 0, 0, 1]) (by decide) (by decide)]
  simp [polyOfCoeffs]; ring

/-- Specializations $\widetilde{N}_{n, m}(1) = \frac{1}{n}\binom{n}{m}\binom{n}{m-1}$ for
$1 \le m \le n \le 4$. -/
theorem eval_one_qNarayanaPoly_small :
    (qNarayanaPoly 1 1).eval 1 = 1 ∧ (qNarayanaPoly 2 1).eval 1 = 1 ∧
      (qNarayanaPoly 2 2).eval 1 = 1 ∧ (qNarayanaPoly 3 1).eval 1 = 1 ∧
      (qNarayanaPoly 3 2).eval 1 = 3 ∧ (qNarayanaPoly 3 3).eval 1 = 1 ∧
      (qNarayanaPoly 4 1).eval 1 = 1 ∧ (qNarayanaPoly 4 2).eval 1 = 6 ∧
      (qNarayanaPoly 4 3).eval 1 = 6 ∧ (qNarayanaPoly 4 4).eval 1 = 1 := by
  simp [qNarayanaPoly_one_one, qNarayanaPoly_two_one, qNarayanaPoly_two_two,
    qNarayanaPoly_three_one, qNarayanaPoly_three_two, qNarayanaPoly_three_three,
    qNarayanaPoly_four_one, qNarayanaPoly_four_two, qNarayanaPoly_four_three,
    qNarayanaPoly_four_four]

/-! ### Section 8.2: $q$-Expected Number of Columns -/

/-- Numerator polynomial $\sum_{2b + k = n + 1} b \cdot \sum_{S \in \mathrm{SYT}^{+k}(2 \times b)}
q^{\mathrm{comaj}^{+k}(S)}$ of $\mathbb{E}_q(\text{\# columns of } S)$ (Section 8.2). -/
noncomputable def qExpectedColumnsNum (n : ℕ) : Polynomial ℕ :=
  ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
    C b * ∑ S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b), X ^ SetValuedSYT.comaj S

/-- Definitional characterization of `qExpectedColumnsNum`. -/
theorem qExpectedColumnsNum_def (n : ℕ) :
    qExpectedColumnsNum n =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        C b * ∑ S : SetValuedSYT (twoRowRect b) (n + 1 - 2 * b), X ^ SetValuedSYT.comaj S :=
  (rfl)

/-- The $q$-analog $\mathbb{E}_q(\text{\# columns of } S) =
\frac{\sum_{2b + k = n + 1} b \sum_{S} q^{\mathrm{comaj}^{+k}(S)}}{\widetilde{\mathrm{Cat}}_n(q)}$
for two-row rectangular set-valued tableaux of total size $n + 1$ (Section 8.2). -/
noncomputable def qExpectedColumns (n : ℕ) (q : ℚ) : ℚ :=
  ((qExpectedColumnsNum n).map (Nat.castRingHom ℚ)).eval q /
    ((qCatalanPoly n).map (Nat.castRingHom ℚ)).eval q

/-- Definitional characterization of `qExpectedColumns`. -/
theorem qExpectedColumns_def (n : ℕ) (q : ℚ) :
    qExpectedColumns n q =
      ((qExpectedColumnsNum n).map (Nat.castRingHom ℚ)).eval q /
        ((qCatalanPoly n).map (Nat.castRingHom ℚ)).eval q :=
  (rfl)

/-- Specializing `qExpectedColumnsNum n` at $q = 1$ sums column counts weighted by tableaux. -/
theorem eval_one_qExpectedColumnsNum (n : ℕ) :
    (qExpectedColumnsNum n).eval 1 =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        b * Fintype.card (SetValuedSYT (twoRowRect b) (n + 1 - 2 * b)) := by
  rw [qExpectedColumnsNum_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
    map_sum]
  simp

/-- Specializing $\widetilde{\mathrm{Cat}}_n(q)$ at $q = 1$ yields the Catalan number $C_n$
for $1 \le n$. -/
theorem eval_one_qCatalanPoly_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    (qCatalanPoly n).eval 1 = catalan n := by
  have hcat := card_sigma_twoRowRect_eq_catalan (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hcat
  have hsum :
      (∑ p : TwoRowRectUnrestrictedIndex (n + 1),
        Fintype.card (SetValuedSYT (twoRowRect p.b) p.k)) =
      ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
        Fintype.card (SetValuedSYT (twoRowRect b) (n + 1 - 2 * b)) := by
    refine Finset.sum_bij (fun p _ ↦ p.b)
      (fun p _ ↦ Finset.mem_range.mpr (by have := p.two_mul_add; omega))
      (fun p _ q _ h ↦ TwoRowRectUnrestrictedIndex.ext h
        (by have := p.two_mul_add; have := q.two_mul_add; omega))
      (fun b hb ↦ ⟨⟨b, n + 1 - 2 * b, by have := Finset.mem_range.mp hb; omega⟩,
        Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by
        have hp : p.k = n + 1 - 2 * p.b := by have := p.two_mul_add; omega
        rw [hp])
  rw [eval_one_qCatalanPoly, ← hsum, ← Fintype.card_sigma]
  convert hcat

/-- Specializing `qExpectedColumns n q` at $q = 1$ recovers the uniform expected number of
columns `expectedColumns (n + 1)` over `TwoRowRectFixedTotal (n + 1)` (Section 8.2). -/
theorem qExpectedColumns_eval_one {n : ℕ} (hn : 1 ≤ n) :
    qExpectedColumns n 1 = expectedColumns (n + 1) := by
  have heval : ∀ (p : Polynomial ℕ),
      (p.map (Nat.castRingHom ℚ)).eval 1 = ((p.eval 1 : ℕ) : ℚ) := fun p ↦ by
    rw [Polynomial.eval_map]; simp
  have h0 : IsEmpty (SetValuedSYT (twoRowRect 0) (n + 1 - 2 * 0)) :=
    SetValuedSYT.isEmpty_twoRowRect_zero (Nat.succ_pos n)
  have hcard : Fintype.card (TwoRowRectFixedTotal (n + 1)) = (qCatalanPoly n).eval 1 := by
    rw [Fintype.card_sigma, eval_one_qCatalanPoly, range_split_Icc, Finset.sum_insert (by simp),
      Fintype.card_eq_zero, zero_add]
    refine Finset.sum_bij (fun p _ ↦ p.b)
      (fun p _ ↦ Finset.mem_Icc.mpr ⟨p.one_le_b, by have := p.two_mul_add; omega⟩)
      (fun p _ q _ h ↦ TwoRowRectIndex.ext h
        (by have := p.two_mul_add; have := q.two_mul_add; omega))
      (fun b hb ↦ ⟨⟨b, n + 1 - 2 * b,
        (Finset.mem_Icc.mp hb).1, by have := (Finset.mem_Icc.mp hb).2; omega⟩,
        Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by
        have hp : p.k = n + 1 - 2 * p.b := by have := p.two_mul_add; omega
        rw [hp])
  have hnum : (∑ T : TwoRowRectFixedTotal (n + 1), T.numCols) =
      (qExpectedColumnsNum n).eval 1 := by
    rw [Fintype.sum_sigma, eval_one_qExpectedColumnsNum, range_split_Icc,
      Finset.sum_insert (by simp), zero_mul, zero_add]
    simp only [TwoRowRectFixedTotal.numCols_def, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    refine Finset.sum_bij (fun p _ ↦ p.b)
      (fun p _ ↦ Finset.mem_Icc.mpr ⟨p.one_le_b, by have := p.two_mul_add; omega⟩)
      (fun p _ q _ h ↦ TwoRowRectIndex.ext h
        (by have := p.two_mul_add; have := q.two_mul_add; omega))
      (fun b hb ↦ ⟨⟨b, n + 1 - 2 * b,
        (Finset.mem_Icc.mp hb).1, by have := (Finset.mem_Icc.mp hb).2; omega⟩,
        Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by
        have hp : p.k = n + 1 - 2 * p.b := by have := p.two_mul_add; omega
        rw [hp, mul_comm])
  have hcat_pos : 0 < (qCatalanPoly n).eval 1 := by
    rw [eval_one_qCatalanPoly_eq_catalan hn]
    have hcb := succ_mul_catalan_eq_centralBinom n
    have hpos := Nat.centralBinom_pos n
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hcb; omega
  have hden1 : (((qCatalanPoly n).map (Nat.castRingHom ℚ)).eval 1) ≠ 0 := by
    rw [heval]
    exact Nat.cast_ne_zero.mpr hcat_pos.ne'
  have hden2 : (Fintype.card (TwoRowRectFixedTotal (n + 1)) : ℚ) ≠ 0 := by
    rw [hcard]
    exact Nat.cast_ne_zero.mpr hcat_pos.ne'
  rw [qExpectedColumns_def, expectedColumns_def, div_eq_div_iff hden1 hden2, heval, heval,
    ← Nat.cast_sum, hnum, hcard]

/-- Closed-form specialization of `qExpectedColumns n 1` for $2 \le n$. -/
theorem qExpectedColumns_eval_one_eq {n : ℕ} (hn : 2 ≤ n) :
    qExpectedColumns n 1 =
      (((n + 1 : ℚ) ^ 2 + (n + 1 : ℚ) - 6) / (4 * (n + 1 : ℚ) - 6)) := by
  rw [qExpectedColumns_eval_one (by omega), expectedColumns_eq (by omega)]
  push_cast; rfl

end Papers.arxiv_2410_04860
