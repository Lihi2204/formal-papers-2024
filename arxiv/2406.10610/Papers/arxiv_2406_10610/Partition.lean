module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Adler, Stefan Böttcher, Rita Hartel,
   "String Partition for Building Long Burrows-Wheeler Transforms", arXiv:2406.10610,
   https://arxiv.org/abs/2406.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10610.Defs
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# Partition Theorem for Burrows–Wheeler Transforms

This module formalizes Propositions 1–3, Theorem 2 (`theorem:suffix_array`), and Theorem 1
(`theorem:partition`) from Section 4 and Appendix A of Enno Adler, Stefan Böttcher, and Rita
Hartel, *String Partition for Building Long Burrows-Wheeler Transforms* (`arXiv:2406.10610`),
together with the `k = 0` and `k = n` edge cases, direct equivalence with
`Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`, and compiling counterexamples witnessing the
`n` vs. `n + 1` length off-by-one in the paper's `m = n + l` and `#^n` formulas.

## Main results

* `position_eq_zero_of_mem_psa_or_neg_one`: Proposition 1 (`lemma:first_letter`,
  `main.tex:657-659`).
* `word_and_position_pred_of_not_mem_psa`: Proposition 2 (`lemma:not_first_letter`,
  `main.tex:665-667`).
* `termPartWord_drop_lt_of_suffix_lt`: Proposition 3 (`lemma:ordering`, `main.tex:675-677`).
* `isMultiSuffixArray_targetPartitionGSA`, `sufArray_partition_getElem`,
  `docArray_partition_getElem`: Theorem 2 (`theorem:suffix_array`, `main.tex:707-719`) with total
  length `m = (n + 1) + l`.
* `multiBwtRaw_partition_getElem`, `multiBwt_partition_getElem`,
  `bwtOfString_eq_remove_hash_run`, `multiBwt_eq_append_replicate_hash`:
  Theorem 1 (`theorem:partition`, `main.tex:440-452`, `main.tex:738-746`).
* `bwtOfString_eq_bwtLast`, `multiBwt_eq_map_collapseHash_bwtLast_concat`:
  bridges both `BWT(S)` and `BWT(W)` to `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`.
* `partition_zero_word`, `partition_full_word`, `multiBwt_partition_full`:
  edge cases `k = 0` (`main.tex:428`) and `k = n` (`main.tex:430-438`).
* `literal_length_formula_counterexample`, `literal_full_hash_count_counterexample`:
  compiling witnesses for the off-by-one discrepancy `m = n + l` vs. `m = (n + 1) + l` and
  `#^n` vs. `#^(n + 1)` documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_10610

open Cslib.Algorithms.Lean.SuffixArray Cslib.Algorithms.Lean.BurrowsWheeler

section ListHelpers

private theorem list_append_lt_append_of_lt_of_not_prefix {γ : Type*} [LinearOrder γ]
    {u v : List γ} (h : u < v) (hnp : ¬ u <+: v) (a b : List γ) :
    u ++ a < v ++ b := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact absurd List.nil_prefix hnp
  | cons _ ih => exact List.Lex.cons (ih fun ⟨t, ht⟩ ↦ hnp ⟨t, congrArg (List.cons _) ht⟩)
  | rel hlt => exact List.Lex.rel hlt

private theorem list_lt_of_first_diff {γ : Type*} [LinearOrder γ]
    {u v : List γ} {c : ℕ} (hcu : c < u.length) (hcv : c < v.length)
    (heq : ∀ t (ht : t < c), u[t]'(by omega) = v[t]'(by omega))
    (hlt : u[c]'hcu < v[c]'hcv) : u < v := by
  induction c generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hcu
    | cons a u =>
      cases v with
      | nil => simp at hcv
      | cons b v => exact List.Lex.rel hlt
  | succ c ih =>
    cases u with
    | nil => simp at hcu
    | cons a u =>
      cases v with
      | nil => simp at hcv
      | cons b v =>
        have hab : a = b := heq 0 (Nat.succ_pos c)
        subst hab
        refine List.Lex.cons (ih (by simpa using hcu) (by simpa using hcv) (fun t ht ↦ ?_) ?_)
        · simpa using heq (t + 1) (Nat.succ_lt_succ ht)
        · simpa using hlt

private theorem exists_first_diff_of_lt_of_not_prefix {γ : Type*} [LinearOrder γ]
    {u v : List γ} (h : u < v) (hnp : ¬ u <+: v) :
    ∃ (c : ℕ) (hcu : c < u.length) (hcv : c < v.length),
      (∀ t (ht : t < c), u[t]'(by omega) = v[t]'(by omega)) ∧ u[c]'hcu < v[c]'hcv := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact absurd List.nil_prefix hnp
  | cons _ ih =>
    rename_i a l₁ l₂ _
    obtain ⟨c, hc1, hc2, heq, hlt⟩ := ih fun ⟨t, ht⟩ ↦ hnp ⟨t, congrArg (List.cons a) ht⟩
    refine ⟨c + 1, by simpa using hc1, by simpa using hc2, ?_, by simpa using hlt⟩
    intro t ht
    cases t with
    | zero => rfl
    | succ t => simpa using heq t (Nat.lt_of_succ_lt_succ ht)
  | rel hlt =>
    exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), hlt⟩

private theorem drop_lt_drop_of_take_eq_of_lt {γ : Type*} [LinearOrder γ]
    {u v : List γ} (hlt : u < v) {t : ℕ}
    (ht : ∀ r < t, u[r]? = v[r]?) : u.drop t < v.drop t := by
  induction t generalizing u v with
  | zero => simpa using hlt
  | succ t ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact absurd hlt (lt_irrefl _)
      | cons b v =>
        have h0 := ht 0 (Nat.succ_pos t)
        simp at h0
    | cons a u =>
      cases v with
      | nil => exact absurd hlt (not_lt_of_ge (List.isPrefix_le List.nil_prefix))
      | cons b v =>
        have hab : a = b := by
          have h0 := ht 0 (Nat.succ_pos t)
          simpa using h0
        subst hab
        have htail : u < v := List.lex_cons_iff.mp hlt
        exact ih htail fun r hr ↦ by simpa using ht (r + 1) (Nat.succ_lt_succ hr)

end ListHelpers

section Propositions

variable {α : Type*} [LinearOrder α]

/-- **Proposition 1** (`lemma:first_letter`, `main.tex:657-659`):
For any integer `q` with `-1 ≤ q < n`, if `q ∈ PSA(S)` or `q = -1`, then `position(q) = 0`. -/
theorem position_eq_zero_of_mem_psa_or_neg_one (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {q : ℤ} (hq1 : -1 ≤ q) (hq2 : q < S.length)
    (hq : (∃ i : Fin (k + 1), (psaVal S hk i : ℤ) = q) ∨ q = -1) :
    posInt S hk q = 0 := by
  have hspec := wordInt_spec S hk hq1 hq2
  have hpos := posInt_cast S hk hq1 hq2
  have hqle : q ≤ omegaPred S hk (wordInt S hk q) :=
    le_omegaPred_of_mem_or_neg_one S hk hspec.2 hq
  omega

/-- Converse characterization of `posInt S hk q = 0` for `-1 ≤ q < n`. -/
theorem posInt_eq_zero_iff (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {q : ℤ} (hq1 : -1 ≤ q) (hq2 : q < S.length) :
    posInt S hk q = 0 ↔ (∃ i : Fin (k + 1), (psaVal S hk i : ℤ) = q) ∨ q = -1 := by
  constructor
  · intro h0
    have hpos := posInt_cast S hk hq1 hq2
    have hEq : omegaPred S hk (wordInt S hk q) = q := by omega
    rcases omegaPred_eq_neg_one_or_mem S hk (wordInt S hk q) with hneg | ⟨i, hi⟩
    · exact Or.inr (hEq.symm.trans hneg)
    · exact Or.inl ⟨i, hi.trans hEq⟩
  · exact position_eq_zero_of_mem_psa_or_neg_one S hk hq1 hq2

/-- For natural positions `0 ≤ q ≤ n`, `position(q) = 0` iff `q ∈ PSA(S)`. -/
theorem posNat_eq_zero_iff_mem_psaList (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {q : ℕ} (hq : q ≤ S.length) :
    posNat S hk q = 0 ↔ q ∈ psaList S k := by
  rcases hq.lt_or_eq with hlt | rfl
  · rw [posNat_of_lt S hk hlt, posInt_eq_zero_iff S hk (by omega) (by omega),
      mem_psaList_iff S hk]
    constructor
    · rintro (⟨i, hi⟩ | hneg)
      · exact ⟨i, Int.ofNat.inj hi⟩
      · omega
    · rintro ⟨i, rfl⟩
      exact Or.inl ⟨i, rfl⟩
  · rw [posNat_length]
    exact ⟨fun _ ↦ length_mem_psaList S hk,
      fun _ ↦ position_eq_zero_of_mem_psa_or_neg_one S hk le_rfl (by omega) (Or.inr rfl)⟩

/-- **Proposition 2** (`lemma:not_first_letter`, `main.tex:665-667`):
For any `q` with `0 ≤ q < n`, if `q ∉ PSA(S)`, then `word(q) = word(q - 1)` and
`position(q - 1) = position(q) - 1` (with `0 < position(q)`). -/
theorem word_and_position_pred_of_not_mem_psa (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {q : ℕ} (hq : q < S.length) (hqnot : q ∉ psaList S k) :
    wordInt S hk q = wordInt S hk ((q : ℤ) - 1) ∧
      posInt S hk ((q : ℤ) - 1) = posInt S hk q - 1 ∧
      0 < posInt S hk q := by
  have hq1 : (-1 : ℤ) ≤ q := by omega
  have hq2 : (q : ℤ) < S.length := by omega
  have hspec := wordInt_spec S hk hq1 hq2
  have hpos := posInt_cast S hk hq1 hq2
  have hpos_ne : posInt S hk q ≠ 0 := by
    intro h0
    rw [posInt_eq_zero_iff S hk hq1 hq2] at h0
    rcases h0 with ⟨i, hi⟩ | hneg
    · exact hqnot ((mem_psaList_iff S hk).mpr ⟨i, Int.ofNat.inj hi⟩)
    · omega
  have hlt_om : omegaPred S hk (wordInt S hk q) < q := by omega
  have hq1' : (-1 : ℤ) ≤ (q : ℤ) - 1 := by omega
  have hq2' : (q : ℤ) - 1 < S.length := by omega
  have hw_eq : wordInt S hk ((q : ℤ) - 1) = wordInt S hk q :=
    (wordInt_eq_iff S hk hq1' hq2' (wordInt S hk q)).mpr ⟨by omega, by omega⟩
  have hpos' := posInt_cast S hk hq1' hq2'
  rw [hw_eq] at hpos'
  exact ⟨hw_eq.symm, by omega, by omega⟩

/-- Character at offset `t` of `(termPartWord S hk (wordNat S hk i)).drop (posNat S hk i)` for
`i < n` and `t < psaVal (wordNat i) - i`. -/
private theorem getElem_drop_termPartWord_lt (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {i t : ℕ} (hi : i < S.length)
    (ht : t < psaVal S hk (wordNat S hk i) - i) :
    ((termPartWord S hk (wordNat S hk i)).drop (posNat S hk i))[t]'(by
        have hspec := wordInt_spec S hk (q := (i : ℤ)) (by omega) (by omega)
        have hpos := posInt_cast S hk (q := (i : ℤ)) (by omega) (by omega)
        have hlen := wordLen_cast S hk (wordInt S hk i)
        rw [wordNat_of_lt S hk hi] at ht ⊢
        rw [posNat_of_lt S hk hi]
        simp only [List.length_drop, length_termPartWord]
        omega) =
      embedTerm ((termString S)[i + t]'(by
        have hpsa := psaVal_le_length S hk (wordNat S hk i)
        simp only [length_termString]
        omega)) := by
  have hspec := wordInt_spec S hk (q := (i : ℤ)) (by omega) (by omega)
  have hpos := posInt_cast S hk (q := (i : ℤ)) (by omega) (by omega)
  have hlen := wordLen_cast S hk (wordInt S hk i)
  have hpsa := psaVal_le_length S hk (wordInt S hk i)
  simp only [List.getElem_drop]
  have hwEq : wordNat S hk i = wordInt S hk i := wordNat_of_lt S hk hi
  have hpEq : posNat S hk i = posInt S hk i := posNat_of_lt S hk hi
  have hpt : posNat S hk i + t < wordLen S hk (wordNat S hk i) := by
    rw [hwEq] at ht ⊢
    rw [hpEq]
    omega
  rw [getElem_termPartWord_lt S hk (wordNat S hk i) hpt]
  have hidx : omegaPred S hk (wordNat S hk i) + (posNat S hk i + t : ℕ) = ((i + t : ℕ) : ℤ) := by
    rw [hwEq, hpEq]
    omega
  rw [hidx, charAtInt_eq_getElem_termString S (by rw [hwEq] at ht; omega)]

/-- End-marker `#_{word(i)}` occurs at offset `psaVal (wordNat i) - i` of
`(termPartWord S hk (wordNat S hk i)).drop (posNat S hk i)` for `i < n`. -/
private theorem getElem_drop_termPartWord_end (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {i : ℕ} (hi : i < S.length) :
    ((termPartWord S hk (wordNat S hk i)).drop (posNat S hk i))[
        psaVal S hk (wordNat S hk i) - i]'(by
        have hspec := wordInt_spec S hk (q := (i : ℤ)) (by omega) (by omega)
        have hpos := posInt_cast S hk (q := (i : ℤ)) (by omega) (by omega)
        have hlen := wordLen_cast S hk (wordInt S hk i)
        rw [wordNat_of_lt S hk hi, posNat_of_lt S hk hi]
        simp only [List.length_drop, length_termPartWord]
        omega) = .hash (wordNat S hk i) := by
  have hspec := wordInt_spec S hk (q := (i : ℤ)) (by omega) (by omega)
  have hpos := posInt_cast S hk (q := (i : ℤ)) (by omega) (by omega)
  have hlen := wordLen_cast S hk (wordInt S hk i)
  simp only [List.getElem_drop]
  have heq : posNat S hk i + (psaVal S hk (wordNat S hk i) - i) =
      wordLen S hk (wordNat S hk i) := by
    rw [wordNat_of_lt S hk hi, posNat_of_lt S hk hi]
    omega
  simp only [heq, getElem_termPartWord_last]

/-- **Proposition 3** (`lemma:ordering`, `main.tex:675-677`):
For any `0 ≤ i, j ≤ n`, if `S[i..] < S[j..]`, then
`W'_{word(i)}[position(i)..] < W'_{word(j)}[position(j)..]`. -/
theorem termPartWord_drop_lt_of_suffix_lt (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {i j : ℕ} (hi : i ≤ S.length) (hj : j ≤ S.length)
    (hlt : (termString S).drop i < (termString S).drop j) :
    (termPartWord S hk (wordNat S hk i)).drop (posNat S hk i) <
      (termPartWord S hk (wordNat S hk j)).drop (posNat S hk j) := by
  -- Handle the sentinel position `j = n` (impossible) and `i = n` (decided at offset `0`).
  rcases hj.lt_or_eq with hjlt | rfl
  · rcases hi.lt_or_eq with hilt | rfl
    · -- Main case: `i < n` and `j < n`.
      have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have hnp : ¬ ((termString S).drop i <+: (termString S).drop j) :=
        termString_drop_ne_append_of_ne S hi hj hne
      obtain ⟨c, hci, hcj, hceq, hclt⟩ := exists_first_diff_of_lt_of_not_prefix hlt hnp
      simp only [List.length_drop, length_termString] at hci hcj
      simp only [List.getElem_drop] at hceq hclt
      -- For every `t ≤ c`, the shifted suffix at `i + t` is strictly smaller than at `j + t`.
      have hshift_lt : ∀ t ≤ c, (termString S).drop (i + t) < (termString S).drop (j + t) := by
        intro t ht
        rw [← List.drop_drop, ← List.drop_drop]
        refine drop_lt_drop_of_take_eq_of_lt hlt fun r hr ↦ ?_
        have hr1 : r < ((termString S).drop i).length := by simp; omega
        have hr2 : r < ((termString S).drop j).length := by simp; omega
        rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2]
        simp only [List.getElem_drop]
        exact congrArg some (hceq r (by omega))
      set r_i : ℕ := psaVal S hk (wordNat S hk i) - i
      set r_j : ℕ := psaVal S hk (wordNat S hk j) - j
      have hspec_i := wordInt_spec S hk (q := (i : ℤ)) (by omega) (by omega)
      have hspec_j := wordInt_spec S hk (q := (j : ℤ)) (by omega) (by omega)
      have hpos_i := posInt_cast S hk (q := (i : ℤ)) (by omega) (by omega)
      have hpos_j := posInt_cast S hk (q := (j : ℤ)) (by omega) (by omega)
      have hlen_i := wordLen_cast S hk (wordInt S hk i)
      have hlen_j := wordLen_cast S hk (wordInt S hk j)
      have hri_pos : 0 < r_i := by
        dsimp only [r_i]
        rw [wordNat_of_lt S hk hilt]
        omega
      have hrj_pos : 0 < r_j := by
        dsimp only [r_j]
        rw [wordNat_of_lt S hk hjlt]
        omega
      -- Key observation: `r_j` cannot be strictly smaller than `min (c + 1) r_i`.
      have hrj_ge : min (c + 1) r_i ≤ r_j := by
        by_contra hlt_rj
        have hrj_le_c : r_j ≤ c := by omega
        have hrj_lt_ri : r_j < r_i := by omega
        have hjmem : j + r_j ∈ psaList S k := by
          have hEq : j + r_j = psaVal S hk (wordNat S hk j) := by
            dsimp only [r_j]
            rw [wordNat_of_lt S hk hjlt]
            omega
          rw [hEq]
          exact (mem_psaList_iff S hk).mpr ⟨wordNat S hk j, rfl⟩
        have himem : i + r_j ∈ psaList S k :=
          mem_psaList_of_drop_lt S hk (by omega) hjmem (hshift_lt r_j hrj_le_c)
        obtain ⟨u, hu⟩ := (mem_psaList_iff S hk).mp himem
        have h1 : omegaPred S hk (wordInt S hk i) < (psaVal S hk u : ℤ) := by
          rw [hu]; omega
        have h2 : (psaVal S hk u : ℤ) < (psaVal S hk (wordInt S hk i) : ℤ) := by
          rw [hu]
          have : i + r_i = psaVal S hk (wordInt S hk i) := by
            dsimp only [r_i]
            rw [wordNat_of_lt S hk hilt]
            omega
          omega
        exact not_omegaPred_lt_psaVal_lt S hk h1 h2
      -- Split on whether the word `W'_{word(i)}` ends at or before the first mismatch `c`.
      rcases le_or_gt r_i c with hri_le_c | hc_lt_ri
      · -- Subcase 1: `r_i ≤ c`, so `W'_{word(i)}` hits `#_{word(i)}` at offset `r_i ≤ r_j`.
        have hri_le_rj : r_i ≤ r_j := by omega
        refine list_lt_of_first_diff (c := r_i)
          (by
            rw [wordNat_of_lt S hk hilt, posNat_of_lt S hk hilt]
            simp only [List.length_drop, length_termPartWord]
            dsimp only [r_i]
            rw [wordNat_of_lt S hk hilt]
            omega)
          (by
            rw [wordNat_of_lt S hk hjlt, posNat_of_lt S hk hjlt]
            simp only [List.length_drop, length_termPartWord]
            dsimp only [r_j] at hri_le_rj
            rw [wordNat_of_lt S hk hjlt] at hri_le_rj
            omega)
          (fun t ht ↦ by
            rw [getElem_drop_termPartWord_lt S hk hilt ht,
              getElem_drop_termPartWord_lt S hk hjlt (lt_of_lt_of_le ht hri_le_rj),
              hceq t (lt_of_lt_of_le ht hri_le_c)])
          ?_
        rw [getElem_drop_termPartWord_end S hk hilt]
        rcases hri_le_rj.lt_or_eq with hri_lt_rj | hri_eq_rj
        · rw [getElem_drop_termPartWord_lt S hk hjlt hri_lt_rj]
          exact hash_lt_embedTerm _ _
        · have hEnd : ((termPartWord S hk (wordNat S hk j)).drop (posNat S hk j))[r_i]'(by
              rw [wordNat_of_lt S hk hjlt, posNat_of_lt S hk hjlt]
              simp only [List.length_drop, length_termPartWord]
              dsimp only [r_j] at hri_eq_rj
              rw [wordNat_of_lt S hk hjlt] at hri_eq_rj
              omega) = .hash (wordNat S hk j) := by
            simp only [hri_eq_rj]
            exact getElem_drop_termPartWord_end S hk hjlt
          rw [hEnd, MultiChar.hash_lt_hash_iff]
          have hsa := isSuffixArray_saOfString S
          have hEq_i : i + r_i = psaVal S hk (wordNat S hk i) := by
            dsimp only [r_i]; rw [wordNat_of_lt S hk hilt]; omega
          have hEq_j : j + r_i = psaVal S hk (wordNat S hk j) := by
            rw [hri_eq_rj]; dsimp only [r_j]; rw [wordNat_of_lt S hk hjlt]; omega
          have hdrop := hshift_lt r_i hri_le_c
          rw [hEq_i, hEq_j, psaVal_eq_getElem_saOfString, psaVal_eq_getElem_saOfString] at hdrop
          exact Fin.lt_def.mpr ((hsa.lt_iff_drop_lt
            (r := (wordNat S hk i).val) (r' := (wordNat S hk j).val)
            (by simp; omega) (by simp; omega)).mpr hdrop)
      · -- Subcase 2: `c < r_i`, so `c < r_j` as well, and comparison is decided at `c`.
        have hc_lt_rj : c < r_j := by omega
        refine list_lt_of_first_diff (c := c)
          (by
            rw [wordNat_of_lt S hk hilt, posNat_of_lt S hk hilt]
            simp only [List.length_drop, length_termPartWord]
            dsimp only [r_i] at hc_lt_ri
            rw [wordNat_of_lt S hk hilt] at hc_lt_ri
            omega)
          (by
            rw [wordNat_of_lt S hk hjlt, posNat_of_lt S hk hjlt]
            simp only [List.length_drop, length_termPartWord]
            dsimp only [r_j] at hc_lt_rj
            rw [wordNat_of_lt S hk hjlt] at hc_lt_rj
            omega)
          (fun t ht ↦ by
            rw [getElem_drop_termPartWord_lt S hk hilt (lt_trans ht hc_lt_ri),
              getElem_drop_termPartWord_lt S hk hjlt (lt_trans ht hc_lt_rj),
              hceq t ht])
          ?_
        rw [getElem_drop_termPartWord_lt S hk hilt hc_lt_ri,
          getElem_drop_termPartWord_lt S hk hjlt hc_lt_rj]
        exact strictMono_embedTerm hclt
    · -- Case `i = n`, `j < n`: first symbol of LHS is `$`, first symbol of RHS is `char S[j]`.
      have hpos_i : posNat S hk S.length < wordLen S hk (wordNat S hk S.length) :=
        posNat_lt_wordLen S hk le_rfl
      have hpos_j : posNat S hk j < wordLen S hk (wordNat S hk j) :=
        posNat_lt_wordLen S hk (le_of_lt hjlt)
      refine list_lt_of_first_diff (c := 0)
        (by simp only [List.length_drop, length_termPartWord]; omega)
        (by simp only [List.length_drop, length_termPartWord]; omega)
        (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))
        ?_
      simp only [List.getElem_drop, Nat.add_zero]
      rw [getElem_termPartWord_lt S hk _ hpos_i, getElem_termPartWord_lt S hk _ hpos_j]
      have h1 : omegaPred S hk (wordNat S hk S.length) + (posNat S hk S.length : ℤ) = -1 := by
        rw [wordNat_length, posNat_length]
        have := posInt_cast S hk (q := -1) le_rfl (by omega)
        omega
      have h2 : omegaPred S hk (wordNat S hk j) + (posNat S hk j : ℤ) = (j : ℤ) := by
        rw [wordNat_of_lt S hk hjlt, posNat_of_lt S hk hjlt]
        have := posInt_cast S hk (q := j) (by omega) (by omega)
        omega
      rw [h1, h2, charAtInt_neg_one, charAtInt_of_nat_lt S hjlt, embedTerm_bot, embedTerm_coe]
      exact MultiChar.dollar_lt_char _
  · exact absurd hlt (not_termString_drop_lt_length S hi)

end Propositions

section MainTheorems

variable {α : Type*} [LinearOrder α]

/-- Explicit target `(DA(W), SA(W))` list of Theorem 2 (`main.tex:710-718`), having length
`m = (n + 1) + (k + 1)`. -/
def targetPartitionGSA (S : List α) {k : ℕ} (hk : k ≤ S.length) : List (Fin (k + 1) × ℕ) :=
  (List.finRange (k + 1)).map (fun d ↦ (d, wordLen S hk d)) ++
    (saOfString S).map (fun q ↦ (wordNat S hk q, posNat S hk q))

@[simp] theorem length_targetPartitionGSA (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    (targetPartitionGSA S hk).length = (k + 1) + (S.length + 1) := by
  simp [targetPartitionGSA]

private theorem termPartWord_drop_ne_append_of_ne (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {x y : Fin (k + 1) × ℕ}
    (hx : x ∈ allDocPositions (termPartWord S hk))
    (hy : y ∈ allDocPositions (termPartWord S hk))
    (hxy : x ≠ y) :
    ¬ ((termPartWord S hk x.1).drop x.2 <+: (termPartWord S hk y.1).drop y.2) := by
  rw [mem_allDocPositions_iff, length_termPartWord] at hx hy
  rintro ⟨t, ht⟩
  have hlen := congrArg List.length ht
  simp only [List.length_append, List.length_drop, length_termPartWord] at hlen
  have hlast_idx : wordLen S hk x.1 - x.2 < ((termPartWord S hk x.1).drop x.2).length := by
    simp only [List.length_drop, length_termPartWord]; omega
  have h1 : ((termPartWord S hk x.1).drop x.2)[wordLen S hk x.1 - x.2]'hlast_idx =
      .hash x.1 := by
    rw [List.getElem_drop]
    have heq : x.2 + (wordLen S hk x.1 - x.2) = wordLen S hk x.1 := by omega
    simp only [heq, getElem_termPartWord_last]
  have h2 : ((termPartWord S hk y.1).drop y.2)[wordLen S hk x.1 - x.2]'(by
      simp only [List.length_drop, length_termPartWord]; omega) = .hash x.1 := by
    have hopt := congrArg (fun l ↦ l[wordLen S hk x.1 - x.2]?) ht
    rw [List.getElem?_append_left hlast_idx, List.getElem?_eq_getElem hlast_idx, h1,
      List.getElem?_eq_getElem (by
        simp only [List.length_drop, length_termPartWord]; omega)] at hopt
    exact (Option.some.inj hopt).symm
  rw [List.getElem_drop] at h2
  by_cases hlt : y.2 + (wordLen S hk x.1 - x.2) < wordLen S hk y.1
  · rw [getElem_termPartWord_lt S hk y.1 hlt] at h2
    generalize charAtInt S (omegaPred S hk y.1 + ↑(y.2 + (wordLen S hk x.1 - x.2))) = ch at h2
    cases ch <;> simp at h2
  · have hEqPos : y.2 + (wordLen S hk x.1 - x.2) = wordLen S hk y.1 := by omega
    simp only [hEqPos, getElem_termPartWord_last] at h2
    have hd : y.1 = x.1 := MultiChar.hash.inj h2
    apply hxy
    rcases x with ⟨dx, px⟩
    rcases y with ⟨dy, py⟩
    simp only at hx hy hlen hd hEqPos
    subst hd
    have hp : px = py := by omega
    subst hp
    rfl

private theorem termPartWord_suffixes_distinct (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    ∀ x y : Fin (k + 1) × ℕ,
      x ∈ allDocPositions (termPartWord S hk) →
      y ∈ allDocPositions (termPartWord S hk) →
      x ≠ y →
      (termPartWord S hk x.1).drop x.2 ≠ (termPartWord S hk y.1).drop y.2 := by
  intro x y hx hy hne heq
  exact termPartWord_drop_ne_append_of_ne S hk hx hy hne (heq ▸ List.prefix_rfl)

/-- **Theorem 2 (structural form)** (`theorem:suffix_array`, `main.tex:707-719`):
`targetPartitionGSA S hk` is the unique multi-string suffix/document array of `W'`. -/
theorem isMultiSuffixArray_targetPartitionGSA (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    IsMultiSuffixArray (termPartWord S hk)
      ((targetPartitionGSA S hk).map Prod.fst)
      ((targetPartitionGSA S hk).map Prod.snd) := by
  have hzip : ((targetPartitionGSA S hk).map Prod.fst).zip
      ((targetPartitionGSA S hk).map Prod.snd) = targetPartitionGSA S hk := by
    induction targetPartitionGSA S hk with
    | nil => rfl
    | cons x xs ih => simp [ih]
  refine ⟨by simp, ?_, ?_⟩
  · -- Permutation of `allDocPositions (termPartWord S hk)`
    rw [hzip]
    have hsub : ∀ x ∈ targetPartitionGSA S hk, x ∈ allDocPositions (termPartWord S hk) := by
      intro x hx
      rw [targetPartitionGSA, List.mem_append, List.mem_map, List.mem_map] at hx
      rw [mem_allDocPositions_iff, length_termPartWord]
      rcases hx with ⟨d, _, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Nat.lt_succ_self _
      · have hqle : q ≤ S.length := by
          have := (isSuffixArray_saOfString S).mem_iff.mp hq
          rw [length_termString] at this
          omega
        exact Nat.lt_succ_of_lt (posNat_lt_wordLen S hk hqle)
    have hnodup : (targetPartitionGSA S hk).Nodup := by
      rw [targetPartitionGSA, List.nodup_append]
      refine ⟨(List.nodup_finRange (k + 1)).map (fun _ _ h ↦ (Prod.mk.inj h).1), ?_, ?_⟩
      · refine (isSuffixArray_saOfString S).nodup.map_on fun q1 hq1 q2 hq2 heq ↦ ?_
        have h1 : q1 ≤ S.length := by
          have := (isSuffixArray_saOfString S).mem_iff.mp hq1
          rw [length_termString] at this; omega
        have h2 : q2 ≤ S.length := by
          have := (isSuffixArray_saOfString S).mem_iff.mp hq2
          rw [length_termString] at this; omega
        obtain ⟨hw, hp⟩ := Prod.mk.inj heq
        let f : ℕ → ℤ := fun q ↦ if q = S.length then -1 else (q : ℤ)
        have hf : ∀ q ≤ S.length,
            f q = omegaPred S hk (wordNat S hk q) + (posNat S hk q : ℤ) := by
          intro q hq
          rcases hq.lt_or_eq with hlt | rfl
          · simp only [f, Nat.ne_of_lt hlt, ↓reduceIte, wordNat_of_lt S hk hlt,
              posNat_of_lt S hk hlt]
            have := posInt_cast S hk (q := q) (by omega) (by omega)
            omega
          · simp only [f, ↓reduceIte, wordNat_length, posNat_length]
            have := posInt_cast S hk (q := -1) le_rfl (by omega)
            omega
        have hfEq : f q1 = f q2 := by rw [hf q1 h1, hf q2 h2, hw, hp]
        by_cases h1e : q1 = S.length <;> by_cases h2e : q2 = S.length <;>
          simp [f, h1e, h2e] at hfEq <;> omega
      · intro x hx y hy heq
        subst heq
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨d, _, rfl⟩
        rcases hy with ⟨q, hq, hEq⟩
        have hqle : q ≤ S.length := by
          have := (isSuffixArray_saOfString S).mem_iff.mp hq
          rw [length_termString] at this; omega
        obtain ⟨hd, hp⟩ := Prod.mk.inj hEq
        have hlt := posNat_lt_wordLen S hk hqle
        rw [hd, hp] at hlt
        exact lt_irrefl _ hlt
    have hlen :
        (allDocPositions (termPartWord S hk)).length ≤ (targetPartitionGSA S hk).length := by
      rw [length_allDocPositions, length_targetPartitionGSA]
      simp only [length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    exact (List.subperm_of_subset hnodup hsub).perm_of_length_le hlen
  · -- Pairwise strictly increasing suffixes
    rw [hzip, targetPartitionGSA, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · -- First `l` entries: `[.hash d₁] < [.hash d₂]` for `d₁ < d₂`
      have hdrop_end : ∀ d : Fin (k + 1),
          (termPartWord S hk d).drop (wordLen S hk d) = [.hash d] := by
        intro d
        refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
        have hr0 : r = 0 := by simp at hr; omega
        subst hr0
        simp
      rw [List.pairwise_map]
      refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
      rw [hdrop_end, hdrop_end]
      exact List.Lex.rel (MultiChar.hash_lt_hash_iff.mpr (by
        simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]
        exact hab))
    · -- Next `n + 1` entries: ordered by `SA(S)` and Proposition 3
      rw [List.pairwise_map]
      refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
      have hsa := isSuffixArray_saOfString S
      have hqa : (saOfString S)[a] ≤ S.length := by
        have := hsa.getElem_lt ha; rw [length_termString] at this; omega
      have hqb : (saOfString S)[b] ≤ S.length := by
        have := hsa.getElem_lt hb; rw [length_termString] at this; omega
      exact termPartWord_drop_lt_of_suffix_lt S hk hqa hqb (hsa.drop_lt_drop hab hb)
    · -- Cross terms: every `[.hash d]` is strictly smaller than every non-hash suffix
      intro x hx y hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨d, _, rfl⟩
      rcases hy with ⟨q, hq, rfl⟩
      have hqle : q ≤ S.length := by
        have := (isSuffixArray_saOfString S).mem_iff.mp hq
        rw [length_termString] at this; omega
      have hpos := posNat_lt_wordLen S hk hqle
      refine list_lt_of_first_diff (c := 0)
        (by simp)
        (by simp only [List.length_drop, length_termPartWord]; omega)
        (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))
        ?_
      simp only [List.getElem_drop, Nat.add_zero, getElem_termPartWord_last,
        getElem_termPartWord_lt S hk _ hpos]
      exact hash_lt_embedTerm _ _

/-- Exact equality `multiSuffixArray (termPartWord S hk) = targetPartitionGSA S hk`. -/
theorem multiSuffixArray_partition (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    multiSuffixArray (termPartWord S hk) = targetPartitionGSA S hk := by
  have h1 := isMultiSuffixArray_multiSuffixArray (termPartWord S hk)
    (termPartWord_suffixes_distinct S hk)
  have h2 := isMultiSuffixArray_targetPartitionGSA S hk
  obtain ⟨hda, hsa⟩ := h1.unique h2
  rw [← zip_docArray_sufArray, hda, hsa]
  induction targetPartitionGSA S hk with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Exact total length `m = (n + 1) + l` of `SA(W)` and `DA(W)`. -/
theorem length_sufArray_partition (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    (sufArray (termPartWord S hk)).length = S.length + 1 + (k + 1) := by
  rw [length_sufArray]
  simp only [length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Exact total length `m = (n + 1) + l` of `DA(W)`. -/
theorem length_docArray_partition (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    (docArray (termPartWord S hk)).length = S.length + 1 + (k + 1) := by
  rw [length_docArray]
  simp only [length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **Theorem 2, suffix-array formula** (`theorem:suffix_array`, `main.tex:710-713`):
With `l = k + 1` and total length `m = (n + 1) + l`, for all `i < m`:
`SA(W)[i] = |W_i|` if `i < l`, and `SA(W)[i] = position(SA(S)[i - l])` if `l ≤ i < m`. -/
theorem sufArray_partition_getElem (S : List α) {k : ℕ} (hk : k ≤ S.length) {i : ℕ}
    (hi : i < S.length + 1 + (k + 1)) :
    (sufArray (termPartWord S hk))[i]'(by rw [length_sufArray_partition]; exact hi) =
      if h : i < k + 1 then
        (partWord S hk ⟨i, h⟩).length
      else
        posNat S hk ((saOfString S)[i - (k + 1)]'(by simp; omega)) := by
  have heq : sufArray (termPartWord S hk) = (targetPartitionGSA S hk).map Prod.snd := by
    rw [sufArray_eq_map_snd, multiSuffixArray_partition]
  simp only [heq, targetPartitionGSA, List.map_append, List.map_map, Function.comp_def,
    length_partWord]
  split_ifs with h
  · rw [List.getElem_append_left (by simp [h])]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp

/-- **Theorem 2, document-array formula** (`theorem:suffix_array`, `main.tex:715-718`):
With `l = k + 1` and total length `m = (n + 1) + l`, for all `i < m`:
`DA(W)[i] = i` if `i < l`, and `DA(W)[i] = word(SA(S)[i - l])` if `l ≤ i < m`. -/
theorem docArray_partition_getElem (S : List α) {k : ℕ} (hk : k ≤ S.length) {i : ℕ}
    (hi : i < S.length + 1 + (k + 1)) :
    (docArray (termPartWord S hk))[i]'(by rw [length_docArray_partition]; exact hi) =
      if h : i < k + 1 then
        ⟨i, h⟩
      else
        wordNat S hk ((saOfString S)[i - (k + 1)]'(by simp; omega)) := by
  have heq : docArray (termPartWord S hk) = (targetPartitionGSA S hk).map Prod.fst := by
    rw [docArray_eq_map_fst, multiSuffixArray_partition]
  simp only [heq, targetPartitionGSA, List.map_append, List.map_map, Function.comp_def]
  split_ifs with h
  · rw [List.getElem_append_left (by simp [h])]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp

/-- **Theorem 1 (indexed `#_j` form)** (`main.tex:748-779`):
Before collapsing `#_j` to `#`, entry `i` of `multiBwtRaw (termPartWord S hk)` equals:
* `embedTerm (BWT(S)[i])` for `0 ≤ i < l`,
* `#_{word(SA(S)[i - l])}` for `l ≤ i < 2 * l`,
* `embedTerm (BWT(S)[i - l])` for `2 * l ≤ i < (n + 1) + l`. -/
theorem multiBwtRaw_partition_getElem (S : List α) {k : ℕ} (hk : k ≤ S.length) {i : ℕ}
    (hi : i < S.length + 1 + (k + 1)) :
    (multiBwtRaw (termPartWord S hk) fun d ↦ by simp)[i]'(by
        rw [length_multiBwtRaw]
        simp only [length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact hi) =
      if h1 : i < k + 1 then
        embedTerm ((bwtOfString S)[i]'(by simp; omega))
      else if i < 2 * (k + 1) then
        .hash (wordNat S hk ((saOfString S)[i - (k + 1)]'(by simp; omega)))
      else
        embedTerm ((bwtOfString S)[i - (k + 1)]'(by simp; omega)) := by
  rw [getElem_multiBwtRaw, docArray_partition_getElem S hk hi, sufArray_partition_getElem S hk hi]
  by_cases h1 : i < k + 1
  · -- Case 1: `0 ≤ i < l`
    simp only [h1, ↓reduceDIte, length_partWord]
    have hpos := wordLen_pos S hk ⟨i, h1⟩
    rw [prevCharInWord_of_pos _ hpos (by simp) (by simp)]
    rw [getElem_termPartWord_lt S hk ⟨i, h1⟩ (Nat.sub_lt hpos Nat.zero_lt_one)]
    have hlen := wordLen_cast S hk ⟨i, h1⟩
    have hidx : omegaPred S hk ⟨i, h1⟩ + (wordLen S hk ⟨i, h1⟩ - 1 : ℕ) =
        ((psaVal S hk ⟨i, h1⟩ : ℤ) - 1) := by omega
    rw [hidx, psaVal_eq_getElem_saOfString, getElem_bwtOfString S (by omega)]
  · simp only [h1, ↓reduceDIte]
    set r : ℕ := i - (k + 1)
    have hr : r < S.length + 1 := by omega
    set q : ℕ := (saOfString S)[r]'(by simp; omega)
    have hqle : q ≤ S.length := by
      have := (isSuffixArray_saOfString S).getElem_lt (r := r) (by simp; omega)
      rw [length_termString] at this
      omega
    by_cases h2 : i < 2 * (k + 1)
    · -- Case 2: `l ≤ i < 2l`, so `q = SA(S)[i - l] ∈ PSA(S)` and `position(q) = 0`.
      simp only [h2, ↓reduceIte]
      have hqmem : q ∈ psaList S k :=
        (mem_psaList_iff S hk).mpr ⟨⟨r, by omega⟩, psaVal_eq_getElem_saOfString S hk ⟨r, by omega⟩⟩
      have hp0 : posNat S hk q = 0 := (posNat_eq_zero_iff_mem_psaList S hk hqle).mpr hqmem
      change prevCharInWord (termPartWord S hk (wordNat S hk q)) (posNat S hk q) _ = _
      simp only [hp0, prevCharInWord_zero, length_termPartWord, Nat.add_sub_cancel,
        getElem_termPartWord_last]
      rfl
    · -- Case 3: `2l ≤ i < m`, so `q = SA(S)[i - l] ∉ PSA(S)` and `position(q) > 0`.
      simp only [h2, ↓reduceIte]
      have hqnot : q ∉ psaList S k := by
        intro hmem
        obtain ⟨j, hj⟩ := (mem_psaList_iff S hk).mp hmem
        rw [psaVal_eq_getElem_saOfString] at hj
        have hr_eq := ((isSuffixArray_saOfString S).getElem_eq_getElem_iff
          (r := j.val) (r' := r) (by simp; omega) (by simp; omega)).mp hj
        omega
      have hqlt : q < S.length := by
        rcases hqle.lt_or_eq with hlt | heq
        · exact hlt
        · exact absurd (heq ▸ length_mem_psaList S hk) hqnot
      obtain ⟨_, _, hp_pos⟩ := word_and_position_pred_of_not_mem_psa S hk hqlt hqnot
      have hp_lt := posInt_lt_wordLen S hk (q := q) (by omega) (by omega)
      change prevCharInWord (termPartWord S hk (wordNat S hk q)) (posNat S hk q) _ =
        embedTerm ((bwtOfString S)[r]'(by simp; omega))
      simp only [wordNat_of_lt S hk hqlt, posNat_of_lt S hk hqlt]
      rw [prevCharInWord_of_pos _ hp_pos (by simp; omega) (by simp)]
      rw [getElem_termPartWord_lt S hk _ (by omega)]
      have hpc := posInt_cast S hk (q := q) (by omega) (by omega)
      have hidx : omegaPred S hk (wordInt S hk q) + (posInt S hk q - 1 : ℕ) = (q : ℤ) - 1 := by
        omega
      rw [hidx, getElem_bwtOfString S hr]

/-- **Theorem 1 (entrywise formula)** (`theorem:partition`, `main.tex:440-449`, `main.tex:738-746`):
With `l = k + 1` and total length `m = (n + 1) + l`, for all `i < m`:
* `BWT(W)[i] = BWT(S)[i]` for `0 ≤ i < l`,
* `BWT(W)[i] = #` for `l ≤ i < 2 * l`,
* `BWT(W)[i] = BWT(S)[i - l]` for `2 * l ≤ i < m`. -/
theorem multiBwt_partition_getElem (S : List α) {k : ℕ} (hk : k ≤ S.length) {i : ℕ}
    (hi : i < S.length + 1 + (k + 1)) :
    (multiBwt S hk)[i]'(by simp [hi]) =
      if h1 : i < k + 1 then
        embedTermBwt ((bwtOfString S)[i]'(by simp; omega))
      else if i < 2 * (k + 1) then
        .hash
      else
        embedTermBwt ((bwtOfString S)[i - (k + 1)]'(by simp; omega)) := by
  rw [getElem_multiBwt S hk hi, multiBwtRaw_partition_getElem S hk hi]
  split_ifs <;> simp

/-- **Theorem 1 (concatenation / `#`-run removal form)** (`theorem:partition`, `main.tex:451`):
Removing the `#`-run `BWT(W)[l, 2l - 1]` recovers `BWT(S)`:
`BWT(S) = BWT(W)[0, l - 1] ++ BWT(W)[2l, m - 1]`. -/
theorem bwtOfString_eq_remove_hash_run (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    (bwtOfString S).map embedTermBwt =
      (multiBwt S hk).take (k + 1) ++ (multiBwt S hk).drop (2 * (k + 1)) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, length_bwtOfString] at hi1
  rw [List.getElem_map]
  by_cases h1 : i < k + 1
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
      multiBwt_partition_getElem S hk (by omega)]
    simp [h1]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
    have hidx : 2 * (k + 1) + (i - ((multiBwt S hk).take (k + 1)).length) = i + (k + 1) := by
      simp only [List.length_take, length_multiBwt]
      omega
    simp only [hidx]
    rw [multiBwt_partition_getElem S hk (by omega)]
    have hnot1 : ¬ (i + (k + 1) < k + 1) := by omega
    have hnot2 : ¬ (i + (k + 1) < 2 * (k + 1)) := by omega
    simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]

/-- Equivalent decomposition: `BWT(W)` is `BWT(S)[0..l-1] ++ #^l ++ BWT(S)[l..n]`. -/
theorem multiBwt_eq_append_replicate_hash (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    multiBwt S hk =
      ((bwtOfString S).map embedTermBwt).take (k + 1) ++
        List.replicate (k + 1) BwtChar.hash ++
        ((bwtOfString S).map embedTermBwt).drop (k + 1) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [length_multiBwt] at hi1
  rw [multiBwt_partition_getElem S hk hi1]
  by_cases h1 : i < k + 1
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_map]
  · by_cases h2 : i < 2 * (k + 1)
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_map]
      have hidx : (k + 1) + (i - (((bwtOfString S).map embedTermBwt).take (k + 1) ++
          List.replicate (k + 1) (BwtChar.hash : BwtChar α)).length) = i - (k + 1) := by
        simp only [List.length_append, List.length_take, List.length_map, length_bwtOfString,
          List.length_replicate]
        omega
      simp only [hidx]

end MainTheorems

section CslibBridge

variable {α : Type*} [LinearOrder α]

/-- `w.cyclicPermutations` equals `(List.range w.length).map (w.rotate ·)` for nonempty `w`. -/
private theorem cyclicPermutations_eq_map_rotate {γ : Type*} {w : List γ} (hw : w ≠ []) :
    w.cyclicPermutations = (List.range w.length).map (w.rotate ·) := by
  refine List.ext_getElem (by simp [List.length_cyclicPermutations_of_ne_nil w hw])
    fun i hi1 _ ↦ ?_
  simp [List.getElem_cyclicPermutations]

/-- For a sentinel-terminated string `w = termString S`, the sorted rotation matrix `bwtMatrix w`
of `Cslib.Algorithms.Lean.BurrowsWheeler` is ordered by `saOfString S`. -/
theorem bwtMatrix_termString_eq_map_rotate (S : List α) :
    bwtMatrix (termString S) = (saOfString S).map ((termString S).rotate ·) := by
  have hsa := isSuffixArray_saOfString S
  have hne := termString_ne_nil S
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact pairwise_bwtMatrix (termString S)
  · rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
    have hqa : (saOfString S)[a] ≤ S.length := by
      have := hsa.getElem_lt ha; rw [length_termString] at this; omega
    have hqb : (saOfString S)[b] ≤ S.length := by
      have := hsa.getElem_lt hb; rw [length_termString] at this; omega
    have hneq : (saOfString S)[a] ≠ (saOfString S)[b] := fun heq ↦
      Nat.ne_of_lt hab ((hsa.getElem_eq_getElem_iff ha hb).mp heq)
    have hlt := hsa.drop_lt_drop hab hb
    have hnp := termString_drop_ne_append_of_ne S hqa hqb hneq
    rw [List.rotate_eq_drop_append_take (by simp; omega),
      List.rotate_eq_drop_append_take (by simp; omega)]
    exact le_of_lt (list_append_lt_append_of_lt_of_not_prefix hlt hnp _ _)
  · refine (bwtMatrix_perm (termString S)).trans ?_
    rw [cyclicPermutations_eq_map_rotate hne]
    exact hsa.perm.symm.map _

/-- **Equivalence with `Cslib`'s rotation-based BWT** (`main.tex:402`):
`BWT(S)` computed via `SA(S)` equals
`Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast (termString S)`. -/
theorem bwtOfString_eq_bwtLast (S : List α) :
    bwtOfString S = bwtLast (termString S) := by
  refine List.ext_getElem? fun i ↦ ?_
  rw [getElem?_bwtLast, bwtMatrix_termString_eq_map_rotate S]
  by_cases hi : i < S.length + 1
  · rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega), Option.bind_some,
      List.getElem_map, getElem_bwtOfString S hi]
    set p := (saOfString S)[i]'(by simp; omega)
    have hp : p ≤ S.length := by
      have := (isSuffixArray_saOfString S).getElem_lt (r := i) (by simp; omega)
      rw [length_termString] at this; omega
    rw [List.getLast?_eq_getElem?, List.length_rotate, length_termString, Nat.add_sub_cancel,
      List.getElem?_rotate (by simp), length_termString,
      List.getElem?_eq_getElem (by
        rw [length_termString]
        exact Nat.mod_lt _ (Nat.succ_pos S.length))]
    congr 1
    rcases Nat.eq_zero_or_pos p with hp0 | hppos
    · simp only [hp0, Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_succ_self S.length),
        getElem_termString_length, Nat.cast_zero, zero_sub, charAtInt_neg_one]
    · have hmod : (S.length + p) % (S.length + 1) = p - 1 := by
        have h1 : S.length + p = (p - 1) + (S.length + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hcast : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by omega
      simp only [hmod]
      rw [hcast, charAtInt_of_nat_lt S (by omega), getElem_termString_lt S (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega),
      Option.bind_none]

/-- Starting offset of document `d` inside `concatMulti W = W 0 ++ ⋯ ++ W (l - 1)`. -/
def docOffset {β : Type*} {l : ℕ} (W : Fin l → List β) (d : Fin l) : ℕ :=
  ∑ d' ∈ Finset.univ.filter (· < d), (W d').length

private theorem flatMap_finRange_split {β : Type*} {l : ℕ} (W : Fin l → List β) (d : Fin l) :
    concatMulti W =
      ((List.finRange l).take d.val).flatMap W ++ W d ++
        ((List.finRange l).drop (d.val + 1)).flatMap W := by
  have hfin : List.finRange l =
      (List.finRange l).take d.val ++ d :: (List.finRange l).drop (d.val + 1) := by
    have h1 := (List.take_append_drop d.val (List.finRange l)).symm
    have h2 : (List.finRange l).drop d.val = d :: (List.finRange l).drop (d.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [d.isLt])]
      simp
    rw [h2] at h1
    exact h1
  rw [concatMulti_eq_flatMap]
  conv_lhs => rw [hfin]
  simp [List.flatMap_append, List.append_assoc]

private theorem length_take_flatMap_eq_docOffset {β : Type*} {l : ℕ} (W : Fin l → List β)
    (d : Fin l) :
    (((List.finRange l).take d.val).flatMap W).length = docOffset W d := by
  rw [List.length_flatMap, docOffset]
  have hnodup : ((List.finRange l).take d.val).Nodup :=
    (List.nodup_finRange l).sublist (List.take_sublist _ _)
  rw [← List.sum_toFinset _ hnodup]
  congr 1
  ext x
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take, List.length_finRange] at hi
    rw [List.getElem_take, List.getElem_finRange]
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hi (Nat.min_le_left _ _))
  · intro hx
    rw [List.mem_iff_getElem]
    refine ⟨x.val, ?_, ?_⟩
    · rw [List.length_take, List.length_finRange]
      exact lt_min hx x.isLt
    · simp

private theorem drop_concatMulti_docOffset {β : Type*} {l : ℕ} (W : Fin l → List β)
    (d : Fin l) {p : ℕ} (hp : p ≤ (W d).length) :
    (concatMulti W).drop (docOffset W d + p) =
      (W d).drop p ++ ((List.finRange l).drop (d.val + 1)).flatMap W := by
  rw [flatMap_finRange_split W d, List.append_assoc, List.drop_append]
  have hlen := length_take_flatMap_eq_docOffset W d
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hlen, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length hp]

private theorem docOffset_add_lt_length {β : Type*} {l : ℕ} (W : Fin l → List β)
    {d : Fin l} {p : ℕ} (hp : p < (W d).length) :
    docOffset W d + p < (concatMulti W).length := by
  have hsplit := congrArg List.length (flatMap_finRange_split W d)
  simp only [List.length_append, length_take_flatMap_eq_docOffset] at hsplit
  omega

private theorem getElem_concatMulti_docOffset {β : Type*} {l : ℕ} (W : Fin l → List β)
    {d : Fin l} {p : ℕ} (hp : p < (W d).length) :
    (concatMulti W)[docOffset W d + p]'(docOffset_add_lt_length W hp) = (W d)[p]'hp := by
  have hdrop := drop_concatMulti_docOffset W d (le_of_lt hp)
  have h1 := congrArg (fun l ↦ l[0]?) hdrop
  rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (docOffset_add_lt_length W hp),
    List.getElem?_append_left (by simp; omega), List.getElem?_drop, Nat.add_zero,
    List.getElem?_eq_getElem hp] at h1
  exact Option.some.inj h1

private theorem docOffset_injective_on {β : Type*} {l : ℕ} (W : Fin l → List β)
    {x y : Fin l × ℕ} (hx : x ∈ allDocPositions W) (hy : y ∈ allDocPositions W)
    (heq : docOffset W x.1 + x.2 = docOffset W y.1 + y.2) : x = y := by
  rw [mem_allDocPositions_iff] at hx hy
  have hstep : ∀ a b : Fin l, a < b → docOffset W a + (W a).length ≤ docOffset W b := by
    intro a b hab
    have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hza
      · exact hab
      · exact lt_trans hza hab
    have hnot : a ∉ Finset.univ.filter (· < a) := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := fun z ↦ (W z).length) hsub
    rw [Finset.sum_insert hnot] at hsum
    simp only [docOffset]
    omega
  rcases lt_trichotomy x.1 y.1 with hlt | hd | hgt
  · have := hstep x.1 y.1 hlt; omega
  · rcases x with ⟨dx, px⟩; rcases y with ⟨dy, py⟩
    dsimp only at hd heq; subst hd
    have : px = py := by omega
    subst this; rfl
  · have := hstep y.1 x.1 hgt; omega

private theorem docOffset_succ_eq {β : Type*} {l : ℕ} (W : Fin l → List β)
    {d : ℕ} (hd : d + 1 < l) :
    docOffset W ⟨d + 1, hd⟩ = docOffset W ⟨d, by omega⟩ + (W ⟨d, by omega⟩).length := by
  have hfilt : Finset.univ.filter (· < (⟨d + 1, hd⟩ : Fin l)) =
      insert ⟨d, by omega⟩ (Finset.univ.filter (· < (⟨d, by omega⟩ : Fin l))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hnot : (⟨d, by omega⟩ : Fin l) ∉ Finset.univ.filter (· < (⟨d, by omega⟩ : Fin l)) := by
    simp
  rw [docOffset, hfilt, Finset.sum_insert hnot, docOffset, Nat.add_comm]

/-- The sorted rotation matrix of `concatMulti (termPartWord S hk)` is ordered by
`multiSuffixArray (termPartWord S hk)` via `docOffset`. -/
theorem bwtMatrix_concatMulti_eq_map_rotate (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    bwtMatrix (concatMulti (termPartWord S hk)) =
      (multiSuffixArray (termPartWord S hk)).map fun x ↦
        (concatMulti (termPartWord S hk)).rotate (docOffset (termPartWord S hk) x.1 + x.2) := by
  set W' := termPartWord S hk
  set C := concatMulti W'
  have hCne : C ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_concatMulti] at hlen
    simp only [W', length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, List.length_nil] at hlen
    omega
  have hmsa := isMultiSuffixArray_multiSuffixArray W' (termPartWord_suffixes_distinct S hk)
  have hperm_pos : (multiSuffixArray W').Perm (allDocPositions W') := by
    simpa [zip_docArray_sufArray] using hmsa.perm
  have hperm_range : ((multiSuffixArray W').map fun x ↦ docOffset W' x.1 + x.2).Perm
      (List.range C.length) := by
    have hnodup : ((multiSuffixArray W').map fun x ↦ docOffset W' x.1 + x.2).Nodup :=
      (hperm_pos.nodup_iff.mpr (nodup_allDocPositions W')).map_on fun x hx y hy heq ↦
        docOffset_injective_on W' (hperm_pos.subset hx) (hperm_pos.subset hy) heq
    have hsub : ∀ p ∈ (multiSuffixArray W').map fun x ↦ docOffset W' x.1 + x.2,
        p ∈ List.range C.length := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range]
      exact docOffset_add_lt_length W' ((mem_allDocPositions_iff W' x).mp (hperm_pos.subset hx))
    have hlen : (List.range C.length).length ≤
        ((multiSuffixArray W').map fun x ↦ docOffset W' x.1 + x.2).length := by
      simp only [List.length_range, List.length_map, length_multiSuffixArray, C, length_concatMulti,
        le_refl]
    exact (List.subperm_of_subset hnodup hsub).perm_of_length_le hlen
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact pairwise_bwtMatrix C
  · rw [List.pairwise_map]
    have hsorted : (multiSuffixArray W').Pairwise fun x y ↦ (W' x.1).drop x.2 < (W' y.1).drop y.2 :=
      by simpa [zip_docArray_sufArray] using hmsa.sorted
    refine hsorted.imp_of_mem fun {x y} hx hy hlt ↦ ?_
    have hxmem := hperm_pos.subset hx
    have hymem := hperm_pos.subset hy
    have hne : x ≠ y := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    have hnp := termPartWord_drop_ne_append_of_ne S hk hxmem hymem hne
    have hxlt := docOffset_add_lt_length W' ((mem_allDocPositions_iff W' x).mp hxmem)
    have hylt := docOffset_add_lt_length W' ((mem_allDocPositions_iff W' y).mp hymem)
    rw [List.rotate_eq_drop_append_take (le_of_lt hxlt),
      List.rotate_eq_drop_append_take (le_of_lt hylt),
      drop_concatMulti_docOffset W' x.1 (le_of_lt ((mem_allDocPositions_iff W' x).mp hxmem)),
      drop_concatMulti_docOffset W' y.1 (le_of_lt ((mem_allDocPositions_iff W' y).mp hymem)),
      List.append_assoc, List.append_assoc]
    exact le_of_lt (list_append_lt_append_of_lt_of_not_prefix hlt hnp _ _)
  · refine (bwtMatrix_perm C).trans ?_
    rw [cyclicPermutations_eq_map_rotate hCne]
    simpa [List.map_map, Function.comp_def] using hperm_range.symm.map (C.rotate ·)

/-- **Equivalence of `multiBwt` with `Cslib`'s `bwtLast` on the concatenated words `W'`**
(`main.tex:325`, `main.tex:362`):
Collapsing `#_i` to `#` in `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast (concatMulti W')`
gives exactly `multiBwt S hk`. -/
theorem multiBwt_eq_map_collapseHash_bwtLast_concat (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    multiBwt S hk = (bwtLast (concatMulti (termPartWord S hk))).map collapseHash := by
  set W' := termPartWord S hk
  set C := concatMulti W'
  have hClen : C.length = S.length + 1 + (k + 1) := by
    rw [length_concatMulti]
    simp only [W', length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hCpos : 0 < C.length := by omega
  refine List.ext_getElem? fun i ↦ ?_
  rw [List.getElem?_map, getElem?_bwtLast, bwtMatrix_concatMulti_eq_map_rotate S hk]
  by_cases hi : i < S.length + 1 + (k + 1)
  · rw [List.getElem?_eq_getElem (by simp [hi]),
      List.getElem?_eq_getElem (by
        rw [List.length_map, length_multiSuffixArray]
        simp only [length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact hi),
      Option.bind_some, List.getElem_map]
    set x := (multiSuffixArray W')[i]'(by
      rw [length_multiSuffixArray]
      simp only [W', length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact hi)
    have hxmem : x ∈ allDocPositions W' := by
      have hperm : (multiSuffixArray W').Perm (allDocPositions W') :=
        by simpa [zip_docArray_sufArray] using
          (isMultiSuffixArray_multiSuffixArray W' (termPartWord_suffixes_distinct S hk)).perm
      exact hperm.subset (List.getElem_mem _)
    have hxlt : x.2 < (W' x.1).length := (mem_allDocPositions_iff W' x).mp hxmem
    have hpos_lt : docOffset W' x.1 + x.2 < C.length := docOffset_add_lt_length W' hxlt
    rw [List.getLast?_eq_getElem?, List.length_rotate,
      List.getElem?_rotate (Nat.sub_lt hCpos Nat.zero_lt_one),
      List.getElem?_eq_getElem (Nat.mod_lt _ hCpos), Option.map_some]
    congr 1
    rw [getElem_multiBwt S hk hi, getElem_multiBwtRaw]
    have hx1 : (docArray W')[i]'(by
        rw [length_docArray]
        simp only [W', length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact hi) = x.1 := getElem_docArray W' _
    have hx2 : (sufArray W')[i]'(by
        rw [length_sufArray]
        simp only [W', length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact hi) = x.2 := getElem_sufArray W' _
    change collapseHash (prevCharInWord (W' ((docArray W')[i]'_)) ((sufArray W')[i]'_) _) =
      collapseHash (C[(C.length - 1 + (docOffset W' x.1 + x.2)) % C.length]'_)
    simp only [hx1, hx2]
    rcases Nat.eq_zero_or_pos x.2 with hx0 | hxpos
    · -- `x.2 = 0`: preceding cyclic char in `W' x.1` is `#_{x.1}`, and in `C` is `#_{x.1 - 1}`
      -- (wrapping to `#_k` when `x.1 = 0`); both collapse to `.hash`.
      rw [hx0, prevCharInWord_zero]
      have hlhs : collapseHash ((W' x.1)[(W' x.1).length - 1]'(by simp [W'])) = BwtChar.hash := by
        simp [W']
      rw [hlhs]
      rcases Nat.eq_zero_or_pos x.1.val with hd0 | hdpos
      · have hdom0 : docOffset W' x.1 = 0 := by
          rw [docOffset]
          have hfilt : Finset.univ.filter (· < x.1) = ∅ := by
            ext z; simp [Fin.lt_def, hd0]
          rw [hfilt, Finset.sum_empty]
        have hmod : (C.length - 1 + (docOffset W' x.1 + 0)) % C.length = C.length - 1 := by
          rw [hdom0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        have hlast : C.length - 1 =
            docOffset W' ⟨k, Nat.lt_succ_self k⟩ + wordLen S hk ⟨k, Nat.lt_succ_self k⟩ := by
          have hsp : C.length =
              (((List.finRange (k + 1)).take k).flatMap W' ++ W' ⟨k, Nat.lt_succ_self k⟩ ++
                ((List.finRange (k + 1)).drop (k + 1)).flatMap W').length :=
            congrArg List.length (flatMap_finRange_split W' ⟨k, Nat.lt_succ_self k⟩)
          have htake := length_take_flatMap_eq_docOffset W' ⟨k, Nat.lt_succ_self k⟩
          have hwlen : (W' ⟨k, Nat.lt_succ_self k⟩).length =
              wordLen S hk ⟨k, Nat.lt_succ_self k⟩ + 1 := length_termPartWord S hk _
          simp only [List.length_append, htake, hwlen,
            List.drop_eq_nil_of_le (by simp : (List.finRange (k + 1)).length ≤ k + 1),
            List.flatMap_nil, List.length_nil, Nat.add_zero] at hsp
          omega
        simp only [hmod]
        simp only [hlast]
        rw [getElem_concatMulti_docOffset W' (d := ⟨k, Nat.lt_succ_self k⟩)
          (p := wordLen S hk ⟨k, Nat.lt_succ_self k⟩) (by simp [W']),
          show (W' ⟨k, Nat.lt_succ_self k⟩)[wordLen S hk ⟨k, Nat.lt_succ_self k⟩]'(by simp [W']) =
            .hash ⟨k, Nat.lt_succ_self k⟩ from getElem_termPartWord_last S hk _,
          collapseHash_hash]
      · have hdlt : x.1.val - 1 + 1 < k + 1 := by omega
        have hsucc := docOffset_succ_eq W' (d := x.1.val - 1) hdlt
        have hfin : (⟨x.1.val - 1 + 1, hdlt⟩ : Fin (k + 1)) = x.1 :=
          Fin.ext (Nat.sub_add_cancel hdpos)
        rw [hfin] at hsucc
        have hwlen : (W' ⟨x.1.val - 1, by omega⟩).length =
            wordLen S hk ⟨x.1.val - 1, by omega⟩ + 1 := length_termPartWord S hk _
        have hpos_pos : 0 < docOffset W' x.1 := by rw [hsucc, hwlen]; omega
        have hmod : (C.length - 1 + (docOffset W' x.1 + 0)) % C.length =
            docOffset W' x.1 - 1 := by
          have h1 : C.length - 1 + (docOffset W' x.1 + 0) =
              (docOffset W' x.1 - 1) + C.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hprev : docOffset W' x.1 - 1 =
            docOffset W' ⟨x.1.val - 1, by omega⟩ + wordLen S hk ⟨x.1.val - 1, by omega⟩ := by
          rw [hsucc, hwlen]; omega
        simp only [hmod, hprev]
        rw [getElem_concatMulti_docOffset W' (d := ⟨x.1.val - 1, by omega⟩)
          (p := wordLen S hk ⟨x.1.val - 1, by omega⟩) (by simp [W']),
          show (W' ⟨x.1.val - 1, by omega⟩)[wordLen S hk ⟨x.1.val - 1, by omega⟩]'(by simp [W']) =
            .hash ⟨x.1.val - 1, by omega⟩ from getElem_termPartWord_last S hk _,
          collapseHash_hash]
    · -- `x.2 > 0`: preceding char in `C` is literally `(W' x.1)[x.2 - 1]`.
      rw [prevCharInWord_of_pos _ hxpos (le_of_lt hxlt) (by simp [W'])]
      have hmod : (C.length - 1 + (docOffset W' x.1 + x.2)) % C.length =
          docOffset W' x.1 + (x.2 - 1) := by
        have h1 : C.length - 1 + (docOffset W' x.1 + x.2) =
            (docOffset W' x.1 + (x.2 - 1)) + C.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      rw [getElem_concatMulti_docOffset W' (d := x.1) (p := x.2 - 1) (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by
        rw [List.length_map, length_multiSuffixArray]
        simp only [length_termPartWord, Finset.sum_add_distrib, sum_wordLen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega),
      Option.bind_none, Option.map_none]

/-- **Theorem 1 directly in terms of `Cslib`'s `bwtLast`**:
removing the `#`-run from `bwtLast (concatMulti W')` recovers `bwtLast (termString S)`. -/
theorem bwtLast_termString_eq_remove_hash_run (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    (bwtLast (termString S)).map embedTermBwt =
      ((bwtLast (concatMulti (termPartWord S hk))).map collapseHash).take (k + 1) ++
        ((bwtLast (concatMulti (termPartWord S hk))).map collapseHash).drop (2 * (k + 1)) := by
  rw [← bwtOfString_eq_bwtLast, ← multiBwt_eq_map_collapseHash_bwtLast_concat S hk]
  exact bwtOfString_eq_remove_hash_run S hk

end CslibBridge

section EdgeCasesAndNotes

variable {α : Type*} [LinearOrder α]

/-- **Edge case `k = 0`** (`main.tex:428`):
When `k = 0`, `PSA(S) = [n]`, `Ω(0) = -1`, and the unique word `W_0 = S[-1, n - 1]` is the
first right rotation `⊥ :: S.map WithBot.some` of `termString S`. -/
theorem partition_zero_word (S : List α) :
    partWord S (Nat.zero_le S.length) ⟨0, Nat.zero_lt_one⟩ = ⊥ :: S.map WithBot.some := by
  have hom : omegaPred S (Nat.zero_le S.length) ⟨0, Nat.zero_lt_one⟩ = -1 := by
    rcases omegaPred_eq_neg_one_or_mem S (Nat.zero_le S.length) ⟨0, Nat.zero_lt_one⟩ with
      h | ⟨i, hi⟩
    · exact h
    · have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi0
      have hlt := omegaPred_lt_psaVal S (Nat.zero_le S.length) ⟨0, Nat.zero_lt_one⟩
      omega
  have hlen : wordLen S (Nat.zero_le S.length) ⟨0, Nat.zero_lt_one⟩ = S.length + 1 := by
    have hwc := wordLen_cast S (Nat.zero_le S.length) ⟨0, Nat.zero_lt_one⟩
    rw [psaVal_zero, hom] at hwc
    omega
  refine List.ext_getElem (by
      rw [length_partWord, hlen]
      simp) fun r hr1 hr2 ↦ ?_
  rw [length_partWord] at hr1
  rw [getElem_partWord S _ _ hr1, hom]
  cases r with
  | zero => simp [charAtInt_neg_one]
  | succ r =>
    have hidx : (-1 : ℤ) + ((r + 1 : ℕ) : ℤ) = (r : ℤ) := by omega
    rw [hidx, charAtInt_of_nat_lt S (by omega)]
    simp

/-- **Edge case `k = n`, word form** (`main.tex:430-437`):
When `k = n`, `PSA(S) = SA(S)`, each `Ω(i) = PSA(S)[i] - 1`, and `W_i = [BWT(S)[i]]` is the
single symbol `BWT(S)[i]`. -/
theorem partition_full_word (S : List α) (i : Fin (S.length + 1)) :
    partWord S le_rfl i = [(bwtOfString S)[i.val]'(by simp [i.isLt])] := by
  have hom : omegaPred S le_rfl i = (psaVal S le_rfl i : ℤ) - 1 := by
    have hlt := omegaPred_lt_psaVal S le_rfl i
    have hge : (psaVal S le_rfl i : ℤ) - 1 ≤ omegaPred S le_rfl i := by
      rcases Nat.eq_zero_or_pos (psaVal S le_rfl i) with h0 | hpos
      · rw [h0]
        simpa using neg_one_le_omegaPred S le_rfl i
      · have hprev : psaVal S le_rfl i - 1 < S.length + 1 := by
          have := psaVal_le_length S le_rfl i; omega
        obtain ⟨r, hr, hreq⟩ := (isSuffixArray_saOfString S).exists_getElem_eq
          (i := psaVal S le_rfl i - 1) (by simp; omega)
        rw [length_saOfString] at hr
        have hpsa_r : psaVal S le_rfl ⟨r, hr⟩ = psaVal S le_rfl i - 1 := by
          rw [psaVal_eq_getElem_saOfString, hreq]
        have hle := psaVal_le_omegaPred_of_lt S le_rfl (i := ⟨r, hr⟩) (j := i)
          (by rw [hpsa_r]; exact Nat.sub_lt hpos Nat.zero_lt_one)
        have hcast : (psaVal S le_rfl ⟨r, hr⟩ : ℤ) = (psaVal S le_rfl i : ℤ) - 1 := by
          rw [hpsa_r]; omega
        omega
    omega
  have hlen : wordLen S le_rfl i = 1 := by
    have hwc := wordLen_cast S le_rfl i
    rw [hom] at hwc
    omega
  refine List.ext_getElem (by simp [hlen]) fun r hr1 _ ↦ ?_
  rw [length_partWord, hlen] at hr1
  have hr0 : r = 0 := by omega
  subst hr0
  rw [getElem_partWord S _ _ (by omega), hom, Nat.cast_zero, add_zero,
    psaVal_eq_getElem_saOfString, getElem_bwtOfString S i.isLt]
  simp

/-- **Edge case `k = n`, BWT form** (`main.tex:438`, repaired from `#^n` to `#^(n + 1)`):
When `k = n`, `BWT(W) = BWT(S) ++ #^(n + 1)`. -/
theorem multiBwt_partition_full (S : List α) :
    multiBwt S le_rfl =
      (bwtOfString S).map embedTermBwt ++ List.replicate (S.length + 1) BwtChar.hash := by
  have h := multiBwt_eq_append_replicate_hash S le_rfl
  rw [List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp), List.append_nil] at h
  exact h

/-- **Formalization note counterexample (1)**:
Under the Preliminaries convention (`main.tex:394-396`) where `S` has `n` alphabet symbols plus
appended sentinel `$` (total length `n + 1`), the literal formula `m = n + l` in Theorem 1
(`main.tex:442`) and Theorem 2 (`main.tex:708`) is strictly short by `1`: on `S = [0]` (`n = 1`,
`k = 0`, `l = 1`), `|BWT(W)| = 3 ≠ 2 = n + l`, and taking
`BWT(W)[0, l - 1] ++ BWT(W)[2l, n + l - 1]` fails to equal `BWT(S)`. -/
theorem literal_length_formula_counterexample :
    ∃ (S : List ℕ) (k : ℕ) (hk : k ≤ S.length),
      let l := k + 1
      let mLit := S.length + l
      (multiBwt S hk).length ≠ mLit ∧
        (multiBwt S hk).take l ++ ((multiBwt S hk).take mLit).drop (2 * l) ≠
          (bwtOfString S).map embedTermBwt := by
  refine ⟨[0], 0, Nat.zero_le 1, ?_, ?_⟩
  · simp
  · intro hEq
    have hlen := congrArg List.length hEq
    simp at hlen

/-- **Formalization note counterexample (2)**:
For the edge case `k = n` (`main.tex:438`), the literal formula `BWT(W) = BWT(S) ++ #^n` is
short by one `#`: on `S = [0]` (`n = 1`), `BWT(W)` has `n + 1 = 2` `#`-symbols, not `1`. -/
theorem literal_full_hash_count_counterexample :
    ∃ S : List ℕ,
      multiBwt S le_rfl ≠
        (bwtOfString S).map embedTermBwt ++ List.replicate S.length BwtChar.hash := by
  refine ⟨[0], ?_⟩
  intro hEq
  have hlen := congrArg List.length hEq
  simp at hlen

/-- **Non-vacuity concrete witness** on a nontrivial multi-word partition (`n = 4`, `k = 2`,
`l = 3`, string `S = [1, 0, 0, 1]` over `ℕ`, modeling `CAACA$`, `m = 5 + 3 = 8`):
confirms `|SA(W)| = |DA(W)| = |BWT(W)| = 8`, exact `#`-run removal recovering
`bwtLast (termString S)`, and agreement with `Cslib`'s `bwtLast` on `concatMulti`. -/
theorem partition_nonvacuity_witness :
    ∃ (S : List ℕ) (k : ℕ) (hk : k ≤ S.length),
      S.length = 4 ∧ k = 2 ∧
      (sufArray (termPartWord S hk)).length = 8 ∧
      (docArray (termPartWord S hk)).length = 8 ∧
      (multiBwt S hk).length = 8 ∧
      (bwtLast (termString S)).map embedTermBwt =
        (multiBwt S hk).take 3 ++ (multiBwt S hk).drop 6 ∧
      multiBwt S hk = (bwtLast (concatMulti (termPartWord S hk))).map collapseHash := by
  refine ⟨[1, 0, 0, 1], 2, by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [length_sufArray_partition]; decide
  · rw [length_docArray_partition]; decide
  · simp
  · rw [← bwtOfString_eq_bwtLast]
    exact bwtOfString_eq_remove_hash_run [1, 0, 0, 1] (by decide)
  · exact multiBwt_eq_map_collapseHash_bwtLast_concat [1, 0, 0, 1] (by decide)

end EdgeCasesAndNotes

end Papers.arxiv_2406_10610
