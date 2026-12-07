module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2412_19503.BitSequenceCrystal
public import Papers.arxiv_2412_19503.KostkaHookFormula
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# Two-Column Standard Tableaux, Charge, and Box–Ball Involution

Formalization of Appendix A Part 2 (`\label{secA}`, lines 1681–1724) of Taichiro Takagi, *A
polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant in
integer partitions* (`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2412_19503.bitSeqZeroEquivSYT`,
  `Papers.arxiv_2412_19503.colIndex_bitSeqZeroEquivSYT`,
  `Papers.arxiv_2412_19503.eq_bitSeqZeroEquivSYT_of_colIndex`,
  `Papers.arxiv_2412_19503.sytLetterIndex`, `Papers.arxiv_2412_19503.sytCharge`,
  `Papers.arxiv_2412_19503.sytLetterIndex_bitSeqZeroEquivSYT`,
  `Papers.arxiv_2412_19503.sytCharge_bitSeqZeroEquivSYT`: bijection $\eta \mapsto T(\eta)$
  between $\mathcal{H}^{(0)}(L, s)$ and standard Young tableaux of shape $2^s 1^{L - 2s}$,
  Lascoux–Schützenberger index/charge, and Nakayashiki–Yamada winding formulas.
- `Papers.arxiv_2412_19503.bitRev`, `Papers.arxiv_2412_19503.bbsStepList`,
  `Papers.arxiv_2412_19503.bbsEvolve`, `Papers.arxiv_2412_19503.bbsSigmaRaw`,
  `Papers.arxiv_2412_19503.bbsSigma`, `Papers.arxiv_2412_19503.bbsSigma_involutive`,
  `Papers.arxiv_2412_19503.bbsSigmaEquiv`, `Papers.arxiv_2412_19503.appendixA_bbs_examples`,
  `Papers.arxiv_2412_19503.sytCharge_bitSeqZeroEquivSYT_eq_bitEnergy_bbsSigma`,
  `Papers.arxiv_2412_19503.kostkaFoulkes_twoColPartition_eq_sum_sytCharge`,
  `Papers.arxiv_2412_19503.kostkaFoulkes_twoColPartition_charge_energy_chain`: Box–Ball System
  involution $\sigma$, worked examples, $c(T(\eta)) = E(\sigma(\eta))$, and Kostka identity chain.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`,
  Appendix A `\label{secA}`, lines 1681–1724):
  - Two-column SYT bijection (`lines 1688–1694`): `bitSeqZeroEquivSYT`,
    `colIndex_bitSeqZeroEquivSYT`, `eq_bitSeqZeroEquivSYT_of_colIndex`.
  - Nakayashiki–Yamada winding & charge (`lines 1695–1706`): `sytLetterIndex`, `sytCharge`,
    `sytLetterIndex_bitSeqZeroEquivSYT`, `sytCharge_bitSeqZeroEquivSYT`.
  - Box–Ball System involution $\sigma$, examples, and Kostka chain (`lines 1707–1723`):
    `bitRev`, `bbsStepList`, `bbsEvolve`, `bbsSigma`, `bbsSigma_involutive`,
    `appendixA_bbs_examples`, `sytCharge_bitSeqZeroEquivSYT_eq_bitEnergy_bbsSigma`,
    `kostkaFoulkes_twoColPartition_eq_sum_sytCharge`,
    `kostkaFoulkes_twoColPartition_charge_energy_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open QAnalogue TauCeti YoungDiagram
open scoped Finset Polynomial

/-! ### 1. Two-Column SYT Bijection and Lascoux–Schützenberger / Nakayashiki–Yamada Charge -/

section TableauBijectionAndCharge

private def bitToColWord {L : ℕ} (η : Fin L → Bool) : List ℕ :=
  List.ofFn fun j : Fin L ↦ if η j then 1 else 0

private lemma take_succ_bitToColWord {L : ℕ} (η : Fin L → Bool) {k : ℕ} (hk : k < L) :
    (bitToColWord η).take (k + 1) = (bitToColWord η).take k ++ [if η ⟨k, hk⟩ then 1 else 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [bitToColWord, hk])]
  simp [bitToColWord]

private lemma filter_lt_succ_bool {L : ℕ} (η : Fin L → Bool) (b : Bool) {m : ℕ} (hm : m < L) :
    (Finset.univ.filter fun j : Fin L ↦ j.1 < m + 1 ∧ η j = b) =
      if η ⟨m, hm⟩ = b then insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin L ↦ j.1 < m ∧ η j = b)
      else Finset.univ.filter fun j : Fin L ↦ j.1 < m ∧ η j = b := by
  ext j; split_ifs with hb
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    refine ⟨fun ⟨hlt, hj⟩ ↦ ?_, fun h ↦ h.elim
      (fun heq ↦ by obtain rfl : j = ⟨m, hm⟩ := Fin.ext heq; exact ⟨Nat.lt_succ_self m, hb⟩)
      (fun ⟨h, hj⟩ ↦ ⟨Nat.lt_succ_of_lt h, hj⟩)⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨h, hj⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, hj⟩ ↦ ⟨?_, hj⟩, fun ⟨h, hj⟩ ↦ ⟨Nat.lt_succ_of_lt h, hj⟩⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | h
    · exact absurd hj hb
    · exact h

private lemma count_bitToColWord_take_bool {L : ℕ} (η : Fin L → Bool) (b : Bool) {k : ℕ}
    (hk : k ≤ L) :
    ((bitToColWord η).take k).count (if b then 1 else 0) =
      (Finset.univ.filter fun j : Fin L ↦ j.1 < k ∧ η j = b).card := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [take_succ_bitToColWord η hk, List.count_append, ih (by omega), filter_lt_succ_bool η b hk]
    have hnm : ⟨m, hk⟩ ∉ Finset.univ.filter (fun j : Fin L ↦ j.1 < m ∧ η j = b) := by simp
    cases hη : η ⟨m, hk⟩ <;> cases b <;> simp [Finset.card_insert_of_notMem, hnm]

private lemma pathEnc_eq_count_sub {L : ℕ} (η : Fin L → Bool) :
    ∀ {k : ℕ}, k ≤ L → pathEnc η k =
      (((bitToColWord η).take k).count 0 : ℤ) - (((bitToColWord η).take k).count 1 : ℤ)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pathEnc_succ η hk, pathEnc_eq_count_sub η (by omega), take_succ_bitToColWord η hk,
      List.count_append, List.count_append]
    cases η ⟨k, hk⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.count_singleton_self,
      show (List.count 1 [0] : ℕ) = 0 by decide, show (List.count 0 [1] : ℕ) = 0 by decide,
      Nat.add_zero, Nat.cast_add, Nat.cast_one] <;> omega

private lemma count_ge_two_take_bitToColWord {L : ℕ} (η : Fin L → Bool) (k i : ℕ) :
    ((bitToColWord η).take k).count (i + 2) = 0 := by
  rw [List.count_eq_zero]; intro hmem
  have hm := List.mem_of_mem_take hmem; rw [bitToColWord, List.mem_ofFn] at hm
  obtain ⟨j, hj⟩ := hm; cases hη : η j <;> simp_all

private lemma isLatticeWord_bitToColWord_iff {L : ℕ} (η : Fin L → Bool) :
    (bitToColWord η).IsLatticeWord ↔ epsilonOne η = 0 := by
  rw [List.isLatticeWord_iff, epsilonOne_eq_zero_iff]
  have hlen : (bitToColWord η).length = L := by simp [bitToColWord]
  refine ⟨fun hl k hk ↦ ?_, fun h0 p hp i ↦ ?_⟩
  · have h0 : ((bitToColWord η).take k).count 1 ≤ ((bitToColWord η).take k).count 0 :=
      hl _ (List.take_prefix k _) 0
    rw [pathEnc_eq_count_sub η hk]; omega
  · have hplen : p.length ≤ L := hlen ▸ hp.length_le
    rw [List.prefix_iff_eq_take.mp hp]
    rcases i with _ | i
    · have hk := h0 p.length hplen; rw [pathEnc_eq_count_sub η hplen] at hk
      change ((bitToColWord η).take p.length).count 1 ≤ _; omega
    · rw [count_ge_two_take_bitToColWord]; exact Nat.zero_le _

private lemma count_bitToColWord {L s : ℕ} (hs : 2 * s ≤ L) (η : BitSeq L s) (i : ℕ) :
    (bitToColWord η.1).count i = (ofPartition (twoColPartition L s hs)).transpose.rowLen i := by
  have htake : (bitToColWord η.1).take L = bitToColWord η.1 :=
    List.take_of_length_le (by simp [bitToColWord])
  rw [rowLen_transpose, colLen_ofPartition_twoColPartition, ← htake]
  have hw : (Finset.univ.filter fun j : Fin L ↦ j.1 < L ∧ η.1 j = true).card = s :=
    (by rw [bitWeight_def]; congr 1; ext j; simp : _ = bitWeight η.1).trans η.2
  rcases i with _ | _ | i
  · have hc0 := count_bitToColWord_take_bool η.1 false le_rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hc0 ⊢; rw [hc0]
    have hu : (Finset.univ.filter fun j : Fin L ↦ j.1 < L ∧ η.1 j = false) ∪
        (Finset.univ.filter fun j : Fin L ↦ j.1 < L ∧ η.1 j = true) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, j.2, true_and,
        iff_true]; cases η.1 j <;> simp
    have hd : Disjoint (Finset.univ.filter fun j : Fin L ↦ j.1 < L ∧ η.1 j = false)
        (Finset.univ.filter fun j : Fin L ↦ j.1 < L ∧ η.1 j = true) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
    have hsum := Finset.card_union_of_disjoint hd; rw [hu, Finset.card_fin] at hsum; omega
  · have hc1 := count_bitToColWord_take_bool η.1 true le_rfl
    simp only [↓reduceIte] at hc1 ⊢; exact hc1.trans hw
  · simp [count_ge_two_take_bitToColWord]

private lemma length_eq_count_zero_add_one : ∀ {l : List ℕ},
    (∀ x ∈ l, x = 0 ∨ x = 1) → l.length = l.count 0 + l.count 1
  | [], _ => by simp
  | a :: tl, h01 => by
    have htl := length_eq_count_zero_add_one (fun x hx ↦ h01 x (List.mem_cons_of_mem a hx))
    rcases h01 a List.mem_cons_self with rfl | rfl <;> simp [htl] <;> omega

private lemma colWord_mem_zero_or_one {L s : ℕ} {hs : 2 * s ≤ L}
    (r : {r : List ℕ // r.IsLatticeWord ∧
      ∀ i, r.count i = (ofPartition (twoColPartition L s hs)).transpose.rowLen i}) :
    (∀ x ∈ r.1, x = 0 ∨ x = 1) ∧ r.1.length = L := by
  have h01 : ∀ x ∈ r.1, x = 0 ∨ x = 1 := fun x hx ↦ by
    rcases x with _ | _ | m; · exact Or.inl rfl
    · exact Or.inr rfl
    · have hm := r.2.2 (m + 2)
      rw [rowLen_transpose, colLen_ofPartition_twoColPartition_add_two] at hm
      exact absurd hx (List.count_eq_zero.mp hm)
  have h0 := r.2.2 0; have h1 := r.2.2 1
  rw [rowLen_transpose, colLen_ofPartition_twoColPartition_zero] at h0
  rw [rowLen_transpose, colLen_ofPartition_twoColPartition_one] at h1
  exact ⟨h01, by have hp := length_eq_count_zero_add_one h01; omega⟩

private def colWordToRaw {L s : ℕ} {hs : 2 * s ≤ L}
    (r : {r : List ℕ // r.IsLatticeWord ∧
      ∀ i, r.count i = (ofPartition (twoColPartition L s hs)).transpose.rowLen i}) : Fin L → Bool :=
  fun j ↦ decide (r.1[j.1]'(j.2.trans_eq (colWord_mem_zero_or_one r).2.symm) = 1)

private lemma bitToColWord_colWordToRaw {L s : ℕ} {hs : 2 * s ≤ L}
    (r : {r : List ℕ // r.IsLatticeWord ∧
      ∀ i, r.count i = (ofPartition (twoColPartition L s hs)).transpose.rowLen i}) :
    bitToColWord (colWordToRaw r) = r.1 := by
  obtain ⟨h01, hlen⟩ := colWord_mem_zero_or_one r
  refine List.ext_getElem (by simp [bitToColWord, hlen]) fun k _ hk2 ↦ ?_
  simp only [bitToColWord, List.getElem_ofFn, colWordToRaw]
  rcases h01 r.1[k] (List.getElem_mem hk2) with h | h <;> simp [h]

private def bitSeqZeroEquivColWord {L s : ℕ} (hs : 2 * s ≤ L) :
    BitSeqEps L s 0 ≃ {r : List ℕ // r.IsLatticeWord ∧
      ∀ i, r.count i = (ofPartition (twoColPartition L s hs)).transpose.rowLen i} where
  toFun η := ⟨bitToColWord η.1.1, (isLatticeWord_bitToColWord_iff η.1.1).mpr η.2,
    count_bitToColWord hs η.1⟩
  invFun r := ⟨⟨colWordToRaw r, by
      have h1 := r.2.2 1
      rw [← bitToColWord_colWordToRaw r, rowLen_transpose,
        colLen_ofPartition_twoColPartition_one] at h1
      have ht := count_bitToColWord_take_bool (colWordToRaw r) true le_rfl
      simp only [↓reduceIte] at ht
      rw [List.take_of_length_le (by simp [bitToColWord]), h1] at ht
      rw [bitWeight_def]; exact (congrArg Finset.card (by ext j; simp)).trans ht.symm⟩,
    (isLatticeWord_bitToColWord_iff _).mp ((bitToColWord_colWordToRaw r) ▸ r.2.1)⟩
  left_inv η := by
    ext j; change decide ((bitToColWord η.1.1)[j.1]'(by simp [bitToColWord, j.2]) = 1) = η.1.1 j
    simp only [bitToColWord, List.getElem_ofFn]; cases η.1.1 j <;> simp
  right_inv r := Subtype.ext (bitToColWord_colWordToRaw r)

/-- Bijection $\eta \mapsto T(\eta)$ from $\mathcal{H}^{(0)}(L, s)$ onto standard Young tableaux of
two-column shape $\lambda = 2^s 1^{L - 2s}$ (`twoColPartition L s hs`), placing letter $j$ in
column `0` when $\eta_j = 0$ and in column `1` when $\eta_j = 1$ (Appendix A, lines 1688–1694). -/
noncomputable def bitSeqZeroEquivSYT {L s : ℕ} (hs : 2 * s ≤ L) :
    BitSeqEps L s 0 ≃ TauCeti.StandardYoungTableau (ofPartition (twoColPartition L s hs)) :=
  (bitSeqZeroEquivColWord hs).trans <|
    (StandardYoungTableau.latticeWordEquiv
      (ofPartition (twoColPartition L s hs)).transpose).symm.trans
      (StandardYoungTableau.transposeEquiv (ofPartition (twoColPartition L s hs))).symm

/-- Column characterization of `bitSeqZeroEquivSYT`: letter `j` lies in column `0` when
`η j = false` and in column `1` when `η j = true` (Appendix A, lines 1692–1694). -/
@[simp] theorem colIndex_bitSeqZeroEquivSYT {L s : ℕ} (hs : 2 * s ≤ L) (η : BitSeqEps L s 0)
    (j : Fin L) :
    YoungTableau.colIndex (bitSeqZeroEquivSYT hs η).toTableau
      (Fin.cast (card_ofPartition (twoColPartition L s hs)).symm j) =
      if η.1.1 j then 1 else 0 := by
  set D := ofPartition (twoColPartition L s hs)
  let U := (StandardYoungTableau.latticeWordEquiv D.transpose).symm (bitSeqZeroEquivColWord hs η)
  have hT : (bitSeqZeroEquivSYT hs η).transpose = U := by
    rw [← StandardYoungTableau.transposeEquiv_apply]
    exact (StandardYoungTableau.transposeEquiv D).apply_symm_apply U
  have hrw : U.rowWord = bitToColWord η.1.1 :=
    StandardYoungTableau.rowWord_latticeWordEquiv_symm (bitSeqZeroEquivColWord hs η)
  have hlen : U.rowWord.length = L := by rw [hrw]; simp [bitToColWord]
  have hget := StandardYoungTableau.getElem_rowWord U j.1 (j.2.trans_eq hlen.symm)
  have hget' : (bitToColWord η.1.1)[j.1]'(by simp [bitToColWord, j.2]) =
      YoungTableau.rowIndex U.toTableau ⟨j.1, by
        rw [YoungDiagram.card_transpose, card_ofPartition]; exact j.2⟩ := by simpa [hrw] using hget
  simp only [bitToColWord, List.getElem_ofFn, Fin.eta] at hget'
  rw [← hT, StandardYoungTableau.transpose_toTableau, YoungTableau.rowIndex_transpose] at hget'
  exact hget'.symm

/-- Uniqueness of `bitSeqZeroEquivSYT`: any standard Young tableau of shape $2^s 1^{L - 2s}$ whose
column assignment matches $\eta \in \mathcal{H}^{(0)}(L, s)$ equals `bitSeqZeroEquivSYT hs η`. -/
theorem eq_bitSeqZeroEquivSYT_of_colIndex {L s : ℕ} {hs : 2 * s ≤ L} {η : BitSeqEps L s 0}
    {T : TauCeti.StandardYoungTableau (ofPartition (twoColPartition L s hs))}
    (hcol : ∀ j : Fin L, YoungTableau.colIndex T.toTableau
      (Fin.cast (card_ofPartition (twoColPartition L s hs)).symm j) =
      if η.1.1 j then 1 else 0) :
    T = bitSeqZeroEquivSYT hs η := by
  set D := ofPartition (twoColPartition L s hs)
  apply (StandardYoungTableau.transposeEquiv D).injective
  apply StandardYoungTableau.rowIndex_injective; funext k
  simp only [StandardYoungTableau.transposeEquiv_apply, StandardYoungTableau.transpose_toTableau,
    YoungTableau.rowIndex_transpose]
  let j : Fin L := Fin.cast (card_ofPartition (twoColPartition L s hs))
    (Fin.cast (YoungDiagram.card_transpose D) k)
  have hk : Fin.cast (YoungDiagram.card_transpose D) k =
      Fin.cast (card_ofPartition (twoColPartition L s hs)).symm j := by simp [j]
  rw [hk, hcol j, colIndex_bitSeqZeroEquivSYT]

/-- Lascoux–Schützenberger index $\mathrm{ind}_T(k)$ of label `k` in a standard Young tableau `T`,
counting steps $j < k$ where label $j + 1$ lies weakly north of label $j$. -/
def sytLetterIndex {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) (k : Fin μ.card) : ℕ :=
  ((Finset.range k.1).filter fun j ↦ ∃ hj : j + 1 < μ.card,
    YoungTableau.rowIndex T.toTableau ⟨j + 1, hj⟩ ≤
      YoungTableau.rowIndex T.toTableau ⟨j, by omega⟩).card
theorem sytLetterIndex_def {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ)
    (k : Fin μ.card) :
    sytLetterIndex T k = ((Finset.range k.1).filter fun j ↦ ∃ hj : j + 1 < μ.card,
      YoungTableau.rowIndex T.toTableau ⟨j + 1, hj⟩ ≤
        YoungTableau.rowIndex T.toTableau ⟨j, by omega⟩).card := by rfl
@[simp, grind =] theorem sytLetterIndex_zero {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ)
    (h0 : 0 < μ.card) : sytLetterIndex T ⟨0, h0⟩ = 0 := by simp [sytLetterIndex_def]
theorem sytLetterIndex_succ {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) {k : ℕ}
    (hk : k + 1 < μ.card) :
    sytLetterIndex T ⟨k + 1, hk⟩ = sytLetterIndex T ⟨k, by omega⟩ +
      if YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩ ≤
          YoungTableau.rowIndex T.toTableau ⟨k, by omega⟩ then 1 else 0 := by
  rw [sytLetterIndex_def, sytLetterIndex_def, Finset.range_add_one, Finset.filter_insert]
  by_cases hle : YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩ ≤
      YoungTableau.rowIndex T.toTableau ⟨k, by omega⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk, hle⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ absurd h hle),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hle), add_zero]

/-- Lascoux–Schützenberger charge $c(T) = \sum_{k} \mathrm{ind}_T(k)$ of a standard Young tableau
`T` (Appendix A, lines 1684 and 1705). -/
def sytCharge {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) : ℕ :=
  ∑ k : Fin μ.card, sytLetterIndex T k
theorem sytCharge_def {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytCharge T = ∑ k : Fin μ.card, sytLetterIndex T k := by rfl

private lemma rowIndex_eq_card_lt_same_col {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ)
    (x : Fin μ.card) :
    YoungTableau.rowIndex T.toTableau x =
      (Finset.univ.filter fun y : Fin μ.card ↦
        y < x ∧ YoungTableau.colIndex T.toTableau y =
          YoungTableau.colIndex T.toTableau x).card := by
  set r := YoungTableau.rowIndex T.toTableau x; set c := YoungTableau.colIndex T.toTableau x
  have hrc : (r, c) ∈ μ := YoungTableau.rowIndex_colIndex_mem T.toTableau x
  symm; refine (Finset.card_bij (fun y _ ↦ YoungTableau.rowIndex T.toTableau y)
    (fun y hy ↦ Finset.mem_range.mpr ((T.lt_iff_rowIndex_lt (Finset.mem_filter.mp hy).2.2).mp
      (Finset.mem_filter.mp hy).2.1))
    (fun y₁ hy₁ y₂ hy₂ heq ↦ YoungTableau.rowIndex_colIndex_injective T.toTableau
      (Prod.ext heq ((Finset.mem_filter.mp hy₁).2.2.trans (Finset.mem_filter.mp hy₂).2.2.symm)))
    fun i hi ↦ ?_).trans (Finset.card_range r)
  let cell : ↥μ.cells := ⟨(i, c), (YoungDiagram.mem_cells _).mpr
    (μ.up_left_mem (Finset.mem_range.mp hi).le le_rfl hrc)⟩
  have hyr := YoungTableau.rowIndex_apply T.toTableau cell
  have hyc := YoungTableau.colIndex_apply T.toTableau cell
  exact ⟨T.toTableau cell, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (T.lt_iff_rowIndex_lt hyc).mpr (hyr.symm ▸ Finset.mem_range.mp hi), hyc⟩, hyr⟩

private lemma rowIndex_succ_le_iff_localH {L s : ℕ} (hs : 2 * s ≤ L) (η : BitSeqEps L s 0)
    {j : ℕ} (hj : j + 1 < L) :
    (if YoungTableau.rowIndex (bitSeqZeroEquivSYT hs η).toTableau
          ⟨j + 1, hj.trans_eq (card_ofPartition (twoColPartition L s hs)).symm⟩ ≤
        YoungTableau.rowIndex (bitSeqZeroEquivSYT hs η).toTableau
          ⟨j, (Nat.lt_succ_self j).trans (hj.trans_eq (card_ofPartition _).symm)⟩
      then 1 else 0) = localH (η.1.1 ⟨j, by omega⟩) (η.1.1 ⟨j + 1, hj⟩) := by
  set D := ofPartition (twoColPartition L s hs); set T := bitSeqZeroEquivSYT hs η
  have hcard : D.card = L := card_ofPartition (twoColPartition L s hs)
  let x : Fin D.card := Fin.cast hcard.symm ⟨j, by omega⟩
  let y : Fin D.card := Fin.cast hcard.symm ⟨j + 1, hj⟩
  change (if YoungTableau.rowIndex T.toTableau y ≤ YoungTableau.rowIndex T.toTableau x
    then 1 else 0) = _
  have hxy : x < y := by simp [x, y]
  have hcx := colIndex_bitSeqZeroEquivSYT hs η ⟨j, by omega⟩
  have hcy := colIndex_bitSeqZeroEquivSYT hs η ⟨j + 1, hj⟩
  by_cases hsame : η.1.1 ⟨j, by omega⟩ = η.1.1 ⟨j + 1, hj⟩
  · have hrlt := (T.lt_iff_rowIndex_lt (by rw [hcx, hcy, hsame])).mp hxy
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hrlt)), hsame, localH_def]
    cases η.1.1 ⟨j + 1, hj⟩ <;> simp
  · have hcard_col : ∀ (z : Fin L) (b : Bool),
        YoungTableau.colIndex T.toTableau (Fin.cast hcard.symm z) = (if b then 1 else 0) →
        YoungTableau.rowIndex T.toTableau (Fin.cast hcard.symm z) =
          (Finset.univ.filter fun t : Fin L ↦ t.1 < z.1 ∧ η.1.1 t = b).card := fun z b hcz ↦ by
      rw [rowIndex_eq_card_lt_same_col, hcz]
      refine Finset.card_bij (fun u _ ↦ Fin.cast hcard u) (fun u hu ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.cast_injective hcard h) fun t ht ↦ ?_
      · obtain ⟨hlt, hcu⟩ := (Finset.mem_filter.mp hu).2
        have hct := colIndex_bitSeqZeroEquivSYT hs η (Fin.cast hcard u)
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hct
        have hcu' := hct.symm.trans hcu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by
          cases hb1 : η.1.1 (Fin.cast hcard u) <;> cases b <;> simp_all⟩
      · obtain ⟨hlt, htb⟩ := (Finset.mem_filter.mp ht).2
        exact ⟨Fin.cast hcard.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by
          rw [colIndex_bitSeqZeroEquivSYT, htb]⟩, by simp⟩
    have hc0 := count_bitToColWord_take_bool η.1.1 false (by omega : j ≤ L)
    have hc1 := count_bitToColWord_take_bool η.1.1 true (by omega : j ≤ L)
    simp only [Bool.false_eq_true, ↓reduceIte] at hc0 hc1
    cases hj0 : η.1.1 ⟨j, by omega⟩ <;> cases hj1 : η.1.1 ⟨j + 1, hj⟩
    · exact absurd (hj0.trans hj1.symm) hsame
    · have hrx := hcard_col ⟨j, by omega⟩ false (by rw [hcx, hj0])
      have hry := hcard_col ⟨j + 1, hj⟩ true (by rw [hcy, hj1])
      dsimp only at hrx hry
      have hp := epsilonOne_eq_zero_iff.mp η.2 j (by omega)
      rw [pathEnc_eq_count_sub η.1.1 (by omega), hc0, hc1] at hp
      have hfilt := filter_lt_succ_bool η.1.1 true (by omega : j < L)
      simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hfilt
      rw [hry, hrx, hfilt, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), localH_false_true]
    · have hrx := hcard_col ⟨j, by omega⟩ true (by rw [hcx, hj0])
      have hry := hcard_col ⟨j + 1, hj⟩ false (by rw [hcy, hj1])
      dsimp only at hrx hry
      have hp := epsilonOne_eq_zero_iff.mp η.2 (j + 1) (by omega)
      rw [pathEnc_succ η.1.1 (by omega), hj0, pathEnc_eq_count_sub η.1.1 (by omega), hc0, hc1] at hp
      simp only [↓reduceIte] at hp
      have hfilt := filter_lt_succ_bool η.1.1 false (by omega : j < L)
      simp only [hj0, Bool.true_eq_false, ↓reduceIte] at hfilt
      rw [hry, hrx, hfilt, ite_eq_right_iff.mpr (fun h ↦ by omega), localH_true_left]
    · exact absurd (hj0.trans hj1.symm) hsame

/-- **Nakayashiki–Yamada winding formula** (`\cite[Theorem 4.2]{NY97}`, Appendix A, line 1699): for
$\eta \in \mathcal{H}^{(0)}(L, s)$, $\mathrm{ind}_{T(\eta)}(i) = \sum_{j = 0}^{i - 1}
H(\eta_j, \eta_{j + 1})$. -/
theorem sytLetterIndex_bitSeqZeroEquivSYT {L s : ℕ} (hs : 2 * s ≤ L) (η : BitSeqEps L s 0)
    (i : Fin L) :
    sytLetterIndex (bitSeqZeroEquivSYT hs η)
      (Fin.cast (card_ofPartition (twoColPartition L s hs)).symm i) =
      ∑ j : Fin i.1,
        localH (η.1.1 ⟨j.1, j.2.trans i.2⟩)
          (η.1.1 ⟨j.1 + 1, (Nat.succ_le_of_lt j.2).trans_lt i.2⟩) := by
  obtain ⟨m, hm⟩ := i; induction m with
  | zero => simp
  | succ k ih =>
    have hcard := card_ofPartition (twoColPartition L s hs)
    rw [show Fin.cast hcard.symm ⟨k + 1, hm⟩ = ⟨k + 1, hm.trans_eq hcard.symm⟩ from rfl,
      sytLetterIndex_succ, Fin.sum_univ_castSucc, rowIndex_succ_le_iff_localH hs η hm]
    exact congrArg (· + _) (ih (Nat.lt_of_succ_lt hm))

/-- Charge formula $c(T(\eta)) = \sum_{j = 1}^{L - 1} (L - j)\, H(\eta_j, \eta_{j + 1})$ for
two-column standard tableaux (Appendix A, line 1705). -/
theorem sytCharge_bitSeqZeroEquivSYT {L s : ℕ} (hs : 2 * s ≤ L) (η : BitSeqEps L s 0) :
    sytCharge (bitSeqZeroEquivSYT hs η) =
      ∑ j : Fin (L - 1),
        (L - 1 - j.1) * localH (η.1.1 ⟨j.1, by omega⟩) (η.1.1 ⟨j.1 + 1, by omega⟩) := by
  have hcard := card_ofPartition (twoColPartition L s hs)
  rw [sytCharge_def, ← Equiv.sum_comp (finCongr hcard.symm)]
  simp only [finCongr_apply, sytLetterIndex_bitSeqZeroEquivSYT]
  rcases L with _ | L; · exact Finset.sum_eq_zero fun i _ ↦ i.elim0
  simp only [Nat.add_sub_cancel]
  have hextend : ∀ i : Fin (L + 1),
      (∑ j : Fin i.1, localH (η.1.1 ⟨j.1, j.2.trans i.2⟩)
          (η.1.1 ⟨j.1 + 1, (Nat.succ_le_of_lt j.2).trans_lt i.2⟩)) =
      ∑ j : Fin L, if j.1 < i.1 then localH (η.1.1 ⟨j.1, by omega⟩) (η.1.1 ⟨j.1 + 1, by omega⟩)
        else 0 := fun i ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun j _ ↦ ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ i.2)⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  simp_rw [hextend]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]; congr 1
  exact (Finset.card_bij (fun i _ ↦ i.1 - (j.1 + 1))
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega))
    (fun k hk ↦ ⟨⟨j.1 + 1 + k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)).trans
    (Finset.card_range _)

end TableauBijectionAndCharge

/-! ### 2. Box–Ball System Time Evolution, Involution $\sigma$, and Kostka Identity Chain -/

section BoxBallInvolution

/-- Reversal $(\eta_L, \dots, \eta_1)$ of a bit sequence $\eta \in \{0, 1\}^L$. -/
def bitRev {L : ℕ} (η : Fin L → Bool) : Fin L → Bool := fun j ↦ η ⟨L - 1 - j.1, by omega⟩
@[simp, grind =] theorem bitRev_apply {L : ℕ} (η : Fin L → Bool) (j : Fin L) :
    bitRev η j = η ⟨L - 1 - j.1, by omega⟩ := by rfl
@[simp, grind =] theorem bitRev_bitRev {L : ℕ} (η : Fin L → Bool) : bitRev (bitRev η) = η := by
  funext j; simp only [bitRev_apply]; congr 1; ext; dsimp only; omega

/-- One-step carrier evolution of the infinite-capacity Box–Ball System on a list of bits with
initial carrier load `c`, returning `(output_bits, final_carrier_load)`. -/
def bbsStepList : ℕ → List Bool → List Bool × ℕ
  | c, [] => ([], c)
  | c, true :: bs => let res := bbsStepList (c + 1) bs; (false :: res.1, res.2)
  | 0, false :: bs => let res := bbsStepList 0 bs; (false :: res.1, res.2)
  | c + 1, false :: bs => let res := bbsStepList c bs; (true :: res.1, res.2)

@[simp] theorem bbsStepList_nil (c : ℕ) : bbsStepList c [] = ([], c) := by rfl
@[simp] theorem bbsStepList_cons_true (c : ℕ) (bs : List Bool) :
    bbsStepList c (true :: bs) =
      (false :: (bbsStepList (c + 1) bs).1, (bbsStepList (c + 1) bs).2) := by rfl
@[simp] theorem bbsStepList_cons_zero_false (bs : List Bool) :
    bbsStepList 0 (false :: bs) =
      (false :: (bbsStepList 0 bs).1, (bbsStepList 0 bs).2) := by rfl
@[simp] theorem bbsStepList_cons_succ_false (c : ℕ) (bs : List Bool) :
    bbsStepList (c + 1) (false :: bs) =
      (true :: (bbsStepList c bs).1, (bbsStepList c bs).2) := by rfl

private lemma length_bbsStepList : ∀ (c : ℕ) (w : List Bool), (bbsStepList c w).1.length = w.length
  | _, [] => rfl
  | c, true :: bs => by simp [bbsStepList, length_bbsStepList (c + 1) bs]
  | 0, false :: bs => by simp [bbsStepList, length_bbsStepList 0 bs]
  | c + 1, false :: bs => by simp [bbsStepList, length_bbsStepList c bs]

private lemma bbsStepList_append : ∀ (c : ℕ) (w₁ w₂ : List Bool),
    bbsStepList c (w₁ ++ w₂) = ((bbsStepList c w₁).1 ++ (bbsStepList (bbsStepList c w₁).2 w₂).1,
      (bbsStepList (bbsStepList c w₁).2 w₂).2)
  | _, [], _ => by simp [bbsStepList]
  | c, true :: bs, w₂ => by simp [bbsStepList, bbsStepList_append (c + 1) bs w₂]
  | 0, false :: bs, w₂ => by simp [bbsStepList, bbsStepList_append 0 bs w₂]
  | c + 1, false :: bs, w₂ => by simp [bbsStepList, bbsStepList_append c bs w₂]

private lemma count_true_add_snd_bbsStepList : ∀ (c : ℕ) (w : List Bool),
    (bbsStepList c w).1.count true + (bbsStepList c w).2 = c + w.count true
  | _, [] => by simp [bbsStepList]
  | c, true :: bs => by
    have ih := count_true_add_snd_bbsStepList (c + 1) bs
    simp only [bbsStepList, List.count_cons]; simp at *; omega
  | 0, false :: bs => by
    have ih := count_true_add_snd_bbsStepList 0 bs
    simp only [bbsStepList, List.count_cons]; simp at *; omega
  | c + 1, false :: bs => by
    have ih := count_true_add_snd_bbsStepList c bs
    simp only [bbsStepList, List.count_cons]; simp at *; omega

private lemma count_true_le_count_false_bbsStepList : ∀ (c : ℕ) (w : List Bool),
    w.count true ≤ (bbsStepList c w).1.count false
  | _, [] => by simp [bbsStepList]
  | c, true :: bs => by
    have ih := count_true_le_count_false_bbsStepList (c + 1) bs
    simp only [bbsStepList, List.count_cons]; simp at *; omega
  | 0, false :: bs => by
    have ih := count_true_le_count_false_bbsStepList 0 bs
    simp only [bbsStepList, List.count_cons]; simp at *; omega
  | c + 1, false :: bs => by
    have ih := count_true_le_count_false_bbsStepList c bs
    simp only [bbsStepList, List.count_cons]; simp at *; omega

private def IsBallotBoolList (u : List Bool) : Prop :=
  ∀ p, p <+: u → p.count true ≤ p.count false

private lemma isBallotBoolList_bbsStepList_zero (w : List Bool) :
    IsBallotBoolList (bbsStepList 0 w).1 := by
  rintro p ⟨q, hpq⟩
  have hk : p.length ≤ w.length := by
    have := congrArg List.length hpq; rw [List.length_append, length_bbsStepList] at this; omega
  have happ : (bbsStepList 0 w).1 = (bbsStepList 0 (w.take p.length)).1 ++
      (bbsStepList (bbsStepList 0 (w.take p.length)).2 (w.drop p.length)).1 := by
    conv_lhs => rw [← List.take_append_drop p.length w, bbsStepList_append]
  have hlen1 : (bbsStepList 0 (w.take p.length)).1.length = p.length := by
    rw [length_bbsStepList, List.length_take_of_le hk]
  have h1 := congrArg (List.take p.length) hpq
  rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, happ,
    List.take_append_of_le_length hlen1.ge, List.take_of_length_le hlen1.le] at h1
  rw [h1]
  have hc1 := count_true_add_snd_bbsStepList 0 (w.take p.length)
  have hc2 := count_true_le_count_false_bbsStepList 0 (w.take p.length); omega

private lemma snd_bbsStepList_eq_zero_iff : ∀ (w : List Bool) (c : ℕ),
    (bbsStepList c w).2 = 0 ↔
      (∀ s, s <:+ w → s.count true ≤ s.count false) ∧ c + w.count true ≤ w.count false
  | [], _ => by simp [bbsStepList]
  | true :: bs, c => by
    have hct : (true :: bs).count true = bs.count true + 1 := List.count_cons_self
    have hcf : (true :: bs).count false = bs.count false := by simp
    simp only [bbsStepList, snd_bbsStepList_eq_zero_iff bs (c + 1), List.suffix_cons_iff, hct, hcf]
    exact ⟨fun ⟨hs, hc⟩ ↦ ⟨fun s h ↦ h.elim (fun hr ↦ by subst hr; rw [hct, hcf]; omega) (hs s),
      by omega⟩, fun ⟨hs, hc⟩ ↦ ⟨fun s h ↦ hs s (Or.inr h), by omega⟩⟩
  | false :: bs, 0 => by
    have hct : (false :: bs).count true = bs.count true := by simp
    have hcf : (false :: bs).count false = bs.count false + 1 := List.count_cons_self
    simp only [bbsStepList, snd_bbsStepList_eq_zero_iff bs 0, List.suffix_cons_iff, hct, hcf,
      zero_add]
    exact ⟨fun ⟨hs, hc⟩ ↦ ⟨fun s h ↦ h.elim (fun hr ↦ by subst hr; rw [hct, hcf]; omega) (hs s),
      by omega⟩, fun ⟨hs, _⟩ ↦ ⟨fun s h ↦ hs s (Or.inr h), hs bs (Or.inr (List.suffix_refl bs))⟩⟩
  | false :: bs, c + 1 => by
    have hct : (false :: bs).count true = bs.count true := by simp
    have hcf : (false :: bs).count false = bs.count false + 1 := List.count_cons_self
    simp only [bbsStepList, snd_bbsStepList_eq_zero_iff bs c, List.suffix_cons_iff, hct, hcf]
    exact ⟨fun ⟨hs, hc⟩ ↦ ⟨fun s h ↦ h.elim (fun hr ↦ by subst hr; rw [hct, hcf]; omega) (hs s),
      by omega⟩, fun ⟨hs, hc⟩ ↦ ⟨fun s h ↦ hs s (Or.inr h), by omega⟩⟩

private lemma snd_bbsStepList_zero_reverse_eq_zero {u : List Bool} (hu : IsBallotBoolList u) :
    (bbsStepList 0 u.reverse).2 = 0 := by
  rw [snd_bbsStepList_eq_zero_iff, zero_add]
  have hsuf : ∀ s, s <:+ u.reverse → s.count true ≤ s.count false := by
    rintro s ⟨p, hps⟩
    have h := hu s.reverse ⟨p.reverse, by simpa using congrArg List.reverse hps⟩
    simpa [List.count_reverse] using h
  exact ⟨hsuf, hsuf u.reverse (List.suffix_refl _)⟩

private lemma bbsStepList_succ_of_prefix_bound : ∀ (w : List Bool) (k : ℕ),
    (∀ p, p <+: w → p.count false ≤ k + p.count true) →
      bbsStepList (k + 1) w = ((bbsStepList k w).1, (bbsStepList k w).2 + 1)
  | [], _, _ => rfl
  | true :: bs, k, h => by
    have ih := bbsStepList_succ_of_prefix_bound bs (k + 1) fun p hp ↦ by
      have hp' := h (true :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      simp only [List.count_cons] at hp'; simp at hp'; omega
    simp [bbsStepList, ih]
  | false :: bs, k, h => by
    have hp0 := h [false] ⟨bs, rfl⟩; simp at hp0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have ih := bbsStepList_succ_of_prefix_bound bs m fun p hp ↦ by
      have hp' := h (false :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      simp only [List.count_cons] at hp'; simp at hp'; omega
    simp [bbsStepList, ih]

private def sigmaBoolList (u : List Bool) : List Bool := (bbsStepList 0 u.reverse).1

private lemma length_sigmaBoolList (u : List Bool) : (sigmaBoolList u).length = u.length := by
  simp [sigmaBoolList, length_bbsStepList]

private lemma isBallotBoolList_sigmaBoolList (u : List Bool) :
    IsBallotBoolList (sigmaBoolList u) := isBallotBoolList_bbsStepList_zero u.reverse

private lemma count_true_sigmaBoolList {u : List Bool} (hu : IsBallotBoolList u) :
    (sigmaBoolList u).count true = u.count true := by
  have hc := count_true_add_snd_bbsStepList 0 u.reverse
  rwa [snd_bbsStepList_zero_reverse_eq_zero hu, add_zero, zero_add, List.count_reverse] at hc

private lemma count_false_sigmaBoolList {u : List Bool} (hu : IsBallotBoolList u) :
    (sigmaBoolList u).count false = u.count false := by
  have hl := length_sigmaBoolList u; have ht := count_true_sigmaBoolList hu
  have hsum : ∀ l : List Bool, l.length = l.count false + l.count true := fun l ↦ by
    induction l with | nil => simp | cons b tl ih => cases b <;> simp [ih] <;> omega
  rw [hsum, hsum, ht] at hl; omega

private lemma sigmaBoolList_append_of_ballot (u₁ : List Bool) {u₂ : List Bool}
    (hu₂ : IsBallotBoolList u₂) :
    sigmaBoolList (u₁ ++ u₂) = sigmaBoolList u₂ ++ sigmaBoolList u₁ := by
  simp only [sigmaBoolList, List.reverse_append, bbsStepList_append,
    snd_bbsStepList_zero_reverse_eq_zero hu₂]

private lemma sigmaBoolList_dyck_wrap {v : List Bool} (hv : IsBallotBoolList v)
    (heq : v.count true = v.count false) :
    sigmaBoolList ([false] ++ v ++ [true]) = [false] ++ sigmaBoolList v ++ [true] := by
  have hpre : ∀ p, p <+: v.reverse → p.count false ≤ 0 + p.count true := by
    rintro p ⟨s, hps⟩
    have hv_eq : s.reverse ++ p.reverse = v := by simpa using congrArg List.reverse hps
    have hs := hv s.reverse ⟨p.reverse, hv_eq⟩
    have hct := congrArg (List.count true) hv_eq; have hcf := congrArg (List.count false) hv_eq
    simp only [List.count_append, List.count_reverse] at hs hct hcf; omega
  have h1 := bbsStepList_succ_of_prefix_bound v.reverse 0 hpre
  rw [zero_add, snd_bbsStepList_zero_reverse_eq_zero hv, zero_add] at h1
  unfold sigmaBoolList; rw [show ([false] ++ v ++ [true]).reverse = true :: (v.reverse ++ [false])
    by simp]; simp only [bbsStepList, bbsStepList_append, h1, List.cons_append, List.nil_append]

private lemma ballot_singleton_false : IsBallotBoolList [false] := by
  rintro (_ | ⟨x, xs⟩) ⟨q, hq⟩; · simp
  simp only [List.cons_append, List.cons.injEq] at hq; obtain ⟨rfl, hq'⟩ := hq
  rw [(List.append_eq_nil_iff.mp hq').1]; simp

private lemma ballot_decomp {u : List Bool} (hu : IsBallotBoolList u) (hne : u ≠ []) :
    u = [false] ∨
      (∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁ ≠ [] ∧ u₂ ≠ [] ∧ IsBallotBoolList u₁ ∧ IsBallotBoolList u₂) ∨
      (∃ v, u = [false] ++ v ++ [true] ∧ IsBallotBoolList v ∧ v.count true = v.count false) := by
  rcases u with _ | ⟨b, u'⟩; · exact absurd rfl hne
  have hb : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hu [true] ⟨u', rfl⟩) (by decide)
  subst hb; rcases eq_or_ne u' [] with rfl | hne'; · exact Or.inl rfl
  by_cases hbal' : IsBallotBoolList u'
  · exact Or.inr (Or.inl ⟨[false], u', rfl, by simp, hne', ballot_singleton_false, hbal'⟩)
  have hex : ∃ k ∈ Finset.range (u'.length + 1),
      (u'.take k).count false < (u'.take k).count true := by
    by_contra hall; apply hbal'; rintro p hp; have := hp.length_le
    rw [List.prefix_iff_eq_take.mp hp]; by_contra hlt
    exact hall ⟨p.length, Finset.mem_range.mpr (by omega), not_le.mp hlt⟩
  let S := (Finset.range (u'.length + 1)).filter fun k ↦
    (u'.take k).count false < (u'.take k).count true
  have hSne : S.Nonempty := let ⟨k, hk1, hk2⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
  let k₀ := S.min' hSne
  have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  have hk₀_le : k₀ ≤ u'.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem.1)
  have hk₀_pos : 0 < k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hp; · have h := hk₀_mem.2; simp [k₀, h0] at h
    · exact hp
  let v := u'.take (k₀ - 1)
  have hmin : ∀ m < k₀, (u'.take m).count true ≤ (u'.take m).count false := fun m hm ↦ by
    by_contra hgt; exact not_le.mpr hm (Finset.min'_le S m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), not_le.mp hgt⟩))
  have hv_bal : IsBallotBoolList v := fun p hp ↦ by
    have hplen : p.length ≤ k₀ - 1 := hp.length_le.trans (by simp [v])
    rw [List.prefix_iff_eq_take.mp hp]; dsimp only [v]; rw [List.take_take, Nat.min_eq_left hplen]
    exact hmin p.length (by omega)
  have htake_k0 : u'.take k₀ = v ++ [u'[k₀ - 1]'(by omega)] := by
    have ht := List.take_add_one (l := u') (i := k₀ - 1)
    rw [show k₀ - 1 + 1 = k₀ by omega, List.getElem?_eq_getElem (by omega)] at ht
    simpa [v] using ht
  have hu_pre := hu (false :: u'.take k₀) (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix k₀ u'⟩)
  have hv_le : v.count true ≤ v.count false := hmin (k₀ - 1) (by omega)
  have hlt : (u'.take k₀).count false < (u'.take k₀).count true := hk₀_mem.2
  rw [htake_k0] at hlt hu_pre
  have hbit_and_eq : u'[k₀ - 1]'(by omega) = true ∧ v.count true = v.count false := by
    cases hb0 : u'[k₀ - 1]'(by omega)
    · rw [hb0] at hlt; simp only [List.count_append, List.count_cons, List.count_nil] at hlt
      simp at hlt; omega
    · rw [hb0] at hlt hu_pre
      simp only [List.count_cons, List.count_append, List.count_nil] at hlt hu_pre
      simp at hlt hu_pre; exact ⟨rfl, by omega⟩
  let u₁ := [false] ++ v ++ [true]; let u₂ := u'.drop k₀
  have hu1_eq : false :: u'.take k₀ = u₁ := by rw [htake_k0, hbit_and_eq.1]; simp [u₁]
  have hu_split : false :: u' = u₁ ++ u₂ := by
    rw [← hu1_eq, List.cons_append, List.take_append_drop]
  have hu1_bal : IsBallotBoolList u₁ := hu1_eq ▸ fun p hp ↦
    hu p (hp.trans (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix k₀ u'⟩))
  rcases eq_or_ne u₂ [] with hu2_nil | hu2_ne
  · exact Or.inr (Or.inr ⟨v, by rw [hu_split, hu2_nil, List.append_nil], hv_bal, hbit_and_eq.2⟩)
  · refine Or.inr (Or.inl ⟨u₁, u₂, hu_split, by simp [u₁], hu2_ne, hu1_bal, ?_⟩)
    rintro p ⟨r, hpr⟩; have hp' := hu (u₁ ++ p) ⟨r, by rw [hu_split, ← hpr, List.append_assoc]⟩
    have hc : u₁.count true = u₁.count false := by simp [u₁, hbit_and_eq.2]
    simp only [List.count_append, hc] at hp'; omega

private lemma sigmaBoolList_involutive_aux : ∀ (n : ℕ) (u : List Bool),
    u.length ≤ n → IsBallotBoolList u → sigmaBoolList (sigmaBoolList u) = u
  | 0, u, hlen, _ => by
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen), sigmaBoolList]
  | n + 1, u, hlen, hu => by
    rcases eq_or_ne u [] with rfl | hne; · simp [sigmaBoolList]
    rcases ballot_decomp hu hne with rfl | ⟨u₁, u₂, rfl, h1, h2, hb1, hb2⟩ | ⟨v, rfl, hv, hvc⟩
    · rfl
    · have hl1 : u₁.length ≤ n := by
        have := List.length_pos_iff.mpr h2; simp only [List.length_append] at hlen; omega
      have hl2 : u₂.length ≤ n := by
        have := List.length_pos_iff.mpr h1; simp only [List.length_append] at hlen; omega
      rw [sigmaBoolList_append_of_ballot u₁ hb2,
        sigmaBoolList_append_of_ballot (sigmaBoolList u₂) (isBallotBoolList_sigmaBoolList u₁),
        sigmaBoolList_involutive_aux n u₁ hl1 hb1, sigmaBoolList_involutive_aux n u₂ hl2 hb2]
    · rw [sigmaBoolList_dyck_wrap hv hvc,
        sigmaBoolList_dyck_wrap (isBallotBoolList_sigmaBoolList v)
          ((count_true_sigmaBoolList hv).trans (hvc.trans (count_false_sigmaBoolList hv).symm)),
        sigmaBoolList_involutive_aux n v (by simp at hlen; omega) hv]

private lemma adjacent_bbsStepList : ∀ (w : List Bool) (c j : ℕ) (hj : j + 1 < w.length),
    (!(bbsStepList c w).1[j]'(hj.trans_eq (length_bbsStepList c w).symm |> Nat.lt_of_succ_lt) &&
      (bbsStepList c w).1[j + 1]'(hj.trans_eq (length_bbsStepList c w).symm)) =
    (w[j]'(Nat.lt_of_succ_lt hj) && !(w[j + 1]'hj))
  | [], _, _, hj => absurd hj (by simp)
  | [_], _, _, hj => absurd hj (by simp)
  | b₁ :: b₂ :: bs, c, 0, _ => by cases b₁ <;> cases b₂ <;> cases c <;> simp [bbsStepList]
  | b₁ :: b₂ :: bs, c, j + 1, hj => by
    have hj' : j + 1 < (b₂ :: bs).length := by simp at hj ⊢; omega
    cases b₁ <;> cases c <;> simpa [bbsStepList] using adjacent_bbsStepList (b₂ :: bs) _ j hj'

/-- One-step Box–Ball System time evolution on `Fin L → Bool` starting from an empty carrier
(Appendix A, lines 1708–1711). -/
def bbsEvolve {L : ℕ} (w : Fin L → Bool) : Fin L → Bool :=
  fun j ↦ (bbsStepList 0 (List.ofFn w)).1[j.1]'(by
    rw [length_bbsStepList, List.length_ofFn]; exact j.2)

/-- Raw reversal-then-BBS map $\eta \mapsto \mathrm{BBS}(\mathrm{rev}(\eta))$ on `{0, 1}^L`. -/
def bbsSigmaRaw {L : ℕ} (η : Fin L → Bool) : Fin L → Bool := bbsEvolve (bitRev η)
theorem bbsSigmaRaw_def {L : ℕ} (η : Fin L → Bool) :
    bbsSigmaRaw η = bbsEvolve (bitRev η) := by rfl

private lemma ofFn_bitRev {L : ℕ} (η : Fin L → Bool) :
    List.ofFn (bitRev η) = (List.ofFn η).reverse :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, bitRev_apply]

theorem ofFn_bbsEvolve {L : ℕ} (w : Fin L → Bool) :
    List.ofFn (bbsEvolve w) = (bbsStepList 0 (List.ofFn w)).1 :=
  List.ext_getElem (by simp [length_bbsStepList]) fun _ _ _ ↦ by
    simp only [List.getElem_ofFn, bbsEvolve]

theorem ofFn_bbsSigmaRaw {L : ℕ} (η : Fin L → Bool) :
    List.ofFn (bbsSigmaRaw η) = (bbsStepList 0 (List.ofFn η).reverse).1 := by
  rw [bbsSigmaRaw_def, ofFn_bbsEvolve, ofFn_bitRev]

private lemma ofFn_bbsSigmaRaw_eq_sigmaBoolList {L : ℕ} (η : Fin L → Bool) :
    List.ofFn (bbsSigmaRaw η) = sigmaBoolList (List.ofFn η) :=
  ofFn_bbsSigmaRaw η

private lemma count_map_boolToNat (r : List Bool) (c : Bool) :
    (r.map fun b : Bool ↦ if b then (1 : ℕ) else 0).count (if c then 1 else 0) = r.count c := by
  induction r with
  | nil => simp
  | cons b tl ih => cases b <;> cases c <;> simp at ih ⊢ <;> omega

private lemma isBallotBoolList_ofFn_iff {L : ℕ} (η : Fin L → Bool) :
    IsBallotBoolList (List.ofFn η) ↔ epsilonOne η = 0 := by
  rw [← isLatticeWord_bitToColWord_iff, List.isLatticeWord_iff, IsBallotBoolList]
  have hmap : bitToColWord η = (List.ofFn η).map (fun b : Bool ↦ if b then (1 : ℕ) else 0) := by
    simp [bitToColWord, List.ofFn_eq_map]
  refine ⟨fun hb q hq i ↦ ?_, fun hl p hp ↦ ?_⟩
  · rw [List.prefix_iff_eq_take.mp hq]
    rcases i with _ | i
    · rw [hmap, ← List.map_take]
      have hp := hb ((List.ofFn η).take q.length) (List.take_prefix _ _)
      have ht := count_map_boolToNat ((List.ofFn η).take q.length) true
      have hf := count_map_boolToNat ((List.ofFn η).take q.length) false
      simp only [↓reduceIte, Bool.false_eq_true] at ht hf; simp only [Nat.zero_add]; omega
    · rw [count_ge_two_take_bitToColWord]; exact Nat.zero_le _
  · have h0 : (p.map (fun b : Bool ↦ if b then (1 : ℕ) else 0)).count 1 ≤
        (p.map (fun b : Bool ↦ if b then (1 : ℕ) else 0)).count 0 := hl _ (hmap ▸ hp.map _) 0
    have ht := count_map_boolToNat p true; have hf := count_map_boolToNat p false
    simp only [↓reduceIte, Bool.false_eq_true] at ht hf; omega

private lemma count_true_ofFn {L : ℕ} (η : Fin L → Bool) :
    (List.ofFn η).count true = bitWeight η := by
  have h1 := count_bitToColWord_take_bool η true le_rfl
  simp only [↓reduceIte] at h1; rw [List.take_of_length_le (by simp [bitToColWord])] at h1
  have ht := count_map_boolToNat (List.ofFn η) true; simp only [↓reduceIte] at ht
  have hmap : (bitToColWord η).count 1 = (List.ofFn η).count true := by
    rw [show bitToColWord η = (List.ofFn η).map (fun b : Bool ↦ if b then (1 : ℕ) else 0) by
      simp [bitToColWord, List.ofFn_eq_map], ht]
  rw [← hmap, h1, bitWeight_def]; congr 1; ext j; simp

/-- The Box–Ball involution $\sigma : \mathcal{H}^{(0)}(L, s) \to \mathcal{H}^{(0)}(L, s)$ obtained
by reversing $\eta$ and applying one Box–Ball System time evolution step (Appendix A,
lines 1707–1717). -/
def bbsSigma {L s : ℕ} (η : BitSeqEps L s 0) : BitSeqEps L s 0 :=
  ⟨⟨bbsSigmaRaw η.1.1, by
    rw [← count_true_ofFn, ofFn_bbsSigmaRaw_eq_sigmaBoolList,
      count_true_sigmaBoolList ((isBallotBoolList_ofFn_iff η.1.1).mpr η.2),
      count_true_ofFn, η.1.2]⟩,
    (isBallotBoolList_ofFn_iff _).mp (by
      rw [ofFn_bbsSigmaRaw_eq_sigmaBoolList]; exact isBallotBoolList_sigmaBoolList _)⟩
@[simp] theorem coe_bbsSigma {L s : ℕ} (η : BitSeqEps L s 0) :
    (bbsSigma η).1.1 = bbsSigmaRaw η.1.1 := by rfl

/-- $\sigma$ is an involution on $\mathcal{H}^{(0)}(L, s)$: $\sigma(\sigma(\eta)) = \eta$
(Appendix A, line 1716). -/
theorem bbsSigma_involutive (L s : ℕ) : Function.Involutive (@bbsSigma L s) := fun η ↦
  Subtype.ext <| Subtype.ext <| List.ofFn_injective <| by
    rw [coe_bbsSigma, ofFn_bbsSigmaRaw_eq_sigmaBoolList, coe_bbsSigma,
      ofFn_bbsSigmaRaw_eq_sigmaBoolList]
    exact sigmaBoolList_involutive_aux L (List.ofFn η.1.1) (by simp)
      ((isBallotBoolList_ofFn_iff η.1.1).mpr η.2)
@[simp, grind =] theorem bbsSigma_bbsSigma {L s : ℕ} (η : BitSeqEps L s 0) :
    bbsSigma (bbsSigma η) = η := bbsSigma_involutive L s η

/-- Self-equivalence $\sigma : \mathcal{H}^{(0)}(L, s) \simeq \mathcal{H}^{(0)}(L, s)$ induced by
`bbsSigma`. -/
def bbsSigmaEquiv (L s : ℕ) : BitSeqEps L s 0 ≃ BitSeqEps L s 0 :=
  (bbsSigma_involutive L s).toPerm
@[simp] theorem bbsSigmaEquiv_apply {L s : ℕ} (η : BitSeqEps L s 0) :
    bbsSigmaEquiv L s η = bbsSigma η := by rfl

/-- Verification of the three worked Box–Ball examples in $\mathcal{H}^{(0)}(7, 3)$ (Appendix A,
lines 1712–1714). -/
theorem appendixA_bbs_examples :
    let η₁ : Fin 7 → Bool := ![false, false, false, false, true, true, true]
    let η₂ : Fin 7 → Bool := ![false, true, false, false, true, true, false]
    let η₃ : Fin 7 → Bool := ![false, false, true, false, true, true, false]
    (bitRev η₁ = ![true, true, true, false, false, false, false] ∧
      bbsSigmaRaw η₁ = ![false, false, false, true, true, true, false] ∧
      bitEnergy (bbsSigmaRaw η₁) = 3) ∧
    (bitRev η₂ = ![false, true, true, false, false, true, false] ∧
      bbsSigmaRaw η₂ = ![false, false, false, true, true, false, true] ∧
      bitEnergy (bbsSigmaRaw η₂) = 9) ∧
    (bitRev η₃ = ![false, true, true, false, true, false, false] ∧
      bbsSigmaRaw η₃ = ![false, false, false, true, false, true, true] ∧
      bitEnergy (bbsSigmaRaw η₃) = 8) := by
  simp only [bitEnergy_def, localH_def]; decide

private lemma localH_bbsSigmaRaw {L : ℕ} (η : Fin L → Bool) {j : ℕ} (hj : j + 1 < L) :
    localH (bbsSigmaRaw η ⟨j, by omega⟩) (bbsSigmaRaw η ⟨j + 1, hj⟩) =
      localH (η ⟨L - 2 - j, by omega⟩) (η ⟨L - 1 - j, by omega⟩) := by
  have hadj := adjacent_bbsStepList (List.ofFn (bitRev η)) 0 j (by simp [hj])
  simp only [bbsSigmaRaw, bbsEvolve]; rw [localH_def, localH_def, hadj]
  simp only [List.getElem_ofFn, bitRev_apply]
  have hidx : (⟨L - 1 - (j + 1), by omega⟩ : Fin L) = ⟨L - 2 - j, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx, Bool.and_comm]

/-- **Charge–energy theorem** $c(T(\eta)) = E(\sigma(\eta))$ for every
$\eta \in \mathcal{H}^{(0)}(L, s)$ with $2s \le L$ (Appendix A, line 1717). -/
theorem sytCharge_bitSeqZeroEquivSYT_eq_bitEnergy_bbsSigma {L s : ℕ} (hs : 2 * s ≤ L)
    (η : BitSeqEps L s 0) :
    sytCharge (bitSeqZeroEquivSYT hs η) = bitEnergy (bbsSigma η).1.1 := by
  rw [sytCharge_bitSeqZeroEquivSYT hs η, coe_bbsSigma, bitEnergy_def]
  let revFin : Fin (L - 1) ≃ Fin (L - 1) :=
    { toFun := fun k ↦ ⟨L - 2 - k.1, by omega⟩
      invFun := fun k ↦ ⟨L - 2 - k.1, by omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp revFin]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := j.2; have hv : (revFin j).1 = L - 2 - j.1 := rfl
  have hf1 : (⟨(revFin j).1, by omega⟩ : Fin L) = ⟨L - 2 - j.1, by omega⟩ :=
    Fin.ext (by dsimp only; rw [hv])
  have hf2 : (⟨(revFin j).1 + 1, by omega⟩ : Fin L) = ⟨L - 1 - j.1, by omega⟩ :=
    Fin.ext (by dsimp only; rw [hv]; omega)
  rw [localH_bbsSigmaRaw η.1.1 (by omega), hf1, hf2]; congr 1; rw [hv]; omega

/-- **Lascoux–Schützenberger charge formula for two-column shapes** (Appendix A, line 1684): for
$2s \le L$, $K_{(2^s 1^{L - 2s}), (1^L)}(X) = \sum_{T} X^{c(T)}$ summed over all standard Young
tableaux of shape $2^s 1^{L - 2s}$. -/
theorem kostkaFoulkes_twoColPartition_eq_sum_sytCharge {L s : ℕ} (hs : 2 * s ≤ L) :
    TauCeti.kostkaFoulkes (twoColPartition L s hs) (TauCeti.Nat.Partition.ones L) =
      ∑ T : TauCeti.StandardYoungTableau (ofPartition (twoColPartition L s hs)),
        Polynomial.X ^ sytCharge T := by
  rw [← Equiv.sum_comp (bitSeqZeroEquivSYT hs)]
  simp_rw [sytCharge_bitSeqZeroEquivSYT_eq_bitEnergy_bbsSigma hs]
  have hperm : (∑ η : BitSeqEps L s 0, (Polynomial.X : ℤ[X]) ^ bitEnergy (bbsSigma η).1.1) =
      ∑ η : BitSeqEps L s 0, Polynomial.X ^ bitEnergy η.1.1 :=
    Equiv.sum_comp (bbsSigmaEquiv L s) (fun η ↦ (Polynomial.X : ℤ[X]) ^ bitEnergy η.1.1)
  rw [hperm, ← bitZEps_def ℤ L s 0, bitZEps_eq_sub_intQBinom_of_two_mul_le ℤ hs 0,
    Nat.cast_zero, sub_zero, intQBinom_natCast, kostkaFoulkes_twoColPartition_ones hs]

/-- Full Kostka–charge–energy equality chain of Appendix A (lines 1720–1723):
$K_{(2^s 1^{L - 2s}), (1^L)}(X) = \sum_{\eta} X^{c(T(\eta))} = \sum_{\eta} X^{E(\sigma(\eta))} =
\sum_{\eta} X^{E(\eta)}$ over $\eta \in \mathcal{H}^{(0)}(L, s)$. -/
theorem kostkaFoulkes_twoColPartition_charge_energy_chain {L s : ℕ} (hs : 2 * s ≤ L) :
    TauCeti.kostkaFoulkes (twoColPartition L s hs) (TauCeti.Nat.Partition.ones L) =
        ∑ η : BitSeqEps L s 0, Polynomial.X ^ sytCharge (bitSeqZeroEquivSYT hs η) ∧
      (∑ η : BitSeqEps L s 0, (Polynomial.X : ℤ[X]) ^ sytCharge (bitSeqZeroEquivSYT hs η)) =
        ∑ η : BitSeqEps L s 0, Polynomial.X ^ bitEnergy (bbsSigma η).1.1 ∧
      (∑ η : BitSeqEps L s 0, (Polynomial.X : ℤ[X]) ^ bitEnergy (bbsSigma η).1.1) =
        ∑ η : BitSeqEps L s 0, Polynomial.X ^ bitEnergy η.1.1 :=
  ⟨by rw [kostkaFoulkes_twoColPartition_eq_sum_sytCharge hs,
        ← Equiv.sum_comp (bitSeqZeroEquivSYT hs)],
    Finset.sum_congr rfl fun _ _ ↦ by rw [sytCharge_bitSeqZeroEquivSYT_eq_bitEnergy_bbsSigma],
    Equiv.sum_comp (bbsSigmaEquiv L s) (fun η ↦ (Polynomial.X : ℤ[X]) ^ bitEnergy η.1.1)⟩

end BoxBallInvolution

end Papers.arxiv_2412_19503
