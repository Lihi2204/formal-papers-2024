module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v6), https://arxiv.org/abs/2401.06662v6,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.BoundedDepthLayers

/-!
# First-Zero-Run Subsets `LDI_k(n, m_1)` and Recursive Enumeration `(E2)`

Formalizes the leading-zero subsets `LDI_k(n, m_1)` and `LDI_k(n, m_1, a_2)` and the recursive
enumeration formula `(E2)` in Section 3.1 of Mansour, Skogman, and Smith, *Sorting inversion
sequences* (`arXiv:2401.06662v6`), under standard Lean axioms:
1. Exact partition of `LDI_k(n)` into the all-zeros sequence `{0^n}` and the disjoint subsets
   `LDI_k(n, m_1)` (`1 ≤ m_1 < n`), and further into `LDI_k(n, m_1, a_2)` (`1 ≤ a_2 ≤ m_1`).
2. Concrete disproofs of the printed formula `(E2)` at `(k, n, m_1) = (1, 2, 1)` and `(1, 3, 1)`.
3. Sharp repaired recursive formulas `card_ldiSeqsFirstZerosVal_eq_repaired` and
   `card_ldiSeqsFirstZeros_eq_repairedE2` expressing `|LDI_k(n, m_1, a_2)|` and `|LDI_k(n, m_1)|`
   in terms of `|WD_k|` and lower-length values `|LDI_k(n - a_2, s, a)|`, together with canonical
   `Combinatorics.InversionSequence` bridges for `(E1)` and `(E2)`.

## Main declarations

- **Leading-zero subsets**: `ldiSeqsFirstZeros`, `ldiSeqsFirstZerosVal`,
  `card_ldiSeqs_eq_one_add_sum_firstZeros`, `card_ldiSeqsFirstZeros_eq_sum_val`.
- **Canonical `Combinatorics.InversionSequence` counterparts**: `canonicalLdiSeqs`,
  `mem_canonicalLdiSeqs`, `card_canonicalLdiSeqs`, `card_canonicalLdiSeqs_eq_repairedE1Sum`,
  `filter_isDepthPopStackSortableWord_canonicalInvSeqs_eq_ldiSeqs_pred`,
  `canonicalLdiSeqsFirstZeros`, `mem_canonicalLdiSeqsFirstZeros`,
  `card_canonicalLdiSeqsFirstZeros`, `card_canonicalLdiSeqsFirstZeros_eq_repairedE2`.
- **Proposition `(E2)` disproofs**: `printedE2Sum`, `printedE2Sum_ne_card_two`,
  `printedE2Sum_ne_card_three`, `printedE2SumPosA2`,
  `printedE2SumPosA2_ne_card_two`, `printedE2SumPosA2_ne_card_three`.
- **Sharp repaired recursion**: `repairedE2ValTerm`, `repairedE2Sum`,
  `card_ldiSeqsFirstZerosVal_eq_repaired`, `card_ldiSeqsFirstZeros_eq_repairedE2`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6), Section 3.1,
lines 486–511 (`LDI_k(n)`, Proposition `(E1)` canonical bridge, `LDI_k(n, m_1)`,
`LDI_k(n, m_1, a_2)`, and Proposition `(E2)`).

## Formalization Notes

Documents and repairs the statement discrepancy in Proposition `(E2)` (`InvSeqFinal.tex:504–511`):
the printed sum writes remaining length `n - m_1 - m_2` instead of `n - a_2`, omits the 2-layer base
case `m_2 = n - m_1` (`\hat{w}` empty), sums over `m_2 = 0` and (in the display) `a_2 = 0`, and
omits longer leading-zero prefixes `s ≥ m_1 + m_2 - a_2` (plus the all-zero sequence `0^{n - a_2}`)
when `w_2` is non-constant; `printedE2SumPosA2_ne_card_two` and
`printedE2SumPosA2_ne_card_three` confirm the printed formula remains false even under the prose
restriction `a_2 > 0`. See `Papers/arxiv_2401_06662/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Leading-zero subsets `LDI_k(n, m_1)` and `LDI_k(n, m_1, a_2)` -/

/-- The subset `LDI_k(n, m_1)` of `LDI_k(n)` consisting of sequences beginning with exactly `m_1`
zeros followed by a positive entry at index `m_1`. -/
def ldiSeqsFirstZeros (k n m₁ : ℕ) : Finset (List ℕ) :=
  (ldiSeqs k n).filter fun w ↦
    List.replicate m₁ 0 <+: w ∧ m₁ < w.length ∧ 0 < w.getD m₁ 0

theorem ldiSeqsFirstZeros_def (k n m₁ : ℕ) :
    ldiSeqsFirstZeros k n m₁ = (ldiSeqs k n).filter fun w ↦
      List.replicate m₁ 0 <+: w ∧ m₁ < w.length ∧ 0 < w.getD m₁ 0 := rfl

@[simp, grind =] theorem mem_ldiSeqsFirstZeros {k n m₁ : ℕ} {w : List ℕ} :
    w ∈ ldiSeqsFirstZeros k n m₁ ↔
      w ∈ ldiSeqs k n ∧ List.replicate m₁ 0 <+: w ∧ m₁ < w.length ∧ 0 < w.getD m₁ 0 := by
  simp [ldiSeqsFirstZeros, and_assoc]

/-- The subset `LDI_k(n, m_1, a_2)` of `LDI_k(n, m_1)` whose first non-zero value (at index `m_1`)
equals `a_2`. -/
def ldiSeqsFirstZerosVal (k n m₁ a₂ : ℕ) : Finset (List ℕ) :=
  (ldiSeqsFirstZeros k n m₁).filter fun w ↦ w.getD m₁ 0 = a₂

theorem ldiSeqsFirstZerosVal_def (k n m₁ a₂ : ℕ) :
    ldiSeqsFirstZerosVal k n m₁ a₂ =
      (ldiSeqsFirstZeros k n m₁).filter fun w ↦ w.getD m₁ 0 = a₂ := rfl

@[simp, grind =] theorem mem_ldiSeqsFirstZerosVal {k n m₁ a₂ : ℕ} {w : List ℕ} :
    w ∈ ldiSeqsFirstZerosVal k n m₁ a₂ ↔
      w ∈ ldiSeqsFirstZeros k n m₁ ∧ w.getD m₁ 0 = a₂ := by
  simp [ldiSeqsFirstZerosVal]

/-- Decomposition of `LDI_k(n, m_1)` across `1 ≤ a_2 ≤ m_1`. -/
theorem card_ldiSeqsFirstZeros_eq_sum_val (k n m₁ : ℕ) :
    (ldiSeqsFirstZeros k n m₁).card =
      ∑ a₂ ∈ Finset.Icc 1 m₁, (ldiSeqsFirstZerosVal k n m₁ a₂).card := by
  have hpart : ldiSeqsFirstZeros k n m₁ =
      (Finset.Icc 1 m₁).biUnion (ldiSeqsFirstZerosVal k n m₁) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_ldiSeqsFirstZerosVal]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, hw, _⟩ ↦ hw⟩
    obtain ⟨hw_ldi, _, hm_lt, hpos⟩ := mem_ldiSeqsFirstZeros.mp hw
    obtain ⟨_, his, _⟩ := mem_ldiSeqs.mp hw_ldi
    have hget : w.getD m₁ 0 = w[m₁] := List.getD_eq_getElem _ _ hm_lt
    have hle : w[m₁] ≤ m₁ := (isInversionSeq_iff_getElem w).mp his m₁ hm_lt
    exact ⟨w.getD m₁ 0, ⟨hpos, hget ▸ hle⟩, hw, rfl⟩
  rw [hpart, Finset.card_biUnion]
  intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((mem_ldiSeqsFirstZerosVal.mp hw₁).2.symm.trans (mem_ldiSeqsFirstZerosVal.mp hw₂).2)

private lemma replicate_zero_mem_ldiSeqs (k n : ℕ) :
    List.replicate n 0 ∈ ldiSeqs k n := by
  rw [mem_ldiSeqs]
  refine ⟨by simp, isInversionSeq_replicate_zero n, ?_⟩
  rcases n with _ | m
  · exact ⟨[], by simp, by simp, .nil⟩
  · exact ⟨[List.replicate (m + 1) 0], by simp,
      fun τ hτ ↦ ⟨m + 1, 0, by omega, by
        rw [List.mem_singleton.mp hτ]; exact replicate_mem_wdWords k (by omega) 0⟩,
      List.isChain_singleton _⟩

private lemma card_ldiSeqs_with_zero_prefix (k M r : ℕ) (hrM : r ≤ M) :
    ((ldiSeqs k M).filter fun z ↦ List.replicate r 0 <+: z).card =
      1 + ∑ s ∈ Finset.Ico r M, (ldiSeqsFirstZeros k M s).card := by
  let P := (ldiSeqs k M).filter fun z ↦ List.replicate r 0 <+: z
  have hrep_mem : List.replicate M 0 ∈ P := by
    refine Finset.mem_filter.mpr ⟨replicate_zero_mem_ldiSeqs k M, ?_⟩
    exact ⟨List.replicate (M - r) 0, by rw [← List.replicate_add, Nat.add_sub_of_le hrM]⟩
  have herase_eq : P.erase (List.replicate M 0) =
      (Finset.Ico r M).biUnion (ldiSeqsFirstZeros k M) := by
    ext z
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
      mem_ldiSeqsFirstZeros]
    constructor
    · rintro ⟨hne_rep, hz_ldi, hpfx⟩
      obtain ⟨hz_len, _, _⟩ := mem_ldiSeqs.mp hz_ldi
      have hex_pos : ∃ i : Fin M, 0 < z[i.1]'(by rw [hz_len]; exact i.isLt) := by
        by_contra hall0
        push Not at hall0
        apply hne_rep
        refine List.ext_getElem (by simp [hz_len]) fun i hi _ ↦ ?_
        simpa using Nat.eq_zero_of_le_zero (hall0 ⟨i, by rw [← hz_len]; exact hi⟩)
      let s_fin := Finset.min' (Finset.univ.filter fun i : Fin M ↦
        0 < z[i.1]'(by rw [hz_len]; exact i.isLt))
        (let ⟨i, hi⟩ := hex_pos; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hs_mem := Finset.min'_mem (Finset.univ.filter fun i : Fin M ↦
        0 < z[i.1]'(by rw [hz_len]; exact i.isLt))
        (let ⟨i, hi⟩ := hex_pos; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hs_pos : 0 < z[s_fin.1]'(by rw [hz_len]; exact s_fin.isLt) :=
        (Finset.mem_filter.mp hs_mem).2
      have hs_zero : ∀ (j : ℕ) (hj : j < s_fin.1),
          z[j]'(by rw [hz_len]; exact lt_trans hj s_fin.isLt) = 0 := fun j hj ↦ by
        by_contra hnz
        have hle := Finset.min'_le (Finset.univ.filter fun i : Fin M ↦
          0 < z[i.1]'(by rw [hz_len]; exact i.isLt)) ⟨j, lt_trans hj s_fin.isLt⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz⟩)
        exact not_lt_of_ge (Fin.le_def.mp hle) hj
      have hrs : r ≤ s_fin.1 := by
        by_contra hlt_r
        rcases hpfx with ⟨tl, htl⟩
        have hzr : z[s_fin.1]'(by rw [hz_len]; exact s_fin.isLt) = 0 := by
          have := congrArg (fun l : List ℕ ↦ l[s_fin.1]?) htl
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            List.getElem?_eq_getElem (by rw [hz_len]; exact s_fin.isLt),
            Option.some.injEq] at this
          exact this.symm
        omega
      have hpfx_s : List.replicate s_fin.1 0 <+: z := by
        refine ⟨z.drop s_fin.1, ?_⟩
        conv_rhs => rw [← List.take_append_drop s_fin.1 z]
        congr 1
        refine List.ext_getElem (by simp; have := s_fin.isLt; omega) fun j hj₁ hj₂ ↦ ?_
        rw [List.length_replicate] at hj₁
        rw [List.getElem_replicate, List.getElem_take, hs_zero j hj₁]
      refine ⟨s_fin.1, ⟨hrs, s_fin.isLt⟩, hz_ldi, hpfx_s, by rw [hz_len]; exact s_fin.isLt, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [hz_len]; exact s_fin.isLt)]
      exact hs_pos
    · rintro ⟨s, ⟨hrs, hsM⟩, hz_ldi, hpfx_s, hs_lt, hs_pos⟩
      refine ⟨fun hrep ↦ ?_, hz_ldi, ?_⟩
      · rw [hrep, List.getD_eq_getElem _ _ (by simp [hsM]), List.getElem_replicate] at hs_pos
        omega
      · rcases hpfx_s with ⟨tl, htl⟩
        refine ⟨List.replicate (s - r) 0 ++ tl, ?_⟩
        rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hrs, htl]
  have hcard_P : P.card = 1 + (P.erase (List.replicate M 0)).card := by
    have := Finset.card_erase_add_one hrep_mem
    omega
  rw [hcard_P, herase_eq, Finset.card_biUnion]
  intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨_, hp₁, hl₁, hpos₁⟩ := mem_ldiSeqsFirstZeros.mp hz₁
  obtain ⟨_, hp₂, hl₂, hpos₂⟩ := mem_ldiSeqsFirstZeros.mp hz₂
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · rcases hp₂ with ⟨tl₂, htl₂⟩
    rw [List.getD_eq_getElem _ _ hl₁] at hpos₁
    have h0 : z[s₁] = 0 := by
      have := congrArg (fun l : List ℕ ↦ l[s₁]?) htl₂
      rw [List.getElem?_append_left (by simp [hlt]),
        List.getElem?_eq_getElem (by simp [hlt]), List.getElem_replicate,
        List.getElem?_eq_getElem hl₁, Option.some.injEq] at this
      exact this.symm
    omega
  · exact hne rfl
  · rcases hp₁ with ⟨tl₁, htl₁⟩
    rw [List.getD_eq_getElem _ _ hl₂] at hpos₂
    have h0 : z[s₂] = 0 := by
      have := congrArg (fun l : List ℕ ↦ l[s₂]?) htl₁
      rw [List.getElem?_append_left (by simp [hgt]),
        List.getElem?_eq_getElem (by simp [hgt]), List.getElem_replicate,
        List.getElem?_eq_getElem hl₂, Option.some.injEq] at this
      exact this.symm
    omega

/-- Partition of `LDI_k(n)` (`1 ≤ n`) into `{0^n}` and `⋃_{m_1 = 1}^{n - 1} LDI_k(n, m_1)`. -/
theorem card_ldiSeqs_eq_one_add_sum_firstZeros (k n : ℕ) (hn : 1 ≤ n) :
    (ldiSeqs k n).card = 1 + ∑ m₁ ∈ Finset.Ico 1 n, (ldiSeqsFirstZeros k n m₁).card := by
  have hall : (ldiSeqs k n).filter (fun z ↦ List.replicate 1 0 <+: z) = ldiSeqs k n := by
    ext z
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hz
    obtain ⟨hl, his, _⟩ := mem_ldiSeqs.mp hz
    rcases z with _ | ⟨c, r⟩
    · simp at hl; omega
    · rw [his.head_eq_zero]; exact ⟨r, rfl⟩
  rw [← hall]
  exact card_ldiSeqs_with_zero_prefix k n 1 hn

/-! ### 2. Disproof of printed equation `(E2)` (Statement discrepancy 3) -/

/-- Literal finite sum from equation `(E2)` of the source text. -/
def printedE2Sum (k n m₁ : ℕ) : ℕ :=
  ∑ m₂ ∈ Finset.range (n - m₁ + 1),
    ∑ a₂ ∈ Finset.range (m₁ + 1),
      (wdWords k m₂ a₂).card *
        ∑ a ∈ Finset.range (m₁ + m₂ - a₂ + 1),
          (ldiSeqsFirstZerosVal k (n - m₁ - m₂) (m₁ + m₂ - a₂) a).card

theorem printedE2Sum_one_two_one : printedE2Sum 1 2 1 = 0 := by decide
theorem card_ldiSeqsFirstZeros_one_two_one : (ldiSeqsFirstZeros 1 2 1).card = 1 := by decide

/-- Disproof of `(E2)` at `k = 1, n = 2, m_1 = 1`: `printedE2Sum 1 2 1 = 0 ≠ 1 = |LDI_1(2, 1)|`. -/
theorem printedE2Sum_ne_card_two :
    printedE2Sum 1 2 1 ≠ (ldiSeqsFirstZeros 1 2 1).card := by
  rw [printedE2Sum_one_two_one, card_ldiSeqsFirstZeros_one_two_one]; decide

theorem printedE2Sum_one_three_one : printedE2Sum 1 3 1 = 0 := by decide
theorem card_ldiSeqsFirstZeros_one_three_one : (ldiSeqsFirstZeros 1 3 1).card = 3 := by decide

/-- Disproof of `(E2)` at `k = 1, n = 3, m_1 = 1`: `printedE2Sum 1 3 1 = 0 ≠ 3 = |LDI_1(3, 1)|`. -/
theorem printedE2Sum_ne_card_three :
    printedE2Sum 1 3 1 ≠ (ldiSeqsFirstZeros 1 3 1).card := by
  rw [printedE2Sum_one_three_one, card_ldiSeqsFirstZeros_one_three_one]; decide

/-- Finite sum from equation `(E2)` restricted by the prose condition `a₂ > 0`
(`InvSeqFinal.tex:504`), summing `a₂ ∈ Finset.Icc 1 m₁`. -/
def printedE2SumPosA2 (k n m₁ : ℕ) : ℕ :=
  ∑ m₂ ∈ Finset.range (n - m₁ + 1),
    ∑ a₂ ∈ Finset.Icc 1 m₁,
      (wdWords k m₂ a₂).card *
        ∑ a ∈ Finset.range (m₁ + m₂ - a₂ + 1),
          (ldiSeqsFirstZerosVal k (n - m₁ - m₂) (m₁ + m₂ - a₂) a).card

theorem printedE2SumPosA2_one_two_one : printedE2SumPosA2 1 2 1 = 0 := by decide

/-- Disproof of `(E2)` with the `a₂ > 0` prose restriction at `k = 1, n = 2, m_1 = 1`:
`printedE2SumPosA2 1 2 1 = 0 ≠ 1 = |LDI_1(2, 1)|`. -/
theorem printedE2SumPosA2_ne_card_two :
    printedE2SumPosA2 1 2 1 ≠ (ldiSeqsFirstZeros 1 2 1).card := by
  rw [printedE2SumPosA2_one_two_one, card_ldiSeqsFirstZeros_one_two_one]; decide

theorem printedE2SumPosA2_one_three_one : printedE2SumPosA2 1 3 1 = 0 := by decide

/-- Disproof of `(E2)` with the `a₂ > 0` prose restriction at `k = 1, n = 3, m_1 = 1`:
`printedE2SumPosA2 1 3 1 = 0 ≠ 3 = |LDI_1(3, 1)|`. -/
theorem printedE2SumPosA2_ne_card_three :
    printedE2SumPosA2 1 3 1 ≠ (ldiSeqsFirstZeros 1 3 1).card := by
  rw [printedE2SumPosA2_one_three_one, card_ldiSeqsFirstZeros_one_three_one]; decide

/-! ### 3. Sharp repaired recursion for `|LDI_k(n, m_1, a_2)|` and `|LDI_k(n, m_1)|` -/

/-- Repaired recursive expression for `|LDI_k(n, m_1, a_2)|` (`1 ≤ m_1 < n`, `1 ≤ a_2 ≤ m_1`) in
terms of `|WD_k|` and lower-length counts `|LDI_k(n - a_2, s, a)|`. -/
def repairedE2ValTerm (k n m₁ a₂ : ℕ) : ℕ :=
  (wdWords k (n - m₁) a₂).card +
    ∑ m₂ ∈ Finset.Icc 1 (n - m₁ - 1),
      ((∑ a ∈ Finset.Icc 1 (m₁ + m₂ - a₂),
          (ldiSeqsFirstZerosVal k (n - a₂) (m₁ + m₂ - a₂) a).card) +
        ((wdWords k m₂ a₂).card - 1) *
          (1 + ∑ s ∈ Finset.Ico (m₁ + m₂ - a₂) (n - a₂),
            ∑ a ∈ Finset.Icc 1 s, (ldiSeqsFirstZerosVal k (n - a₂) s a).card))

/-- Repaired recursive formula for `|LDI_k(n, m_1)|` (`1 ≤ m_1 < n`). -/
def repairedE2Sum (k n m₁ : ℕ) : ℕ :=
  ∑ a₂ ∈ Finset.Icc 1 m₁, repairedE2ValTerm k n m₁ a₂

private lemma wordLayers_mem_ldiSeqsFirstZerosVal {k n m₁ a₂ : ℕ} {w : List ℕ}
    (hm₁ : 1 ≤ m₁) (ha₂ : 1 ≤ a₂)
    (hw : w ∈ ldiSeqsFirstZerosVal k n m₁ a₂) :
    ∃ w₂ restLayers,
      wordLayers w = List.replicate m₁ 0 :: w₂ :: restLayers ∧
      1 ≤ w₂.length ∧ w₂.length ≤ n - m₁ ∧
      w₂ ∈ wdWords k w₂.length a₂ := by
  obtain ⟨hw_fz, hval⟩ := mem_ldiSeqsFirstZerosVal.mp hw
  obtain ⟨hw_ldi, hpfx, hm_lt, _⟩ := mem_ldiSeqsFirstZeros.mp hw_fz
  obtain ⟨hlen, _, hldw⟩ := mem_ldiSeqs.mp hw_ldi
  obtain ⟨hlw, hcards⟩ := isLayeredDepthWord_iff_wordLayers.mp hldw
  rcases hpfx with ⟨tail, htail_eq⟩
  have htail_len : tail.length = n - m₁ := by
    have := congrArg List.length htail_eq; simp [hlen] at this; omega
  have htail_ne : tail ≠ [] := by rintro rfl; simp at htail_len; simp [hlen] at hm_lt; omega
  have htail_hd : tail.headD 0 = a₂ := by
    rcases tail with _ | ⟨c, r⟩
    · exact absurd rfl htail_ne
    · rw [← hval, ← htail_eq, List.getD_eq_getElem _ _ (by simp),
        List.getElem_append_right (by simp)]
      simp
  cases hwl_tail : wordLayers tail with
  | nil => exact absurd (wordLayers_eq_nil_iff.mp hwl_tail) htail_ne
  | cons w₂ restLayers =>
    have hw₂_ne : w₂ ≠ [] := mem_wordLayers_nonempty (hwl_tail ▸ List.mem_cons_self)
    have hw₂_pw : w₂.Pairwise (· ≥ ·) := mem_wordLayers_pairwise_ge (hwl_tail ▸ List.mem_cons_self)
    have hw₂_hd : w₂.head? = some a₂ := by
      have hfl := wordLayers_flatten tail
      rw [hwl_tail, List.flatten_cons] at hfl
      rcases List.exists_cons_of_ne_nil hw₂_ne with ⟨c, r, rfl⟩
      rw [← hfl] at htail_hd; simp at htail_hd; simp [htail_hd]
    have hrep_ne : List.replicate m₁ 0 ≠ [] := by simp; omega
    have hrep_pw : (List.replicate m₁ 0).Pairwise (· ≥ ·) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp
    have hwl_w : List.replicate m₁ 0 :: w₂ :: restLayers = wordLayers w := by
      apply wordLayers_eq_of_decomp
      · rw [List.flatten_cons, ← hwl_tail, wordLayers_flatten, htail_eq]
      · intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact ⟨hrep_ne, hrep_pw⟩
        · exact ⟨mem_wordLayers_nonempty (hwl_tail ▸ hσ'),
            mem_wordLayers_pairwise_ge (hwl_tail ▸ hσ')⟩
      · rw [List.isChain_cons_cons]
        refine ⟨fun x hx y hy ↦ ?_, by simpa [hwl_tail] using wordLayers_isChain_last_lt_head tail⟩
        rw [List.getLast?_eq_some_getLast hrep_ne, List.getLast_eq_getElem hrep_ne,
          List.getElem_replicate, Option.mem_def, Option.some.injEq] at hx
        rw [hw₂_hd, Option.mem_def, Option.some.injEq] at hy
        subst hx hy; omega
    have hw₂_card : w₂.toFinset.card ≤ k + 1 :=
      hcards w₂ (hwl_w ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hw₂_le : w₂.length ≤ n - m₁ := by
      have hfl := congrArg List.length (wordLayers_flatten tail)
      rw [hwl_tail, List.flatten_cons, List.length_append, htail_len] at hfl; omega
    exact ⟨w₂, restLayers, hwl_w.symm, List.length_pos_of_ne_nil hw₂_ne, hw₂_le,
      mem_wdWords.mpr ⟨rfl, hw₂_hd, hw₂_pw, hw₂_card⟩⟩

private lemma append_mem_ldiSeqsFirstZerosVal_two_layers {k n m₁ a₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hmn : m₁ < n) (ha₂_pos : 1 ≤ a₂) (ha₂_le : a₂ ≤ m₁)
    {w₂ : List ℕ} (hw₂ : w₂ ∈ wdWords k (n - m₁) a₂) :
    List.replicate m₁ 0 ++ w₂ ∈ ldiSeqsFirstZerosVal k n m₁ a₂ ∧
      wordLayers (List.replicate m₁ 0 ++ w₂) = [List.replicate m₁ 0, w₂] := by
  obtain ⟨hw₂_len, hw₂_hd, hw₂_pw, hw₂_card⟩ := mem_wdWords.mp hw₂
  have hw₂_ne : w₂ ≠ [] := by rintro rfl; simp at hw₂_len; omega
  have hrep_ne : List.replicate m₁ 0 ≠ [] := by simp; omega
  have hrep_pw : (List.replicate m₁ 0).Pairwise (· ≥ ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp
  have hwl : [List.replicate m₁ 0, w₂] = wordLayers (List.replicate m₁ 0 ++ w₂) := by
    apply wordLayers_eq_of_decomp
    · simp
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · exact ⟨hrep_ne, hrep_pw⟩
      · exact ⟨hw₂_ne, hw₂_pw⟩
    · rw [List.isChain_cons_cons]
      refine ⟨fun x hx y hy ↦ ?_, List.isChain_singleton w₂⟩
      rw [List.getLast?_eq_some_getLast hrep_ne, List.getLast_eq_getElem hrep_ne,
        List.getElem_replicate, Option.mem_def, Option.some.injEq] at hx
      rw [hw₂_hd, Option.mem_def, Option.some.injEq] at hy
      subst hx hy; omega
  have hw_len : (List.replicate m₁ 0 ++ w₂).length = n := by simp [hw₂_len]; omega
  have his : IsInversionSeq (List.replicate m₁ 0 ++ w₂) := by
    have hfl : [List.replicate m₁ 0, w₂].flatten = List.replicate m₁ 0 ++ w₂ := by simp
    rw [← hfl, isInversionSeq_flatten_iff_head_le_prefix_sum fun σ hσ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl <;> [exact ⟨hrep_ne, hrep_pw⟩; exact ⟨hw₂_ne, hw₂_pw⟩]]
    intro i hi
    rcases i with _ | ⟨_ | i'⟩
    · rcases List.exists_cons_of_ne_nil hrep_ne with ⟨c, r, hcr⟩
      have hc0 : c = 0 := List.eq_of_mem_replicate (hcr ▸ List.mem_cons_self)
      simp [hcr, hc0]
    · rcases List.exists_cons_of_ne_nil hw₂_ne with ⟨c, r, hcr⟩
      rw [hcr] at hw₂_hd; simp only [List.head?_cons, Option.some.injEq] at hw₂_hd
      simp [hcr, hw₂_hd, ha₂_le]
    · simp at hi
  have hlw : IsLayeredWord (List.replicate m₁ 0 ++ w₂) := by
    rw [isLayeredWord_iff, ← hwl, List.isChain_cons_cons]
    refine ⟨fun x hx y _ ↦ ?_, List.isChain_singleton w₂⟩
    rcases List.exists_cons_of_ne_nil hrep_ne with ⟨c, r, hcr⟩
    have hc0 : c = 0 := List.eq_of_mem_replicate (hcr ▸ List.mem_cons_self)
    rw [hcr] at hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx; omega
  have hcards : ∀ τ ∈ wordLayers (List.replicate m₁ 0 ++ w₂), τ.toFinset.card ≤ k + 1 := by
    rw [← hwl]
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact (mem_wdWords.mp (replicate_mem_wdWords k hm₁ 0)).2.2.2
    · exact hw₂_card
  have hgetD : (List.replicate m₁ 0 ++ w₂).getD m₁ 0 = a₂ := by
    rcases List.exists_cons_of_ne_nil hw₂_ne with ⟨c, r, hcr⟩
    rw [hcr] at hw₂_hd ⊢; simp only [List.head?_cons, Option.some.injEq] at hw₂_hd
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp [hw₂_hd]
  refine ⟨mem_ldiSeqsFirstZerosVal.mpr ⟨mem_ldiSeqsFirstZeros.mpr
    ⟨mem_ldiSeqs.mpr ⟨hw_len, his, isLayeredDepthWord_iff_wordLayers.mpr ⟨hlw, hcards⟩⟩,
      ⟨w₂, rfl⟩, by rw [hw_len]; exact hmn, by rw [hgetD]; omega⟩, hgetD⟩, hwl.symm⟩

private def glueThreeLayer (m₁ m₂ a₂ : ℕ) (w₂ z : List ℕ) : List ℕ :=
  List.replicate m₁ 0 ++ w₂ ++ (z.drop (m₁ + m₂ - a₂)).map (· + a₂)

private def unglueSuffix (m₁ m₂ a₂ : ℕ) (w : List ℕ) : List ℕ :=
  List.replicate (m₁ + m₂ - a₂) 0 ++ (w.drop (m₁ + m₂)).map (· - a₂)

private lemma three_layer_bijection_props {k n m₁ m₂ a₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (ha₂_pos : 1 ≤ a₂) (ha₂_le : a₂ ≤ m₁)
    (hm₂_pos : 1 ≤ m₂) (hm₂_lt : m₂ ≤ n - m₁ - 1)
    {w₂ z : List ℕ} (hw₂ : w₂ ∈ wdWords k m₂ a₂) (hz : z ∈ ldiSeqs k (n - a₂))
    (hpfx_z : List.replicate (m₁ + m₂ - a₂) 0 <+: z)
    (hcompat : w₂ = List.replicate m₂ a₂ → 0 < z.getD (m₁ + m₂ - a₂) 0) :
    let w := glueThreeLayer m₁ m₂ a₂ w₂ z
    w ∈ ldiSeqsFirstZerosVal k n m₁ a₂ ∧
      ∃ restLayers, restLayers ≠ [] ∧
        wordLayers w = List.replicate m₁ 0 :: w₂ :: restLayers ∧
        unglueSuffix m₁ m₂ a₂ w = z := by
  intro w
  obtain ⟨hw₂_len, hw₂_hd, hw₂_pw, hw₂_card⟩ := mem_wdWords.mp hw₂
  obtain ⟨hz_len, hz_is, hz_ldw⟩ := mem_ldiSeqs.mp hz
  obtain ⟨hz_lw, hz_cards⟩ := isLayeredDepthWord_iff_wordLayers.mp hz_ldw
  have hw₂_ne : w₂ ≠ [] := by rintro rfl; simp at hw₂_len; omega
  have hr_pos : 1 ≤ m₁ + m₂ - a₂ := by omega
  have hr_lt : m₁ + m₂ - a₂ < n - a₂ := by omega
  let r := m₁ + m₂ - a₂
  let u := z.drop r
  have hz_split : List.replicate r 0 ++ u = z := by
    rcases hpfx_z with ⟨tl, htl⟩
    have htl_eq : tl = z.drop r := by
      dsimp only [r]
      rw [← htl, List.drop_left' (List.length_replicate (n := m₁ + m₂ - a₂) (a := 0))]
    dsimp only [u, r]
    rw [← htl_eq, htl]
  have hu_len : u.length = n - m₁ - m₂ := by
    have := congrArg List.length hz_split; simp [hz_len, r] at this; omega
  have hu_ne : u ≠ [] := fun hu0 ↦ by rw [hu0] at hu_len; simp at hu_len; omega
  let hatW := u.map (· + a₂)
  have hhat_ne : hatW ≠ [] := by simp [hatW, hu_ne]
  -- Decompose `wordLayers hatW` by shifting `wordLayers u` up by `+ a₂`:
  have hwl_hat : wordLayers hatW = (wordLayers u).map (fun σ ↦ σ.map (· + a₂)) := by
    have hruns_map : ∀ τ ∈ (wordLayers u).map (fun σ ↦ σ.map (· + a₂)),
        τ ≠ [] ∧ τ.Pairwise (· ≥ ·) := by
      intro τ hτ; rcases List.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
      exact ⟨by simp [mem_wordLayers_nonempty hσ],
        List.Pairwise.map _ (fun _ _ h ↦ Nat.add_le_add_right h a₂)
          (mem_wordLayers_pairwise_ge hσ)⟩
    have hflat_map : ((wordLayers u).map (fun σ ↦ σ.map (· + a₂))).flatten = hatW := by
      have : ∀ L : List (List ℕ), (L.map (fun σ ↦ σ.map (· + a₂))).flatten =
          L.flatten.map (· + a₂) := by
        intro L
        induction L with
        | nil => rfl
        | cons σ L' ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
      rw [this, wordLayers_flatten]
    have hmax_map : ((wordLayers u).map (fun σ ↦ σ.map (· + a₂))).IsChain
        (fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) := by
      rw [List.isChain_map]
      refine (wordLayers_isChain_last_lt_head u).imp fun σ₁ σ₂ hlt x hx y hy ↦ ?_
      rw [List.getLast?_map] at hx; rw [List.head?_map] at hy
      rcases h1 : σ₁.getLast? with _ | x₀
      · rw [h1, Option.map_none, Option.mem_def] at hx; cases hx
      · rw [h1, Option.map_some, Option.mem_def, Option.some.injEq] at hx
        rcases h2 : σ₂.head? with _ | y₀
        · rw [h2, Option.map_none, Option.mem_def] at hy; cases hy
        · rw [h2, Option.map_some, Option.mem_def, Option.some.injEq] at hy
          subst hx hy
          exact Nat.add_lt_add_right
            (hlt x₀ (Option.mem_def.mpr h1) y₀ (Option.mem_def.mpr h2)) a₂
    exact (wordLayers_eq_of_decomp hflat_map hruns_map hmax_map).symm
  -- Also relate `wordLayers u` to `wordLayers z` so `IsLayeredWord u` and `toFinset.card ≤ k + 1`:
  have hu_sub_z : u <+ z := List.drop_sublist r z
  have hu_ps : IsPopStackSortableWord u :=
    ((isPopStackSortableWord_iff_avoids.mpr
      (isLayeredWord_iff_avoids.mp hz_lw)).sublist hu_sub_z)
  have hu_lw : IsLayeredWord u :=
    isLayeredWord_iff_avoids.mpr (isPopStackSortableWord_iff_avoids.mp hu_ps)
  have hu_cards : ∀ σ ∈ wordLayers u, σ.toFinset.card ≤ k + 1 := by
    by_cases hk0 : k = 0
    · subst hk0
      -- For `k = 0`, every layer of `z` has card `≤ 1`, so `z` and `u` avoid `[1, 0]`:
      have hz_dp : z ∈ (inversionSeqs (n - a₂)).filter (IsDepthPopStackSortableWord 1) := by
        rw [filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred _ 1 le_rfl]; exact hz
      have hu_av10 : WordAvoids u [1, 0] :=
        (isDepthPopStackSortableWord_one_iff_avoids_10.mp (Finset.mem_filter.mp hz_dp).2).sublist
          hu_sub_z
      intro σ hσ
      have hσ_sub : σ <+ u := by
        obtain ⟨p, s, hs⟩ := List.append_of_mem hσ
        have hfl := wordLayers_flatten u; rw [hs, List.flatten_append, List.flatten_cons] at hfl
        rw [← hfl]
        exact (List.sublist_append_left σ s.flatten).trans
          (List.sublist_append_right p.flatten (σ ++ s.flatten))
      have hσ_le := wordAvoids_10_iff_pairwise_le.mp (hu_av10.sublist hσ_sub)
      have hσ_ge := mem_wordLayers_pairwise_ge hσ
      rcases List.exists_cons_of_ne_nil (mem_wordLayers_nonempty hσ) with ⟨c, tl, rfl⟩
      have hsub_c : (c :: tl).toFinset ⊆ {c} := fun x hx ↦ by
        rw [List.mem_toFinset] at hx; rw [Finset.mem_singleton]
        rcases List.mem_cons.mp hx with rfl | hxt
        · rfl
        · exact le_antisymm ((List.pairwise_cons.mp hσ_ge).1 x hxt)
            ((List.pairwise_cons.mp hσ_le).1 x hxt)
      exact (Finset.card_le_card hsub_c).trans (by simp)
    · have hz_dp : z ∈ (inversionSeqs (n - a₂)).filter (IsDepthPopStackSortableWord (k + 1)) := by
        rw [filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred _ (k + 1) (by omega)]; exact hz
      have hu_dp : IsDepthPopStackSortableWord (k + 1) u :=
        (Finset.mem_filter.mp hz_dp).2.sublist hu_sub_z
      have hdec := (isDepthPopStackSortableWord_iff_avoids.mp hu_dp).2.2.2
      intro σ hσ
      by_contra hgt
      have htf : σ.toFinset = σ.dedup.toFinset := by ext x; simp
      have hge : k + 2 ≤ σ.dedup.length := by
        have hc : σ.toFinset.card = σ.dedup.length := by
          rw [htf, List.toFinset_card_of_nodup (List.nodup_dedup σ)]
        omega
      let d := σ.dedup.take (k + 2)
      have hd_len : d.length = k + 2 := List.length_take_of_le hge
      have hσ_sub : σ <+ u := by
        obtain ⟨p, s, hs⟩ := List.append_of_mem hσ
        have hfl := wordLayers_flatten u; rw [hs, List.flatten_append, List.flatten_cons] at hfl
        rw [← hfl]
        exact (List.sublist_append_left σ s.flatten).trans
          (List.sublist_append_right p.flatten (σ ++ s.flatten))
      have hd_sub : d <+ u :=
        (List.take_sublist (k + 2) _).trans ((List.dedup_sublist σ).trans hσ_sub)
      have hσ_gt : σ.dedup.Pairwise (· > ·) :=
        List.Pairwise.imp₂ (fun _ _ hne hge' ↦ lt_of_le_of_ne hge' hne.symm)
          (List.nodup_dedup σ) ((mem_wordLayers_pairwise_ge hσ).sublist (List.dedup_sublist σ))
      have hd_gt : d.Pairwise (· > ·) := hσ_gt.sublist (List.take_sublist (k + 2) _)
      apply hdec
      rw [wordContains_iff_sublist_or_indices]
      refine ⟨d, hd_sub, hd_len.trans (length_decPat (k + 1)).symm, fun i j ↦ ?_⟩
      have hi : i.1 < k + 2 := i.isLt.trans_eq (length_decPat (k + 1))
      have hj : j.1 < k + 2 := j.isLt.trans_eq (length_decPat (k + 1))
      have hd_anti : StrictAnti (fun q : Fin (k + 2) ↦ d[q.1]'(by rw [hd_len]; exact q.isLt)) :=
        fun p q hpq ↦ (List.pairwise_iff_getElem.mp hd_gt) p.1 q.1
          (by rw [hd_len]; exact p.isLt) (by rw [hd_len]; exact q.isLt) hpq
      change d[(⟨i.1, hi⟩ : Fin (k + 2)).1] < d[(⟨j.1, hj⟩ : Fin (k + 2)).1] ↔ _
      rw [hd_anti.lt_iff_gt]
      simp only [decPat_def, List.getElem_reverse, List.length_range, List.getElem_range,
        Fin.lt_def]
      omega
  -- Check strict ascent between `w₂` and `hatW`:
  have hbrk_w₂ : w₂.getLast hw₂_ne < hatW.head hhat_ne := by
    have hhat_hd : hatW.head hhat_ne = u.head hu_ne + a₂ := by
      obtain ⟨c, tl, hcr⟩ := List.exists_cons_of_ne_nil hu_ne
      simp [hatW, hcr]
    rw [hhat_hd]
    by_cases hrep : w₂ = List.replicate m₂ a₂
    · have hpos_u0 : 0 < u.head hu_ne := by
        have hpos_z : 0 < z.getD r 0 := hcompat hrep
        obtain ⟨x, hx_eq, hx_hd⟩ : ∃ x, u.head hu_ne = x ∧ u.head? = some x :=
          ⟨_, rfl, List.head?_eq_some_head hu_ne⟩
        obtain ⟨c, tl, hcr⟩ := List.exists_cons_of_ne_nil hu_ne
        rw [hcr, List.head?_cons, Option.some.injEq] at hx_hd
        have hget_z : z.getD r 0 = c := by
          rw [← hz_split, hcr, List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp)]
          simp
        omega
      have hlast_eq : w₂.getLast hw₂_ne = a₂ := by
        obtain ⟨x, hx_eq, hx_mem⟩ : ∃ x, w₂.getLast hw₂_ne = x ∧ x ∈ w₂ :=
          ⟨_, rfl, List.getLast_mem hw₂_ne⟩
        rw [hrep] at hx_mem
        exact hx_eq.trans (List.eq_of_mem_replicate hx_mem)
      omega
    · have hlt_a := getLast_lt_of_mem_wdWords_ne_replicate hw₂ hrep hw₂_ne
      omega
  cases hwl_hat_c : wordLayers hatW with
  | nil => exact absurd (wordLayers_eq_nil_iff.mp hwl_hat_c) hhat_ne
  | cons τ₃ rest' =>
    have hrep_ne : List.replicate m₁ 0 ≠ [] := by simp; omega
    have hrep_pw : (List.replicate m₁ 0).Pairwise (· ≥ ·) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp
    have hw_eq : w = List.replicate m₁ 0 ++ (w₂ ++ hatW) := by
      simp [w, glueThreeLayer, hatW, u, r, List.append_assoc]
    have hwl_all : List.replicate m₁ 0 :: w₂ :: τ₃ :: rest' = wordLayers w := by
      rw [hw_eq]
      apply wordLayers_eq_of_decomp
      · rw [List.flatten_cons, List.flatten_cons, ← hwl_hat_c, wordLayers_flatten]
      · intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ1
        · exact ⟨hrep_ne, hrep_pw⟩
        · rcases List.mem_cons.mp hσ1 with rfl | hσ2
          · exact ⟨hw₂_ne, hw₂_pw⟩
          · exact ⟨mem_wordLayers_nonempty (hwl_hat_c ▸ hσ2),
              mem_wordLayers_pairwise_ge (hwl_hat_c ▸ hσ2)⟩
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_,
          by simpa [hwl_hat_c] using wordLayers_isChain_last_lt_head hatW⟩
        · rw [List.getLast?_eq_some_getLast hrep_ne, List.getLast_eq_getElem hrep_ne,
            List.getElem_replicate, Option.mem_def, Option.some.injEq] at hx
          rw [hw₂_hd, Option.mem_def, Option.some.injEq] at hy
          subst hx hy; omega
        · rw [List.getLast?_eq_some_getLast hw₂_ne, Option.mem_def, Option.some.injEq] at hx
          have hfl := wordLayers_flatten hatW
          rw [hwl_hat_c, List.flatten_cons] at hfl
          have hτ₃_ne : τ₃ ≠ [] := mem_wordLayers_nonempty (hwl_hat_c ▸ List.mem_cons_self)
          rcases List.exists_cons_of_ne_nil hτ₃_ne with ⟨d₃, rd₃, rfl⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          have hhd_eq : hatW.head hhat_ne = d₃ := by
            obtain ⟨x, hx_eq, hx_hd⟩ : ∃ x, hatW.head hhat_ne = x ∧ hatW.head? = some x :=
              ⟨_, rfl, List.head?_eq_some_head hhat_ne⟩
            obtain ⟨e, re, her⟩ := List.exists_cons_of_ne_nil hhat_ne
            rw [her] at hfl hx_hd
            simp only [List.head?_cons, Option.some.injEq] at hx_hd
            simp only [List.cons_append, List.cons.injEq] at hfl
            omega
          subst hx hy; rw [← hhd_eq]; exact hbrk_w₂
    have hw_len : w.length = n := by
      simp [hw_eq, hw₂_len, hatW, hu_len]; omega
    have hw_is : IsInversionSeq w := by
      rw [hw_eq, isInversionSeq_iff_getElem]
      intro i hi
      simp only [List.length_append, List.length_replicate, hw₂_len, hatW, List.length_map,
        hu_len] at hi
      rcases lt_or_ge i m₁ with hi₁ | hi₁
      · rw [List.getElem_append_left (by simp [hi₁]), List.getElem_replicate]; omega
      · rw [List.getElem_append_right (by simp [hi₁])]
        simp only [List.length_replicate]
        rcases lt_or_ge (i - m₁) m₂ with hi₂ | hi₂
        · rw [List.getElem_append_left (by simp [hw₂_len, hi₂])]
          rcases List.exists_cons_of_ne_nil hw₂_ne with ⟨c, tl, hcr⟩
          have hc_eq : c = a₂ := by rw [hcr] at hw₂_hd; simpa using hw₂_hd
          have hle_a₂ : w₂[i - m₁]'(by omega) ≤ a₂ := by
            obtain ⟨x, hx_eq, hx_mem⟩ : ∃ x, w₂[i - m₁]'(by omega) = x ∧ x ∈ w₂ :=
              ⟨_, rfl, List.getElem_mem (by omega)⟩
            rw [hcr] at hx_mem hw₂_pw
            rcases List.mem_cons.mp hx_mem with rfl | hmr
            · omega
            · have := (List.pairwise_cons.mp hw₂_pw).1 x hmr; omega
          omega
        · rw [List.getElem_append_right (by simp [hw₂_len, hi₂])]
          simp only [hw₂_len, hatW, List.getElem_map]
          let q := i - m₁ - m₂
          have hq : q < u.length := by omega
          have hz_bound := (isInversionSeq_iff_getElem z).mp hz_is (r + q) (by omega)
          have hzq : z[r + q]'(by omega) = u[q]'hq := by
            have h := congrArg (fun l : List ℕ ↦ l[r + q]?) hz_split
            rw [List.getElem?_append_right (by simp),
              List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by omega)] at h
            simpa using h.symm
          change u[q]'hq + a₂ ≤ i
          rw [← hzq]; dsimp only [r, q] at hz_bound ⊢; omega
    have hhat_lw : IsLayeredWord hatW := by
      rw [isLayeredWord_iff, hwl_hat, List.isChain_map]
      refine (isLayeredWord_iff.mp hu_lw).imp fun σ₁ σ₂ hle x hx y hy ↦ ?_
      rw [List.head?_map] at hx; rw [List.getLast?_map] at hy
      rcases h1 : σ₁.head? with _ | x₀
      · rw [h1, Option.map_none, Option.mem_def] at hx; cases hx
      · rw [h1, Option.map_some, Option.mem_def, Option.some.injEq] at hx
        rcases h2 : σ₂.getLast? with _ | y₀
        · rw [h2, Option.map_none, Option.mem_def] at hy; cases hy
        · rw [h2, Option.map_some, Option.mem_def, Option.some.injEq] at hy
          subst hx hy
          exact Nat.add_le_add_right
            (hle x₀ (Option.mem_def.mpr h1) y₀ (Option.mem_def.mpr h2)) a₂
    have hw_lw : IsLayeredWord w := by
      rw [isLayeredWord_iff, ← hwl_all, List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨fun x hx y _ ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
      · rcases List.exists_cons_of_ne_nil hrep_ne with ⟨c, tl, hcr⟩
        have hc0 : c = 0 := List.eq_of_mem_replicate (hcr ▸ List.mem_cons_self)
        rw [hcr] at hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx; omega
      · rw [hw₂_hd, Option.mem_def, Option.some.injEq] at hx; subst hx
        have hy_mem : y ∈ hatW := by
          have hmem₃ : y ∈ τ₃ := List.mem_of_mem_getLast? hy
          rw [← wordLayers_flatten hatW, hwl_hat_c]
          exact List.mem_flatten.mpr ⟨τ₃, List.mem_cons_self, hmem₃⟩
        rcases List.mem_map.mp hy_mem with ⟨_, _, rfl⟩; omega
      · simpa [hwl_hat_c] using isLayeredWord_iff.mp hhat_lw
    have hw_cards : ∀ σ ∈ wordLayers w, σ.toFinset.card ≤ k + 1 := by
      rw [← hwl_all]
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ1
      · exact (mem_wdWords.mp (replicate_mem_wdWords k hm₁ 0)).2.2.2
      · rcases List.mem_cons.mp hσ1 with rfl | hσ2
        · exact hw₂_card
        · have hmem_hat : σ ∈ (wordLayers u).map (fun τ ↦ τ.map (· + a₂)) := by
            rw [← hwl_hat, hwl_hat_c]; exact hσ2
          rcases List.mem_map.mp hmem_hat with ⟨τ, hτ, rfl⟩
          have hfs : (τ.map (· + a₂)).toFinset = τ.toFinset.image (· + a₂) := by ext v; simp
          rw [hfs, Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_right_cancel h]
          exact hu_cards τ hτ
    have hgetD : w.getD m₁ 0 = a₂ := by
      rcases List.exists_cons_of_ne_nil hw₂_ne with ⟨c, tl, hcr⟩
      have hc_eq : c = a₂ := by rw [hcr] at hw₂_hd; simpa using hw₂_hd
      rw [hw_eq, hcr, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
      simp [hc_eq]
    have hunglue : unglueSuffix m₁ m₂ a₂ w = z := by
      have hdrop_w : w.drop (m₁ + m₂) = hatW := by
        have hw_assoc : w = (List.replicate m₁ 0 ++ w₂) ++ hatW := by
          simp [hw_eq, List.append_assoc]
        have hlen12 : (List.replicate m₁ 0 ++ w₂).length = m₁ + m₂ := by simp [hw₂_len]
        rw [hw_assoc, List.drop_left' hlen12]
      have hmap_sub : hatW.map (· - a₂) = u :=
        List.ext_getElem (by simp [hatW]) fun i hi _ ↦ by simp [hatW]
      simp only [unglueSuffix, hdrop_w, hmap_sub]
      exact hz_split
    refine ⟨mem_ldiSeqsFirstZerosVal.mpr ⟨mem_ldiSeqsFirstZeros.mpr
      ⟨mem_ldiSeqs.mpr ⟨hw_len, hw_is, isLayeredDepthWord_iff_wordLayers.mpr ⟨hw_lw, hw_cards⟩⟩,
        ⟨w₂ ++ hatW, hw_eq.symm⟩, by rw [hw_len]; omega, by rw [hgetD]; omega⟩, hgetD⟩,
      τ₃ :: rest', by simp, hwl_all.symm, hunglue⟩

private lemma isChain_forall_le_flatten_aux {τ₀ : List ℕ} {R : List (List ℕ)}
    (hne : ∀ σ ∈ R, σ ≠ [])
    (hch : (τ₀ :: R).IsChain fun u v ↦ ∀ x ∈ u, ∀ y ∈ v, x ≤ y) :
    ∀ x ∈ τ₀, ∀ y ∈ R.flatten, x ≤ y := by
  induction R generalizing τ₀ with
  | nil => simp
  | cons τ₁ R' ih =>
    rw [List.isChain_cons_cons] at hch
    intro x hx y hy
    rcases List.mem_append.mp hy with hy₁ | hyR
    · exact hch.1 x hx y hy₁
    · obtain ⟨z, hz₁⟩ := List.exists_mem_of_ne_nil τ₁ (hne τ₁ List.mem_cons_self)
      exact (hch.1 x hx z hz₁).trans
        (ih (fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)) hch.2 z hz₁ y hyR)

/-- Sharp repaired recursive formula for `|LDI_k(n, m_1, a_2)|` (`1 ≤ m_1 < n`, `1 ≤ a_2 ≤ m_1`). -/
theorem card_ldiSeqsFirstZerosVal_eq_repaired (k n m₁ a₂ : ℕ)
    (hm₁ : 1 ≤ m₁) (hmn : m₁ < n) (ha₂_pos : 1 ≤ a₂) (ha₂_le : a₂ ≤ m₁) :
    (ldiSeqsFirstZerosVal k n m₁ a₂).card = repairedE2ValTerm k n m₁ a₂ := by
  let S := ldiSeqsFirstZerosVal k n m₁ a₂
  let S_two := S.filter fun w ↦ (wordLayers w).length = 2
  let S_more := S.filter fun w ↦ (wordLayers w).length ≠ 2
  have hsplit_S : S.card = S_two.card + S_more.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hStwo : S_two.card = (wdWords k (n - m₁) a₂).card := by
    refine Finset.card_nbij' (fun w ↦ w.drop m₁) (fun w₂ ↦ List.replicate m₁ 0 ++ w₂)
      (fun w hw ↦ ?_) (fun w₂ hw₂ ↦ ?_) (fun w hw ↦ ?_) (fun w₂ _ ↦ ?_)
    · obtain ⟨hwS, hlen2⟩ := Finset.mem_filter.mp hw
      obtain ⟨w₂, restLayers, hwl, _, _, hw₂_wd⟩ :=
        wordLayers_mem_ldiSeqsFirstZerosVal hm₁ ha₂_pos hwS
      have hrest : restLayers = [] := by
        rw [hwl] at hlen2; cases restLayers <;> simp at hlen2; rfl
      subst hrest
      have hfl := wordLayers_flatten w
      rw [hwl, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil] at hfl
      have hdrop : w.drop m₁ = w₂ := by
        rw [← hfl, List.drop_left' (List.length_replicate (n := m₁) (a := 0))]
      have hw₂_len : w₂.length = n - m₁ := by
        have hl := (mem_ldiSeqs.mp (mem_ldiSeqsFirstZeros.mp
          (mem_ldiSeqsFirstZerosVal.mp hwS).1).1).1
        have := congrArg List.length hfl; simp [hl] at this; omega
      dsimp only; rw [hdrop, ← hw₂_len]; exact hw₂_wd
    · obtain ⟨hmem, hwl⟩ := append_mem_ldiSeqsFirstZerosVal_two_layers
        hm₁ hmn ha₂_pos ha₂_le hw₂
      dsimp only
      exact Finset.mem_filter.mpr ⟨hmem, by simp [hwl]⟩
    · obtain ⟨hwS, _⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw_fz, _⟩ := mem_ldiSeqsFirstZerosVal.mp hwS
      rcases (mem_ldiSeqsFirstZeros.mp hw_fz).2.1 with ⟨tl, htl⟩
      dsimp only
      rw [← htl, List.drop_left' (List.length_replicate (n := m₁) (a := 0))]
    · dsimp only
      exact List.drop_left' (List.length_replicate (n := m₁) (a := 0))
  -- Partition `S_more` by `m₂ := ((wordLayers w).getD 1 []).length ∈ Icc 1 (n - m₁ - 1)`:
  let G (m₂ : ℕ) : Finset (List ℕ) :=
    S_more.filter fun w ↦ ((wordLayers w).getD 1 []).length = m₂
  have hSmore_eq : S_more = (Finset.Icc 1 (n - m₁ - 1)).biUnion G := by
    ext w
    simp only [G, S_more, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hwS, hne2⟩
      obtain ⟨w₂, restLayers, hwl, hm₂_pos, hm₂_le, _⟩ :=
        wordLayers_mem_ldiSeqsFirstZerosVal hm₁ ha₂_pos hwS
      have hrest_ne : restLayers ≠ [] := fun hr ↦ hne2 (by simp [hwl, hr])
      have hm₂_lt : w₂.length ≤ n - m₁ - 1 := by
        rcases restLayers with _ | ⟨τ₃, r₃⟩
        · exact absurd rfl hrest_ne
        · have hτ₃_pos := List.length_pos_of_ne_nil
            (mem_wordLayers_nonempty (hwl ▸ List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hl := (mem_ldiSeqs.mp (mem_ldiSeqsFirstZeros.mp
            (mem_ldiSeqsFirstZerosVal.mp hwS).1).1).1
          have hfl := congrArg List.length (wordLayers_flatten w)
          rw [hwl] at hfl; simp [hl] at hfl; omega
      have hget1 : (wordLayers w).getD 1 [] = w₂ := by simp [hwl]
      exact ⟨w₂.length, ⟨hm₂_pos, hm₂_lt⟩, ⟨hwS, hne2⟩, by rw [hget1]⟩
    · rintro ⟨_, _, hw, _⟩; exact hw
  have hG_card : ∀ m₂ ∈ Finset.Icc 1 (n - m₁ - 1),
      (G m₂).card =
        (∑ a ∈ Finset.Icc 1 (m₁ + m₂ - a₂),
          (ldiSeqsFirstZerosVal k (n - a₂) (m₁ + m₂ - a₂) a).card) +
        ((wdWords k m₂ a₂).card - 1) *
          (1 + ∑ s ∈ Finset.Ico (m₁ + m₂ - a₂) (n - a₂),
            ∑ a ∈ Finset.Icc 1 s, (ldiSeqsFirstZerosVal k (n - a₂) s a).card) := by
    intro m₂ hm₂
    obtain ⟨hm₂_pos, hm₂_lt⟩ := Finset.mem_Icc.mp hm₂
    let r := m₁ + m₂ - a₂
    let G_const := (G m₂).filter fun w ↦ (wordLayers w).getD 1 [] = List.replicate m₂ a₂
    let G_non := (G m₂).filter fun w ↦ (wordLayers w).getD 1 [] ≠ List.replicate m₂ a₂
    have hG_split : (G m₂).card = G_const.card + G_non.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    -- Helper extracting `(w₂, z)` for any `w ∈ G m₂`:
    have hextract : ∀ {w : List ℕ}, w ∈ G m₂ →
        let w₂ := (wordLayers w).getD 1 []
        let z := unglueSuffix m₁ m₂ a₂ w
        w₂ ∈ wdWords k m₂ a₂ ∧ z ∈ ldiSeqs k (n - a₂) ∧
          List.replicate r 0 <+: z ∧
          (w₂ = List.replicate m₂ a₂ → z ∈ ldiSeqsFirstZeros k (n - a₂) r) ∧
          glueThreeLayer m₁ m₂ a₂ w₂ z = w := by
      intro w hwG
      obtain ⟨hwSm, hm₂_eq⟩ := Finset.mem_filter.mp hwG
      obtain ⟨hwS, hne2⟩ := Finset.mem_filter.mp hwSm
      obtain ⟨w₂', restLayers, hwl, _, _, hw₂'_wd⟩ :=
        wordLayers_mem_ldiSeqsFirstZerosVal hm₁ ha₂_pos hwS
      have hget1 : (wordLayers w).getD 1 [] = w₂' := by simp [hwl]
      rw [hget1] at hm₂_eq
      have hrest_ne : restLayers ≠ [] := fun hr ↦ hne2 (by simp [hwl, hr])
      have hfl := wordLayers_flatten w
      rw [hwl, List.flatten_cons, List.flatten_cons] at hfl
      let hatW := restLayers.flatten
      have hhat_ne : hatW ≠ [] := by
        rcases restLayers with _ | ⟨τ₃, r₃⟩
        · exact absurd rfl hrest_ne
        · have hne₃ := mem_wordLayers_nonempty (hwl ▸ List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
          rcases List.exists_cons_of_ne_nil hne₃ with ⟨c, tl, hcr⟩
          simp [hatW, hcr]
      obtain ⟨hw_fz, _⟩ := mem_ldiSeqsFirstZerosVal.mp hwS
      obtain ⟨hw_ldi, _, _, _⟩ := mem_ldiSeqsFirstZeros.mp hw_fz
      obtain ⟨hw_len, hw_is, hw_ldw⟩ := mem_ldiSeqs.mp hw_ldi
      obtain ⟨hw_lw, hw_cards⟩ := isLayeredDepthWord_iff_wordLayers.mp hw_ldw
      have hdrop_w : w.drop (m₁ + m₂) = hatW := by
        have hw_assoc : w = (List.replicate m₁ 0 ++ w₂') ++ hatW := by
          rw [← hfl, List.append_assoc]
        rw [hw_assoc, List.drop_left' (by simp [hm₂_eq])]
      have hhat_ge : ∀ x ∈ hatW, a₂ ≤ x := by
        have hch : (w₂' :: restLayers).IsChain (fun τ₁ τ₂ ↦ ∀ u ∈ τ₁, ∀ v ∈ τ₂, u ≤ v) := by
          have hch_w := isLayeredWord_iff.mp hw_lw
          rw [hwl, List.isChain_cons_cons] at hch_w
          have hch_tl := hch_w.2
          have hmem_tl : ∀ σ ∈ w₂' :: restLayers, σ ≠ [] ∧ σ.Pairwise (· ≥ ·) := fun σ hσ ↦
            ⟨mem_wordLayers_nonempty (hwl ▸ List.mem_cons_of_mem _ hσ),
              mem_wordLayers_pairwise_ge (hwl ▸ List.mem_cons_of_mem _ hσ)⟩
          clear_value hatW
          generalize w₂' :: restLayers = M at hch_tl hmem_tl
          induction M with
          | nil => exact .nil
          | cons σ₁ M' ihm =>
            cases M' with
            | nil => exact List.isChain_singleton σ₁
            | cons σ₂ M'' =>
              rw [List.isChain_cons_cons] at hch_tl ⊢
              obtain ⟨hne₁, hpw₁⟩ := hmem_tl σ₁ List.mem_cons_self
              obtain ⟨hne₂, hpw₂⟩ := hmem_tl σ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              refine ⟨fun u hu v hv ↦ ?_,
                ihm hch_tl.2 fun σ hσ ↦ hmem_tl σ (List.mem_cons_of_mem _ hσ)⟩
              rcases List.exists_cons_of_ne_nil hne₁ with ⟨c₁, rc₁, rfl⟩
              have huc : u ≤ c₁ := by
                rcases List.mem_cons.mp hu with rfl | hur
                · exact le_rfl
                · exact (List.pairwise_cons.mp hpw₁).1 u hur
              have hlast_v : σ₂.getLast hne₂ ≤ v := by
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
                rw [List.getLast_eq_getElem hne₂]
                rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt | heq
                · exact (List.pairwise_iff_getElem.mp hpw₂) idx (σ₂.length - 1) hidx _ hlt
                · simp [heq]
              exact huc.trans ((hch_tl.1 c₁ (Option.mem_def.mpr rfl) _
                (Option.mem_def.mpr (List.getLast?_eq_some_getLast hne₂))).trans hlast_v)
        have ha₂_mem : a₂ ∈ w₂' := List.mem_of_mem_head? (mem_wdWords.mp hw₂'_wd).2.1
        exact isChain_forall_le_flatten_aux
          (fun σ hσ ↦ mem_wordLayers_nonempty
            (hwl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ)))
          hch a₂ ha₂_mem
      let z := unglueSuffix m₁ m₂ a₂ w
      have hz_eq : z = List.replicate r 0 ++ hatW.map (· - a₂) := by
        simp [z, unglueSuffix, hdrop_w, r]
      have hhat_len : hatW.length = n - m₁ - m₂ := by
        have hlen_fl := congrArg List.length hfl
        rw [List.length_append, List.length_append, List.length_replicate, hm₂_eq, hw_len]
          at hlen_fl
        dsimp only [hatW]
        omega
      have hz_len : z.length = n - a₂ := by
        simp [hz_eq, hhat_len, r]; omega
      have hz_is : IsInversionSeq z := by
        rw [hz_eq, isInversionSeq_iff_getElem]
        intro i hi
        simp only [List.length_append, List.length_replicate, List.length_map, hhat_len] at hi
        rcases lt_or_ge i r with hir | hir
        · rw [List.getElem_append_left (by simp [hir]), List.getElem_replicate]; omega
        · rw [List.getElem_append_right (by simp [hir])]
          simp only [List.length_replicate, List.getElem_map]
          have hq : i - r < hatW.length := by omega
          have hidx_w : m₁ + m₂ + (i - r) < w.length := by omega
          have hw_b := (isInversionSeq_iff_getElem w).mp hw_is (m₁ + m₂ + (i - r)) hidx_w
          have hw_val : w[m₁ + m₂ + (i - r)] = hatW[i - r] := by
            have hfl' : (List.replicate m₁ 0 ++ w₂') ++ hatW = w := by
              rw [List.append_assoc]; exact hfl
            have h := congrArg (fun l : List ℕ ↦ l[m₁ + m₂ + (i - r)]?) hfl'
            rw [List.getElem?_append_right (by simp [hm₂_eq]),
              List.getElem?_eq_getElem (by simp [hm₂_eq, hq]),
              List.getElem?_eq_getElem hidx_w] at h
            simpa [hm₂_eq] using h.symm
          rw [← hw_val]; dsimp only [r] at *; omega
      -- Show `z` is layered of depth `≤ k` via `List.replicate r 0 :: restLayers.map (map (- a₂))`:
      have hz_ldw : IsLayeredDepthWord k z := by
        refine ⟨List.replicate r 0 :: restLayers.map (fun σ ↦ σ.map (· - a₂)), ?_, ?_, ?_⟩
        · rw [List.flatten_cons, hz_eq]; congr 1
          have hflat_sub : ∀ L : List (List ℕ),
              (L.map (fun σ ↦ σ.map (· - a₂))).flatten = L.flatten.map (· - a₂) := by
            intro L
            induction L with
            | nil => rfl
            | cons σ R' ihr => simp only [List.map_cons, List.flatten_cons, List.map_append, ihr]
          exact hflat_sub restLayers
        · intro σ hσ
          rcases List.mem_cons.mp hσ with rfl | hσ'
          · exact ⟨r, 0, by omega, replicate_mem_wdWords k (by omega) 0⟩
          · rcases List.mem_map.mp hσ' with ⟨τ, hτ, rfl⟩
            have hτ_mem_w : τ ∈ wordLayers w :=
              hwl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hτ)
            have hτ_ne := mem_wordLayers_nonempty hτ_mem_w
            have hτ_pw := mem_wordLayers_pairwise_ge hτ_mem_w
            have hτ_card := hw_cards τ hτ_mem_w
            have hτ_ge : ∀ x ∈ τ, a₂ ≤ x := fun x hx ↦
              hhat_ge x (List.mem_flatten.mpr ⟨τ, hτ, hx⟩)
            rcases List.exists_cons_of_ne_nil hτ_ne with ⟨c, rc, rfl⟩
            have hfs : ((c :: rc).map (· - a₂)).toFinset.card = (c :: rc).toFinset.card := by
              have hinj : ∀ x ∈ (c :: rc).toFinset, ∀ y ∈ (c :: rc).toFinset,
                  x - a₂ = y - a₂ → x = y := fun x hx y hy heq ↦ by
                have := hτ_ge x (List.mem_toFinset.mp hx)
                have := hτ_ge y (List.mem_toFinset.mp hy)
                omega
              have himg : ((c :: rc).map (· - a₂)).toFinset =
                  (c :: rc).toFinset.image (· - a₂) := by ext v; simp
              rw [himg, Finset.card_image_of_injOn hinj]
            exact ⟨(c :: rc).length, c - a₂, by simp,
              mem_wdWords.mpr ⟨by simp, by simp,
                List.Pairwise.map _ (fun _ _ h ↦ Nat.sub_le_sub_right h a₂) hτ_pw,
                hfs ▸ hτ_card⟩⟩
        · rcases restLayers with _ | ⟨τ₃, r₃⟩
          · exact absurd rfl hrest_ne
          · rw [List.map_cons, List.isChain_cons_cons]
            refine ⟨fun x hx _ _ ↦ by rw [List.eq_of_mem_replicate hx]; omega, ?_⟩
            rw [← List.map_cons, List.isChain_map]
            have hch_w := isLayeredWord_iff.mp hw_lw
            rw [hwl, List.isChain_cons_cons, List.isChain_cons_cons] at hch_w
            have hch_r := hch_w.2.2
            have hmem_r : ∀ σ ∈ τ₃ :: r₃, σ ≠ [] ∧ σ.Pairwise (· ≥ ·) := fun σ hσ ↦
              ⟨mem_wordLayers_nonempty
                (hwl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ)),
               mem_wordLayers_pairwise_ge
                (hwl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ))⟩
            clear_value hatW
            generalize τ₃ :: r₃ = R at hch_r hmem_r
            induction R with
            | nil => exact .nil
            | cons σ₁ R' ihr =>
              cases R' with
              | nil => exact List.isChain_singleton σ₁
              | cons σ₂ R'' =>
                rw [List.isChain_cons_cons] at hch_r ⊢
                obtain ⟨hne₁, hpw₁⟩ := hmem_r σ₁ List.mem_cons_self
                obtain ⟨hne₂, hpw₂⟩ := hmem_r σ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
                refine ⟨fun x hx y hy ↦ ?_,
                  ihr hch_r.2 fun σ hσ ↦ hmem_r σ (List.mem_cons_of_mem _ hσ)⟩
                rcases List.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
                rcases List.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
                rcases List.exists_cons_of_ne_nil hne₁ with ⟨c₁, rc₁, rfl⟩
                have hx_c₁ : x₀ ≤ c₁ := by
                  rcases List.mem_cons.mp hx₀ with rfl | hxr
                  · exact le_rfl
                  · exact (List.pairwise_cons.mp hpw₁).1 x₀ hxr
                have hlast_y : σ₂.getLast hne₂ ≤ y₀ := by
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy₀
                  rw [List.getLast_eq_getElem hne₂]
                  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt | heq
                  · exact (List.pairwise_iff_getElem.mp hpw₂) idx (σ₂.length - 1) hidx _ hlt
                  · simp [heq]
                have hxy₀ := hx_c₁.trans
                  ((hch_r.1 c₁ (Option.mem_def.mpr rfl) _
                    (Option.mem_def.mpr (List.getLast?_eq_some_getLast hne₂))).trans hlast_y)
                exact Nat.sub_le_sub_right hxy₀ a₂
      have hz_ldi : z ∈ ldiSeqs k (n - a₂) := mem_ldiSeqs.mpr ⟨hz_len, hz_is, hz_ldw⟩
      have hpfx_z : List.replicate r 0 <+: z := ⟨hatW.map (· - a₂), hz_eq.symm⟩
      have hglue : glueThreeLayer m₁ m₂ a₂ w₂' z = w := by
        have hdrop_z : z.drop r = hatW.map (· - a₂) := by
          rw [hz_eq, List.drop_left' (List.length_replicate (n := r) (a := 0))]
        have hmap_add : (hatW.map (· - a₂)).map (· + a₂) = hatW :=
          List.ext_getElem (by simp) fun i hi _ ↦ by
            have hi' : i < hatW.length := by simpa using hi
            have := hhat_ge hatW[i] (List.getElem_mem hi')
            simp only [List.getElem_map]; omega
        simp only [glueThreeLayer, r, hdrop_z, hmap_add, List.append_assoc]
        exact hfl
      refine ⟨by rw [hget1, ← hm₂_eq]; exact hw₂'_wd, hz_ldi, hpfx_z,
        fun hrep_w₂ ↦ ?_, by rw [hget1]; exact hglue⟩
      rw [hget1] at hrep_w₂
      rcases restLayers with _ | ⟨τ₃, r₃⟩
      · exact absurd rfl hrest_ne
      · have hch_brk := wordLayers_isChain_last_lt_head w
        rw [hwl, List.isChain_cons_cons, List.isChain_cons_cons] at hch_brk
        have hw₂_ne : w₂' ≠ [] := by rintro rfl; simp at hm₂_eq; omega
        have hτ₃_ne := mem_wordLayers_nonempty
          (hwl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases List.exists_cons_of_ne_nil hτ₃_ne with ⟨c₃, rc₃, rfl⟩
        have hlt_c₃ : a₂ < c₃ := by
          have := hch_brk.2.1 _
            (Option.mem_def.mpr (List.getLast?_eq_some_getLast hw₂_ne)) c₃ (Option.mem_def.mpr rfl)
          have hlast_a₂ : w₂'.getLast hw₂_ne = a₂ := by
            obtain ⟨x, hx_eq, hx_mem⟩ : ∃ x, w₂'.getLast hw₂_ne = x ∧ x ∈ w₂' :=
              ⟨_, rfl, List.getLast_mem hw₂_ne⟩
            rw [hrep_w₂] at hx_mem
            exact hx_eq.trans (List.eq_of_mem_replicate hx_mem)
          rwa [hlast_a₂] at this
        have hget_z : z.getD r 0 = c₃ - a₂ := by
          rw [hz_eq, List.getD_eq_getElem _ _ (by simp [hatW]),
            List.getElem_append_right (by simp)]
          simp [hatW]
        exact mem_ldiSeqsFirstZeros.mpr ⟨hz_ldi, hpfx_z, by rw [hz_len]; omega,
          by rw [hget_z]; omega⟩
    have hG_const : G_const.card =
        ∑ a ∈ Finset.Icc 1 r, (ldiSeqsFirstZerosVal k (n - a₂) r a).card := by
      rw [← card_ldiSeqsFirstZeros_eq_sum_val]
      refine Finset.card_nbij' (unglueSuffix m₁ m₂ a₂)
        (glueThreeLayer m₁ m₂ a₂ (List.replicate m₂ a₂))
        (fun w hw ↦ ?_) (fun z hz ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
      · obtain ⟨hwG, hrep⟩ := Finset.mem_filter.mp hw
        exact (hextract hwG).2.2.2.1 hrep
      · obtain ⟨hz_ldi, hpfx_z, _, hpos_z⟩ := mem_ldiSeqsFirstZeros.mp hz
        obtain ⟨hmem_w, restLayers, hrest_ne, hwl_w, _⟩ :=
          three_layer_bijection_props hm₁ ha₂_pos ha₂_le hm₂_pos hm₂_lt
            (replicate_mem_wdWords k hm₂_pos a₂) hz_ldi hpfx_z (fun _ ↦ hpos_z)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hmem_w, ?_⟩, ?_⟩, ?_⟩
        · rw [hwl_w]; rcases restLayers with _ | _ <;> [exact absurd rfl hrest_ne; simp]
        · simp [hwl_w]
        · simp [hwl_w]
      · obtain ⟨hwG, hrep⟩ := Finset.mem_filter.mp hw
        rw [← hrep]; exact (hextract hwG).2.2.2.2
      · obtain ⟨hz_ldi, hpfx_z, _, hpos_z⟩ := mem_ldiSeqsFirstZeros.mp hz
        exact (three_layer_bijection_props hm₁ ha₂_pos ha₂_le hm₂_pos hm₂_lt
          (replicate_mem_wdWords k hm₂_pos a₂) hz_ldi hpfx_z (fun _ ↦ hpos_z)).2.choose_spec.2.2
    have hG_non : G_non.card = ((wdWords k m₂ a₂).card - 1) *
        (1 + ∑ s ∈ Finset.Ico r (n - a₂),
          ∑ a ∈ Finset.Icc 1 s, (ldiSeqsFirstZerosVal k (n - a₂) s a).card) := by
      let W_non := (wdWords k m₂ a₂).erase (List.replicate m₂ a₂)
      let Z_pfx := (ldiSeqs k (n - a₂)).filter fun z ↦ List.replicate r 0 <+: z
      have hcard_W : W_non.card = (wdWords k m₂ a₂).card - 1 :=
        Finset.card_erase_of_mem (replicate_mem_wdWords k hm₂_pos a₂)
      have hcard_Z : Z_pfx.card = 1 + ∑ s ∈ Finset.Ico r (n - a₂),
          ∑ a ∈ Finset.Icc 1 s, (ldiSeqsFirstZerosVal k (n - a₂) s a).card := by
        rw [card_ldiSeqs_with_zero_prefix k (n - a₂) r (by omega)]
        congr 1
        exact Finset.sum_congr rfl fun s _ ↦ card_ldiSeqsFirstZeros_eq_sum_val k (n - a₂) s
      rw [← hcard_W, ← hcard_Z, ← Finset.card_product]
      refine Finset.card_nbij' (fun w ↦ ((wordLayers w).getD 1 [], unglueSuffix m₁ m₂ a₂ w))
        (fun p ↦ glueThreeLayer m₁ m₂ a₂ p.1 p.2)
        (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_)
      · obtain ⟨hwG, hne_rep⟩ := Finset.mem_filter.mp hw
        obtain ⟨hw₂_wd, hz_ldi, hpfx_z, _, _⟩ := hextract hwG
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hne_rep, hw₂_wd⟩,
           Finset.mem_filter.mpr ⟨hz_ldi, hpfx_z⟩⟩)
      · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        obtain ⟨hne_rep, hw₂_wd⟩ := Finset.mem_erase.mp hp₁
        obtain ⟨hz_ldi, hpfx_z⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hmem_w, restLayers, hrest_ne, hwl_w, _⟩ :=
          three_layer_bijection_props hm₁ ha₂_pos ha₂_le hm₂_pos hm₂_lt
            hw₂_wd hz_ldi hpfx_z (fun hr ↦ absurd hr hne_rep)
        dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hmem_w, ?_⟩, ?_⟩, ?_⟩
        · rw [hwl_w]; rcases restLayers with _ | _ <;> [exact absurd rfl hrest_ne; simp]
        · simp [hwl_w, (mem_wdWords.mp hw₂_wd).1]
        · simp [hwl_w, hne_rep]
      · obtain ⟨hwG, _⟩ := Finset.mem_filter.mp hw
        dsimp only; exact (hextract hwG).2.2.2.2
      · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        obtain ⟨hne_rep, hw₂_wd⟩ := Finset.mem_erase.mp hp₁
        obtain ⟨hz_ldi, hpfx_z⟩ := Finset.mem_filter.mp hp₂
        have hpr := three_layer_bijection_props hm₁ ha₂_pos ha₂_le hm₂_pos hm₂_lt
          hw₂_wd hz_ldi hpfx_z (fun hr ↦ absurd hr hne_rep)
        rcases hpr.2 with ⟨restLayers, _, hwl_w, hung⟩
        dsimp only
        exact Prod.ext (by simp [hwl_w]) hung
    rw [hG_split, hG_const, hG_non]
  have hSmore : S_more.card = ∑ m₂ ∈ Finset.Icc 1 (n - m₁ - 1), (G m₂).card := by
    rw [hSmore_eq, Finset.card_biUnion]
    intro m₂a _ m₂b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hwa hwb
    exact hne ((Finset.mem_filter.mp hwa).2.symm.trans (Finset.mem_filter.mp hwb).2)
  change S.card = _
  rw [hsplit_S, hStwo, hSmore, Finset.sum_congr rfl hG_card]; rfl

/-- Sharp repaired Proposition `(E2)`: for every `k : ℕ` and `1 ≤ m_1 < n`,
`|LDI_k(n, m_1)| = repairedE2Sum k n m₁`. -/
theorem card_ldiSeqsFirstZeros_eq_repairedE2 (k n m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hmn : m₁ < n) :
    (ldiSeqsFirstZeros k n m₁).card = repairedE2Sum k n m₁ := by
  rw [card_ldiSeqsFirstZeros_eq_sum_val, repairedE2Sum]
  exact Finset.sum_congr rfl fun a₂ ha₂ ↦
    card_ldiSeqsFirstZerosVal_eq_repaired k n m₁ a₂ hm₁ hmn
      (Finset.mem_Icc.mp ha₂).1 (Finset.mem_Icc.mp ha₂).2

/-! ### 4. Canonical `Combinatorics.InversionSequence` counterparts for `LDI_k` -/

/-- The finset of canonical inversion sequences `ρ : Combinatorics.InversionSequence n` whose
underlying word `inversionSeqToList ρ` is layered weakly decreasing of depth at most `k`. -/
def canonicalLdiSeqs (k n : ℕ) : Finset (Combinatorics.InversionSequence n) :=
  Finset.univ.filter fun ρ ↦ IsLayeredDepthWord k (inversionSeqToList ρ)

theorem canonicalLdiSeqs_def (k n : ℕ) :
    canonicalLdiSeqs k n =
      Finset.univ.filter fun ρ ↦ IsLayeredDepthWord k (inversionSeqToList ρ) := rfl

@[simp, grind =] theorem mem_canonicalLdiSeqs {k n : ℕ}
    {ρ : Combinatorics.InversionSequence n} :
    ρ ∈ canonicalLdiSeqs k n ↔ IsLayeredDepthWord k (inversionSeqToList ρ) := by
  simp only [canonicalLdiSeqs, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =] theorem card_canonicalLdiSeqs (k n : ℕ) :
    (canonicalLdiSeqs k n).card = (ldiSeqs k n).card := by
  refine Finset.card_bij (fun ρ _ ↦ inversionSeqToList ρ) ?_ ?_ ?_
  · intro ρ hρ
    exact mem_ldiSeqs.mpr ⟨length_inversionSeqToList ρ, isInversionSeq_inversionSeqToList ρ,
      mem_canonicalLdiSeqs.mp hρ⟩
  · intro _ _ _ _ h; exact inversionSeqToList_injective h
  · intro w hw
    obtain ⟨hl, his, hldw⟩ := mem_ldiSeqs.mp hw
    have hw_mem : w ∈ inversionSeqs n := mem_inversionSeqs.mpr ⟨hl, his⟩
    refine ⟨inversionSeqsEquiv n ⟨w, hw_mem⟩, ?_, inversionSeqToList_inversionSeqsEquiv _⟩
    rw [mem_canonicalLdiSeqs, inversionSeqToList_inversionSeqsEquiv]
    exact hldw

/-- Sharp repaired Proposition `(E1)` on canonical `Combinatorics.InversionSequence n`:
for every `k : ℕ` and `1 ≤ n`, `|canonicalLdiSeqs k n| = repairedE1Sum k n`. -/
theorem card_canonicalLdiSeqs_eq_repairedE1Sum {k n : ℕ} (hn : 1 ≤ n) :
    (canonicalLdiSeqs k n).card = repairedE1Sum k n := by
  rw [card_canonicalLdiSeqs, card_ldiSeqs_eq_repairedE1Sum k n hn]

/-- Canonical `Combinatorics.InversionSequence n` counterpart of the sharp depth-`k` pop-stack
correspondence (`1 ≤ k`): the depth-`k` pop-stack sortable canonical inversion sequences of length
`n` are precisely `canonicalLdiSeqs (k - 1) n`. -/
theorem filter_isDepthPopStackSortableWord_canonicalInvSeqs_eq_ldiSeqs_pred
    (n k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsDepthPopStackSortableWord k (inversionSeqToList ρ)) = canonicalLdiSeqs (k - 1) n := by
  ext ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_canonicalLdiSeqs]
  have hmem := inversionSeqToList_mem_inversionSeqs ρ
  have heq := filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred n k hk
  have hiff : inversionSeqToList ρ ∈ (inversionSeqs n).filter (IsDepthPopStackSortableWord k) ↔
      inversionSeqToList ρ ∈ ldiSeqs (k - 1) n := by rw [heq]
  simpa only [Finset.mem_filter, mem_ldiSeqs, hmem, true_and, length_inversionSeqToList,
    isInversionSeq_inversionSeqToList] using hiff

/-- The canonical `Combinatorics.InversionSequence n` counterpart of `LDI_k(n, m_1)`: layered
depth-`k` inversion sequences beginning with `m_1` zeros followed by a positive entry at index
`m_1`. -/
def canonicalLdiSeqsFirstZeros (k n m₁ : ℕ) : Finset (Combinatorics.InversionSequence n) :=
  (canonicalLdiSeqs k n).filter fun ρ ↦
    (∀ i : Fin n, (i : ℕ) < m₁ → (ρ i : ℕ) = 0) ∧ ∃ hm : m₁ < n, 0 < (ρ ⟨m₁, hm⟩ : ℕ)

theorem canonicalLdiSeqsFirstZeros_def (k n m₁ : ℕ) :
    canonicalLdiSeqsFirstZeros k n m₁ = (canonicalLdiSeqs k n).filter fun ρ ↦
      (∀ i : Fin n, (i : ℕ) < m₁ → (ρ i : ℕ) = 0) ∧ ∃ hm : m₁ < n, 0 < (ρ ⟨m₁, hm⟩ : ℕ) := rfl

@[simp, grind =] theorem mem_canonicalLdiSeqsFirstZeros {k n m₁ : ℕ}
    {ρ : Combinatorics.InversionSequence n} :
    ρ ∈ canonicalLdiSeqsFirstZeros k n m₁ ↔
      IsLayeredDepthWord k (inversionSeqToList ρ) ∧
        (∀ i : Fin n, (i : ℕ) < m₁ → (ρ i : ℕ) = 0) ∧
        ∃ hm : m₁ < n, 0 < (ρ ⟨m₁, hm⟩ : ℕ) := by
  simp only [canonicalLdiSeqsFirstZeros, Finset.mem_filter, mem_canonicalLdiSeqs]

private lemma inversionSeqToList_mem_ldiSeqsFirstZeros_iff {k n m₁ : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    inversionSeqToList ρ ∈ ldiSeqsFirstZeros k n m₁ ↔ ρ ∈ canonicalLdiSeqsFirstZeros k n m₁ := by
  rw [mem_ldiSeqsFirstZeros, mem_canonicalLdiSeqsFirstZeros, mem_ldiSeqs]
  have hl : (inversionSeqToList ρ).length = n := length_inversionSeqToList ρ
  have his : IsInversionSeq (inversionSeqToList ρ) := isInversionSeq_inversionSeqToList ρ
  simp only [hl, his, true_and]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨tl, htl⟩, hm_lt, hpos⟩
    refine ⟨fun i hi ↦ ?_, hm_lt, ?_⟩
    · rw [← getElem_inversionSeqToList ρ i.1 (by rw [hl]; exact i.isLt)]
      have h := congrArg (fun l : List ℕ ↦ l[i.1]?) htl
      rw [List.getElem?_append_left (by simp [hi]),
        List.getElem?_eq_getElem (by simp [hi]), List.getElem_replicate,
        List.getElem?_eq_getElem (by rw [hl]; exact i.isLt), Option.some.injEq] at h
      exact h.symm
    · rw [← getElem_inversionSeqToList ρ m₁ (by rw [hl]; exact hm_lt),
        ← List.getD_eq_getElem _ 0 (by rw [hl]; exact hm_lt)]
      exact hpos
  · rintro ⟨hzero, hm_lt, hpos⟩
    refine ⟨⟨(inversionSeqToList ρ).drop m₁, ?_⟩, hm_lt, ?_⟩
    · conv_rhs => rw [← List.take_append_drop m₁ (inversionSeqToList ρ)]
      congr 1
      refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
      rw [List.length_replicate] at hj₁
      rw [List.getElem_replicate, List.getElem_take,
        getElem_inversionSeqToList ρ j (by rw [hl]; omega)]
      exact (hzero ⟨j, by omega⟩ hj₁).symm
    · rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hm_lt), getElem_inversionSeqToList]
      exact hpos

@[simp, grind =] theorem card_canonicalLdiSeqsFirstZeros (k n m₁ : ℕ) :
    (canonicalLdiSeqsFirstZeros k n m₁).card = (ldiSeqsFirstZeros k n m₁).card := by
  refine Finset.card_bij (fun ρ _ ↦ inversionSeqToList ρ) ?_ ?_ ?_
  · intro ρ hρ
    exact (inversionSeqToList_mem_ldiSeqsFirstZeros_iff ρ).mpr hρ
  · intro _ _ _ _ h; exact inversionSeqToList_injective h
  · intro w hw
    have hw_ldi := (mem_ldiSeqsFirstZeros.mp hw).1
    obtain ⟨hl, his, _⟩ := mem_ldiSeqs.mp hw_ldi
    have hw_mem : w ∈ inversionSeqs n := mem_inversionSeqs.mpr ⟨hl, his⟩
    refine ⟨inversionSeqsEquiv n ⟨w, hw_mem⟩, ?_, inversionSeqToList_inversionSeqsEquiv _⟩
    rw [← inversionSeqToList_mem_ldiSeqsFirstZeros_iff, inversionSeqToList_inversionSeqsEquiv]
    exact hw

/-- Sharp repaired Proposition `(E2)` on canonical `Combinatorics.InversionSequence n`:
for every `k : ℕ` and `1 ≤ m_1 < n`, `|canonicalLdiSeqsFirstZeros k n m_1| = repairedE2Sum k n m_1`.
-/
theorem card_canonicalLdiSeqsFirstZeros_eq_repairedE2 (k n m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hmn : m₁ < n) :
    (canonicalLdiSeqsFirstZeros k n m₁).card = repairedE2Sum k n m₁ := by
  rw [card_canonicalLdiSeqsFirstZeros, card_ldiSeqsFirstZeros_eq_repairedE2 k n m₁ hm₁ hmn]

end Papers.arxiv_2401_06662
