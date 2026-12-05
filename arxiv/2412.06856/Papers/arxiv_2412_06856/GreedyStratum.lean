module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Neubauer, Harmony Vargas, "A note
   on Diagonal sequences of integer partitions", arXiv:2412.06856 (v1),
   https://arxiv.org/abs/2412.06856. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06856.Majorization
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Greedy Construction of Stratified Upper Extrema in $[d]_k^*$

This module formalizes row-prepending duality and the recursive greedy construction of the maximal
partition $\overline{\gamma} = (\gamma_1, \gamma_2, \dots, \gamma_t) \in [d]_k^*$ from Section 3 of
Michael Neubauer and Harmony Vargas, *A note on Diagonal sequences of integer partitions*
(`arXiv:2412.06856v1`), proved under standard Lean axioms on `Nat.Partition.Dominates` from
`TauCeti`.

## Main declarations

* `Papers.arxiv_2412_06856.prependFirstRow`: prepending a first row of length `k` to a partition
  of `n - k` whose largest part is at most `k`, dual to `unpeelFirstCol`.
* `Papers.arxiv_2412_06856.greedyNextCandidates`,
  `Papers.arxiv_2412_06856.greedyNextMaxPart`,
  `Papers.arxiv_2412_06856.greedyUpperWithMaxPart`,
  `Papers.arxiv_2412_06856.greedyUpperWithMaxPart_mem`: the recursive greedy construction of
  $\overline{\gamma} = (\gamma_1, \gamma_2, \dots, \gamma_t)$ and proof that
  $\overline{\gamma} \in [d]_k^*$.

## Source correspondence

* `main.tex`, Section 3 (lines 405–408):
  `prependFirstRow`, `greedyNextCandidates`, `greedyNextMaxPart`, `greedyUpperWithMaxPart`, and
  `greedyUpperWithMaxPart_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

private theorem sum_Icc_succ_right_gs {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]

/-! ### Row-prepending and conjugation duality with first-column peeling -/

/-- Non-emptiness of `diagClassOfLength n d k` is equivalent to non-emptiness of
`diagClassWithMaxPart n d k`. -/
theorem nonempty_diagClassOfLength_iff_withMaxPart {n k : ℕ} {d : List ℕ} :
    (diagClassOfLength n d k).Nonempty ↔ (diagClassWithMaxPart n d k).Nonempty :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨(diagClassOfLengthEquivWithMaxPart n d k ⟨α, hα⟩).1,
      (diagClassOfLengthEquivWithMaxPart n d k ⟨α, hα⟩).2⟩,
   fun ⟨α, hα⟩ ↦ ⟨((diagClassOfLengthEquivWithMaxPart n d k).symm ⟨α, hα⟩).1,
      ((diagClassOfLengthEquivWithMaxPart n d k).symm ⟨α, hα⟩).2⟩⟩

/-- Whenever `diagClassWithMaxPart n d k` is non-empty, `k ≤ n`. -/
theorem le_n_of_nonempty_diagClassWithMaxPart {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) : k ≤ n :=
  le_n_of_nonempty_diagClassOfLength (nonempty_diagClassOfLength_iff_withMaxPart.mpr hne)

/-- Conjugating `peelFirstColOfLength γ hk` shifts the 1-indexed parts of `γ.conjugate` by one.
-/
theorem partAt_conjugate_peelFirstColOfLength {n k : ℕ} (γ : n.Partition)
    (hk : γ.parts.card = k) {i : ℕ} (hi : 1 ≤ i) :
    partAt (peelFirstColOfLength γ hk).conjugate i = partAt γ.conjugate (i + 1) := by
  let β := peelFirstColOfLength γ hk
  have hcol : ∀ j : ℕ, j < (YoungDiagram.ofPartition β).colLen (i - 1) ↔
      j < (YoungDiagram.ofPartition γ).colLen i := fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
      ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
      ← partAt_succ, ← partAt_succ, partAt_peelFirstColOfLength γ hk (j + 1)]
    omega
  have hcol_eq : (YoungDiagram.ofPartition β).colLen (i - 1) =
      (YoungDiagram.ofPartition γ).colLen i :=
    le_antisymm
      (by by_contra hgt; exact absurd ((hcol _).mp (by omega)) (lt_irrefl _))
      (by by_contra hgt; exact absurd ((hcol _).mpr (by omega)) (lt_irrefl _))
  rw [partAt_of_pos _ hi, partAt_succ, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.rowLen_transpose, hcol_eq]

/-- Removing the first row of `α` when `partAt α 1 = k` produces the peeled diagonal list
`peelFirstColDiag k (diagList α)`. -/
theorem diagList_eraseFirstRow_eq_peelFirstColDiag {n k : ℕ} (α : n.Partition)
    (hk : partAt α 1 = k) :
    diagList (eraseFirstRow α) = peelFirstColDiag k (diagList α) := by
  have hk_conj : α.conjugate.parts.card = k := by rw [card_parts_conjugate, hk]
  let β := (peelFirstColOfLength α.conjugate hk_conj).conjugate
  have hseq : diagSeq (eraseFirstRow α) = diagSeq β := by
    funext m; rw [diagSeq_def, diagSeq_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine and_congr_right fun hi ↦ ?_
    have hp := partAt_conjugate_peelFirstColOfLength α.conjugate hk_conj hi.1
    rw [α.conjugate_conjugate] at hp
    rw [partAt_eraseFirstRow α hi.1]
    change m ≤ partAt α (i + 1) + i - 1 ↔ m ≤ partAt β i + i - 1
    rw [hp]
  have hlen : diagLength (eraseFirstRow α) = diagLength β := by
    rw [diagLength_def, diagLength_def, hseq, hk]
  have heq : diagList (eraseFirstRow α) = diagList β := by
    rw [diagList_def, diagList_def, hseq, hlen]
  rw [heq]; dsimp only [β]
  rw [diagList_conjugate, diagList_peelFirstColOfLength, diagList_conjugate]

/-- Prepending a first row of length `k` to a partition `β` of `n - k` with `partAt β 1 ≤ k`,
defined dually via `unpeelFirstCol` on `β.conjugate`. -/
def prependFirstRow {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : partAt β 1 ≤ k) : n.Partition :=
  (unpeelFirstCol k hkn β.conjugate (by rw [card_parts_conjugate]; exact hβ)).conjugate

/-- Unfolding lemma for `prependFirstRow`. -/
theorem prependFirstRow_def {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : partAt β 1 ≤ k) :
    prependFirstRow k hkn β hβ =
      (unpeelFirstCol k hkn β.conjugate (by rw [card_parts_conjugate]; exact hβ)).conjugate := by
  unfold prependFirstRow; rfl

/-- The largest part of `prependFirstRow k hkn β hβ` equals `k`. -/
@[simp, grind =]
theorem partAt_prependFirstRow_one {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : partAt β 1 ≤ k) :
    partAt (prependFirstRow k hkn β hβ) 1 = k := by
  rw [prependFirstRow_def, partAt_conjugate_one, card_parts_unpeelFirstCol]

/-- For `1 ≤ i`, the `(i + 1)`-th part of `prependFirstRow k hkn β hβ` equals `partAt β i`. -/
theorem partAt_prependFirstRow_succ {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : partAt β 1 ≤ k) {i : ℕ} (hi : 1 ≤ i) :
    partAt (prependFirstRow k hkn β hβ) (i + 1) = partAt β i := by
  let u := unpeelFirstCol k hkn β.conjugate (by rw [card_parts_conjugate]; exact hβ)
  have hp := partAt_conjugate_peelFirstColOfLength u
    (card_parts_unpeelFirstCol k hkn β.conjugate _) hi
  rw [peelFirstColOfLength_unpeelFirstCol, β.conjugate_conjugate] at hp
  exact hp.symm

/-- Prepending a first row of length `k` preserves and reflects dominance order. -/
theorem dominates_prependFirstRow_iff {n : ℕ} (k : ℕ) (hkn : k ≤ n) {β₁ β₂ : (n - k).Partition}
    (hβ₁ : partAt β₁ 1 ≤ k) (hβ₂ : partAt β₂ 1 ≤ k) :
    (prependFirstRow k hkn β₁ hβ₁).Dominates (prependFirstRow k hkn β₂ hβ₂) ↔
      β₁.Dominates β₂ := by
  rw [prependFirstRow_def, prependFirstRow_def, Nat.Partition.conjugate_dominates_conjugate_iff,
    dominates_unpeelFirstCol_iff, Nat.Partition.conjugate_dominates_conjugate_iff]

/-- If `diagClassWithMaxPart n d k` is non-empty and `diagList β = peelFirstColDiag k d`, then
`prependFirstRow k hkn β hβ` belongs to `diagClassWithMaxPart n d k`. -/
theorem prependFirstRow_mem_diagClassWithMaxPart {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (hkn : k ≤ n) {β : (n - k).Partition}
    (hβ : partAt β 1 ≤ k) (hdβ : diagList β = peelFirstColDiag k d) :
    prependFirstRow k hkn β hβ ∈ diagClassWithMaxPart n d k := by
  have hne_len := nonempty_diagClassOfLength_iff_withMaxPart.mpr hne
  have hcond := (diagList_eq_peelFirstColDiag_iff hne_len).mp (by rw [diagList_conjugate, hdβ])
  rcases hne_len with ⟨α₀, hα₀⟩
  have hd₀ := (mem_diagClassOfLength.mp hα₀).1
  let u := unpeelFirstCol k hkn β.conjugate (by rw [card_parts_conjugate]; exact hβ)
  have hdu : diagList u = d := by
    rw [← hd₀]; apply diagList_eq_iff.mpr; funext r
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with h1 | _
      · rw [← h1]; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · rw [diagSeq_one u hn_pos, diagSeq_one α₀ hn_pos]
      · let m := r - 1; have hm1 : 1 ≤ m := by omega
        rw [show r = m + 1 by omega]
        have hpeel_u := diagSeq_peelFirstColOfLength u
          (card_parts_unpeelFirstCol k hkn β.conjugate _) hm1
        rw [peelFirstColOfLength_unpeelFirstCol] at hpeel_u
        have hβm := hcond m hm1
        rw [← hd₀, show (diagList α₀).getD m 0 = diagSeq α₀ (m + 1) by
          simpa using getD_diagList α₀ (k := m + 1) (by omega)] at hβm
        rw [hβm] at hpeel_u
        split_ifs at hpeel_u with hmk
        · have hp_u : 0 < diagSeq u (m + 1) := by
            rw [diagSeq_def, Finset.card_pos]
            refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
            have hu_card : u.parts.card = k := card_parts_unpeelFirstCol k hkn β.conjugate _
            have hpos := (partAt_pos_iff (α := u) (i := m + 1)).mpr ⟨by omega, by omega⟩
            omega
          have hp_α₀ : 0 < diagSeq α₀ (m + 1) := by
            rw [diagSeq_def, Finset.card_pos]
            refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
            have hα₀_card : α₀.parts.card = k := (mem_diagClassOfLength.mp hα₀).2
            have hpos := (partAt_pos_iff (α := α₀) (i := m + 1)).mpr ⟨by omega, by omega⟩
            omega
          omega
        · exact hpeel_u.symm
  exact mem_diagClassWithMaxPart.mpr
    ⟨by rw [prependFirstRow_def, diagList_conjugate, hdu], partAt_prependFirstRow_one k hkn β hβ⟩

private def peelRowOfMaxPart {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k) :
    (n - k).Partition :=
  (peelFirstColOfLength α.conjugate (by rw [card_parts_conjugate, hk])).conjugate

private theorem diagList_peelRowOfMaxPart {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k) :
    diagList (peelRowOfMaxPart α hk) = peelFirstColDiag k (diagList α) := by
  dsimp only [peelRowOfMaxPart]
  rw [diagList_conjugate, diagList_peelFirstColOfLength, diagList_conjugate]

private theorem partAt_peelRowOfMaxPart_le {n k : ℕ} (α : n.Partition) (hk : partAt α 1 = k) :
    partAt (peelRowOfMaxPart α hk) 1 ≤ k := by
  dsimp only [peelRowOfMaxPart]
  have hp := partAt_conjugate_peelFirstColOfLength α.conjugate
    (by rw [card_parts_conjugate, hk]) le_rfl
  rw [α.conjugate_conjugate] at hp; rw [hp, ← hk]
  exact partAt_anti α le_rfl (by omega)

private theorem peelRowOfMaxPart_prependFirstRow {n k : ℕ} (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : partAt β 1 ≤ k) :
    peelRowOfMaxPart (prependFirstRow k hkn β hβ)
      (partAt_prependFirstRow_one k hkn β hβ) = β := by
  apply partAt_ext; intro i hi; dsimp only [peelRowOfMaxPart]
  have hp := partAt_conjugate_peelFirstColOfLength (prependFirstRow k hkn β hβ).conjugate
    (by rw [card_parts_conjugate, partAt_prependFirstRow_one]) hi
  rw [(prependFirstRow k hkn β hβ).conjugate_conjugate,
    partAt_prependFirstRow_succ _ _ _ _ hi] at hp
  exact hp

private theorem partAt_ofSums_zero {m : ℕ} (hm : m = 0) (i : ℕ) :
    partAt (Nat.Partition.ofSums m 0 (by simp [hm])) i = 0 := by
  apply partAt_eq_zero_iff.mpr
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Or.inl rfl
  · right; have hcard : (Nat.Partition.ofSums m 0 (by simp [hm])).parts.card = 0 := rfl; omega

private theorem eq_prependFirstRow_zero_of_partAt_one_eq {n k : ℕ} (hkn : k ≤ n)
    (hnk : ¬ 0 < n - k) (α : n.Partition) (hkα : partAt α 1 = k) :
    prependFirstRow k hkn (Nat.Partition.ofSums (n - k) 0 (by simp; omega))
      (by rw [partAt_ofSums_zero (by omega)]; exact Nat.zero_le k) = α := by
  apply partAt_ext; intro i hi
  rcases eq_or_lt_of_le hi with rfl | hgt
  · rw [partAt_prependFirstRow_one, hkα]
  · rw [show i = (i - 1) + 1 by omega, partAt_prependFirstRow_succ _ _ _ _ (by omega),
      partAt_ofSums_zero (by omega)]
    symm; by_contra hne0
    have hcard : i ≤ α.parts.card := by
      have := (partAt_pos_iff.mp (Nat.pos_of_ne_zero hne0)).2; omega
    have hp2_pos := (partAt_pos_iff (α := α) (i := 2)).mpr ⟨by omega, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (s := Finset.Icc 1 2)
      (t := Finset.Icc 1 α.parts.card) (f := partAt α)
      (Finset.Icc_subset_Icc_right (by omega : 2 ≤ α.parts.card))
    rw [sum_Icc_partAt α α.parts.card le_rfl, sum_Icc_succ_right_gs (by omega),
      Finset.Icc_self, Finset.sum_singleton, hkα] at hle
    simp only [Nat.reduceAdd] at hle
    omega

/-! ### Greedy construction of $\overline{\gamma}$ -/

/-- Candidate largest parts `m ∈ allowedFirstPartsOfDiag d'` satisfying `m ≤ k` at a greedy step.
-/
def greedyNextCandidates (k : ℕ) (d' : List ℕ) : Finset ℕ :=
  (allowedFirstPartsOfDiag d').filter (· ≤ k)

/-- Unfolding lemma for `greedyNextCandidates`. -/
theorem greedyNextCandidates_def (k : ℕ) (d' : List ℕ) :
    greedyNextCandidates k d' = (allowedFirstPartsOfDiag d').filter (· ≤ k) := by
  unfold greedyNextCandidates; rfl

/-- Whenever `diagClassWithMaxPart n d k` is non-empty and `0 < n - k`, the candidate set
`greedyNextCandidates k (peelFirstColDiag k d)` is non-empty. -/
theorem greedyNextCandidates_nonempty {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (_hnk : 0 < n - k) :
    (greedyNextCandidates k (peelFirstColDiag k d)).Nonempty := by
  rcases hne with ⟨α, hα⟩
  rcases mem_diagClassWithMaxPart.mp hα with ⟨rfl, hk⟩
  let β := peelRowOfMaxPart α hk
  have hβ_mem : partAt β 1 ∈ allowedFirstPartsOfDiag (peelFirstColDiag k (diagList α)) := by
    rw [← diagList_peelRowOfMaxPart α hk, allowedFirstPartsOfDiag_diagList]
    exact partAt_one_mem_allowedFirstParts (diagList_eq_diagFromBlocks β)
  exact ⟨partAt β 1, Finset.mem_filter.mpr ⟨hβ_mem, partAt_peelRowOfMaxPart_le α hk⟩⟩

/-- The next largest part $\gamma_2 = \max \{m \in A_1(d') \mid m \le k\}$ chosen by the greedy
algorithm. -/
def greedyNextMaxPart (k : ℕ) (d' : List ℕ)
    (hne_cand : (greedyNextCandidates k d').Nonempty) : ℕ :=
  (greedyNextCandidates k d').max' hne_cand

/-- Unfolding lemma for `greedyNextMaxPart`. -/
theorem greedyNextMaxPart_def (k : ℕ) (d' : List ℕ)
    (hne_cand : (greedyNextCandidates k d').Nonempty) :
    greedyNextMaxPart k d' hne_cand = (greedyNextCandidates k d').max' hne_cand := by
  unfold greedyNextMaxPart; rfl

/-- `greedyNextMaxPart k d' hne_cand` belongs to `allowedFirstPartsOfDiag d'`. -/
theorem greedyNextMaxPart_mem_allowedFirstParts (k : ℕ) (d' : List ℕ)
    (hne_cand : (greedyNextCandidates k d').Nonempty) :
    greedyNextMaxPart k d' hne_cand ∈ allowedFirstPartsOfDiag d' :=
  (Finset.mem_filter.mp (Finset.max'_mem _ hne_cand)).1

/-- `greedyNextMaxPart k d' hne_cand` is at most `k`. -/
theorem greedyNextMaxPart_le (k : ℕ) (d' : List ℕ)
    (hne_cand : (greedyNextCandidates k d').Nonempty) :
    greedyNextMaxPart k d' hne_cand ≤ k :=
  (Finset.mem_filter.mp (Finset.max'_mem _ hne_cand)).2

/-- Non-emptiness of the next largest-part stratum in the greedy recursion. -/
theorem greedyNext_nonempty {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (hnk : 0 < n - k) :
    (diagClassWithMaxPart (n - k) (peelFirstColDiag k d)
      (greedyNextMaxPart k (peelFirstColDiag k d)
        (greedyNextCandidates_nonempty hne hnk))).Nonempty :=
  nonempty_diagClassWithMaxPart_of_mem
    (peelFirstColDiag_mem_diagSeqSet (nonempty_diagClassOfLength_iff_withMaxPart.mpr hne))
    (greedyNextMaxPart_mem_allowedFirstParts k (peelFirstColDiag k d) _)

private theorem pos_of_nonempty_diagClassWithMaxPart_of_sub_pos {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (hnk : 0 < n - k) : 0 < k := by
  rcases hne with ⟨α, hα⟩
  have hk := (mem_diagClassWithMaxPart.mp hα).2
  by_contra hk0; have hk_eq : k = 0 := by omega
  rw [hk_eq, partAt_eq_zero_iff] at hk
  rcases hk with h0 | hcard0
  · exact absurd h0 (by omega)
  · have hparts0 : α.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := α.parts_sum; rw [hparts0, Multiset.sum_zero] at hsum; omega

/-- Recursive greedy construction of the maximal partition $\overline{\gamma} \in [d]_k^*$. -/
private def greedyUpperWithMaxPartAux :
    ∀ {n k : ℕ} {d : List ℕ} (_hne : (diagClassWithMaxPart n d k).Nonempty),
      {γ : n.Partition // partAt γ 1 = k}
  | n, k, d, hne =>
    if hnk : 0 < n - k then
      let rec_res := greedyUpperWithMaxPartAux (greedyNext_nonempty hne hnk)
      ⟨prependFirstRow k (le_n_of_nonempty_diagClassWithMaxPart hne) rec_res.1
          (by rw [rec_res.2]; exact greedyNextMaxPart_le k _ _),
        partAt_prependFirstRow_one _ _ _ _⟩
    else
      have hkn : k ≤ n := le_n_of_nonempty_diagClassWithMaxPart hne
      ⟨prependFirstRow k hkn (Nat.Partition.ofSums (n - k) 0 (by simp; omega))
          (by rw [partAt_ofSums_zero (by omega)]; exact Nat.zero_le k),
        partAt_prependFirstRow_one _ _ _ _⟩
termination_by n => n
decreasing_by
  have hk_pos := pos_of_nonempty_diagClassWithMaxPart_of_sub_pos hne hnk
  omega

/-- Recursive greedy construction of the maximal partition $\overline{\gamma} \in [d]_k^*$. -/
def greedyUpperWithMaxPart {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) : n.Partition :=
  (greedyUpperWithMaxPartAux hne).1

/-- The largest part of `greedyUpperWithMaxPart hne` equals `k`. -/
@[simp, grind =]
theorem partAt_greedyUpperWithMaxPart_one {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) :
    partAt (greedyUpperWithMaxPart hne) 1 = k :=
  (greedyUpperWithMaxPartAux hne).2

/-- Unfolding equation for `greedyUpperWithMaxPart` when `0 < n - k`. -/
theorem greedyUpperWithMaxPart_eq_succ {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (hnk : 0 < n - k) :
    greedyUpperWithMaxPart hne =
      prependFirstRow k (le_n_of_nonempty_diagClassWithMaxPart hne)
        (greedyUpperWithMaxPart (greedyNext_nonempty hne hnk))
        (by rw [partAt_greedyUpperWithMaxPart_one]; exact greedyNextMaxPart_le k _ _) := by
  rw [greedyUpperWithMaxPart, greedyUpperWithMaxPartAux]; split_ifs; rfl

/-- Unfolding equation for `greedyUpperWithMaxPart` when `¬ 0 < n - k`. -/
theorem greedyUpperWithMaxPart_eq_zero {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) (hnk : ¬ 0 < n - k) :
    greedyUpperWithMaxPart hne =
      prependFirstRow k (le_n_of_nonempty_diagClassWithMaxPart hne)
        (Nat.Partition.ofSums (n - k) 0 (by
          have _hkn := le_n_of_nonempty_diagClassWithMaxPart hne; simp; omega))
        (by
          rw [partAt_ofSums_zero (by
            have _hkn := le_n_of_nonempty_diagClassWithMaxPart hne; omega)]
          exact Nat.zero_le k) := by
  rw [greedyUpperWithMaxPart, greedyUpperWithMaxPartAux]; split_ifs; rfl

/-- `greedyUpperWithMaxPart hne` belongs to the largest-part stratum `diagClassWithMaxPart n d k`.
-/
theorem greedyUpperWithMaxPart_mem {n k : ℕ} {d : List ℕ}
    (hne : (diagClassWithMaxPart n d k).Nonempty) :
    greedyUpperWithMaxPart hne ∈ diagClassWithMaxPart n d k := by
  induction n using Nat.strong_induction_on generalizing k d with
  | ind n ih =>
    by_cases hnk : 0 < n - k
    · rw [greedyUpperWithMaxPart_eq_succ hne hnk]
      have hk_pos := pos_of_nonempty_diagClassWithMaxPart_of_sub_pos hne hnk
      exact prependFirstRow_mem_diagClassWithMaxPart hne
        (le_n_of_nonempty_diagClassWithMaxPart hne) _
        (mem_diagClassWithMaxPart.mp (ih (n - k) (by omega) (greedyNext_nonempty hne hnk))).1
    · rw [greedyUpperWithMaxPart_eq_zero hne hnk]
      rcases id hne with ⟨α₀, hα₀⟩
      rw [eq_prependFirstRow_zero_of_partAt_one_eq _ hnk α₀
        (mem_diagClassWithMaxPart.mp hα₀).2]
      exact hα₀

end Papers.arxiv_2412_06856
