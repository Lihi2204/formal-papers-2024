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

public import Papers.arxiv_2412_06856.Arrangements
public import Papers.arxiv_2412_06856.Peeling

/-!
# Stratum and Diagonal-Class Cardinality Formulas

This module formalizes the enumeration theorems of Section 4 of Michael Neubauer and
Harmony Vargas, *A note on Diagonal sequences of integer partitions* (`arXiv:2412.06856v1`),
proved in Lean with standard Lean axioms.

## Source correspondence (`main.tex`, lines 464–563)

* Equation `\label{eqn:vi}` (lines 464–466): `diagStepSeq`, `diagStepList`,
  `diagSeq_eq_card_Icc_diagStepSeq`, `diagStepSeq_ge_self`, `diagStepSeq_step_le_one`,
  `diagStepSeq_upperPartitionFromBlocks`.
* Jump multiplicities $b_i(d) = d_i - d_{i+1}$ (line 468): `diagJump`,
  `diagJump_ne_zero_iff_mem_allowedFirstPartsOfDiag`.
* Proposition 4.4 (`\label{prop:lengthq}`, lines 470–484):
  `diagClassOfLengthPeakEquivVnArrangements`, `card_diagClassOfLength_peak`.
* Proposition 4.5 (`\label{prop:lengthq+2}`, lines 495–517):
  `card_diagClassOfLength_of_gt`, `card_diagClassOfLength_ne_zero_iff`.
* Theorem 4.6 (`\label{theorem:anylength}`, lines 521–535): `card_diagClass`,
  `card_diagClassWithMaxPart_peak`, `card_diagClassWithMaxPart_of_gt`.
* Corollary 4.7 (`\label{cor:si>1}`, lines 541–563):
  `card_diagClassOfLength_peak_eq_one_of_two_le`, `card_diagClass_eq_prod_succ_of_two_le`,
  `exists_diagClass_card_eq`, `card_diagClass_eq_of_peak_drop`, `card_diagClass_eq_of_min_two`.
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

/-! ### Diagonal step sequence $v(\alpha)$ and jump multiplicities $b_i(d)$ -/

/-- The `i`-th diagonal step coordinate $v_i(\alpha) = \alpha_i + i - 1$ (1-indexed) of a
partition `α : n.Partition`. -/
def diagStepSeq {n : ℕ} (α : n.Partition) (i : ℕ) : ℕ :=
  partAt α i + i - 1

/-- Unfolding lemma for `diagStepSeq`. -/
theorem diagStepSeq_def {n : ℕ} (α : n.Partition) (i : ℕ) :
    diagStepSeq α i = partAt α i + i - 1 := by
  rfl

/-- The list $v(\alpha) = (v_1(\alpha), \dots, v_t(\alpha))$ of diagonal step coordinates of
`α : n.Partition`, where $t = \alpha.\mathrm{parts.card}$. -/
def diagStepList {n : ℕ} (α : n.Partition) : List ℕ :=
  (List.range α.parts.card).map fun j ↦ diagStepSeq α (j + 1)

/-- Unfolding lemma for `diagStepList`. -/
theorem diagStepList_def {n : ℕ} (α : n.Partition) :
    diagStepList α = (List.range α.parts.card).map fun j ↦ diagStepSeq α (j + 1) := by
  rfl

@[simp, grind =]
theorem length_diagStepList {n : ℕ} (α : n.Partition) :
    (diagStepList α).length = α.parts.card := by
  simp [diagStepList]

/-- Step-coordinate characterization of the diagonal sequence: $d_k(\alpha)$ counts the indices
$1 \le i \le k$ with $v_i(\alpha) \ge k$. -/
theorem diagSeq_eq_card_Icc_diagStepSeq {n : ℕ} (α : n.Partition) (k : ℕ) :
    diagSeq α k = ((Finset.Icc 1 k).filter fun i ↦ k ≤ diagStepSeq α i).card := by
  rw [diagSeq_def]; rfl

/-- Each diagonal step coordinate satisfies $v_i(\alpha) \ge i$ for $1 \le i \le t$. -/
theorem diagStepSeq_ge_self {n : ℕ} (α : n.Partition) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ α.parts.card) : i ≤ diagStepSeq α i := by
  have hpos : 0 < partAt α i := partAt_pos_iff.mpr ⟨hi1, hi⟩
  rw [diagStepSeq_def]; omega

/-- Adjacent diagonal step coordinates satisfy $v_{i+1}(\alpha) - v_i(\alpha) \le 1$ in `ℕ` for
$1 \le i$. -/
theorem diagStepSeq_step_le_one {n : ℕ} (α : n.Partition) {i : ℕ} (hi1 : 1 ≤ i) :
    diagStepSeq α (i + 1) - diagStepSeq α i ≤ 1 := by
  have hanti : partAt α (i + 1) ≤ partAt α i := partAt_anti α hi1 (by omega)
  rw [diagStepSeq_def, diagStepSeq_def]; omega

/-- Integer-valued step bound $(v_{i+1}(\alpha) : \mathbb{Z}) - (v_i(\alpha) : \mathbb{Z}) \le 1$
for $1 \le i$. -/
theorem diagStepSeq_int_step_le_one {n : ℕ} (α : n.Partition) {i : ℕ} (hi1 : 1 ≤ i) :
    (diagStepSeq α (i + 1) : ℤ) - (diagStepSeq α i : ℤ) ≤ 1 := by
  have hanti : partAt α (i + 1) ≤ partAt α i := partAt_anti α hi1 (by omega)
  rw [diagStepSeq_def, diagStepSeq_def]; omega

/-- On the upper representative $\overline{\alpha}$, $\overline{v}_i = q + \sum_{k=i}^q s_k$ for
$1 \le i \le q$. -/
theorem diagStepSeq_upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {i : ℕ}
    (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    diagStepSeq (upperPartitionFromBlocks q s hn) i = q + ∑ k ∈ Finset.Icc i q, s k := by
  rw [diagStepSeq_def, partAt_upperPartitionFromBlocks q s hn hi1 hiq]; omega

/-- The first diagonal step coordinate of $\overline{\alpha}$ equals the trimmed diagonal length
$L = q + \sum_{k=1}^q s_k$ when $1 \le q$. -/
theorem diagStepSeq_upperPartitionFromBlocks_one (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) (hq : 1 ≤ q) :
    diagStepSeq (upperPartitionFromBlocks q s hn) 1 = (diagFromBlocks q s).length := by
  rw [diagStepSeq_upperPartitionFromBlocks q s hn le_rfl hq, length_diagFromBlocks]

/-- The last diagonal step coordinate of $\overline{\alpha}$ equals $l = q + s_q$ when $1 \le q$. -/
theorem diagStepSeq_upperPartitionFromBlocks_peak (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) (hq : 1 ≤ q) :
    diagStepSeq (upperPartitionFromBlocks q s hn) q = q + s q := by
  rw [diagStepSeq_upperPartitionFromBlocks q s hn hq le_rfl, Finset.Icc_self, Finset.sum_singleton]

/-- For any `q : ℕ` and `s : ℕ → ℕ`, `diagFromBlocks q s` belongs to
`diagSeqSet (q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k)`. -/
theorem diagFromBlocks_mem_diagSeqSet (q : ℕ) (s : ℕ → ℕ) :
    diagFromBlocks q s ∈
      diagSeqSet (q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k) :=
  mem_diagSeqSet.mpr ⟨upperPartitionFromBlocks q s rfl, diagList_upperPartitionFromBlocks q s rfl⟩

/-- The jump multiplicity $b_i(d) = d_i - d_{i+1}$ (1-indexed, with $d_{L+1} = 0$) of a diagonal
sequence list `d : List ℕ`. -/
def diagJump (d : List ℕ) (i : ℕ) : ℕ :=
  d.getD (i - 1) 0 - d.getD i 0

/-- Unfolding lemma for `diagJump`. -/
theorem diagJump_def (d : List ℕ) (i : ℕ) :
    diagJump d i = d.getD (i - 1) 0 - d.getD i 0 := by
  rfl

/-- Beyond `d.length`, all jump multiplicities `diagJump d i` vanish. -/
theorem diagJump_eq_zero_of_gt {d : List ℕ} {i : ℕ} (hi : d.length < i) :
    diagJump d i = 0 := by
  rw [diagJump_def, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- For `d ∈ diagSeqSet n` and `seqPeak d < i`, `diagJump d i ≠ 0` if and only if
`i ∈ allowedFirstPartsOfDiag d`. -/
theorem diagJump_ne_zero_iff_mem_allowedFirstPartsOfDiag {n i : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (hqi : seqPeak d < i) :
    diagJump d i ≠ 0 ↔ i ∈ allowedFirstPartsOfDiag d := by
  rw [allowedFirstPartsOfDiag_def, mem_allowedFirstParts_iff_of_lt (seqTailMult d) hqi,
    ← eq_diagFromBlocks_of_mem_diagSeqSet hd, diagJump_def]
  omega

/-- At the peak `q = seqPeak d ≥ 1`, `diagJump d q ≠ 0` if and only if `seqTailMult d q = 0`. -/
theorem diagJump_seqPeak_ne_zero_iff {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ seqPeak d) :
    diagJump d (seqPeak d) ≠ 0 ↔ seqTailMult d (seqPeak d) = 0 := by
  have hu_diag : diagList (upperPartitionOfDiag d hd) = d := diagList_upperPartitionOfDiag hd
  have hget1 : d.getD (seqPeak d - 1) 0 = diagSeq (upperPartitionOfDiag d hd) (seqPeak d) :=
    (congrArg (fun l ↦ l.getD (seqPeak d - 1) 0) hu_diag.symm).trans (getD_diagList _ hq)
  have hget2 : d.getD (seqPeak d) 0 = diagSeq (upperPartitionOfDiag d hd) (seqPeak d + 1) :=
    (congrArg (fun l ↦ l.getD (seqPeak d) 0) hu_diag.symm).trans
      (by simpa using getD_diagList (upperPartitionOfDiag d hd) (k := seqPeak d + 1) (by omega))
  rw [diagJump_def, hget1, hget2, upperPartitionOfDiag_def d hd,
    diagSeq_upperPartitionFromBlocks_le _ _ _ hq le_rfl,
    diagSeq_upperPartitionFromBlocks_gt _ _ _ (by omega)]
  rcases Nat.eq_zero_or_pos (seqTailMult d (seqPeak d)) with h0 | hpos
  · have hsub : ((Finset.Icc 1 (seqPeak d)).filter
        fun i ↦ seqPeak d + 1 ≤ seqPeak d + ∑ m ∈ Finset.Icc i (seqPeak d), seqTailMult d m) ⊆
        Finset.Icc 1 (seqPeak d - 1) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; refine ⟨hi.1.1, ?_⟩
      by_contra hge; have hiq : i = seqPeak d := by omega
      subst hiq; simp [h0] at hi
    have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; omega
  · have hall : ((Finset.Icc 1 (seqPeak d)).filter
        fun i ↦ seqPeak d + 1 ≤ seqPeak d + ∑ m ∈ Finset.Icc i (seqPeak d), seqTailMult d m) =
        Finset.Icc 1 (seqPeak d) := by
      apply Finset.filter_eq_self.mpr; intro i hi; rw [Finset.mem_Icc] at hi
      have hle_sum : seqTailMult d (seqPeak d) ≤
          ∑ m ∈ Finset.Icc i (seqPeak d), seqTailMult d m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hi.2, le_rfl⟩)
      omega
    rw [hall, Nat.card_Icc]; omega

/-! ### Proposition 4.3: Cardinality of the peak-length stratum $[d]_q$ -/

private theorem diagSeq_eq_card_Icc_peak_of_card_eq {n q : ℕ} {α : n.Partition}
    (hcard : α.parts.card = q) {k : ℕ} (hqk : q ≤ k) :
    diagSeq α k = ((Finset.Icc 1 q).filter fun i ↦ k ≤ diagStepSeq α i).card := by
  rw [diagSeq_eq_card_Icc_diagStepSeq]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hi1, _⟩, hle⟩; refine ⟨⟨hi1, ?_⟩, hle⟩; by_contra hgt
    have hp0 : partAt α i = 0 := partAt_eq_zero_iff.mpr (Or.inr (by omega))
    rw [diagStepSeq_def, hp0] at hle; omega
  · rintro ⟨⟨hi1, hiq⟩, hle⟩; exact ⟨⟨hi1, hiq.trans hqk⟩, hle⟩

private theorem seqPeak_le_length_of_mem_diagSeqSet {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    seqPeak d ≤ d.length := by
  rw [eq_diagFromBlocks_of_mem_diagSeqSet hd, seqPeak_diagFromBlocks, length_diagFromBlocks]; omega

private theorem count_diagStepList_of_diagList_eq {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {α : n.Partition} (hα_diag : diagList α = d) (hα_card : α.parts.card = seqPeak d) (r : ℕ) :
    (diagStepList α).count r =
      if r ∈ Finset.Icc (seqPeak d) d.length then diagJump d r else 0 := by
  let q := seqPeak d
  have hcount_filter :
      (diagStepList α).count r = ((Finset.Icc 1 q).filter fun i ↦ diagStepSeq α i = r).card := by
    rw [diagStepList_def, hα_card]
    have haux : ∀ m : ℕ,
        ((List.range m).map fun j ↦ diagStepSeq α (j + 1)).count r =
          ((Finset.Icc 1 m).filter fun i ↦ diagStepSeq α i = r).card := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
          List.count_singleton, ih, hIcc, Finset.filter_insert]
        by_cases h : diagStepSeq α (m + 1) = r <;> simp [h, Finset.mem_Icc]
    exact haux q
  have hge_q : ∀ i ∈ Finset.Icc 1 q, q ≤ diagStepSeq α i := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · intro i hi; rw [hq0, Finset.mem_Icc] at hi; omega
    · have hdq : diagSeq α q = q := by
        have hu_diag : diagList (upperPartitionOfDiag d hd) = d := diagList_upperPartitionOfDiag hd
        rw [← getD_diagList α hq_pos, hα_diag, ← hu_diag, getD_diagList _ hq_pos,
          upperPartitionOfDiag_def d hd, diagSeq_upperPartitionFromBlocks_le _ _ _ hq_pos le_rfl]
      have hcard_eq :
          ((Finset.Icc 1 q).filter fun i ↦ q ≤ diagStepSeq α i).card = (Finset.Icc 1 q).card := by
        rw [← diagSeq_eq_card_Icc_diagStepSeq, hdq, Nat.card_Icc]; omega
      have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
      intro i hi
      have hi' : i ∈ (Finset.Icc 1 q).filter (fun i ↦ q ≤ diagStepSeq α i) := by
        rw [hfilt]; exact hi
      exact (Finset.mem_filter.mp hi').2
  have hle_L : ∀ i ∈ Finset.Icc 1 q, diagStepSeq α i ≤ d.length := by
    intro i hi; by_contra hgt
    have hpos : 0 < diagSeq α (d.length + 1) := by
      rw [diagSeq_eq_card_Icc_peak_of_card_eq hα_card (by
        have hqL := seqPeak_le_length_of_mem_diagSeqSet hd; omega), Finset.card_pos]
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩⟩
    have h0 : diagSeq α (d.length + 1) = 0 := by
      rw [← getD_diagList α (by omega), hα_diag, List.getD_eq_default _ _ (by omega)]
    omega
  rw [hcount_filter]
  split_ifs with hr
  · rw [Finset.mem_Icc] at hr
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hq0 : q = 0 := by omega
      have hsub0 : ((Finset.Icc 1 q).filter fun i ↦ diagStepSeq α i = 0) = ∅ := by simp [hq0]
      rw [hsub0, Finset.card_empty, diagJump_def]; simp
    · have hsub :
          ((Finset.Icc 1 q).filter fun i ↦ r + 1 ≤ diagStepSeq α i) ⊆
            ((Finset.Icc 1 q).filter fun i ↦ r ≤ diagStepSeq α i) := fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
      have hsdiff :
          ((Finset.Icc 1 q).filter fun i ↦ r ≤ diagStepSeq α i) \
            ((Finset.Icc 1 q).filter fun i ↦ r + 1 ≤ diagStepSeq α i) =
            ((Finset.Icc 1 q).filter fun i ↦ diagStepSeq α i = r) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]; constructor
        · rintro ⟨⟨hi1, hle⟩, hnot⟩
          have hlt : ¬ r + 1 ≤ diagStepSeq α i := fun h ↦ hnot ⟨hi1, h⟩
          exact ⟨hi1, by omega⟩
        · rintro ⟨hi1, heq⟩; refine ⟨⟨hi1, by omega⟩, fun ⟨_, hge⟩ ↦ by omega⟩
      have hcard_sdiff := Finset.card_sdiff_of_subset hsub
      rw [hsdiff, ← diagSeq_eq_card_Icc_peak_of_card_eq hα_card hr.1,
        ← diagSeq_eq_card_Icc_peak_of_card_eq hα_card (Nat.le_succ_of_le hr.1)] at hcard_sdiff
      rw [diagJump_def, ← hα_diag, getD_diagList α hr_pos,
        show (diagList α).getD r 0 = diagSeq α (r + 1) by
          simpa using getD_diagList α (k := r + 1) (by omega)]
      exact hcard_sdiff
  · rw [Finset.mem_Icc] at hr; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hreq; have h1 := hge_q i hi; have h2 := hle_L i hi
    change ¬ (seqPeak d ≤ r ∧ r ≤ d.length) at hr; change seqPeak d ≤ diagStepSeq α i at h1
    rw [hreq] at h1 h2; omega

private theorem coe_diagStepList_eq_sum_replicate {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {α : n.Partition} (hα_diag : diagList α = d) (hα_card : α.parts.card = seqPeak d) :
    (diagStepList α : Multiset ℕ) =
      ∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i := by
  apply Multiset.ext.mpr; intro r
  rw [Multiset.coe_count, count_diagStepList_of_diagList_eq hd hα_diag hα_card r,
    Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hr : r ∈ Finset.Icc (seqPeak d) d.length <;> simp [hr, Finset.sum_ite_eq']

private theorem getElem_le_add_sub_of_isVnArrangementNat {M : Multiset ℕ} {v : List ℕ}
    (hv : IsVnArrangementNat M v) {j₁ j₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ < v.length) :
    v[j₂] ≤ v[j₁] + (j₂ - j₁) := by
  rw [isVnArrangementNat_def] at hv
  have hstep : ∀ d_step, ∀ hlt : j₁ + d_step < v.length, v[j₁ + d_step] ≤ v[j₁] + d_step := by
    intro d_step; induction d_step with
    | zero => intro _; simp
    | succ d_step ih =>
      intro hlt; have h1 : v[j₁ + (d_step + 1)] ≤ v[j₁ + d_step] + 1 := hv.2 (j₁ + d_step) hlt
      have h2 := ih (by omega); omega
  simpa [Nat.add_sub_cancel' hj₁₂] using hstep (j₂ - j₁) (by omega)

private theorem length_and_ge_of_mem_vnArrangementsNat {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (v : vnArrangementsNat
      (∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i)) :
    v.1.length = seqPeak d ∧ ∀ j (hj : j < v.1.length), seqPeak d ≤ v.1[j] := by
  have hv_mem : (v.1 : Multiset ℕ) =
      ∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i :=
    ((isVnArrangementNat_def _ v.1).mp (mem_vnArrangementsNat_iff.mp v.2)).1
  have hu_card : (upperPartitionOfDiag d hd).parts.card = seqPeak d := by
    rw [upperPartitionOfDiag_def d hd, card_parts_upperPartitionFromBlocks]
  have hM_eq : (diagStepList (upperPartitionOfDiag d hd) : Multiset ℕ) =
      ∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i :=
    coe_diagStepList_eq_sum_replicate hd (diagList_upperPartitionOfDiag hd) hu_card
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [(mem_vnArrangementsNat_iff.mp v.2).length_eq, ← hM_eq, Multiset.coe_card,
      length_diagStepList, hu_card]
  · have hmem : v.1[j] ∈ (v.1 : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem hj)
    rw [hv_mem, Multiset.mem_sum] at hmem; rcases hmem with ⟨i, hi, hrep⟩
    rw [Multiset.mem_replicate] at hrep; rw [Finset.mem_Icc] at hi; omega

private noncomputable def partitionOfVnArrangementNat {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (v : vnArrangementsNat
      (∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i)) :
    n.Partition := by
  obtain ⟨hv_len, hv_ge_q⟩ := length_and_ge_of_mem_vnArrangementsNat hd v
  let q := seqPeak d
  let wl : List ℕ := (List.range q).map fun j ↦ v.1.getD j 0 - j
  have hwl_pos : ∀ x ∈ wl, 0 < x := by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
    have hlt : j < v.1.length := by omega
    rw [List.getD_eq_getElem _ _ hlt]; have hq := hv_ge_q j hlt; omega
  have hwl_sum : wl.sum = n := by
    have hv_mem : (v.1 : Multiset ℕ) =
        ∑ i ∈ Finset.Icc q d.length, Multiset.replicate (diagJump d i) i :=
      ((isVnArrangementNat_def _ v.1).mp (mem_vnArrangementsNat_iff.mp v.2)).1
    have hu_card : (upperPartitionOfDiag d hd).parts.card = q := by
      rw [upperPartitionOfDiag_def d hd, card_parts_upperPartitionFromBlocks]
    have hM_eq : (diagStepList (upperPartitionOfDiag d hd) : Multiset ℕ) =
        ∑ i ∈ Finset.Icc q d.length, Multiset.replicate (diagJump d i) i :=
      coe_diagStepList_eq_sum_replicate hd (diagList_upperPartitionOfDiag hd) hu_card
    have hsum_add : ∀ L : ℕ, L ≤ q →
        ((List.range L).map fun j ↦ v.1.getD j 0 - j).sum + (List.range L).sum =
          ((List.range L).map fun j ↦ v.1.getD j 0).sum := fun L hLq ↦ by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.sum_append, List.sum_singleton, List.map_append,
          List.map_singleton, List.sum_append, List.sum_singleton]
        have hlt : L < v.1.length := by omega
        rw [List.getD_eq_getElem _ _ hlt]
        have hq := hv_ge_q L hlt; have ih' := ih (by omega); omega
    have hv_take : (List.range q).map (fun j ↦ v.1.getD j 0) = v.1 := by
      apply List.ext_getElem (by simp [q, hv_len]); intro j hj₁ hj₂
      simp only [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ hj₂
    have hu_step_sum : (diagStepList (upperPartitionOfDiag d hd)).sum = n + (List.range q).sum := by
      have haux : ∀ L : ℕ, L ≤ q →
          ((List.range L).map fun j ↦ diagStepSeq (upperPartitionOfDiag d hd) (j + 1)).sum =
            ((List.range L).map fun j ↦ partAt (upperPartitionOfDiag d hd) (j + 1)).sum +
              (List.range L).sum := fun L hLq ↦ by
        induction L with
        | zero => simp
        | succ L ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, List.sum_append, List.sum_singleton, ih (by omega), diagStepSeq_def]
          have hpos : 0 < partAt (upperPartitionOfDiag d hd) (L + 1) :=
            partAt_pos_iff.mpr ⟨by omega, by rw [hu_card]; omega⟩
          omega
      have hu_parts :
          ((List.range q).map fun j ↦ partAt (upperPartitionOfDiag d hd) (j + 1)).sum = n := by
        have hgen : ∀ L : ℕ,
            ((List.range L).map fun j ↦ partAt (upperPartitionOfDiag d hd) (j + 1)).sum =
              ∑ i ∈ Finset.Icc 1 L, partAt (upperPartitionOfDiag d hd) i := fun L ↦ by
          induction L with
          | zero => simp
          | succ L ih =>
            have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ih, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]
        rw [hgen q, sum_Icc_partAt (upperPartitionOfDiag d hd) q (by rw [hu_card])]
      rw [diagStepList_def, hu_card, haux q le_rfl, hu_parts]
    have hv_sum : v.1.sum = (diagStepList (upperPartitionOfDiag d hd)).sum := by
      have hm := congrArg Multiset.sum hv_mem; rw [Multiset.sum_coe] at hm
      have hm2 := congrArg Multiset.sum hM_eq; rw [Multiset.sum_coe] at hm2
      exact hm.trans hm2.symm
    have h1 := hsum_add q le_rfl
    change wl.sum + (List.range q).sum = ((List.range q).map fun j ↦ v.1.getD j 0).sum at h1
    rw [hv_take, hv_sum, hu_step_sum] at h1; omega
  exact ⟨(wl : Multiset ℕ), fun hx ↦ hwl_pos _ (Multiset.mem_coe.mp hx),
    by rw [Multiset.sum_coe, hwl_sum]⟩

private theorem partAt_partitionOfVnArrangementNat {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (v : vnArrangementsNat
      (∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i))
    {i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ seqPeak d) :
    partAt (partitionOfVnArrangementNat hd v) i = v.1.getD (i - 1) 0 - (i - 1) := by
  obtain ⟨hv_len, _⟩ := length_and_ge_of_mem_vnArrangementsNat hd v
  let wl : List ℕ := (List.range (seqPeak d)).map fun j ↦ v.1.getD j 0 - j
  have hwl_pw : wl.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := seqPeak d))
    intro j₁ j₂ hj₁ hj₂ hlt; rw [List.mem_range] at hj₁ hj₂
    have hlt₁ : j₁ < v.1.length := by omega
    have hlt₂ : j₂ < v.1.length := by omega
    rw [List.getD_eq_getElem _ _ hlt₁, List.getD_eq_getElem _ _ hlt₂]
    have hstep := getElem_le_add_sub_of_isVnArrangementNat (j₁ := j₁) (j₂ := j₂)
      (mem_vnArrangementsNat_iff.mp v.2) (by omega) hlt₂
    omega
  have hsort : (wl : Multiset ℕ).sort (· ≥ ·) = wl := by
    rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hwl_pw
  rw [partAt_eq_getD_sort _ hi1]
  have hparts : (partitionOfVnArrangementNat hd v).parts = (wl : Multiset ℕ) := rfl
  rw [hparts, hsort, List.getD_eq_getElem _ _ (by simp [wl]; omega)]; simp [wl]

private theorem card_parts_partitionOfVnArrangementNat {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (v : vnArrangementsNat
      (∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i)) :
    (partitionOfVnArrangementNat hd v).parts.card = seqPeak d := by
  have hparts : (partitionOfVnArrangementNat hd v).parts =
      (((List.range (seqPeak d)).map fun j ↦ v.1.getD j 0 - j) : Multiset ℕ) := rfl
  rw [hparts, Multiset.coe_card, List.length_map, List.length_range]

private theorem diagStepList_partitionOfVnArrangementNat {n : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n)
    (v : vnArrangementsNat
      (∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i)) :
    diagStepList (partitionOfVnArrangementNat hd v) = v.1 := by
  obtain ⟨hv_len, hv_ge_q⟩ := length_and_ge_of_mem_vnArrangementsNat hd v
  apply List.ext_getElem
  · rw [length_diagStepList, card_parts_partitionOfVnArrangementNat, hv_len]
  · intro j hj₁ hj₂; rw [length_diagStepList, card_parts_partitionOfVnArrangementNat] at hj₁
    simp only [diagStepList, List.getElem_map, List.getElem_range]
    rw [diagStepSeq_def, partAt_partitionOfVnArrangementNat hd v (by omega) (by omega),
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj₂]
    have hq := hv_ge_q j hj₂; omega

/-- Bijection on the peak-length stratum: for `d ∈ diagSeqSet n` with peak `q = seqPeak d` and
length `L = d.length`, sending `α ↦ diagStepList α` gives a bijection between $[d]_q$ and
natural-number vn-arrangements of $\{q^{b_q}, \dots, L^{b_L}\}$. -/
noncomputable def diagClassOfLengthPeakEquivVnArrangements {n : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) :
    diagClassOfLength n d (seqPeak d) ≃
      vnArrangementsNat
        (∑ i ∈ Finset.Icc (seqPeak d) d.length, Multiset.replicate (diagJump d i) i) where
  toFun α := ⟨diagStepList α.1, by
    rcases mem_diagClassOfLength.mp α.2 with ⟨hα_diag, hα_card⟩
    rw [mem_vnArrangementsNat_iff, isVnArrangementNat_def]
    refine ⟨coe_diagStepList_eq_sum_replicate hd hα_diag hα_card, fun i hi ↦ ?_⟩
    rw [length_diagStepList] at hi; simp only [diagStepList, List.getElem_map, List.getElem_range]
    have hstep := diagStepSeq_step_le_one α.1 (i := i + 1) (by omega); omega⟩
  invFun v := by
    let α := partitionOfVnArrangementNat hd v
    have hα_card : α.parts.card = seqPeak d := card_parts_partitionOfVnArrangementNat hd v
    have hα_step : diagStepList α = v.1 := diagStepList_partitionOfVnArrangementNat hd v
    obtain ⟨_, hv_ge_q⟩ := length_and_ge_of_mem_vnArrangementsNat hd v
    have hu_card : (upperPartitionOfDiag d hd).parts.card = seqPeak d := by
      rw [upperPartitionOfDiag_def d hd, card_parts_upperPartitionFromBlocks]
    have hα_diag : diagList α = d := by
      rw [← diagList_upperPartitionOfDiag hd, diagList_eq_iff]; funext k
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · rcases le_or_gt k (seqPeak d) with hkq | hqk
        · rw [upperPartitionOfDiag_def d hd, diagSeq_upperPartitionFromBlocks_le _ _ _ hk1 hkq,
            diagSeq_eq_card_Icc_diagStepSeq]
          have hall : ((Finset.Icc 1 k).filter fun i ↦ k ≤ diagStepSeq α i) = Finset.Icc 1 k := by
            apply Finset.filter_eq_self.mpr; intro i hi; rw [Finset.mem_Icc] at hi
            have hmem : diagStepSeq α i ∈ diagStepList α := by
              rw [diagStepList_def, List.mem_map]
              exact ⟨i - 1, List.mem_range.mpr (by omega), by simp [Nat.sub_add_cancel hi.1]⟩
            rw [hα_step] at hmem; rcases List.getElem_of_mem hmem with ⟨j, hj, hj_eq⟩
            rw [← hj_eq]; exact hkq.trans (hv_ge_q j hj)
          rw [hall, Nat.card_Icc]; omega
        · rw [diagSeq_eq_card_Icc_peak_of_card_eq hα_card (by omega),
            diagSeq_eq_card_Icc_peak_of_card_eq hu_card (by omega)]
          have hmult : (diagStepList α : Multiset ℕ) =
              (diagStepList (upperPartitionOfDiag d hd) : Multiset ℕ) := by
            rw [hα_step, ((isVnArrangementNat_def _ v.1).mp (mem_vnArrangementsNat_iff.mp v.2)).1,
              ← coe_diagStepList_eq_sum_replicate hd (diagList_upperPartitionOfDiag hd) hu_card]
          have hcard_filter : ∀ γ : n.Partition, γ.parts.card = seqPeak d →
              ((Finset.Icc 1 (seqPeak d)).filter fun i ↦ k ≤ diagStepSeq γ i).card =
                ((diagStepList γ : Multiset ℕ).filter (k ≤ ·)).card := fun γ hγ ↦ by
            rw [diagStepList_def, hγ]
            have haux : ∀ m : ℕ, ((Finset.Icc 1 m).filter fun i ↦ k ≤ diagStepSeq γ i).card =
                ((((List.range m).map fun j ↦ diagStepSeq γ (j + 1)) : Multiset ℕ).filter
                  (k ≤ ·)).card := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ih =>
                have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.filter_insert, List.range_succ, List.map_append,
                  List.map_singleton, ← Multiset.coe_add, Multiset.filter_add, Multiset.card_add]
                by_cases h : k ≤ diagStepSeq γ (m + 1) <;>
                  simp [h, Finset.mem_Icc, ih, Multiset.filter_singleton, add_comm]
            exact haux (seqPeak d)
          rw [hcard_filter α hα_card, hcard_filter (upperPartitionOfDiag d hd) hu_card, hmult]
    exact ⟨α, mem_diagClassOfLength.mpr ⟨hα_diag, hα_card⟩⟩
  left_inv α := by
    apply Subtype.ext; apply partAt_ext; intro i hi1
    rcases mem_diagClassOfLength.mp α.2 with ⟨_, hα_card⟩
    rcases le_or_gt i (seqPeak d) with hiq | hgt
    · rw [partAt_partitionOfVnArrangementNat hd _ hi1 hiq]; dsimp only
      rw [diagStepList_def, List.getD_eq_getElem _ _ (by simp [hα_card]; omega)]
      simp only [List.getElem_map, List.getElem_range, Nat.sub_add_cancel hi1, diagStepSeq_def]
      omega
    · rw [partAt_eq_zero_iff.mpr (Or.inr ?_), partAt_eq_zero_iff.mpr (Or.inr (by omega))]
      dsimp only; rw [card_parts_partitionOfVnArrangementNat]; exact hgt
  right_inv v := Subtype.ext (diagStepList_partitionOfVnArrangementNat hd v)

/-- Peak-length stratum cardinality: for `d ∈ diagSeqSet n` with peak `q = seqPeak d` and length
`L = d.length`,
$$|[d]_q| = \prod_{i=q}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$ -/
theorem card_diagClassOfLength_peak {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClassOfLength n d (seqPeak d)) =
      ∏ i ∈ Finset.Ico (seqPeak d) d.length,
        (diagJump d i + diagJump d (i + 1)).choose (diagJump d i) := by
  rw [← Fintype.card_coe (diagClassOfLength n d (seqPeak d)),
    Fintype.card_congr (diagClassOfLengthPeakEquivVnArrangements hd),
    Fintype.card_coe, card_vnArrangementsNat_Icc (seqPeak_le_length_of_mem_diagSeqSet hd)]

/-! ### Proposition 4.4 and Theorem 4.5: Stratum and total class cardinalities -/

private def pascalTerm (c : ℕ → ℕ) (a b l : ℕ) : ℕ :=
  if l = a then ∏ i ∈ Finset.Ico a b, (c i + c (i + 1)).choose (c i)
  else
    (c (l - 1) + c l).choose (c (l - 1) + 1) *
      (∏ i ∈ Finset.Ico a (l - 1), (c i + c (i + 1) + 1).choose (c i + 1)) *
      (∏ i ∈ Finset.Ico l b, (c i + c (i + 1)).choose (c i))

private theorem pascalTerm_split_right (c : ℕ → ℕ) {a k b l : ℕ} (hal : a ≤ l) (hlk : l ≤ k)
    (hkb : k ≤ b) :
    pascalTerm c a b l =
      pascalTerm c a k l * ∏ i ∈ Finset.Ico k b, (c i + c (i + 1)).choose (c i) := by
  have hIco : Finset.Ico l b = Finset.Ico l k ∪ Finset.Ico k b := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico l k) (Finset.Ico k b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  dsimp only [pascalTerm]; split_ifs with h1
  · subst h1; rw [hIco, Finset.prod_union hdisj]
  · rw [hIco, Finset.prod_union hdisj]; ring

private theorem sum_Icc_pascalTerm (c : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ l ∈ Finset.Icc a b, pascalTerm c a b l =
      ∏ i ∈ Finset.Ico a b, (c i + c (i + 1) + 1).choose (c i + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [pascalTerm]
  | succ b hab ih =>
    have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
    have hsum_congr :
        ∑ l ∈ Finset.Icc a b, pascalTerm c a (b + 1) l =
          (∑ l ∈ Finset.Icc a b, pascalTerm c a b l) * (c b + c (b + 1)).choose (c b) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Icc] at hl
      rw [pascalTerm_split_right c hl.1 hl.2 (Nat.le_succ b)]
      have hsing : Finset.Ico b (b + 1) = {b} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsing, Finset.prod_singleton]
    have hlast :
        pascalTerm c a (b + 1) (b + 1) =
          (c b + c (b + 1)).choose (c b + 1) *
            ∏ i ∈ Finset.Ico a b, (c i + c (i + 1) + 1).choose (c i + 1) := by
      dsimp only [pascalTerm]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [Finset.Ico_self, Finset.prod_empty, mul_one, show b + 1 - 1 = b by omega]
    rw [hsum_congr, ih, hlast, hIco, Finset.prod_insert (by simp [Finset.mem_Ico])]
    set P := ∏ i ∈ Finset.Ico a b, (c i + c (i + 1) + 1).choose (c i + 1)
    have hchoose := Nat.choose_succ_succ (c b + c (b + 1)) (c b)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hchoose; rw [hchoose]; ring

private theorem sum_Icc_pascalTerm_sub (c : ℕ → ℕ) {a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    ∑ l ∈ Finset.Icc a k, pascalTerm c a b l =
      (∏ i ∈ Finset.Ico a k, (c i + c (i + 1) + 1).choose (c i + 1)) *
        (∏ i ∈ Finset.Ico k b, (c i + c (i + 1)).choose (c i)) := by
  have hcongr :
      ∑ l ∈ Finset.Icc a k, pascalTerm c a b l =
        (∑ l ∈ Finset.Icc a k, pascalTerm c a k l) *
          (∏ i ∈ Finset.Ico k b, (c i + c (i + 1)).choose (c i)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Icc] at hl
    exact pascalTerm_split_right c hl.1 hl.2 hkb
  rw [hcongr, sum_Icc_pascalTerm c hak]

private theorem prod_Ico_choose_eq_of_eq_zero {c : ℕ → ℕ} {a b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (hc : ∀ i, b₁ < i → c i = 0) :
    ∏ i ∈ Finset.Ico a b₁, (c i + c (i + 1)).choose (c i) =
      ∏ i ∈ Finset.Ico a b₂, (c i + c (i + 1)).choose (c i) := by
  refine Finset.prod_subset (Finset.Ico_subset_Ico_right hb) fun i hi hnot ↦ ?_
  simp only [Finset.mem_Ico] at hi hnot
  rw [hc (i + 1) (by omega), add_zero, Nat.choose_self]

private theorem le_length_of_mem_allowedFirstPartsOfDiag {n k : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (hk : k ∈ allowedFirstPartsOfDiag d) : k ≤ d.length := by
  rw [allowedFirstPartsOfDiag_def, allowedFirstParts_def, Finset.mem_insert,
    Finset.mem_image] at hk
  rw [eq_diagFromBlocks_of_mem_diagSeqSet hd, length_diagFromBlocks]
  rcases hk with rfl | ⟨r, hr, rfl⟩
  · omega
  · rw [Finset.mem_Icc] at hr
    have hsum : ∑ i ∈ Finset.Icc r (seqPeak d), seqTailMult d i ≤
        ∑ i ∈ Finset.Icc 1 (seqPeak d), seqTailMult d i :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hr.1)
    omega

private theorem peelFirstColDiag_mem_diagSeqSet {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    peelFirstColDiag k d ∈ diagSeqSet (n - k) := by
  rcases hne with ⟨α₀, hα₀⟩; rcases mem_diagClassOfLength.mp hα₀ with ⟨rfl, hk₀⟩
  exact mem_diagSeqSet.mpr ⟨peelFirstColOfLength α₀ hk₀, diagList_peelFirstColOfLength α₀ hk₀⟩

private theorem length_peelFirstColDiag_le {k : ℕ} {d : List ℕ} :
    (peelFirstColDiag k d).length ≤ d.length - 1 := by
  rw [peelFirstColDiag_def]
  exact (List.Sublist.length_le (List.takeWhile_sublist _)).trans (by simp)

private theorem getD_peelFirstColDiag {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    (peelFirstColDiag k d).getD (m - 1) 0 =
      if m + 1 ≤ k then d.getD m 0 - 1 else d.getD m 0 := by
  rcases hne with ⟨α₀, hα₀⟩; rcases mem_diagClassOfLength.mp hα₀ with ⟨rfl, hk₀⟩
  rw [← diagList_peelFirstColOfLength α₀ hk₀, getD_diagList _ hm,
    diagSeq_peelFirstColOfLength α₀ hk₀ hm,
    show (diagList α₀).getD m 0 = diagSeq α₀ (m + 1) by
      simpa using getD_diagList α₀ (k := m + 1) (by omega)]

private theorem le_seqPeak_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ seqPeak l := by
  rw [seqPeak_def]; induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.mem_cons] at hx; rcases hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact (ih hx).trans (Nat.le_max_right _ _)

private theorem getD_le_seqPeak (d : List ℕ) (j : ℕ) : d.getD j 0 ≤ seqPeak d := by
  by_cases hlt : j < d.length
  · rw [List.getD_eq_getElem _ _ hlt]; exact le_seqPeak_of_mem (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _

private theorem getD_pos_of_mem_diagSeqSet {n j : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hj : j < d.length) : 1 ≤ d.getD j 0 := by
  rcases mem_diagSeqSet.mp hd with ⟨α, hα⟩; subst hα
  have hj' : j < ((List.range (diagLength α)).map fun i ↦ diagSeq α (i + 1)).length := by
    simpa [diagList_def] using hj
  simp only [diagList_def, List.getD_eq_getElem _ _ hj', List.getElem_map, List.getElem_range]
  rw [length_diagList] at hj
  exact (diagSeq_pos_iff_le_diagLength α (by omega)).mpr (by omega)

private theorem seqPeak_pos_of_lt_allowedFirstPart {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hqk : seqPeak d < k) (hk : k ∈ allowedFirstPartsOfDiag d) : 1 ≤ seqPeak d := by
  by_contra hq0; have hq0' : seqPeak d = 0 := by omega
  have hn0 : n = 0 := by
    have hsum := seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd; rw [hq0'] at hsum
    simpa using hsum.symm
  subst hn0; have hd_nil : d = [] := by
    rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩; exact diagList_eq_nil_iff.mpr rfl
  subst hd_nil; rw [allowedFirstPartsOfDiag_def, allowedFirstParts_def] at hk; simp at hk; omega

private theorem seqPeak_peelFirstColDiag {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hqk : seqPeak d < k) (hk : k ∈ allowedFirstPartsOfDiag d) :
    seqPeak (peelFirstColDiag k d) = seqPeak d - 1 := by
  have hne : (diagClassOfLength n d k).Nonempty := nonempty_diagClassOfLength_of_mem hd hk
  have hq_pos := seqPeak_pos_of_lt_allowedFirstPart hd hqk hk
  have hjb : 1 ≤ diagJump d k := by
    have hne0 := (diagJump_ne_zero_iff_mem_allowedFirstPartsOfDiag hd hqk).mpr hk; omega
  apply le_antisymm
  · rw [seqPeak_def]
    have hall : ∀ x ∈ peelFirstColDiag k d, x ≤ seqPeak d - 1 := by
      intro x hx; rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      rw [← List.getD_eq_getElem _ _ hj, show j = (j + 1) - 1 by omega,
        getD_peelFirstColDiag hne (by omega)]
      split_ifs with hmk
      · have hle_q := getD_le_seqPeak d (j + 1); omega
      · have hdk_le := getD_le_seqPeak d (k - 1)
        have hanti : d.getD (j + 1) 0 ≤ d.getD k 0 := by
          rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
          have h0 := getD_diagList α (k := k) (by omega)
          have h1 := getD_diagList α (k := j + 2) (by omega)
          have h2 := getD_diagList α (k := k + 1) (by omega)
          rw [show j + 2 - 1 = j + 1 by omega] at h1
          rw [Nat.add_sub_cancel] at h2; rw [diagJump_def, h0, h2] at hjb; rw [h1, h2]
          have hstep : ∀ step,
              diagSeq α (k + 1 + step) ≤ diagSeq α (k + 1) ∧
                diagSeq α (k + 1 + step + 1) ≤ diagSeq α (k + 1 + step) := by
            intro step; induction step with
            | zero =>
              exact ⟨le_rfl, diagSeq_succ_le_of_le α (k := k) (by omega)
                (by omega : diagSeq α (k + 1) ≤ diagSeq α k)⟩
            | succ step ihs =>
              exact ⟨ihs.2.trans ihs.1,
                diagSeq_succ_le_of_le α (k := k + 1 + step) (by omega) ihs.2⟩
          simpa [show k + 1 + (j + 1 - k) = j + 2 by omega] using (hstep (j + 1 - k)).1
        rw [diagJump_def] at hjb; omega
    generalize hl_eq : peelFirstColDiag k d = l at hall ⊢; clear hl_eq
    induction l with
    | nil => simp
    | cons b t iht =>
      exact max_le (hall b List.mem_cons_self)
        (iht fun x hx ↦ hall x (List.mem_cons_of_mem b hx))
  · rcases eq_or_lt_of_le hq_pos with hq1 | hq2
    · rw [← hq1]; exact Nat.zero_le _
    · have hget_q : d.getD (seqPeak d - 1) 0 = seqPeak d := by
        have hu_diag := diagList_upperPartitionOfDiag hd
        refine (congrArg (fun l ↦ l.getD (seqPeak d - 1) 0) hu_diag.symm).trans
          ((getD_diagList _ hq_pos).trans ?_)
        rw [upperPartitionOfDiag_def d hd]
        exact diagSeq_upperPartitionFromBlocks_le _ _ _ hq_pos le_rfl
      have hget' : (peelFirstColDiag k d).getD (seqPeak d - 2) 0 = seqPeak d - 1 := by
        have h1 := getD_peelFirstColDiag hne (m := seqPeak d - 1) (by omega)
        have hcond : (seqPeak d - 1) + 1 ≤ k := by omega
        rw [show seqPeak d - 1 - 1 = seqPeak d - 2 by omega,
          ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hget_q] at h1
        exact h1
      have hlt_len : seqPeak d - 2 < (peelFirstColDiag k d).length := by
        by_contra hge; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hget'; omega
      rw [← hget']; exact getD_le_seqPeak (peelFirstColDiag k d) (seqPeak d - 2)

private theorem diagJump_peelFirstColDiag {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hqk : seqPeak d < k) (hk : k ∈ allowedFirstPartsOfDiag d) {i : ℕ} (hi1 : 1 ≤ i) :
    diagJump (peelFirstColDiag k d) i =
      if i = k - 1 then diagJump d k - 1 else diagJump d (i + 1) := by
  have hne : (diagClassOfLength n d k).Nonempty := nonempty_diagClassOfLength_of_mem hd hk
  have hkL : k ≤ d.length := le_length_of_mem_allowedFirstPartsOfDiag hd hk
  have hq_pos := seqPeak_pos_of_lt_allowedFirstPart hd hqk hk
  have hk2 : 2 ≤ k := by omega
  rw [diagJump_def, getD_peelFirstColDiag hne hi1,
    show (peelFirstColDiag k d).getD i 0 = (peelFirstColDiag k d).getD ((i + 1) - 1) 0 by rfl,
    getD_peelFirstColDiag hne (by omega)]
  by_cases h1 : i + 1 ≤ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    by_cases h2 : i + 1 + 1 ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hpos2 := getD_pos_of_mem_diagSeqSet hd (by omega : i + 1 < d.length)
      have hpos1 := getD_pos_of_mem_diagSeqSet hd (by omega : i < d.length)
      rw [diagJump_def, Nat.add_sub_cancel]; omega
    · have hik : i = k - 1 := by omega
      subst hik
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show k - 1 + 1 = k by omega, diagJump_def]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega),
      diagJump_def, Nat.add_sub_cancel]

private theorem diagJump_peelFirstColDiag_zero_of_peak_one {n k : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (hq1 : seqPeak d = 1) (hk1 : 1 < k)
    (hk : k ∈ allowedFirstPartsOfDiag d) :
    diagJump (peelFirstColDiag k d) 0 = diagJump d 1 := by
  have hkL : k ≤ d.length := le_length_of_mem_allowedFirstPartsOfDiag hd hk
  rw [diagJump_def, Nat.zero_sub, Nat.sub_self, diagJump_def, Nat.sub_self]
  have h0 := getD_le_seqPeak d 0
  have h1 := getD_le_seqPeak d 1
  have hp0 := getD_pos_of_mem_diagSeqSet hd (by omega : 0 < d.length)
  have hp1 := getD_pos_of_mem_diagSeqSet hd (by omega : 1 < d.length)
  omega

private theorem prod_peelFirstColDiag_step {q k L : ℕ} {b c : ℕ → ℕ} (hq1 : 1 ≤ q) (hqk : q < k)
    (hkL : k ≤ L) (hbk : 1 ≤ b k) (hbL1 : b (L + 1) = 0)
    (hc0 : q = 1 → c 0 = b 1)
    (hc : ∀ i, 1 ≤ i → c i = if i = k - 1 then b k - 1 else b (i + 1)) :
    (∏ i ∈ Finset.Ico (q - 1) k, (c i + c (i + 1) + 1).choose (c i + 1)) *
      (∏ i ∈ Finset.Ico k L, (c i + c (i + 1)).choose (c i)) =
    (b (k - 1) + b k).choose (b (k - 1) + 1) *
      (∏ i ∈ Finset.Icc q (k - 2), (b i + b (i + 1) + 1).choose (b i + 1)) *
      (∏ i ∈ Finset.Ico k L, (b i + b (i + 1)).choose (b i)) := by
  have hIco1 : Finset.Ico (q - 1) k = insert (k - 1) (Finset.Ico (q - 1) (k - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hIco2 : Finset.Ico (q - 1) (k - 1) = insert (k - 2) (Finset.Ico (q - 1) (k - 2)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco1, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega),
    hIco2, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
  have hc_km1 : c (k - 1) = b k - 1 := by simp [hc (k - 1) (by omega)]
  have hc_k : c k = b (k + 1) := by
    rw [hc k (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hc_km2 : c (k - 2) = b (k - 1) := by
    rcases eq_or_lt_of_le (Nat.zero_le (k - 2)) with hzero | hpos
    · have hq_eq1 : q = 1 := by omega
      have hk_eq2 : k = 2 := by omega
      rw [← hzero, hk_eq2]; simpa using hc0 hq_eq1
    · have h1 := hc (k - 2) hpos
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), show k - 2 + 1 = k - 1 by omega] at h1
      exact h1
  have hterm_km1 :
      (c (k - 1) + c (k - 1 + 1) + 1).choose (c (k - 1) + 1) = (b k + b (k + 1)).choose (b k) := by
    rw [show k - 1 + 1 = k by omega, hc_km1, hc_k]; congr 1 <;> omega
  have hterm_km2 :
      (c (k - 2) + c (k - 2 + 1) + 1).choose (c (k - 2) + 1) =
        (b (k - 1) + b k).choose (b (k - 1) + 1) := by
    rw [show k - 2 + 1 = k - 1 by omega, hc_km2, hc_km1]; congr 1; omega
  have hprod_mid :
      ∏ i ∈ Finset.Ico (q - 1) (k - 2), (c i + c (i + 1) + 1).choose (c i + 1) =
        ∏ j ∈ Finset.Icc q (k - 2), (b j + b (j + 1) + 1).choose (b j + 1) := by
    refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi
      have h2 := hc (i + 1) (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h2
      have h1 : c i = b (i + 1) := by
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
        · exact hc0 (by omega)
        · have h1' := hc i hi_pos; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h1'; exact h1'
      rw [h1, h2]
  have hprod_tail :
      (b k + b (k + 1)).choose (b k) *
        (∏ i ∈ Finset.Ico k L, (c i + c (i + 1)).choose (c i)) =
        ∏ j ∈ Finset.Ico k L, (b j + b (j + 1)).choose (b j) := by
    rcases eq_or_lt_of_le hkL with rfl | hkL_lt
    · simp [hbL1]
    · have hshift :
          ∏ i ∈ Finset.Ico k L, (c i + c (i + 1)).choose (c i) =
            ∏ j ∈ Finset.Ico (k + 1) (L + 1), (b j + b (j + 1)).choose (b j) := by
        refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          have h1 := hc i (by omega); have h2 := hc (i + 1) (by omega)
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h1 h2; rw [h1, h2]
      have hIcoL1 : Finset.Ico (k + 1) (L + 1) = insert L (Finset.Ico (k + 1) L) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIcoL : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hshift, hIcoL1, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega),
        hIcoL, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega), hbL1]
      simp
  rw [hterm_km1, hterm_km2, hprod_mid, ← hprod_tail]; ring

/-- Length-stratum cardinality above the peak: for `d ∈ diagSeqSet n` with peak `q = seqPeak d`,
length `L = d.length`, and `q < k`,
$$|[d]_k| = \binom{b_{k-1} + b_k}{b_{k-1} + 1}
  \prod_{i=q}^{k-2} \binom{b_i + b_{i+1} + 1}{b_i + 1}
  \prod_{i=k}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$ -/
theorem card_diagClassOfLength_of_gt :
    ∀ {n k : ℕ} {d : List ℕ}, d ∈ diagSeqSet n → seqPeak d < k →
      #(diagClassOfLength n d k) =
        (diagJump d (k - 1) + diagJump d k).choose (diagJump d (k - 1) + 1) *
          (∏ i ∈ Finset.Icc (seqPeak d) (k - 2),
            (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1)) *
          (∏ i ∈ Finset.Ico k d.length,
            (diagJump d i + diagJump d (i + 1)).choose (diagJump d i))
  | n, k, d, hd, hqk => by
    by_cases hk : k ∈ allowedFirstPartsOfDiag d
    · have hne : (diagClassOfLength n d k).Nonempty := nonempty_diagClassOfLength_of_mem hd hk
      have hkL : k ≤ d.length := le_length_of_mem_allowedFirstPartsOfDiag hd hk
      have hq_pos := seqPeak_pos_of_lt_allowedFirstPart hd hqk hk
      have hbk : 1 ≤ diagJump d k := by
        have := (diagJump_ne_zero_iff_mem_allowedFirstPartsOfDiag hd hqk).mpr hk; omega
      have hsub_n : n - k < n := by
        rcases hne with ⟨α₀, hα₀⟩; rcases mem_diagClassOfLength.mp hα₀ with ⟨_, hk₀⟩
        have hle1 : α₀.parts.card ≤ α₀.parts.sum := by
          simpa using Multiset.card_nsmul_le_sum fun x hx ↦ α₀.parts_pos hx
        have hsum : α₀.parts.sum = n := α₀.parts_sum
        omega
      let d' := peelFirstColDiag k d
      have hd' : d' ∈ diagSeqSet (n - k) := peelFirstColDiag_mem_diagSeqSet hne
      have hpeak' : seqPeak d' = seqPeak d - 1 := seqPeak_peelFirstColDiag hd hqk hk
      have hlen' : d'.length ≤ d.length := length_peelFirstColDiag_le.trans (Nat.sub_le _ _)
      rw [card_diagClassOfLength_eq_sum_Icc hne]
      have hsum_pascal :
          ∑ l ∈ Finset.Icc (seqPeak d - 1) k, #(diagClassOfLength (n - k) d' l) =
            ∑ l ∈ Finset.Icc (seqPeak d - 1) k,
              pascalTerm (diagJump d') (seqPeak d - 1) d.length l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Icc] at hl
        rcases eq_or_lt_of_le hl.1 with hql | hlt
        · subst hql; have hpeak_card := card_diagClassOfLength_peak hd'
          rw [hpeak'] at hpeak_card; rw [hpeak_card]; dsimp only [pascalTerm]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          exact prod_Ico_choose_eq_of_eq_zero hlen' fun i hi ↦ diagJump_eq_zero_of_gt hi
        · have hrec := card_diagClassOfLength_of_gt hd' (by omega : seqPeak d' < l)
          have hprod_eq :
              ∏ i ∈ Finset.Icc (seqPeak d') (l - 2),
                  (diagJump d' i + diagJump d' (i + 1) + 1).choose (diagJump d' i + 1) =
                ∏ i ∈ Finset.Ico (seqPeak d - 1) (l - 1),
                  (diagJump d' i + diagJump d' (i + 1) + 1).choose (diagJump d' i + 1) := by
            rcases eq_or_lt_of_le (show 1 ≤ l by omega) with rfl | hl2
            · have hq1 : seqPeak d = 1 := by omega
              have hq'0 : seqPeak d' = 0 := by omega
              have hd'_nil : d' = [] := by
                rcases mem_diagSeqSet.mp hd' with ⟨α', hα'⟩
                have hn'0 : n - k = 0 := by
                  have hsum := seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd'
                  rw [hq'0] at hsum; simpa using hsum.symm
                rw [← hα', diagList_eq_nil_iff]; exact hn'0
              rw [hq'0, hq1, hd'_nil]; simp [diagJump_def]
            · have hIcc_ico : Finset.Icc (seqPeak d - 1) (l - 2) =
                  Finset.Ico (seqPeak d - 1) (l - 1) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
              rw [hpeak', hIcc_ico]
          rw [hprod_eq] at hrec; rw [hrec]; dsimp only [pascalTerm]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; congr 1
          exact prod_Ico_choose_eq_of_eq_zero hlen' fun i hi ↦ diagJump_eq_zero_of_gt hi
      rw [hsum_pascal, sum_Icc_pascalTerm_sub (diagJump d') (by omega) hkL]
      exact prod_peelFirstColDiag_step hq_pos hqk hkL hbk
        (diagJump_eq_zero_of_gt (by omega))
        (fun hq1 ↦ diagJump_peelFirstColDiag_zero_of_peak_one hd hq1 (by omega) hk)
        (fun _ hi1 ↦ diagJump_peelFirstColDiag hd hqk hk hi1)
    · rw [diagClassOfLength_eq_empty_of_notMem hk, Finset.card_empty]
      have hb0 : diagJump d k = 0 := by
        by_contra hne0; exact hk ((diagJump_ne_zero_iff_mem_allowedFirstPartsOfDiag hd hqk).mp hne0)
      rw [hb0, add_zero, Nat.choose_succ_self, zero_mul, zero_mul]

/-- Non-vanishing characterization for `k > seqPeak d`: for `d ∈ diagSeqSet n` and `seqPeak d < k`,
`#(diagClassOfLength n d k) ≠ 0` if and only if `k ∈ allowedFirstPartsOfDiag d`. -/
theorem card_diagClassOfLength_ne_zero_iff {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClassOfLength n d k) ≠ 0 ↔ k ∈ allowedFirstPartsOfDiag d := by
  rw [Finset.card_ne_zero, nonempty_diagClassOfLength_iff hd]

/-- Decomposition of the cardinality of a diagonal equivalence class $[d]$ as the sum of its
length-stratum cardinalities over `k ∈ Finset.Icc (seqPeak d) d.length`. -/
theorem card_diagClass_eq_sum_Icc {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) =
      ∑ k ∈ Finset.Icc (seqPeak d) d.length, #(diagClassOfLength n d k) := by
  have hbiUnion : diagClass n d =
      (Finset.Icc (seqPeak d) d.length).biUnion (diagClassOfLength n d) := by
    ext α; simp only [mem_diagClass, Finset.mem_biUnion, Finset.mem_Icc, mem_diagClassOfLength]
    refine ⟨?_, fun ⟨_, _, h1, _⟩ ↦ h1⟩
    rintro rfl
    have hmem : α.parts.card ∈ allowedFirstPartsOfDiag (diagList α) := by
      rw [allowedFirstPartsOfDiag_diagList]
      exact card_parts_mem_allowedFirstParts (diagList_eq_diagFromBlocks α)
    refine ⟨α.parts.card, ⟨?_, le_length_of_mem_allowedFirstPartsOfDiag hd hmem⟩, rfl, rfl⟩
    rw [allowedFirstPartsOfDiag_def] at hmem; exact le_of_mem_allowedFirstParts hmem
  rw [hbiUnion, Finset.card_biUnion]
  intro _ _ _ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ h₁ h₂
  rw [mem_diagClassOfLength] at h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)

/-- Total diagonal equivalence class cardinality: for `d ∈ diagSeqSet n` with peak
`q = seqPeak d` and length `L = d.length`,
$$|[d]| = \prod_{i=q}^{L-1} \binom{b_i + b_{i+1} + 1}{b_i + 1}.$$ -/
theorem card_diagClass {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) =
      ∏ i ∈ Finset.Ico (seqPeak d) d.length,
        (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1) := by
  rw [card_diagClass_eq_sum_Icc hd]
  have hcongr :
      ∑ k ∈ Finset.Icc (seqPeak d) d.length, #(diagClassOfLength n d k) =
        ∑ k ∈ Finset.Icc (seqPeak d) d.length, pascalTerm (diagJump d) (seqPeak d) d.length k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.1 with hqk | hqk
    · subst hqk; rw [card_diagClassOfLength_peak hd]; simp [pascalTerm]
    · have hq_pos : 1 ≤ seqPeak d :=
        (getD_pos_of_mem_diagSeqSet hd (by omega)).trans (getD_le_seqPeak d 0)
      have hIcc_ico : Finset.Icc (seqPeak d) (k - 2) = Finset.Ico (seqPeak d) (k - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [card_diagClassOfLength_of_gt hd hqk, hIcc_ico]; dsimp only [pascalTerm]
      rw [ite_eq_right_iff.mpr (by omega)]
  rw [hcongr, sum_Icc_pascalTerm (diagJump d) (seqPeak_le_length_of_mem_diagSeqSet hd)]

/-- Conjugate peak largest-part stratum cardinality: for `d ∈ diagSeqSet n` with peak
`q = seqPeak d` and length `L = d.length`,
$$|[d]_q^*| = \prod_{i=q}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$ -/
theorem card_diagClassWithMaxPart_peak {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClassWithMaxPart n d (seqPeak d)) =
      ∏ i ∈ Finset.Ico (seqPeak d) d.length,
        (diagJump d i + diagJump d (i + 1)).choose (diagJump d i) := by
  rw [← Fintype.card_coe (diagClassWithMaxPart n d (seqPeak d)),
    ← Fintype.card_congr (diagClassOfLengthEquivWithMaxPart n d (seqPeak d)),
    Fintype.card_coe, card_diagClassOfLength_peak hd]

/-- Conjugate largest-part stratum cardinality for `k > seqPeak d`: for `d ∈ diagSeqSet n` with
peak `q = seqPeak d`, length `L = d.length`, and `q < k`,
$$|[d]_k^*| = \binom{b_{k-1} + b_k}{b_{k-1} + 1}
  \prod_{i=q}^{k-2} \binom{b_i + b_{i+1} + 1}{b_i + 1}
  \prod_{i=k}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$ -/
theorem card_diagClassWithMaxPart_of_gt {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hqk : seqPeak d < k) :
    #(diagClassWithMaxPart n d k) =
      (diagJump d (k - 1) + diagJump d k).choose (diagJump d (k - 1) + 1) *
        (∏ i ∈ Finset.Icc (seqPeak d) (k - 2),
          (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1)) *
        (∏ i ∈ Finset.Ico k d.length,
          (diagJump d i + diagJump d (i + 1)).choose (diagJump d i)) := by
  rw [← Fintype.card_coe (diagClassWithMaxPart n d k),
    ← Fintype.card_congr (diagClassOfLengthEquivWithMaxPart n d k),
    Fintype.card_coe, card_diagClassOfLength_of_gt hd hqk]

/-! ### Corollary 4.6: Consequences when tail multiplicities satisfy $s_i \ge 2$ -/

private theorem diagJump_adj_eq_zero_of_two_le {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hs : ∀ r ∈ Finset.Ico 1 (seqPeak d), 2 ≤ seqTailMult d r) {i : ℕ} (hqi : seqPeak d ≤ i) :
    diagJump d i = 0 ∨ diagJump d (i + 1) = 0 := by
  by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
  have hu_diag := diagList_upperPartitionOfDiag hd
  have hu_eq := upperPartitionOfDiag_def d hd
  have hu_card : (upperPartitionOfDiag d hd).parts.card = seqPeak d := by
    rw [hu_eq, card_parts_upperPartitionFromBlocks]
  have hcount : ∀ r, seqPeak d ≤ r →
      diagJump d r = ((Finset.Icc 1 (seqPeak d)).filter fun m ↦
        diagStepSeq (upperPartitionOfDiag d hd) m = r).card := by
    intro r hqr; have hc := count_diagStepList_of_diagList_eq hd hu_diag hu_card r
    by_cases hrL : r ≤ d.length
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hqr, hrL⟩) hnot)] at hc
      rw [← hc, diagStepList_def, hu_card]
      have haux : ∀ m : ℕ,
          ((List.range m).map fun j ↦ diagStepSeq (upperPartitionOfDiag d hd) (j + 1)).count r =
            ((Finset.Icc 1 m).filter fun j ↦
              diagStepSeq (upperPartitionOfDiag d hd) j = r).card := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
            List.count_singleton, ih, hIcc, Finset.filter_insert]
          by_cases h : diagStepSeq (upperPartitionOfDiag d hd) (m + 1) = r <;>
            simp [h, Finset.mem_Icc]
      exact haux (seqPeak d)
    · rw [diagJump_eq_zero_of_gt (by omega)]; symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro m hm hmeq
      rw [Finset.mem_Icc] at hm
      have hd_len : d.length = seqPeak d + ∑ j ∈ Finset.Icc 1 (seqPeak d), seqTailMult d j := by
        have h1 := congrArg List.length (eq_diagFromBlocks_of_mem_diagSeqSet hd)
        rw [length_diagFromBlocks] at h1; simpa using h1
      have hle : diagStepSeq (upperPartitionOfDiag d hd) m ≤ d.length := by
        rw [hu_eq, diagStepSeq_upperPartitionFromBlocks _ _ _ hm.1 hm.2, hd_len]
        have hsum : ∑ j ∈ Finset.Icc m (seqPeak d), seqTailMult d j ≤
            ∑ j ∈ Finset.Icc 1 (seqPeak d), seqTailMult d j :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hm.1)
        omega
      omega
  rw [hcount i hqi, Finset.card_ne_zero] at h1
  rw [hcount (i + 1) (by omega), Finset.card_ne_zero] at h2
  rcases h1 with ⟨m₁, hm₁⟩; rcases h2 with ⟨m₂, hm₂⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
  have hv₁ : i = seqPeak d + ∑ j ∈ Finset.Icc m₁ (seqPeak d), seqTailMult d j := by
    rw [← hm₁.2, hu_eq]; exact diagStepSeq_upperPartitionFromBlocks _ _ _ hm₁.1.1 hm₁.1.2
  have hv₂ : i + 1 = seqPeak d + ∑ j ∈ Finset.Icc m₂ (seqPeak d), seqTailMult d j := by
    rw [← hm₂.2, hu_eq]; exact diagStepSeq_upperPartitionFromBlocks _ _ _ hm₂.1.1 hm₂.1.2
  have hm₂_lt_m₁ : m₂ < m₁ := by
    by_contra hge; push Not at hge
    have hsum : ∑ j ∈ Finset.Icc m₂ (seqPeak d), seqTailMult d j ≤
        ∑ j ∈ Finset.Icc m₁ (seqPeak d), seqTailMult d j :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hge)
    omega
  have hsm₂ : 2 ≤ seqTailMult d m₂ := hs m₂ (Finset.mem_Ico.mpr ⟨hm₂.1.1, by omega⟩)
  have hsplit :
      ∑ j ∈ Finset.Icc m₂ (seqPeak d), seqTailMult d j =
        seqTailMult d m₂ + ∑ j ∈ Finset.Icc (m₂ + 1) (seqPeak d), seqTailMult d j := by
    have hIcc : Finset.Icc m₂ (seqPeak d) = insert m₂ (Finset.Icc (m₂ + 1) (seqPeak d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
  have hsum : ∑ j ∈ Finset.Icc m₁ (seqPeak d), seqTailMult d j ≤
      ∑ j ∈ Finset.Icc (m₂ + 1) (seqPeak d), seqTailMult d j :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (by omega : m₂ + 1 ≤ m₁))
  omega

/-- Singleton peak-length stratum: if $s_i \ge 2$ for all $1 \le i < q$, then $|[d]_q| = 1$. -/
theorem card_diagClassOfLength_peak_eq_one_of_two_le {n : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (hs : ∀ r ∈ Finset.Ico 1 (seqPeak d), 2 ≤ seqTailMult d r) :
    #(diagClassOfLength n d (seqPeak d)) = 1 := by
  rw [card_diagClassOfLength_peak hd]
  refine Finset.prod_eq_one fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
  rcases diagJump_adj_eq_zero_of_two_le hd hs hi.1 with h0 | h0 <;> simp [h0]

/-- Product formula when tail multiplicities satisfy $s_i \ge 2$ ($1 \le i < q$) and $s_q \ge 1$:
$|[d]| = \prod_{i=q}^{L} (b_i + 1)$. -/
theorem card_diagClass_eq_prod_succ_of_two_le {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hs : ∀ r ∈ Finset.Ico 1 (seqPeak d), 2 ≤ seqTailMult d r)
    (hsq : 1 ≤ seqTailMult d (seqPeak d)) :
    #(diagClass n d) = ∏ i ∈ Finset.Icc (seqPeak d) d.length, (diagJump d i + 1) := by
  have hq_pos : 1 ≤ seqPeak d := by
    by_contra hq0; have hq0' : seqPeak d = 0 := by omega
    rw [hq0', seqTailMult_def] at hsq; simp at hsq
  have hbq0 : diagJump d (seqPeak d) = 0 := by
    by_contra hne0; have h0 := (diagJump_seqPeak_ne_zero_iff hd hq_pos).mp hne0; omega
  have hqL : seqPeak d < d.length := by
    rw [eq_diagFromBlocks_of_mem_diagSeqSet hd, seqPeak_diagFromBlocks, length_diagFromBlocks]
    have hle : seqTailMult d (seqPeak d) ≤ ∑ i ∈ Finset.Icc 1 (seqPeak d), seqTailMult d i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hq_pos, le_rfl⟩)
    omega
  rw [card_diagClass hd]
  have hcongr :
      ∏ i ∈ Finset.Ico (seqPeak d) d.length,
          (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1) =
        ∏ i ∈ Finset.Ico (seqPeak d) d.length, (diagJump d (i + 1) + 1) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
    rcases diagJump_adj_eq_zero_of_two_le hd hs hi.1 with h0 | h0 <;> simp [h0]
  have hshift :
      ∏ i ∈ Finset.Ico (seqPeak d) d.length, (diagJump d (i + 1) + 1) =
        ∏ j ∈ Finset.Icc (seqPeak d + 1) d.length, (diagJump d j + 1) := by
    refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hIcc : Finset.Icc (seqPeak d) d.length =
      insert (seqPeak d) (Finset.Icc (seqPeak d + 1) d.length) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hcongr, hshift, hIcc, Finset.prod_insert (by simp [Finset.mem_Icc]), hbq0, zero_add, one_mul]

/-- Realization of arbitrary class sizes: for every positive integer $m \ge 1$, there exist
$n \in \mathbb{N}$ and $d \in \Delta(n)$ such that $|[d]| = m$. -/
theorem exists_diagClass_card_eq {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n : ℕ) (d : List ℕ), d ∈ diagSeqSet n ∧ #(diagClass n d) = m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hd0 : diagFromBlocks 1 (fun _ ↦ 0) ∈ diagSeqSet 1 := by
      simpa using diagFromBlocks_mem_diagSeqSet 1 (fun _ ↦ 0)
    refine ⟨1, diagFromBlocks 1 (fun _ ↦ 0), hd0, ?_⟩
    rw [card_diagClass hd0, seqPeak_diagFromBlocks, length_diagFromBlocks]; simp
  · let q := m - 1
    let s : ℕ → ℕ := fun r ↦ if r = q then 1 else 0
    let d := diagFromBlocks q s
    let n := q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k
    have hd : d ∈ diagSeqSet n := diagFromBlocks_mem_diagSeqSet q s
    have hq : seqPeak d = q := seqPeak_diagFromBlocks q s
    have hL : d.length = q + 1 := by
      dsimp only [d]; rw [length_diagFromBlocks]
      have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Ico])]
      have h0 : ∑ k ∈ Finset.Ico 1 q, s k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Ico] at hk; simp [s, show k ≠ q by omega]
      simp [s, h0]
    have hu_diag := diagList_upperPartitionFromBlocks q s rfl
    have hbq : diagJump d q = 0 := by
      have hne0 : ¬ diagJump d q ≠ 0 := by
        rw [← hq, diagJump_seqPeak_ne_zero_iff hd (by omega), hq,
          seqTailMult_diagFromBlocks s (by omega) le_rfl]; simp [s]
      omega
    have hbq1 : diagJump d (q + 1) = q := by
      have hget1 : d.getD q 0 = diagSeq (upperPartitionFromBlocks q s rfl) (q + 1) :=
        (congrArg (fun l ↦ l.getD q 0) hu_diag.symm).trans
          (by simpa using getD_diagList (upperPartitionFromBlocks q s rfl) (k := q + 1) (by omega))
      rw [diagJump_def, Nat.add_sub_cancel, hget1, List.getD_eq_default _ _ (by omega),
        Nat.sub_zero, diagSeq_upperPartitionFromBlocks_gt q s rfl (by omega)]
      have hall :
          ((Finset.Icc 1 q).filter fun i ↦ q + 1 ≤ q + ∑ k ∈ Finset.Icc i q, s k) =
            Finset.Icc 1 q := by
        apply Finset.filter_eq_self.mpr; intro i hi; rw [Finset.mem_Icc] at hi
        have hle : s q ≤ ∑ k ∈ Finset.Icc i q, s k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hi.2, le_rfl⟩)
        have hsq : s q = 1 := by simp [s]
        omega
      rw [hall, Nat.card_Icc]; omega
    refine ⟨n, d, hd, ?_⟩
    rw [card_diagClass hd, hq, hL]
    have hsing : Finset.Ico q (q + 1) = {q} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hsing, Finset.prod_singleton, hbq, hbq1,
      show 0 + q + 1 = m by omega, Nat.choose_one_right]

private def tailBlocks (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1)) (j + 1)

private theorem length_tailBlocks (q : ℕ) (s : ℕ → ℕ) :
    (tailBlocks q s).length = ∑ j ∈ Finset.Icc 1 q, s j := by
  induction q with
  | zero => simp [tailBlocks]
  | succ q ih =>
    have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
    simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.flatMap_cons, List.length_append, List.length_replicate]

private theorem drop_diagFromBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagFromBlocks q s).drop q = tailBlocks q s := by
  rw [diagFromBlocks_def, List.drop_left' (by simp)]; rfl

private theorem tailBlocks_trunc (q k : ℕ) (s : ℕ → ℕ) (hkq : k ≤ q) :
    tailBlocks q (fun j ↦ if j ≤ k then s j else 0) = tailBlocks k s := by
  induction q, hkq using Nat.le_induction with
  | base =>
    simp only [tailBlocks]; apply List.flatMap_congr; intro j hj
    rw [List.mem_reverse, List.mem_range] at hj; simp [show j + 1 ≤ k by omega]
  | succ q hkq ih =>
    simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.flatMap_cons]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), List.replicate_zero, List.nil_append]; exact ih

private theorem getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_drop (l : List ℕ) (a b : ℕ) : (l.drop a).getD b 0 = l.getD (a + b) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_take {l : List ℕ} {m i : ℕ} (hi : i < m) :
    (l.take m).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private theorem tailBlocks_step_eq (q r : ℕ) (s : ℕ → ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    let m := ∑ j ∈ Finset.Icc (r + 1) q, s j
    tailBlocks q (fun j ↦ if j = r then s r + 1 else s j) =
      (tailBlocks q s).take m ++ [r] ++ (tailBlocks q s).drop m ∧
      (2 ≤ s r → (tailBlocks q s).getD m 0 = r ∧ (tailBlocks q s).getD (m + 1) 0 = r) := by
  induction q, hrq using Nat.le_induction with
  | base =>
    dsimp only
    rw [Finset.Icc_eq_empty_of_lt (by omega : r < r + 1), Finset.sum_empty, List.take_zero,
      List.drop_zero, List.nil_append]
    have hhead : tailBlocks r s = List.replicate (s r) r ++ tailBlocks (r - 1) s := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
      simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons]; rfl
    have hhead1 : tailBlocks r (fun j ↦ if j = r then s r + 1 else s j) =
        List.replicate (s r + 1) r ++ tailBlocks (r - 1) s := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
      simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, ↓reduceIte]
      congr 1; apply List.flatMap_congr; intro j hj; rw [List.mem_reverse, List.mem_range] at hj
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    refine ⟨?_, fun hsr ↦ ?_⟩
    · simp [hhead, hhead1, List.replicate_succ]
    · rw [hhead]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s r ≠ 0) with ⟨t1, ht1⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : t1 ≠ 0) with ⟨t2, ht2⟩
      rw [ht1, ht2]; simp [List.replicate_succ]
  | succ q hrq ih =>
    have hIcc : Finset.Icc (r + 1) (q + 1) = insert (q + 1) (Finset.Icc (r + 1) q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum : ∑ j ∈ Finset.Icc (r + 1) (q + 1), s j =
        s (q + 1) + ∑ j ∈ Finset.Icc (r + 1) q, s j := by rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : tailBlocks (q + 1) s =
        List.replicate (s (q + 1)) (q + 1) ++ tailBlocks q s := by
      simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons]
    have hstep1 : tailBlocks (q + 1) (fun j ↦ if j = r then s r + 1 else s j) =
        List.replicate (s (q + 1)) (q + 1) ++
          tailBlocks q (fun j ↦ if j = r then s r + 1 else s j) := by
      simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, show q + 1 ≠ r by omega, ↓reduceIte]
    dsimp only at ih ⊢; rw [hsum, hstep, hstep1]
    set m := ∑ j ∈ Finset.Icc (r + 1) q, s j
    set blk := List.replicate (s (q + 1)) (q + 1)
    have hblk_len : blk.length = s (q + 1) := List.length_replicate
    have hle1 : blk.length ≤ s (q + 1) + m := by omega
    have hle2 : blk.length ≤ s (q + 1) + m + 1 := by omega
    refine ⟨?_, fun hsr ↦ ?_⟩
    · rw [ih.1, List.take_append, List.take_of_length_le hle1,
        show s (q + 1) + m - blk.length = m by omega,
        List.drop_append, List.drop_eq_nil_of_le hle1, List.nil_append,
        show s (q + 1) + m - blk.length = m by omega]
      simp [List.append_assoc]
    · obtain ⟨hg0, hg1⟩ := ih.2 hsr
      exact ⟨by rw [getD_append_right hle1, show s (q + 1) + m - blk.length = m by omega, hg0],
        by rw [getD_append_right hle2, show s (q + 1) + m + 1 - blk.length = m + 1 by omega, hg1]⟩

/-- Peak-truncation invariance: for $1 \le k < q$ and $s_k \ge 2$, setting $s'_j = s_j$ for
$1 \le j \le k$ and $s'_j = 0$ for $k < j \le q$, the sequences
$d = \mathrm{diagFromBlocks}\ q\ s'$ and $d' = \mathrm{diagFromBlocks}\ k\ s$ satisfy
$|[d]| = |[d']|$. -/
theorem card_diagClass_eq_of_peak_drop {q k : ℕ} (s : ℕ → ℕ) (hk1 : 1 ≤ k) (hkq : k < q)
    (hsk : 2 ≤ s k) :
    #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q,
        j * (if j ≤ k then s j else 0))
      (diagFromBlocks q fun j ↦ if j ≤ k then s j else 0)) =
    #(diagClass (k * (k + 1) / 2 + ∑ j ∈ Finset.Icc 1 k, j * s j)
      (diagFromBlocks k s)) := by
  let s' : ℕ → ℕ := fun j ↦ if j ≤ k then s j else 0
  let d := diagFromBlocks q s'; let d' := diagFromBlocks k s
  have hd := diagFromBlocks_mem_diagSeqSet q s'; have hd' := diagFromBlocks_mem_diagSeqSet k s
  have hdrop : d.drop q = d'.drop k := by
    rw [drop_diagFromBlocks, drop_diagFromBlocks]; exact tailBlocks_trunc q k s (le_of_lt hkq)
  have hlen_d : d.length = q + (tailBlocks k s).length := by
    dsimp only [d]; rw [length_diagFromBlocks, length_tailBlocks]
    have htr := congrArg List.length (tailBlocks_trunc q k s (le_of_lt hkq))
    rw [length_tailBlocks, length_tailBlocks] at htr; exact congrArg (q + ·) htr
  have hlen_d' : d'.length = k + (tailBlocks k s).length := by
    dsimp only [d']; rw [length_diagFromBlocks, length_tailBlocks]
  have hget_shift : ∀ m : ℕ, d.getD (q + m) 0 = d'.getD (k + m) 0 := fun m ↦ by
    rw [← getD_drop d q m, ← getD_drop d' k m, hdrop]
  have hjump_shift : ∀ m ≥ 1, diagJump d (q + m) = diagJump d' (k + m) := fun m hm ↦ by
    rw [diagJump_def, diagJump_def, show q + m - 1 = q + (m - 1) by omega,
      show k + m - 1 = k + (m - 1) by omega, hget_shift (m - 1), hget_shift m]
  have htail_head : (tailBlocks k s).getD 0 0 = k ∧ (tailBlocks k s).getD 1 0 = k := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    simp only [Nat.succ_eq_add_one] at hsk ⊢
    have h1 : tailBlocks (k' + 1) s = List.replicate (s (k' + 1)) (k' + 1) ++ tailBlocks k' s := by
      simp only [tailBlocks, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : s (k' + 1) ≠ 0) with ⟨t1, ht1⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : t1 ≠ 0) with ⟨t2, ht2⟩
    rw [h1, ht1, ht2]; simp [List.replicate_succ]
  have hjump_k1 : diagJump d' (k + 1) = 0 := by
    rw [diagJump_def, Nat.add_sub_cancel, show k = k + 0 by omega,
      ← getD_drop d' k 0, ← getD_drop d' k 1, drop_diagFromBlocks,
      htail_head.1, htail_head.2, Nat.sub_self]
  have hjump_q1 : diagJump d (q + 1) = 0 := by rw [hjump_shift 1 le_rfl, hjump_k1]
  have hL_ge : q + 2 ≤ d.length := by
    rw [hlen_d, length_tailBlocks]
    have hle := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
    omega
  rw [card_diagClass hd, card_diagClass hd', seqPeak_diagFromBlocks, seqPeak_diagFromBlocks]
  have hIco_d : Finset.Ico q d.length = insert q (Finset.Ico (q + 1) d.length) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hIco_d' : Finset.Ico k d'.length = insert k (Finset.Ico (k + 1) d'.length) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco_d, Finset.prod_insert (by simp), hIco_d', Finset.prod_insert (by simp),
    hjump_q1, hjump_k1]
  simp only [add_zero, Nat.choose_self, one_mul]
  refine Finset.prod_bij (fun i _ ↦ k + (i - q)) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨q + (j - k), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; simp only [Finset.mem_Ico] at hi
    rw [show k + (i - q) + 1 = k + (i - q + 1) by omega,
      ← hjump_shift (i - q) (by omega), ← hjump_shift (i - q + 1) (by omega),
      show q + (i - q) = i by omega, show q + (i - q + 1) = i + 1 by omega]

private theorem card_diagClass_eq_of_step_two_le {q r : ℕ} (s : ℕ → ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hsr : 2 ≤ s r) :
    #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q,
        j * (if j = r then s r + 1 else s j))
      (diagFromBlocks q fun j ↦ if j = r then s r + 1 else s j)) =
    #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * s j)
      (diagFromBlocks q s)) := by
  let s₁ : ℕ → ℕ := fun j ↦ if j = r then s r + 1 else s j
  let d₁ := diagFromBlocks q s₁; let d₂ := diagFromBlocks q s
  have hd₁ := diagFromBlocks_mem_diagSeqSet q s₁; have hd₂ := diagFromBlocks_mem_diagSeqSet q s
  let m := ∑ j ∈ Finset.Icc (r + 1) q, s j; let p := q + m
  obtain ⟨ht_eq, ht_val⟩ := tailBlocks_step_eq q r s hr1 hrq
  obtain ⟨hTm0, hTm1⟩ := ht_val hsr
  have hm_le : m + 2 ≤ (tailBlocks q s).length := by
    rw [length_tailBlocks]
    have hsplit : ∑ j ∈ Finset.Icc 1 q, s j =
        (∑ j ∈ Finset.Icc 1 r, s j) + ∑ j ∈ Finset.Icc (r + 1) q, s j := by
      have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) q) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hunion : Finset.Icc 1 q = Finset.Icc 1 r ∪ Finset.Icc (r + 1) q := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
    have hle := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩)
    dsimp only [m]; omega
  have hd₁_eq : d₁ = List.range' 1 q ++
      ((tailBlocks q s).take m ++ [r] ++ (tailBlocks q s).drop m) := by
    dsimp only [d₁]; rw [diagFromBlocks_def, ← tailBlocks, ht_eq]
  have hd₂_eq : d₂ = List.range' 1 q ++ tailBlocks q s := diagFromBlocks_def q s
  have htake_len : ((tailBlocks q s).take m).length = m := List.length_take_of_le (by omega)
  have hlen₁ : d₁.length = d₂.length + 1 := by rw [hd₁_eq, hd₂_eq]; simp [htake_len]; omega
  have hp2_le_L₂ : p + 2 ≤ d₂.length := by rw [hd₂_eq]; simp; dsimp only [p]; omega
  have hget_rng_ge : ∀ (l : List ℕ) (i : ℕ), q ≤ i →
      (List.range' 1 q ++ l).getD i 0 = l.getD (i - q) 0 := fun l i hqi ↦ by
    have hq_len : (List.range' 1 q).length = q := List.length_range'
    rw [getD_append_right (by omega), hq_len]
  have hlow : ∀ i ≤ p, d₁.getD i 0 = d₂.getD i 0 := fun i hip ↦ by
    rcases lt_or_ge i q with hiq | hqi
    · have hq_len : (List.range' 1 q).length = q := List.length_range'
      rw [hd₁_eq, hd₂_eq, getD_append_left (by omega), getD_append_left (by omega)]
    · rw [hd₁_eq, hd₂_eq, hget_rng_ge _ i hqi, hget_rng_ge _ i hqi]
      have him : i - q ≤ m := by dsimp only [p] at hip; omega
      rcases lt_or_eq_of_le him with hlt | heq
      · rw [List.append_assoc, getD_append_left (by omega), getD_take hlt]
      · rw [heq, List.append_assoc, getD_append_right (by omega), htake_len, Nat.sub_self, hTm0]
        rfl
  have hval_p0 : d₂.getD p 0 = r := by
    rw [hd₂_eq, hget_rng_ge _ p (by dsimp only [p]; omega),
      show p - q = m by dsimp only [p]; omega, hTm0]
  have hval_p1 : d₂.getD (p + 1) 0 = r := by
    rw [hd₂_eq, hget_rng_ge _ (p + 1) (by dsimp only [p]; omega),
      show p + 1 - q = m + 1 by dsimp only [p]; omega, hTm1]
  have hhigh : ∀ t : ℕ, d₁.getD (p + 1 + t) 0 = d₂.getD (p + t) 0 := fun t ↦ by
    rw [hd₁_eq, hd₂_eq, hget_rng_ge _ _ (by dsimp only [p]; omega),
      hget_rng_ge _ _ (by dsimp only [p]; omega),
      show p + 1 + t - q = m + 1 + t by dsimp only [p]; omega,
      show p + t - q = m + t by dsimp only [p]; omega, List.append_assoc,
      getD_append_right (by omega), htake_len, show m + 1 + t - m = t + 1 by omega]
    exact getD_drop (tailBlocks q s) m t
  have hb_low : ∀ i, q ≤ i → i ≤ p → diagJump d₁ i = diagJump d₂ i := fun i hqi hip ↦ by
    rw [diagJump_def, diagJump_def, hlow (i - 1) (by omega), hlow i hip]
  have hb_p1_d₂ : diagJump d₂ (p + 1) = 0 := by
    rw [diagJump_def, Nat.add_sub_cancel, hval_p0, hval_p1, Nat.sub_self]
  have hb_p1_d₁ : diagJump d₁ (p + 1) = 0 := by
    rw [diagJump_def, Nat.add_sub_cancel, hlow p le_rfl,
      show p + 1 = p + 1 + 0 by omega, hhigh 0, Nat.add_zero, Nat.sub_self]
  have hb_p2_d₁ : diagJump d₁ (p + 2) = 0 := by
    rw [diagJump_def, show p + 2 - 1 = p + 1 + 0 by omega, show p + 2 = p + 1 + 1 by omega,
      hhigh 0, hhigh 1, Nat.add_zero, hval_p0, hval_p1, Nat.sub_self]
  have hb_high : ∀ i, p + 2 ≤ i → diagJump d₁ (i + 1) = diagJump d₂ i := fun i hi ↦ by
    rw [diagJump_def, diagJump_def, Nat.add_sub_cancel]
    have h1 := hhigh (i - p - 1); have h2 := hhigh (i - p)
    rw [show p + 1 + (i - p - 1) = i by omega, show p + (i - p - 1) = i - 1 by omega] at h1
    rw [show p + 1 + (i - p) = i + 1 by omega, show p + (i - p) = i by omega] at h2; rw [h1, h2]
  rw [card_diagClass hd₁, card_diagClass hd₂, seqPeak_diagFromBlocks, seqPeak_diagFromBlocks, hlen₁]
  have hsplit₁ : Finset.Ico q (d₂.length + 1) =
      Finset.Ico q (p + 1) ∪ insert (p + 1) (Finset.Ico (p + 2) (d₂.length + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
  have hdisj₁ :
      Disjoint (Finset.Ico q (p + 1)) (insert (p + 1) (Finset.Ico (p + 2) (d₂.length + 1))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_insert] at hx1 hx2; omega
  have hsplit₂ : Finset.Ico q d₂.length = Finset.Ico q (p + 1) ∪ Finset.Ico (p + 1) d₂.length := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj₂ : Disjoint (Finset.Ico q (p + 1)) (Finset.Ico (p + 1) d₂.length) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit₁, Finset.prod_union hdisj₁, Finset.prod_insert (by simp),
    hsplit₂, Finset.prod_union hdisj₂, hb_p1_d₁, hb_p2_d₁]
  simp only [add_zero, Nat.choose_self, one_mul]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
    rw [hb_low i hi.1 (by omega)]
    rcases lt_or_eq_of_le (show i ≤ p by omega) with hip | rfl
    · rw [hb_low (i + 1) (by omega) (by omega)]
    · rw [hb_p1_d₁, hb_p1_d₂]
  · refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hgt
      · rw [show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = (p + 2) + 1 by omega,
          hb_p2_d₁, hb_p1_d₂, hb_high (p + 2) le_rfl]
      · rw [show i - 1 + 1 = i by omega, ← hb_high (i - 1) (by omega),
          show i - 1 + 1 = i by omega, ← hb_high i hi.1]

/-- Multiplicity-capping invariance: replacing each tail multiplicity $s_i$ by
$\sigma_i = \min(s_i, 2)$ for $1 \le i \le q$ preserves $|[d]|$. -/
theorem card_diagClass_eq_of_min_two (q : ℕ) (s : ℕ → ℕ) :
    #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * s j)
      (diagFromBlocks q s)) =
    #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * min (s j) 2)
      (diagFromBlocks q fun j ↦ min (s j) 2)) := by
  let excess : (ℕ → ℕ) → ℕ := fun t ↦ ∑ j ∈ Finset.Icc 1 q, (t j - min (t j) 2)
  have hmain : ∀ m : ℕ, ∀ t : ℕ → ℕ, excess t = m →
      #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * t j)
        (diagFromBlocks q t)) =
      #(diagClass (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * min (t j) 2)
        (diagFromBlocks q fun j ↦ min (t j) 2)) := by
    intro m; induction m with
    | zero =>
      intro t hm
      have hcongr : ∀ j ∈ Finset.Icc 1 q, t j = min (t j) 2 := fun j hj ↦ by
        have hle := Finset.single_le_sum (f := fun j ↦ t j - min (t j) 2)
          (fun _ _ ↦ Nat.zero_le _) hj
        dsimp only [excess] at hm; omega
      rw [Finset.sum_congr rfl fun j hj ↦ congrArg (j * ·) (hcongr j hj).symm,
        diagFromBlocks_congr hcongr]
    | succ m ih =>
      intro t hm
      have hex : ∃ r ∈ Finset.Icc 1 q, 2 < t r := by
        by_contra hall; push Not at hall
        have h0 : excess t = 0 := Finset.sum_eq_zero fun j hj ↦ by have := hall j hj; omega
        omega
      rcases hex with ⟨r, hr, htr⟩; rw [Finset.mem_Icc] at hr
      let t' : ℕ → ℕ := fun j ↦ if j = r then t r - 1 else t j
      have ht_eq : ∀ j, (if j = r then t' r + 1 else t' j) = t j := fun j ↦ by
        by_cases hjr : j = r <;> simp [t', hjr]; omega
      have hstep := card_diagClass_eq_of_step_two_le t' hr.1 hr.2 (by simp [t']; omega)
      rw [Finset.sum_congr rfl (fun j _ ↦ by rw [ht_eq j]),
        diagFromBlocks_congr fun j _ ↦ ht_eq j] at hstep
      have hmin_eq : ∀ j, min (t' j) 2 = min (t j) 2 := fun j ↦ by
        by_cases hjr : j = r <;> simp [t', hjr]; omega
      have hex' : excess t' = m := by
        dsimp only [excess] at hm ⊢
        have hsplit : Finset.Icc 1 q = insert r (Finset.Icc 1 q \ {r}) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_sdiff, Finset.mem_singleton]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at hm ⊢
        have hcongr : ∑ j ∈ Finset.Icc 1 q \ {r}, (t' j - min (t' j) 2) =
            ∑ j ∈ Finset.Icc 1 q \ {r}, (t j - min (t j) 2) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj; simp [t', hj.2]
        rw [hcongr]; simp only [t', ↓reduceIte] at hm ⊢; omega
      rw [hstep, ih t' hex', Finset.sum_congr rfl (fun j _ ↦ by rw [hmin_eq j]),
        diagFromBlocks_congr fun j _ ↦ hmin_eq j]
  exact hmain (excess s) s rfl

end Papers.arxiv_2412_06856
