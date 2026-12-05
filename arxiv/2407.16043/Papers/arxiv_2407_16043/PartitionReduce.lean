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

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Partition $s$-Reduction, $s$-Blow-Up, and Empty-Remainder Involution (`arXiv:2407.16043`)

The $s$-reduction and $s$-blow-up operations on partitions and Young diagrams together with the
conjugation involution on partitions whose parts are all divisible by $s$
(`rc.tex`).

## Main declarations

- **$s$-reduction**: `sReduceYD`, `sReduceSize`, `sReduce`, `mul_sReduceSize_add_sum_remSeq`,
  `partDivCount_eq_colLen_zero_sReduceYD`, `sCellCount_eq_rowLen_zero_sReduceYD`,
  `sCellCount_eq_conjugate_card_sReduce`.
- **$s$-blow-up**: `sBlowUpYD`, `sBlowUp`, `partDivCount_sBlowUp`, `sCellCount_sBlowUp`,
  `sReduce_sBlowUp`, `sBlowUpYD_sReduce_eq_iff`, `sBlowUp_sReduce_eq_of_remSeq_eq_nil`.
- **Empty-remainder involution**: `constOneInvolution`, `constOneInvolution_involutive`,
  `partDivCount_constOneInvolution`, `sCellCount_constOneInvolution`, `constOneInvolution_one`.

## Source correspondence

- `rc.tex:594-616`: `sReduceYD`, `sReduce`, `sBlowUpYD`, `sBlowUp`, `sReduce_sBlowUp`,
  `sBlowUpYD_sReduce_eq_iff`.
- `Construction \ref{const:1}` (`rc.tex:619-624`): `constOneInvolution`,
  `constOneInvolution_involutive`, `partDivCount_constOneInvolution`,
  `sCellCount_constOneInvolution`, `constOneInvolution_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

private theorem sum_range_getD_div (l : List ℕ) (s : ℕ) :
    ∑ i ∈ Finset.range l.length, l.getD i 0 / s = (l.map (· / s)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

private theorem sum_range_rowLen_sub_succ (D : YoungDiagram) {N : ℕ} (hN : D.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, (D.rowLen i - D.rowLen (i + 1)) = D.rowLen 0 := by
  have htele : ∀ k, ∑ i ∈ Finset.range k, (D.rowLen i - D.rowLen (i + 1)) =
      D.rowLen 0 - D.rowLen k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 := D.rowLen_anti k (k + 1) (Nat.le_succ k)
      have h2 := D.rowLen_anti 0 k (Nat.zero_le k); omega
  rw [htele N, YoungDiagram.rowLen_eq_zero_of_colLen_le hN, Nat.sub_zero]

/-! ### $s$-reduction, $s$-blow-up, and empty-remainder involution -/

/-- The $s$-reduction Young diagram $\lambda \downarrow_s$ whose $i$-th row has length
$\lfloor \lambda_i / s \rfloor$. -/
def sReduceYD (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin lam.parts.card ↦ (YoungDiagram.ofPartition lam).rowLen i / s)
    (fun _ _ hij ↦ Nat.div_le_div_right ((YoungDiagram.ofPartition lam).rowLen_anti _ _ hij))

/-- Explicit unfolding of `sReduceYD`. -/
theorem sReduceYD_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sReduceYD s lam = YoungDiagram.ofRowLensFin
      (fun i : Fin lam.parts.card ↦ (YoungDiagram.ofPartition lam).rowLen i / s)
      (fun _ _ hij ↦ Nat.div_le_div_right ((YoungDiagram.ofPartition lam).rowLen_anti _ _ hij)) :=
  by rfl

@[simp, grind =] theorem rowLen_sReduceYD (s : ℕ) {n : ℕ} (lam : Nat.Partition n) (i : ℕ) :
    (sReduceYD s lam).rowLen i = (YoungDiagram.ofPartition lam).rowLen i / s := by
  by_cases hi : i < lam.parts.card
  · rw [sReduceYD_def]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · trans 0
    · rw [sReduceYD_def]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact Nat.not_lt.mp hi), Nat.zero_div]

@[simp, grind =] theorem sReduceYD_zero {n : ℕ} (lam : Nat.Partition n) : sReduceYD 0 lam = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

@[simp, grind =] theorem sReduceYD_one {n : ℕ} (lam : Nat.Partition n) :
    sReduceYD 1 lam = YoungDiagram.ofPartition lam :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- The size $|\lambda \downarrow_s|$ of the $s$-reduced diagram. -/
def sReduceSize (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : ℕ := (sReduceYD s lam).card

/-- Explicit unfolding of `sReduceSize`. -/
theorem sReduceSize_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sReduceSize s lam = (sReduceYD s lam).card := by rfl

@[simp, grind =] theorem sReduceSize_zero {n : ℕ} (lam : Nat.Partition n) :
    sReduceSize 0 lam = 0 := by simp [sReduceSize_def]

@[simp, grind =] theorem sReduceSize_one {n : ℕ} (lam : Nat.Partition n) :
    sReduceSize 1 lam = n := by simp [sReduceSize_def]

/-- `sReduceSize s lam` equals the sum of integer quotients `p / s` along `partsList lam`. -/
theorem sReduceSize_eq_sum_partsList_div (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sReduceSize s lam = ((partsList lam).map (· / s)).sum := by
  rw [sReduceSize_def, YoungDiagram.card_eq_sum_range_rowLen (N := lam.parts.card) _
    (by rw [sReduceYD_def]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _)]
  simp only [rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList]
  rw [← length_partsList lam]; exact sum_range_getD_div (partsList lam) s

/-- Division identity $s |\lambda \downarrow_s| + |\boldsymbol{\rho}_s(\lambda)| = n$. -/
theorem mul_sReduceSize_add_sum_remSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    s * sReduceSize s lam + (remSeq s lam).sum = n := by
  rw [sReduceSize_eq_sum_partsList_div, sum_remSeq_eq_sum_map_mod]
  conv_rhs => rw [← sum_partsList lam]
  generalize partsList lam = l; induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hdiv : s * (a / s) + a % s = a := Nat.div_add_mod a s; rw [mul_add]; omega

/-- When `remSeq s lam = []`, `s * (sReduceYD s lam).card = n`. -/
theorem mul_sReduceSize_of_remSeq_eq_nil {s n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) : s * (sReduceYD s lam).card = n := by
  have h := mul_sReduceSize_add_sum_remSeq s lam
  rw [sReduceSize_def, hrem, List.sum_nil, add_zero] at h; exact h

/-- The $s$-reduction partition $\lambda \downarrow_s$. -/
def sReduce (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : Nat.Partition (sReduceYD s lam).card :=
  (sReduceYD s lam).toPartition rfl

/-- Explicit unfolding of `sReduce`. -/
theorem sReduce_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sReduce s lam = (sReduceYD s lam).toPartition rfl := by rfl

@[simp, grind =] theorem ofPartition_sReduce (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    YoungDiagram.ofPartition (sReduce s lam) = sReduceYD s lam := by
  rw [sReduce_def]; exact YoungDiagram.ofPartition_toPartition rfl

/-- Number of rows of `sReduceYD s lam` is at most `lam.parts.card`. -/
theorem colLen_zero_sReduceYD_le (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (sReduceYD s lam).colLen 0 ≤ lam.parts.card := by
  rw [sReduceYD_def]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- When `remSeq s lam = []`, `sReduceYD s lam` has exactly `lam.parts.card` rows. -/
theorem colLen_zero_sReduceYD {s n : ℕ} (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    (sReduceYD s lam).colLen 0 = lam.parts.card := by
  apply le_antisymm (colLen_zero_sReduceYD_le s lam)
  rcases Nat.eq_zero_or_pos lam.parts.card with h0 | hpos
  · omega
  · by_contra! hlt
    have hzero : (sReduceYD s lam).rowLen (lam.parts.card - 1) = 0 :=
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have hidx : lam.parts.card - 1 < (partsList lam).length := by rw [length_partsList]; omega
    rw [rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList,
      List.getD_eq_getElem _ _ hidx] at hzero
    set p := (partsList lam)[lam.parts.card - 1]
    have hp_mem : p ∈ lam.parts := mem_partsList.mp (List.getElem_mem _)
    have hp_pos : 0 < p := lam.parts_pos hp_mem
    have hp_dvd : s ∣ p := (remSeq_eq_nil_iff.mp hrem) p hp_mem
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact hp_pos.ne' (zero_dvd_iff.mp hp_dvd)
    · have hdiv_pos : 0 < p / s := Nat.div_pos (Nat.le_of_dvd hp_pos hp_dvd) hs; omega

/-- When `remSeq s lam = []`, `partDivCount s lam` equals the number of rows of
`sReduceYD s lam`. -/
theorem partDivCount_eq_colLen_zero_sReduceYD {s n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) : partDivCount s lam = (sReduceYD s lam).colLen 0 := by
  rw [remSeq_eq_nil_iff_partDivCount.mp hrem, colLen_zero_sReduceYD lam hrem]

/-- When `0 < s` and `remSeq s lam = []`, `sCellCount s lam` equals `(sReduceYD s lam).rowLen 0`. -/
theorem sCellCount_eq_rowLen_zero_sReduceYD {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) : sCellCount s lam = (sReduceYD s lam).rowLen 0 := by
  rw [sCellCount_eq_sum_range hs lam]
  have hdvd : ∀ i, s ∣ (YoungDiagram.ofPartition lam).rowLen i := fun i ↦ by
    rw [rowLen_ofPartition_eq_getD_partsList]
    by_cases hi : i < (partsList lam).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (remSeq_eq_nil_iff.mp hrem) _ (mem_partsList.mp (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]; exact dvd_zero s
  have hcongr :
      ∑ i ∈ Finset.range lam.parts.card, ((YoungDiagram.ofPartition lam).rowLen i -
          (YoungDiagram.ofPartition lam).rowLen (i + 1)) / s =
        ∑ i ∈ Finset.range lam.parts.card,
          ((sReduceYD s lam).rowLen i - (sReduceYD s lam).rowLen (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hdvd i with ⟨a, ha⟩; rcases hdvd (i + 1) with ⟨b, hb⟩
    rw [rowLen_sReduceYD, rowLen_sReduceYD, ha, hb, Nat.mul_div_cancel_left _ hs,
      Nat.mul_div_cancel_left _ hs, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hs]
  rw [hcongr, sum_range_rowLen_sub_succ _ (colLen_zero_sReduceYD_le s lam)]

/-- When `0 < s` and `remSeq s lam = []`, `sCellCount s lam` equals the row count of
`(sReduceYD s lam).transpose`. -/
theorem sCellCount_eq_colLen_zero_transpose_sReduceYD {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    sCellCount s lam = (sReduceYD s lam).transpose.colLen 0 := by
  rw [YoungDiagram.colLen_transpose, sCellCount_eq_rowLen_zero_sReduceYD hs lam hrem]

/-- When `0 < s` and `remSeq s lam = []`, `sCellCount s lam` equals the number of columns of
`sReduce s lam`. -/
theorem sCellCount_eq_conjugate_card_sReduce {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    sCellCount s lam = (sReduce s lam).conjugate.parts.card := by
  rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
    ofPartition_sReduce, sCellCount_eq_colLen_zero_transpose_sReduceYD hs lam hrem]

/-- The $s$-blow-up Young diagram $D \uparrow_s$ obtained by multiplying every row length of
`D` by `s`. -/
def sBlowUpYD (s : ℕ) (D : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (D.colLen 0) ↦ s * D.rowLen i)
    (fun _ _ hij ↦ Nat.mul_le_mul_left s (D.rowLen_anti _ _ hij))

/-- Explicit unfolding of `sBlowUpYD`. -/
theorem sBlowUpYD_def (s : ℕ) (D : YoungDiagram) :
    sBlowUpYD s D = YoungDiagram.ofRowLensFin (fun i : Fin (D.colLen 0) ↦ s * D.rowLen i)
      (fun _ _ hij ↦ Nat.mul_le_mul_left s (D.rowLen_anti _ _ hij)) := by rfl

@[simp, grind =] theorem rowLen_sBlowUpYD (s : ℕ) (D : YoungDiagram) (i : ℕ) :
    (sBlowUpYD s D).rowLen i = s * D.rowLen i := by
  by_cases hi : i < D.colLen 0
  · rw [sBlowUpYD_def]; exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · trans 0
    · rw [sBlowUpYD_def]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi), mul_zero]

@[simp, grind =] theorem card_sBlowUpYD (s : ℕ) (D : YoungDiagram) :
    (sBlowUpYD s D).card = s * D.card := by
  have hcard := YoungDiagram.card_ofRowLensFin (fun i : Fin (D.colLen 0) ↦ s * D.rowLen i)
    (fun _ _ hij ↦ Nat.mul_le_mul_left s (D.rowLen_anti _ _ hij))
  rw [← sBlowUpYD_def] at hcard
  rw [hcard, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
    ← YoungDiagram.card_eq_sum_range_rowLen D le_rfl]

/-- For `0 < s`, `sBlowUpYD s D` has the same number of rows as `D`. -/
theorem colLen_zero_sBlowUpYD {s : ℕ} (hs : 0 < s) (D : YoungDiagram) :
    (sBlowUpYD s D).colLen 0 = D.colLen 0 := by
  apply le_antisymm (by rw [sBlowUpYD_def]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
  rcases Nat.eq_zero_or_pos (D.colLen 0) with h0 | hpos
  · omega
  · by_contra! hlt
    have hzero : (sBlowUpYD s D).rowLen (D.colLen 0 - 1) = 0 :=
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    rw [rowLen_sBlowUpYD] at hzero
    have hrow_pos : 0 < D.rowLen (D.colLen 0 - 1) :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hmul_pos : 0 < s * D.rowLen (D.colLen 0 - 1) := Nat.mul_pos hs hrow_pos; omega

@[simp, grind =] theorem sBlowUpYD_one (D : YoungDiagram) : sBlowUpYD 1 D = D :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

@[simp, grind =] theorem sBlowUpYD_zero (D : YoungDiagram) : sBlowUpYD 0 D = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- The $s$-blow-up partition $\mu \uparrow_s \vdash s m$ obtained by multiplying every part of
$\mu \vdash m$ by $s$. -/
def sBlowUp (s : ℕ) {m : ℕ} (μ : Nat.Partition m) : Nat.Partition (s * m) :=
  (sBlowUpYD s (YoungDiagram.ofPartition μ)).toPartition (by simp)

/-- Explicit unfolding of `sBlowUp`. -/
theorem sBlowUp_def (s : ℕ) {m : ℕ} (μ : Nat.Partition m) :
    sBlowUp s μ = (sBlowUpYD s (YoungDiagram.ofPartition μ)).toPartition (by simp) := by rfl

@[simp, grind =] theorem ofPartition_sBlowUp (s : ℕ) {m : ℕ} (μ : Nat.Partition m) :
    YoungDiagram.ofPartition (sBlowUp s μ) = sBlowUpYD s (YoungDiagram.ofPartition μ) := by
  rw [sBlowUp_def]; exact YoungDiagram.ofPartition_toPartition _

@[grind =] theorem rowLen_ofPartition_sBlowUp (s : ℕ) {m : ℕ} (μ : Nat.Partition m) (i : ℕ) :
    (YoungDiagram.ofPartition (sBlowUp s μ)).rowLen i =
      s * (YoungDiagram.ofPartition μ).rowLen i := by simp

@[simp, grind =] theorem remSeq_sBlowUp (s : ℕ) {m : ℕ} (μ : Nat.Partition m) :
    remSeq s (sBlowUp s μ) = [] := by
  rw [remSeq_eq_nil_iff]; intro p hp
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_partsList.mpr hp)
  rw [← rowLen_ofPartition_eq_partsList_getElem (sBlowUp s μ) hi,
    rowLen_ofPartition_sBlowUp] at hget
  rw [← hget]; exact dvd_mul_right s _

/-- For `0 < s`, `partDivCount s (sBlowUp s μ)` equals `μ.parts.card`. -/
theorem partDivCount_sBlowUp {s m : ℕ} (hs : 0 < s) (μ : Nat.Partition m) :
    partDivCount s (sBlowUp s μ) = μ.parts.card := by
  rw [remSeq_eq_nil_iff_partDivCount.mp (remSeq_sBlowUp s μ),
    ← YoungDiagram.colLen_zero_ofPartition, ofPartition_sBlowUp,
    colLen_zero_sBlowUpYD hs, YoungDiagram.colLen_zero_ofPartition]

/-- For `0 < s`, `sCellCount s (sBlowUp s μ)` equals `μ.conjugate.parts.card`. -/
theorem sCellCount_sBlowUp {s m : ℕ} (hs : 0 < s) (μ : Nat.Partition m) :
    sCellCount s (sBlowUp s μ) = μ.conjugate.parts.card := by
  rw [sCellCount_eq_sum_range hs (sBlowUp s μ)]
  have hcard : (sBlowUp s μ).parts.card = μ.parts.card := by
    rw [← partDivCount_sBlowUp hs μ, remSeq_eq_nil_iff_partDivCount.mp (remSeq_sBlowUp s μ)]
  rw [hcard]
  have hcongr : ∑ i ∈ Finset.range μ.parts.card,
      ((YoungDiagram.ofPartition (sBlowUp s μ)).rowLen i -
        (YoungDiagram.ofPartition (sBlowUp s μ)).rowLen (i + 1)) / s =
      ∑ i ∈ Finset.range μ.parts.card,
        ((YoungDiagram.ofPartition μ).rowLen i - (YoungDiagram.ofPartition μ).rowLen (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowLen_ofPartition_sBlowUp, rowLen_ofPartition_sBlowUp, ← Nat.mul_sub_left_distrib,
      Nat.mul_div_cancel_left _ hs]
  rw [hcongr, sum_range_rowLen_sub_succ _ (YoungDiagram.colLen_zero_ofPartition μ).le,
    ← YoungDiagram.colLen_transpose, ← YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_zero_ofPartition]

/-- At the Young diagram level, $s$-reducing an $s$-blow-up recovers the original diagram. -/
theorem sReduceYD_sBlowUp {s m : ℕ} (hs : 0 < s) (μ : Nat.Partition m) :
    sReduceYD s (sBlowUp s μ) = YoungDiagram.ofPartition μ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [rowLen_sReduceYD, rowLen_ofPartition_sBlowUp, Nat.mul_div_cancel_left _ hs])

/-- Parts equality for `sReduce s (sBlowUp s μ)` and `μ`. -/
theorem sReduce_sBlowUp_parts {s m : ℕ} (hs : 0 < s) (μ : Nat.Partition m) :
    (sReduce s (sBlowUp s μ)).parts = μ.parts := by
  have hYD : YoungDiagram.ofPartition (sReduce s (sBlowUp s μ)) = YoungDiagram.ofPartition μ := by
    rw [ofPartition_sReduce, sReduceYD_sBlowUp hs μ]
  have hlens := congrArg YoungDiagram.rowLens hYD
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hlens
  simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hlens

/-- Size identity for `sReduceYD s (sBlowUp s μ)`. -/
theorem sReduceSize_sBlowUp {s m : ℕ} (hs : 0 < s) (μ : Nat.Partition m) :
    (sReduceYD s (sBlowUp s μ)).card = m := by
  rw [sReduceYD_sBlowUp hs μ, YoungDiagram.card_ofPartition]

/-- Left-inverse law `(μ ↑_s) ↓_s = μ` for `0 < s`. -/
theorem sReduce_sBlowUp {s m : ℕ} (hs : 0 < s) (μ : Nat.Partition m) :
    Equiv.cast (congrArg Nat.Partition (sReduceSize_sBlowUp hs μ)) (sReduce s (sBlowUp s μ)) =
      μ := by
  ext; rw [TauCeti.parts_equivCast (sReduceSize_sBlowUp hs μ), sReduce_sBlowUp_parts hs μ]

/-- `(λ ↓_s) ↑_s = λ` at Young diagram level iff `remSeq s lam = []`. -/
theorem sBlowUpYD_sReduce_eq_iff (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sBlowUpYD s (sReduceYD s lam) = YoungDiagram.ofPartition lam ↔ remSeq s lam = [] := by
  rw [← YoungDiagram.rowLen_injective.eq_iff, funext_iff, remSeq_eq_nil_iff]; constructor
  · intro h p hp; obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_partsList.mpr hp)
    have hrow := h i
    rw [rowLen_sBlowUpYD, rowLen_sReduceYD, rowLen_ofPartition_eq_partsList_getElem lam hi,
      hget] at hrow
    exact ⟨p / s, hrow.symm⟩
  · intro hdvd i
    rw [rowLen_sBlowUpYD, rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList]
    by_cases hi : i < (partsList lam).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact Nat.mul_div_cancel' (hdvd _ (mem_partsList.mp (List.getElem_mem _)))
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi), Nat.zero_div, mul_zero]

/-- Parts equality `(sBlowUp s (sReduce s lam)).parts = lam.parts ↔ remSeq s lam = []`. -/
theorem sBlowUp_sReduce_parts_eq_iff (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (sBlowUp s (sReduce s lam)).parts = lam.parts ↔ remSeq s lam = [] := by
  rw [← sBlowUpYD_sReduce_eq_iff s lam]; constructor
  · intro h
    have hYD : YoungDiagram.ofPartition (sBlowUp s (sReduce s lam)) =
        YoungDiagram.ofPartition lam := by
      exact YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, h])
    simpa [ofPartition_sBlowUp, ofPartition_sReduce] using hYD
  · intro h
    have hYD : YoungDiagram.ofPartition (sBlowUp s (sReduce s lam)) =
        YoungDiagram.ofPartition lam := by simpa [ofPartition_sBlowUp, ofPartition_sReduce] using h
    have hlens := congrArg YoungDiagram.rowLens hYD
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hlens
    simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hlens

/-- Partition identity `(λ ↓_s) ↑_s = λ` when `remSeq s lam = []`. -/
theorem sBlowUp_sReduce_eq_of_remSeq_eq_nil (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) :
    Equiv.cast (congrArg Nat.Partition (mul_sReduceSize_of_remSeq_eq_nil lam hrem))
      (sBlowUp s (sReduce s lam)) = lam := by
  ext; rw [TauCeti.parts_equivCast (mul_sReduceSize_of_remSeq_eq_nil lam hrem),
    (sBlowUp_sReduce_parts_eq_iff s lam).mpr hrem]

/-- Involution on partitions with empty remainder sequence sending
$\lambda \mapsto [\lambda \downarrow_s]' \uparrow_s$. -/
def constOneInvolution (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) : Nat.Partition n :=
  Equiv.cast (congrArg Nat.Partition (mul_sReduceSize_of_remSeq_eq_nil lam hrem))
    (sBlowUp s (sReduce s lam).conjugate)

/-- Explicit unfolding of `constOneInvolution`. -/
theorem constOneInvolution_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) :
    constOneInvolution s lam hrem =
      Equiv.cast (congrArg Nat.Partition (mul_sReduceSize_of_remSeq_eq_nil lam hrem))
        (sBlowUp s (sReduce s lam).conjugate) := by rfl

/-- Parts multiset of `constOneInvolution s lam hrem`. -/
theorem parts_constOneInvolution (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) :
    (constOneInvolution s lam hrem).parts = (sBlowUp s (sReduce s lam).conjugate).parts := by
  rw [constOneInvolution_def, TauCeti.parts_equivCast (mul_sReduceSize_of_remSeq_eq_nil lam hrem)]

/-- Ferrers diagram of `constOneInvolution s lam hrem`. -/
theorem ofPartition_constOneInvolution (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) :
    YoungDiagram.ofPartition (constOneInvolution s lam hrem) =
      sBlowUpYD s (sReduceYD s lam).transpose :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [YoungDiagram.rowLen_ofPartition, parts_constOneInvolution,
      ← YoungDiagram.rowLen_ofPartition, ofPartition_sBlowUp, YoungDiagram.ofPartition_conjugate,
      ofPartition_sReduce])

@[simp, grind =] theorem remSeq_constOneInvolution (s : ℕ) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) : remSeq s (constOneInvolution s lam hrem) = [] := by
  rw [remSeq_eq_nil_iff]; intro p hp; rw [parts_constOneInvolution] at hp
  exact (remSeq_eq_nil_iff.mp (remSeq_sBlowUp s (sReduce s lam).conjugate)) p hp

/-- For `0 < s`, `sReduceYD s (constOneInvolution s lam hrem)` transposes `sReduceYD s lam`. -/
theorem sReduceYD_constOneInvolution {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) :
    sReduceYD s (constOneInvolution s lam hrem) = (sReduceYD s lam).transpose :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [rowLen_sReduceYD, ofPartition_constOneInvolution, rowLen_sBlowUpYD,
      Nat.mul_div_cancel_left _ hs])

@[simp, grind =] theorem constOneInvolution_involutive {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    constOneInvolution s (constOneInvolution s lam hrem)
      (remSeq_constOneInvolution s lam hrem) = lam := by
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_constOneInvolution, sReduceYD_constOneInvolution hs,
    YoungDiagram.transpose_transpose]
  exact (sBlowUpYD_sReduce_eq_iff s lam).mpr hrem

@[simp, grind =] theorem partDivCount_constOneInvolution {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    partDivCount s (constOneInvolution s lam hrem) = sCellCount s lam := by
  rw [partDivCount_eq_colLen_zero_sReduceYD _ (remSeq_constOneInvolution s lam hrem),
    sReduceYD_constOneInvolution hs, sCellCount_eq_colLen_zero_transpose_sReduceYD hs lam hrem]

@[simp, grind =] theorem sCellCount_constOneInvolution {s n : ℕ} (hs : 0 < s)
    (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    sCellCount s (constOneInvolution s lam hrem) = partDivCount s lam := by
  rw [sCellCount_eq_colLen_zero_transpose_sReduceYD hs _ (remSeq_constOneInvolution s lam hrem),
    sReduceYD_constOneInvolution hs, YoungDiagram.transpose_transpose,
    partDivCount_eq_colLen_zero_sReduceYD lam hrem]

/-- At `s = 1`, `constOneInvolution` specializes to ordinary partition conjugation. -/
theorem constOneInvolution_one {n : ℕ} (lam : Nat.Partition n) :
    constOneInvolution 1 lam (remSeq_one lam) = lam.conjugate := by
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_constOneInvolution, sBlowUpYD_one, sReduceYD_one,
    YoungDiagram.ofPartition_conjugate]

end Papers.arxiv_2407_16043
