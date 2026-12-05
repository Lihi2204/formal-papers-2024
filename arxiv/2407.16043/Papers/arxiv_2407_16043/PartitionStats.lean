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

public import PaperLib.Combinatorics.Young.CorePartition

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Partition Statistics and Modulo-$s$ Sequences (`arXiv:2407.16043`)

Foundational partition statistics and modulo-$s$ positional sequences supporting the
generalized $s$-conjugation involution (`rc.tex`).

## Main declarations

- **Sorted parts and $s$-statistics**: `partsList`, `partDivCount` ($r_s$), `sCellSet`,
  `sCellCount` ($c_s$), `sCellCount_eq_sum_range`, `sCellCount_one`, `partDivCount_conjugate_one`.
- **Buryak--Feigin statistic and $2$-core of $6$**: `bfSet`, `bfStat`,
  `sCellCount_eq_bfStat_zero`, `lam321`, `isCore_two_lam321`, `eq_lam321_of_isCore_two`.
- **Modulo-$s$ sequences**: `remSeq` ($\boldsymbol{\rho}_s$), `rowIdxSeq`, `posSeq`
  ($\boldsymbol{\gamma}_s$), `colPosSeq` ($\boldsymbol{\gamma}'_s$),
  `partDivCount_add_length_remSeq`.

## Source correspondence

- `rc.tex:259-271`, `\label{fig:1}`: `partDivCount`, `sCellSet`, `sCellCount`,
  `sCellCount_eq_sum_range`.
- `rc.tex:278-280`: `remSeq`.
- `\label{rem:BF}` (`rc.tex:536-577`): `bfSet`, `bfStat`, `sCellCount_eq_bfStat_zero`, `lam321`,
  `isCore_two_lam321`, `eq_lam321_of_isCore_two`,
  `partDivCount_two_lam321_and_sCellCount_two_lam321`.
- `rc.tex:666-669`, `738-740`: `rowIdxSeq`, `posSeq`, `colPosSeq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

private theorem sort_coe_list_eq {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

/-! ### Sorted parts list, `partDivCount`, and `sCellCount` -/

/-- The weakly decreasing list of positive parts of `lam : Nat.Partition n`. -/
@[expose] def partsList {n : ℕ} (lam : Nat.Partition n) : List ℕ := lam.parts.sort (· ≥ ·)

/-- Explicit unfolding of `partsList`. -/
theorem partsList_def {n : ℕ} (lam : Nat.Partition n) :
    partsList lam = lam.parts.sort (· ≥ ·) := rfl

@[simp, grind =] theorem mem_partsList {n : ℕ} {lam : Nat.Partition n} {x : ℕ} :
    x ∈ partsList lam ↔ x ∈ lam.parts := Multiset.mem_sort (· ≥ ·)

/-- Every entry of `partsList lam` is strictly positive. -/
theorem pos_of_mem_partsList {n : ℕ} {lam : Nat.Partition n} {x : ℕ}
    (hx : x ∈ partsList lam) : 0 < x := lam.parts_pos (mem_partsList.mp hx)

@[simp, grind =] theorem sum_partsList {n : ℕ} (lam : Nat.Partition n) :
    (partsList lam).sum = n := Nat.Partition.sum_sort_parts lam

@[simp, grind =] theorem length_partsList {n : ℕ} (lam : Nat.Partition n) :
    (partsList lam).length = lam.parts.card := Multiset.length_sort (· ≥ ·)

/-- `partsList lam` is weakly decreasing (`List.SortedGE`). -/
theorem partsList_sortedGE {n : ℕ} (lam : Nat.Partition n) : (partsList lam).SortedGE :=
  (Multiset.pairwise_sort lam.parts (· ≥ ·)).sortedGE

/-- Adjacent and non-adjacent pairs of `partsList lam` satisfy `≥`. -/
theorem partsList_pairwise_ge {n : ℕ} (lam : Nat.Partition n) : (partsList lam).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort lam.parts (· ≥ ·)

/-- `partsList` is injective on `Nat.Partition n`. -/
theorem partsList_injective {n : ℕ} : Function.Injective (partsList (n := n)) :=
  Nat.Partition.sort_parts_injective

@[grind =] theorem rowLen_ofPartition_eq_getD_partsList {n : ℕ} (lam : Nat.Partition n) (i : ℕ) :
    (YoungDiagram.ofPartition lam).rowLen i = (partsList lam).getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition, partsList_def]

/-- Row lengths within `partsList.length` match indexing into `partsList`. -/
theorem rowLen_ofPartition_eq_partsList_getElem {n : ℕ} (lam : Nat.Partition n) {i : ℕ}
    (hi : i < (partsList lam).length) :
    (YoungDiagram.ofPartition lam).rowLen i = (partsList lam)[i] := by
  rw [rowLen_ofPartition_eq_getD_partsList, List.getD_eq_getElem _ _ hi]

@[simp, grind =] theorem partsList_zero (lam : Nat.Partition 0) : partsList lam = [] := by
  simp [partsList_def]

@[simp, grind =] theorem partsList_eq_nil_iff {n : ℕ} (lam : Nat.Partition n) :
    partsList lam = [] ↔ n = 0 :=
  ⟨fun h ↦ by rw [← sum_partsList lam, h, List.sum_nil],
    fun h ↦ by subst h; exact partsList_zero lam⟩

/-- Default-0 indexing into `partsList lam` is antitone. -/
theorem partsList_antitone_getD {n : ℕ} (lam : Nat.Partition n) {i j : ℕ} (hij : i ≤ j) :
    (partsList lam).getD j 0 ≤ (partsList lam).getD i 0 := by
  rw [← rowLen_ofPartition_eq_getD_partsList, ← rowLen_ofPartition_eq_getD_partsList]
  exact (YoungDiagram.ofPartition lam).rowLen_anti i j hij

/-- The number $r_s(\lambda)$ of parts of `lam` divisible by `s`. -/
@[expose] def partDivCount (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  (lam.parts.filter (s ∣ ·)).card

/-- Explicit unfolding of `partDivCount`. -/
theorem partDivCount_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    partDivCount s lam = (lam.parts.filter (s ∣ ·)).card := rfl

@[simp, grind =] theorem partDivCount_one {n : ℕ} (lam : Nat.Partition n) :
    partDivCount 1 lam = lam.parts.card := by simp [partDivCount_def]

@[simp, grind =] theorem partDivCount_zero {n : ℕ} (lam : Nat.Partition n) :
    partDivCount 0 lam = 0 := by
  rw [partDivCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact fun p hp hdvd ↦ (lam.parts_pos hp).ne' (zero_dvd_iff.mp hdvd)

/-- Expressing `partDivCount s lam` via `List.countP` on `partsList lam`. -/
theorem partDivCount_eq_countP_partsList (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    partDivCount s lam = (partsList lam).countP (fun p ↦ decide (s ∣ p)) := by
  rw [partDivCount_def]; conv_lhs => rw [← Multiset.sort_eq lam.parts (· ≥ ·)]
  rw [← partsList_def, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]

/-- Expressing `partDivCount s lam` by filtering row indices in `Finset.range`. -/
theorem partDivCount_eq_card_filter_range (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    partDivCount s lam = ((Finset.range lam.parts.card).filter
        fun i ↦ s ∣ (YoungDiagram.ofPartition lam).rowLen i).card := by
  rw [partDivCount_def, ← YoungDiagram.colLen_zero_ofPartition lam,
    ← YoungDiagram.card_filter_coe_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq]

/-- `partDivCount s lam` never exceeds the number of parts of `lam`. -/
theorem partDivCount_le_card_parts (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    partDivCount s lam ≤ lam.parts.card := by
  rw [partDivCount_def]; exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- At `s = 1`, `partDivCount 1 lam.conjugate` equals the largest part of `lam`. -/
theorem partDivCount_conjugate_one {n : ℕ} (lam : Nat.Partition n) :
    partDivCount 1 lam.conjugate = (YoungDiagram.ofPartition lam).rowLen 0 := by
  rw [partDivCount_one, ← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose]

/-- The finite set of $s$-cells of `lam`: cells $z \in \mathrm{ofPartition}\ \lambda$ with
$\mathrm{legLength}\ z = 0$ and $s \mid \mathrm{armLength}\ z + 1$. -/
def sCellSet (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : Finset (ℕ × ℕ) :=
  (YoungDiagram.ofPartition lam).cells.filter fun z ↦
    (YoungDiagram.ofPartition lam).legLength z = 0 ∧
      s ∣ (YoungDiagram.ofPartition lam).armLength z + 1

/-- Explicit unfolding of `sCellSet`. -/
theorem sCellSet_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sCellSet s lam = (YoungDiagram.ofPartition lam).cells.filter fun z ↦
      (YoungDiagram.ofPartition lam).legLength z = 0 ∧
        s ∣ (YoungDiagram.ofPartition lam).armLength z + 1 := by rfl

@[simp, grind =] theorem mem_sCellSet {s n : ℕ} {lam : Nat.Partition n} {z : ℕ × ℕ} :
    z ∈ sCellSet s lam ↔ z ∈ YoungDiagram.ofPartition lam ∧
      (YoungDiagram.ofPartition lam).legLength z = 0 ∧
      s ∣ (YoungDiagram.ofPartition lam).armLength z + 1 := by simp [sCellSet_def]

@[simp, grind =] theorem sCellSet_zero {n : ℕ} (lam : Nat.Partition n) : sCellSet 0 lam = ∅ := by
  ext z; simp [mem_sCellSet]

/-- The $s$-cell count $c_s(\lambda) = |\mathrm{sCellSet}_s(\lambda)|$. -/
def sCellCount (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : ℕ := (sCellSet s lam).card

/-- Explicit unfolding of `sCellCount`. -/
theorem sCellCount_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    sCellCount s lam = (sCellSet s lam).card := by rfl

@[simp, grind =] theorem sCellCount_zero {n : ℕ} (lam : Nat.Partition n) :
    sCellCount 0 lam = 0 := by simp [sCellCount_def]

private theorem card_filter_Icc_dvd {s m : ℕ} (hs : 0 < s) :
    ((Finset.Icc 1 m).filter (s ∣ ·)).card = m / s := by
  have himg : (Finset.Icc 1 m).filter (s ∣ ·) = (Finset.Icc 1 (m / s)).image (s * ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
    · rintro ⟨⟨hx1, hxm⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hs).mpr (by simpa [mul_comm] using hxm)⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk <;> omega
    · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hs hk1, mul_comm s k ▸ (Nat.le_div_iff_mul_le hs).mp hkm⟩,
        dvd_mul_right s k⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hs.ne'), Nat.card_Icc]; simp

private theorem card_sCell_youngDiagram {s : ℕ} (hs : 0 < s) (D : YoungDiagram) {N : ℕ}
    (hN : D.colLen 0 ≤ N) :
    (D.cells.filter fun z ↦ D.legLength z = 0 ∧ s ∣ D.armLength z + 1).card =
      ∑ i ∈ Finset.range N, (D.rowLen i - D.rowLen (i + 1)) / s := by
  rw [YoungDiagram.card_filter_cells D _ hN]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hanti : D.rowLen (i + 1) ≤ D.rowLen i := D.rowLen_anti i (i + 1) (Nat.le_succ i)
  have hrow : (Finset.range (D.rowLen i)).filter
      (fun j ↦ D.legLength (i, j) = 0 ∧ s ∣ D.armLength (i, j) + 1) =
      (Finset.Ico (D.rowLen (i + 1)) (D.rowLen i)).filter (fun j ↦ s ∣ D.rowLen i - j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      YoungDiagram.legLength_eq_zero_iff, YoungDiagram.mem_iff_lt_rowLen, not_lt,
      YoungDiagram.armLength_def]
    constructor
    · rintro ⟨hj, h1, h2⟩; have heq : D.rowLen i - j - 1 + 1 = D.rowLen i - j := by omega
      exact ⟨⟨h1, hj⟩, by rwa [heq] at h2⟩
    · rintro ⟨⟨h1, h2⟩, hdvd⟩; have heq : D.rowLen i - j - 1 + 1 = D.rowLen i - j := by omega
      exact ⟨h2, h1, by rwa [heq]⟩
  rw [hrow, ← card_filter_Icc_dvd hs]
  refine Finset.card_nbij (fun j ↦ D.rowLen i - j) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_)
  · dsimp only; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂; dsimp only at h; omega
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨D.rowLen i - k, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    have heq : D.rowLen i - (D.rowLen i - k) = k := by omega
    exact ⟨⟨by omega, by omega⟩, by rw [heq]; exact hk.2⟩

/-- Row-difference formula for $c_s(\lambda)$ over any row bound $N \ge \ell(\lambda)$. -/
theorem sCellCount_eq_sum_range_of_le {s n N : ℕ} (hs : 0 < s) (lam : Nat.Partition n)
    (hN : lam.parts.card ≤ N) :
    sCellCount s lam = ∑ i ∈ Finset.range N, ((YoungDiagram.ofPartition lam).rowLen i -
      (YoungDiagram.ofPartition lam).rowLen (i + 1)) / s := by
  rw [sCellCount_def, sCellSet_def]
  exact card_sCell_youngDiagram hs (YoungDiagram.ofPartition lam)
    (by rwa [YoungDiagram.colLen_zero_ofPartition])

/-- Row-difference formula for $c_s(\lambda)$: for $0 < s$, $c_s(\lambda)$ equals
$\sum_{i=0}^{\ell(\lambda)-1} \lfloor (\lambda_i - \lambda_{i+1}) / s \rfloor$. -/
theorem sCellCount_eq_sum_range {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    sCellCount s lam = ∑ i ∈ Finset.range lam.parts.card,
      ((YoungDiagram.ofPartition lam).rowLen i -
        (YoungDiagram.ofPartition lam).rowLen (i + 1)) / s :=
  sCellCount_eq_sum_range_of_le hs lam le_rfl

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

@[simp, grind =] theorem sCellCount_one {n : ℕ} (lam : Nat.Partition n) :
    sCellCount 1 lam = lam.conjugate.parts.card := by
  rw [sCellCount_eq_sum_range Nat.one_pos lam]; simp only [Nat.div_one]
  rw [sum_range_rowLen_sub_succ (YoungDiagram.ofPartition lam)
      (YoungDiagram.colLen_zero_ofPartition lam).le,
    ← YoungDiagram.colLen_transpose, ← YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_zero_ofPartition]

/-- At `s = 1`, `partDivCount 1 lam.conjugate = sCellCount 1 lam`. -/
theorem partDivCount_conjugate_one_eq_sCellCount {n : ℕ} (lam : Nat.Partition n) :
    partDivCount 1 lam.conjugate = sCellCount 1 lam := by rw [partDivCount_one, sCellCount_one]

/-- At `s = 1`, `sCellCount 1 lam.conjugate = partDivCount 1 lam`. -/
theorem sCellCount_conjugate_one_eq_partDivCount {n : ℕ} (lam : Nat.Partition n) :
    sCellCount 1 lam.conjugate = partDivCount 1 lam := by
  rw [sCellCount_one, Nat.Partition.conjugate_conjugate, partDivCount_one]

/-! ### Buryak--Feigin statistic and unique $2$-core of $6$ -/

/-- The Buryak--Feigin cell set $\mathrm{bf}_{\alpha,\beta}(\lambda)$ consisting of cells
$z \in \lambda$ satisfying $\alpha \cdot \leg(z) = \beta \cdot (\arm(z) + 1)$ and
$(\alpha + \beta) \mid \hook(z)$. -/
def bfSet (α β : ℕ) {n : ℕ} (lam : Nat.Partition n) : Finset (ℕ × ℕ) :=
  (YoungDiagram.ofPartition lam).cells.filter fun z ↦
    α * (YoungDiagram.ofPartition lam).legLength z =
      β * ((YoungDiagram.ofPartition lam).armLength z + 1) ∧
    (α + β) ∣ (YoungDiagram.ofPartition lam).hookLength z

/-- Explicit unfolding of `bfSet`. -/
theorem bfSet_def (α β : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    bfSet α β lam = (YoungDiagram.ofPartition lam).cells.filter fun z ↦
      α * (YoungDiagram.ofPartition lam).legLength z =
        β * ((YoungDiagram.ofPartition lam).armLength z + 1) ∧
      (α + β) ∣ (YoungDiagram.ofPartition lam).hookLength z := by rfl

@[simp, grind =] theorem mem_bfSet {α β n : ℕ} {lam : Nat.Partition n} {z : ℕ × ℕ} :
    z ∈ bfSet α β lam ↔ z ∈ YoungDiagram.ofPartition lam ∧
      α * (YoungDiagram.ofPartition lam).legLength z =
        β * ((YoungDiagram.ofPartition lam).armLength z + 1) ∧
      (α + β) ∣ (YoungDiagram.ofPartition lam).hookLength z := by simp [bfSet_def]

/-- The Buryak--Feigin statistic
$\mathrm{BF}_{\alpha,\beta}(\lambda) = |\mathrm{bf}_{\alpha,\beta}(\lambda)|$. -/
def bfStat (α β : ℕ) {n : ℕ} (lam : Nat.Partition n) : ℕ := (bfSet α β lam).card

/-- Explicit unfolding of `bfStat`. -/
theorem bfStat_def (α β : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    bfStat α β lam = (bfSet α β lam).card := by rfl

/-- For `0 < s`, `bfSet s 0 lam` coincides with `sCellSet s lam`. -/
theorem bfSet_zero_right {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    bfSet s 0 lam = sCellSet s lam := by
  ext z; simp only [mem_bfSet, mem_sCellSet, zero_mul, add_zero, mul_eq_zero, hs.ne', false_or]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hleg, hdvd⟩ ↦ ⟨hleg, ?_⟩, fun ⟨hleg, hdvd⟩ ↦ ⟨hleg, ?_⟩⟩
  · rwa [YoungDiagram.hookLength_def, hleg, add_zero] at hdvd
  · rwa [YoungDiagram.hookLength_def, hleg, add_zero]

/-- For `0 < s`, the $s$-cell count agrees with the Buryak--Feigin statistic `bfStat s 0`. -/
theorem sCellCount_eq_bfStat_zero {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    sCellCount s lam = bfStat s 0 lam := by rw [sCellCount_def, bfStat_def, bfSet_zero_right hs]

/-- The staircase partition $\lambda = (3, 2, 1) \vdash 6$. -/
@[expose] def lam321 : Nat.Partition 6 := Nat.Partition.ofSums 6 {3, 2, 1} (by decide)

/-- Explicit unfolding of `lam321`. -/
theorem lam321_def : lam321 = Nat.Partition.ofSums 6 {3, 2, 1} (by decide) := rfl

@[simp, grind =] theorem lam321_parts : lam321.parts = {3, 2, 1} := by
  simp [lam321_def, Multiset.filter_eq_self]

@[simp, grind =] theorem partsList_lam321 : partsList lam321 = [3, 2, 1] := by
  rw [partsList_def, lam321_parts]
  exact sort_coe_list_eq (by decide : [3, 2, 1].Pairwise (· ≥ ·)).sortedGE

private theorem betaSet_lam321 : (YoungDiagram.ofPartition lam321).betaSet = {1, 3, 5} := by
  have hcol : (YoungDiagram.ofPartition lam321).colLen 0 = 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, lam321_parts]; decide
  have hhook : ∀ i, i < 3 → (YoungDiagram.ofPartition lam321).firstColHook i =
      [3, 2, 1].getD i 0 + (2 - i) := fun i hi ↦ by
    rw [YoungDiagram.firstColHook_eq_rowLen_add (by omega), hcol,
      rowLen_ofPartition_eq_getD_partsList, partsList_lam321]
  ext h; rw [YoungDiagram.mem_betaSet_iff, hcol]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [hhook i hi]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  · intro hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact ⟨2, by omega, by rw [hhook 2 (by omega)]; decide⟩
    · exact ⟨1, by omega, by rw [hhook 1 (by omega)]; decide⟩
    · exact ⟨0, by omega, by rw [hhook 0 (by omega)]; decide⟩

/-- The partition $(3, 2, 1) \vdash 6$ is a $2$-core. -/
theorem isCore_two_lam321 : lam321.IsCore 2 := by
  rw [Nat.Partition.isCore_iff, YoungDiagram.isCore_iff_betaSet (by decide : 0 < 2), betaSet_lam321]
  refine ⟨fun h hh ↦ ?_, fun h hh hlt ↦ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢ <;>
    rcases hh with rfl | rfl | rfl <;> omega

private theorem finset_eq_range_of_downward_closed {T : Finset ℕ}
    (hdown : ∀ j, j + 1 ∈ T → j ∈ T) : T = Finset.range T.card := by
  have hle : ∀ m ∈ T, ∀ j ≤ m, j ∈ T := fun m hm j hjm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm; clear hjm
    induction d generalizing j with
    | zero => simpa using hm
    | succ d ih => exact hdown j (ih (j + 1) (by rwa [add_assoc, add_comm 1 d]))
  refine Finset.eq_of_subset_of_card_le (fun m hm ↦ Finset.mem_range.mpr ?_) (by simp)
  by_contra! hge
  have hcard := Finset.card_le_card fun j hj ↦
    hle m hm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [Finset.card_range] at hcard; omega

private theorem sum_range_two_mul_add_one (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 * j + 1) = k ^ 2 := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Uniqueness of the $2$-core of $6$: every $2$-core partition $\mu \vdash 6$ equals
$(3, 2, 1)$. -/
theorem eq_lam321_of_isCore_two (μ : Nat.Partition 6) (h : μ.IsCore 2) : μ = lam321 := by
  set D := YoungDiagram.ofPartition μ
  rcases (YoungDiagram.isCore_iff_betaSet (by decide : 0 < 2)).mp
    (Nat.Partition.isCore_iff.mp h) with ⟨hndvd, hsub⟩
  set T : Finset ℕ := D.betaSet.image (· / 2)
  have hodd : ∀ b ∈ D.betaSet, b = 2 * (b / 2) + 1 := fun b hb ↦ by have := hndvd b hb; omega
  have himg : D.betaSet = T.image (fun j ↦ 2 * j + 1) := by
    ext b; simp only [T, Finset.mem_image]
    exact ⟨fun hb ↦ ⟨b / 2, ⟨b, hb, rfl⟩, (hodd b hb).symm⟩,
      fun ⟨j, ⟨c, hc, hcj⟩, hjb⟩ ↦ by rw [← hjb, ← hcj, ← hodd c hc]; exact hc⟩
  have hinj : Function.Injective (fun j ↦ 2 * j + 1) := fun a b hab ↦ by dsimp only at hab; omega
  set k := D.betaSet.card
  have hcardT : T.card = k := by
    change T.card = D.betaSet.card; rw [himg, Finset.card_image_of_injective _ hinj]
  have hTdown : ∀ j, j + 1 ∈ T → j ∈ T := fun j hj ↦ by
    have hmem : 2 * (j + 1) + 1 ∈ D.betaSet := by
      rw [himg]; exact Finset.mem_image.mpr ⟨j + 1, hj, rfl⟩
    have hmem' := hsub _ hmem (by omega)
    rw [show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega] at hmem'
    exact Finset.mem_image.mpr ⟨2 * j + 1, hmem', by omega⟩
  have hT : T = Finset.range T.card := finset_eq_range_of_downward_closed hTdown
  have hbeta : D.betaSet = (Finset.range k).image (fun j ↦ 2 * j + 1) := by
    rw [himg]; conv_lhs => rw [hT, hcardT]
  have hsum : ∑ b ∈ D.betaSet, b = k ^ 2 := by
    rw [hbeta, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), sum_range_two_mul_add_one]
  have hcard := YoungDiagram.card_add_choose_two_betaSet D
  change D.card + k.choose 2 = ∑ h ∈ D.betaSet, h at hcard
  rw [hsum, YoungDiagram.card_ofPartition, Nat.choose_two_right] at hcard
  have hk : k = 3 := by
    rcases lt_trichotomy k 3 with hlt | heq | hgt
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with h0 | h1 | h2
      · simp [h0] at hcard
      · simp [h1] at hcard
      · simp [h2] at hcard
    · exact heq
    · have hk4 : 4 ≤ k := by omega
      have h1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have h2 : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := by
        simpa [mul_comm] using Nat.div_mul_le_self (k * (k - 1)) 2
      have h3 : 16 ≤ k * k := Nat.mul_le_mul hk4 hk4
      rw [sq] at hcard; omega
  have hbeta3 : D.betaSet = {1, 3, 5} := by rw [hbeta, hk]; decide
  exact YoungDiagram.ofPartition_injective (YoungDiagram.eq_of_betaSet_eq
    (hbeta3.trans betaSet_lam321.symm))

/-- Asymmetry witness on the unique $2$-core $(3, 2, 1) \vdash 6$: $r_2 = 1$ and $c_2 = 0$. -/
theorem partDivCount_two_lam321_and_sCellCount_two_lam321 :
    partDivCount 2 lam321 = 1 ∧ sCellCount 2 lam321 = 0 := by
  refine ⟨by rw [partDivCount_eq_countP_partsList, partsList_lam321]; decide, ?_⟩
  rw [sCellCount_eq_sum_range (by decide : 0 < 2), lam321_parts]
  have hcard : ({3, 2, 1} : Multiset ℕ).card = 3 := by decide
  rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [rowLen_ofPartition_eq_getD_partsList, partsList_lam321]; decide

/-! ### Sequences modulo $s$ -/

/-- The remainder sequence $\boldsymbol{\rho}_s(\lambda)$: nonzero remainders $p \bmod s$
along `partsList lam`. -/
@[expose] def remSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  ((partsList lam).map (· % s)).filter (· != 0)

/-- Explicit unfolding of `remSeq`. -/
theorem remSeq_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    remSeq s lam = ((partsList lam).map (· % s)).filter (· != 0) := rfl

/-- The $0$-based row index sequence of parts of `lam` not divisible by `s`. -/
@[expose] def rowIdxSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  (List.range (partsList lam).length).filter fun i ↦ !decide (s ∣ (partsList lam).getD i 0)

/-- Explicit unfolding of `rowIdxSeq`. -/
theorem rowIdxSeq_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    rowIdxSeq s lam = (List.range (partsList lam).length).filter
      fun i ↦ !decide (s ∣ (partsList lam).getD i 0) := rfl

/-- The $1$-based row position sequence $\boldsymbol{\gamma}_s(\lambda)$ of parts not divisible by
`s`. -/
@[expose] def posSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  (rowIdxSeq s lam).map (· + 1)

/-- Explicit unfolding of `posSeq`. -/
theorem posSeq_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    posSeq s lam = (rowIdxSeq s lam).map (· + 1) := rfl

/-- The $1$-based column position sequence
$\boldsymbol{\gamma}'_s(\lambda) = (\lceil \lambda_{\gamma_j}/s \rceil)$. -/
@[expose] def colPosSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  (rowIdxSeq s lam).map fun i ↦ (partsList lam).getD i 0 / s + 1

/-- Explicit unfolding of `colPosSeq`. -/
theorem colPosSeq_def (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    colPosSeq s lam = (rowIdxSeq s lam).map fun i ↦ (partsList lam).getD i 0 / s + 1 := rfl

/-- Every entry of `remSeq s lam` is positive. -/
theorem pos_of_mem_remSeq {s n : ℕ} {lam : Nat.Partition n} {x : ℕ}
    (hx : x ∈ remSeq s lam) : 0 < x := by
  rw [remSeq_def, List.mem_filter] at hx; exact Nat.pos_of_ne_zero (by simpa using hx.2)

/-- For `0 < s`, every entry of `remSeq s lam` is strictly less than `s`. -/
theorem lt_of_mem_remSeq {s n : ℕ} (hs : 0 < s) {lam : Nat.Partition n} {x : ℕ}
    (hx : x ∈ remSeq s lam) : x < s := by
  rw [remSeq_def, List.mem_filter, List.mem_map] at hx
  rcases hx.1 with ⟨p, _, rfl⟩; exact Nat.mod_lt p hs

/-- Expressing `remSeq s lam` by filtering non-multiples of `s` first. -/
theorem remSeq_eq_map_filter_not_dvd (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    remSeq s lam = ((partsList lam).filter fun p ↦ !decide (s ∣ p)).map (· % s) := by
  rw [remSeq_def, List.filter_map]
  refine congrArg (List.map (· % s)) (List.filter_congr fun p hp ↦ ?_)
  have hpos := pos_of_mem_partsList hp
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [hpos.ne']
  · by_cases hd : s ∣ p
    · simp [hd, Nat.mod_eq_zero_of_dvd hd]
    · simp [hd, bne_iff_ne, mt Nat.dvd_of_mod_eq_zero hd]

private theorem list_eq_map_range_getD (l : List ℕ) :
    l = (List.range l.length).map fun i ↦ l.getD i 0 := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]; exact (List.getD_eq_getElem l 0 hi1).symm

/-- Expressing `remSeq s lam` as remainders indexed by `rowIdxSeq s lam`. -/
theorem remSeq_eq_map_rowIdxSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    remSeq s lam = (rowIdxSeq s lam).map fun i ↦ (partsList lam).getD i 0 % s := by
  rw [remSeq_eq_map_filter_not_dvd, rowIdxSeq_def]
  conv_lhs => rw [list_eq_map_range_getD (partsList lam)]
  rw [List.filter_map, List.map_map]; rfl

/-- Sum of `remSeq s lam` equals the sum of all part remainders modulo `s`. -/
theorem sum_remSeq_eq_sum_map_mod (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (remSeq s lam).sum = ((partsList lam).map (· % s)).sum := by
  rw [remSeq_def]; generalize (partsList lam).map (· % s) = l
  induction l with | nil => simp | cons a l ih => by_cases ha : a = 0 <;> simp [ha, ih]

/-- Sum of `remSeq s lam` is at most `n`. -/
theorem sum_remSeq_le (s : ℕ) {n : ℕ} (lam : Nat.Partition n) : (remSeq s lam).sum ≤ n := by
  rw [sum_remSeq_eq_sum_map_mod]; conv_rhs => rw [← sum_partsList lam]
  generalize partsList lam = l; induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := Nat.mod_le a s; omega

/-- `n % s` agrees with `(remSeq s lam).sum % s`. -/
theorem sum_parts_mod_s (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    n % s = (remSeq s lam).sum % s := by
  rw [sum_remSeq_eq_sum_map_mod]
  calc n % s = (partsList lam).sum % s := by rw [sum_partsList lam]
    _ = ((partsList lam).map (· % s)).sum % s := by
      generalize partsList lam = l; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.sum_cons, List.map_cons]
        rw [Nat.add_mod, ih, ← Nat.add_mod, Nat.mod_add_mod]

@[simp, grind =] theorem remSeq_eq_nil_iff {s n : ℕ} {lam : Nat.Partition n} :
    remSeq s lam = [] ↔ ∀ p ∈ lam.parts, s ∣ p := by
  rw [remSeq_eq_map_filter_not_dvd, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact ⟨fun h p hp ↦ by simpa using h p (mem_partsList.mpr hp),
    fun h p hp ↦ by simpa using h p (mem_partsList.mp hp)⟩

@[simp, grind =] theorem remSeq_one {n : ℕ} (lam : Nat.Partition n) : remSeq 1 lam = [] := by
  simp

@[simp, grind =] theorem remSeq_zero {n : ℕ} (lam : Nat.Partition n) :
    remSeq 0 lam = partsList lam := by
  rw [remSeq_eq_map_filter_not_dvd]
  have hf : (partsList lam).filter (fun p ↦ !decide (0 ∣ p)) = partsList lam := by
    rw [List.filter_eq_self]
    exact fun p hp ↦ by simpa using (pos_of_mem_partsList hp).ne'
  rw [hf]; simp

/-- Membership characterization for `rowIdxSeq s lam`. -/
@[simp, grind =] theorem mem_rowIdxSeq {s n : ℕ} {lam : Nat.Partition n} {i : ℕ} :
    i ∈ rowIdxSeq s lam ↔ i < (partsList lam).length ∧ ¬ s ∣ (partsList lam).getD i 0 := by
  simp [rowIdxSeq_def]

/-- Membership characterization for `posSeq s lam`. -/
@[simp, grind =] theorem mem_posSeq {s n : ℕ} {lam : Nat.Partition n} {k : ℕ} :
    k ∈ posSeq s lam ↔ 1 ≤ k ∧ k ≤ lam.parts.card ∧ ¬ s ∣ (partsList lam).getD (k - 1) 0 := by
  rw [posSeq_def, List.mem_map]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [mem_rowIdxSeq, length_partsList] at hi
    exact ⟨by omega, hi.1, by simpa using hi.2⟩
  · rintro ⟨hk1, hk2, hnd⟩
    exact ⟨k - 1, mem_rowIdxSeq.mpr ⟨by rw [length_partsList]; omega, hnd⟩, by omega⟩

/-- Ceiling formula for `colPosSeq s lam` when `0 < s`. -/
theorem colPosSeq_eq_ceil {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    colPosSeq s lam = (rowIdxSeq s lam).map fun i ↦ ((partsList lam).getD i 0 + s - 1) / s := by
  rw [colPosSeq_def]; refine List.map_congr_left fun i hi ↦ ?_
  have hnd := (mem_rowIdxSeq.mp hi).2; set p := (partsList lam).getD i 0
  have hmod : 0 < p % s := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hnd)
  have hlt : p % s < s := Nat.mod_lt p hs
  have hdiv : p = s * (p / s) + p % s := (Nat.div_add_mod p s).symm
  have hsum : p + s - 1 = s * (p / s + 1) + (p % s - 1) := by rw [mul_add, mul_one]; omega
  rw [hsum, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : p % s - 1 < s), add_zero]

@[simp, grind =] theorem length_rowIdxSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (rowIdxSeq s lam).length = (remSeq s lam).length := by
  rw [remSeq_eq_map_rowIdxSeq, List.length_map]

@[simp, grind =] theorem length_posSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (posSeq s lam).length = (remSeq s lam).length := by
  rw [posSeq_def, List.length_map, length_rowIdxSeq]

@[simp, grind =] theorem length_colPosSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (colPosSeq s lam).length = (remSeq s lam).length := by
  rw [colPosSeq_def, List.length_map, length_rowIdxSeq]

@[simp, grind =] theorem rowIdxSeq_one {n : ℕ} (lam : Nat.Partition n) : rowIdxSeq 1 lam = [] := by
  rw [← List.length_eq_zero_iff, length_rowIdxSeq, remSeq_one, List.length_nil]

@[simp, grind =] theorem posSeq_one {n : ℕ} (lam : Nat.Partition n) : posSeq 1 lam = [] := by
  simp [posSeq_def]

@[simp, grind =] theorem colPosSeq_one {n : ℕ} (lam : Nat.Partition n) : colPosSeq 1 lam = [] := by
  simp [colPosSeq_def]

/-- `rowIdxSeq s lam` is strictly increasing. -/
theorem pairwise_lt_rowIdxSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (rowIdxSeq s lam).Pairwise (· < ·) := by
  rw [rowIdxSeq_def]; exact List.Pairwise.filter _ List.pairwise_lt_range

/-- `posSeq s lam` is strictly increasing. -/
theorem pairwise_lt_posSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    (posSeq s lam).Pairwise (· < ·) := by
  rw [posSeq_def]
  exact (pairwise_lt_rowIdxSeq s lam).map (· + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)

private theorem length_filter_add_length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with | nil => simp | cons a l ih => cases hp : p a <;> simp [hp] <;> omega

/-- Partition length splits into `partDivCount s lam + (remSeq s lam).length`. -/
theorem partDivCount_add_length_remSeq (s : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    partDivCount s lam + (remSeq s lam).length = lam.parts.card := by
  rw [partDivCount_eq_countP_partsList, List.countP_eq_length_filter,
    remSeq_eq_map_filter_not_dvd, List.length_map,
    length_filter_add_length_filter_not, length_partsList]

/-- `remSeq s lam` is empty iff every part is divisible by `s` (`partDivCount = card`). -/
theorem remSeq_eq_nil_iff_partDivCount {s n : ℕ} {lam : Nat.Partition n} :
    remSeq s lam = [] ↔ partDivCount s lam = lam.parts.card := by
  have h := partDivCount_add_length_remSeq s lam; rw [← List.length_eq_zero_iff]; omega

@[simp, grind =] theorem rowIdxSeq_eq_nil_iff {s n : ℕ} {lam : Nat.Partition n} :
    rowIdxSeq s lam = [] ↔ remSeq s lam = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, length_rowIdxSeq]

@[simp, grind =] theorem posSeq_eq_nil_iff {s n : ℕ} {lam : Nat.Partition n} :
    posSeq s lam = [] ↔ remSeq s lam = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, length_posSeq]

end Papers.arxiv_2407_16043
