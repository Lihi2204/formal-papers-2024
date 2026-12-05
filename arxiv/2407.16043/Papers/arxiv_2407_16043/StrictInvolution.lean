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

public import Papers.arxiv_2407_16043.RemainderDiagramBlowUp

/-!
# Yellow-Free Remainder-Diagram Conjugation and Strictly-Increasing Involution (`arXiv:2407.16043`)

Bijective $s$-conjugation involution on integer partitions with strictly increasing remainder
sequences (`rc.tex`).

## Main declarations

- `RemainderDiagram.transpose`, `RemainderDiagram.transposeEquiv`: diagonal reflection of a
  yellow-free remainder diagram (`D.yellow = ∅`), with full `@[simp, grind =]` API and
  `isCompatible_of_yellow_eq_empty_of_pairwise_lt` / `isCompatible_transpose_of_pairwise_lt`.
- `strictInvolution`: involution
  $\lambda \mapsto ([\nu^+_s(\lambda)]' \leftarrow_s \boldsymbol{\rho}_s(\lambda))$ on partitions
  with strictly increasing `remSeq s lam`, fixing `remSeq s`, swapping `partDivCount s` and
  `sCellCount s`, specializing to `constOneInvolution` on empty remainder sequences and
  `Nat.Partition.conjugate` at $s = 1$, bundled as `strictInvolutionEquiv`.
- `lam74Dual` and `strictInvolution_four_lam74`: benchmark verification sending
  $(17, 16, 14, 12, 8, 7) \vdash 74$ to $(24, 21, 16, 10, 3) \vdash 74$ at $s = 4$.

## Source correspondence

- `rc.tex:824`: `RemainderDiagram.transpose`, `RemainderDiagram.transposeEquiv`.
- `Construction \ref{strict}` (`rc.tex:831-838`): `strictInvolution`,
  `strictInvolution_involutive`, `remSeq_strictInvolution`, `partDivCount_strictInvolution`,
  `sCellCount_strictInvolution`, `strictInvolutionEquiv`.
- `\label{fig:5}`, `\label{fig:6}` (`rc.tex:740-805`): `lam74Dual`,
  `strictInvolution_four_lam74`, `remSeq_four_lam74Dual`, `partDivCount_four_lam74Dual`,
  `sCellCount_four_lam74Dual`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

open YoungDiagram hiding ofPartition transpose

namespace RemainderDiagram

/-! ### Transposition of yellow-free remainder diagrams -/

/-- Transpose of a remainder diagram without yellow cells (`D.yellow = ∅`): reflects
`D.interior` and `D.green` across the main diagonal while keeping `yellow = ∅`. -/
def transpose (D : RemainderDiagram) (_hy : D.yellow = ∅) : RemainderDiagram where
  interior := D.interior.transpose
  green := D.green.image Prod.swap
  yellow := ∅
  green_mem_addables := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
    rw [isAddable_transpose, Prod.swap_swap]
    exact D.green_mem_addables c' hc'
  yellow_notMem := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  yellow_snd_eq_rowLen := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  yellow_fst_pos := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  yellow_prev_coloured := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  green_yellow_disjoint := Finset.disjoint_empty_right _

@[simp, grind =]
theorem interior_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).interior = D.interior.transpose := by rfl

/-- The green cells of `D.transpose hy` are the coordinate swaps of `D.green`. -/
theorem green_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).green = D.green.image Prod.swap := by rfl

@[simp, grind =]
theorem yellow_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).yellow = ∅ := by rfl

@[simp, grind =]
theorem mem_green_transpose {D : RemainderDiagram} (hy : D.yellow = ∅) {c : ℕ × ℕ} :
    c ∈ (D.transpose hy).green ↔ c.swap ∈ D.green := by
  rw [green_transpose, Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by simpa using ha, fun h ↦ ⟨c.swap, h, Prod.swap_swap c⟩⟩

@[grind =]
theorem mem_coloured_transpose {D : RemainderDiagram} (hy : D.yellow = ∅) {c : ℕ × ℕ} :
    c ∈ (D.transpose hy).coloured ↔ c.swap ∈ D.green := by
  simp [mem_coloured, mem_green_transpose, yellow_transpose]

@[simp, grind =]
theorem green_card_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).green.card = D.green.card := by
  rw [green_transpose]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ Prod.swap_injective h

@[simp, grind =]
theorem coloured_card_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).coloured.card = D.coloured.card := by
  rw [coloured_card, coloured_card, yellow_transpose, hy, Finset.card_empty, add_zero, add_zero,
    green_card_transpose]

@[simp, grind =]
theorem fullDiagram_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).fullDiagram = D.fullDiagram.transpose := by
  ext c
  rw [mem_cells, mem_cells, mem_fullDiagram, mem_transpose, mem_fullDiagram, interior_transpose,
    mem_transpose, mem_green_transpose, yellow_transpose, hy]
  simp

@[simp, grind =]
theorem rStat_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).rStat = D.cStat := by
  rw [rStat_def, cStat_def, fullDiagram_transpose, YoungDiagram.colLen_transpose,
    green_card_transpose, yellow_transpose, Finset.card_empty, Nat.sub_zero]

@[simp, grind =]
theorem cStat_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).cStat = D.rStat := by
  rw [cStat_def, rStat_def, fullDiagram_transpose, YoungDiagram.rowLen_transpose,
    green_card_transpose, hy, Finset.card_empty, Nat.sub_zero]

@[simp, grind =]
theorem transpose_transpose (D : RemainderDiagram) (hy : D.yellow = ∅) :
    (D.transpose hy).transpose (yellow_transpose D hy) = D := by
  apply RemainderDiagram.ext
  · rw [interior_transpose, interior_transpose, YoungDiagram.transpose_transpose]
  · ext c; rw [mem_green_transpose, mem_green_transpose, Prod.swap_swap]
  · rw [yellow_transpose, hy]

/-- Diagonal reflection as an involution equivalence on remainder diagrams without yellow cells. -/
def transposeEquiv :
    {D : RemainderDiagram // D.yellow = ∅} ≃ {D : RemainderDiagram // D.yellow = ∅} where
  toFun D := ⟨D.1.transpose D.2, yellow_transpose D.1 D.2⟩
  invFun D := ⟨D.1.transpose D.2, yellow_transpose D.1 D.2⟩
  left_inv D := Subtype.ext (transpose_transpose D.1 D.2)
  right_inv D := Subtype.ext (transpose_transpose D.1 D.2)

@[simp, grind =]
theorem transposeEquiv_apply (D : {D : RemainderDiagram // D.yellow = ∅}) :
    (transposeEquiv D).1 = D.1.transpose D.2 := by rfl

@[simp, grind =]
theorem transposeEquiv_symm_eq : transposeEquiv.symm = transposeEquiv := by rfl

@[simp, grind =]
theorem transposeEquiv_involutive (D : {D : RemainderDiagram // D.yellow = ∅}) :
    transposeEquiv (transposeEquiv D) = D := Subtype.ext (transpose_transpose D.1 D.2)

/-- A yellow-free remainder diagram `D` with `D.coloured.card = rem.length` is automatically
compatible with any strictly increasing remainder sequence `rem`. -/
theorem isCompatible_of_yellow_eq_empty_of_pairwise_lt {D : RemainderDiagram}
    (hy : D.yellow = ∅) {rem : List ℕ} (hcard : D.coloured.card = rem.length)
    (hinc : rem.Pairwise (· < ·)) : D.IsCompatible rem := by
  rw [isCompatible_def]
  refine ⟨hcard, fun k hk ↦ ?_⟩
  dsimp only
  refine ⟨fun hmem ↦ absurd hmem (by rw [hy]; exact Finset.notMem_empty _), ?_⟩
  rintro ⟨hk_pos, hge, _⟩
  have hk_rem : k < rem.length := by rwa [← hcard, ← D.length_colouredRowsList]
  have hk1_rem : k - 1 < rem.length := by omega
  have hlt := List.pairwise_iff_getElem.mp hinc (k - 1) k hk1_rem hk_rem (by omega)
  rw [List.getD_eq_getElem _ _ hk1_rem, List.getD_eq_getElem _ _ hk_rem] at hge
  omega

/-- Transposing a yellow-free remainder diagram preserves compatibility with any strictly
increasing remainder sequence `rem` of length `D.coloured.card`. -/
theorem isCompatible_transpose_of_pairwise_lt {D : RemainderDiagram}
    (hy : D.yellow = ∅) {rem : List ℕ} (hcard : D.coloured.card = rem.length)
    (hinc : rem.Pairwise (· < ·)) : (D.transpose hy).IsCompatible rem :=
  isCompatible_of_yellow_eq_empty_of_pairwise_lt (yellow_transpose D hy)
    ((coloured_card_transpose D hy).trans hcard) hinc

end RemainderDiagram

/-! ### Involution for strictly increasing remainder sequences -/

private lemma ofPartition_equivCast (s : ℕ) {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    RemainderDiagram.ofPartition s (Equiv.cast (congrArg Nat.Partition h) μ) =
      RemainderDiagram.ofPartition s μ := by
  subst h; rfl

private lemma youngOfPartition_equivCast {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) μ) =
      YoungDiagram.ofPartition μ := by
  subst h; rfl

private lemma remSeq_equivCast (s : ℕ) {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    remSeq s (Equiv.cast (congrArg Nat.Partition h) μ) = remSeq s μ := by
  subst h; rfl

private lemma transpose_congr {A B : RemainderDiagram}
    (hA : A.yellow = ∅) (hB : B.yellow = ∅) (h : A = B) :
    A.transpose hA = B.transpose hB := by
  subst h; rfl

/-- Size invariant `s * |([ν⁺_s(λ)]').interior| + |rem_s(λ)| = n` for `strictInvolution`. -/
theorem mul_interior_card_transpose_ofPartition_add_sum_remSeq {s n : ℕ}
    (lam : Nat.Partition n) (hy : (RemainderDiagram.ofPartition s lam).yellow = ∅) :
    s * ((RemainderDiagram.ofPartition s lam).transpose hy).interior.card +
      (remSeq s lam).sum = n := by
  rw [RemainderDiagram.interior_transpose,
    RemainderDiagram.interior_ofPartition, YoungDiagram.card_transpose,
    ← sReduceSize_def, mul_sReduceSize_add_sum_remSeq]

/-- Strictly-increasing remainder sequence involution: for `0 < s` and a partition `lam` with
strictly increasing `remSeq s lam`, maps
$\lambda \mapsto ([\nu^+_s(\lambda)]' \leftarrow_s \boldsymbol{\rho}_s(\lambda))$. -/
def strictInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) : Nat.Partition n :=
  Equiv.cast
    (congrArg Nat.Partition (mul_interior_card_transpose_ofPartition_add_sum_remSeq lam
      (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1))
    (RemainderDiagram.blowUpInsert hs
      ((RemainderDiagram.ofPartition s lam).transpose
        (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1)
      (remSeq s lam)
      ((RemainderDiagram.coloured_card_transpose _ _).trans
        (RemainderDiagram.coloured_card_ofPartition s lam)).symm
      (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
      (RemainderDiagram.isRowCompatible_of_yellow_eq_empty
        (RemainderDiagram.yellow_transpose _ _) (remSeq s lam)))

/-- Definitional formula for `strictInvolution`. -/
theorem strictInvolution_def {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    strictInvolution hs lam hinc =
      Equiv.cast
        (congrArg Nat.Partition (mul_interior_card_transpose_ofPartition_add_sum_remSeq lam
          (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1))
        (RemainderDiagram.blowUpInsert hs
          ((RemainderDiagram.ofPartition s lam).transpose
            (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1)
          (remSeq s lam)
          ((RemainderDiagram.coloured_card_transpose _ _).trans
            (RemainderDiagram.coloured_card_ofPartition s lam)).symm
          (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
          (RemainderDiagram.isRowCompatible_of_yellow_eq_empty
            (RemainderDiagram.yellow_transpose _ _) (remSeq s lam))) := by rfl

/-- The remainder diagram of `strictInvolution hs lam hinc` is the transpose of
`ofPartition s lam`. -/
theorem ofPartition_strictInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    RemainderDiagram.ofPartition s (strictInvolution hs lam hinc) =
      (RemainderDiagram.ofPartition s lam).transpose
        (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1 := by
  have hy := (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1
  have hcompat :
      ((RemainderDiagram.ofPartition s lam).transpose hy).IsCompatible (remSeq s lam) :=
    RemainderDiagram.isCompatible_transpose_of_pairwise_lt hy
      (RemainderDiagram.coloured_card_ofPartition s lam) hinc
  rw [strictInvolution_def,
    ofPartition_equivCast s (mul_interior_card_transpose_ofPartition_add_sum_remSeq lam hy)]
  exact RemainderDiagram.ofPartition_blowUpInsert hs _ (remSeq s lam)
    (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr) hcompat

@[simp, grind =]
theorem remSeq_strictInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    remSeq s (strictInvolution hs lam hinc) = remSeq s lam := by
  rw [strictInvolution_def,
    remSeq_equivCast s (mul_interior_card_transpose_ofPartition_add_sum_remSeq lam _),
    RemainderDiagram.remSeq_blowUpInsert]

/-- `strictInvolution` is an involution. -/
@[simp, grind =]
theorem strictInvolution_involutive {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    strictInvolution hs (strictInvolution hs lam hinc)
      (remSeq_strictInvolution hs lam hinc ▸ hinc) = lam := by
  have hrem1 : remSeq s (strictInvolution hs lam hinc) = remSeq s lam :=
    remSeq_strictInvolution hs lam hinc
  have hinc' : (remSeq s (strictInvolution hs lam hinc)).Pairwise (· < ·) := hrem1 ▸ hinc
  have hrem2 : remSeq s (strictInvolution hs (strictInvolution hs lam hinc) hinc') =
      remSeq s lam := (remSeq_strictInvolution hs _ hinc').trans hrem1
  have h1 := ofPartition_strictInvolution hs lam hinc
  have h2 := ofPartition_strictInvolution hs (strictInvolution hs lam hinc) hinc'
  have hof : RemainderDiagram.ofPartition s
      (strictInvolution hs (strictInvolution hs lam hinc) hinc') =
      RemainderDiagram.ofPartition s lam := by
    rw [h2, transpose_congr _ (RemainderDiagram.yellow_transpose _ _) h1,
      RemainderDiagram.transpose_transpose]
  let e := RemainderDiagram.compatibleRemainderDiagramEquiv (n := n) hs (remSeq s lam)
    (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
  have heq : (⟨strictInvolution hs (strictInvolution hs lam hinc) hinc', hrem2⟩ :
      {μ : Nat.Partition n // remSeq s μ = remSeq s lam}) = ⟨lam, rfl⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [RemainderDiagram.compatibleRemainderDiagramEquiv_apply,
      RemainderDiagram.compatibleRemainderDiagramEquiv_apply]
    exact hof
  exact congrArg Subtype.val heq

/-- `strictInvolution` sends $c_s$ to $r_s$. -/
@[simp, grind =]
theorem partDivCount_strictInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    partDivCount s (strictInvolution hs lam hinc) = sCellCount s lam := by
  rw [← RemainderDiagram.rStat_ofPartition, ofPartition_strictInvolution,
    RemainderDiagram.rStat_transpose, RemainderDiagram.cStat_ofPartition]

/-- `strictInvolution` sends $r_s$ to $c_s$. -/
@[simp, grind =]
theorem sCellCount_strictInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    sCellCount s (strictInvolution hs lam hinc) = partDivCount s lam := by
  rw [← RemainderDiagram.cStat_ofPartition, ofPartition_strictInvolution,
    RemainderDiagram.cStat_transpose, RemainderDiagram.rStat_ofPartition]

/-- When `remSeq s lam = []`, `strictInvolution` agrees with `constOneInvolution`. -/
theorem strictInvolution_eq_constOneInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hrem : remSeq s lam = []) :
    strictInvolution hs lam (by simp [hrem]) = constOneInvolution s lam hrem := by
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_constOneInvolution]
  apply YoungDiagram.rowLen_injective
  ext i
  rw [strictInvolution_def,
    youngOfPartition_equivCast (mul_interior_card_transpose_ofPartition_add_sum_remSeq lam _),
    RemainderDiagram.ofPartition_blowUpInsert_eq_blowUpInsertYD,
    RemainderDiagram.rowLen_blowUpInsertYD,
    RemainderDiagram.interior_transpose,
    RemainderDiagram.interior_ofPartition, rowLen_sBlowUpYD]
  have hcol : ((RemainderDiagram.ofPartition s lam).transpose
      (RemainderDiagram.outer_of_strictMono_remSeq lam
        (by simp [hrem])).1).coloured.card = 0 := by
    rw [RemainderDiagram.coloured_card_transpose,
      RemainderDiagram.coloured_card_ofPartition, hrem, List.length_nil]
  have hnot : i ∉ ((RemainderDiagram.ofPartition s lam).transpose
      (RemainderDiagram.outer_of_strictMono_remSeq lam
        (by simp [hrem])).1).colouredRows := by
    intro hi
    have hpos :
        0 < ((RemainderDiagram.ofPartition s lam).transpose _).colouredRows.card :=
      Finset.card_pos.mpr ⟨i, hi⟩
    rw [RemainderDiagram.colouredRows_card] at hpos
    omega
  rw [RemainderDiagram.rowRem_of_notMem _ hnot, add_zero]

/-- At `s = 1`, `strictInvolution` reduces to ordinary partition conjugation. -/
theorem strictInvolution_one {n : ℕ} (lam : Nat.Partition n) :
    strictInvolution Nat.one_pos lam (by simp) = lam.conjugate :=
  (strictInvolution_eq_constOneInvolution Nat.one_pos lam (remSeq_one lam)).trans
    (constOneInvolution_one lam)

/-- Bundled involution equivalence on partitions of `n` with strictly increasing remainder sequence
modulo `s`. -/
def strictInvolutionEquiv {s n : ℕ} (hs : 0 < s) :
    {lam : Nat.Partition n // (remSeq s lam).Pairwise (· < ·)} ≃
      {lam : Nat.Partition n // (remSeq s lam).Pairwise (· < ·)} where
  toFun lam := ⟨strictInvolution hs lam.1 lam.2, remSeq_strictInvolution hs lam.1 lam.2 ▸ lam.2⟩
  invFun lam := ⟨strictInvolution hs lam.1 lam.2, remSeq_strictInvolution hs lam.1 lam.2 ▸ lam.2⟩
  left_inv lam := Subtype.ext (strictInvolution_involutive hs lam.1 lam.2)
  right_inv lam := Subtype.ext (strictInvolution_involutive hs lam.1 lam.2)

@[simp, grind =]
theorem strictInvolutionEquiv_apply {s n : ℕ} (hs : 0 < s)
    (lam : {lam : Nat.Partition n // (remSeq s lam).Pairwise (· < ·)}) :
    (strictInvolutionEquiv hs lam).1 = strictInvolution hs lam.1 lam.2 := by rfl

@[simp, grind =]
theorem strictInvolutionEquiv_symm_eq {s n : ℕ} (hs : 0 < s) :
    (strictInvolutionEquiv (n := n) hs).symm = strictInvolutionEquiv hs := by rfl

/-! ### Benchmark Verification -/

private lemma sort_ge_coe_list_eq {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

/-- Dual benchmark partition $(24, 21, 16, 10, 3) \vdash 74$ obtained by applying `strictInvolution`
at $s = 4$ to $(17, 16, 14, 12, 8, 7) \vdash 74$. -/
@[expose] def lam74Dual : Nat.Partition 74 :=
  Nat.Partition.ofSums 74 {24, 21, 16, 10, 3} (by decide)

/-- Definitional formula for `lam74Dual`. -/
theorem lam74Dual_def : lam74Dual = Nat.Partition.ofSums 74 {24, 21, 16, 10, 3} (by decide) := rfl

@[simp, grind =]
theorem lam74Dual_parts : lam74Dual.parts = {24, 21, 16, 10, 3} := by
  rw [lam74Dual_def]; simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]

@[simp, grind =]
theorem partsList_lam74Dual : partsList lam74Dual = [24, 21, 16, 10, 3] := by
  rw [partsList_def, lam74Dual_parts]
  exact sort_ge_coe_list_eq (by decide : [24, 21, 16, 10, 3].Pairwise (· ≥ ·)).sortedGE

private lemma colLen_eq_of_rowLen (D : YoungDiagram) {i c : ℕ}
    (h1 : ∀ r < c, i < D.rowLen r) (h2 : ¬ i < D.rowLen c) : D.colLen i = c := by
  apply le_antisymm
  · rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; exact h2
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact Nat.zero_le _
    · have hmem : c - 1 < D.colLen i := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (h1 (c - 1) (by omega)))
      omega

private lemma colLen_sReduceYD_four_lam74 (i : ℕ) :
    (sReduceYD 4 lam74).colLen i = ([6, 5, 4, 2] : List ℕ).getD i 0 := by
  have hrow : ∀ r, (sReduceYD 4 lam74).rowLen r = ([4, 4, 3, 3, 2, 1] : List ℕ).getD r 0 := by
    intro r
    rw [rowLen_sReduceYD, rowLen_ofPartition_eq_getD_partsList, partsList_lam74]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ 6 ≤ r) with
      rfl | rfl | rfl | rfl | rfl | rfl | hr
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · rw [List.getD_eq_default [17, 16, 14, 12, 8, 7] 0 (by simp; omega),
        List.getD_eq_default [4, 4, 3, 3, 2, 1] 0 (by simp; omega), Nat.zero_div]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi
  · exact colLen_eq_of_rowLen _
      (fun r hr ↦ by
        rw [hrow]; revert r hr
        exact (by decide : ∀ r < 6, 0 < ([4, 4, 3, 3, 2, 1] : List ℕ).getD r 0))
      (by rw [hrow]; decide)
  · exact colLen_eq_of_rowLen _
      (fun r hr ↦ by
        rw [hrow]; revert r hr
        exact (by decide : ∀ r < 5, 1 < ([4, 4, 3, 3, 2, 1] : List ℕ).getD r 0))
      (by rw [hrow]; decide)
  · exact colLen_eq_of_rowLen _
      (fun r hr ↦ by
        rw [hrow]; revert r hr
        exact (by decide : ∀ r < 4, 2 < ([4, 4, 3, 3, 2, 1] : List ℕ).getD r 0))
      (by rw [hrow]; decide)
  · exact colLen_eq_of_rowLen _
      (fun r hr ↦ by
        rw [hrow]; revert r hr
        exact (by decide : ∀ r < 2, 3 < ([4, 4, 3, 3, 2, 1] : List ℕ).getD r 0))
      (by rw [hrow]; decide)
  · rw [List.getD_eq_default [6, 5, 4, 2] 0 (by simp; omega)]
    exact colLen_eq_of_rowLen _ (fun r hr ↦ by omega) (by rw [hrow]; simp; omega)

/-- Explicit evaluation of `strictInvolution` on `(17, 16, 14, 12, 8, 7) ⊢ 74` at `s = 4`. -/
theorem strictInvolution_four_lam74 :
    strictInvolution (by decide : 0 < 4) lam74 (by rw [remSeq_four_lam74]; decide) = lam74Dual := by
  apply YoungDiagram.ofPartition_injective
  apply YoungDiagram.rowLen_injective
  ext i
  let hy := (RemainderDiagram.outer_of_strictMono_remSeq lam74
    (by rw [remSeq_four_lam74]; decide)).1
  let D := (RemainderDiagram.ofPartition 4 lam74).transpose hy
  have hcol : D.colouredRows = {1, 3, 4} := by
    rw [RemainderDiagram.colouredRows_def,
      RemainderDiagram.coloured_def,
      RemainderDiagram.yellow_transpose, Finset.union_empty,
      RemainderDiagram.green_transpose,
      RemainderDiagram.green_ofPartition_four_lam74]
    decide
  have hcolList : D.colouredRowsList = [1, 3, 4] := by
    rw [RemainderDiagram.colouredRowsList_def, hcol]
    exact (List.toFinset_sort (· ≤ ·) (by decide : [1, 3, 4].Pairwise (· ≠ ·))).mpr (by decide)
  rw [strictInvolution_def,
    youngOfPartition_equivCast (mul_interior_card_transpose_ofPartition_add_sum_remSeq lam74 _),
    RemainderDiagram.ofPartition_blowUpInsert_eq_blowUpInsertYD,
    RemainderDiagram.rowLen_blowUpInsertYD,
    RemainderDiagram.interior_transpose,
    RemainderDiagram.interior_ofPartition, YoungDiagram.rowLen_transpose,
    colLen_sReduceYD_four_lam74, RemainderDiagram.rowRem_def, hcol, hcolList,
    remSeq_four_lam74, rowLen_ofPartition_eq_getD_partsList, partsList_lam74Dual]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
    rfl | rfl | rfl | rfl | rfl | hi
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [List.getD_eq_default [6, 5, 4, 2] 0 (by simp; omega),
      List.getD_eq_default [24, 21, 16, 10, 3] 0 (by simp; omega)]
    have hnot : i ∉ ({1, 3, 4} : Finset ℕ) := by simp; omega
    simp [hnot]

/-- Verification of `remSeq 4 lam74Dual = [1, 2, 3]`. -/
theorem remSeq_four_lam74Dual : remSeq 4 lam74Dual = [1, 2, 3] := by
  rw [← strictInvolution_four_lam74, remSeq_strictInvolution, remSeq_four_lam74]

/-- Verification of `partDivCount 4 lam74Dual = 2`. -/
theorem partDivCount_four_lam74Dual : partDivCount 4 lam74Dual = 2 := by
  rw [← strictInvolution_four_lam74, partDivCount_strictInvolution,
    ← RemainderDiagram.cStat_ofPartition, RemainderDiagram.cStat_ofPartition_four_lam74]

/-- Verification of `sCellCount 4 lam74Dual = 3`. -/
theorem sCellCount_four_lam74Dual : sCellCount 4 lam74Dual = 3 := by
  rw [← strictInvolution_four_lam74, sCellCount_strictInvolution,
    ← RemainderDiagram.rStat_ofPartition, RemainderDiagram.rStat_ofPartition_four_lam74]

end Papers.arxiv_2407_16043
