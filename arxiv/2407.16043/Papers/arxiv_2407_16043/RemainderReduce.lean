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

public import Papers.arxiv_2407_16043.QBinomialIdentity
public import Papers.arxiv_2407_16043.RemainderDiagramBlowUp

/-!
# Reduction of Compatible Remainder Diagrams to Yellow-Free Diagrams (`arXiv:2407.16043`)

Constructs the step-by-step combinatorial bijection between extended remainder diagrams compatible
with a remainder sequence $\boldsymbol{\rho}$ and yellow-free remainder diagrams of the same
coloured-cell count, preserving $r(\nu^+)$ and $c(\nu^+)$ while increasing the interior size by
$\mathrm{wmaj}(\boldsymbol{\rho})$ (`rc.tex`).

## Main declarations

- `RemainderDiagram.IsPartiallyReduced`: intermediate compatibility invariant after processing the
  first `k` adjacent pairs of `rem`.
- `RemainderDiagram.shiftRows3A`, `RemainderDiagram.shiftRows3B`,
  `RemainderDiagram.unshiftRows3A`, `RemainderDiagram.unshiftRows3B`: coloured-row index list
  updates for a single weak-descent step and its inverse.
- `RemainderDiagram.reduceStep`, `RemainderDiagram.unreduceStep`,
  `RemainderDiagram.reduceStepEquiv`: single weak-descent reduction step and its explicit inverse,
  preserving `rStat` and `cStat` and shifting `interior.card` by `j + 1` on weak descents.
- `RemainderDiagram.reduceDiagramEquiv`: full reduction equivalence between
  `{D // D.IsCompatible rem}` and `{D' // D'.yellow = ∅ ∧ D'.coloured.card = rem.length}`.
- `RemainderDiagram.reducePartitionEquiv`, `RemainderDiagram.reducePartitionSigmaEquiv`:
  partition-level bijections combining blow-up insertion with diagram reduction.

## Source correspondence

- `Construction \ref{reduce}` (`rc.tex:1134-1178`, `\label{fig:9}`, `\label{fig:20}`):
  `RemainderDiagram.IsPartiallyReduced`, `RemainderDiagram.reduceStep`,
  `RemainderDiagram.unreduceStep`, `RemainderDiagram.reduceStepEquiv`.
- `Lemma \ref{lem:constr3}` (`rc.tex:1248-1271`):
  `RemainderDiagram.reduceDiagramEquiv`, `RemainderDiagram.rStat_reduceDiagramEquiv`,
  `RemainderDiagram.cStat_reduceDiagramEquiv`, `RemainderDiagram.card_interior_reduceDiagramEquiv`,
  `RemainderDiagram.reducePartitionEquiv`, `RemainderDiagram.reducePartitionSigmaEquiv`.
-/

public section

namespace Papers.arxiv_2407_16043

open YoungDiagram hiding ofPartition transpose

namespace RemainderDiagram

/-! ### Simultaneous Row Lengthening and Shortening on `YoungDiagram` -/

private lemma sort_le_toFinset_eq {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  (List.toFinset_sort (· ≤ ·) (hl.imp fun h ↦ h.ne)).mpr (hl.imp fun h ↦ h.le)

private def addRows (ν : YoungDiagram) (R : Finset ℕ)
    (hR : ∀ r ∈ R, ν.IsAddable (r, ν.rowLen r)) : YoungDiagram where
  cells := ν.cells ∪ R.image (fun r ↦ (r, ν.rowLen r))
  isLowerSet := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_union, mem_cells, Finset.mem_image] at ha ⊢
    rcases ha with ha | ⟨r, hr, rfl⟩
    · exact .inl (ν.isLowerSet hba ha)
    · exact (eq_or_lt_of_le hba).elim (fun h ↦ h ▸ .inr ⟨r, hr, rfl⟩)
        fun hlt ↦ .inl ((hR r hr).mem_of_lt hlt)

private lemma mem_addRows {ν : YoungDiagram} {R : Finset ℕ}
    {hR : ∀ r ∈ R, ν.IsAddable (r, ν.rowLen r)} {c : ℕ × ℕ} :
    c ∈ addRows ν R hR ↔ c ∈ ν ∨ (c.1 ∈ R ∧ c.2 = ν.rowLen c.1) := by
  rw [← mem_cells]; change c ∈ ν.cells ∪ R.image (fun r ↦ (r, ν.rowLen r)) ↔ _
  rw [Finset.mem_union, mem_cells, Finset.mem_image]
  exact ⟨fun h ↦ h.elim .inl fun ⟨r, hr, hcr⟩ ↦ hcr ▸ .inr ⟨hr, rfl⟩,
    fun h ↦ h.elim .inl fun ⟨hr, hs⟩ ↦ .inr ⟨c.1, hr, Prod.ext rfl hs.symm⟩⟩

private lemma rowLen_addRows (ν : YoungDiagram) (R : Finset ℕ)
    (hR : ∀ r ∈ R, ν.IsAddable (r, ν.rowLen r)) (i : ℕ) :
    (addRows ν R hR).rowLen i = ν.rowLen i + if i ∈ R then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_addRows, mem_iff_lt_rowLen]; dsimp only
  split_ifs with hi <;> simp only [hi, true_and, false_and, or_false] <;> omega

private lemma card_addRows (ν : YoungDiagram) (R : Finset ℕ)
    (hR : ∀ r ∈ R, ν.IsAddable (r, ν.rowLen r)) :
    (addRows ν R hR).card = ν.card + R.card := by
  have hdisj : Disjoint ν.cells (R.image fun r ↦ (r, ν.rowLen r)) :=
    Finset.disjoint_left.mpr fun c hc himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨r, hr, rfl⟩
      exact (hR r hr).notMem ((mem_cells _).mp hc)
  change (ν.cells ∪ R.image (fun r ↦ (r, ν.rowLen r))).card = ν.cells.card + R.card
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ congrArg Prod.fst h]

private def subRows (μ : YoungDiagram) (R : Finset ℕ)
    (hR : ∀ r ∈ R, μ.rowLen (r + 1) < μ.rowLen r) : YoungDiagram where
  cells := μ.cells \ R.image (fun r ↦ (r, μ.rowLen r - 1))
  isLowerSet := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_cells, Finset.mem_image] at ha ⊢
    refine ⟨μ.isLowerSet hba ha.1, ?_⟩
    rintro ⟨r, hr, rfl⟩
    have ha_lt : a.2 < μ.rowLen a.1 := mem_iff_lt_rowLen.mp ha.1
    rcases eq_or_lt_of_le hba.1 with hreq | hrlt
    · have hne : a.2 ≠ μ.rowLen r - 1 := fun hs ↦ ha.2 ⟨r, hr, Prod.ext hreq hs.symm⟩
      have hreq' : μ.rowLen r = μ.rowLen a.1 := congrArg μ.rowLen hreq
      have := hba.2; omega
    · have := μ.rowLen_anti (r + 1) a.1 hrlt; have := hR r hr; have := hba.2; omega

private lemma mem_subRows {μ : YoungDiagram} {R : Finset ℕ}
    {hR : ∀ r ∈ R, μ.rowLen (r + 1) < μ.rowLen r} {c : ℕ × ℕ} :
    c ∈ subRows μ R hR ↔ c ∈ μ ∧ ¬ (c.1 ∈ R ∧ c.2 = μ.rowLen c.1 - 1) := by
  rw [← mem_cells]; change c ∈ μ.cells \ R.image (fun r ↦ (r, μ.rowLen r - 1)) ↔ _
  rw [Finset.mem_sdiff, mem_cells, Finset.mem_image]
  exact ⟨fun ⟨hc, hn⟩ ↦ ⟨hc, fun ⟨hr, hs⟩ ↦ hn ⟨c.1, hr, Prod.ext rfl hs.symm⟩⟩,
    fun ⟨hc, hn⟩ ↦ ⟨hc, fun ⟨r, hr, hcr⟩ ↦ hn (hcr ▸ ⟨hr, rfl⟩)⟩⟩

private lemma rowLen_subRows (μ : YoungDiagram) (R : Finset ℕ)
    (hR : ∀ r ∈ R, μ.rowLen (r + 1) < μ.rowLen r) (i : ℕ) :
    (subRows μ R hR).rowLen i = μ.rowLen i - if i ∈ R then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_subRows, mem_iff_lt_rowLen]; dsimp only
  split_ifs with hi
  · have := hR i hi; simp only [hi, true_and]; omega
  · simp only [hi, false_and, not_false_eq_true, and_true, Nat.sub_zero]

/-! ### Partial Reduction Compatibility Invariant -/

/-- Partial reduction compatibility after processing the first `k` adjacent pairs of `rem`:
`D` has `rem.length` coloured cells, all coloured cells at indices `≤ k` are green, and coloured
cells at indices `> k` satisfy the yellow compatibility condition for `rem`. -/
@[expose] def IsPartiallyReduced (D : RemainderDiagram) (rem : List ℕ) (k : ℕ) : Prop :=
  D.coloured.card = rem.length ∧
    ∀ i (hi : i < D.colouredRowsList.length),
      (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) ∈ D.yellow ↔
        k < i ∧ rem.getD (i - 1) 0 ≥ rem.getD i 0 ∧
          D.colouredRowsList.getD (i - 1) 0 + 1 = D.colouredRowsList[i]

/-- Explicit unfolding of `RemainderDiagram.IsPartiallyReduced`. -/
theorem isPartiallyReduced_def (D : RemainderDiagram) (rem : List ℕ) (k : ℕ) :
    D.IsPartiallyReduced rem k ↔
      D.coloured.card = rem.length ∧
        ∀ i (hi : i < D.colouredRowsList.length),
          (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) ∈ D.yellow ↔
            k < i ∧ rem.getD (i - 1) 0 ≥ rem.getD i 0 ∧
              D.colouredRowsList.getD (i - 1) 0 + 1 = D.colouredRowsList[i] := Iff.rfl

/-- `IsPartiallyReduced` preserves `D.coloured.card = rem.length`. -/
theorem IsPartiallyReduced.card_eq {D : RemainderDiagram} {rem : List ℕ} {k : ℕ}
    (h : D.IsPartiallyReduced rem k) : D.coloured.card = rem.length := h.1

/-- Under `D.IsPartiallyReduced rem k`, every coloured cell at index `i ≤ k` is green. -/
theorem IsPartiallyReduced.mem_green_of_le {D : RemainderDiagram} {rem : List ℕ} {k i : ℕ}
    (h : D.IsPartiallyReduced rem k) (hi : i < D.colouredRowsList.length) (hik : i ≤ k) :
    (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) ∈ D.green := by
  have hcol : (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) ∈ D.coloured :=
    mem_colouredRows.mp (mem_colouredRowsList.mp (List.getElem_mem hi))
  exact (mem_coloured.mp hcol).resolve_right (by rw [h.2 i hi]; omega)

/-- At `k = 0`, `IsPartiallyReduced` coincides with `IsCompatible`. -/
@[simp, grind =] theorem isPartiallyReduced_zero_iff (D : RemainderDiagram) (rem : List ℕ) :
    D.IsPartiallyReduced rem 0 ↔ D.IsCompatible rem := Iff.rfl

/-- Once `rem.length - 1 ≤ k`, `IsPartiallyReduced` holds iff `D` is yellow-free and has
`rem.length` coloured cells. -/
theorem isPartiallyReduced_of_ge_iff (D : RemainderDiagram) (rem : List ℕ) {k : ℕ}
    (hk : rem.length - 1 ≤ k) :
    D.IsPartiallyReduced rem k ↔ D.yellow = ∅ ∧ D.coloured.card = rem.length := by
  rw [isPartiallyReduced_def]
  refine ⟨fun ⟨hcard, hyiff⟩ ↦ ⟨Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_, hcard⟩,
    fun ⟨hy, hcard⟩ ↦ ⟨hcard, fun i hi ↦ ?_⟩⟩
  · have hcr : c.1 ∈ D.colouredRows := mem_colouredRows.mpr (by
      rw [← D.yellow_snd_eq_rowLen c hc]; exact mem_coloured.mpr (.inr hc))
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hcr)
    have hsnd : c = (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) :=
      Prod.ext hget.symm ((D.yellow_snd_eq_rowLen c hc).trans (by rw [hget]))
    have := ((hyiff i hi).mp (hsnd ▸ hc)).1; have := D.length_colouredRowsList.trans hcard; omega
  · have := D.length_colouredRowsList.trans hcard
    rw [hy]; simp only [Finset.notMem_empty, false_iff]; omega

/-- At `k = rem.length - 1`, `IsPartiallyReduced` characterizes yellow-free diagrams of
coloured-cell count `rem.length`. -/
@[simp, grind =] theorem isPartiallyReduced_length_sub_one_iff (D : RemainderDiagram)
    (rem : List ℕ) :
    D.IsPartiallyReduced rem (rem.length - 1) ↔ D.yellow = ∅ ∧ D.coloured.card = rem.length :=
  isPartiallyReduced_of_ge_iff D rem le_rfl

/-- At a strict ascent `rem[j] < rem[j + 1]`, `IsPartiallyReduced` is unchanged from `j` to
`j + 1`. -/
theorem isPartiallyReduced_succ_of_lt (D : RemainderDiagram) (rem : List ℕ) {j : ℕ}
    (hasc : ¬ (rem.getD j 0 ≥ rem.getD (j + 1) 0)) :
    D.IsPartiallyReduced rem j ↔ D.IsPartiallyReduced rem (j + 1) := by
  rw [isPartiallyReduced_def, isPartiallyReduced_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ iff_congr Iff.rfl ?_
  rcases eq_or_ne i (j + 1) with rfl | hne
  · simp only [Nat.add_sub_cancel, hasc, false_and, and_false]
  · exact and_congr_left fun _ ↦ by omega

/-- Uniqueness of partially reduced diagrams with the same interior and coloured rows. -/
theorem eq_of_isPartiallyReduced {D₁ D₂ : RemainderDiagram} {rem : List ℕ} {k : ℕ}
    (h₁ : D₁.IsPartiallyReduced rem k) (h₂ : D₂.IsPartiallyReduced rem k)
    (hint : D₁.interior = D₂.interior) (hrows : D₁.colouredRows = D₂.colouredRows) :
    D₁ = D₂ := by
  have hcol : D₁.coloured = D₂.coloured := by
    ext ⟨r, j⟩
    have hmem : ∀ D : RemainderDiagram,
        (r, j) ∈ D.coloured ↔ r ∈ D.colouredRows ∧ j = D.interior.rowLen r := fun D ↦
      ⟨fun h ↦ ⟨mem_colouredRows.mpr (by rwa [← snd_eq_rowLen_of_mem_coloured h]),
        snd_eq_rowLen_of_mem_coloured h⟩, fun ⟨hr, hj⟩ ↦ hj ▸ mem_colouredRows.mp hr⟩
    rw [hmem D₁, hmem D₂, hrows, hint]
  have hy_sub : ∀ {A B : RemainderDiagram}, A.IsPartiallyReduced rem k →
      B.IsPartiallyReduced rem k → A.interior = B.interior →
      A.colouredRows = B.colouredRows → A.yellow ⊆ B.yellow := by
    intro A B hA hB hAB_int hAB_rows ⟨r, j⟩ hmem
    have hAB_list : A.colouredRowsList = B.colouredRowsList := by
      rw [colouredRowsList_def, colouredRowsList_def, hAB_rows]
    have hcr : r ∈ A.colouredRows := mem_colouredRows.mpr (by
      rw [← A.yellow_snd_eq_rowLen _ hmem]; exact mem_coloured.mpr (.inr hmem))
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hcr)
    have hj : j = A.interior.rowLen r := A.yellow_snd_eq_rowLen _ hmem
    have hiffA := hA.2 i hi; rw [hget] at hiffA
    have hiffB := hB.2 i (hAB_list ▸ hi)
    simp only [← hAB_list] at hiffB; rw [hget, ← hAB_int] at hiffB
    exact hj ▸ hiffB.mpr (hiffA.mp (hj ▸ hmem))
  have hyel : D₁.yellow = D₂.yellow :=
    Finset.Subset.antisymm (hy_sub h₁ h₂ hint hrows) (hy_sub h₂ h₁ hint.symm hrows.symm)
  have hgr : D₁.green = D₂.green := by
    have hsub : ∀ D : RemainderDiagram, D.green = D.coloured \ D.yellow := fun D ↦ by
      rw [coloured_def, Finset.union_sdiff_cancel_right D.green_yellow_disjoint]
    rw [hsub D₁, hsub D₂, hcol, hyel]
  exact RemainderDiagram.ext hint hgr hyel

private lemma card_yellow_of_isPartiallyReduced {D : RemainderDiagram} {rem : List ℕ} {k : ℕ}
    (hD : D.IsPartiallyReduced rem k) :
    D.yellow.card = ((Finset.range rem.length).filter fun i ↦
      decide (k < i ∧ rem.getD (i - 1) 0 ≥ rem.getD i 0 ∧
        D.colouredRowsList.getD (i - 1) 0 + 1 = D.colouredRowsList.getD i 0)).card := by
  have hlen : D.colouredRowsList.length = rem.length := D.length_colouredRowsList.trans hD.1
  symm
  refine Finset.card_nbij
    (fun i ↦ (D.colouredRowsList.getD i 0, D.interior.rowLen (D.colouredRowsList.getD i 0)))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun c hc ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hi
    have hi' : i < D.colouredRowsList.length := hlen ▸ hi.1
    have hp := hi.2.2.2; rw [List.getD_eq_getElem _ _ hi'] at hp
    dsimp only; rw [List.getD_eq_getElem _ _ hi']
    exact (hD.2 i hi').mpr ⟨hi.2.1, hi.2.2.1, hp⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    have h1 : i₁ < D.colouredRowsList.length := hlen ▸ hi₁.1
    have h2 : i₂ < D.colouredRowsList.length := hlen ▸ hi₂.1
    have hfst := congrArg Prod.fst heq; dsimp only at hfst
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hfst
    exact D.colouredRowsList_pairwise_lt.nodup.getElem_inj_iff.mp hfst
  · have hcr : c.1 ∈ D.colouredRows := mem_colouredRows.mpr (by
      rw [← D.yellow_snd_eq_rowLen c hc]; exact mem_coloured.mpr (.inr hc))
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hcr)
    have hc_eq : c = (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) :=
      Prod.ext hget.symm ((D.yellow_snd_eq_rowLen c hc).trans (by rw [hget]))
    obtain ⟨hki, hrem, hprev⟩ := (hD.2 i hi).mp (hc_eq ▸ hc)
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ hi),
      decide_eq_true ⟨hki, hrem, by rwa [List.getD_eq_getElem _ _ hi]⟩⟩), ?_⟩
    dsimp only; rw [List.getD_eq_getElem _ _ hi]; exact hc_eq.symm

/-! ### Constructing Remainder Diagrams from Sorted Coloured-Row Lists -/

private def rowCell (μ : YoungDiagram) (L : List ℕ) (i : ℕ) : ℕ × ℕ :=
  (L.getD i 0, μ.rowLen (L.getD i 0))

private def isYellowAt (rem L : List ℕ) (k i : ℕ) : Bool :=
  decide (k < i ∧ rem.getD (i - 1) 0 ≥ rem.getD i 0 ∧ L.getD (i - 1) 0 + 1 = L.getD i 0)

private def mkFromRowList (μ : YoungDiagram) (rem L : List ℕ) (k : ℕ)
    (hL : L.Pairwise (· < ·)) (hlen : L.length = rem.length)
    (hgreen : ∀ i (hi : i < L.length), isYellowAt rem L k i = false →
      μ.IsAddable (L[i], μ.rowLen L[i])) : RemainderDiagram where
  interior := μ
  green := ((Finset.range L.length).filter fun i ↦ !isYellowAt rem L k i).image (rowCell μ L)
  yellow := ((Finset.range L.length).filter fun i ↦ isYellowAt rem L k i).image (rowCell μ L)
  green_mem_addables := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true'] at hi
    rw [rowCell, List.getD_eq_getElem _ _ hi.1]; exact hgreen i hi.1 hi.2
  yellow_notMem := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨_, _, rfl⟩
    rw [rowCell, mem_iff_lt_rowLen]; exact lt_irrefl _
  yellow_snd_eq_rowLen := by intro c hc; rcases Finset.mem_image.mp hc with ⟨_, _, rfl⟩; rfl
  yellow_fst_pos := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, isYellowAt, decide_eq_true_eq] at hi
    have := hi.2.2.2; rw [rowCell]; dsimp only; omega
  yellow_prev_coloured := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, isYellowAt, decide_eq_true_eq] at hi
    rcases hi with ⟨hi_lt, hki, _, hprev⟩
    rw [show (rowCell μ L i).1 - 1 = L.getD (i - 1) 0 by rw [rowCell]; dsimp only; omega]
    have hprev_mem : i - 1 ∈ Finset.range L.length := Finset.mem_range.mpr (by omega)
    cases hy : isYellowAt rem L k (i - 1)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i - 1, Finset.mem_filter.mpr ⟨hprev_mem, by simp [hy]⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i - 1, Finset.mem_filter.mpr ⟨hprev_mem, hy⟩, rfl⟩)
  green_yellow_disjoint := by
    rw [Finset.disjoint_left]; intro c hg hy
    rcases Finset.mem_image.mp hg with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨i₂, hi₂, heq⟩
    simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true'] at hi₁ hi₂
    have hfst := congrArg Prod.fst heq; dsimp only [rowCell] at hfst
    rw [List.getD_eq_getElem _ _ hi₂.1, List.getD_eq_getElem _ _ hi₁.1] at hfst
    have hieq := hL.nodup.getElem_inj_iff.mp hfst; subst hieq; simp [hi₁.2] at hi₂

private lemma interior_mkFromRowList (μ : YoungDiagram) (rem L : List ℕ) (k : ℕ)
    (hL : L.Pairwise (· < ·)) (hlen : L.length = rem.length) (hgreen : ∀ i (hi : i < L.length),
      isYellowAt rem L k i = false → μ.IsAddable (L[i], μ.rowLen L[i])) :
    (mkFromRowList μ rem L k hL hlen hgreen).interior = μ := rfl

private lemma colouredRows_mkFromRowList (μ : YoungDiagram) (rem L : List ℕ) (k : ℕ)
    (hL : L.Pairwise (· < ·)) (hlen : L.length = rem.length) (hgreen : ∀ i (hi : i < L.length),
      isYellowAt rem L k i = false → μ.IsAddable (L[i], μ.rowLen L[i])) :
    (mkFromRowList μ rem L k hL hlen hgreen).colouredRows = L.toFinset := by
  ext r; rw [mem_colouredRows, mem_coloured, List.mem_toFinset]
  change _ ∈ ((Finset.range L.length).filter fun i ↦ !isYellowAt rem L k i).image (rowCell μ L) ∨
      _ ∈ ((Finset.range L.length).filter fun i ↦ isYellowAt rem L k i).image (rowCell μ L) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Bool.not_eq_true']
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro (⟨i, ⟨hi, _⟩, hcell⟩ | ⟨i, ⟨hi, _⟩, hcell⟩) <;>
      (have hfst := congrArg Prod.fst hcell; dsimp only [rowCell] at hfst;
        rw [List.getD_eq_getElem _ _ hi] at hfst; exact hfst ▸ List.getElem_mem hi)
  · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
    have hcell : rowCell μ L i = (r, μ.rowLen r) := by
      rw [rowCell, List.getD_eq_getElem _ _ hi, hget]
    cases hy : isYellowAt rem L k i
    · exact .inl ⟨i, ⟨hi, hy⟩, hcell⟩
    · exact .inr ⟨i, ⟨hi, hy⟩, hcell⟩

private lemma colouredRowsList_mkFromRowList (μ : YoungDiagram) (rem L : List ℕ) (k : ℕ)
    (hL : L.Pairwise (· < ·)) (hlen : L.length = rem.length) (hgreen : ∀ i (hi : i < L.length),
      isYellowAt rem L k i = false → μ.IsAddable (L[i], μ.rowLen L[i])) :
    (mkFromRowList μ rem L k hL hlen hgreen).colouredRowsList = L := by
  rw [colouredRowsList_def, colouredRows_mkFromRowList, sort_le_toFinset_eq hL]

private lemma isPartiallyReduced_mkFromRowList (μ : YoungDiagram) (rem L : List ℕ) (k : ℕ)
    (hL : L.Pairwise (· < ·)) (hlen : L.length = rem.length) (hgreen : ∀ i (hi : i < L.length),
      isYellowAt rem L k i = false → μ.IsAddable (L[i], μ.rowLen L[i])) :
    (mkFromRowList μ rem L k hL hlen hgreen).IsPartiallyReduced rem k := by
  set D' := mkFromRowList μ rem L k hL hlen hgreen
  have hlist : D'.colouredRowsList = L :=
    colouredRowsList_mkFromRowList μ rem L k hL hlen hgreen
  rw [isPartiallyReduced_def]
  refine ⟨by rw [← D'.length_colouredRowsList, hlist, hlen], fun i hi ↦ ?_⟩
  have hiL : i < L.length := hlist ▸ hi
  have hget : D'.colouredRowsList[i] = L[i] := by simp only [hlist]
  rw [hget, hlist]
  change (L[i], μ.rowLen L[i]) ∈
      ((Finset.range L.length).filter fun idx ↦ isYellowAt rem L k idx).image (rowCell μ L) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨j, ⟨hj, hy⟩, hcell⟩ ↦ ?_, fun hcond ↦
    ⟨i, ⟨hiL, by rwa [isYellowAt, decide_eq_true_eq, List.getD_eq_getElem _ _ hiL]⟩,
      by rw [rowCell, List.getD_eq_getElem _ _ hiL]⟩⟩
  have hfst := congrArg Prod.fst hcell; dsimp only [rowCell] at hfst
  rw [List.getD_eq_getElem _ _ hj] at hfst
  have hji := hL.nodup.getElem_inj_iff.mp hfst
  subst hji; rwa [isYellowAt, decide_eq_true_eq, List.getD_eq_getElem _ _ hiL] at hy

/-! ### Coloured-Row List Shifts for a Single Weak-Descent Step -/

/-- Coloured-row list update in the green-pivot case (`γ_0 + 1, ..., γ_j + 1, γ_{j + 1}, ...`). -/
@[expose] def shiftRows3A (γ : List ℕ) (j : ℕ) : List ℕ :=
  List.ofFn fun i : Fin γ.length ↦ if (i : ℕ) ≤ j then γ[(i : ℕ)] + 1 else γ[(i : ℕ)]

/-- Coloured-row list update in the yellow-pivot case
(`0, γ_0 + 1, ..., γ_j + 1, γ_{j + 2}, ...`). -/
@[expose] def shiftRows3B (γ : List ℕ) (j : ℕ) : List ℕ :=
  List.ofFn fun i : Fin γ.length ↦
    if (i : ℕ) = 0 then 0
    else if (i : ℕ) ≤ j + 1 then γ.getD ((i : ℕ) - 1) 0 + 1 else γ[(i : ℕ)]

/-- Inverse coloured-row list update when `0` is not coloured
(`γ'_0 - 1, ..., γ'_j - 1, γ'_{j + 1}, ...`). -/
@[expose] def unshiftRows3A (γ' : List ℕ) (j : ℕ) : List ℕ :=
  List.ofFn fun i : Fin γ'.length ↦ if (i : ℕ) ≤ j then γ'[(i : ℕ)] - 1 else γ'[(i : ℕ)]

/-- Inverse coloured-row list update when `0` is coloured
(`γ'_1 - 1, ..., γ'_{j + 1} - 1, γ'_{j + 1}, γ'_{j + 2}, ...`). -/
@[expose] def unshiftRows3B (γ' : List ℕ) (j : ℕ) : List ℕ :=
  List.ofFn fun i : Fin γ'.length ↦
    if (i : ℕ) ≤ j then γ'.getD ((i : ℕ) + 1) 0 - 1 else γ'[(i : ℕ)]

@[simp, grind =] theorem length_shiftRows3A (γ : List ℕ) (j : ℕ) :
    (shiftRows3A γ j).length = γ.length := List.length_ofFn
@[simp, grind =] theorem length_shiftRows3B (γ : List ℕ) (j : ℕ) :
    (shiftRows3B γ j).length = γ.length := List.length_ofFn
@[simp, grind =] theorem length_unshiftRows3A (γ' : List ℕ) (j : ℕ) :
    (unshiftRows3A γ' j).length = γ'.length := List.length_ofFn
@[simp, grind =] theorem length_unshiftRows3B (γ' : List ℕ) (j : ℕ) :
    (unshiftRows3B γ' j).length = γ'.length := List.length_ofFn

private lemma getElem_le_of_le {L : List ℕ} (hL : L.Pairwise (· < ·)) {a b : ℕ}
    (ha : a < L.length) (hb : b < L.length) (hab : a ≤ b) : L[a] ≤ L[b] :=
  (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; exact le_rfl)
    fun h ↦ (List.pairwise_iff_getElem.mp hL a b ha hb h).le

private lemma pairwise_shiftRows3A {γ : List ℕ} {j : ℕ} (hγ : γ.Pairwise (· < ·))
    (hj : j + 1 < γ.length) (hgap : γ[j] + 1 < γ[j + 1]) :
    (shiftRows3A γ j).Pairwise (· < ·) := by
  have hpw := List.pairwise_iff_getElem.mp hγ
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab
  rw [length_shiftRows3A] at ha hb; simp only [shiftRows3A, List.getElem_ofFn]
  split_ifs with ha_le hb_le hb_le'
  · exact Nat.add_lt_add_right (hpw a b ha hb hab) 1
  · have := getElem_le_of_le hγ ha (by omega) ha_le
    have := getElem_le_of_le hγ hj hb (by omega); omega
  · omega
  · exact hpw a b ha hb hab

private lemma pairwise_shiftRows3B {γ : List ℕ} {j : ℕ} (hγ : γ.Pairwise (· < ·))
    (hj : j + 1 < γ.length) (hadj : γ[j] + 1 = γ[j + 1]) :
    (shiftRows3B γ j).Pairwise (· < ·) := by
  have hpw := List.pairwise_iff_getElem.mp hγ
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab
  rw [length_shiftRows3B] at ha hb; simp only [shiftRows3B, List.getElem_ofFn]
  by_cases ha0 : a = 0
  · subst ha0; simp only [↓reduceIte, show b ≠ 0 by omega]
    split_ifs with hb_le <;> [omega; (have := hpw (j + 1) b hj hb (by omega); omega)]
  · simp only [ha0, show b ≠ 0 by omega, ↓reduceIte]
    split_ifs with ha_le hb_le hb_le'
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact Nat.add_lt_add_right (hpw (a - 1) (b - 1) (by omega) (by omega) (by omega)) 1
    · rw [List.getD_eq_getElem _ _ (by omega)]
      have := getElem_le_of_le hγ (by omega) (by omega) (by omega : a - 1 ≤ j)
      have := hpw (j + 1) b hj hb (by omega); omega
    · omega
    · exact hpw a b ha hb hab

private lemma pairwise_unshiftRows3A {γ' : List ℕ} {j : ℕ} (hγ' : γ'.Pairwise (· < ·))
    (hj : j + 1 < γ'.length) (hpos : 0 < γ'[0]) :
    (unshiftRows3A γ' j).Pairwise (· < ·) := by
  have hpw := List.pairwise_iff_getElem.mp hγ'
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab
  rw [length_unshiftRows3A] at ha hb; simp only [unshiftRows3A, List.getElem_ofFn]
  have : 1 ≤ γ'[a] := (Nat.eq_zero_or_pos a).elim (fun h ↦ by subst h; exact hpos)
    fun hap ↦ by have := hpw 0 a (by omega) ha hap; omega
  have := hpw a b ha hb hab; split_ifs <;> omega

private lemma pairwise_unshiftRows3B {γ' : List ℕ} {j : ℕ} (hγ' : γ'.Pairwise (· < ·))
    (hj : j + 1 < γ'.length) :
    (unshiftRows3B γ' j).Pairwise (· < ·) := by
  have hpw := List.pairwise_iff_getElem.mp hγ'
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab
  rw [length_unshiftRows3B] at ha hb; simp only [unshiftRows3B, List.getElem_ofFn]
  split_ifs with ha_le hb_le hb_le'
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have := hpw 0 (a + 1) (by omega) (by omega) (by omega)
    have := hpw (a + 1) (b + 1) (by omega) (by omega) (by omega); omega
  · rw [List.getD_eq_getElem _ _ (by omega)]
    have := hpw 0 (a + 1) (by omega) (by omega) (by omega)
    have := getElem_le_of_le hγ' (by omega) hb (by omega : a + 1 ≤ b); omega
  · omega
  · exact hpw a b ha hb hab

/-! ### Single Reduction Step and Its Explicit Inverse -/

private lemma mem_take_toFinset_iff {L : List ℕ} {j r : ℕ} (hj : j < L.length) :
    r ∈ (L.take (j + 1)).toFinset ↔ ∃ i, ∃ hi : i < L.length, i ≤ j ∧ L[i] = r := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, hget⟩ ↦ ?_, fun ⟨i, hi, hle, heq⟩ ↦ ?_⟩
  · rw [List.length_take] at hi; rw [List.getElem_take] at hget
    exact ⟨i, by omega, by omega, hget⟩
  · exact ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take, heq]⟩

private lemma card_take_toFinset {L : List ℕ} {j : ℕ} (hL : L.Pairwise (· < ·))
    (hj : j < L.length) : (L.take (j + 1)).toFinset.card = j + 1 := by
  rw [List.toFinset_card_of_nodup hL.nodup.take, List.length_take, Nat.min_eq_left (by omega)]

private lemma notMem_take_toFinset_of_gt {L : List ℕ} {j r : ℕ} (hL : L.Pairwise (· < ·))
    (hj : j < L.length) (hgt : L[j] < r) : r ∉ (L.take (j + 1)).toFinset := by
  intro hm
  obtain ⟨idx, hidx, hle, hget⟩ := (mem_take_toFinset_iff hj).mp hm
  have := getElem_le_of_le hL hidx hj hle; omega

private lemma addable_shifted_row {D : RemainderDiagram} {rem : List ℕ} {j : ℕ}
    (hj_lt : j + 1 < D.colouredRowsList.length) (hD : D.IsPartiallyReduced rem j)
    (hR : ∀ r ∈ (D.colouredRowsList.take (j + 1)).toFinset,
      D.interior.IsAddable (r, D.interior.rowLen r)) {k : ℕ} (hk : k ≤ j) :
    (addRows D.interior (D.colouredRowsList.take (j + 1)).toFinset hR).IsAddable
      (D.colouredRowsList[k]'(by omega) + 1,
        (addRows D.interior (D.colouredRowsList.take (j + 1)).toFinset hR).rowLen
          (D.colouredRowsList[k]'(by omega) + 1)) := by
  set r := D.colouredRowsList[k]'(by omega)
  rw [isAddable_iff_rowLen]; refine ⟨rfl, fun r' hr' ↦ ?_⟩
  have hr'_eq : r' = r := by omega
  subst hr'_eq
  have hmem_prev : r ∈ (D.colouredRowsList.take (j + 1)).toFinset :=
    (mem_take_toFinset_iff (by omega)).mpr ⟨k, by omega, hk, rfl⟩
  rw [rowLen_addRows, rowLen_addRows]; simp only [hmem_prev, ↓reduceIte]
  by_cases hmem_cur : r + 1 ∈ (D.colouredRowsList.take (j + 1)).toFinset
  · obtain ⟨idx, hidx, hidx_le, hidx_eq⟩ := (mem_take_toFinset_iff (by omega)).mp hmem_cur
    have hadd_idx := D.green_mem_addables _ (hD.mem_green_of_le hidx hidx_le)
    have hlt_row := (isAddable_iff_rowLen.mp hadd_idx).2 r hidx_eq
    rw [hidx_eq] at hlt_row; simp only [hmem_cur, ↓reduceIte]; omega
  · have := D.interior.rowLen_anti r (r + 1) (Nat.le_succ _)
    simp only [hmem_cur, ↓reduceIte]; omega

private lemma addable_addRows_of_gt {D : RemainderDiagram} {j i : ℕ}
    (hj : j < D.colouredRowsList.length) (hi : i < D.colouredRowsList.length)
    (hR : ∀ r ∈ (D.colouredRowsList.take (j + 1)).toFinset,
      D.interior.IsAddable (r, D.interior.rowLen r))
    (hgt : D.colouredRowsList[j] + 1 < D.colouredRowsList[i])
    (hny : (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) ∉ D.yellow) :
    (addRows D.interior (D.colouredRowsList.take (j + 1)).toFinset hR).IsAddable
      (D.colouredRowsList[i],
        (addRows D.interior (D.colouredRowsList.take (j + 1)).toFinset hR).rowLen
          D.colouredRowsList[i]) := by
  have hg : (D.colouredRowsList[i], D.interior.rowLen D.colouredRowsList[i]) ∈ D.green :=
    (mem_coloured.mp (mem_colouredRows.mp
      (mem_colouredRowsList.mp (List.getElem_mem hi)))).resolve_right hny
  rw [isAddable_iff_rowLen]; refine ⟨rfl, fun r' hr' ↦ ?_⟩
  have hn1 := notMem_take_toFinset_of_gt D.colouredRowsList_pairwise_lt hj
    (r := D.colouredRowsList[i]) (by omega)
  have hn2 := notMem_take_toFinset_of_gt D.colouredRowsList_pairwise_lt hj (r := r') (by omega)
  rw [rowLen_addRows, rowLen_addRows]; simp only [hn1, hn2, ↓reduceIte, add_zero]
  exact (isAddable_iff_rowLen.mp (D.green_mem_addables _ hg)).2 r' hr'

private lemma addable_shortened_row (μ : YoungDiagram) (R : Finset ℕ)
    (hR : ∀ r ∈ R, μ.rowLen (r + 1) < μ.rowLen r) {r : ℕ} (hr : r ∈ R) :
    (subRows μ R hR).IsAddable (r, (subRows μ R hR).rowLen r) := by
  rw [isAddable_iff_rowLen]; refine ⟨rfl, fun r' hr' ↦ ?_⟩
  have := hR r hr; have := μ.rowLen_anti r' r (by omega)
  rw [rowLen_subRows, rowLen_subRows]; simp only [hr, ↓reduceIte]
  by_cases hprev : r' ∈ R
  · have hlt := hR r' hprev; rw [← hr'] at hlt; simp only [hprev, ↓reduceIte]; omega
  · simp only [hprev, ↓reduceIte, Nat.sub_zero]; omega

private lemma addable_subRows_of_gt {D' : RemainderDiagram} {L : List ℕ} {j i : ℕ}
    (hL_pw : L.Pairwise (· < ·)) (hj : j < L.length) (hi_γ' : i < D'.colouredRowsList.length)
    (hR : ∀ r ∈ (L.take (j + 1)).toFinset, D'.interior.rowLen (r + 1) < D'.interior.rowLen r)
    (hgt : L[j] + 1 < D'.colouredRowsList[i])
    (hny : (D'.colouredRowsList[i], D'.interior.rowLen D'.colouredRowsList[i]) ∉ D'.yellow) :
    (subRows D'.interior (L.take (j + 1)).toFinset hR).IsAddable
      (D'.colouredRowsList[i],
        (subRows D'.interior (L.take (j + 1)).toFinset hR).rowLen D'.colouredRowsList[i]) := by
  have hg : (D'.colouredRowsList[i], D'.interior.rowLen D'.colouredRowsList[i]) ∈ D'.green :=
    (mem_coloured.mp (mem_colouredRows.mp
      (mem_colouredRowsList.mp (List.getElem_mem hi_γ')))).resolve_right hny
  rw [isAddable_iff_rowLen]; refine ⟨rfl, fun r' hr' ↦ ?_⟩
  have hn1 := notMem_take_toFinset_of_gt hL_pw hj (r := D'.colouredRowsList[i]) (by omega)
  have hn2 := notMem_take_toFinset_of_gt hL_pw hj (r := r') (by omega)
  rw [rowLen_subRows, rowLen_subRows]; simp only [hn1, hn2, ↓reduceIte, Nat.sub_zero]
  exact (isAddable_iff_rowLen.mp (D'.green_mem_addables _ hg)).2 r' hr'

/-- Forward weak-descent reduction step at index `j`: leaves `D` unchanged unless
`j + 1 < rem.length`, `rem[j] ≥ rem[j + 1]`, and `D.IsPartiallyReduced rem j`, in which case it
lengthens rows `γ_0, ..., γ_j` of `D.interior` by `1` and shifts their green cells down one row,
deleting a yellow cell in row `γ_{j + 1}` and inserting a green cell in row `0` when row
`γ_{j + 1}` was yellow. -/
noncomputable def reduceStep (rem : List ℕ) (j : ℕ) (D : RemainderDiagram) :
    RemainderDiagram := by
  classical
  exact if h : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
      D.IsPartiallyReduced rem j then
    have hlen : D.colouredRowsList.length = rem.length :=
      D.length_colouredRowsList.trans h.2.2.card_eq
    have hj_lt : j + 1 < D.colouredRowsList.length := hlen ▸ h.1
    have hγ_pw := D.colouredRowsList_pairwise_lt
    have hR_add : ∀ r ∈ (D.colouredRowsList.take (j + 1)).toFinset,
        D.interior.IsAddable (r, D.interior.rowLen r) := fun r hr ↦ by
      obtain ⟨i, hi, hle, rfl⟩ := (mem_take_toFinset_iff (by omega)).mp hr
      exact D.green_mem_addables _ (h.2.2.mem_green_of_le hi hle)
    if hy_next : (D.colouredRowsList.getD (j + 1) 0,
        D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow then
      have hy_elem : (D.colouredRowsList[j + 1],
          D.interior.rowLen D.colouredRowsList[j + 1]) ∈ D.yellow := by
        rwa [List.getD_eq_getElem _ _ hj_lt] at hy_next
      have hadj : D.colouredRowsList[j] + 1 = D.colouredRowsList[j + 1] := by
        have hiff := (h.2.2.2 (j + 1) hj_lt).mp hy_elem
        rw [Nat.add_sub_cancel, List.getD_eq_getElem D.colouredRowsList 0 (by omega)] at hiff
        exact hiff.2.2
      mkFromRowList (addRows D.interior (D.colouredRowsList.take (j + 1)).toFinset hR_add) rem
        (shiftRows3B D.colouredRowsList j) (j + 1) (pairwise_shiftRows3B hγ_pw hj_lt hadj)
        (by rw [length_shiftRows3B, hlen]) (by
          intro i hi hisY
          have hi_γ : i < D.colouredRowsList.length := by rwa [length_shiftRows3B] at hi
          have hLi : (shiftRows3B D.colouredRowsList j)[i] =
              if i = 0 then 0 else if i ≤ j + 1 then D.colouredRowsList.getD (i - 1) 0 + 1
              else D.colouredRowsList[i] := List.getElem_ofFn _
          rcases eq_or_ne i 0 with rfl | hi0
          · simp only [↓reduceIte] at hLi; rw [hLi, isAddable_iff_rowLen]
            exact ⟨rfl, fun _ h0 ↦ by omega⟩
          · by_cases hle : i ≤ j + 1
            · simp only [hi0, hle, ↓reduceIte] at hLi
              rw [List.getD_eq_getElem D.colouredRowsList 0 (by omega)] at hLi
              rw [hLi]; exact addable_shifted_row hj_lt h.2.2 hR_add (k := i - 1) (by omega)
            · simp only [hi0, hle, ↓reduceIte] at hLi; rw [hLi]
              have hgt : D.colouredRowsList[j] + 1 < D.colouredRowsList[i] := by
                have := List.pairwise_iff_getElem.mp hγ_pw (j + 1) i hj_lt hi_γ (by omega); omega
              refine addable_addRows_of_gt (by omega) hi_γ hR_add hgt ?_
              rw [h.2.2.2 i hi_γ]; rintro ⟨_, hrem_ge, hprev_eq⟩
              rw [isYellowAt, decide_eq_false_iff_not] at hisY
              refine hisY ⟨by omega, hrem_ge, ?_⟩
              rw [List.getD_eq_getElem _ _ hi, hLi, List.getD_eq_getElem _ _ (by omega)]
              have hp : (shiftRows3B D.colouredRowsList j)[i - 1] =
                  D.colouredRowsList.getD (i - 1) 0 := by
                simp only [shiftRows3B, List.getElem_ofFn, show i - 1 ≠ 0 by omega, ↓reduceIte]
                split_ifs with hle'
                · have heq : i - 1 = j + 1 := by omega
                  rw [show i - 1 - 1 = j by omega,
                    List.getD_eq_getElem D.colouredRowsList 0 (by omega), hadj, heq,
                    List.getD_eq_getElem D.colouredRowsList 0 (by omega)]
                · exact (List.getD_eq_getElem D.colouredRowsList 0 (by omega)).symm
              rw [hp]; exact hprev_eq)
    else
      have hgap : D.colouredRowsList[j] + 1 < D.colouredRowsList[j + 1] := by
        have hlt := List.pairwise_iff_getElem.mp hγ_pw j (j + 1) (by omega) hj_lt
          (Nat.lt_succ_self j)
        have hne : D.colouredRowsList[j] + 1 ≠ D.colouredRowsList[j + 1] := fun heq ↦ hy_next (by
          rw [List.getD_eq_getElem _ _ hj_lt]
          exact (h.2.2.2 (j + 1) hj_lt).mpr ⟨Nat.lt_succ_self j,
            by rw [Nat.add_sub_cancel]; exact h.2.1,
            by rw [Nat.add_sub_cancel, List.getD_eq_getElem D.colouredRowsList 0 (by omega)];
               exact heq⟩)
        omega
      mkFromRowList (addRows D.interior (D.colouredRowsList.take (j + 1)).toFinset hR_add) rem
        (shiftRows3A D.colouredRowsList j) (j + 1) (pairwise_shiftRows3A hγ_pw hj_lt hgap)
        (by rw [length_shiftRows3A, hlen]) (by
          intro i hi hisY
          have hi_γ : i < D.colouredRowsList.length := by rwa [length_shiftRows3A] at hi
          have hLi : (shiftRows3A D.colouredRowsList j)[i] =
              if i ≤ j then D.colouredRowsList[i] + 1 else D.colouredRowsList[i] :=
            List.getElem_ofFn _
          by_cases hle : i ≤ j
          · simp only [hle, ↓reduceIte] at hLi; rw [hLi]
            exact addable_shifted_row hj_lt h.2.2 hR_add hle
          · simp only [hle, ↓reduceIte] at hLi; rw [hLi]
            have hgt : D.colouredRowsList[j] + 1 < D.colouredRowsList[i] :=
              (eq_or_lt_of_le (by omega : j + 1 ≤ i)).elim (fun e ↦ by simp [← e, hgap]) fun hlt ↦
                by have := List.pairwise_iff_getElem.mp hγ_pw (j + 1) i hj_lt hi_γ hlt; omega
            refine addable_addRows_of_gt (by omega) hi_γ hR_add hgt ?_
            rcases eq_or_lt_of_le (by omega : j + 1 ≤ i) with rfl | hlt
            · rwa [List.getD_eq_getElem _ _ hj_lt] at hy_next
            · rw [h.2.2.2 i hi_γ]; rintro ⟨_, hrem_ge, hprev_eq⟩
              rw [isYellowAt, decide_eq_false_iff_not] at hisY
              refine hisY ⟨by omega, hrem_ge, ?_⟩
              rw [List.getD_eq_getElem _ _ hi, hLi, List.getD_eq_getElem _ _ (by omega)]
              have hp : (shiftRows3A D.colouredRowsList j)[i - 1] = _ := List.getElem_ofFn _
              simp only [show ¬ (i - 1 ≤ j) by omega, ↓reduceIte] at hp
              rw [hp, ← List.getD_eq_getElem D.colouredRowsList 0 (by omega)]; exact hprev_eq)
  else D

/-- Inverse weak-descent reduction step at index `j`: leaves `D'` unchanged unless
`j + 1 < rem.length`, `rem[j] ≥ rem[j + 1]`, and `D'.IsPartiallyReduced rem (j + 1)`, in which case
it shortens `j + 1` rows of `D'.interior` by `1`, shifts `j + 1` green cells up one row, and
restores a yellow cell in row `γ'_{j + 1}` iff row `0` of `D'` held a green cell. -/
noncomputable def unreduceStep (rem : List ℕ) (j : ℕ) (D' : RemainderDiagram) :
    RemainderDiagram := by
  classical
  exact if h : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
      D'.IsPartiallyReduced rem (j + 1) then
    have hlen : D'.colouredRowsList.length = rem.length :=
      D'.length_colouredRowsList.trans h.2.2.card_eq
    have hj_lt : j + 1 < D'.colouredRowsList.length := hlen ▸ h.1
    have hγ'_pw := D'.colouredRowsList_pairwise_lt
    if hzero : 0 ∈ D'.colouredRows then
      let L := unshiftRows3B D'.colouredRowsList j
      have hL_len : L.length = D'.colouredRowsList.length := length_unshiftRows3B _ _
      have hL_pw : L.Pairwise (· < ·) := pairwise_unshiftRows3B hγ'_pw hj_lt
      have hR_sub : ∀ r ∈ (L.take (j + 1)).toFinset,
          D'.interior.rowLen (r + 1) < D'.interior.rowLen r := fun r hr ↦ by
        obtain ⟨i, hi, hle, rfl⟩ := (mem_take_toFinset_iff (by omega)).mp hr
        have hp : L[i] = _ := List.getElem_ofFn _
        simp only [hle, ↓reduceIte] at hp
        rw [List.getD_eq_getElem D'.colouredRowsList 0 (by omega)] at hp
        have := List.pairwise_iff_getElem.mp hγ'_pw 0 (i + 1) (by omega) (by omega) (by omega)
        have hadd := D'.green_mem_addables _ (h.2.2.mem_green_of_le (i := i + 1) (by omega)
          (by omega))
        have hnext : L[i] + 1 = D'.colouredRowsList[i + 1]'(by omega) := by omega
        rw [hnext]; exact (isAddable_iff_rowLen.mp hadd).2 L[i] hnext.symm
      mkFromRowList (subRows D'.interior (L.take (j + 1)).toFinset hR_sub) rem L j hL_pw
        (hL_len.trans hlen) (by
          intro i hi hisY
          have hi_γ' : i < D'.colouredRowsList.length := hL_len ▸ hi
          by_cases hle : i ≤ j
          · exact addable_shortened_row D'.interior _ hR_sub
              ((mem_take_toFinset_iff (by omega)).mpr ⟨i, hi, hle, rfl⟩)
          · have hLj : L[j] = D'.colouredRowsList[j + 1] - 1 := by
              have hp : L[j] = _ := List.getElem_ofFn _; simp only [le_rfl, ↓reduceIte] at hp
              rwa [List.getD_eq_getElem D'.colouredRowsList 0 hj_lt] at hp
            have hLi : L[i] = D'.colouredRowsList[i] := by
              have hp : L[i] = _ := List.getElem_ofFn _; simp only [hle, ↓reduceIte] at hp; exact hp
            have := List.pairwise_iff_getElem.mp hγ'_pw 0 (j + 1) (by omega) hj_lt (by omega)
            rcases eq_or_lt_of_le (by omega : j + 1 ≤ i) with rfl | hlt
            · exfalso; rw [isYellowAt, decide_eq_false_iff_not] at hisY
              refine hisY ⟨Nat.lt_succ_self j, by rw [Nat.add_sub_cancel]; exact h.2.1, ?_⟩
              rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega),
                List.getD_eq_getElem _ _ hi, hLj, hLi]; omega
            · rw [hLi]
              have hgt : L[j] + 1 < D'.colouredRowsList[i] := by
                have := List.pairwise_iff_getElem.mp hγ'_pw (j + 1) i hj_lt hi_γ' hlt; omega
              refine addable_subRows_of_gt hL_pw (by omega) hi_γ' hR_sub hgt ?_
              rw [h.2.2.2 i hi_γ']; rintro ⟨_, hrem_ge, hprev_eq⟩
              rw [isYellowAt, decide_eq_false_iff_not] at hisY
              refine hisY ⟨by omega, hrem_ge, ?_⟩
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hLi]
              have hp : L[i - 1] = _ := List.getElem_ofFn _
              simp only [show ¬ (i - 1 ≤ j) by omega, ↓reduceIte] at hp
              rw [hp, ← List.getD_eq_getElem D'.colouredRowsList 0 (by omega)]; exact hprev_eq)
    else
      have hγ'0_pos : 0 < D'.colouredRowsList[0] :=
        Nat.pos_of_ne_zero fun hz ↦ hzero (mem_colouredRowsList.mp
          (hz ▸ List.getElem_mem (by omega : 0 < D'.colouredRowsList.length)))
      let L := unshiftRows3A D'.colouredRowsList j
      have hL_len : L.length = D'.colouredRowsList.length := length_unshiftRows3A _ _
      have hL_pw : L.Pairwise (· < ·) := pairwise_unshiftRows3A hγ'_pw hj_lt hγ'0_pos
      have hpos_all : ∀ idx (hidx : idx < D'.colouredRowsList.length),
          0 < D'.colouredRowsList[idx] := fun idx hidx ↦
        (Nat.eq_zero_or_pos idx).elim (fun e ↦ by subst e; exact hγ'0_pos) fun hip ↦ by
          have := List.pairwise_iff_getElem.mp hγ'_pw 0 idx (by omega) hidx hip; omega
      have hR_sub : ∀ r ∈ (L.take (j + 1)).toFinset,
          D'.interior.rowLen (r + 1) < D'.interior.rowLen r := fun r hr ↦ by
        obtain ⟨i, hi, hle, rfl⟩ := (mem_take_toFinset_iff (by omega)).mp hr
        have hp : L[i] = _ := List.getElem_ofFn _; simp only [hle, ↓reduceIte] at hp
        have := hpos_all i (by omega)
        have hadd := D'.green_mem_addables _ (h.2.2.mem_green_of_le (i := i) (by omega) (by omega))
        have hcur : L[i] + 1 = D'.colouredRowsList[i]'(by omega) := by omega
        rw [hcur]; exact (isAddable_iff_rowLen.mp hadd).2 L[i] hcur.symm
      mkFromRowList (subRows D'.interior (L.take (j + 1)).toFinset hR_sub) rem L j hL_pw
        (hL_len.trans hlen) (by
          intro i hi hisY
          have hi_γ' : i < D'.colouredRowsList.length := hL_len ▸ hi
          by_cases hle : i ≤ j
          · exact addable_shortened_row D'.interior _ hR_sub
              ((mem_take_toFinset_iff (by omega)).mpr ⟨i, hi, hle, rfl⟩)
          · have hLi : L[i] = D'.colouredRowsList[i] := by
              have hp : L[i] = _ := List.getElem_ofFn _; simp only [hle, ↓reduceIte] at hp; exact hp
            have hLj : L[j] = D'.colouredRowsList[j] - 1 := by
              have hp : L[j] = _ := List.getElem_ofFn _; simp only [le_rfl, ↓reduceIte] at hp
              exact hp
            have := hpos_all j (by omega)
            have hgt : L[j] + 1 < D'.colouredRowsList[i] := by
              have := List.pairwise_iff_getElem.mp hγ'_pw j i (by omega) hi_γ' (by omega); omega
            rw [hLi]
            refine addable_subRows_of_gt hL_pw (by omega) hi_γ' hR_sub hgt ?_
            rcases eq_or_lt_of_le (by omega : j + 1 ≤ i) with rfl | hlt
            · intro hy_abs; exact absurd ((h.2.2.2 (j + 1) hj_lt).mp hy_abs).1 (lt_irrefl _)
            · rw [h.2.2.2 i hi_γ']; rintro ⟨_, hrem_ge, hprev_eq⟩
              rw [isYellowAt, decide_eq_false_iff_not] at hisY
              refine hisY ⟨by omega, hrem_ge, ?_⟩
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hLi]
              have hp : L[i - 1] = _ := List.getElem_ofFn _
              simp only [show ¬ (i - 1 ≤ j) by omega, ↓reduceIte] at hp
              rw [hp, ← List.getD_eq_getElem D'.colouredRowsList 0 (by omega)]; exact hprev_eq)
  else D'

/-! ### Step Equivalence and Invariants -/

private lemma colouredRows_eq_of_colouredRowsList_eq {A B : RemainderDiagram}
    (h : A.colouredRowsList = B.colouredRowsList) : A.colouredRows = B.colouredRows := by
  ext r; rw [← mem_colouredRowsList, ← mem_colouredRowsList, h]

/-- `reduceStep rem j` advances `IsPartiallyReduced rem j` to `IsPartiallyReduced rem (j + 1)`. -/
theorem isPartiallyReduced_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) :
    (reduceStep rem j D).IsPartiallyReduced rem (j + 1) := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · have hcond : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
        D.IsPartiallyReduced rem j := ⟨hj, hdesc, hD⟩
    delta reduceStep; rw [dite_eq_left hcond]; dsimp only
    split_ifs <;> exact isPartiallyReduced_mkFromRowList _ _ _ _ _ _ _
  · delta reduceStep; rw [dite_eq_right (fun hc ↦ hdesc hc.2.1)]
    exact (isPartiallyReduced_succ_of_lt D rem hdesc).mp hD

/-- `unreduceStep rem j` pulls `IsPartiallyReduced rem (j + 1)` back to
`IsPartiallyReduced rem j`. -/
theorem isPartiallyReduced_unreduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D' : RemainderDiagram} (hD' : D'.IsPartiallyReduced rem (j + 1)) :
    (unreduceStep rem j D').IsPartiallyReduced rem j := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · have hcond : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
        D'.IsPartiallyReduced rem (j + 1) := ⟨hj, hdesc, hD'⟩
    delta unreduceStep; rw [dite_eq_left hcond]; dsimp only
    split_ifs <;> exact isPartiallyReduced_mkFromRowList _ _ _ _ _ _ _
  · delta unreduceStep; rw [dite_eq_right (fun hc ↦ hdesc hc.2.1)]
    exact (isPartiallyReduced_succ_of_lt D' rem hdesc).mpr hD'

/-- At a strict ascent `rem[j] < rem[j + 1]`, `reduceStep` is the identity. -/
theorem reduceStep_of_lt {rem : List ℕ} {j : ℕ}
    (hasc : ¬ (rem.getD j 0 ≥ rem.getD (j + 1) 0)) (D : RemainderDiagram) :
    reduceStep rem j D = D := by
  delta reduceStep; exact dite_eq_right fun hc ↦ hasc hc.2.1

/-- At a strict ascent `rem[j] < rem[j + 1]`, `unreduceStep` is the identity. -/
theorem unreduceStep_of_lt {rem : List ℕ} {j : ℕ}
    (hasc : ¬ (rem.getD j 0 ≥ rem.getD (j + 1) 0)) (D' : RemainderDiagram) :
    unreduceStep rem j D' = D' := by
  delta unreduceStep; exact dite_eq_right fun hc ↦ hasc hc.2.1

/-- Explicit `colouredRowsList` and `interior.rowLen` formulas for `reduceStep` at a weak
descent. -/
theorem colouredRowsList_and_rowLen_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    (hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0) {D : RemainderDiagram}
    (hD : D.IsPartiallyReduced rem j) :
    (∀ i, (reduceStep rem j D).interior.rowLen i =
        D.interior.rowLen i + if i ∈ (D.colouredRowsList.take (j + 1)).toFinset then 1 else 0) ∧
      (reduceStep rem j D).colouredRowsList =
        if (D.colouredRowsList.getD (j + 1) 0,
            D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow then
          shiftRows3B D.colouredRowsList j
        else
          shiftRows3A D.colouredRowsList j := by
  have hcond : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
      D.IsPartiallyReduced rem j := ⟨hj, hdesc, hD⟩
  delta reduceStep; rw [dite_eq_left hcond]; dsimp only
  split_ifs <;> exact ⟨fun i ↦ by rw [interior_mkFromRowList, rowLen_addRows],
    colouredRowsList_mkFromRowList _ _ _ _ _ _ _⟩

/-- Explicit `colouredRowsList` and `interior.rowLen` formulas for `unreduceStep` at a weak
descent. -/
theorem colouredRowsList_and_rowLen_unreduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    (hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0) {D' : RemainderDiagram}
    (hD' : D'.IsPartiallyReduced rem (j + 1)) :
    (∀ i, (unreduceStep rem j D').interior.rowLen i =
        D'.interior.rowLen i -
          if i ∈ ((if 0 ∈ D'.colouredRows then unshiftRows3B D'.colouredRowsList j
            else unshiftRows3A D'.colouredRowsList j).take (j + 1)).toFinset then 1 else 0) ∧
      (unreduceStep rem j D').colouredRowsList =
        if 0 ∈ D'.colouredRows then unshiftRows3B D'.colouredRowsList j
        else unshiftRows3A D'.colouredRowsList j := by
  have hcond : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
      D'.IsPartiallyReduced rem (j + 1) := ⟨hj, hdesc, hD'⟩
  delta unreduceStep; rw [dite_eq_left hcond]; dsimp only
  split_ifs <;> exact ⟨fun i ↦ by rw [interior_mkFromRowList, rowLen_subRows],
    colouredRowsList_mkFromRowList _ _ _ _ _ _ _⟩

/-- Distinguishing step cases from the output: row `0` of `reduceStep rem j D` is coloured (and
hence green) iff row `γ_{j + 1}` of `D` was yellow. -/
theorem zero_mem_colouredRows_reduceStep_iff {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    (hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0) {D : RemainderDiagram}
    (hD : D.IsPartiallyReduced rem j) :
    0 ∈ (reduceStep rem j D).colouredRows ↔
      (D.colouredRowsList.getD (j + 1) 0,
        D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow := by
  have hj_lt : j + 1 < D.colouredRowsList.length :=
    (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
  obtain ⟨_, hlist⟩ := colouredRowsList_and_rowLen_reduceStep hj hdesc hD
  rw [← mem_colouredRowsList, hlist]
  split_ifs with hy
  · simp only [hy, iff_true]
    have h0 : 0 < (shiftRows3B D.colouredRowsList j).length := by rw [length_shiftRows3B]; omega
    have hget : (shiftRows3B D.colouredRowsList j)[0]'h0 = 0 := by simp [shiftRows3B]
    exact hget ▸ List.getElem_mem h0
  · simp only [hy, iff_false, List.mem_iff_getElem]
    rintro ⟨i, hi, hget⟩
    rw [length_shiftRows3A] at hi; simp only [shiftRows3A, List.getElem_ofFn] at hget
    by_cases hle : i ≤ j <;> simp only [hle, ↓reduceIte] at hget
    · omega
    · have := List.pairwise_iff_getElem.mp D.colouredRowsList_pairwise_lt 0 i (by omega) hi
        (by omega); omega

/-- Left-inverse law `unreduceStep rem j (reduceStep rem j D) = D`. -/
theorem unreduceStep_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) :
    unreduceStep rem j (reduceStep rem j D) = D := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · set D' := reduceStep rem j D
    have hD' := isPartiallyReduced_reduceStep hj hD
    have hD'' := isPartiallyReduced_unreduceStep hj hD'
    obtain ⟨hrow_f, hlist_f⟩ := colouredRowsList_and_rowLen_reduceStep hj hdesc hD
    obtain ⟨hrow_b, hlist_b⟩ := colouredRowsList_and_rowLen_unreduceStep hj hdesc hD'
    have hzero_iff := zero_mem_colouredRows_reduceStep_iff hj hdesc hD
    have hj_lt : j + 1 < D.colouredRowsList.length :=
      (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
    have hL_eq : (if 0 ∈ D'.colouredRows then unshiftRows3B D'.colouredRowsList j
        else unshiftRows3A D'.colouredRowsList j) = D.colouredRowsList := by
      by_cases hy : (D.colouredRowsList.getD (j + 1) 0,
          D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow
      · have hadj : D.colouredRowsList[j] + 1 = D.colouredRowsList[j + 1] := by
          have hy' := hy; rw [List.getD_eq_getElem _ _ hj_lt] at hy'
          have hiff := (hD.2 (j + 1) hj_lt).mp hy'
          rw [Nat.add_sub_cancel, List.getD_eq_getElem D.colouredRowsList 0 (by omega)] at hiff
          exact hiff.2.2
        have hlf : D'.colouredRowsList = shiftRows3B D.colouredRowsList j := by
          change (reduceStep rem j D).colouredRowsList = _; rw [hlist_f, ite_eq_left hy]
        rw [ite_eq_left (hzero_iff.mpr hy), hlf]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [unshiftRows3B, List.getElem_ofFn]
        split_ifs with hle
        · rw [List.getD_eq_getElem _ _ (by rw [length_shiftRows3B]; omega)]
          simp only [shiftRows3B, List.getElem_ofFn, Nat.succ_ne_zero, Nat.add_le_add_iff_right,
            hle, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem D.colouredRowsList 0 (by omega)]
        · simp only [shiftRows3B, List.getElem_ofFn, show i ≠ 0 by omega, ↓reduceIte]
          split_ifs with hle1
          · have heq : i = j + 1 := by omega
            subst heq
            rw [Nat.add_sub_cancel, List.getD_eq_getElem D.colouredRowsList 0 (by omega), hadj]
          · rfl
      · have hlf : D'.colouredRowsList = shiftRows3A D.colouredRowsList j := by
          change (reduceStep rem j D).colouredRowsList = _; rw [hlist_f, ite_eq_right hy]
        rw [ite_eq_right (fun h ↦ hy (hzero_iff.mp h)), hlf]
        refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
        simp only [unshiftRows3A, shiftRows3A, List.getElem_ofFn]; split_ifs <;> omega
    refine eq_of_isPartiallyReduced hD'' hD ?_
      (colouredRows_eq_of_colouredRowsList_eq (hlist_b.trans hL_eq))
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [hrow_b i, hL_eq,
      show D'.interior.rowLen i = (reduceStep rem j D).interior.rowLen i from rfl, hrow_f i]
    split_ifs <;> omega
  · rw [reduceStep_of_lt hdesc, unreduceStep_of_lt hdesc]

/-- Right-inverse law `reduceStep rem j (unreduceStep rem j D') = D'`. -/
theorem reduceStep_unreduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D' : RemainderDiagram} (hD' : D'.IsPartiallyReduced rem (j + 1)) :
    reduceStep rem j (unreduceStep rem j D') = D' := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · set D := unreduceStep rem j D'
    have hD : D.IsPartiallyReduced rem j := isPartiallyReduced_unreduceStep hj hD'
    have hD'' : (reduceStep rem j D).IsPartiallyReduced rem (j + 1) :=
      isPartiallyReduced_reduceStep hj hD
    obtain ⟨hrow_b, hlist_b⟩ := colouredRowsList_and_rowLen_unreduceStep hj hdesc hD'
    obtain ⟨hrow_f, hlist_f⟩ := colouredRowsList_and_rowLen_reduceStep hj hdesc hD
    have hj_lt' : j + 1 < D'.colouredRowsList.length :=
      (D'.length_colouredRowsList.trans hD'.card_eq) ▸ hj
    have hγ'_pw := D'.colouredRowsList_pairwise_lt
    have hj_lt : j + 1 < D.colouredRowsList.length :=
      (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
    by_cases hzero : 0 ∈ D'.colouredRows
    · have hγ'0 : D'.colouredRowsList[0] = 0 := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hzero)
        exact (Nat.eq_zero_or_pos idx).elim (fun e ↦ by subst e; exact hget) fun hp ↦ by
          have := List.pairwise_iff_getElem.mp hγ'_pw 0 idx (by omega) hidx hp; omega
      have hlist_D : D.colouredRowsList = unshiftRows3B D'.colouredRowsList j := by
        change (unreduceStep rem j D').colouredRowsList = _; rw [hlist_b, ite_eq_left hzero]
      have hadj : D.colouredRowsList[j] + 1 = D.colouredRowsList[j + 1] := by
        have h1 : D.colouredRowsList[j] = D'.colouredRowsList[j + 1] - 1 := by
          simp only [hlist_D, unshiftRows3B, List.getElem_ofFn, le_rfl, ↓reduceIte]
          rw [List.getD_eq_getElem D'.colouredRowsList 0 hj_lt']
        have h2 : D.colouredRowsList[j + 1] = D'.colouredRowsList[j + 1] := by
          simp only [hlist_D, unshiftRows3B, List.getElem_ofFn, Nat.not_succ_le_self, ↓reduceIte]
        have := List.pairwise_iff_getElem.mp hγ'_pw 0 (j + 1) (by omega) hj_lt' (by omega); omega
      have hy : (D.colouredRowsList.getD (j + 1) 0,
          D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow := by
        rw [List.getD_eq_getElem _ _ hj_lt]
        exact (hD.2 (j + 1) hj_lt).mpr ⟨Nat.lt_succ_self j,
          by rw [Nat.add_sub_cancel]; exact hdesc,
          by rw [Nat.add_sub_cancel, List.getD_eq_getElem D.colouredRowsList 0 (by omega)];
             exact hadj⟩
      have hlist_eq : (reduceStep rem j D).colouredRowsList = D'.colouredRowsList := by
        rw [hlist_f, ite_eq_left hy, hlist_D]
        refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
        simp only [shiftRows3B, List.getElem_ofFn]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [hγ'0]
        · simp only [hi0, ↓reduceIte]
          split_ifs with hle
          · rw [List.getD_eq_getElem _ _ (by rw [length_unshiftRows3B]; omega)]
            simp only [unshiftRows3B, List.getElem_ofFn, show i - 1 ≤ j by omega, ↓reduceIte,
              show i - 1 + 1 = i by omega]
            rw [List.getD_eq_getElem D'.colouredRowsList 0 hi₂]
            have := List.pairwise_iff_getElem.mp hγ'_pw 0 i (by omega) hi₂ (by omega); omega
          · simp only [unshiftRows3B, List.getElem_ofFn, show ¬ (i ≤ j) by omega, ↓reduceIte]
      refine eq_of_isPartiallyReduced hD'' hD' ?_ (colouredRows_eq_of_colouredRowsList_eq hlist_eq)
      refine rowLen_injective (funext fun i ↦ ?_)
      rw [hrow_f i]; change (unreduceStep rem j D').interior.rowLen i + _ = _
      rw [hrow_b i, ite_eq_left hzero, ← hlist_D]
      by_cases hm : i ∈ (D.colouredRowsList.take (j + 1)).toFinset
      · obtain ⟨idx, hidx, hidx_le, rfl⟩ := (mem_take_toFinset_iff (by omega)).mp hm
        have hLidx : D.colouredRowsList[idx] = D'.colouredRowsList[idx + 1]'(by omega) - 1 := by
          simp only [hlist_D, unshiftRows3B, List.getElem_ofFn, hidx_le, ↓reduceIte]
          rw [List.getD_eq_getElem D'.colouredRowsList 0 (by omega)]
        have := List.pairwise_iff_getElem.mp hγ'_pw 0 (idx + 1) (by omega) (by omega) (by omega)
        have hadd := D'.green_mem_addables _ (hD'.mem_green_of_le (i := idx + 1) (by omega)
          (by omega))
        have := (isAddable_iff_rowLen.mp hadd).2 D.colouredRowsList[idx] (by omega)
        simp only [hm, ↓reduceIte]; omega
      · simp only [hm, ↓reduceIte, Nat.sub_zero, add_zero]
    · have hγ'0_pos : 0 < D'.colouredRowsList[0] :=
        Nat.pos_of_ne_zero fun hz ↦ hzero (mem_colouredRowsList.mp
          (hz ▸ List.getElem_mem (by omega : 0 < D'.colouredRowsList.length)))
      have hlist_D : D.colouredRowsList = unshiftRows3A D'.colouredRowsList j := by
        change (unreduceStep rem j D').colouredRowsList = _; rw [hlist_b, ite_eq_right hzero]
      have hpos_i : ∀ idx (hidx : idx < D'.colouredRowsList.length), 0 < D'.colouredRowsList[idx] :=
        fun idx hidx ↦ (Nat.eq_zero_or_pos idx).elim (fun e ↦ by subst e; exact hγ'0_pos)
          fun hip ↦ by have := List.pairwise_iff_getElem.mp hγ'_pw 0 idx (by omega) hidx hip; omega
      have hgap : D.colouredRowsList[j] + 1 < D.colouredRowsList[j + 1] := by
        have h1 : D.colouredRowsList[j] = D'.colouredRowsList[j] - 1 := by
          simp only [hlist_D, unshiftRows3A, List.getElem_ofFn, le_rfl, ↓reduceIte]
        have h2 : D.colouredRowsList[j + 1] = D'.colouredRowsList[j + 1] := by
          simp only [hlist_D, unshiftRows3A, List.getElem_ofFn, Nat.not_succ_le_self, ↓reduceIte]
        have := hpos_i j (by omega)
        have := List.pairwise_iff_getElem.mp hγ'_pw j (j + 1) (by omega) hj_lt'
          (Nat.lt_succ_self j); omega
      have hny : (D.colouredRowsList.getD (j + 1) 0,
          D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∉ D.yellow := by
        rw [List.getD_eq_getElem _ _ hj_lt, hD.2 (j + 1) hj_lt, Nat.add_sub_cancel,
          List.getD_eq_getElem D.colouredRowsList 0 (by omega)]; omega
      have hlist_eq : (reduceStep rem j D).colouredRowsList = D'.colouredRowsList := by
        rw [hlist_f, ite_eq_right hny, hlist_D]
        refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
        simp only [shiftRows3A, unshiftRows3A, List.getElem_ofFn]
        split_ifs with hle <;> [ (have := hpos_i i hi₂; omega); rfl ]
      refine eq_of_isPartiallyReduced hD'' hD' ?_ (colouredRows_eq_of_colouredRowsList_eq hlist_eq)
      refine rowLen_injective (funext fun i ↦ ?_)
      rw [hrow_f i]; change (unreduceStep rem j D').interior.rowLen i + _ = _
      rw [hrow_b i, ite_eq_right hzero, ← hlist_D]
      by_cases hm : i ∈ (D.colouredRowsList.take (j + 1)).toFinset
      · obtain ⟨idx, hidx, hidx_le, rfl⟩ := (mem_take_toFinset_iff (by omega)).mp hm
        have hLidx : D.colouredRowsList[idx] = D'.colouredRowsList[idx]'(by omega) - 1 := by
          simp only [hlist_D, unshiftRows3A, List.getElem_ofFn, hidx_le, ↓reduceIte]
        have := hpos_i idx (by omega)
        have hadd := D'.green_mem_addables _ (hD'.mem_green_of_le (i := idx) (by omega) (by omega))
        have := (isAddable_iff_rowLen.mp hadd).2 D.colouredRowsList[idx] (by omega)
        simp only [hm, ↓reduceIte]; omega
      · simp only [hm, ↓reduceIte, Nat.sub_zero, add_zero]
  · rw [unreduceStep_of_lt hdesc, reduceStep_of_lt hdesc]

private lemma colouredRowsList_reduceStep_getD_of_ge {rem : List ℕ} {j : ℕ}
    (hj : j + 1 < rem.length) (hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) {k : ℕ} (hk : j + 1 ≤ k) :
    (reduceStep rem j D).colouredRowsList.getD k 0 = D.colouredRowsList.getD k 0 := by
  obtain ⟨_, hlist⟩ := colouredRowsList_and_rowLen_reduceStep hj hdesc hD
  have hj_lt : j + 1 < D.colouredRowsList.length :=
    (D.length_colouredRowsList.trans hD.1) ▸ hj
  rw [hlist]
  by_cases hk_lt : k < D.colouredRowsList.length
  · split_ifs with hy
    · rw [List.getD_eq_getElem _ _ (by rw [length_shiftRows3B]; exact hk_lt),
        List.getD_eq_getElem _ _ hk_lt]
      simp only [shiftRows3B, List.getElem_ofFn, show k ≠ 0 by omega, ↓reduceIte]
      split_ifs with hle
      · have heq : k = j + 1 := by omega
        subst heq; rw [List.getD_eq_getElem _ _ hj_lt] at hy
        have hadj := ((hD.2 (j + 1) hj_lt).mp hy).2.2
        rw [Nat.add_sub_cancel] at hadj ⊢; exact hadj
      · rfl
    · rw [List.getD_eq_getElem _ _ (by rw [length_shiftRows3A]; exact hk_lt),
        List.getD_eq_getElem _ _ hk_lt]
      simp only [shiftRows3A, List.getElem_ofFn, show ¬ (k ≤ j) by omega, ↓reduceIte]
  · split_ifs
    · rw [List.getD_eq_default _ _ (by rw [length_shiftRows3B]; omega),
        List.getD_eq_default _ _ (by omega)]
    · rw [List.getD_eq_default _ _ (by rw [length_shiftRows3A]; omega),
        List.getD_eq_default _ _ (by omega)]

/-- `reduceStep` preserves `rStat`. -/
theorem rStat_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) :
    (reduceStep rem j D).rStat = D.rStat := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · set D' := reduceStep rem j D
    have hD' := isPartiallyReduced_reduceStep hj hD
    obtain ⟨hrow, _⟩ := colouredRowsList_and_rowLen_reduceStep hj hdesc hD
    have hlen_eq : D'.colouredRowsList.length = D.colouredRowsList.length := by
      rw [D'.length_colouredRowsList, D.length_colouredRowsList, hD'.card_eq, hD.card_eq]
    have hj_lt : j + 1 < D.colouredRowsList.length :=
      (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
    have hj_lt' : j + 1 < D'.colouredRowsList.length := hlen_eq ▸ hj_lt
    have hγ_pw := D.colouredRowsList_pairwise_lt
    set r_piv := D.colouredRowsList[j + 1]
    have hpiv_D : r_piv ∈ D.colouredRows := mem_colouredRowsList.mp (List.getElem_mem hj_lt)
    have hpiv_eq : D'.colouredRowsList[j + 1] = r_piv := by
      have h := colouredRowsList_reduceStep_getD_of_ge hj hdesc hD le_rfl
      rwa [List.getD_eq_getElem _ _ hj_lt', List.getD_eq_getElem _ _ hj_lt] at h
    have hpiv_D' : r_piv ∈ D'.colouredRows :=
      mem_colouredRowsList.mp (hpiv_eq ▸ List.getElem_mem hj_lt')
    have hcol0 : D'.fullDiagram.colLen 0 = D.fullDiagram.colLen 0 := by
      refine eq_of_forall_lt_iff fun r ↦ ?_
      by_cases hr : r ≤ r_piv
      · have := lt_colLen_fullDiagram_of_mem_colouredRows hpiv_D
        have := lt_colLen_fullDiagram_of_mem_colouredRows hpiv_D'
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      · rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
        suffices D'.fullDiagram.rowLen r = D.fullDiagram.rowLen r by rw [this]
        have hgt_j : D.colouredRowsList[j] < r := by
          have := List.pairwise_iff_getElem.mp hγ_pw j (j + 1) (by omega) hj_lt
            (Nat.lt_succ_self j); omega
        have hnR := notMem_take_toFinset_of_gt hγ_pw (j := j) (by omega) hgt_j
        have hcr_iff : r ∈ D'.colouredRows ↔ r ∈ D.colouredRows := by
          rw [← mem_colouredRowsList, ← mem_colouredRowsList, List.mem_iff_getElem,
            List.mem_iff_getElem]
          refine ⟨fun ⟨i, hi, hri⟩ ↦ ?_, fun ⟨i, hi, hri⟩ ↦ ?_⟩
          · subst hri
            have hgt_i : j + 1 < i := by_contra fun hle ↦ by
              have := getElem_le_of_le D'.colouredRowsList_pairwise_lt hi hj_lt'
                (Nat.not_lt.mp hle); omega
            have hi_D : i < D.colouredRowsList.length := hlen_eq ▸ hi
            have heq := colouredRowsList_reduceStep_getD_of_ge hj hdesc hD hgt_i.le
            rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi_D] at heq
            exact ⟨i, hi_D, heq.symm⟩
          · subst hri
            have hgt_i : j + 1 < i := by_contra fun hle ↦ by
              have := getElem_le_of_le hγ_pw hi hj_lt (Nat.not_lt.mp hle); omega
            have hi_D' : i < D'.colouredRowsList.length := hlen_eq.symm ▸ hi
            have heq := colouredRowsList_reduceStep_getD_of_ge hj hdesc hD hgt_i.le
            rw [List.getD_eq_getElem _ _ hi_D', List.getD_eq_getElem _ _ hi] at heq
            exact ⟨i, hi_D', heq⟩
        rw [D'.rowLen_fullDiagram, D.rowLen_fullDiagram,
          show D'.interior.rowLen r = (reduceStep rem j D).interior.rowLen r from rfl, hrow r]
        simp only [hnR, ↓reduceIte, add_zero, hcr_iff]
    have h1 := D.rStat_add_coloured_card; have h2 := D'.rStat_add_coloured_card
    rw [hD.card_eq] at h1; rw [hD'.card_eq, hcol0] at h2; omega
  · rw [reduceStep_of_lt hdesc]

/-- `reduceStep` preserves `cStat`. -/
theorem cStat_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) :
    (reduceStep rem j D).cStat = D.cStat := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · set D' := reduceStep rem j D
    have hD' := isPartiallyReduced_reduceStep hj hD
    obtain ⟨hrow, _⟩ := colouredRowsList_and_rowLen_reduceStep hj hdesc hD
    have hzero_iff := zero_mem_colouredRows_reduceStep_iff hj hdesc hD
    have hj_lt : j + 1 < D.colouredRowsList.length :=
      (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
    have hγ_pw := D.colouredRowsList_pairwise_lt
    have h0_mem_iff : 0 ∈ (D.colouredRowsList.take (j + 1)).toFinset ↔ 0 ∈ D.colouredRows := by
      refine ⟨fun hm ↦ ?_, fun hcr ↦ ?_⟩
      · obtain ⟨i, hi, _, heq⟩ := (mem_take_toFinset_iff (by omega)).mp hm
        exact mem_colouredRowsList.mp (heq ▸ List.getElem_mem hi)
      · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hcr)
        exact (Nat.eq_zero_or_pos i).elim
          (fun e ↦ by
            subst e; exact (mem_take_toFinset_iff (by omega)).mpr ⟨0, hi, Nat.zero_le j, heq⟩)
          fun hip ↦ by have := List.pairwise_iff_getElem.mp hγ_pw 0 i (by omega) hi hip; omega
    have hfull0 : D'.fullDiagram.rowLen 0 =
        D.fullDiagram.rowLen 0 + if 0 ∈ D'.colouredRows then 1 else 0 := by
      rw [D'.rowLen_fullDiagram 0,
        show D'.interior.rowLen 0 = (reduceStep rem j D).interior.rowLen 0 from rfl,
        hrow 0, D.rowLen_fullDiagram 0]
      simp only [h0_mem_iff]
    have hy_card_eq : D.yellow.card = D'.yellow.card +
        if (D.colouredRowsList.getD (j + 1) 0,
          D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow then 1 else 0 := by
      rw [card_yellow_of_isPartiallyReduced hD, card_yellow_of_isPartiallyReduced hD']
      set S₁ := (Finset.range rem.length).filter fun i ↦
        decide (j < i ∧ rem.getD (i - 1) 0 ≥ rem.getD i 0 ∧
          D.colouredRowsList.getD (i - 1) 0 + 1 = D.colouredRowsList.getD i 0)
      set S₂ := (Finset.range rem.length).filter fun i ↦
        decide (j + 1 < i ∧ rem.getD (i - 1) 0 ≥ rem.getD i 0 ∧
          D'.colouredRowsList.getD (i - 1) 0 + 1 = D'.colouredRowsList.getD i 0)
      have hsub : S₂ = S₁.erase (j + 1) := by
        ext i; simp only [S₁, S₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_range,
          decide_eq_true_eq]
        by_cases hgt : j + 1 < i
        · have h1 := colouredRowsList_reduceStep_getD_of_ge hj hdesc hD (k := i - 1) (by omega)
          have h2 := colouredRowsList_reduceStep_getD_of_ge hj hdesc hD (k := i) (by omega)
          rw [h1, h2]; exact ⟨fun ⟨hi, _, hr, hp⟩ ↦ ⟨by omega, hi, by omega, hr, hp⟩,
            fun ⟨_, hi, _, hr, hp⟩ ↦ ⟨hi, hgt, hr, hp⟩⟩
        · simp only [hgt, false_and, and_false, false_iff]; omega
      have hmem_piv : j + 1 ∈ S₁ ↔ (D.colouredRowsList.getD (j + 1) 0,
          D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow := by
        rw [List.getD_eq_getElem _ _ hj_lt]
        simp only [S₁, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, hj,
          Nat.lt_succ_self, Nat.add_sub_cancel, hdesc, true_and,
          List.getD_eq_getElem D.colouredRowsList 0 hj_lt]
        rw [hD.2 (j + 1) hj_lt, Nat.add_sub_cancel]
        simp only [Nat.lt_succ_self, hdesc, true_and]
      rw [hsub]
      by_cases hm : j + 1 ∈ S₁
      · rw [ite_eq_left (hmem_piv.mp hm), (Finset.card_erase_add_one hm).symm]
      · rw [ite_eq_right (fun h ↦ hm (hmem_piv.mpr h)), Finset.erase_eq_of_notMem hm, add_zero]
    have hc1 := D.cStat_add_green_card; have hc2 := D'.cStat_add_green_card
    have hcol1 := D.coloured_card.symm.trans hD.card_eq
    have hcol2 := D'.coloured_card.symm.trans hD'.card_eq
    by_cases hy : (D.colouredRowsList.getD (j + 1) 0,
        D.interior.rowLen (D.colouredRowsList.getD (j + 1) 0)) ∈ D.yellow
    · have hz : 0 ∈ D'.colouredRows := hzero_iff.mpr hy
      simp only [hz, ↓reduceIte] at hfull0; simp only [hy, ↓reduceIte] at hy_card_eq; omega
    · have hz : 0 ∉ D'.colouredRows := fun h ↦ hy (hzero_iff.mp h)
      simp only [hz, ↓reduceIte, add_zero] at hfull0
      simp only [hy, ↓reduceIte, add_zero] at hy_card_eq; omega
  · rw [reduceStep_of_lt hdesc]

/-- `reduceStep` increases `interior.card` by `j + 1` on weak descents and `0` on strict ascents. -/
theorem card_interior_reduceStep {rem : List ℕ} {j : ℕ} (hj : j + 1 < rem.length)
    {D : RemainderDiagram} (hD : D.IsPartiallyReduced rem j) :
    (reduceStep rem j D).interior.card =
      D.interior.card + if rem.getD j 0 ≥ rem.getD (j + 1) 0 then j + 1 else 0 := by
  by_cases hdesc : rem.getD j 0 ≥ rem.getD (j + 1) 0
  · have hcond : j + 1 < rem.length ∧ rem.getD j 0 ≥ rem.getD (j + 1) 0 ∧
        D.IsPartiallyReduced rem j := ⟨hj, hdesc, hD⟩
    have hj_lt : j + 1 < D.colouredRowsList.length :=
      (D.length_colouredRowsList.trans hD.card_eq) ▸ hj
    delta reduceStep; rw [dite_eq_left hcond]; dsimp only
    simp only [hdesc, ↓reduceIte]
    split_ifs <;> rw [interior_mkFromRowList, card_addRows,
      card_take_toFinset D.colouredRowsList_pairwise_lt (by omega)]
  · simp only [hdesc, ↓reduceIte, add_zero, reduceStep_of_lt hdesc]

/-- Single reduction step bundled as an equivalence between `{D // D.IsPartiallyReduced rem j}`
and `{D' // D'.IsPartiallyReduced rem (j + 1)}`. -/
noncomputable def reduceStepEquiv (rem : List ℕ) {j : ℕ} (hj : j + 1 < rem.length) :
    {D : RemainderDiagram // D.IsPartiallyReduced rem j} ≃
      {D' : RemainderDiagram // D'.IsPartiallyReduced rem (j + 1)} where
  toFun D := ⟨reduceStep rem j D.1, isPartiallyReduced_reduceStep hj D.2⟩
  invFun D' := ⟨unreduceStep rem j D'.1, isPartiallyReduced_unreduceStep hj D'.2⟩
  left_inv D := Subtype.ext (unreduceStep_reduceStep hj D.2)
  right_inv D' := Subtype.ext (reduceStep_unreduceStep hj D'.2)

@[simp, grind =] theorem reduceStepEquiv_apply (rem : List ℕ) {j : ℕ} (hj : j + 1 < rem.length)
    (D : {D : RemainderDiagram // D.IsPartiallyReduced rem j}) :
    (reduceStepEquiv rem hj D).1 = reduceStep rem j D.1 := by delta reduceStepEquiv; rfl

@[simp, grind =] theorem reduceStepEquiv_symm_apply (rem : List ℕ) {j : ℕ}
    (hj : j + 1 < rem.length) (D' : {D' : RemainderDiagram // D'.IsPartiallyReduced rem (j + 1)}) :
    ((reduceStepEquiv rem hj).symm D').1 = unreduceStep rem j D'.1 := by delta reduceStepEquiv; rfl

/-! ### Iterated Reduction Equivalence (`reduceDiagramEquiv` & `reducePartitionEquiv`) -/

/-- Iterated reduction up to index `k ≤ rem.length - 1`. -/
noncomputable def reduceUpToEquiv (rem : List ℕ) : (k : ℕ) → (hk : k ≤ rem.length - 1) →
    {D : RemainderDiagram // D.IsPartiallyReduced rem 0} ≃
      {D' : RemainderDiagram // D'.IsPartiallyReduced rem k}
  | 0, _ => Equiv.refl _
  | k + 1, hk => (reduceUpToEquiv rem k (by omega)).trans (reduceStepEquiv rem (by omega))

private lemma val_reduceUpToEquiv_eq_foldl (rem : List ℕ) (k : ℕ) (hk : k ≤ rem.length - 1)
    (D : {D : RemainderDiagram // D.IsPartiallyReduced rem 0}) :
    (reduceUpToEquiv rem k hk D).1 =
      (List.range k).foldl (fun acc j ↦ reduceStep rem j acc) D.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
    simp only [reduceUpToEquiv, Equiv.trans_apply, reduceStepEquiv_apply]

private lemma val_reduceUpToEquiv_symm_eq_foldl (rem : List ℕ) (k : ℕ) (hk : k ≤ rem.length - 1)
    (D' : {D' : RemainderDiagram // D'.IsPartiallyReduced rem k}) :
    ((reduceUpToEquiv rem k hk).symm D').1 =
      (List.range k).reverse.foldl (fun acc j ↦ unreduceStep rem j acc) D'.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    simp only [reduceUpToEquiv, Equiv.symm_trans_apply]
    rw [ih (by omega), reduceStepEquiv_symm_apply]

private lemma stats_reduceUpToEquiv (rem : List ℕ) (k : ℕ) (hk : k ≤ rem.length - 1)
    (D : {D : RemainderDiagram // D.IsPartiallyReduced rem 0}) :
    (reduceUpToEquiv rem k hk D).1.rStat = D.1.rStat ∧
      (reduceUpToEquiv rem k hk D).1.cStat = D.1.cStat ∧
      (reduceUpToEquiv rem k hk D).1.interior.card = D.1.interior.card + wmajK k rem := by
  induction k with
  | zero => simp [reduceUpToEquiv]
  | succ k ih =>
    have hk_lt : k + 1 < rem.length := by omega
    have hk_le : k ≤ rem.length - 1 := by omega
    obtain ⟨ihr, ihc, ihk⟩ := ih hk_le
    simp only [reduceUpToEquiv, Equiv.trans_apply, reduceStepEquiv_apply]
    exact ⟨(rStat_reduceStep hk_lt (reduceUpToEquiv rem k hk_le D).2).trans ihr,
      (cStat_reduceStep hk_lt (reduceUpToEquiv rem k hk_le D).2).trans ihc,
      by rw [card_interior_reduceStep hk_lt (reduceUpToEquiv rem k hk_le D).2,
           ihk, wmajK_succ_of_lt hk_lt, add_assoc]⟩

private lemma val_reduceUpToEquiv_of_pairwise_lt {rem : List ℕ} (hinc : rem.Pairwise (· < ·))
    (k : ℕ) (hk : k ≤ rem.length - 1)
    (D : {D : RemainderDiagram // D.IsPartiallyReduced rem 0}) :
    (reduceUpToEquiv rem k hk D).1 = D.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k + 1 < rem.length := by omega
    have hlt := List.pairwise_iff_getElem.mp hinc k (k + 1) (by omega) hk_lt (Nat.lt_succ_self k)
    have hasc : ¬ (rem.getD k 0 ≥ rem.getD (k + 1) 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk_lt]; omega
    simp only [reduceUpToEquiv, Equiv.trans_apply, reduceStepEquiv_apply]
    rw [reduceStep_of_lt hasc, ih (by omega)]

/-- Full diagram-reduction equivalence between remainder diagrams compatible with `rem` and
yellow-free remainder diagrams with `rem.length` coloured cells. -/
noncomputable def reduceDiagramEquiv (rem : List ℕ) :
    {D : RemainderDiagram // D.IsCompatible rem} ≃
      {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length} :=
  ((Equiv.subtypeEquivRight fun D ↦ (isPartiallyReduced_zero_iff D rem).symm).trans
    (reduceUpToEquiv rem (rem.length - 1) le_rfl)).trans
    (Equiv.subtypeEquivRight fun D' ↦ isPartiallyReduced_length_sub_one_iff D' rem)

/-- Forward evaluation of `reduceDiagramEquiv` as left fold of `reduceStep`. -/
theorem val_reduceDiagramEquiv_eq_foldl (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (reduceDiagramEquiv rem D).1 =
      (List.range (rem.length - 1)).foldl (fun acc j ↦ reduceStep rem j acc) D.1 := by
  delta reduceDiagramEquiv; simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact val_reduceUpToEquiv_eq_foldl rem (rem.length - 1) le_rfl ⟨D.1, D.2⟩

/-- Inverse evaluation of `(reduceDiagramEquiv rem).symm` as reverse fold of `unreduceStep`. -/
theorem val_reduceDiagramEquiv_symm_eq_foldl (rem : List ℕ)
    (D' : {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length}) :
    ((reduceDiagramEquiv rem).symm D').1 =
      (List.range (rem.length - 1)).reverse.foldl (fun acc j ↦ unreduceStep rem j acc) D'.1 := by
  delta reduceDiagramEquiv; simp only [Equiv.symm_trans_apply]
  have h1 : ((Equiv.subtypeEquivRight fun X ↦
      isPartiallyReduced_length_sub_one_iff X rem).symm D') =
      ⟨D'.1, (isPartiallyReduced_length_sub_one_iff D'.1 rem).mpr D'.2⟩ := rfl
  rw [h1]; change ((reduceUpToEquiv rem (rem.length - 1) le_rfl).symm _).1 = _
  exact val_reduceUpToEquiv_symm_eq_foldl rem (rem.length - 1) le_rfl _

/-- `reduceDiagramEquiv` preserves `rStat`. -/
@[simp, grind =] theorem rStat_reduceDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (reduceDiagramEquiv rem D).1.rStat = D.1.rStat := by
  delta reduceDiagramEquiv; simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact (stats_reduceUpToEquiv rem (rem.length - 1) le_rfl ⟨D.1, D.2⟩).1

/-- `reduceDiagramEquiv` preserves `cStat`. -/
@[simp, grind =] theorem cStat_reduceDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (reduceDiagramEquiv rem D).1.cStat = D.1.cStat := by
  delta reduceDiagramEquiv; simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact (stats_reduceUpToEquiv rem (rem.length - 1) le_rfl ⟨D.1, D.2⟩).2.1

/-- `reduceDiagramEquiv` increases `interior.card` by `wmaj rem`. -/
@[simp, grind =] theorem card_interior_reduceDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (reduceDiagramEquiv rem D).1.interior.card = D.1.interior.card + wmaj rem := by
  delta reduceDiagramEquiv; simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  simpa [wmajK_length_sub_one] using
    (stats_reduceUpToEquiv rem (rem.length - 1) le_rfl ⟨D.1, D.2⟩).2.2

/-- `(reduceDiagramEquiv rem).symm` preserves `rStat`. -/
@[simp, grind =] theorem rStat_reduceDiagramEquiv_symm (rem : List ℕ)
    (D' : {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length}) :
    ((reduceDiagramEquiv rem).symm D').1.rStat = D'.1.rStat := by
  have h := rStat_reduceDiagramEquiv rem ((reduceDiagramEquiv rem).symm D')
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- `(reduceDiagramEquiv rem).symm` preserves `cStat`. -/
@[simp, grind =] theorem cStat_reduceDiagramEquiv_symm (rem : List ℕ)
    (D' : {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length}) :
    ((reduceDiagramEquiv rem).symm D').1.cStat = D'.1.cStat := by
  have h := cStat_reduceDiagramEquiv rem ((reduceDiagramEquiv rem).symm D')
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- `(reduceDiagramEquiv rem).symm` decreases `interior.card` by `wmaj rem`. -/
theorem card_interior_reduceDiagramEquiv_symm_add_wmaj (rem : List ℕ)
    (D' : {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length}) :
    ((reduceDiagramEquiv rem).symm D').1.interior.card + wmaj rem = D'.1.interior.card := by
  have h := card_interior_reduceDiagramEquiv rem ((reduceDiagramEquiv rem).symm D')
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- When `rem` is strictly increasing, `reduceDiagramEquiv rem` is the identity on diagrams. -/
theorem val_reduceDiagramEquiv_of_pairwise_lt {rem : List ℕ} (hinc : rem.Pairwise (· < ·))
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (reduceDiagramEquiv rem D).1 = D.1 := by
  delta reduceDiagramEquiv; simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact val_reduceUpToEquiv_of_pairwise_lt hinc (rem.length - 1) le_rfl ⟨D.1, D.2⟩

/-- When `rem` is strictly increasing, `(reduceDiagramEquiv rem).symm` is the identity on
diagrams. -/
theorem val_reduceDiagramEquiv_symm_of_pairwise_lt {rem : List ℕ} (hinc : rem.Pairwise (· < ·))
    (D' : {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length}) :
    ((reduceDiagramEquiv rem).symm D').1 = D'.1 := by
  have h := val_reduceDiagramEquiv_of_pairwise_lt hinc ((reduceDiagramEquiv rem).symm D')
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Partition-to-yellow-free-diagram bijection for fixed size `n` and remainder sequence `rem`. -/
noncomputable def reducePartitionEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s) :
    {lam : Nat.Partition n // remSeq s lam = rem} ≃
      {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length ∧
        s * D'.interior.card + rem.sum = n + s * wmaj rem} :=
  (compatibleRemainderDiagramEquiv hs rem hpos hlt).trans
    { toFun := fun D ↦
        let D' := reduceDiagramEquiv rem ⟨D.1, D.2.1⟩
        ⟨D'.1, D'.2.1, D'.2.2, by
          have hc := card_interior_reduceDiagramEquiv rem ⟨D.1, D.2.1⟩; dsimp only at hc
          change s * D'.1.interior.card + rem.sum = n + s * wmaj rem
          rw [hc, mul_add]; have := D.2.2; omega⟩
      invFun := fun D' ↦
        let D := (reduceDiagramEquiv rem).symm ⟨D'.1, D'.2.1, D'.2.2.1⟩
        ⟨D.1, D.2, by
          have hc := card_interior_reduceDiagramEquiv_symm_add_wmaj rem ⟨D'.1, D'.2.1, D'.2.2.1⟩
          dsimp only at hc; change s * D.1.interior.card + rem.sum = n
          have : s * D'.1.interior.card = s * D.1.interior.card + s * wmaj rem := by
            rw [← hc, mul_add]
          have := D'.2.2.2; omega⟩
      left_inv := fun D ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((reduceDiagramEquiv rem).symm_apply_apply ⟨D.1, D.2.1⟩)
      right_inv := fun D' ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val
          ((reduceDiagramEquiv rem).apply_symm_apply ⟨D'.1, D'.2.1, D'.2.2.1⟩) }

/-- `reducePartitionEquiv` sends `partDivCount s` to `rStat`. -/
@[simp, grind =] theorem rStat_reducePartitionEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s)
    (lam : {lam : Nat.Partition n // remSeq s lam = rem}) :
    (reducePartitionEquiv hs rem hpos hlt lam).1.rStat = partDivCount s lam.1 := by
  delta reducePartitionEquiv; simp only [Equiv.trans_apply]
  change (reduceDiagramEquiv rem _).1.rStat = _
  rw [rStat_reduceDiagramEquiv, compatibleRemainderDiagramEquiv_apply, rStat_ofPartition]

/-- `reducePartitionEquiv` sends `sCellCount s` to `cStat`. -/
@[simp, grind =] theorem cStat_reducePartitionEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s)
    (lam : {lam : Nat.Partition n // remSeq s lam = rem}) :
    (reducePartitionEquiv hs rem hpos hlt lam).1.cStat = sCellCount s lam.1 := by
  delta reducePartitionEquiv; simp only [Equiv.trans_apply]
  change (reduceDiagramEquiv rem _).1.cStat = _
  rw [cStat_reduceDiagramEquiv, compatibleRemainderDiagramEquiv_apply, cStat_ofPartition]

/-- `reducePartitionEquiv` increases `(sReduceYD s lam).card` by `wmaj rem`. -/
@[simp, grind =] theorem card_interior_reducePartitionEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s)
    (lam : {lam : Nat.Partition n // remSeq s lam = rem}) :
    (reducePartitionEquiv hs rem hpos hlt lam).1.interior.card =
      (sReduceYD s lam.1).card + wmaj rem := by
  delta reducePartitionEquiv; simp only [Equiv.trans_apply]
  change (reduceDiagramEquiv rem _).1.interior.card = _
  rw [card_interior_reduceDiagramEquiv, compatibleRemainderDiagramEquiv_apply, interior_ofPartition]

/-- Bijection over all sized partitions with remainder sequence `rem` and yellow-free remainder
diagrams with `rem.length` coloured cells. -/
noncomputable def reducePartitionSigmaEquiv {s : ℕ} (hs : 0 < s) (rem : List ℕ)
    (hpos : ∀ r ∈ rem, 0 < r) (hlt : ∀ r ∈ rem, r < s) :
    (Σ n : ℕ, {lam : Nat.Partition n // remSeq s lam = rem}) ≃
      {D' : RemainderDiagram // D'.yellow = ∅ ∧ D'.coloured.card = rem.length} where
  toFun p :=
    reduceDiagramEquiv rem ⟨ofPartition s p.2.1,
      by have hc := isCompatible_ofPartition s p.2.1; rwa [p.2.2] at hc⟩
  invFun D' :=
    let D := (reduceDiagramEquiv rem).symm D'
    ⟨s * D.1.interior.card + rem.sum,
      blowUpInsert hs D.1 rem D.2.card_eq.symm hpos hlt D.2.isRowCompatible,
      remSeq_blowUpInsert hs D.1 rem D.2.card_eq.symm hpos hlt D.2.isRowCompatible⟩
  left_inv := by
    rintro ⟨n, lam, rfl⟩; dsimp only
    set D := (reduceDiagramEquiv (remSeq s lam)).symm
      (reduceDiagramEquiv (remSeq s lam) ⟨ofPartition s lam, isCompatible_ofPartition s lam⟩)
    have hD1 : D.1 = ofPartition s lam :=
      congrArg Subtype.val ((reduceDiagramEquiv (remSeq s lam)).symm_apply_apply _)
    have hsigma : ∀ {a b : ℕ} (hab : a = b) (x : {μ : Nat.Partition a // remSeq s μ = remSeq s lam})
        (y : {μ : Nat.Partition b // remSeq s μ = remSeq s lam}),
        Equiv.cast (congrArg Nat.Partition hab) x.1 = y.1 →
        (⟨a, x⟩ : Σ m : ℕ, {μ : Nat.Partition m // remSeq s μ = remSeq s lam}) = ⟨b, y⟩ := by
      intro a b hab x y hxy; subst hab; exact congrArg (Sigma.mk a) (Subtype.ext hxy)
    have hgen : ∀ (X : RemainderDiagram) (hX : X.IsCompatible (remSeq s lam)),
        X = ofPartition s lam →
        (⟨s * X.interior.card + (remSeq s lam).sum,
          blowUpInsert hs X (remSeq s lam) hX.card_eq.symm (fun _ hr ↦ pos_of_mem_remSeq hr)
            (fun _ hr ↦ lt_of_mem_remSeq hs hr) hX.isRowCompatible,
          remSeq_blowUpInsert hs X (remSeq s lam) hX.card_eq.symm
            (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
            hX.isRowCompatible⟩ :
          Σ m : ℕ, {μ : Nat.Partition m // remSeq s μ = remSeq s lam}) = ⟨n, lam, rfl⟩ := by
      rintro _ hX rfl
      exact hsigma (mul_interior_card_ofPartition_add_sum_remSeq s lam) _ _
        (blowUpInsert_ofPartition hs lam)
    exact hgen D.1 D.2 hD1
  right_inv D' := by
    dsimp only
    set D := (reduceDiagramEquiv rem).symm D'
    have hof : ofPartition s
        (blowUpInsert hs D.1 rem D.2.card_eq.symm hpos hlt D.2.isRowCompatible) = D.1 :=
      ofPartition_blowUpInsert hs D.1 rem hpos hlt D.2
    have hcompat_b : (ofPartition s
        (blowUpInsert hs D.1 rem D.2.card_eq.symm hpos hlt D.2.isRowCompatible)).IsCompatible
          rem := by
      have hc := isCompatible_ofPartition s
        (blowUpInsert hs D.1 rem D.2.card_eq.symm hpos hlt D.2.isRowCompatible)
      rwa [remSeq_blowUpInsert] at hc
    have hsub : (⟨ofPartition s
        (blowUpInsert hs D.1 rem D.2.card_eq.symm hpos hlt D.2.isRowCompatible), hcompat_b⟩ :
        {X : RemainderDiagram // X.IsCompatible rem}) = D := Subtype.ext hof
    rw [hsub]; exact (reduceDiagramEquiv rem).apply_symm_apply D'

end RemainderDiagram

end Papers.arxiv_2407_16043
