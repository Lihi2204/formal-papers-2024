module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18058.AdmissibleTableaux
public import Papers.arxiv_2412_18058.ColorTour

/-!
# Canonical Cycles for the Indiscrete Cycle Type

Formalizes Section 3.2 (Construction 3.4, Lemma 3.5, and Corollary 3.6) of `arXiv:2412.18058v1`
under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.canonicalCycle`, `Papers.arxiv_2412_18058.canonicalCycleTableau`:
  canonical $n$-cycle $\sigma \in S_n$ and standard Young tableau
  $P = \sigma \cdot T_\lambda^\uparrow$ for any shape $\lambda \in \mathcal{B}_{(n)}$ (`0 < n`).
- `Papers.arxiv_2412_18058.canonicalCycle_mem_conjClass`,
  `Papers.arxiv_2412_18058.rsk_canonicalCycle`,
  `Papers.arxiv_2412_18058.rskShape_canonicalCycle`,
  `Papers.arxiv_2412_18058.map_revColWord_canonicalCycleTableau`,
  `Papers.arxiv_2412_18058.canonicalCycle_spec`: Lemma 3.5.
- `Papers.arxiv_2412_18058.attainableShapes_indiscrete`: Corollary 3.6
  ($\mathcal{S}_{(n)} = \mathcal{B}_{(n)}$ for all $n > 0$).

## Source correspondence

Formalizes Section 3.2 (`main.tex:603-694`) of `arXiv:2412.18058v1`:

- Construction 3.4 (`main.tex:603-642`): `canonicalCycle`, `canonicalCycleTableau`.
- `\label{lemma:canonical cycle}` (`main.tex:644-690`): `rsk_canonicalCycle`,
  `rskShape_canonicalCycle`, `map_revColWord_canonicalCycleTableau`, `canonicalCycle_spec`.
- Corollary 3.6 (`main.tex:692-694`): `attainableShapes_indiscrete`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Construction 3.4, Lemma 3.5, and Corollary 3.6 -/

/-- The canonical cycle $\sigma \in S_n$ of shape `lam` (Construction 3.4). -/
noncomputable def canonicalCycle {n : ℕ} (lam : n.Partition) : Equiv.Perm (Fin n) :=
  ((colReverse (StandardYoungTableau.colSuperstandard
      (YoungDiagram.ofPartition lam)).toTableau).trans
    (finCongr (YoungDiagram.card_ofPartition lam))).permCongr
      (colorCellCycle (YoungDiagram.ofPartition lam) Finset.univ)⁻¹

/-- Defining equation for `canonicalCycle`. -/
theorem canonicalCycle_def {n : ℕ} (lam : n.Partition) : canonicalCycle lam =
    ((colReverse (StandardYoungTableau.colSuperstandard
        (YoungDiagram.ofPartition lam)).toTableau).trans
      (finCongr (YoungDiagram.card_ofPartition lam))).permCongr
        (colorCellCycle (YoungDiagram.ofPartition lam) Finset.univ)⁻¹ := by rfl

/-- Evaluating `relabelOfCard _ (canonicalCycle lam) (colReverse T_λ)` moves entries along arrows.
-/
@[simp, grind =] theorem relabelOfCard_canonicalCycle_apply {n : ℕ} (lam : n.Partition)
    (c : ↥(YoungDiagram.ofPartition lam).cells) :
    relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
      (colReverse (StandardYoungTableau.colSuperstandard
        (YoungDiagram.ofPartition lam)).toTableau) c =
      colReverse (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau
        ((colorCellCycle (YoungDiagram.ofPartition lam) Finset.univ)⁻¹ c) :=
  relabelOfCard_permCongr_apply _ _ _ c

/-- For `0 < n`, `canonicalCycle lam` is a single `n`-cycle (`∈ conjClass (indiscrete n)`). -/
theorem canonicalCycle_mem_conjClass {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    canonicalCycle lam ∈ conjClass (Nat.Partition.indiscrete n) := by
  let μ := YoungDiagram.ofPartition lam
  have hcard : μ.cells.card = n := YoungDiagram.card_ofPartition lam
  rw [mem_conjClass_iff, Nat.Partition.indiscrete_parts hn.ne', canonicalCycle_def,
    Equiv.Perm.fullCycleType_permCongr, Equiv.Perm.fullCycleType_inv]
  have hlen : 0 < (colorTour μ Finset.univ).length := by
    rw [length_colorTour, Finset.card_univ, Fintype.card_coe, hcard]; exact hn
  let x₀ := (colorTour μ Finset.univ)[0]'hlen
  have hsame : ∀ y : ↥μ.cells, (colorCellCycle μ Finset.univ).SameCycle x₀ y := fun y ↦ by
    obtain ⟨k, hk, hy⟩ := List.getElem_of_mem (mem_colorTour.mpr (Finset.mem_univ y))
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, colorCellCycle_def,
      List.formPerm_pow_apply_getElem _ (nodup_colorTour μ Finset.univ) k 0 hlen]
    exact (congrArg (colorTour μ Finset.univ).get
      (Fin.ext (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hk))).trans hy
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle _ hsame, Fintype.card_coe, hcard]

private theorem card_le_colLen_mul_rowLen (μ : YoungDiagram) :
    μ.card ≤ μ.colLen 0 * μ.rowLen 0 := by
  rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
  simpa using Finset.sum_le_card_nsmul (Finset.range (μ.colLen 0)) μ.rowLen (μ.rowLen 0)
    fun i _ ↦ μ.rowLen_anti 0 i (Nat.zero_le _)

private theorem colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
  simpa using Finset.card_nsmul_le_sum (Finset.range (μ.colLen 0)) μ.rowLen 1 fun i hi ↦
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))

private theorem rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  simpa using colLen_zero_le_card μ.transpose

private theorem colorColCells_univ (μ : YoungDiagram) (j : ℕ) :
    colorColCells μ Finset.univ j = (List.finRange (μ.colLen j)).map fun r ↦
      (⟨(r.val, j), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩ : ↥μ.cells) := by
  rw [colorColCells_def]; simp

private theorem length_colorColCells_univ (μ : YoungDiagram) (j : ℕ) :
    (colorColCells μ Finset.univ j).length = μ.colLen j := by rw [colorColCells_univ]; simp

private theorem getElem_colorColCells_univ (μ : YoungDiagram) (j r : ℕ)
    (hr : r < (colorColCells μ Finset.univ j).length) :
    (colorColCells μ Finset.univ j)[r]'hr = ⟨(r, j),
      YoungDiagram.mem_iff_lt_colLen.mpr (by rwa [length_colorColCells_univ] at hr)⟩ := by
  apply Subtype.ext; have hv : ((colorColCells μ Finset.univ j)[r]'hr).1 = (r, j) := by
    simp only [colorColCells_univ, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  exact hv

private theorem isSlashedCol_univ_iff {μ : YoungDiagram} {j : ℕ} :
    IsSlashedCol μ Finset.univ j ↔ 2 ≤ μ.colLen j ∧ j + 1 < μ.rowLen 0 := by
  rw [isSlashedCol_iff, length_colorColCells_univ]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j', hj', hne⟩ ↦ ?_, fun hlt ↦ ⟨j + 1, by omega, ?_⟩⟩
  · by_contra hge; exact hne (colorColCells_eq_nil_of_le (by omega))
  · intro h; have hlen := congrArg List.length h; rw [length_colorColCells_univ] at hlen
    simp at hlen
    exact absurd (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
      (by omega)

private theorem indiscrete_box_bounds {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    (YoungDiagram.ofPartition lam).colLen 0 ≤
      (if n = 1 then 1 else if n = 2 then 2 else n - 1) ∧
    (YoungDiagram.ofPartition lam).rowLen 0 ≤ (if n = 1 then 1 else n - 1) := by
  obtain ⟨hc, hr⟩ := mem_boundingBox_iff.mp hlam
  rw [boundingRowBound_apply, Nat.Partition.indiscrete_parts hn.ne'] at hc
  rw [boundingColBound_apply, Nat.Partition.indiscrete_parts hn.ne'] at hr
  rcases n with _ | _ | _ | n
  · omega
  · exact ⟨hc, hr⟩
  · exact ⟨hc, hr⟩
  · refine ⟨hc.trans_eq ?_, hr.trans_eq ?_⟩
    · simp only [Multiset.card_singleton, Multiset.count_singleton, Multiset.mem_singleton,
        show (2 : ℕ) ≠ n + 3 by omega, show (1 : ℕ) ≠ n + 3 by omega,
        show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega, ↓reduceIte]; omega
    · simp only [Multiset.card_singleton, Multiset.count_singleton,
        show (1 : ℕ) ≠ n + 3 by omega, show n + 3 ≠ 1 by omega, ↓reduceIte]; omega

private theorem canonicalCycle_standard_aux {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    (∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ YoungDiagram.ofPartition lam),
      relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
          (colReverse (StandardYoungTableau.colSuperstandard
            (YoungDiagram.ofPartition lam)).toTableau)
          ⟨(i, j₁), (YoungDiagram.ofPartition lam).up_left_mem le_rfl hj.le hc⟩ <
        relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
          (colReverse (StandardYoungTableau.colSuperstandard
            (YoungDiagram.ofPartition lam)).toTableau) ⟨(i, j₂), hc⟩) ∧
    (∀ ⦃i₁ i₂ j : ℕ⦄ (hi : i₁ < i₂) (hc : (i₂, j) ∈ YoungDiagram.ofPartition lam),
      relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
          (colReverse (StandardYoungTableau.colSuperstandard
            (YoungDiagram.ofPartition lam)).toTableau)
          ⟨(i₁, j), (YoungDiagram.ofPartition lam).up_left_mem hi.le le_rfl hc⟩ <
        relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
          (colReverse (StandardYoungTableau.colSuperstandard
            (YoungDiagram.ofPartition lam)).toTableau) ⟨(i₂, j), hc⟩) := by
  let μ := YoungDiagram.ofPartition lam
  have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
  let Q := StandardYoungTableau.colSuperstandard μ
  let τ := colorCellCycle μ Finset.univ
  obtain ⟨hbox_c, hbox_r⟩ := indiscrete_box_bounds hn hlam
  have hcol_lt : ∀ {c₁ c₂ : ↥μ.cells}, c₁.1.2 < c₂.1.2 →
      colReverse Q.toTableau c₁ < colReverse Q.toTableau c₂ := fun h ↦ by
    simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
    exact colSuperstandard_lt_of_snd_lt h
  have htour_ne : colorTour μ Finset.univ ≠ [] := fun h ↦ by
    have := congrArg List.length h
    rw [length_colorTour, Finset.card_univ, Fintype.card_coe] at this
    exact absurd (hcard.symm.trans this) hn.ne'
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · have hsub : Subsingleton ↥μ.cells :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe]; exact hcard.le)
    refine ⟨fun i j₁ j₂ hj hc ↦ ?_, fun i₁ i₂ j hi hc ↦ ?_⟩
    · exfalso; exact hj.ne (congrArg (fun c : ↥μ.cells ↦ c.1.2)
        (Subsingleton.elim ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hc⟩ ⟨(i, j₂), hc⟩))
    · exfalso; exact hi.ne (congrArg (fun c : ↥μ.cells ↦ c.1.1)
        (Subsingleton.elim ⟨(i₁, j), μ.up_left_mem hi.le le_rfl hc⟩ ⟨(i₂, j), hc⟩))
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
  · have hr0 : μ.rowLen 0 ≤ 1 := hbox_r
    have hc0_eq : μ.colLen 0 = 2 :=
      (YoungDiagram.card_eq_colLen_of_rowLen_le_one hr0).symm.trans hcard
    refine ⟨fun i j₁ j₂ hj hc ↦ ?_, fun i₁ i₂ j hi hc ↦ ?_⟩
    · have := (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      omega
    · have hj0 : j < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i₂ (Nat.zero_le _))
      obtain rfl : j = 0 := by omega
      have hi₂ : i₂ < 2 := hc0_eq ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
      obtain rfl : i₁ = 0 := by omega
      obtain rfl : i₂ = 1 := by omega
      simp only [relabelOfCard_canonicalCycle_apply]
      have hne_self : ∀ u : ↥μ.cells, τ⁻¹ u ≠ u := fun u hfix ↦ by
        have hlen2 : (colorTour μ Finset.univ).length = 2 := by
          rw [length_colorTour, Finset.card_univ, Fintype.card_coe]; exact hcard
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_colorTour.mpr (Finset.mem_univ u))
        have hstep := colorCellCycle_apply_getElem μ Finset.univ k (by rwa [length_colorTour] at hk)
        have hfix' : τ ((colorTour μ Finset.univ)[k]'hk) = (colorTour μ Finset.univ)[k]'hk :=
          (τ.symm_apply_eq.mp hfix).symm
        have heq := hfix'.symm.trans hstep
        have hinj := (List.nodup_iff_injective_get.mp (nodup_colorTour μ Finset.univ)) heq
        have hkv := congrArg Fin.val hinj; dsimp only at hkv
        rw [Finset.card_univ, Fintype.card_coe, show μ.cells.card = 2 from hcard] at hkv
        omega
      have heq_two : ∀ u : ↥μ.cells, u = ⟨(0, 0), μ.up_left_mem (by omega) le_rfl hc⟩ ∨
          u = ⟨(1, 0), hc⟩ := fun ⟨⟨r, c⟩, hrc⟩ ↦ by
        have hc0 : c = 0 := by
          have := (YoungDiagram.mem_iff_lt_rowLen.mp hrc).trans_le
            (μ.rowLen_anti 0 r (Nat.zero_le _))
          omega
        subst hc0; have hr2 : r < 2 := hc0_eq ▸ YoungDiagram.mem_iff_lt_colLen.mp hrc
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      have h0 : τ⁻¹ ⟨(0, 0), μ.up_left_mem (by omega) le_rfl hc⟩ = ⟨(1, 0), hc⟩ :=
        (heq_two _).resolve_left (hne_self _)
      have h1 : τ⁻¹ ⟨(1, 0), hc⟩ = ⟨(0, 0), μ.up_left_mem (by omega) le_rfl hc⟩ :=
        (heq_two _).resolve_right (hne_self _)
      change colReverse Q.toTableau (τ⁻¹ _) < colReverse Q.toTableau (τ⁻¹ _)
      rw [h0, h1]; exact colReverse_col_anti Q (by decide) hc
  · have hc0_le : μ.colLen 0 ≤ n - 1 := hbox_c.trans_eq (by split_ifs <;> omega)
    have hr0_le : μ.rowLen 0 ≤ n - 1 := hbox_r.trans_eq (by split_ifs <;> omega)
    have hmul : n ≤ μ.colLen 0 * μ.rowLen 0 := hcard ▸ card_le_colLen_mul_rowLen μ
    have hk2 : 2 ≤ μ.rowLen 0 := by
      by_contra hlt; have := μ.card_eq_colLen_of_rowLen_le_one (by omega); omega
    have hc2 : 2 ≤ μ.colLen 0 := by
      by_contra hlt; have := μ.card_eq_rowLen_of_colLen_le_one (by omega); omega
    let k := μ.rowLen 0
    have hcol_ne : ∀ {j : ℕ}, j < k → colorColCells μ Finset.univ j ≠ [] := fun {j} hj h ↦ by
      have hlen := congrArg List.length h; rw [length_colorColCells_univ] at hlen; simp at hlen
      exact absurd (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
        (by omega)
    have hlast_univ : ∀ {j : ℕ} (hne : colorColCells μ Finset.univ j ≠ []),
        (colorColCells μ Finset.univ j).getLast hne = ⟨(μ.colLen j - 1, j),
          YoungDiagram.mem_iff_lt_colLen.mpr (by
            have := List.length_pos_iff.mpr hne
            rw [length_colorColCells_univ] at this; omega)⟩ := by
      intro j hne; apply Subtype.ext
      have hv : ((colorColCells μ Finset.univ j).getLast hne).1 = (μ.colLen j - 1, j) := by
        rw [List.getLast_eq_getElem, getElem_colorColCells_univ]; dsimp only
        rw [length_colorColCells_univ]
      exact hv
    have hP00 : ∀ (h00 : (0, 0) ∈ μ),
        colReverse Q.toTableau (τ⁻¹ ⟨(0, 0), h00⟩) = ⟨0, hcard ▸ hn⟩ := by
      intro h00
      have hsl0 : IsSlashedCol μ Finset.univ 0 := isSlashedCol_univ_iff.mpr ⟨hc2, by omega⟩
      have ht := colorCellCycle_inv_top_first (hcol_ne (by omega : 0 < k))
        (by intro j hj; omega) htour_ne
      rw [getLast_colorTour_of_first_slashed hsl0 (by intro j hj; omega) htour_ne,
        getElem_colorColCells_univ, hlast_univ] at ht
      change colReverse Q.toTableau ((colorCellCycle μ Finset.univ)⁻¹ _) = _
      rw [ht]; apply Fin.ext
      rw [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply,
        StandardYoungTableau.colSuperstandard_apply_val]
      dsimp only; rw [show μ.colLen 0 - 1 - (μ.colLen 0 - 1) = 0 by omega, Prod.swap_prod_mk,
        YoungDiagram.readingIndex_zero]
    have hP00_lt : ∀ (h00 : (0, 0) ∈ μ) (d : ↥μ.cells), d.1 ≠ (0, 0) →
        colReverse Q.toTableau (τ⁻¹ ⟨(0, 0), h00⟩) < colReverse Q.toTableau (τ⁻¹ d) := by
      intro h00 d hd; rw [hP00 h00]
      refine Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hd ?_)
      have heq : colReverse Q.toTableau (τ⁻¹ d) = colReverse Q.toTableau (τ⁻¹ ⟨(0, 0), h00⟩) :=
        (Fin.ext h0).trans (hP00 h00).symm
      exact congrArg Subtype.val (τ.symm.injective ((colReverse Q.toTableau).injective heq))
    have hinv_top : ∀ {j : ℕ} (hj0 : 0 < j) (h0j : (0, j) ∈ μ),
        (τ⁻¹ ⟨(0, j), h0j⟩).1.2 = j - 1 := by
      intro j hj0 h0j
      have hjk : j < k := YoungDiagram.mem_iff_lt_rowLen.mp h0j
      have ht := colorCellCycle_inv_top_of_prev (μ := μ) (S := Finset.univ) (j₁ := j - 1) (j₂ := j)
        (by omega) (hcol_ne (by omega)) (hcol_ne hjk) (by intro m hm₁ hm₂; omega)
      rw [getElem_colorColCells_univ] at ht; change ((colorCellCycle μ Finset.univ)⁻¹ _).1.2 = _
      rw [ht]; exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
    have hinv_unsl : ∀ {i j : ℕ} (hi0 : 0 < i) (hc : (i, j) ∈ μ)
        (hnot_sl : ¬ (j + 1 < k ∧ i = μ.colLen j - 1)),
        let m := if j + 1 < k then μ.colLen j - 1 else μ.colLen j
        ∃ hm : spiralPredIndex m i < μ.colLen j,
          τ⁻¹ ⟨(i, j), hc⟩ = ⟨(spiralPredIndex m i, j), YoungDiagram.mem_iff_lt_colLen.mpr hm⟩ := by
      intro i j hi0 hc hnot_sl m
      have hi_c : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
      have hi_u : i < m := by simp only [m]; split_ifs <;> omega
      have hsp_lt : spiralPredIndex m i < m := spiralPredIndex_lt hi0 hi_u
      have hm_le : m ≤ μ.colLen j := by simp only [m]; split_ifs <;> omega
      refine ⟨hsp_lt.trans_le hm_le, ?_⟩
      have hlen_u : (colorUnslashedCells μ Finset.univ j).length = m := by
        rw [colorUnslashedCells_def]; split_ifs with hsl
        · obtain ⟨_, hjk'⟩ := isSlashedCol_univ_iff.mp hsl; change j + 1 < k at hjk'
          rw [List.length_dropLast, length_colorColCells_univ]; simp only [m, hjk', ↓reduceIte]
        · have hn_jk : ¬ j + 1 < k := fun hjk' ↦ hsl (isSlashedCol_univ_iff.mpr ⟨by omega, hjk'⟩)
          rw [length_colorColCells_univ]; simp only [m, hn_jk, ↓reduceIte]
      have hget_u : ∀ (r : ℕ) (hr : r < (colorUnslashedCells μ Finset.univ j).length),
          (colorUnslashedCells μ Finset.univ j)[r]'hr = ⟨(r, j),
            YoungDiagram.mem_iff_lt_colLen.mpr ((hlen_u ▸ hr).trans_le hm_le)⟩ := by
        intro r hr; apply Subtype.ext
        have hv : ((colorUnslashedCells μ Finset.univ j)[r]'hr).1 = (r, j) := by
          simp only [colorUnslashedCells_def]; split_ifs
          · rw [List.getElem_dropLast, getElem_colorColCells_univ]
          · rw [getElem_colorColCells_univ]
        exact hv
      have hp := colorCellCycle_inv_unslashed_pos (μ := μ) (S := Finset.univ) (j := j) (i := i)
        hi0 (hlen_u ▸ hi_u)
      rw [hget_u i (hlen_u ▸ hi_u), hget_u _ _] at hp
      simpa only [τ, hlen_u] using hp
    have hinv_sl_gt : ∀ {i j : ℕ} (hc : (i, j) ∈ μ) (hjk : j + 1 < k) (hi_eq : i = μ.colLen j - 1)
        (hcj : 2 ≤ μ.colLen j), j < (τ⁻¹ ⟨(i, j), hc⟩).1.2 := by
      intro i j hc hjk hi_eq hcj
      have hsl : IsSlashedCol μ Finset.univ j := isSlashedCol_univ_iff.mpr ⟨hcj, hjk⟩
      have hgt := snd_lt_colorCellCycle_inv_slashed hsl
      rw [hlast_univ] at hgt
      simpa only [τ, show (⟨(μ.colLen j - 1, j), _⟩ : ↥μ.cells) = ⟨(i, j), hc⟩ from
        Subtype.ext (Prod.ext hi_eq.symm rfl)] using hgt
    have hrow_adj : ∀ {i j : ℕ} (hc : (i, j + 1) ∈ μ),
        colReverse Q.toTableau (τ⁻¹ ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩) <
          colReverse Q.toTableau (τ⁻¹ ⟨(i, j + 1), hc⟩) := by
      intro i j hc
      have hj1_k : j + 1 < k :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      have hi_c1 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hc
      have hanti : μ.colLen (j + 1) ≤ μ.colLen j := μ.colLen_anti j (j + 1) (Nat.le_succ j)
      have hi_c0 : i < μ.colLen j := lt_of_lt_of_le hi_c1 hanti
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hP00_lt _ _ (by simp)
        · exact hcol_lt (by rw [hinv_top hj0 _, hinv_top (by omega) hc]; omega)
      · by_cases hi_lt : i < μ.colLen j - 1
        · obtain ⟨_, hL⟩ := hinv_unsl hi0 (μ.up_left_mem le_rfl (Nat.le_succ j) hc) (by omega)
          have hsndR : j + 1 ≤ (τ⁻¹ ⟨(i, j + 1), hc⟩).1.2 := by
            by_cases hlast1 : j + 2 < k ∧ i = μ.colLen (j + 1) - 1
            · exact (hinv_sl_gt hc hlast1.1 hlast1.2 (by omega)).le
            · obtain ⟨_, hR⟩ := hinv_unsl hi0 hc hlast1; rw [hR]
          refine hcol_lt ?_; rw [hL]; dsimp only; omega
        · have hi_eq0 : i = μ.colLen j - 1 := by omega
          have hi_eq1 : i = μ.colLen (j + 1) - 1 := by omega
          have hsl_j : IsSlashedCol μ Finset.univ j := isSlashedCol_univ_iff.mpr ⟨by omega, hj1_k⟩
          have hlast_j : (colorColCells μ Finset.univ j).getLast
              (colorColCells_ne_nil_of_slashed hsl_j) =
              ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩ := by
            rw [hlast_univ]; exact Subtype.ext (Prod.ext hi_eq0.symm rfl)
          by_cases hj2_k : j + 2 < k
          · have hsl_j1 : IsSlashedCol μ Finset.univ (j + 1) :=
              isSlashedCol_univ_iff.mpr ⟨by omega, hj2_k⟩
            have hinvL := (colorCellCycle_inv_slashed hsl_j).1 (Nat.lt_succ_self j) hsl_j1
              (fun m hm₁ hm₂ _ ↦ by omega)
            rw [hlast_j] at hinvL
            have hsndL : (τ⁻¹ ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩).1.2 = j + 1 := by
              change ((colorCellCycle μ Finset.univ)⁻¹ _).1.2 = _; rw [hinvL]
              exact (mem_colorColCells.mp (List.getLast_mem _)).2
            have hsndR := hinv_sl_gt hc hj2_k hi_eq1 (by omega)
            exact hcol_lt (by omega)
          · have hno_sl : ∀ m > j, ¬ IsSlashedCol μ Finset.univ m := fun m hm ↦ by
              rw [isSlashedCol_univ_iff]; omega
            have hinvL := (colorCellCycle_inv_slashed hsl_j).2 (hcol_ne hj1_k)
              (fun m hm ↦ colorColCells_eq_nil_of_le (by omega)) hno_sl
            rw [hlast_j] at hinvL
            have hU_last : colorUnslashedCells μ Finset.univ (j + 1) =
                colorColCells μ Finset.univ (j + 1) := by
              rw [colorUnslashedCells_def]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h (hno_sl (j + 1) (by omega))
            have hinvL' : τ⁻¹ ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩ =
                ⟨(μ.colLen (j + 1) / 2, j + 1), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ := by
              change (colorCellCycle μ Finset.univ)⁻¹ _ = _; rw [hinvL]
              simp only [hU_last, length_colorColCells_univ, getElem_colorColCells_univ]
            obtain ⟨_, hR⟩ := hinv_unsl hi0 hc (by omega)
            have hR0 : spiralPredIndex (if j + 1 + 1 < k then μ.colLen (j + 1) - 1
                else μ.colLen (j + 1)) i = 0 := by
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj2_k]
              simp only [spiralPredIndex_apply, hi_eq1]; split_ifs <;> omega
            rw [hinvL', hR]
            rw [show (⟨(spiralPredIndex _ i, j + 1), _⟩ : ↥μ.cells) =
              ⟨(0, j + 1), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ from
              Subtype.ext (Prod.ext hR0 rfl)]
            exact colReverse_col_anti Q (by omega : 0 < μ.colLen (j + 1) / 2) _
    refine ⟨fun i j₁ j₂ hj hc ↦ ?_, fun i₁ i₂ j hi hc ↦ ?_⟩
    · simp only [relabelOfCard_canonicalCycle_apply]
      induction j₂ with
      | zero => exact absurd hj (Nat.not_lt_zero _)
      | succ j₂ ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact (ih hj' (μ.up_left_mem le_rfl (Nat.le_succ j₂) hc)).trans (hrow_adj hc)
        · exact hrow_adj hc
    · simp only [relabelOfCard_canonicalCycle_apply]
      have hi₂_c : i₂ < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
      rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁0
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hP00_lt _ _ (by simp [hi.ne'])
        · refine hcol_lt ?_
          change (τ⁻¹ _).1.2 < (τ⁻¹ _).1.2
          rw [hinv_top hj0 (μ.up_left_mem hi.le le_rfl hc)]
          by_cases hlast : j + 1 < k ∧ i₂ = μ.colLen j - 1
          · have := hinv_sl_gt hc hlast.1 hlast.2 (by omega); omega
          · obtain ⟨_, hR⟩ := hinv_unsl hi hc hlast; rw [hR]; dsimp only; omega
      · by_cases hlast : j + 1 < k ∧ i₂ = μ.colLen j - 1
        · obtain ⟨_, hL⟩ := hinv_unsl hi₁0 (μ.up_left_mem hi.le le_rfl hc) (by omega)
          refine hcol_lt ?_; change (τ⁻¹ _).1.2 < (τ⁻¹ _).1.2; rw [hL]; dsimp only
          exact hinv_sl_gt hc hlast.1 hlast.2 (by omega)
        · obtain ⟨_, hL⟩ := hinv_unsl hi₁0 (μ.up_left_mem hi.le le_rfl hc) (by omega)
          obtain ⟨_, hR⟩ := hinv_unsl (hi₁0.trans hi) hc hlast
          change colReverse Q.toTableau (τ⁻¹ _) < colReverse Q.toTableau (τ⁻¹ _)
          rw [hL, hR]
          refine colReverse_col_anti Q (spiralPredIndex_anti hi ?_) _
          split_ifs <;> omega

/-- Standard Young tableau $P = \sigma \cdot T_\lambda^\uparrow$ produced by `canonicalCycle lam`
when `0 < n` and `lam ∈ boundingBox (Nat.Partition.indiscrete n)`. -/
noncomputable def canonicalCycleTableau {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    StandardYoungTableau (YoungDiagram.ofPartition lam) where
  toTableau := relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
    (colReverse (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau)
  row_strict' := @(canonicalCycle_standard_aux hn hlam).1
  col_strict' := @(canonicalCycle_standard_aux hn hlam).2

/-- Underlying tableau of `canonicalCycleTableau`. -/
@[simp, grind =] theorem toTableau_canonicalCycleTableau {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    (canonicalCycleTableau hn hlam).toTableau =
      relabelOfCard (YoungDiagram.card_ofPartition lam) (canonicalCycle lam)
        (colReverse
          (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau) := by
  rfl

/-- Lemma 3.5 (RS correspondence): `TauCeti.rsk n (canonicalCycle lam) = ⟨lam, P, T_λ⟩`. -/
theorem rsk_canonicalCycle {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    TauCeti.rsk n (canonicalCycle lam) =
      ⟨lam, canonicalCycleTableau hn hlam,
        StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)⟩ :=
  (isAdmissible_colSuperstandard _).rsk_eq_of_relabelOfCard
    (toTableau_canonicalCycleTableau hn hlam)

/-- Lemma 3.5 (RS shape): `rskShape (canonicalCycle lam) = lam`. -/
theorem rskShape_canonicalCycle {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    rskShape (canonicalCycle lam) = lam :=
  (isAdmissible_colSuperstandard _).rskShape_eq_of_relabelOfCard
    (toTableau_canonicalCycleTableau hn hlam)

/-- Lemma 3.5 (one-line notation): the reverse column word of `canonicalCycleTableau` cast to
`Fin n` equals `List.ofFn (canonicalCycle lam)`. -/
theorem map_revColWord_canonicalCycleTableau {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    (revColWord (canonicalCycleTableau hn hlam).toTableau).map
        (Fin.cast (YoungDiagram.card_ofPartition lam)) =
      List.ofFn (canonicalCycle lam) := by
  rw [toTableau_canonicalCycleTableau]; exact map_revColWord_relabelOfCard_colSuperstandard _ _

/-- Complete Lemma 3.5. -/
theorem canonicalCycle_spec {n : ℕ} {lam : n.Partition} (hn : 0 < n)
    (hlam : lam ∈ boundingBox (Nat.Partition.indiscrete n)) :
    canonicalCycle lam ∈ conjClass (Nat.Partition.indiscrete n) ∧
      rskShape (canonicalCycle lam) = lam ∧
      TauCeti.rsk n (canonicalCycle lam) =
        ⟨lam, canonicalCycleTableau hn hlam,
          StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)⟩ ∧
      (revColWord (canonicalCycleTableau hn hlam).toTableau).map
          (Fin.cast (YoungDiagram.card_ofPartition lam)) =
        List.ofFn (canonicalCycle lam) :=
  ⟨canonicalCycle_mem_conjClass lam hn, rskShape_canonicalCycle hn hlam,
    rsk_canonicalCycle hn hlam, map_revColWord_canonicalCycleTableau hn hlam⟩

private theorem syt_eq_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1)
    (T₁ T₂ : StandardYoungTableau μ) : T₁ = T₂ := by
  have hcw : ∀ T : StandardYoungTableau μ, colWord T.toTableau =
      (List.finRange (μ.rowLen 0)).map fun j ↦
        T ⟨(0, j.val), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩ := fun T ↦ by
    rw [colWord_def, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    conv_rhs =>
      rw [← List.flatMap_singleton' ((List.finRange (μ.rowLen 0)).map _), List.flatMap_map]
    refine List.flatMap_congr fun j _ ↦ ?_
    have hcj : μ.colLen j.val = 1 := le_antisymm
      ((μ.colLen_anti 0 j.val (Nat.zero_le _)).trans h)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
    exact List.ext_getElem (by simp [hcj]) fun i hi₁ _ ↦ by
      have hi0 : i = 0 := by simp [hcj] at hi₁; omega
      subst hi0; simp
  have hpw : ∀ T : StandardYoungTableau μ, (colWord T.toTableau).Pairwise (· < ·) := fun T ↦ by
    rw [hcw T, List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun hj ↦ T.row_strict (Fin.lt_def.mp hj) _
  have heq := List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
    (hpw T₁) (hpw T₂) ((colWord_perm_finRange T₁.toTableau).trans (colWord_perm_finRange _).symm)
  exact StandardYoungTableau.ext fun c ↦ DFunLike.congr_fun (colWord_injective heq) c

private theorem colLen_zero_eq_one_of_rowLen_zero_eq {μ : YoungDiagram} (hpos : 0 < μ.card)
    (hrow : μ.rowLen 0 = μ.card) : μ.colLen 0 = 1 := by
  have hc1 : 1 ≤ μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (hrow.symm ▸ hpos))
  by_contra hne; have hc2 : 2 ≤ μ.colLen 0 := by omega
  have hr1 : 1 ≤ μ.rowLen 1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc2)
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ le_rfl
  have hsub : ∑ i ∈ Finset.range 2, μ.rowLen i ≤ ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hc2)
  rw [Finset.sum_range_succ, Finset.sum_range_one, ← hsum, hrow] at hsub; omega

/-- Corollary 3.6 (`main.tex:692-694`): $\mathcal{S}_{(n)} = \mathcal{B}_{(n)}$ for all $n > 0$. -/
theorem attainableShapes_indiscrete {n : ℕ} (hn : 0 < n) :
    attainableShapes (Nat.Partition.indiscrete n) = boundingBox (Nat.Partition.indiscrete n) := by
  refine Set.Subset.antisymm (fun lam hlam ↦ ?_) (fun lam hlam ↦ ?_)
  · obtain ⟨σ, hσ, hsh⟩ := mem_attainableShapes_iff.mp hlam
    rcases hrsk : TauCeti.rsk n σ with ⟨lam', P, Q⟩
    have hlam' : lam' = lam := by rw [← hsh, rskShape_apply, hrsk]
    subst hlam'
    let μ := YoungDiagram.ofPartition lam'
    have hcard : μ.card = n := YoungDiagram.card_ofPartition lam'
    have hc_le : μ.colLen 0 ≤ n := hcard ▸ colLen_zero_le_card μ
    have hr_le : μ.rowLen 0 ≤ n := hcard ▸ rowLen_zero_le_card μ
    have hsymm : (TauCeti.rsk n).symm ⟨lam', P, Q⟩ = σ := (Equiv.symm_apply_eq _).mpr hrsk.symm
    have hnot_row : 2 ≤ n → μ.rowLen 0 ≠ n := fun hn2 hr_eq ↦ by
      have hc1 : μ.colLen 0 = 1 :=
        colLen_zero_eq_one_of_rowLen_zero_eq (hcard ▸ hn) (hr_eq.trans hcard.symm)
      obtain rfl : Q = StandardYoungTableau.colSuperstandard μ :=
        syt_eq_of_colLen_le_one hc1.le Q _
      have hPQ : P = StandardYoungTableau.colSuperstandard μ :=
        syt_eq_of_colLen_le_one hc1.le P _
      have hrel := hsymm ▸
        (isAdmissible_iff_forall_rsk_symm (StandardYoungTableau.colSuperstandard μ)).mp
          (isAdmissible_colSuperstandard μ) P
      rw [hPQ] at hrel
      have hrev : colReverse (StandardYoungTableau.colSuperstandard μ).toTableau =
          (StandardYoungTableau.colSuperstandard μ).toTableau := Equiv.ext fun c ↦ by
        rw [colReverse_apply, colReverseCellsEquiv_apply]
        have hc_lt : c.1.1 < μ.colLen c.1.2 :=
          YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        have hcj : μ.colLen c.1.2 ≤ 1 := (μ.colLen_anti 0 c.1.2 (Nat.zero_le _)).trans hc1.le
        exact congrArg (StandardYoungTableau.colSuperstandard μ).toTableau
          (Subtype.ext (Prod.ext (by dsimp only; omega) rfl))
      rw [hrev] at hrel
      conv_lhs at hrel =>
        rw [← relabelOfCard_one hcard (StandardYoungTableau.colSuperstandard μ).toTableau]
      have hσ1 : σ = 1 := (relabelOfCard_left_injective hcard _ hrel).symm
      rw [hσ1, Equiv.Perm.fullCycleType_one, Nat.Partition.indiscrete_parts hn.ne'] at hσ
      have hcd := congrArg Multiset.card hσ; simp at hcd; omega
    have hnot_col : 3 ≤ n → μ.colLen 0 ≠ n := fun hn3 hc_eq ↦ by
      have hr1 : μ.rowLen 0 = 1 := by
        simpa using colLen_zero_eq_one_of_rowLen_zero_eq (μ := μ.transpose)
          (by simpa [hcard] using hn) (by simpa [hcard] using hc_eq)
      have hsyt : ∀ T : StandardYoungTableau μ, T = StandardYoungTableau.colSuperstandard μ := by
        intro T; have ht := syt_eq_of_colLen_le_one (μ := μ.transpose) (by simpa using hr1.le)
          T.transpose (StandardYoungTableau.colSuperstandard μ).transpose
        refine StandardYoungTableau.ext fun c ↦ Fin.ext ?_
        simpa using congrArg (fun S : StandardYoungTableau μ.transpose ↦
          (S ⟨c.1.swap, YoungDiagram.mem_transpose.mpr c.2⟩).val) ht
      have hQ := hsyt Q; rw [hQ] at hsymm
      have hrel := hsymm ▸
        (isAdmissible_iff_forall_rsk_symm (StandardYoungTableau.colSuperstandard μ)).mp
          (isAdmissible_colSuperstandard μ) P
      rw [hsyt P] at hrel
      have hsq_rel : (StandardYoungTableau.colSuperstandard μ).toTableau =
          relabelOfCard hcard (σ ^ 2) (StandardYoungTableau.colSuperstandard μ).toTableau := by
        calc (StandardYoungTableau.colSuperstandard μ).toTableau
          _ = relabelOfCard hcard σ
                (colReverse (StandardYoungTableau.colSuperstandard μ).toTableau) := hrel
          _ = relabelOfCard hcard σ (colReverse (relabelOfCard hcard σ
                (colReverse (StandardYoungTableau.colSuperstandard μ).toTableau))) := by
                conv_lhs => rw [hrel]
          _ = relabelOfCard hcard (σ ^ 2) (StandardYoungTableau.colSuperstandard μ).toTableau := by
                rw [colReverse_relabelOfCard, colReverse_colReverse,
                  relabelOfCard_relabelOfCard, sq]
      conv_lhs at hsq_rel =>
        rw [← relabelOfCard_one hcard (StandardYoungTableau.colSuperstandard μ).toTableau]
      have hsq : σ ^ 2 = 1 := (relabelOfCard_left_injective hcard _ hsq_rel).symm
      have hmem_n : n ∈ σ.partition.parts := by
        rw [← Equiv.Perm.fullCycleType_def, hσ, Nat.Partition.indiscrete_parts hn.ne']; simp
      have hdvd_n : n ∣ 2 :=
        (Equiv.Perm.dvd_of_mem_parts_partition hmem_n).trans (orderOf_dvd_of_pow_eq_one hsq)
      have := Nat.le_of_dvd (by decide) hdvd_n; omega
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
      Nat.Partition.indiscrete_parts hn.ne']
    change μ.colLen 0 ≤ _ ∧ μ.rowLen 0 ≤ _
    rcases n with _ | _ | _ | n
    · omega
    · exact ⟨hc_le, hr_le⟩
    · have := hnot_row le_rfl; exact ⟨hc_le, by simpa using Nat.lt_of_le_of_ne hr_le this⟩
    · have hnr := hnot_row (by omega); have hnc := hnot_col (by omega)
      have hc_lt : μ.colLen 0 ≤ n + 2 := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hc_le hnc)
      have hr_lt : μ.rowLen 0 ≤ n + 2 := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hr_le hnr)
      refine ⟨hc_lt.trans ?_, hr_lt.trans ?_⟩
      · simp only [Multiset.card_singleton, Multiset.count_singleton, Multiset.mem_singleton,
          show (2 : ℕ) ≠ n + 3 by omega, show (1 : ℕ) ≠ n + 3 by omega, ↓reduceIte]; omega
      · simp only [Multiset.card_singleton, Multiset.count_singleton,
          show (1 : ℕ) ≠ n + 3 by omega, ↓reduceIte]; omega
  · exact mem_attainableShapes_iff.mpr
      ⟨canonicalCycle lam, mem_conjClass_iff.mp (canonicalCycle_mem_conjClass lam hn),
        rskShape_canonicalCycle hn hlam⟩

end Papers.arxiv_2412_18058
