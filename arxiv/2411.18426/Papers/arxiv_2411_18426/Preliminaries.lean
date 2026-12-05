module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnequalCrossIntersecting
public import Papers.arxiv_2411_18426.MainParameters

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Generating-Set Preliminaries, Basic Decomposition, and L-Initial Maximizers

This module formalizes Section 2 (`Preliminaries`) and the initial WLOG reduction of Section 3 in
Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang, *"Non-uniform Cross-intersecting Families"*
(`arXiv:2411.18426`):

1. `coordShiftSingle`: single-set coordinate shift `s_{x, y}(E)` on `Finset (Fin n)`.
2. `two_lemma_i`, `two_lemma_ii`: Lemma `two-lemma`, showing cross-intersection of generating sets
   for `n ≥ max R₁ + max R₂` and shift closure inside generating families of monotone
   left-compressed families.
3. `basic_lemma`: Lemma `basiclemma`, proving disjoint prefix-slice decomposition
   `dSliceFamily n R (generatingFamily n R ℱ) = ℱ` for monotone left-compressed families.
4. `keyleftlemma`, `lexInitTransform`: Theorem `keyleftlemma` (unequal-uniformity Hilton lemma)
   and slicewise L-initial transformation preserving cross-intersection and every family size.
5. `IsMaxCrossIntersectingSum`: maximizers of `∑ j, #(ℱ j)` are automatically monotone, and any
   maximizer with `#(ℱ γ) ≥ #(starFamily n hn (R γ))` yields an L-initial, left-compressed,
   monotone maximizer minimizing `∑ α ∈ univ.erase γ, #(ℱ α)`.

## Source correspondence

From `main.tex` (Section 2, Preliminaries; Section 3):
- `two_lemma_i`, `two_lemma_ii`: Lemma `\ref{two-lemma}`.
- `basic_lemma`: Lemma `\ref{basiclemma}`.
- `keyleftlemma`, `lexInitTransform`: Theorem `\ref{keyleftlemma}` and L-initial reduction.
- `IsMaxCrossIntersectingSum.isMonotoneFamily`: monotonicity of extremal families (Section 3).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Single-set shifting and Lemma `two-lemma` -/

section TwoLemma

/-- Single-set elementary shift `s_{x, y}(E)`, replacing `y` by `x` when `y ∈ E` and `x ∉ E`. -/
def coordShiftSingle {n : ℕ} (x y : Fin n) (E : Finset (Fin n)) : Finset (Fin n) :=
  if y ∈ E ∧ x ∉ E then insert x (E.erase y) else E

/-- Definitional unfolding of `coordShiftSingle`. -/
theorem coordShiftSingle_def {n : ℕ} (x y : Fin n) (E : Finset (Fin n)) :
    coordShiftSingle x y E = if y ∈ E ∧ x ∉ E then insert x (E.erase y) else E := by rfl

/-- Evaluation of `coordShiftSingle` when `y ∈ E` and `x ∉ E`. -/
@[simp] theorem coordShiftSingle_of_mem {n : ℕ} {x y : Fin n} {E : Finset (Fin n)}
    (hy : y ∈ E) (hx : x ∉ E) : coordShiftSingle x y E = insert x (E.erase y) := by
  rw [coordShiftSingle_def, ite_eq_left ⟨hy, hx⟩]

/-- Evaluation of `coordShiftSingle` when `¬ (y ∈ E ∧ x ∉ E)`. -/
@[simp] theorem coordShiftSingle_of_not {n : ℕ} {x y : Fin n} {E : Finset (Fin n)}
    (h : ¬ (y ∈ E ∧ x ∉ E)) : coordShiftSingle x y E = E := by
  rw [coordShiftSingle_def, ite_eq_right h]

/-- `coordShiftSingle x y E` has the same cardinality as `E`. -/
@[simp] theorem card_coordShiftSingle {n : ℕ} (x y : Fin n) (E : Finset (Fin n)) :
    #(coordShiftSingle x y E) = #E := by
  by_cases h : y ∈ E ∧ x ∉ E
  · rw [coordShiftSingle_of_mem h.1 h.2,
      card_insert_of_notMem (mt mem_of_mem_erase h.2), card_erase_of_mem h.1,
      Nat.sub_add_cancel (card_pos.mpr ⟨y, h.1⟩)]
  · rw [coordShiftSingle_of_not h]

/-- If `x < y`, `E.Nonempty`, `setMax E = y.val + 1`, and `x ∉ E`, then `coordShiftSingle x y E`
is non-empty and has strictly smaller `setMax`. -/
theorem setMax_coordShiftSingle_lt {n : ℕ} {x y : Fin n} {E : Finset (Fin n)}
    (hxy : x < y) (hE : E.Nonempty) (hy : setMax E = y.val + 1) (hx : x ∉ E) :
    (coordShiftSingle x y E).Nonempty ∧ setMax (coordShiftSingle x y E) < setMax E := by
  have hy_mem : y ∈ E := by
    have hmem := pred_mem_of_setMax_eq hE hy
    have hEq : (⟨y.val + 1 - 1, by omega⟩ : Fin n) = y := Fin.ext rfl
    exact hEq ▸ hmem
  rw [coordShiftSingle_of_mem hy_mem hx]
  have hne : (insert x (E.erase y)).Nonempty := insert_nonempty x (E.erase y)
  refine ⟨hne, ?_⟩
  rw [setMax_of_nonempty hne, hy]
  have hmax_lt : ((insert x (E.erase y)).max' hne).val < y.val := by
    have hmem := max'_mem (insert x (E.erase y)) hne
    rcases mem_insert.mp hmem with h1 | h1
    · rw [h1]; exact hxy
    · have hzE : (insert x (E.erase y)).max' hne ∈ E := mem_of_mem_erase h1
      have hne_y : (insert x (E.erase y)).max' hne ≠ y := ne_of_mem_erase h1
      have hle_max := le_max' E _ hzE
      have hy_eq : E.max' hE = y := by
        rw [setMax_of_nonempty hE] at hy
        exact Fin.ext (by omega)
      rw [hy_eq] at hle_max
      exact lt_of_le_of_ne hle_max (Fin.val_injective.ne hne_y)
  omega

/-- **Lemma `two-lemma` (i)**: if `ℱ₁ ⊆ uniformFamily n R₁` and `ℱ₂ ⊆ uniformFamily n R₂` are
monotone and cross-intersecting with `R₁.max' + R₂.max' ≤ n`, then every generating set
`E₁ ∈ generatingFamily n R₁ ℱ₁` meets every `E₂ ∈ generatingFamily n R₂ ℱ₂`. -/
theorem two_lemma_i {n : ℕ} {R₁ R₂ : Finset ℕ} (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    (hn : R₁.max' hR₁ + R₂.max' hR₂ ≤ n) {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n))))
    {E₁ E₂ : Finset (Fin n)}
    (hE₁ : E₁ ∈ generatingFamily n R₁ ℱ₁) (hE₂ : E₂ ∈ generatingFamily n R₂ ℱ₂) :
    ¬ Disjoint E₁ E₂ := by
  intro hdisj
  rw [mem_generatingFamily, isGeneratingSet_iff_max' hR₁] at hE₁
  rw [mem_generatingFamily, isGeneratingSet_iff_max' hR₂] at hE₂
  set k₁ := R₁.max' hR₁
  set k₂ := R₂.max' hR₂
  set U := (univ : Finset (Fin n)) \ (E₁ ∪ E₂)
  have hU_card : #U = n - (#E₁ + #E₂) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hdisj]
  have hT₁_le : k₁ - #E₁ ≤ #U := by omega
  obtain ⟨T₁, hT₁_sub, hT₁_card⟩ := exists_subset_card_eq hT₁_le
  have hT₂_le : k₂ - #E₂ ≤ #(U \ T₁) := by
    rw [card_sdiff_of_subset hT₁_sub]; omega
  obtain ⟨T₂, hT₂_sub, hT₂_card⟩ := exists_subset_card_eq hT₂_le
  set F₁ := E₁ ∪ T₁
  set F₂ := E₂ ∪ T₂
  have hdisj₁ : Disjoint E₁ T₁ := disjoint_left.mpr fun x hxE hxT ↦
    (mem_sdiff.mp (hT₁_sub hxT)).2 (mem_union_left E₂ hxE)
  have hdisj₂ : Disjoint E₂ T₂ := disjoint_left.mpr fun x hxE hxT ↦
    (mem_sdiff.mp (sdiff_subset (hT₂_sub hxT))).2 (mem_union_right E₁ hxE)
  have hF₁_card : #F₁ = k₁ := by rw [card_union_of_disjoint hdisj₁, hT₁_card]; omega
  have hF₂_card : #F₂ = k₂ := by rw [card_union_of_disjoint hdisj₂, hT₂_card]; omega
  have hF₁_mem : F₁ ∈ ℱ₁ :=
    hE₁.2.2.1 (mem_upSetSingleton.mpr ⟨hF₁_card ▸ max'_mem R₁ hR₁, subset_union_left⟩)
  have hF₂_mem : F₂ ∈ ℱ₂ :=
    hE₂.2.2.1 (mem_upSetSingleton.mpr ⟨hF₂_card ▸ max'_mem R₂ hR₂, subset_union_left⟩)
  have hF_disj : Disjoint F₁ F₂ := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    rcases mem_union.mp hx₁ with hxE₁ | hxT₁ <;> rcases mem_union.mp hx₂ with hxE₂ | hxT₂
    · exact disjoint_left.mp hdisj hxE₁ hxE₂
    · exact (mem_sdiff.mp (sdiff_subset (hT₂_sub hxT₂))).2 (mem_union_left E₂ hxE₁)
    · exact (mem_sdiff.mp (hT₁_sub hxT₁)).2 (mem_union_right E₁ hxE₂)
    · exact (mem_sdiff.mp (hT₂_sub hxT₂)).2 hxT₁
  exact hcross hF₁_mem hF₂_mem hF_disj

/-- **Lemma `two-lemma` (ii)**: if `ℱ` is left-compressed, then for every `x < y : Fin n` and
`E ∈ generatingFamily n R ℱ`, there exists `E₀ ∈ generatingFamily n R ℱ` with
`E₀ ⊆ coordShiftSingle x y E`. -/
theorem two_lemma_ii {n : ℕ} {R : Finset ℕ} {ℱ : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed ℱ) {x y : Fin n} (hxy : x < y)
    {E : Finset (Fin n)} (hE : E ∈ generatingFamily n R ℱ) :
    ∃ E₀ ∈ generatingFamily n R ℱ, E₀ ⊆ coordShiftSingle x y E := by
  by_cases hcond : y ∈ E ∧ x ∉ E
  · have hE_gen := isGeneratingSet_iff.mp (mem_generatingFamily.mp hE)
    rcases hE_gen with ⟨hE1, hE2, hEsub, _⟩
    set S := coordShiftSingle x y E
    have hS_sub : upSetSingleton n R S ⊆ ℱ := by
      intro G hG
      rw [mem_upSetSingleton] at hG
      have hS_eq : S = insert x (E.erase y) := coordShiftSingle_of_mem hcond.1 hcond.2
      rw [hS_eq] at hG
      by_cases hyG : y ∈ G
      · have hEG : E ⊆ G := fun z hzE ↦ by
          by_cases hzy : z = y
          · exact hzy ▸ hyG
          · exact hG.2 (mem_insert_of_mem (mem_erase.mpr ⟨hzy, hzE⟩))
        exact hEsub (mem_upSetSingleton.mpr ⟨hG.1, hEG⟩)
      · have hxG : x ∈ G := hG.2 (mem_insert_self x (E.erase y))
        set F := insert y (G.erase x)
        have hF_card : #F = #G := by
          rw [card_insert_of_notMem (mt mem_of_mem_erase hyG), card_erase_of_mem hxG,
            Nat.sub_add_cancel (card_pos.mpr ⟨x, hxG⟩)]
        have hEF : E ⊆ F := fun z hzE ↦ by
          by_cases hzy : z = y
          · exact hzy ▸ mem_insert_self y (G.erase x)
          · have hzx : z ≠ x := fun h ↦ hcond.2 (h ▸ hzE)
            exact mem_insert_of_mem (mem_erase.mpr ⟨hzx,
              hG.2 (mem_insert_of_mem (mem_erase.mpr ⟨hzy, hzE⟩))⟩)
        have hF_mem : F ∈ ℱ := hEsub (mem_upSetSingleton.mpr ⟨hF_card ▸ hG.1, hEF⟩)
        have hxF : x ∉ F := fun h ↦
          (mem_insert.mp h).elim (fun hxy' ↦ hxy.ne hxy') fun hx' ↦ (mem_erase.mp hx').1 rfl
        have hshift := hlc.insert_erase_mem hxy hF_mem (mem_insert_self y (G.erase x)) hxF
        have heq : insert x (F.erase y) = G := by
          rw [show F.erase y = G.erase x from erase_insert (mt mem_of_mem_erase hyG),
            insert_erase hxG]
        rwa [heq] at hshift
    have hS1 : 1 ≤ #S := by rw [card_coordShiftSingle]; exact hE1
    have hS2 : #S ≤ R.sup id := by rw [card_coordShiftSingle]; exact hE2
    exact exists_mem_generatingFamily_subset hS1 hS2 hS_sub
  · rw [coordShiftSingle_of_not hcond]
    exact ⟨E, hE, Subset.rfl⟩

end TwoLemma

/-! ### 2. Lemma `basiclemma`: disjoint prefix-slice decomposition -/

section BasicLemma

/-- **Lemma `basiclemma`**: if `R ⊆ Icc 1 n`, `ℱ` is monotone (`IsMonotoneFamily n R ℱ`), and
`ℱ` is left-compressed (`IsLeftCompressed ℱ`), then `ℱ` is the disjoint union of prefix slices
`dSliceFamily n R (generatingFamily n R ℱ)`, with cardinality
`#ℱ = ∑ E ∈ generatingFamily n R ℱ, #(dSlice n R E)`. -/
theorem basic_lemma {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Icc 1 n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsMonotoneFamily n R ℱ)
    (hlc : IsLeftCompressed ℱ) :
    upSet n R (generatingFamily n R ℱ) = ℱ ∧
      dSliceFamily n R (generatingFamily n R ℱ) = ℱ ∧
      #ℱ = ∑ E ∈ generatingFamily n R ℱ, #(dSlice n R E) := by
  have hup := upSet_generatingFamily_eq hR hℱ
  have hsub_all : ∀ ν : ℕ, ∀ G ∈ generatingFamily n R ℱ, setMax G ≤ ν →
      upSetSingleton n R G ⊆ dSliceFamily n R (generatingFamily n R ℱ) := by
    intro ν
    induction ν using Nat.strong_induction_on with
    | ind ν ih =>
      intro G hG hGν F hF
      rw [mem_upSetSingleton] at hF
      set lG := setMax G
      set I := finInitialSegment n lG
      by_cases hFI : F ∩ I = G
      · exact mem_dSliceFamily.mpr ⟨G, hG, mem_dSlice.mpr ⟨hF.1, hFI⟩⟩
      · have hGI : G ⊆ F ∩ I := subset_inter hF.2 (subset_finInitialSegment_setMax G)
        have hss : G ⊂ F ∩ I := Finset.ssubset_iff_subset_ne.mpr ⟨hGI, Ne.symm hFI⟩
        obtain ⟨x, hx⟩ := exists_of_ssubset hss
        rw [mem_inter, mem_finInitialSegment] at hx
        have hGne : G.Nonempty := generatingFamily_nonempty_of_mem hG
        set y := G.max' hGne
        have hy_setMax : setMax G = y.val + 1 := setMax_of_nonempty hGne
        have hx_lt_y : x < y := by
          have hxlt : x.val < lG := hx.1.2
          have hle : x.val ≤ y.val := by omega
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exact False.elim (hx.2 (Fin.ext heq ▸ max'_mem G hGne))
        obtain ⟨G₀, hG₀, hG₀_sub⟩ := two_lemma_ii hlc hx_lt_y hG
        have hy_mem : y ∈ G := max'_mem G hGne
        have hx_not : x ∉ G := hx.2
        have hshift_eq : coordShiftSingle x y G = insert x (G.erase y) :=
          coordShiftSingle_of_mem hy_mem hx_not
        have hG₀_sub_F : G₀ ⊆ F := fun z hz ↦ by
          have hz' := hG₀_sub hz
          rw [hshift_eq] at hz'
          rcases mem_insert.mp hz' with rfl | hz''
          · exact hx.1.1
          · exact hF.2 (mem_of_mem_erase hz'')
        have ⟨_, hlt_setMax⟩ := setMax_coordShiftSingle_lt hx_lt_y hGne hy_setMax hx_not
        have hG₀_le_shift : setMax G₀ ≤ setMax (coordShiftSingle x y G) := by
          have hG₀_ne : G₀.Nonempty := generatingFamily_nonempty_of_mem hG₀
          rw [setMax_of_nonempty hG₀_ne, setMax_of_nonempty (insert_nonempty x (G.erase y) |>
            fun _ ↦ by rwa [hshift_eq])]
          have hmax_mem : G₀.max' hG₀_ne ∈ coordShiftSingle x y G := hG₀_sub (max'_mem G₀ hG₀_ne)
          have hle := le_max' (coordShiftSingle x y G) _ hmax_mem
          change (G₀.max' hG₀_ne).val + 1 ≤ ((coordShiftSingle x y G).max' _).val + 1
          omega
        have hlt_ν : setMax G₀ < ν := (hG₀_le_shift.trans_lt hlt_setMax).trans_le hGν
        exact ih (setMax G₀) hlt_ν G₀ hG₀ le_rfl (mem_upSetSingleton.mpr ⟨hF.1, hG₀_sub_F⟩)
  have hd_eq : dSliceFamily n R (generatingFamily n R ℱ) = ℱ := by
    refine Subset.antisymm ((dSliceFamily_subset_upSet n R _).trans hup.le) fun F hF ↦ ?_
    have hF' := hup ▸ hF
    rcases mem_upSet.mp hF' with ⟨hFR, G, hG, hGF⟩
    exact hsub_all (setMax G) G hG le_rfl (mem_upSetSingleton.mpr ⟨hFR, hGF⟩)
  have hcard : #ℱ = ∑ E ∈ generatingFamily n R ℱ, #(dSlice n R E) := by
    have hds := card_dSliceFamily_of_subset_generatingFamily (R := R) (ℱ := ℱ) Subset.rfl
    rwa [hd_eq] at hds
  exact ⟨hup, hd_eq, hcard⟩

end BasicLemma

/-! ### 3. Theorem `keyleftlemma`, L-initial transform, and maximizer monotonicity -/

section KeyLeftAndMaximizers

/-- **Theorem `keyleftlemma`** (Hilton's lemma for general uniformities on `Fin n`): if `ℱ₁` is
`k₁`-uniform, `ℱ₂` is `k₂`-uniform, and `ℱ₁` and `ℱ₂` are cross-intersecting, then
`lexInitSeg n k₁ #ℱ₁` and `lexInitSeg n k₂ #ℱ₂` are also cross-intersecting. -/
theorem keyleftlemma {n k₁ k₂ : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (h₁ : (ℱ₁ : Set (Finset (Fin n))).Sized k₁)
    (h₂ : (ℱ₂ : Set (Finset (Fin n))).Sized k₂)
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n)))) :
    Set.CrossIntersecting (lexInitSeg n k₁ #ℱ₁ : Set (Finset (Fin n)))
      (lexInitSeg n k₂ #ℱ₂ : Set (Finset (Fin n))) :=
  lexInitSeg_crossIntersecting_of_ne h₁ h₂ hcross

/-- Slicewise lexicographic initial-segment transform of `ℱ` inside `uniformFamily n R`:
replaces each `r`-slice `sliceFamily ℱ r` (`r ∈ R`) with `lexInitSeg n r #(sliceFamily ℱ r)`. -/
def lexInitTransform {n : ℕ} (R : Finset ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  R.biUnion fun r ↦ lexInitSeg n r #(sliceFamily ℱ r)

/-- Definitional unfolding of `lexInitTransform`. -/
theorem lexInitTransform_def {n : ℕ} (R : Finset ℕ) (ℱ : Finset (Finset (Fin n))) :
    lexInitTransform R ℱ = R.biUnion fun r ↦ lexInitSeg n r #(sliceFamily ℱ r) := by rfl

/-- Membership characterization for `lexInitTransform`. -/
@[simp, grind =] theorem mem_lexInitTransform {n : ℕ} {R : Finset ℕ}
    {ℱ : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ lexInitTransform R ℱ ↔ #A ∈ R ∧ A ∈ lexInitSeg n #A #(sliceFamily ℱ #A) := by
  rw [lexInitTransform_def, mem_biUnion]
  refine ⟨fun ⟨r, hr, hA⟩ ↦ ?_, fun ⟨hr, hA⟩ ↦ ⟨#A, hr, hA⟩⟩
  have hc := sized_lexInitSeg n r #(sliceFamily ℱ r) hA
  rw [← hc] at hA
  exact ⟨hc ▸ hr, hA⟩

/-- `lexInitTransform R ℱ` is contained in `uniformFamily n R`. -/
theorem lexInitTransform_subset_uniformFamily {n : ℕ} (R : Finset ℕ)
    (ℱ : Finset (Finset (Fin n))) : lexInitTransform R ℱ ⊆ uniformFamily n R := fun _ hA ↦
  mem_uniformFamily.mpr (mem_lexInitTransform.mp hA).1

/-- Each `r`-slice (`r ∈ R`) of `lexInitTransform R ℱ` is `lexInitSeg n r #(sliceFamily ℱ r)`. -/
theorem sliceFamily_lexInitTransform {n : ℕ} {R : Finset ℕ} {r : ℕ} (hr : r ∈ R)
    (ℱ : Finset (Finset (Fin n))) :
    sliceFamily (lexInitTransform R ℱ) r = lexInitSeg n r #(sliceFamily ℱ r) := by
  ext A
  simp only [mem_sliceFamily, mem_lexInitTransform]
  refine ⟨fun ⟨⟨_, hA⟩, hcard⟩ ↦ hcard ▸ hA, fun hA ↦ ?_⟩
  have hcard := sized_lexInitSeg n r #(sliceFamily ℱ r) hA
  exact ⟨⟨hcard ▸ hr, hcard ▸ hA⟩, hcard⟩

/-- Every `r`-slice (`r ∈ R`) of `lexInitTransform R ℱ` is a lexicographic initial segment. -/
theorem isLexInitSeg_sliceFamily_lexInitTransform {n : ℕ} {R : Finset ℕ} {r : ℕ} (hr : r ∈ R)
    (ℱ : Finset (Finset (Fin n))) :
    IsLexInitSeg (sliceFamily (lexInitTransform R ℱ) r) r := by
  rw [sliceFamily_lexInitTransform hr]
  exact isLexInitSeg_lexInitSeg n r #(sliceFamily ℱ r)

/-- `lexInitTransform R ℱ` is left-compressed. -/
theorem isLeftCompressed_lexInitTransform {n : ℕ} (R : Finset ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsLeftCompressed (lexInitTransform R ℱ) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hj hi
  rcases mem_lexInitTransform.mp hA with ⟨hAR, hA_lex⟩
  have hcard : #(insert i (A.erase j)) = #A := by
    rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_of_mem hj,
      Nat.sub_add_cancel (card_pos.mpr ⟨j, hj⟩)]
  refine mem_lexInitTransform.mpr ⟨hcard ▸ hAR, hcard ▸ ?_⟩
  exact (isLeftCompressed_lexInitSeg n #A #(sliceFamily ℱ #A)).insert_erase_mem hij hA_lex hj hi

/-- When `ℱ ⊆ uniformFamily n R`, `lexInitTransform R ℱ` preserves total cardinality `#ℱ`. -/
theorem card_lexInitTransform {n : ℕ} {R : Finset ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ uniformFamily n R) : #(lexInitTransform R ℱ) = #ℱ := by
  rw [card_eq_sum_sliceFamily (lexInitTransform_subset_uniformFamily R ℱ),
    card_eq_sum_sliceFamily hℱ]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [sliceFamily_lexInitTransform hr, card_lexInitSeg_of_le]
  have hle := (sized_sliceFamily ℱ r).card_le
  simpa [Fintype.card_fin] using hle

/-- Slicewise `lexInitTransform` preserves `IsNonemptyCrossIntersecting` and every family
cardinality. -/
theorem IsNonemptyCrossIntersecting.lexInitTransform {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsNonemptyCrossIntersecting R ℱ) :
    IsNonemptyCrossIntersecting R (fun j ↦ lexInitTransform (R j) (ℱ j)) ∧
      ∀ j : Fin m, #(lexInitTransform (R j) (ℱ j)) = #(ℱ j) := by
  have hcards : ∀ j : Fin m, #(Papers.arxiv_2411_18426.lexInitTransform (R j) (ℱ j)) = #(ℱ j) :=
    fun j ↦ card_lexInitTransform (h.subset j)
  refine ⟨isNonemptyCrossIntersecting_iff.mpr ⟨?_, ?_, ?_⟩, hcards⟩
  · exact fun j ↦ lexInitTransform_subset_uniformFamily (R j) (ℱ j)
  · intro j
    rw [← card_pos, hcards j, card_pos]
    exact h.nonempty j
  · rw [isCrossIntersectingSeq_iff]
    intro i j hij A hA B hB
    rcases mem_lexInitTransform.mp (mem_coe.mp hA) with ⟨_, hA_lex⟩
    rcases mem_lexInitTransform.mp (mem_coe.mp hB) with ⟨_, hB_lex⟩
    have hcross_sl : Set.CrossIntersecting
        (sliceFamily (ℱ i) #A : Set (Finset (Fin n)))
        (sliceFamily (ℱ j) #B : Set (Finset (Fin n))) :=
      (h.crossIntersecting_of_ne hij.ne).mono
        (sliceFamily_subset _ _) (sliceFamily_subset _ _)
    exact keyleftlemma (sized_sliceFamily (ℱ i) #A) (sized_sliceFamily (ℱ j) #B)
      hcross_sl hA_lex hB_lex

/-- A non-empty cross-intersecting sequence `ℱ` maximizing `∑ j : Fin m, #(ℱ j)` among all
non-empty cross-intersecting sequences for `R`. -/
def IsMaxCrossIntersectingSum {m n : ℕ} (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : Prop :=
  IsNonemptyCrossIntersecting R ℱ ∧
    ∀ ℱ' : Fin m → Finset (Finset (Fin n)),
      IsNonemptyCrossIntersecting R ℱ' → ∑ j : Fin m, #(ℱ' j) ≤ ∑ j : Fin m, #(ℱ j)

/-- Definitional unfolding of `IsMaxCrossIntersectingSum`. -/
theorem isMaxCrossIntersectingSum_def {m n : ℕ} (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : IsMaxCrossIntersectingSum R ℱ =
      (IsNonemptyCrossIntersecting R ℱ ∧
        ∀ ℱ' : Fin m → Finset (Finset (Fin n)),
          IsNonemptyCrossIntersecting R ℱ' → ∑ j : Fin m, #(ℱ' j) ≤ ∑ j : Fin m, #(ℱ j)) :=
  by rfl

/-- Unfolding equivalence for `IsMaxCrossIntersectingSum`. -/
@[grind =] theorem isMaxCrossIntersectingSum_iff {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} : IsMaxCrossIntersectingSum R ℱ ↔
      IsNonemptyCrossIntersecting R ℱ ∧
        ∀ ℱ' : Fin m → Finset (Finset (Fin n)),
          IsNonemptyCrossIntersecting R ℱ' → ∑ j : Fin m, #(ℱ' j) ≤ ∑ j : Fin m, #(ℱ j) :=
  by rfl

/-- Every family in an extremal sequence `IsMaxCrossIntersectingSum R ℱ` is monotone. -/
theorem IsMaxCrossIntersectingSum.isMonotoneFamily {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℱ) (j : Fin m) :
    IsMonotoneFamily n (R j) (ℱ j) := by
  rw [isMonotoneFamily_iff]
  refine ⟨hmax.1.subset j, fun A B hA hAB hB ↦ ?_⟩
  by_contra hBnot
  let ℱ' : Fin m → Finset (Finset (Fin n)) := fun i ↦ if i = j then insert B (ℱ j) else ℱ i
  have hℱ'_valid : IsNonemptyCrossIntersecting R ℱ' := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hne X hX Y hY ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [ℱ', ite_true, insert_subset_iff, mem_uniformFamily]
        exact ⟨hB, hmax.1.subset i⟩
      · simp only [ℱ', hij, ite_false]
        exact hmax.1.subset i
    · by_cases hij : i = j
      · subst hij
        simp only [ℱ', ite_true]
        exact insert_nonempty B (ℱ i)
      · simp only [ℱ', hij, ite_false]
        exact hmax.1.nonempty i
    · rw [mem_coe] at hX hY
      by_cases hi₁ : i₁ = j
      · subst hi₁
        have hi₂ : i₂ ≠ i₁ := hne.symm
        simp only [ℱ', ite_true, hi₂, ite_false, mem_insert] at hX hY
        rcases hX with rfl | hX
        · exact fun hdisj ↦ hmax.1.crossIntersecting_of_ne hne hA hY (hdisj.mono_left hAB)
        · exact hmax.1.crossIntersecting_of_ne hne hX hY
      · by_cases hi₂ : i₂ = j
        · subst hi₂
          simp only [ℱ', hi₁, ite_false, ite_true, mem_insert] at hX hY
          rcases hY with rfl | hY
          · exact fun hdisj ↦ hmax.1.crossIntersecting_of_ne hne hX hA (hdisj.mono_right hAB)
          · exact hmax.1.crossIntersecting_of_ne hne hX hY
        · simp only [ℱ', hi₁, hi₂, ite_false] at hX hY
          exact hmax.1.crossIntersecting_of_ne hne hX hY
  have hsum_le := hmax.2 ℱ' hℱ'_valid
  have hsum_gt : ∑ i : Fin m, #(ℱ i) < ∑ i : Fin m, #(ℱ' i) := by
    rw [← add_sum_erase (univ : Finset (Fin m)) (fun i ↦ #(ℱ i)) (mem_univ j),
      ← add_sum_erase (univ : Finset (Fin m)) (fun i ↦ #(ℱ' i)) (mem_univ j)]
    have hrest : ∑ i ∈ (univ : Finset (Fin m)).erase j, #(ℱ' i) =
        ∑ i ∈ (univ : Finset (Fin m)).erase j, #(ℱ i) :=
      sum_congr rfl fun i hi ↦ by simp only [ℱ', ite_eq_right (mem_erase.mp hi).1]
    have hcard_j : #(ℱ' j) = #(ℱ j) + 1 := by
      simp only [ℱ', ite_true, card_insert_of_notMem hBnot]
    omega
  omega

/-- Every non-empty cross-intersecting family has a maximizer `IsMaxCrossIntersectingSum R ℱ₀`,
and `starFamily` provides an explicit non-empty cross-intersecting witness when `R i ⊆ Icc 1 n` and
`(R i).Nonempty`. -/
theorem exists_isMaxCrossIntersectingSum {m n : ℕ} (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ i : Fin m, (R i).Nonempty) (hR : ∀ i : Fin m, R i ⊆ Icc 1 n) :
    ∃ ℱ₀ : Fin m → Finset (Finset (Fin n)), IsMaxCrossIntersectingSum R ℱ₀ := by
  classical
  have hstar : IsNonemptyCrossIntersecting R (fun i ↦ starFamily n hn (R i)) := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff]
    refine ⟨fun i ↦ starFamily_subset_uniformFamily n hn (R i), fun i ↦ ?_,
      fun _ _ _ A hA B hB ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hRne i
      have ha_le := mem_Icc.mp (hR i ha)
      have hcard_sub : a - 1 ≤ #((univ : Finset (Fin n)).erase ⟨0, hn⟩) := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hcard_sub
      have h0T : ⟨0, hn⟩ ∉ T := fun h ↦ notMem_erase _ _ (hT_sub h)
      refine ⟨insert ⟨0, hn⟩ T, mem_starFamily.mpr ⟨?_, mem_insert_self _ _⟩⟩
      rwa [card_insert_of_notMem h0T, hT_card, Nat.sub_add_cancel ha_le.1]
    · simp only [mem_coe, mem_starFamily] at hA hB
      exact not_disjoint_iff.mpr ⟨⟨0, hn⟩, hA.2, hB.2⟩
  set S : Finset (Fin m → Finset (Finset (Fin n))) :=
    univ.filter (IsNonemptyCrossIntersecting R)
  have hSne : S.Nonempty := ⟨_, mem_filter.mpr ⟨mem_univ _, hstar⟩⟩
  obtain ⟨ℱ₀, hℱ₀_mem, hℱ₀_max⟩ := exists_max_image S (fun ℱ ↦ ∑ j : Fin m, #(ℱ j)) hSne
  exact ⟨ℱ₀, (mem_filter.mp hℱ₀_mem).2,
    fun ℱ' hℱ' ↦ hℱ₀_max ℱ' (mem_filter.mpr ⟨mem_univ _, hℱ'⟩)⟩

/-- Given a maximizer `ℱ` with `c ≤ #(ℱ γ)`, there exists an L-initial, left-compressed, monotone
maximizer `ℒ` satisfying `c ≤ #(ℒ γ)` and minimizing `∑ α ∈ univ.erase γ, #(ℒ α)` among all
maximizers `ℱ'` with `c ≤ #(ℱ' γ)`. -/
theorem exists_min_other_sum_lex_monotone_maximizer {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℱ)
    {γ : Fin m} {c : ℕ} (hc : c ≤ #(ℱ γ)) :
    ∃ ℒ : Fin m → Finset (Finset (Fin n)),
      IsMaxCrossIntersectingSum R ℒ ∧
        c ≤ #(ℒ γ) ∧
        (∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j)) ∧
        (∀ j : Fin m, IsLeftCompressed (ℒ j)) ∧
        (∀ j : Fin m, ∀ r ∈ R j, IsLexInitSeg (sliceFamily (ℒ j) r) r) ∧
        (∀ ℱ' : Fin m → Finset (Finset (Fin n)),
          IsMaxCrossIntersectingSum R ℱ' → c ≤ #(ℱ' γ) →
          ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) ≤
            ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℱ' α)) := by
  classical
  set S : Finset (Fin m → Finset (Finset (Fin n))) :=
    univ.filter fun ℱ' ↦ IsMaxCrossIntersectingSum R ℱ' ∧ c ≤ #(ℱ' γ)
  have hSne : S.Nonempty := ⟨ℱ, mem_filter.mpr ⟨mem_univ _, hmax, hc⟩⟩
  obtain ⟨ℱ₀, hℱ₀_mem, hℱ₀_min⟩ :=
    exists_min_image S (fun ℱ' ↦ ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℱ' α)) hSne
  obtain ⟨hℱ₀_max, hc₀⟩ := (mem_filter.mp hℱ₀_mem).2
  obtain ⟨hlex_valid, hcards⟩ := hℱ₀_max.1.lexInitTransform
  let ℒ : Fin m → Finset (Finset (Fin n)) := fun j ↦ lexInitTransform (R j) (ℱ₀ j)
  have hℒ_max : IsMaxCrossIntersectingSum R ℒ := by
    refine ⟨hlex_valid, fun ℱ' hℱ' ↦ ?_⟩
    have hsum_eq : ∑ j : Fin m, #(ℒ j) = ∑ j : Fin m, #(ℱ₀ j) :=
      sum_congr rfl fun j _ ↦ hcards j
    rw [hsum_eq]
    exact hℱ₀_max.2 ℱ' hℱ'
  refine ⟨ℒ, hℒ_max, by rw [show #(ℒ γ) = #(ℱ₀ γ) from hcards γ]; exact hc₀,
    fun j ↦ hℒ_max.isMonotoneFamily j,
    fun j ↦ isLeftCompressed_lexInitTransform (R j) (ℱ₀ j),
    fun j r hr ↦ isLexInitSeg_sliceFamily_lexInitTransform hr (ℱ₀ j),
    fun ℱ' hℱ'_max hc' ↦ ?_⟩
  have hsum_other : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) =
      ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℱ₀ α) :=
    sum_congr rfl fun α _ ↦ hcards α
  rw [hsum_other]
  exact hℱ₀_min ℱ' (mem_filter.mpr ⟨mem_univ _, hℱ'_max, hc'⟩)

end KeyLeftAndMaximizers

end Papers.arxiv_2411_18426
end
