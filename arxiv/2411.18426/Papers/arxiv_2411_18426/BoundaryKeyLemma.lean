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

public import Papers.arxiv_2411_18426.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Boundary Generating Families, L319 Star Threshold, and Lemma `keylemma`

This module formalizes the boundary-lift definitions, the star-threshold reduction, and
Lemma `keylemma` in Section 3 of Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang,
*"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. `boundaryLiftSingle`, `boundaryLift`, `tildeSeq`, `hatSeq`: set-theoretic swap operators for
   Case 1 (`\tilde{\mathcal{F}}_j` and `\hat{\mathcal{F}}_j`), with disjointness and guarded
   binomial cardinality formulas.
2. `finInitialSegment_mem_of_isLeftCompressed`, `exists_star_le_of_isMaxCrossIntersectingSum`,
   `l319_properties`: every non-empty left-compressed family contains initial segments, every
   maximizer has `#(starFamily n hn (R γ)) ≤ #(ℒ γ)` for some `γ`, and slicewise L-initiality on
   `ℒ γ` yields `{0} ∈ 𝒢_γ`, `∀ α ≠ γ, ∀ F ∈ ℒ α, 0 ∈ F`, and the `l ≤ 1` star conclusion.
3. `keylemma_union_card`, `keylemma_exists_for`, `keylemma`, `exists_boundary_gamma_lt`: full
   Lemma `keylemma` (complementary partner existence, `[l]` union identity, and boundary-slice
   cardinality equality) and non-emptiness of `\overline{𝒢_γ}` when `l > 1`.

## Source correspondence

From `main.tex` (Section 3, Proof of Theorem `\ref{maintheorem}`):
- `l319_properties`: star-threshold reduction and `l = 1` case.
- `keylemma_union_card`, `keylemma_exists_for`, `keylemma`: Lemma `\ref{keylemma}`.
- `exists_boundary_gamma_lt`: `\overline{\mathcal{G}_\gamma} \neq \emptyset` when `l > 1`.

## Formalization Notes

None. For `m ≥ 3`, `Lemma keylemma`'s boundary-slice cardinality equality
`|(\overline{\mathcal{G}_i})_u| = |(\overline{\mathcal{G}_j})_{l+1-u}|` is proved here using the
`{0} ∈ \mathcal{G}_\gamma` structure available at every slicewise L-initial maximizer.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Boundary lift operators and swap sequences -/

section BoundaryLiftDefs

private lemma inter_finInitialSegment_pred_eq_erase {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {E : Finset (Fin n)} (hE_sub : E ⊆ finInitialSegment n l) :
    E ∩ finInitialSegment n (l - 1) = E.erase ⟨l - 1, by omega⟩ := by
  ext x
  simp only [mem_inter, mem_finInitialSegment, mem_erase]
  refine ⟨fun ⟨hxE, hxlt⟩ ↦ ⟨fun h ↦ by subst h; dsimp at hxlt; omega, hxE⟩,
    fun ⟨hne, hxE⟩ ↦ ⟨hxE, ?_⟩⟩
  have hxlt : x.val < l := mem_finInitialSegment.mp (hE_sub hxE)
  have hne' : x.val ≠ l - 1 := fun h ↦ hne (Fin.ext h)
  omega

/-- Sets in `uniformFamily n R` whose intersection with `finInitialSegment n l` equals
`E ∩ finInitialSegment n (l - 1)` (the `(E \ {l}) × binom({l+1..n}, ...)` part of the lift). -/
def boundaryLiftSingle (n l : ℕ) (R : Finset ℕ) (E : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (uniformFamily n R).filter fun A ↦
    A ∩ finInitialSegment n l = E ∩ finInitialSegment n (l - 1)

/-- Definitional unfolding of `boundaryLiftSingle`. -/
theorem boundaryLiftSingle_def (n l : ℕ) (R : Finset ℕ) (E : Finset (Fin n)) :
    boundaryLiftSingle n l R E = (uniformFamily n R).filter fun A ↦
      A ∩ finInitialSegment n l = E ∩ finInitialSegment n (l - 1) := by rfl

/-- Membership characterization for `boundaryLiftSingle`. -/
@[simp, grind =] theorem mem_boundaryLiftSingle {n l : ℕ} {R : Finset ℕ}
    {E A : Finset (Fin n)} :
    A ∈ boundaryLiftSingle n l R E ↔
      #A ∈ R ∧ A ∩ finInitialSegment n l = E ∩ finInitialSegment n (l - 1) := by
  simp [boundaryLiftSingle_def]

/-- Exact cardinality of `boundaryLiftSingle n l R E` when `E` lies in the level-`l` boundary of
`generatingFamily n R ℱ` with `#E = u`. -/
theorem card_boundaryLiftSingle {n l u : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (R : Finset ℕ)
    {ℱ : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hE : E ∈ sliceFamily (boundaryGeneratingFamily n R ℱ l) u) :
    #(boundaryLiftSingle n l R E) =
      ∑ a ∈ R, guardedChoose (n - l) ((a : ℤ) - u + 1) := by
  rw [mem_sliceFamily, mem_boundaryGeneratingFamily_iff] at hE
  rcases hE with ⟨⟨hE_gen, hE_max⟩, hEu⟩
  have hE_ne : E.Nonempty := generatingFamily_nonempty_of_mem hE_gen
  have hEu1 : 1 ≤ u := hEu ▸ hE_ne.card_pos
  have hE_sub : E ⊆ finInitialSegment n l := hE_max ▸ subset_finInitialSegment_setMax E
  have hpred : ⟨l - 1, by omega⟩ ∈ E := pred_mem_of_setMax_eq hE_ne hE_max
  have hEq := inter_finInitialSegment_pred_eq_erase hl hln hE_sub
  have hsubI : E ∩ finInitialSegment n (l - 1) ⊆ finInitialSegment n l :=
    inter_subset_left.trans hE_sub
  have hcard_inter : #(E ∩ finInitialSegment n (l - 1)) = u - 1 := by
    rw [hEq, card_erase_of_mem hpred, hEu]
  rw [boundaryLiftSingle_def, card_filter_inter_eq R hsubI, card_finInitialSegment_of_le hln,
    hcard_inter]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [show (a : ℤ) - u + 1 = (a : ℤ) - ((u - 1 : ℕ) : ℤ) by omega,
    (guardedChoose_eq_ite (n - l) (u - 1) a).symm]

/-- Union of `boundaryLiftSingle n l R E` over a boundary generating family `B`. -/
def boundaryLift (n l : ℕ) (R : Finset ℕ) (B : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  B.biUnion (boundaryLiftSingle n l R)

/-- Definitional unfolding of `boundaryLift`. -/
theorem boundaryLift_def (n l : ℕ) (R : Finset ℕ) (B : Finset (Finset (Fin n))) :
    boundaryLift n l R B = B.biUnion (boundaryLiftSingle n l R) := by rfl

/-- Membership characterization for `boundaryLift`. -/
@[simp, grind =] theorem mem_boundaryLift {n l : ℕ} {R : Finset ℕ}
    {B : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ boundaryLift n l R B ↔ ∃ E ∈ B, A ∈ boundaryLiftSingle n l R E := by
  simp [boundaryLift_def]

/-- `boundaryLift n l R B` is contained in `uniformFamily n R`. -/
theorem boundaryLift_subset_uniformFamily (n l : ℕ) (R : Finset ℕ)
    (B : Finset (Finset (Fin n))) : boundaryLift n l R B ⊆ uniformFamily n R := fun _ hA ↦
  mem_uniformFamily.mpr (mem_boundaryLiftSingle.mp (mem_boundaryLift.mp hA).choose_spec.2).1

/-- Distinct boundary generating sets at level `l` yield disjoint `boundaryLiftSingle` pieces. -/
theorem disjoint_boundaryLiftSingle {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (R : Finset ℕ)
    {ℱ : Finset (Finset (Fin n))} {E₁ E₂ : Finset (Fin n)}
    (hE₁ : E₁ ∈ boundaryGeneratingFamily n R ℱ l)
    (hE₂ : E₂ ∈ boundaryGeneratingFamily n R ℱ l) (hne : E₁ ≠ E₂) :
    Disjoint (boundaryLiftSingle n l R E₁) (boundaryLiftSingle n l R E₂) := by
  rw [disjoint_left]
  intro A hA₁ hA₂
  rw [mem_boundaryLiftSingle] at hA₁ hA₂
  rw [mem_boundaryGeneratingFamily_iff] at hE₁ hE₂
  have hE₁_ne := generatingFamily_nonempty_of_mem hE₁.1
  have hE₂_ne := generatingFamily_nonempty_of_mem hE₂.1
  have hE₁_sub := hE₁.2 ▸ subset_finInitialSegment_setMax E₁
  have hE₂_sub := hE₂.2 ▸ subset_finInitialSegment_setMax E₂
  have hp₁ : ⟨l - 1, by omega⟩ ∈ E₁ := pred_mem_of_setMax_eq hE₁_ne hE₁.2
  have hp₂ : ⟨l - 1, by omega⟩ ∈ E₂ := pred_mem_of_setMax_eq hE₂_ne hE₂.2
  have h1 := inter_finInitialSegment_pred_eq_erase hl hln hE₁_sub
  have h2 := inter_finInitialSegment_pred_eq_erase hl hln hE₂_sub
  have heq_er : E₁.erase ⟨l - 1, by omega⟩ = E₂.erase ⟨l - 1, by omega⟩ := by
    rw [← h1, ← h2, ← hA₁.2, hA₂.2]
  have heq : E₁ = E₂ := calc
    E₁ = insert ⟨l - 1, by omega⟩ (E₁.erase ⟨l - 1, by omega⟩) := (insert_erase hp₁).symm
    _ = insert ⟨l - 1, by omega⟩ (E₂.erase ⟨l - 1, by omega⟩) := by rw [heq_er]
    _ = E₂ := insert_erase hp₂
  exact hne heq

/-- Exact cardinality of `boundaryLift n l R B` for
`B ⊆ sliceFamily (boundaryGeneratingFamily n R ℱ l) u`. -/
theorem card_boundaryLift {n l u : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (R : Finset ℕ)
    {ℱ : Finset (Finset (Fin n))}
    {B : Finset (Finset (Fin n))} (hB : B ⊆ sliceFamily (boundaryGeneratingFamily n R ℱ l) u) :
    #(boundaryLift n l R B) = #B * ∑ a ∈ R, guardedChoose (n - l) ((a : ℤ) - u + 1) := by
  rw [boundaryLift_def, card_biUnion]
  · rw [sum_congr rfl fun E hE ↦ card_boundaryLiftSingle hl hln R (hB hE), sum_const, smul_eq_mul]
  · intro E₁ h₁ E₂ h₂ hne
    exact disjoint_boundaryLiftSingle hl hln R
      (sliceFamily_subset _ _ (hB h₁)) (sliceFamily_subset _ _ (hB h₂)) hne

/-- `boundaryLift n l R B` is disjoint from `ℱ` when
`dSliceFamily n R (generatingFamily n R ℱ) = ℱ`, `familyExtent n R ℱ ≤ l`, and
`B ⊆ boundaryGeneratingFamily n R ℱ l`. -/
theorem disjoint_boundaryLift_self {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (R : Finset ℕ)
    {ℱ : Finset (Finset (Fin n))} (hd : dSliceFamily n R (generatingFamily n R ℱ) = ℱ)
    (hext : familyExtent n R ℱ ≤ l)
    {B : Finset (Finset (Fin n))} (hB : B ⊆ boundaryGeneratingFamily n R ℱ l) :
    Disjoint (boundaryLift n l R B) ℱ := by
  rw [disjoint_left]
  intro A hA_lift hA_ℱ
  rcases mem_boundaryLift.mp hA_lift with ⟨E, hE, hAE⟩
  rw [mem_boundaryLiftSingle] at hAE
  have hE_bd := mem_boundaryGeneratingFamily_iff.mp (hB hE)
  have hE_ne := generatingFamily_nonempty_of_mem hE_bd.1
  have hE_sub := hE_bd.2 ▸ subset_finInitialSegment_setMax E
  have hpred : ⟨l - 1, by omega⟩ ∈ E := pred_mem_of_setMax_eq hE_ne hE_bd.2
  rw [← hd, mem_dSliceFamily] at hA_ℱ
  rcases hA_ℱ with ⟨E₀, hE₀, hAE₀⟩
  rw [mem_dSlice] at hAE₀
  have hE₀_sub_A : E₀ ⊆ A := hAE₀.2 ▸ inter_subset_left
  have hE₀_sub_I : E₀ ⊆ finInitialSegment n l :=
    (subset_finInitialSegment_setMax E₀).trans
      (finInitialSegment_mono ((setMax_le_familyExtent hE₀).trans hext))
  have hE₀_sub_inter : E₀ ⊆ A ∩ finInitialSegment n l := subset_inter hE₀_sub_A hE₀_sub_I
  rw [hAE.2, inter_finInitialSegment_pred_eq_erase hl hln hE_sub] at hE₀_sub_inter
  have hss : E₀ ⊂ E := Finset.ssubset_iff_subset_ne.mpr
    ⟨hE₀_sub_inter.trans (erase_subset _ _), fun heq ↦ by
      have hmem : ⟨l - 1, by omega⟩ ∈ E₀ := by rw [heq]; exact hpred
      exact notMem_erase ⟨l - 1, by omega⟩ E (hE₀_sub_inter hmem)⟩
  have hE₀_gen := isGeneratingSet_iff.mp (mem_generatingFamily.mp hE₀)
  have hE_gen := isGeneratingSet_iff.mp (mem_generatingFamily.mp hE_bd.1)
  exact hE_gen.2.2.2 E₀ (mem_powerset.mpr hss.subset) hss.ne hE₀_gen.1 hE₀_gen.2.2.1

/-- The Case-1 forward swap sequence `\tilde{\mathcal{F}}_j` adding `boundaryLift` at `γ` and
removing `dSliceFamily` of the `(l + 1 - u)`-boundary at `α ≠ γ`. -/
def tildeSeq {m n : ℕ} (l : ℕ) (γ : Fin m) (u : ℕ) (R : Fin m → Finset ℕ)
    (ℒ : Fin m → Finset (Finset (Fin n))) : Fin m → Finset (Finset (Fin n)) :=
  fun j ↦ if j = γ then
      ℒ γ ∪ boundaryLift n l (R γ) (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u)
    else
      ℒ j \ dSliceFamily n (R j)
        (sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u))

/-- Evaluation of `tildeSeq` at `γ`. -/
@[simp] theorem tildeSeq_at_self {m n : ℕ} (l : ℕ) (γ : Fin m) (u : ℕ) (R : Fin m → Finset ℕ)
    (ℒ : Fin m → Finset (Finset (Fin n))) : tildeSeq l γ u R ℒ γ =
      ℒ γ ∪ boundaryLift n l (R γ) (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) :=
  ite_eq_left rfl

/-- Evaluation of `tildeSeq` at `α ≠ γ`. -/
@[simp] theorem tildeSeq_at_ne {m n : ℕ} (l : ℕ) {γ α : Fin m} (hαγ : α ≠ γ) (u : ℕ)
    (R : Fin m → Finset ℕ) (ℒ : Fin m → Finset (Finset (Fin n))) :
    tildeSeq l γ u R ℒ α = ℒ α \ dSliceFamily n (R α)
      (sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) :=
  ite_eq_right hαγ

/-- The Case-1 reverse swap sequence `\hat{\mathcal{F}}_j` removing `dSliceFamily` of the
`u`-boundary at `γ` and adding `boundaryLift` at `α ≠ γ`. -/
def hatSeq {m n : ℕ} (l : ℕ) (γ : Fin m) (u : ℕ) (R : Fin m → Finset ℕ)
    (ℒ : Fin m → Finset (Finset (Fin n))) : Fin m → Finset (Finset (Fin n)) :=
  fun j ↦ if j = γ then
      ℒ γ \ dSliceFamily n (R γ) (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u)
    else
      ℒ j ∪ boundaryLift n l (R j)
        (sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u))

/-- Evaluation of `hatSeq` at `γ`. -/
@[simp] theorem hatSeq_at_self {m n : ℕ} (l : ℕ) (γ : Fin m) (u : ℕ) (R : Fin m → Finset ℕ)
    (ℒ : Fin m → Finset (Finset (Fin n))) : hatSeq l γ u R ℒ γ =
      ℒ γ \ dSliceFamily n (R γ) (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) :=
  ite_eq_left rfl

/-- Evaluation of `hatSeq` at `α ≠ γ`. -/
@[simp] theorem hatSeq_at_ne {m n : ℕ} (l : ℕ) {γ α : Fin m} (hαγ : α ≠ γ) (u : ℕ)
    (R : Fin m → Finset ℕ) (ℒ : Fin m → Finset (Finset (Fin n))) :
    hatSeq l γ u R ℒ α = ℒ α ∪ boundaryLift n l (R α)
      (sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) :=
  ite_eq_right hαγ

end BoundaryLiftDefs

/-! ### 2. Left-compression prefix lemma and L319 star-threshold properties -/

section LeftCompressedAndL319

/-- Extract `IsNonemptyCrossIntersecting R ℱ` from `IsMaxCrossIntersectingSum R ℱ`. -/
theorem IsMaxCrossIntersectingSum.valid {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsMaxCrossIntersectingSum R ℱ) :
    IsNonemptyCrossIntersecting R ℱ := (isMaxCrossIntersectingSum_iff.mp h).1

/-- Extract the sum-maximality inequality from `IsMaxCrossIntersectingSum R ℱ`. -/
theorem IsMaxCrossIntersectingSum.sum_le {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsMaxCrossIntersectingSum R ℱ)
    {ℱ' : Fin m → Finset (Finset (Fin n))} (h' : IsNonemptyCrossIntersecting R ℱ') :
    ∑ j : Fin m, #(ℱ' j) ≤ ∑ j : Fin m, #(ℱ j) := (isMaxCrossIntersectingSum_iff.mp h).2 ℱ' h'

private lemma subset_of_isMaxCrossIntersectingSum_union {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    {i : Fin m} {𝒜 : Finset (Finset (Fin n))} (h𝒜_sub : 𝒜 ⊆ uniformFamily n (R i))
    (hcross : ∀ j : Fin m, j ≠ i → ∀ A ∈ 𝒜, ∀ B ∈ ℒ j, ¬ Disjoint A B) :
    𝒜 ⊆ ℒ i := by
  by_contra hnot
  let ℱ' : Fin m → Finset (Finset (Fin n)) :=
    fun k ↦ if k = i then ℒ i ∪ 𝒜 else ℒ k
  have hℱ'_valid : IsNonemptyCrossIntersecting R ℱ' := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hne X hX Y hY ↦ ?_⟩
    · by_cases hk : k = i
      · subst hk; simp only [ℱ', ite_true]
        exact union_subset (hmax.valid.subset k) h𝒜_sub
      · simp only [ℱ', hk, ite_false]; exact hmax.valid.subset k
    · by_cases hk : k = i
      · subst hk; simp only [ℱ', ite_true]; exact (hmax.valid.nonempty k).mono subset_union_left
      · simp only [ℱ', hk, ite_false]; exact hmax.valid.nonempty k
    · rw [mem_coe] at hX hY
      by_cases hk₁ : k₁ = i
      · subst hk₁
        have hk₂ : k₂ ≠ k₁ := hne.symm
        simp only [ℱ', ite_true, hk₂, ite_false, mem_union] at hX hY
        rcases hX with hX | hX
        · exact hmax.valid.crossIntersecting_of_ne hne hX hY
        · exact hcross k₂ hk₂ X hX Y hY
      · by_cases hk₂ : k₂ = i
        · subst hk₂
          simp only [ℱ', hk₁, ite_false, ite_true, mem_union] at hX hY
          rcases hY with hY | hY
          · exact hmax.valid.crossIntersecting_of_ne hne hX hY
          · exact fun hdisj ↦ hcross k₁ hk₁ Y hY X hX hdisj.symm
        · simp only [ℱ', hk₁, hk₂, ite_false] at hX hY
          exact hmax.valid.crossIntersecting_of_ne hne hX hY
  have hsum_le := hmax.sum_le hℱ'_valid
  have hss : ℒ i ⊂ ℱ' i := by
    simp only [ℱ', ite_true]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦
      hnot (heq ▸ subset_union_right)⟩
  have hlt : #(ℒ i) < #(ℱ' i) := card_lt_card hss
  have hsum_gt : ∑ k : Fin m, #(ℒ k) < ∑ k : Fin m, #(ℱ' k) := by
    rw [← add_sum_erase (univ : Finset (Fin m)) (fun k ↦ #(ℒ k)) (mem_univ i),
      ← add_sum_erase (univ : Finset (Fin m)) (fun k ↦ #(ℱ' k)) (mem_univ i)]
    have hrest : ∑ k ∈ (univ : Finset (Fin m)).erase i, #(ℱ' k) =
        ∑ k ∈ (univ : Finset (Fin m)).erase i, #(ℒ k) :=
      sum_congr rfl fun k hk ↦ by simp only [ℱ', ite_eq_right (mem_erase.mp hk).1]
    omega
  omega

/-- Any left-compressed family `ℱ` containing `A` also contains `finInitialSegment n #A`. -/
theorem finInitialSegment_mem_of_isLeftCompressed {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed ℱ) {A : Finset (Fin n)} (hA : A ∈ ℱ) :
    finInitialSegment n #A ∈ ℱ := by
  suffices h : ∀ (w : ℕ) (B : Finset (Fin n)), coordSum B = w → B ∈ ℱ → #B = #A →
      finInitialSegment n #A ∈ ℱ from h (coordSum A) A rfl hA rfl
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro B hw hB hBcard
    have hAle : #A ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
    have hIcard : #(finInitialSegment n #A) = #A := card_finInitialSegment_of_le hAle
    by_cases heq : B = finInitialSegment n #A
    · exact heq ▸ hB
    · have hex_j : ∃ j ∈ B, j ∉ finInitialSegment n #A := by
        by_contra hnot; push Not at hnot
        exact heq (eq_of_subset_of_card_le hnot (by rw [hIcard, hBcard]))
      have hex_i : ∃ i ∈ finInitialSegment n #A, i ∉ B := by
        by_contra hnot; push Not at hnot
        exact heq (eq_of_subset_of_card_le hnot (by rw [hIcard, hBcard])).symm
      obtain ⟨j, hjB, hjnot⟩ := hex_j
      obtain ⟨i, hiI, hinot⟩ := hex_i
      rw [mem_finInitialSegment] at hiI hjnot
      have hij : i < j := Fin.lt_def.mpr (by omega)
      have hshift_mem := hlc.insert_erase_mem hij hB hjB hinot
      have hshift_card : #(insert i (B.erase j)) = #A := by
        rw [card_insert_of_notMem (mt mem_of_mem_erase hinot), card_erase_of_mem hjB,
          Nat.sub_add_cancel (card_pos.mpr ⟨j, hjB⟩), hBcard]
      have hlt : coordSum (insert i (B.erase j)) < w :=
        hw ▸ coordSum_insert_erase_lt hij hjB hinot
      exact ih _ hlt (insert i (B.erase j)) rfl hshift_mem hshift_card

/-- Any maximizer `IsMaxCrossIntersectingSum R ℱ` (`1 ≤ m`, `0 < n`) satisfies
`#(starFamily n hn (R γ)) ≤ #(ℱ γ)` for some `γ : Fin m`. -/
theorem exists_star_le_of_isMaxCrossIntersectingSum {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n) {ℱ : Fin m → Finset (Finset (Fin n))}
    (hmax : IsMaxCrossIntersectingSum R ℱ) :
    ∃ γ : Fin m, #(starFamily n hn (R γ)) ≤ #(ℱ γ) := by
  have hstar : IsNonemptyCrossIntersecting R (fun j ↦ starFamily n hn (R j)) := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff]
    refine ⟨fun j ↦ starFamily_subset_uniformFamily n hn (R j), fun j ↦ ?_,
      fun _ _ _ A hA B hB ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hRne j
      have ha_le := mem_Icc.mp (hR j ha)
      have hsub : a - 1 ≤ #((univ : Finset (Fin n)).erase ⟨0, hn⟩) := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hsub
      have h0T : ⟨0, hn⟩ ∉ T := fun h ↦ notMem_erase _ _ (hT_sub h)
      refine ⟨insert ⟨0, hn⟩ T, mem_starFamily.mpr ⟨?_, mem_insert_self _ _⟩⟩
      rwa [card_insert_of_notMem h0T, hT_card, Nat.sub_add_cancel ha_le.1]
    · simp only [mem_coe, mem_starFamily] at hA hB
      exact not_disjoint_iff.mpr ⟨⟨0, hn⟩, hA.2, hB.2⟩
  have hsum := hmax.sum_le hstar
  by_contra hnot; push Not at hnot
  have hlt : ∑ j : Fin m, #(ℱ j) < ∑ j : Fin m, #(starFamily n hn (R j)) :=
    sum_lt_sum (fun j _ ↦ (hnot j).le) ⟨⟨0, hm⟩, mem_univ _, hnot ⟨0, hm⟩⟩
  omega

/-- **L319 Star-Threshold Properties**: if `ℒ` is a maximizer with `(twoLargestMax m R).1 +
(twoLargestMax m R).2 ≤ n`, `ℒ γ` is slicewise L-initial, and `#(starFamily n hn (R γ)) ≤ #(ℒ γ)`,
then:
1. every set in every `ℒ α` (`α ≠ γ`) contains `⟨0, hn⟩`;
2. `{⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ)`;
3. every generating set `E ∈ generatingFamily n (R α) (ℒ α)` (`α ≠ γ`) contains `⟨0, hn⟩`;
4. if `∀ j, familyExtent n (R j) (ℒ j) ≤ 1`, then `∀ j, ℒ j = starFamily n hn (R j)`. -/
theorem l319_properties {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    {γ : Fin m} (hlex : ∀ r ∈ R γ, IsLexInitSeg (sliceFamily (ℒ γ) r) r)
    (hstar : #(starFamily n hn (R γ)) ≤ #(ℒ γ)) :
    (∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F) ∧
      ({⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ)) ∧
      (∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E) ∧
      ((∀ j : Fin m, familyExtent n (R j) (ℒ j) ≤ 1) →
        ∀ j : Fin m, ℒ j = starFamily n hn (R j)) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hstar_card : #(starFamily n hn (R γ)) = ∑ a ∈ R γ, (n - 1).choose (a - 1) :=
    card_starFamily hn (hR γ)
  have hℒ_card : #(ℒ γ) = ∑ a ∈ R γ, #(sliceFamily (ℒ γ) a) :=
    card_eq_sum_sliceFamily (hmax.valid.subset γ)
  have hex_r : ∃ r ∈ R γ, (n - 1).choose (r - 1) ≤ #(sliceFamily (ℒ γ) r) := by
    by_contra hnot; push Not at hnot
    have hlt : ∑ a ∈ R γ, #(sliceFamily (ℒ γ) a) < ∑ a ∈ R γ, (n - 1).choose (a - 1) := by
      obtain ⟨r₀, hr₀⟩ := hRne γ
      exact sum_lt_sum (fun r hr ↦ (hnot r hr).le) ⟨r₀, hr₀, hnot r₀ hr₀⟩
    omega
  obtain ⟨r, hrR, hr_le⟩ := hex_r
  have hr_bd := mem_Icc.mp (hR γ hrR)
  have hslice_eq := isLexInitSeg_iff_eq_lexInitSeg.mp (hlex r hrR)
  have h0_eq : (0 : Fin n) = ⟨0, hn⟩ := rfl
  have hstar_sub_slice : ((univ : Finset (Fin n)).powersetCard r).filter
      (fun A ↦ (⟨0, hn⟩ : Fin n) ∈ A) ⊆ sliceFamily (ℒ γ) r := by
    rw [hslice_eq, ← h0_eq, ← lexInitSeg_choose_pred hr_bd.1]
    exact lexInitSeg_mono hr_le
  have h0_in_F : ∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F := by
    intro α hαγ F hF
    by_contra h0F
    have hFR := mem_uniformFamily.mp (hmax.valid.subset α hF)
    have hrb_le : r + #F ≤ n :=
      (Nat.add_le_add (le_max' (R γ) r hrR) (le_max' (R α) #F hFR)).trans
        ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
    have hrem : r - 1 ≤ #(((univ : Finset (Fin n)).erase ⟨0, hn⟩) \ F) := by
      rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ F, h0F⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hrem
    have h0T : ⟨0, hn⟩ ∉ T := fun h ↦ notMem_erase _ _ (mem_sdiff.mp (hT_sub h)).1
    set A := insert ⟨0, hn⟩ T
    have hAr : #A = r := by rw [card_insert_of_notMem h0T, hT_card, Nat.sub_add_cancel hr_bd.1]
    have hA_mem : A ∈ ℒ γ := sliceFamily_subset _ _ (hstar_sub_slice (mem_filter.mpr
      ⟨mem_powersetCard_univ.mpr hAr, mem_insert_self _ _⟩))
    have hdisj : Disjoint A F := disjoint_left.mpr fun x hxA hxF ↦
      (mem_insert.mp hxA).elim (fun hx0 ↦ h0F (hx0 ▸ hxF))
        fun hxT ↦ (mem_sdiff.mp (hT_sub hxT)).2 hxF
    exact hmax.valid.crossIntersecting_of_ne hαγ.symm hA_mem hF hdisj
  have hstar_sub_γ : starFamily n hn (R γ) ⊆ ℒ γ :=
    subset_of_isMaxCrossIntersectingSum_union hmax (starFamily_subset_uniformFamily n hn (R γ))
      fun j hj A hA B hB ↦ not_disjoint_iff.mpr
        ⟨⟨0, hn⟩, (mem_starFamily.mp hA).2, h0_in_F j hj B hB⟩
  have h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ) := by
    rw [mem_generatingFamily, isGeneratingSet_iff_ssubset]
    obtain ⟨a₀, ha₀⟩ := hRne γ
    have ha₀1 := (mem_Icc.mp (hR γ ha₀)).1
    refine ⟨by rw [card_singleton], ?_, fun F hF ↦ ?_, fun E' hE' _ ↦ ?_⟩
    · rw [card_singleton]; exact ha₀1.trans (le_sup (f := id) ha₀)
    · rw [mem_upSetSingleton, singleton_subset_iff] at hF
      exact hstar_sub_γ (mem_starFamily.mpr hF)
    · have := card_lt_card hE'; rw [card_singleton] at this; omega
  have h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E := by
    intro α hαγ E hE
    have hnd := two_lemma_i (hRne γ) (hRne α)
      ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
      (hmax.valid.crossIntersecting_of_ne hαγ.symm) h0_gen hE
    exact not_not.mp (disjoint_singleton_left.not.mp hnd)
  refine ⟨h0_in_F, h0_gen, h0_in_gen, fun hext j ↦ ?_⟩
  have hγ_eq : ℒ γ = starFamily n hn (R γ) := by
    have hmono := hmax.isMonotoneFamily γ
    rw [← upSet_generatingFamily_eq (hR γ) hmono, upSet_eq_biUnion_upSetSingleton]
    have hgen_eq : generatingFamily n (R γ) (ℒ γ) = {{⟨0, hn⟩}} := by
      ext E
      refine ⟨fun hE ↦ ?_, fun hE ↦ by rwa [mem_singleton.mp hE]⟩
      have hE_ne := generatingFamily_nonempty_of_mem hE
      have hE_max : setMax E ≤ 1 := (setMax_le_familyExtent hE).trans (hext γ)
      rw [mem_singleton]
      ext x
      rw [mem_singleton]
      refine ⟨fun hx ↦ Fin.ext (by
          have hlt := lt_setMax_of_mem hx
          dsimp; omega),
        fun hxeq ↦ ?_⟩
      obtain ⟨y, hy⟩ := hE_ne
      have hy0 : y = ⟨0, hn⟩ := Fin.ext (by
        have hlt := lt_setMax_of_mem hy
        dsimp; omega)
      rw [hxeq, ← hy0]; exact hy
    rw [hgen_eq]
    ext A; simp [upSetSingleton_def]
  by_cases hj : j = γ
  · exact hj ▸ hγ_eq
  · refine Subset.antisymm (fun F hF ↦ mem_starFamily.mpr
      ⟨mem_uniformFamily.mp (hmax.valid.subset j hF), h0_in_F j hj F hF⟩) ?_
    exact subset_of_isMaxCrossIntersectingSum_union hmax
      (starFamily_subset_uniformFamily n hn (R j)) fun i hij A hA B hB ↦ by
        have h0B : ⟨0, hn⟩ ∈ B := by
          by_cases hiγ : i = γ
          · rw [hiγ, hγ_eq, mem_starFamily] at hB; exact hB.2
          · exact h0_in_F i hiγ B hB
        exact not_disjoint_iff.mpr ⟨⟨0, hn⟩, (mem_starFamily.mp hA).2, h0B⟩

end LeftCompressedAndL319

/-! ### 3. Lemma `keylemma` and non-emptiness of `\overline{𝒢_γ}` -/

section KeyLemmaSection

/-- **Lemma `keylemma` (union and cardinality identity)**: if `E ∈ generatingFamily n (R i) (ℒ i)`
and `F ∈ generatingFamily n (R j) (ℒ j)` (`i ≠ j`) satisfy `setMax E ≤ l`, `setMax F ≤ l`, and
`E ∩ F = {⟨l - 1, _⟩}`, then `E ∪ F = finInitialSegment n l` and `#E + #F = l + 1`. -/
theorem keylemma_union_card {m n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hm2 : 2 ≤ m) (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hcross : IsCrossIntersectingSeq ℒ)
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j)) {i j : Fin m} (hij : i ≠ j)
    {E F : Finset (Fin n)} (hE : E ∈ generatingFamily n (R i) (ℒ i))
    (hF : F ∈ generatingFamily n (R j) (ℒ j)) (hEl : setMax E ≤ l) (hFl : setMax F ≤ l)
    (hinter : E ∩ F = {⟨l - 1, by omega⟩}) :
    E ∪ F = finInitialSegment n l ∧ #E + #F = l + 1 := by
  have hE_sub : E ⊆ finInitialSegment n l :=
    (subset_finInitialSegment_setMax E).trans (finInitialSegment_mono hEl)
  have hF_sub : F ⊆ finInitialSegment n l :=
    (subset_finInitialSegment_setMax F).trans (finInitialSegment_mono hFl)
  have hunion_eq : E ∪ F = finInitialSegment n l := by
    refine Subset.antisymm (union_subset hE_sub hF_sub) fun x hx ↦ ?_
    by_contra hxnot
    have hx_lt_l : x.val < l := mem_finInitialSegment.mp hx
    have hl_mem_F : (⟨l - 1, by omega⟩ : Fin n) ∈ F :=
      (mem_inter.mp (hinter ▸ mem_singleton_self _)).2
    have hx_ne : x ≠ ⟨l - 1, by omega⟩ := fun h ↦ hxnot (mem_union_right E (h ▸ hl_mem_F))
    have hx_lt : x < ⟨l - 1, by omega⟩ := Fin.lt_def.mpr (by
      have hne' : x.val ≠ l - 1 := fun h ↦ hx_ne (Fin.ext h)
      dsimp; omega)
    obtain ⟨F₁, hF₁, hF₁_sub⟩ := two_lemma_ii (hlc j) hx_lt hF
    have hx_not_E : x ∉ E := fun h ↦ hxnot (mem_union_left F h)
    have hx_not_F : x ∉ F := fun h ↦ hxnot (mem_union_right E h)
    rw [coordShiftSingle_of_mem hl_mem_F hx_not_F] at hF₁_sub
    have hdisj : Disjoint F₁ E := disjoint_left.mpr fun z hzF₁ hzE ↦ by
      have hz' := hF₁_sub hzF₁
      rcases mem_insert.mp hz' with rfl | hz_er
      · exact hx_not_E hzE
      · have hz_inter : z ∈ E ∩ F := mem_inter.mpr ⟨hzE, mem_of_mem_erase hz_er⟩
        rw [hinter, mem_singleton] at hz_inter
        exact (mem_erase.mp hz_er).1 hz_inter
    exact two_lemma_i (hRne j) (hRne i)
      ((max'_add_max'_le_twoLargestMax hm2 hRne hij.symm).trans hn_k)
      (hcross.crossIntersecting_of_ne hij.symm) hF₁ hE hdisj
  have hcard : #E + #F = l + 1 := by
    have h := card_union_add_card_inter E F
    rw [hunion_eq, hinter, card_finInitialSegment_of_le hln, card_singleton] at h
    omega
  exact ⟨hunion_eq, hcard⟩

private lemma insert_sdiff_invol {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) {E : Finset (Fin n)}
    (hE_sub : E ⊆ finInitialSegment n l) (hl_mem : (⟨l - 1, by omega⟩ : Fin n) ∈ E) :
    let φ : Finset (Fin n) → Finset (Fin n) :=
      fun A ↦ insert ⟨l - 1, by omega⟩ (finInitialSegment n l \ A)
    φ (φ E) = E ∧ E ∩ φ E = {⟨l - 1, by omega⟩} ∧ E ∪ φ E = finInitialSegment n l ∧
      #(φ E) = l + 1 - #E := by
  intro φ
  have hl_seg : (⟨l - 1, by omega⟩ : Fin n) ∈ finInitialSegment n l :=
    mem_finInitialSegment.mpr (by dsimp; omega)
  have hφ_sub : φ E ⊆ finInitialSegment n l :=
    insert_subset_iff.mpr ⟨hl_seg, sdiff_subset⟩
  have hφφ : φ (φ E) = E := by
    ext x
    simp only [φ, mem_insert, mem_sdiff, mem_finInitialSegment]
    constructor
    · rintro (rfl | ⟨hxlt, hnot⟩)
      · exact hl_mem
      · by_contra hxE; exact hnot (Or.inr ⟨hxlt, hxE⟩)
    · intro hxE
      by_cases hx : x = ⟨l - 1, by omega⟩
      · exact Or.inl hx
      · refine Or.inr ⟨mem_finInitialSegment.mp (hE_sub hxE), fun h ↦ ?_⟩
        rcases h with rfl | ⟨_, hxnot⟩
        · exact hx rfl
        · exact hxnot hxE
  have hinter : E ∩ φ E = {⟨l - 1, by omega⟩} := by
    ext x
    simp only [φ, mem_inter, mem_insert, mem_sdiff, mem_singleton]
    refine ⟨fun ⟨hxE, h⟩ ↦ h.elim id fun h' ↦ (h'.2 hxE).elim, fun hx ↦ ?_⟩
    rw [hx]; exact ⟨hl_mem, Or.inl rfl⟩
  have hunion : E ∪ φ E = finInitialSegment n l := by
    refine Subset.antisymm (union_subset hE_sub hφ_sub) fun x hx ↦ ?_
    by_cases hxE : x ∈ E
    · exact mem_union_left _ hxE
    · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hx, hxE⟩))
  have hcard : #(φ E) = l + 1 - #E := by
    have h := card_union_add_card_inter E (φ E)
    rw [hunion, hinter, card_finInitialSegment_of_le hln, card_singleton] at h
    omega
  exact ⟨hφφ, hinter, hunion, hcard⟩

/-- **Lemma `keylemma` (per-set complementary partner)**: for any `E ∈ sliceFamily
(boundaryGeneratingFamily n (R i) (ℒ i) l) u` with `1 < u ≤ l`, there exists `j ≠ i` such that
`insert ⟨l - 1, _⟩ (finInitialSegment n l \ E)` lies in
`sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u)`. -/
theorem keylemma_exists_for {m n l u : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u ≤ l) {i : Fin m} {E : Finset (Fin n)}
    (hE : E ∈ sliceFamily (boundaryGeneratingFamily n (R i) (ℒ i) l) u) :
    ∃ j : Fin m, j ≠ i ∧
      insert ⟨l - 1, by
        have : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
        omega⟩ (finInitialSegment n l \ E) ∈
        sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u) := by
  have hl1 : 1 ≤ l := by omega
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  rw [mem_sliceFamily, mem_boundaryGeneratingFamily_iff] at hE
  rcases hE with ⟨⟨hE_gen, hE_max⟩, hEu⟩
  have hE_ne := generatingFamily_nonempty_of_mem hE_gen
  have hpred_E : ⟨l - 1, by omega⟩ ∈ E := pred_mem_of_setMax_eq hE_ne hE_max
  set E' : Finset (Fin n) := E.erase ⟨l - 1, by omega⟩
  have hE'_card : #E' = u - 1 := by rw [card_erase_of_mem hpred_E, hEu]
  have hE'_1 : 1 ≤ #E' := by omega
  have hE'_ss : E' ⊂ E := erase_ssubset hpred_E
  have hE_gen_spec := isGeneratingSet_iff_ssubset.mp (mem_generatingFamily.mp hE_gen)
  have hE'_not : ¬ (upSetSingleton n (R i) E' ⊆ ℒ i) := hE_gen_spec.2.2.2 E' hE'_ss hE'_1
  have hex_F : ∃ j : Fin m, j ≠ i ∧ ∃ F ∈ generatingFamily n (R j) (ℒ j), Disjoint E' F := by
    by_contra hnot; push Not at hnot
    refine hE'_not (subset_of_isMaxCrossIntersectingSum_union hmax
      (fun _ hA ↦ mem_uniformFamily.mpr (mem_upSetSingleton.mp hA).1)
      fun j hji A hA B hB hdisj ↦ ?_)
    have hB' : B ∈ upSet n (R j) (generatingFamily n (R j) (ℒ j)) := by
      rwa [upSet_generatingFamily_eq (hR j) (hmono j)]
    rcases mem_upSet.mp hB' with ⟨_, F, hF, hFB⟩
    exact hnot j hji F hF (hdisj.mono (mem_upSetSingleton.mp hA).2 hFB)
  obtain ⟨j, hji, F, hF, hE'F_disj⟩ := hex_F
  have hEF_nd := two_lemma_i (hRne i) (hRne j)
    ((max'_add_max'_le_twoLargestMax hm hRne hji.symm).trans hn_k)
    (hmax.valid.crossIntersecting_of_ne hji.symm) hE_gen hF
  have hinter : E ∩ F = {⟨l - 1, by omega⟩} := by
    rw [not_disjoint_iff] at hEF_nd
    obtain ⟨x, hxE, hxF⟩ := hEF_nd
    have hx_eq : x = ⟨l - 1, by omega⟩ := by
      by_contra hne
      exact disjoint_left.mp hE'F_disj (mem_erase.mpr ⟨hne, hxE⟩) hxF
    ext y
    simp only [mem_inter, mem_singleton]
    refine ⟨fun ⟨hyE, hyF⟩ ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hne
      exact disjoint_left.mp hE'F_disj (mem_erase.mpr ⟨hne, hyE⟩) hyF
    · rw [hy]; exact ⟨hpred_E, hx_eq ▸ hxF⟩
  have hFl_le : setMax F ≤ l := hl_eq ▸ (setMax_le_familyExtent hF).trans
    (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ j))
  obtain ⟨hunion_eq, hcard⟩ := keylemma_union_card hl1 hln hRne hm hn_k
    hmax.valid.crossIntersectingSeq hlc hji.symm hE_gen hF hE_max.le hFl_le hinter
  have hFl_eq : setMax F = l := by
    refine le_antisymm hFl_le ?_
    have hl_mem_F : (⟨l - 1, by omega⟩ : Fin n) ∈ F :=
      (mem_inter.mp (hinter ▸ mem_singleton_self _)).2
    have hlt := lt_setMax_of_mem hl_mem_F
    change l - 1 < setMax F at hlt
    omega
  have hF_eq : F = insert ⟨l - 1, by omega⟩ (finInitialSegment n l \ E) := by
    ext x
    simp only [mem_insert, mem_sdiff]
    constructor
    · intro hxF
      by_cases hx : x = ⟨l - 1, by omega⟩
      · exact Or.inl hx
      · refine Or.inr ⟨hunion_eq ▸ mem_union_right E hxF, fun hxE ↦ ?_⟩
        have hx_inter : x ∈ E ∩ F := mem_inter.mpr ⟨hxE, hxF⟩
        rw [hinter, mem_singleton] at hx_inter
        exact hx hx_inter
    · rintro (rfl | ⟨hxI, hxE⟩)
      · exact (mem_inter.mp (hinter ▸ mem_singleton_self _)).2
      · rw [← hunion_eq, mem_union] at hxI
        exact hxI.resolve_left hxE
  refine ⟨j, hji, ?_⟩
  rw [← hF_eq]
  exact mem_sliceFamily.mpr ⟨mem_boundaryGeneratingFamily_iff.mpr ⟨hF, hFl_eq⟩, by omega⟩

/-- **Lemma `keylemma` (full statement)**: for a slicewise L-initial, monotone, left-compressed
maximizer `ℒ` with `2 ≤ m`, `0 < n`, `R j ⊆ Icc 1 n`, and `(twoLargestMax m R).1 +
(twoLargestMax m R).2 ≤ n`, whenever `1 < u ≤ l` and `sliceFamily (boundaryGeneratingFamily n
(R i) (ℒ i) l) u` is non-empty, there exists `j ≠ i` such that:
1. `(sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u)).Nonempty`;
2. for all `E ∈ G_i`, `F ∈ G_j` with `E ∩ F = {⟨l - 1, _⟩}`, `E ∪ F = finInitialSegment n l` and
   `#E + #F = l + 1`;
3. `#(sliceFamily (boundaryGeneratingFamily n (R i) (ℒ i) l) u) = #(sliceFamily
   (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u))`. -/
theorem keylemma {m n l u : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hlex : ∀ j : Fin m, ∀ r ∈ R j, IsLexInitSeg (sliceFamily (ℒ j) r) r)
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u ≤ l) {i : Fin m}
    (hB_ne : (sliceFamily (boundaryGeneratingFamily n (R i) (ℒ i) l) u).Nonempty) :
    ∃ j : Fin m, j ≠ i ∧
      (sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u)).Nonempty ∧
      (∀ E ∈ generatingFamily n (R i) (ℒ i), ∀ F ∈ generatingFamily n (R j) (ℒ j),
        E ∩ F = {⟨l - 1, by
          have : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
          omega⟩} →
        E ∪ F = finInitialSegment n l ∧ #E + #F = l + 1) ∧
      #(sliceFamily (boundaryGeneratingFamily n (R i) (ℒ i) l) u) =
        #(sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) (l + 1 - u)) := by
  have hl1 : 1 ≤ l := by omega
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  obtain ⟨γ, hstar_γ⟩ := exists_star_le_of_isMaxCrossIntersectingSum (by omega) hn hRne hR hmax
  obtain ⟨h0_in_F, h0_gen, h0_in_gen, _⟩ :=
    l319_properties hm hn hRne hR hn_k hmax (hlex γ) hstar_γ
  let φ : Finset (Fin n) → Finset (Fin n) :=
    fun A ↦ insert ⟨l - 1, by omega⟩ (finInitialSegment n l \ A)
  have h_ne_γ_card_eq : ∀ {i' : Fin m} {u' : ℕ}, i' ≠ γ → 1 < u' → u' ≤ l →
      (sliceFamily (boundaryGeneratingFamily n (R i') (ℒ i') l) u').Nonempty →
      #(sliceFamily (boundaryGeneratingFamily n (R i') (ℒ i') l) u') =
        #(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) (l + 1 - u')) := by
    intro i' u' hi'γ hu'1 hu'l hBi'
    obtain ⟨E₀, hE₀⟩ := hBi'
    have hE₀_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE₀).1
    have hu'_le_sup : u' ≤ (R i').sup id :=
      (mem_sliceFamily.mp hE₀).2 ▸ (isGeneratingSet_iff.mp (mem_generatingFamily.mp hE₀_bd.1)).2.1
    have h_map_to_γ : ∀ E ∈ sliceFamily (boundaryGeneratingFamily n (R i') (ℒ i') l) u',
        φ E ∈ sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) (l + 1 - u') := by
      intro E hE
      obtain ⟨j, _, hj_mem⟩ :=
        keylemma_exists_for hm hRne hR hn_k hmax hmono hlc hl_eq hu'1 hu'l hE
      have h0E : ⟨0, hn⟩ ∈ E :=
        h0_in_gen i' hi'γ E (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE).1).1
      have h0_ne_pred : (⟨0, hn⟩ : Fin n) ≠ ⟨l - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h0_not_φ : ⟨0, hn⟩ ∉ φ E := fun h ↦ (mem_insert.mp h).elim h0_ne_pred
        fun h' ↦ (mem_sdiff.mp h').2 h0E
      have hjγ : j = γ := by
        by_contra hjne
        exact h0_not_φ (h0_in_gen j hjne (φ E)
          (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hj_mem).1).1)
      exact hjγ ▸ hj_mem
    have h_map_from_γ :
        ∀ F ∈ sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) (l + 1 - u'),
          φ F ∈ sliceFamily (boundaryGeneratingFamily n (R i') (ℒ i') l) u' := by
      intro F hF
      have hF_copy := hF
      rw [mem_sliceFamily, mem_boundaryGeneratingFamily_iff] at hF
      rcases hF with ⟨⟨hF_gen, hF_max⟩, hFcard⟩
      have hF_ne := generatingFamily_nonempty_of_mem hF_gen
      have hpred_F : ⟨l - 1, by omega⟩ ∈ F := pred_mem_of_setMax_eq hF_ne hF_max
      have hF_sub : F ⊆ finInitialSegment n l := hF_max ▸ subset_finInitialSegment_setMax F
      obtain ⟨_, hinter, _, hφcard⟩ := insert_sdiff_invol hl1 hln hF_sub hpred_F
      have hφcard' : #(φ F) = l + 1 - #F := hφcard
      have hE'_card : #(φ F) = u' := by omega
      have hF_ne_zero : F ≠ {⟨0, hn⟩} := fun heq ↦ by
        have h1 := heq ▸ hF_max; rw [setMax_singleton] at h1; dsimp at h1; omega
      have h0_not_F : ⟨0, hn⟩ ∉ F := fun h0F ↦ by
        have hss : ({⟨0, hn⟩} : Finset (Fin n)) ⊂ F :=
          Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr h0F, hF_ne_zero.symm⟩
        have h0_spec := isGeneratingSet_iff.mp (mem_generatingFamily.mp h0_gen)
        exact (isGeneratingSet_iff_ssubset.mp (mem_generatingFamily.mp hF_gen)).2.2.2
          {⟨0, hn⟩} hss (by rw [card_singleton]) h0_spec.2.2.1
      have h0_in_φF : ⟨0, hn⟩ ∈ φ F :=
        mem_insert_of_mem (mem_sdiff.mpr
          ⟨mem_finInitialSegment.mpr (show (⟨0, hn⟩ : Fin n).val < l by dsimp; omega), h0_not_F⟩)
      have hcross_φF_γ : ∀ G ∈ generatingFamily n (R γ) (ℒ γ), ¬ Disjoint (φ F) G := by
        intro G hG
        by_cases hu'l_eq : u' = l
        · have hF1 : #F = 1 := by omega
          obtain ⟨x, hFx⟩ := card_eq_one.mp hF1
          have hx_eq : x = ⟨l - 1, by omega⟩ := by
            have hp : ⟨l - 1, by omega⟩ ∈ ({x} : Finset (Fin n)) := hFx ▸ hpred_F
            exact (mem_singleton.mp hp).symm
          have hFeq : F = {⟨l - 1, by omega⟩} := hFx.trans (congrArg singleton hx_eq)
          have hφF_eq : φ F = finInitialSegment n l := by
            refine Subset.antisymm (insert_subset_iff.mpr
              ⟨mem_finInitialSegment.mpr (by dsimp; omega), sdiff_subset⟩) fun y hy ↦ ?_
            by_cases hy_pred : y = ⟨l - 1, by omega⟩
            · exact mem_insert.mpr (Or.inl hy_pred)
            · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hy, ?_⟩)
              rw [hFeq, mem_singleton]; exact hy_pred
          rw [hφF_eq]
          obtain ⟨y, hy⟩ := generatingFamily_nonempty_of_mem hG
          have hy_sub : y ∈ finInitialSegment n l := mem_finInitialSegment.mpr
            ((lt_setMax_of_mem hy).trans_le (hl_eq ▸ (setMax_le_familyExtent hG).trans
              (le_sup (f := fun k ↦ familyExtent n (R k) (ℒ k)) (mem_univ γ))))
          exact not_disjoint_iff.mpr ⟨y, hy_sub, hy⟩
        · have h1_lt : 1 < l + 1 - u' := by omega
          obtain ⟨α, hαγ, hφF_α⟩ :=
            keylemma_exists_for hm hRne hR hn_k hmax hmono hlc hl_eq h1_lt (by omega) hF_copy
          exact two_lemma_i (hRne α) (hRne γ)
            ((max'_add_max'_le_twoLargestMax hm hRne hαγ).trans hn_k)
            (hmax.valid.crossIntersecting_of_ne hαγ)
            (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hφF_α).1).1 hG
      have hφF_sub_ℒ : upSetSingleton n (R i') (φ F) ⊆ ℒ i' :=
        subset_of_isMaxCrossIntersectingSum_union hmax
          (fun _ hA ↦ mem_uniformFamily.mpr (mem_upSetSingleton.mp hA).1)
          fun j hji A hA B hB hdisj ↦ by
            rw [mem_upSetSingleton] at hA
            by_cases hjγ : j = γ
            · subst hjγ
              have hB' : B ∈ upSet n (R j) (generatingFamily n (R j) (ℒ j)) := by
                rwa [upSet_generatingFamily_eq (hR j) (hmono j)]
              rcases mem_upSet.mp hB' with ⟨_, G, hG, hGB⟩
              exact hcross_φF_γ G hG (hdisj.mono hA.2 hGB)
            · exact not_disjoint_iff.mpr
                ⟨⟨0, hn⟩, hA.2 h0_in_φF, h0_in_F j hjγ B hB⟩ hdisj
      obtain ⟨E₀, hE₀, hE₀_sub⟩ := exists_mem_generatingFamily_subset (by omega : 1 ≤ #(φ F))
        (hE'_card ▸ hu'_le_sup) hφF_sub_ℒ
      have hE₀F_nd := two_lemma_i (hRne i') (hRne γ)
        ((max'_add_max'_le_twoLargestMax hm hRne hi'γ).trans hn_k)
        (hmax.valid.crossIntersecting_of_ne hi'γ) hE₀ hF_gen
      have hE₀F_inter : E₀ ∩ F = {⟨l - 1, by omega⟩} := by
        rw [not_disjoint_iff] at hE₀F_nd
        obtain ⟨x, hxE₀, hxF⟩ := hE₀F_nd
        have hx_mem : x ∈ φ F ∩ F := mem_inter.mpr ⟨hE₀_sub hxE₀, hxF⟩
        have hinter_symm : φ F ∩ F = {⟨l - 1, by omega⟩} := by rw [inter_comm]; exact hinter
        rw [hinter_symm, mem_singleton] at hx_mem
        ext y
        simp only [mem_inter, mem_singleton]
        refine ⟨fun ⟨hyE₀, hyF⟩ ↦ ?_, fun hy ↦ ?_⟩
        · have hy' : y ∈ φ F ∩ F := mem_inter.mpr ⟨hE₀_sub hyE₀, hyF⟩
          rwa [hinter_symm, mem_singleton] at hy'
        · rw [hy, ← hx_mem]; exact ⟨hxE₀, hxF⟩
      have hE₀l_le : setMax E₀ ≤ l := hl_eq ▸ (setMax_le_familyExtent hE₀).trans
        (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ i'))
      obtain ⟨_, hcard_sum⟩ := keylemma_union_card hl1 hln hRne hm hn_k
        hmax.valid.crossIntersectingSeq hlc hi'γ hE₀ hF_gen hE₀l_le hF_max.le hE₀F_inter
      have hE₀_eq : E₀ = φ F := eq_of_subset_of_card_le hE₀_sub (by omega)
      have hE₀_max : setMax E₀ = l := by
        refine le_antisymm hE₀l_le ?_
        have hl_mem_E₀ : (⟨l - 1, by omega⟩ : Fin n) ∈ E₀ :=
          (mem_inter.mp (hE₀F_inter ▸ mem_singleton_self _)).1
        have hlt := lt_setMax_of_mem hl_mem_E₀
        change l - 1 < setMax E₀ at hlt
        omega
      rw [← hE₀_eq]
      exact mem_sliceFamily.mpr ⟨mem_boundaryGeneratingFamily_iff.mpr ⟨hE₀, hE₀_max⟩, by omega⟩
    have hinj₁ : Set.InjOn φ
        (sliceFamily (boundaryGeneratingFamily n (R i') (ℒ i') l) u' : Set (Finset (Fin n))) := by
      intro E₁ hE₁ E₂ hE₂ heq
      have h1 := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp (mem_coe.mp hE₁)).1
      have h2 := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp (mem_coe.mp hE₂)).1
      have hp1 : (⟨l - 1, by omega⟩ : Fin n) ∈ E₁ :=
        pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem h1.1) h1.2
      have hp2 : (⟨l - 1, by omega⟩ : Fin n) ∈ E₂ :=
        pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem h2.1) h2.2
      have hi1 := (insert_sdiff_invol hl1 hln (h1.2 ▸ subset_finInitialSegment_setMax E₁) hp1).1
      have hi2 := (insert_sdiff_invol hl1 hln (h2.2 ▸ subset_finInitialSegment_setMax E₂) hp2).1
      calc E₁ = φ (φ E₁) := hi1.symm
        _ = φ (φ E₂) := congrArg φ heq
        _ = E₂ := hi2
    have hinj₂ : Set.InjOn φ
        (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l)
          (l + 1 - u') : Set (Finset (Fin n))) := by
      intro F₁ hF₁ F₂ hF₂ heq
      have h1 := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp (mem_coe.mp hF₁)).1
      have h2 := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp (mem_coe.mp hF₂)).1
      have hp1 : (⟨l - 1, by omega⟩ : Fin n) ∈ F₁ :=
        pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem h1.1) h1.2
      have hp2 : (⟨l - 1, by omega⟩ : Fin n) ∈ F₂ :=
        pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem h2.1) h2.2
      have hi1 := (insert_sdiff_invol hl1 hln (h1.2 ▸ subset_finInitialSegment_setMax F₁) hp1).1
      have hi2 := (insert_sdiff_invol hl1 hln (h2.2 ▸ subset_finInitialSegment_setMax F₂) hp2).1
      calc F₁ = φ (φ F₁) := hi1.symm
        _ = φ (φ F₂) := congrArg φ heq
        _ = F₂ := hi2
    exact le_antisymm
      (card_le_card_of_injOn φ h_map_to_γ hinj₁)
      (card_le_card_of_injOn φ h_map_from_γ hinj₂)
  obtain ⟨E, hE⟩ := hB_ne
  obtain ⟨j, hji, hφE⟩ := keylemma_exists_for hm hRne hR hn_k hmax hmono hlc hl_eq hu1 hul hE
  refine ⟨j, hji, ⟨_, hφE⟩, fun E₁ hE₁ F₁ hF₁ hinter ↦ ?_, ?_⟩
  · have hE₁_le : setMax E₁ ≤ l := hl_eq ▸ (setMax_le_familyExtent hE₁).trans
      (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ i))
    have hF₁_le : setMax F₁ ≤ l := hl_eq ▸ (setMax_le_familyExtent hF₁).trans
      (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ j))
    exact keylemma_union_card hl1 hln hRne hm hn_k hmax.valid.crossIntersectingSeq hlc hji.symm
      hE₁ hF₁ hE₁_le hF₁_le hinter
  · by_cases hiγ : i = γ
    · subst hiγ
      have hjne : j ≠ i := hji
      have hu'_1 : 1 < l + 1 - u := by
        have hE_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE).1
        have hEu : #E = u := (mem_sliceFamily.mp hE).2
        have hE_ne_zero : E ≠ {⟨0, hn⟩} := fun heq ↦ by
          have h1 := heq ▸ hE_bd.2; rw [setMax_singleton] at h1; dsimp at h1; omega
        have h0_not_E : ⟨0, hn⟩ ∉ E := fun h0E ↦ by
          have hss : ({⟨0, hn⟩} : Finset (Fin n)) ⊂ E :=
            Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr h0E, hE_ne_zero.symm⟩
          have h0_spec := isGeneratingSet_iff.mp (mem_generatingFamily.mp h0_gen)
          exact (isGeneratingSet_iff_ssubset.mp (mem_generatingFamily.mp hE_bd.1)).2.2.2
            {⟨0, hn⟩} hss (by rw [card_singleton]) h0_spec.2.2.1
        have hE_ss : E ⊂ finInitialSegment n l :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hE_bd.2 ▸ subset_finInitialSegment_setMax E,
            fun heq ↦ h0_not_E (heq ▸ mem_finInitialSegment.mpr
              (show (⟨0, hn⟩ : Fin n).val < l by dsimp; omega))⟩
        have hlt := card_lt_card hE_ss
        rw [card_finInitialSegment_of_le hln, hEu] at hlt
        omega
      have heq := h_ne_γ_card_eq hjne hu'_1 (by omega) ⟨_, hφE⟩
      rw [show l + 1 - (l + 1 - u) = u by omega] at heq
      exact heq.symm
    · have hjγ : j = γ := by
        by_contra hjne
        have hE_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE).1
        have h0E := h0_in_gen i hiγ E hE_bd.1
        have h0_ne_pred : (⟨0, hn⟩ : Fin n) ≠ ⟨l - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h0_not_φ : ⟨0, hn⟩ ∉ φ E := fun h ↦ (mem_insert.mp h).elim h0_ne_pred
          fun h' ↦ (mem_sdiff.mp h').2 h0E
        exact h0_not_φ (h0_in_gen j hjne (φ E)
          (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hφE).1).1)
      subst hjγ
      exact h_ne_γ_card_eq hiγ hu1 hul ⟨E, hE⟩

/-- **L335**: if `{⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ)`, `∀ α ≠ γ, ∀ X ∈ generatingFamily n
(R α) (ℒ α), ⟨0, hn⟩ ∈ X`, and `l = univ.sup (fun j ↦ familyExtent n (R j) (ℒ j))` satisfies
`1 < l`, then there exists `1 ≤ u < l` such that
`(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u).Nonempty`. -/
theorem exists_boundary_gamma_lt {m n l : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hl1 : 1 < l) {γ : Fin m}
    (h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ))
    (h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ X ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ X) :
    ∃ u : ℕ, 1 ≤ u ∧ u < l ∧
      (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u).Nonempty := by
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  have hex_α : ∃ α : Fin m, (boundaryGeneratingFamily n (R α) (ℒ α) l).Nonempty := by
    have huniv : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hl_sup' : (univ : Finset (Fin m)).sup' huniv (fun j ↦ familyExtent n (R j) (ℒ j)) = l := by
      rw [sup'_eq_sup huniv, ← hl_eq]
    obtain ⟨α, _, hα_ext⟩ := exists_mem_eq_sup' huniv (fun j ↦ familyExtent n (R j) (ℒ j))
    have hα_l : familyExtent n (R α) (ℒ α) = l := by rw [← hl_sup', hα_ext]
    have hGne : (generatingFamily n (R α) (ℒ α)).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : familyExtent n (R α) (ℒ α) = 0 := by rw [familyExtent_def, hemp]; simp
      omega
    obtain ⟨E, hE, hE_max⟩ := exists_mem_eq_sup' hGne setMax
    have hl_E : setMax E = l := by
      rw [← hα_l, familyExtent_def, ← sup'_eq_sup hGne]; exact hE_max.symm
    exact ⟨α, E, mem_boundaryGeneratingFamily_iff.mpr ⟨hE, hl_E⟩⟩
  obtain ⟨α, E, hE⟩ := hex_α
  have hbd_γ_ne : (boundaryGeneratingFamily n (R γ) (ℒ γ) l).Nonempty := by
    by_cases hαγ : α = γ
    · exact hαγ ▸ ⟨E, hE⟩
    · have hE_bd := mem_boundaryGeneratingFamily_iff.mp hE
      have h0E := h0_in_gen α hαγ E hE_bd.1
      have h0_ne_pred : (⟨0, hn⟩ : Fin n) ≠ ⟨l - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hpred_E := pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem hE_bd.1) hE_bd.2
      have hE_gt1 : 1 < #E := by
        have h2 : ({⟨0, hn⟩, ⟨l - 1, by omega⟩} : Finset (Fin n)) ⊆ E :=
          insert_subset_iff.mpr ⟨h0E, singleton_subset_iff.mpr hpred_E⟩
        have hc := card_le_card h2
        rwa [card_pair h0_ne_pred] at hc
      have hE_le : #E ≤ l := by
        have h := card_le_card (hE_bd.2 ▸ subset_finInitialSegment_setMax E)
        rwa [card_finInitialSegment_of_le hln] at h
      obtain ⟨β, _, hφE⟩ := keylemma_exists_for hm hRne hR hn_k hmax hmono hlc hl_eq
        hE_gt1 hE_le (mem_sliceFamily.mpr ⟨hE, rfl⟩)
      have hφ_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hφE).1
      have h0_not_φ : ⟨0, hn⟩ ∉ insert ⟨l - 1, by omega⟩ (finInitialSegment n l \ E) := fun h ↦
        (mem_insert.mp h).elim h0_ne_pred fun h' ↦ (mem_sdiff.mp h').2 h0E
      have hβγ : β = γ := by
        by_contra hβne
        exact h0_not_φ (h0_in_gen β hβne _ hφ_bd.1)
      exact hβγ ▸ ⟨_, (mem_sliceFamily.mp hφE).1⟩
  obtain ⟨F, hF⟩ := hbd_γ_ne
  have hF_bd := mem_boundaryGeneratingFamily_iff.mp hF
  have hF_ne := generatingFamily_nonempty_of_mem hF_bd.1
  have hF_ne_zero : F ≠ {⟨0, hn⟩} := fun heq ↦ by
    have h1 := heq ▸ hF_bd.2; rw [setMax_singleton] at h1; dsimp at h1; omega
  have h0_not_F : ⟨0, hn⟩ ∉ F := fun h0F ↦ by
    have hss : ({⟨0, hn⟩} : Finset (Fin n)) ⊂ F :=
      Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr h0F, hF_ne_zero.symm⟩
    have h0_spec := isGeneratingSet_iff.mp (mem_generatingFamily.mp h0_gen)
    exact (isGeneratingSet_iff_ssubset.mp (mem_generatingFamily.mp hF_bd.1)).2.2.2
      {⟨0, hn⟩} hss (by rw [card_singleton]) h0_spec.2.2.1
  have hF_ss : F ⊂ finInitialSegment n l :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hF_bd.2 ▸ subset_finInitialSegment_setMax F,
      fun heq ↦ h0_not_F (heq ▸ mem_finInitialSegment.mpr
        (show (⟨0, hn⟩ : Fin n).val < l by dsimp; omega))⟩
  have hF_lt : #F < l := by
    have := card_lt_card hF_ss
    rwa [card_finInitialSegment_of_le hln] at this
  exact ⟨#F, hF_ne.card_pos, hF_lt, F, mem_sliceFamily.mpr ⟨hF, rfl⟩⟩

end KeyLemmaSection

end Papers.arxiv_2411_18426
end
