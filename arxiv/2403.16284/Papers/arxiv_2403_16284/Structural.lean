module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.MultisetExternal

/-!
# Section 2.2: Structural Transformations, Coset Lifting, and Sequence Correspondences

This file formalizes Section 2.2 (`main.tex:273-367`) of Huczynska and Hume
(`arXiv:2403.16284`), including:

- `thm_mul_combinations_*` / `thm_combinations_*` (`\label{thm:combinations}`,
  `main.tex:281-291`): complementation of one or all blocks, left-translation of a block,
  multiset union and disjoint set union of compatible families, and multiset/disjoint-union
  replication by translates in arbitrary (possibly non-abelian) finite groups.
- `liftCosets` and `thm_cosets` (`\label{thm:cosets}`, `main.tex:324-327`): lifting non-disjoint
  GPSEDFs along quotient maps `G → G ⧸ H`.
- `IsBinarySeq`, `seqWeight`, `seqOfFinset`, `finsetOfSeq`, `seqOfMultiset`, `multisetOfSeq`,
  `seqCrossCorr`, `thm_bin_seq_sets`, and `thm_multi_seq` (`\label{sequenceset}`,
  `\label{BinSeqSets}`, `\label{thm:multi_seq}`, `main.tex:337-367`).
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

@[to_additive]
private lemma mulDiffCount_univ_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) :
    Finset.mulDiffCount (Finset.univ : Finset G) B g = #B := by
  rw [Finset.mulDiffCount_eq_card_filter_div]
  have hbij : ((Finset.univ : Finset G) ×ˢ B).filter (fun p ↦ p.1 / p.2 = g) =
      B.map ⟨fun b ↦ (g * b, b), fun b₁ b₂ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_map, Prod.ext_iff]
    constructor
    · rintro ⟨hb, hab⟩
      refine ⟨b, hb, ?_, rfl⟩
      exact (div_eq_iff_eq_mul.mp hab).symm
    · rintro ⟨b', hb', rfl, rfl⟩
      exact ⟨hb', mul_div_cancel_right g b'⟩
  rw [hbij, Finset.card_map]

@[to_additive]
private lemma mulDiffCount_sdiff_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    Finset.mulDiffCount (Finset.univ \ A) B g = #B - Finset.mulDiffCount A B g := by
  have huniv : ((Finset.univ : Finset G) \ A).val + A.val =
      (Finset.univ : Finset G).val := by
    have hdisj : Disjoint (Finset.univ \ A) A := disjoint_sdiff_self_left
    have hun : (Finset.univ \ A) ∪ A = (Finset.univ : Finset G) := by
      ext x; simp
    rw [← Finset.disjUnion_val _ _ hdisj, Finset.disjUnion_eq_union, hun]
  have hadd := congrArg (fun M ↦ Multiset.mulDiffCount M B.val g) huniv
  rw [Multiset.mulDiffCount_add_left] at hadd
  simp only [← Finset.mulDiffCount_eq_multiset_mulDiffCount, mulDiffCount_univ_left] at hadd
  omega

@[to_additive]
private lemma mulDiffCount_sdiff_right {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    Finset.mulDiffCount A (Finset.univ \ B) g = #A - Finset.mulDiffCount A B g := by
  calc Finset.mulDiffCount A (Finset.univ \ B) g
      = Finset.mulDiffCount A (Finset.univ \ B) g⁻¹⁻¹ := by rw [inv_inv]
    _ = Finset.mulDiffCount (Finset.univ \ B) A g⁻¹ := Finset.mulDiffCount_inv_comm _ _ _
    _ = #A - Finset.mulDiffCount B A g⁻¹ := mulDiffCount_sdiff_left B A g⁻¹
    _ = #A - Finset.mulDiffCount A B g := by rw [Finset.mulDiffCount_inv_comm]

@[to_additive]
private lemma finset_mulDiffCount_image_mul_left_left {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (x g : G) :
    Finset.mulDiffCount (A.image (x * ·)) B g = Finset.mulDiffCount A B (x⁻¹ * g) := by
  have himg : A.image (x * ·) = A.map ⟨(x * ·), mul_right_injective x⟩ :=
    (Finset.map_eq_image ⟨(x * ·), mul_right_injective x⟩ A).symm
  rw [Finset.mulDiffCount_eq_multiset_mulDiffCount,
    Finset.mulDiffCount_eq_multiset_mulDiffCount, himg, Finset.map_val]
  exact Multiset.mulDiffCount_map_mul_left_left A.val B.val x g

@[to_additive]
private lemma finset_mulDiffCount_image_mul_left_right {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (x g : G) :
    Finset.mulDiffCount A (B.image (x * ·)) g = Finset.mulDiffCount A B (g * x) := by
  have himg : B.image (x * ·) = B.map ⟨(x * ·), mul_right_injective x⟩ :=
    (Finset.map_eq_image ⟨(x * ·), mul_right_injective x⟩ B).symm
  rw [Finset.mulDiffCount_eq_multiset_mulDiffCount,
    Finset.mulDiffCount_eq_multiset_mulDiffCount, himg, Finset.map_val]
  exact Multiset.mulDiffCount_map_mul_left_right A.val B.val x g

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

end PrivateHelpers

public section

/-! ### Theorem `thm:combinations` (`main.tex:281-291`) -/

section Combinations

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- Theorem (`\label{thm:combinations}` (i), `main.tex:284`, multiplicative): complementing a
single block `j` in a non-disjoint `(v, m; k)`-GPSEDF replaces `k j` with `v - k j`. -/
@[to_additive thm_combinations_compl_one
/-- Theorem (`\label{thm:combinations}` (i), `main.tex:284`): complementing a single block `j` in
an additive non-disjoint `(v, m; k)`-GPSEDF replaces `k j` with `v - k j`. -/]
theorem thm_mul_combinations_compl_one [DecidableEq ι] {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointGPSEDF v m k F) (j : ι) :
    IsMulNonDisjointGPSEDF v m (Function.update k j (v - k j))
      (Function.update F j (Finset.univ \ F j)) := by
  rw [isMulNonDisjointGPSEDF_iff] at hF
  refine IsMulNonDisjointGPSEDF.of_const hF.1 hF.2.1 ?_ ?_
  · intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, Function.update_self, Finset.card_sdiff]
      simp [Finset.card_univ, hF.1, hF.2.2.1]
    · simp [Function.update_of_ne hi, hF.2.2.1 i]
  · intro a b hab
    by_cases ha : a = j
    · subst ha
      have hne : b ≠ a := hab.symm
      refine ⟨#((F b)) - (k a * k b) / v, fun g ↦ ?_⟩
      simp only [Function.update_self, Function.update_of_ne hne, mulDiffCount_sdiff_left,
        hF.2.2.2 hab g]
    · by_cases hb : b = j
      · subst hb
        refine ⟨#((F a)) - (k a * k b) / v, fun g ↦ ?_⟩
        simp only [Function.update_self, Function.update_of_ne ha, mulDiffCount_sdiff_right,
          hF.2.2.2 hab g]
      · refine ⟨(k a * k b) / v, fun g ↦ ?_⟩
        simp only [Function.update_of_ne ha, Function.update_of_ne hb, hF.2.2.2 hab g]

/-- Theorem (`\label{thm:combinations}` (ii), `main.tex:285`, multiplicative): complementing every
block in a non-disjoint `(v, m; k)`-GPSEDF yields a non-disjoint `(v, m; fun i ↦ v - k i)`-GPSEDF.
-/
@[to_additive thm_combinations_compl_all
/-- Theorem (`\label{thm:combinations}` (ii), `main.tex:285`): complementing every block in an
additive non-disjoint `(v, m; k)`-GPSEDF yields a non-disjoint `(v, m; fun i ↦ v - k i)`-GPSEDF.
-/]
theorem thm_mul_combinations_compl_all {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointGPSEDF v m k F) :
    IsMulNonDisjointGPSEDF v m (fun i ↦ v - k i) (fun i ↦ Finset.univ \ F i) := by
  classical
  rw [isMulNonDisjointGPSEDF_iff] at hF
  refine IsMulNonDisjointGPSEDF.of_const hF.1 hF.2.1 ?_ ?_
  · intro i
    rw [Finset.card_sdiff]
    simp [Finset.card_univ, hF.1, hF.2.2.1 i]
  · intro a b hab
    refine ⟨(v - k b) - (k a - (k a * k b) / v), fun g ↦ ?_⟩
    rw [mulDiffCount_sdiff_left, mulDiffCount_sdiff_right, hF.2.2.2 hab g,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hF.1, hF.2.2.1 b, hF.2.2.1 a]

/-- Theorem (`\label{thm:combinations}` (iii), `main.tex:286`, multiplicative): left-translating a
single block `j` by `g : G` preserves `IsMulNonDisjointGPSEDF`. -/
@[to_additive thm_combinations_translate
/-- Theorem (`\label{thm:combinations}` (iii), `main.tex:286`): translating a single block `j` by
`g : G` preserves `IsNonDisjointGPSEDF`. -/]
theorem thm_mul_combinations_translate [DecidableEq ι] {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointGPSEDF v m k F) (j : ι) (g : G) :
    IsMulNonDisjointGPSEDF v m k (Function.update F j ((F j).image (g * ·))) := by
  rw [isMulNonDisjointGPSEDF_iff] at hF ⊢
  refine ⟨hF.1, hF.2.1, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, Finset.card_image_of_injective _ (mul_right_injective g),
        hF.2.2.1 i]
    · rw [Function.update_of_ne hi, hF.2.2.1 i]
  · intro a b hab x
    by_cases ha : a = j
    · subst ha
      have hne : b ≠ a := hab.symm
      rw [Function.update_self, Function.update_of_ne hne,
        finset_mulDiffCount_image_mul_left_left, hF.2.2.2 hab (g⁻¹ * x)]
    · by_cases hb : b = j
      · subst hb
        rw [Function.update_self, Function.update_of_ne ha,
          finset_mulDiffCount_image_mul_left_right, hF.2.2.2 hab (x * g)]
      · rw [Function.update_of_ne ha, Function.update_of_ne hb, hF.2.2.2 hab x]

/-- Theorem (`\label{thm:combinations}` (iv), `main.tex:287-288`, multiplicative multiset union):
combining two non-disjoint MGPSEDFs that agree on all coordinates `i ≠ j` produces a non-disjoint
MGPSEDF with `A j + B j` at coordinate `j`. -/
@[to_additive thm_combinations_multiset_add
/-- Theorem (`\label{thm:combinations}` (iv), `main.tex:287-288`, multiset union): combining two
additive non-disjoint MGPSEDFs that agree on all coordinates `i ≠ j` produces a non-disjoint
MGPSEDF with `A j + B j` at coordinate `j`. -/]
theorem thm_mul_combinations_multiset_add [DecidableEq ι] {v m : ℕ} {kA kB : ι → ℕ}
    {A B : ι → Multiset G} (hA : Multiset.IsMulNonDisjointMGPSEDF v m kA A)
    (hB : Multiset.IsMulNonDisjointMGPSEDF v m kB B) (j : ι)
    (hsame : ∀ i : ι, i ≠ j → A i = B i) :
    Multiset.IsMulNonDisjointMGPSEDF v m (Function.update kA j (kA j + kB j))
      (Function.update A j (A j + B j)) := by
  rw [Multiset.isMulNonDisjointMGPSEDF_iff] at hA hB
  refine Multiset.IsMulNonDisjointMGPSEDF.of_const hA.1 hA.2.1 ?_ ?_
  · intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, Function.update_self, Multiset.card_add, hA.2.2.1 i, hB.2.2.1 i]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, hA.2.2.1 i]
  · intro a b hab
    by_cases ha : a = j
    · subst ha
      have hne : b ≠ a := hab.symm
      refine ⟨(kA a * kA b) / v + (kB a * kB b) / v, fun g ↦ ?_⟩
      rw [Function.update_self, Function.update_of_ne hne, Multiset.mulDiffCount_add_left,
        hA.2.2.2 hab g, hsame b hne, hB.2.2.2 hab g]
    · by_cases hb : b = j
      · subst hb
        refine ⟨(kA a * kA b) / v + (kB a * kB b) / v, fun g ↦ ?_⟩
        rw [Function.update_self, Function.update_of_ne ha, Multiset.mulDiffCount_add_right,
          hA.2.2.2 hab g, hsame a ha, hB.2.2.2 hab g]
      · refine ⟨(kA a * kA b) / v, fun g ↦ ?_⟩
        rw [Function.update_of_ne ha, Function.update_of_ne hb, hA.2.2.2 hab g]

/-- Theorem (`\label{thm:combinations}` (iv), `main.tex:288`, multiplicative disjoint set union):
if two non-disjoint `Finset` GPSEDFs agree on all `i ≠ j` and have `Disjoint (A j) (B j)`,
replacing `A j` by `A j ∪ B j` yields a non-disjoint `Finset` GPSEDF. -/
@[to_additive thm_combinations_finset_union
/-- Theorem (`\label{thm:combinations}` (iv), `main.tex:288`, disjoint set union): if two
additive non-disjoint `Finset` GPSEDFs agree on all `i ≠ j` and have `Disjoint (A j) (B j)`,
replacing `A j` by `A j ∪ B j` yields a non-disjoint `Finset` GPSEDF. -/]
theorem thm_mul_combinations_finset_union [DecidableEq ι] {v m : ℕ} {kA kB : ι → ℕ}
    {A B : ι → Finset G} (hA : IsMulNonDisjointGPSEDF v m kA A)
    (hB : IsMulNonDisjointGPSEDF v m kB B) (j : ι) (hsame : ∀ i : ι, i ≠ j → A i = B i)
    (hdisj : Disjoint (A j) (B j)) :
    IsMulNonDisjointGPSEDF v m (Function.update kA j (kA j + kB j))
      (Function.update A j (A j ∪ B j)) := by
  have hm := thm_mul_combinations_multiset_add hA.isMulNonDisjointMGPSEDF
    hB.isMulNonDisjointMGPSEDF j fun i hi ↦ congrArg Finset.val (hsame i hi)
  have hval : Function.update (fun i ↦ (A i).val) j ((A j).val + (B j).val) =
      fun i ↦ (Function.update A j (A j ∪ B j) i).val := by
    ext i x
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
    · simp [Function.update_of_ne hi]
  rw [hval] at hm
  rw [Multiset.isMulNonDisjointMGPSEDF_iff] at hm
  rw [isMulNonDisjointGPSEDF_iff]
  refine ⟨hm.1, hm.2.1, fun i ↦ hm.2.2.1 i, fun a b hab g ↦ ?_⟩
  rw [Finset.mulDiffCount_eq_multiset_mulDiffCount]
  exact hm.2.2.2 hab g

/-- Theorem (`\label{thm:combinations}` (v), `main.tex:289`, multiplicative multiset translates):
replacing block `j` by the multiset sum of left-translates `∑ r : ι', (A j).val.map (g r * ·)`
yields a non-disjoint MGPSEDF with size `|ι'| * k j`. -/
@[to_additive thm_combinations_multiset_translates
/-- Theorem (`\label{thm:combinations}` (v), `main.tex:289`, multiset translates): replacing
block `j` by the multiset sum of translates `∑ r : ι', (A j).val.map (g r + ·)` yields an
additive non-disjoint MGPSEDF with size `|ι'| * k j`. -/]
theorem thm_mul_combinations_multiset_translates [DecidableEq ι] {ι' : Type*} [Fintype ι']
    {v m : ℕ} {k : ι → ℕ} {A : ι → Finset G} (hA : IsMulNonDisjointGPSEDF v m k A) (j : ι)
    (g : ι' → G) :
    Multiset.IsMulNonDisjointMGPSEDF v m
      (Function.update k j (Fintype.card ι' * k j))
      (Function.update (fun i ↦ (A i).val) j
        (∑ r : ι', (A j).val.map (g r * ·))) := by
  have hcard : ∀ i : ι, (Function.update (fun i ↦ (A i).val) j
      (∑ r : ι', (A j).val.map (g r * ·)) i).card =
      Function.update k j (Fintype.card ι' * k j) i := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, Function.update_self, Multiset.card_sum]
      simp_rw [Multiset.card_map, Finset.card_val, (isMulNonDisjointGPSEDF_iff.mp hA).2.2.1 i]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Finset.card_val,
        (isMulNonDisjointGPSEDF_iff.mp hA).2.2.1 i]
  have hA_m := hA.isMulNonDisjointMGPSEDF
  rw [Multiset.isMulNonDisjointMGPSEDF_iff] at hA_m
  refine Multiset.IsMulNonDisjointMGPSEDF.of_const hA_m.1 hA_m.2.1 hcard ?_
  intro a b hab
  by_cases ha : a = j
  · subst ha
    have hne : b ≠ a := hab.symm
    refine ⟨Fintype.card ι' * ((k a * k b) / v), fun x ↦ ?_⟩
    rw [Function.update_self, Function.update_of_ne hne, Multiset.mulDiffCount_sum_left]
    have hterm : ∀ r ∈ (Finset.univ : Finset ι'),
        Multiset.mulDiffCount ((A a).val.map (g r * ·)) (A b).val x = (k a * k b) / v := by
      intro r _
      rw [Multiset.mulDiffCount_map_mul_left_left]
      exact hA_m.2.2.2 hab ((g r)⁻¹ * x)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · by_cases hb : b = j
    · subst hb
      refine ⟨Fintype.card ι' * ((k a * k b) / v), fun x ↦ ?_⟩
      rw [Function.update_self, Function.update_of_ne ha, Multiset.mulDiffCount_sum_right]
      have hterm : ∀ r ∈ (Finset.univ : Finset ι'),
          Multiset.mulDiffCount (A a).val ((A b).val.map (g r * ·)) x = (k a * k b) / v := by
        intro r _
        rw [Multiset.mulDiffCount_map_mul_left_right]
        exact hA_m.2.2.2 hab (x * g r)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · refine ⟨(k a * k b) / v, fun x ↦ ?_⟩
      rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hA_m.2.2.2 hab x

/-- Theorem (`\label{thm:combinations}` (v), `main.tex:289-290`, multiplicative disjoint
translates): if the translates `(A j).image (g r * ·)` are pairwise disjoint, their union yields
a non-disjoint `Finset` GPSEDF with size `|ι'| * k j`. -/
@[to_additive thm_combinations_finset_translates
/-- Theorem (`\label{thm:combinations}` (v), `main.tex:289-290`, disjoint translates): if the
translates `(A j).image (g r + ·)` are pairwise disjoint, their union yields an additive
non-disjoint `Finset` GPSEDF with size `|ι'| * k j`. -/]
theorem thm_mul_combinations_finset_translates [DecidableEq ι] {ι' : Type*} [Fintype ι']
    {v m : ℕ} {k : ι → ℕ} {A : ι → Finset G} (hA : IsMulNonDisjointGPSEDF v m k A) (j : ι)
    (g : ι' → G) (hdisj : Pairwise fun r s ↦ Disjoint ((A j).image (g r * ·))
      ((A j).image (g s * ·))) :
    IsMulNonDisjointGPSEDF v m (Function.update k j (Fintype.card ι' * k j))
      (Function.update A j (Finset.univ.biUnion fun r : ι' ↦ (A j).image (g r * ·))) := by
  classical
  have hm := thm_mul_combinations_multiset_translates hA j g
  have hbi : ((Finset.univ : Finset ι').biUnion fun r ↦ (A j).image (g r * ·)).val =
      ∑ r : ι', (A j).val.map (g r * ·) := by
    have hmap : ∀ r : ι', ((A j).image (g r * ·)).val = (A j).val.map (g r * ·) := by
      intro r
      have himg : (A j).image (g r * ·) = (A j).map ⟨(g r * ·), mul_right_injective (g r)⟩ :=
        (Finset.map_eq_image ⟨(g r * ·), mul_right_injective (g r)⟩ (A j)).symm
      rw [himg, Finset.map_val]
      rfl
    refine Multiset.ext.mpr fun x ↦ ?_
    rw [Multiset.count_sum']
    simp_rw [← hmap]
    by_cases hx : x ∈ (Finset.univ : Finset ι').biUnion fun r ↦ (A j).image (g r * ·)
    · obtain ⟨r₀, _, hxr₀⟩ := Finset.mem_biUnion.mp hx
      rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx, Finset.sum_eq_single r₀]
      · exact (Multiset.count_eq_one_of_mem (Finset.nodup _) hxr₀).symm
      · intro r _ hrr₀
        exact Multiset.count_eq_zero.mpr (Finset.disjoint_left.mp (hdisj hrr₀.symm) hxr₀)
      · intro hnr₀; exact absurd (Finset.mem_univ r₀) hnr₀
    · rw [Multiset.count_eq_zero.mpr hx]
      exact (Finset.sum_eq_zero fun r _ ↦ Multiset.count_eq_zero.mpr fun hxr ↦
        hx (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hxr⟩)).symm
  rw [Multiset.isMulNonDisjointMGPSEDF_iff] at hm
  rw [isMulNonDisjointGPSEDF_iff]
  refine ⟨hm.1, hm.2.1, fun i ↦ ?_, fun a b hab x ↦ ?_⟩
  · have hi := hm.2.2.1 i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi ⊢
      rwa [← Finset.card_val, hbi]
    · rw [Function.update_of_ne hij] at hi ⊢
      exact hi
  · have hdiff := hm.2.2.2 hab x
    rw [Finset.mulDiffCount_eq_multiset_mulDiffCount]
    by_cases ha : a = j
    · subst ha
      have hne : b ≠ a := hab.symm
      rw [Function.update_self, Function.update_of_ne hne, hbi]
      simpa only [Function.update_self, Function.update_of_ne hne] using hdiff
    · by_cases hb : b = j
      · subst hb
        rw [Function.update_self, Function.update_of_ne ha, hbi]
        simpa only [Function.update_self, Function.update_of_ne ha] using hdiff
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]
        simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hdiff

/-- Family-wide disjoint-translate corollary of `thm:combinations` (v): replacing every block `i`
of a non-disjoint GPSEDF by a disjoint union of `μ i` left-translates yields a non-disjoint
GPSEDF with block sizes `μ i * k i`. -/
@[to_additive thm_combinations_finset_translates_family]
theorem thm_mul_combinations_finset_translates_family {v m : ℕ} {k : ι → ℕ}
    {A : ι → Finset G} (hA : IsMulNonDisjointGPSEDF v m k A) {ι' : ι → Type*}
    [∀ i, Fintype (ι' i)] (g : ∀ i, ι' i → G)
    (hdisj : ∀ i : ι, Pairwise fun r s ↦
      Disjoint ((A i).image (g i r * ·)) ((A i).image (g i s * ·))) :
    IsMulNonDisjointGPSEDF v m (fun i ↦ Fintype.card (ι' i) * k i)
      (fun i ↦ Finset.univ.biUnion fun r : ι' i ↦ (A i).image (g i r * ·)) := by
  classical
  have hB (i : ι) :
      ((Finset.univ : Finset (ι' i)).biUnion fun r ↦ (A i).image (g i r * ·)).val =
        ∑ r : ι' i, (A i).val.map (g i r * ·) := by
    have hmap (r : ι' i) : ((A i).image (g i r * ·)).val = (A i).val.map (g i r * ·) := by
      have himg : (A i).image (g i r * ·) =
          (A i).map ⟨(g i r * ·), mul_right_injective (g i r)⟩ :=
        (Finset.map_eq_image ⟨(g i r * ·), mul_right_injective (g i r)⟩ (A i)).symm
      rw [himg, Finset.map_val]; rfl
    refine Multiset.ext.mpr fun x ↦ ?_
    rw [Multiset.count_sum']
    simp_rw [← hmap]
    by_cases hx : x ∈ (Finset.univ : Finset (ι' i)).biUnion fun r ↦ (A i).image (g i r * ·)
    · obtain ⟨r₀, _, hxr₀⟩ := Finset.mem_biUnion.mp hx
      rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx, Finset.sum_eq_single r₀]
      · exact (Multiset.count_eq_one_of_mem (Finset.nodup _) hxr₀).symm
      · intro r _ hrr₀
        exact Multiset.count_eq_zero.mpr (Finset.disjoint_left.mp (hdisj i hrr₀.symm) hxr₀)
      · intro hnr₀; exact absurd (Finset.mem_univ r₀) hnr₀
    · rw [Multiset.count_eq_zero.mpr hx]
      exact (Finset.sum_eq_zero fun r _ ↦ Multiset.count_eq_zero.mpr fun hxr ↦
        hx (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hxr⟩)).symm
  have hA_m := hA.isMulNonDisjointMGPSEDF
  rw [Multiset.isMulNonDisjointMGPSEDF_iff] at hA_m
  refine IsMulNonDisjointGPSEDF.of_const hA_m.1 hA_m.2.1 ?_ ?_
  · intro i
    rw [← Finset.card_val, hB i, Multiset.card_sum]
    simp_rw [Multiset.card_map, hA_m.2.2.1 i]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro a b hab
    refine ⟨Fintype.card (ι' a) * Fintype.card (ι' b) * ((k a * k b) / v), fun x ↦ ?_⟩
    rw [Finset.mulDiffCount_eq_multiset_mulDiffCount, hB a, hB b, Multiset.mulDiffCount_sum_left]
    have hterm : ∀ r ∈ (Finset.univ : Finset (ι' a)),
        Multiset.mulDiffCount ((A a).val.map (g a r * ·))
          (∑ s : ι' b, (A b).val.map (g b s * ·)) x =
        Fintype.card (ι' b) * ((k a * k b) / v) := by
      intro r _
      rw [Multiset.mulDiffCount_sum_right]
      have hinner : ∀ s ∈ (Finset.univ : Finset (ι' b)),
          Multiset.mulDiffCount ((A a).val.map (g a r * ·)) ((A b).val.map (g b s * ·)) x =
            (k a * k b) / v := by
        intro s _
        rw [Multiset.mulDiffCount_map_mul_left_left, Multiset.mulDiffCount_map_mul_left_right]
        exact hA_m.2.2.2 hab (((g a r)⁻¹ * x) * g b s)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

end Combinations

/-! ### Theorem `thm:cosets` (`main.tex:324-327`) -/

section Cosets

/-- Lifting a subset `A ⊆ G ⧸ H` to the union of its cosets `⋃ a ∈ A, (a + H)` in `G`. -/
def liftCosets {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (A : Finset (G ⧸ H)) : Finset G :=
  Finset.univ.filter fun x ↦ QuotientAddGroup.mk x ∈ A

theorem liftCosets_def {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (A : Finset (G ⧸ H)) :
    liftCosets H A = Finset.univ.filter fun x ↦ QuotientAddGroup.mk x ∈ A := by
  rfl

@[simp]
theorem mem_liftCosets {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} [DecidableEq (G ⧸ H)] {A : Finset (G ⧸ H)} {x : G} :
    x ∈ liftCosets H A ↔ QuotientAddGroup.mk x ∈ A := by
  simp [liftCosets]

private lemma card_cosetFiber {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (q : G ⧸ H) :
    #(Finset.univ.filter fun x : G ↦ QuotientAddGroup.mk x = q) = Nat.card H := by
  classical
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective q
  symm
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := H)]
  refine Finset.card_bij (fun h _ ↦ x₀ + (h : G)) ?_ ?_ ?_
  · intro h _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuotientAddGroup.eq]
    have hneg : -(x₀ + (h : G)) + x₀ = -(h : G) := by abel
    rw [hneg]
    exact H.neg_mem h.2
  · intro h₁ _ h₂ _ hh
    exact Subtype.ext (add_left_cancel hh)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuotientAddGroup.eq] at hx
    have hneg : -x₀ + x = -(-x + x₀) := by abel
    exact ⟨⟨-x₀ + x, hneg ▸ H.neg_mem hx⟩, Finset.mem_univ _, add_neg_cancel_left x₀ x⟩

/-- Cardinality of `liftCosets H A` is `#A * Nat.card H`. -/
theorem card_liftCosets {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (A : Finset (G ⧸ H)) :
    #(liftCosets H A) = #A * Nat.card H := by
  classical
  have hunion : liftCosets H A =
      A.biUnion fun q ↦ Finset.univ.filter fun x : G ↦ QuotientAddGroup.mk x = q := by
    ext x
    simp [mem_liftCosets]
  rw [hunion, Finset.card_biUnion]
  · simp_rw [card_cosetFiber, Finset.sum_const, smul_eq_mul]
  · intro q₁ _ q₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)

/-- Difference multiplicity between lifted coset unions equals `Nat.card H` times the quotient
difference multiplicity. -/
theorem addDiffCount_liftCosets {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (A B : Finset (G ⧸ H)) (g : G) :
    Finset.addDiffCount (liftCosets H A) (liftCosets H B) g =
      Nat.card H * Finset.addDiffCount A B (QuotientAddGroup.mk g) := by
  classical
  have hfst : Finset.addDiffCount (liftCosets H A) (liftCosets H B) g =
      #((liftCosets H A).filter fun x ↦ QuotientAddGroup.mk x - QuotientAddGroup.mk g ∈ B) := by
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_liftCosets] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      have hsub : y = x - g := by rw [← hp.2]; abel
      have hmk : (QuotientAddGroup.mk x : G ⧸ H) - QuotientAddGroup.mk g =
          QuotientAddGroup.mk y := by
        rw [hsub, QuotientAddGroup.mk_sub]
      rw [hmk]
      exact hp.1.2
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hx : x₁ = x₂)
      simp only [Finset.mem_filter] at h₁ h₂
      have hy : y₁ = y₂ := by
        have hdiff := h₁.2.trans h₂.2.symm
        rw [hx] at hdiff
        have h' := congrArg (x₂ - ·) hdiff
        simpa using h'
      exact Prod.ext hx hy
    · intro x hx
      simp only [Finset.mem_filter, mem_liftCosets] at hx
      refine ⟨(x, x - g), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_liftCosets, QuotientAddGroup.mk_sub]
      exact ⟨⟨hx.1, hx.2⟩, by abel⟩
  have hsnd : Finset.addDiffCount A B (QuotientAddGroup.mk g) =
      #(A.filter fun q ↦ q - QuotientAddGroup.mk g ∈ B) := by
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨q₁, q₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      have hq : q₁ - QuotientAddGroup.mk g = q₂ := by
        rw [← hp.2]; abel
      exact hq ▸ hp.1.2
    · rintro ⟨q₁, q₂⟩ h₁ ⟨q₁', q₂'⟩ h₂ (hq : q₁ = q₁')
      simp only [Finset.mem_filter] at h₁ h₂
      have hdiff := h₁.2.trans h₂.2.symm
      rw [hq] at hdiff
      have h' := congrArg (q₁' - ·) hdiff
      exact Prod.ext hq (by simpa using h')
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact ⟨(q, q - QuotientAddGroup.mk g), by
        simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hq.1, hq.2⟩, by abel⟩, rfl⟩
  have hpart : ((liftCosets H A).filter fun x ↦ QuotientAddGroup.mk x - QuotientAddGroup.mk g ∈ B) =
      liftCosets H (A.filter fun q ↦ q - QuotientAddGroup.mk g ∈ B) := by
    ext x
    simp [mem_liftCosets]
  rw [hfst, hpart, card_liftCosets, hsnd, mul_comm]

/-- Theorem (`\label{thm:cosets}`, `main.tex:324-327`): lifting a 2-set non-disjoint GPSEDF from
`G ⧸ H` to `G` produces a non-disjoint `(|G|, 2; r |H|, s |H|)`-GPSEDF in `G`. -/
theorem thm_cosets {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    {r s : ℕ} {A B : Finset (G ⧸ H)}
    (hAB : IsNonDisjointGPSEDF (Fintype.card (G ⧸ H)) 2 ![r, s] ![A, B]) :
    IsNonDisjointGPSEDF (Fintype.card G) 2 ![r * Nat.card H, s * Nat.card H]
      ![liftCosets H A, liftCosets H B] := by
  classical
  rw [isNonDisjointGPSEDF_iff] at hAB
  refine IsNonDisjointGPSEDF.of_const rfl (Fintype.card_fin 2) ?_ ?_
  · intro i
    have hi := hAB.2.2.1 i
    rcases finTwo_eq i with rfl | rfl
    · simpa [card_liftCosets] using congrArg (· * Nat.card H) hi
    · simpa [card_liftCosets] using congrArg (· * Nat.card H) hi
  · intro i j hij
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · exact absurd rfl hij
    · refine ⟨Nat.card H * ((r * s) / Fintype.card (G ⧸ H)), fun g ↦ ?_⟩
      change Finset.addDiffCount (liftCosets H A) (liftCosets H B) g =
        Nat.card H * ((r * s) / Fintype.card (G ⧸ H))
      rw [addDiffCount_liftCosets]
      have h01 := hAB.2.2.2 Fin.zero_ne_one (QuotientAddGroup.mk g)
      change Finset.addDiffCount A B (QuotientAddGroup.mk g) =
        (r * s) / Fintype.card (G ⧸ H) at h01
      rw [h01]
    · refine ⟨Nat.card H * ((s * r) / Fintype.card (G ⧸ H)), fun g ↦ ?_⟩
      change Finset.addDiffCount (liftCosets H B) (liftCosets H A) g =
        Nat.card H * ((s * r) / Fintype.card (G ⧸ H))
      rw [addDiffCount_liftCosets]
      have h10 := hAB.2.2.2 Fin.zero_ne_one.symm (QuotientAddGroup.mk g)
      change Finset.addDiffCount B A (QuotientAddGroup.mk g) =
        (s * r) / Fintype.card (G ⧸ H) at h10
      rw [h10]
    · exact absurd rfl hij

/-- Arbitrary-`ι` version of `thm:cosets`: lifting any non-disjoint GPSEDF
`F : ι → Finset (G ⧸ H)` to `G` via `liftCosets` yields a non-disjoint GPSEDF with block sizes
`k i * Nat.card H`. -/
theorem thm_cosets_family {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] (H : AddSubgroup G) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    {m : ℕ} {k : ι → ℕ} {F : ι → Finset (G ⧸ H)}
    (hF : IsNonDisjointGPSEDF (Fintype.card (G ⧸ H)) m k F) :
    IsNonDisjointGPSEDF (Fintype.card G) m (fun i ↦ k i * Nat.card H)
      (fun i ↦ liftCosets H (F i)) := by
  classical
  rw [isNonDisjointGPSEDF_iff] at hF
  refine IsNonDisjointGPSEDF.of_const rfl hF.2.1
    (fun i ↦ by rw [card_liftCosets, hF.2.2.1 i]) ?_
  intro i j hij
  refine ⟨Nat.card H * ((k i * k j) / Fintype.card (G ⧸ H)), fun g ↦ ?_⟩
  rw [addDiffCount_liftCosets, hF.2.2.2 hij (QuotientAddGroup.mk g)]

end Cosets

/-! ### Sequences, Multisets, and Correlation (`sequenceset`, `BinSeqSets`, `thm:multi_seq`) -/

section SequenceCorrespondence

/-- A sequence `X : ZMod v → ℕ` is binary if every entry is `0` or `1` (`\label{sequenceset}`). -/
def IsBinarySeq {v : ℕ} (X : ZMod v → ℕ) : Prop :=
  ∀ t : ZMod v, X t = 0 ∨ X t = 1

theorem isBinarySeq_def {v : ℕ} (X : ZMod v → ℕ) :
    IsBinarySeq X = ∀ t : ZMod v, X t = 0 ∨ X t = 1 := by
  rfl

@[simp]
theorem isBinarySeq_iff {v : ℕ} {X : ZMod v → ℕ} :
    IsBinarySeq X ↔ ∀ t : ZMod v, X t = 0 ∨ X t = 1 := by
  rfl

/-- Total weight `∑ t : ZMod v, X t` of an integer sequence `X : ZMod v → ℕ`. -/
def seqWeight {v : ℕ} [NeZero v] (X : ZMod v → ℕ) : ℕ :=
  ∑ t : ZMod v, X t

theorem seqWeight_def {v : ℕ} [NeZero v] (X : ZMod v → ℕ) :
    seqWeight X = ∑ t : ZMod v, X t := by
  rfl

/-- Binary indicator sequence associated to a subset `A ⊆ ZMod v` (`\label{sequenceset}` (i)). -/
def seqOfFinset {v : ℕ} (A : Finset (ZMod v)) : ZMod v → ℕ :=
  fun t ↦ if t ∈ A then 1 else 0

theorem seqOfFinset_def {v : ℕ} (A : Finset (ZMod v)) :
    seqOfFinset A = fun t ↦ if t ∈ A then 1 else 0 := by
  rfl

@[simp]
theorem seqOfFinset_apply {v : ℕ} (A : Finset (ZMod v)) (t : ZMod v) :
    seqOfFinset A t = if t ∈ A then 1 else 0 := by
  rfl

/-- Subset of `ZMod v` associated to a binary sequence `X` (`\label{sequenceset}` (ii)). -/
def finsetOfSeq {v : ℕ} [NeZero v] (X : ZMod v → ℕ) : Finset (ZMod v) :=
  Finset.univ.filter fun t ↦ X t = 1

theorem finsetOfSeq_def {v : ℕ} [NeZero v] (X : ZMod v → ℕ) :
    finsetOfSeq X = Finset.univ.filter fun t ↦ X t = 1 := by
  rfl

@[simp]
theorem mem_finsetOfSeq {v : ℕ} [NeZero v] {X : ZMod v → ℕ} {t : ZMod v} :
    t ∈ finsetOfSeq X ↔ X t = 1 := by
  simp [finsetOfSeq]

/-- Multiplicity sequence associated to a multiset `M` on `ZMod v` (`\label{sequenceset}` (iii)).
-/
def seqOfMultiset {v : ℕ} (M : Multiset (ZMod v)) : ZMod v → ℕ :=
  fun t ↦ M.count t

theorem seqOfMultiset_def {v : ℕ} (M : Multiset (ZMod v)) :
    seqOfMultiset M = fun t ↦ M.count t := by
  rfl

@[simp]
theorem seqOfMultiset_apply {v : ℕ} (M : Multiset (ZMod v)) (t : ZMod v) :
    seqOfMultiset M t = M.count t := by
  rfl

/-- Multiset on `ZMod v` associated to a nonnegative sequence `X` (`\label{sequenceset}` (iv)). -/
def multisetOfSeq {v : ℕ} [NeZero v] (X : ZMod v → ℕ) : Multiset (ZMod v) :=
  ∑ t : ZMod v, X t • ({t} : Multiset (ZMod v))

theorem multisetOfSeq_def {v : ℕ} [NeZero v] (X : ZMod v → ℕ) :
    multisetOfSeq X = ∑ t : ZMod v, X t • ({t} : Multiset (ZMod v)) := by
  rfl

@[simp]
theorem count_multisetOfSeq {v : ℕ} [NeZero v] (X : ZMod v → ℕ) (t : ZMod v) :
    (multisetOfSeq X).count t = X t := by
  rw [multisetOfSeq, Multiset.count_sum', Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    simp [Ne.symm hst]
  · intro hnt
    exact absurd (Finset.mem_univ t) hnt

@[simp]
theorem multisetOfSeq_seqOfMultiset {v : ℕ} [NeZero v] (M : Multiset (ZMod v)) :
    multisetOfSeq (seqOfMultiset M) = M :=
  Multiset.ext.mpr fun t ↦ by simp

@[simp]
theorem seqOfMultiset_multisetOfSeq {v : ℕ} [NeZero v] (X : ZMod v → ℕ) :
    seqOfMultiset (multisetOfSeq X) = X :=
  funext fun t ↦ by simp

@[simp]
theorem card_multisetOfSeq {v : ℕ} [NeZero v] (X : ZMod v → ℕ) :
    (multisetOfSeq X).card = seqWeight X := by
  rw [multisetOfSeq, Multiset.card_sum, seqWeight]
  refine Finset.sum_congr rfl fun t _ ↦ by simp

@[simp]
theorem seqWeight_seqOfMultiset {v : ℕ} [NeZero v] (M : Multiset (ZMod v)) :
    seqWeight (seqOfMultiset M) = M.card := by
  rw [← card_multisetOfSeq, multisetOfSeq_seqOfMultiset]

theorem isBinarySeq_seqOfFinset {v : ℕ} (A : Finset (ZMod v)) : IsBinarySeq (seqOfFinset A) := by
  intro t
  by_cases ht : t ∈ A <;> simp [ht]

@[simp]
theorem finsetOfSeq_seqOfFinset {v : ℕ} [NeZero v] (A : Finset (ZMod v)) :
    finsetOfSeq (seqOfFinset A) = A := by
  ext t
  simp

theorem seqOfFinset_finsetOfSeq {v : ℕ} [NeZero v] {X : ZMod v → ℕ} (hX : IsBinarySeq X) :
    seqOfFinset (finsetOfSeq X) = X := by
  ext t
  rcases hX t with h0 | h1
  · simp [h0]
  · simp [h1]

theorem multisetOfSeq_seqOfFinset {v : ℕ} [NeZero v] (A : Finset (ZMod v)) :
    multisetOfSeq (seqOfFinset A) = A.val := by
  refine Multiset.ext.mpr fun t ↦ ?_
  rw [count_multisetOfSeq, seqOfFinset_apply]
  by_cases ht : t ∈ A
  · simp [ht, Multiset.count_eq_one_of_mem A.nodup ht]
  · simp [ht]

theorem card_finsetOfSeq {v : ℕ} [NeZero v] {X : ZMod v → ℕ} (hX : IsBinarySeq X) :
    #(finsetOfSeq X) = seqWeight X := by
  rw [← Finset.card_val, ← multisetOfSeq_seqOfFinset, seqOfFinset_finsetOfSeq hX,
    card_multisetOfSeq]

@[simp]
theorem seqWeight_seqOfFinset {v : ℕ} [NeZero v] (A : Finset (ZMod v)) :
    seqWeight (seqOfFinset A) = #A := by
  rw [← card_finsetOfSeq (isBinarySeq_seqOfFinset A), finsetOfSeq_seqOfFinset]

/-- Periodic cross-correlation `∑ t : ZMod v, X t * Y (t + δ)`. -/
def seqCrossCorr {v : ℕ} [NeZero v] (X Y : ZMod v → ℕ) (δ : ZMod v) : ℕ :=
  ∑ t : ZMod v, X t * Y (t + δ)

theorem seqCrossCorr_def {v : ℕ} [NeZero v] (X Y : ZMod v → ℕ) (δ : ZMod v) :
    seqCrossCorr X Y δ = ∑ t : ZMod v, X t * Y (t + δ) := by
  rfl

theorem seqCrossCorr_eq_sum_range {v : ℕ} [NeZero v] (X Y : ZMod v → ℕ) (δ : ℕ) :
    seqCrossCorr X Y (δ : ZMod v) =
      ∑ t ∈ Finset.range v, X (t : ZMod v) * Y (((t + δ : ℕ) : ZMod v)) := by
  rw [seqCrossCorr, ← Fin.sum_univ_eq_sum_range
    (fun t : ℕ ↦ X (t : ZMod v) * Y (((t + δ : ℕ) : ZMod v))) v]
  let e : Fin v ≃ ZMod v :=
    ⟨fun t ↦ (t.1 : ZMod v), fun z ↦ ⟨z.val, ZMod.val_lt z⟩,
      fun t ↦ Fin.ext (by simp [Nat.mod_eq_of_lt t.2]),
      fun z ↦ by simp⟩
  refine (Fintype.sum_equiv e _ _ fun t ↦ ?_).symm
  simp [e, Nat.cast_add]

/-- Theorem (`\label{thm:multi_seq}`, `main.tex:358-364`): for nonnegative integer sequences `X_A`
and `X_B` on `ZMod v`, `seqCrossCorr X_A X_B δ` equals `Multiset.addDiffCount B A δ`, and
constancy of `seqCrossCorr` characterizes `Δ(B, A) = lam • ZMod v`. -/
theorem thm_multi_seq {v : ℕ} [NeZero v] (X_A X_B : ZMod v → ℕ) :
    (∀ δ : ZMod v, seqCrossCorr X_A X_B δ =
      Multiset.addDiffCount (multisetOfSeq X_B) (multisetOfSeq X_A) δ) ∧
    (∀ lam : ℕ, (∀ δ : ZMod v, seqCrossCorr X_A X_B δ = lam) ↔
      ∀ δ : ZMod v, Multiset.addDiffCount (multisetOfSeq X_B) (multisetOfSeq X_A) δ = lam) := by
  have hmain : ∀ δ : ZMod v, seqCrossCorr X_A X_B δ =
      Multiset.addDiffCount (multisetOfSeq X_B) (multisetOfSeq X_A) δ := by
    intro δ
    rw [multisetOfSeq_def X_B, multisetOfSeq_def X_A, Multiset.addDiffCount_sum_left]
    simp_rw [Multiset.addDiffCount_sum_right, Multiset.addDiffCount_nsmul_left,
      Multiset.addDiffCount_nsmul_right, Multiset.addDiffCount_singleton]
    have hinner : ∀ s : ZMod v, ∑ t : ZMod v, X_B s * (X_A t *
        if s + -t = δ then 1 else 0) = X_A (s - δ) * X_B s := by
      intro s
      rw [Finset.sum_eq_single (s - δ)]
      · have hs : s + -(s - δ) = δ := by abel
        simp only [hs, ↓reduceIte, mul_one, mul_comm]
      · intro t _ ht
        have hne : s + -t ≠ δ := fun h ↦ ht (by linear_combination -h)
        simp [hne]
      · intro hns; exact absurd (Finset.mem_univ _) hns
    simp_rw [hinner]
    rw [seqCrossCorr]
    refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun t ↦ ?_
    simp [sub_eq_add_neg, add_assoc]
  exact ⟨hmain, fun lam ↦ forall_congr' fun δ ↦ by rw [hmain δ]⟩

/-- Theorem (`\label{BinSeqSets}`, `main.tex:349-355`): for binary sequences `X_A` and `X_B`
corresponding to subsets `A` and `B` of `ZMod v`, `seqCrossCorr X_A X_B δ` equals
`Finset.addDiffCount B A δ`, and constancy of `seqCrossCorr` characterizes `Δ(B, A) = lam • ZMod v`.
-/
theorem thm_bin_seq_sets {v : ℕ} [NeZero v] {X_A X_B : ZMod v → ℕ}
    (hA : IsBinarySeq X_A) (hB : IsBinarySeq X_B) :
    (∀ δ : ZMod v, seqCrossCorr X_A X_B δ =
      Finset.addDiffCount (finsetOfSeq X_B) (finsetOfSeq X_A) δ) ∧
    (∀ lam : ℕ, (∀ δ : ZMod v, seqCrossCorr X_A X_B δ = lam) ↔
      ∀ δ : ZMod v, Finset.addDiffCount (finsetOfSeq X_B) (finsetOfSeq X_A) δ = lam) := by
  have hmul := (thm_multi_seq X_A X_B).1
  have hmain : ∀ δ : ZMod v, seqCrossCorr X_A X_B δ =
      Finset.addDiffCount (finsetOfSeq X_B) (finsetOfSeq X_A) δ := by
    intro δ
    rw [hmul δ, Finset.addDiffCount_eq_multiset_addDiffCount]
    have hA_eq : multisetOfSeq X_A = (finsetOfSeq X_A).val := by
      rw [← multisetOfSeq_seqOfFinset, seqOfFinset_finsetOfSeq hA]
    have hB_eq : multisetOfSeq X_B = (finsetOfSeq X_B).val := by
      rw [← multisetOfSeq_seqOfFinset, seqOfFinset_finsetOfSeq hB]
    rw [hA_eq, hB_eq]
  exact ⟨hmain, fun lam ↦ forall_congr' fun δ ↦ by rw [hmain δ]⟩

/-- Direct subset version of `BinSeqSets`: `seqCrossCorr (seqOfFinset A) (seqOfFinset B) δ` equals
`Finset.addDiffCount B A δ`. -/
theorem seqCrossCorr_seqOfFinset {v : ℕ} [NeZero v] (A B : Finset (ZMod v)) (δ : ZMod v) :
    seqCrossCorr (seqOfFinset A) (seqOfFinset B) δ = Finset.addDiffCount B A δ := by
  have h := (thm_bin_seq_sets (isBinarySeq_seqOfFinset A) (isBinarySeq_seqOfFinset B)).1 δ
  simpa only [finsetOfSeq_seqOfFinset] using h

/-- Direct multiset version of `thm:multi_seq`:
`seqCrossCorr (seqOfMultiset A) (seqOfMultiset B) δ` equals `Multiset.addDiffCount B A δ`. -/
theorem seqCrossCorr_seqOfMultiset {v : ℕ} [NeZero v] (A B : Multiset (ZMod v)) (δ : ZMod v) :
    seqCrossCorr (seqOfMultiset A) (seqOfMultiset B) δ = Multiset.addDiffCount B A δ := by
  have h := (thm_multi_seq (seqOfMultiset A) (seqOfMultiset B)).1 δ
  simpa only [multisetOfSeq_seqOfMultiset] using h

end SequenceCorrespondence

end

end Papers.arxiv_2403_16284
