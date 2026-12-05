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

public import Papers.arxiv_2411_18426.ExtremalRigidity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentric Star Rigidity, Maximizer Dichotomy, and Theorem `maintheorem`

This module completes the proof of the main theorem of Zhen Jia, Qing Xiang, Jimeng Xiao, and
Huajun Zhang, *"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. `rigidity_star_of_slice_card_eq`: concentric star rigidity for arbitrary (not necessarily
   left-compressed or L-initial) cross-intersecting sequences whose slice cardinalities equal
   `(n - 1).choose (a - 1)` outside parameter regimes `(iii)` and `(iv)`.
2. `lex_maximizer_dichotomy`: exact structural dichotomy for every slicewise L-initial, monotone,
   left-compressed maximizer `ℒ` with `#(starFamily n hn (R γ)) ≤ #(ℒ γ)` outside regimes `(iii)`
   and `(iv)`, via strong induction on `∑_{α ≠ γ} #(ℒ α)` across Case 1 (`tildeSeq` +
   `lexInitTransform`) and Case 2 (`case2_structure` + `maximal_f`).
3. `maintheorem`: the complete upper bound and bidirectional `(i) ∨ (ii) ∨ (iii) ∨ (iv)` extremal
   characterization for arbitrary non-empty cross-intersecting families.

## Source correspondence

From `main.tex` (Section 1 & Section 3):
- `rigidity_star_of_slice_card_eq`, `lex_maximizer_dichotomy`, `maintheorem`: Theorem
  `\ref{maintheorem}` (complete upper bound and `(i)`–`(iv)` equality characterization).

## Formalization Notes

See `ExtremalRigidity.lean` and `ErrataCounterexamples.lean` for Errata 1–3 in Theorem
`\ref{maintheorem}`.
-/

public section

open Finset PaperLib

namespace Papers.arxiv_2411_18426

/-! ### 1. Concentric star rigidity and L-initial maximizer dichotomy -/

section DichotomyAndStarRigidity

private lemma isLeftCompressed_M1Init (n k : ℕ) (R : Finset ℕ) :
    IsLeftCompressed (M1Init n k R) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hjA hiA
  rw [mem_M1Init] at hA ⊢
  have hcard : #(insert i (A.erase j)) = #A := by
    have hpos : 1 ≤ #A := card_pos.mpr ⟨j, hjA⟩
    rw [card_insert_of_notMem (fun h ↦ hiA (mem_of_mem_erase h)), card_erase_of_mem hjA]; omega
  refine ⟨hcard ▸ hA.1, ?_⟩
  rcases hA.2 with ⟨x, hx⟩
  rcases mem_inter.mp hx with ⟨hxA, hxI⟩
  by_cases hxj : x = j
  · refine ⟨i, mem_inter.mpr ⟨mem_insert_self i _, ?_⟩⟩
    rw [mem_finInitialSegment] at hxI ⊢
    have hlt : i.val < j.val := hij
    subst hxj; omega
  · exact ⟨x, mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxA⟩), hxI⟩⟩

private lemma isLexInitSeg_sliceFamily_M1Init {n k a : ℕ} {R : Finset ℕ}
    (ha : a ∈ R) : IsLexInitSeg (sliceFamily (M1Init n k R) a) a := by
  have hsz : (sliceFamily (M1Init n k R) a : Set (Finset (Fin n))).Sized a :=
    sized_sliceFamily _ a
  refine ⟨hsz, fun A B hA hB_sz hlex ↦ ?_⟩
  rcases mem_sliceFamily.mp hA with ⟨hA_M1, hA_sz⟩
  rcases (mem_M1Init.mp hA_M1).2 with ⟨y, hy⟩
  rcases mem_inter.mp hy with ⟨hyA, hyI⟩
  refine mem_sliceFamily.mpr ⟨mem_M1Init.mpr ⟨hB_sz.symm ▸ ha, ?_⟩, hB_sz⟩
  by_cases hyB : y ∈ B
  · exact ⟨y, mem_inter.mpr ⟨hyB, hyI⟩⟩
  · rcases lexLt_iff_exists_mem_notMem_forall_lt.mp hlex with ⟨x, hxB, hxA, hmin⟩
    have hlt_xy : x < y := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hlt_yx
      · exact hxA hyA
      · exact hyB ((hmin y hlt_yx).mpr hyA)
    have hx_lt_y : x.val < y.val := hlt_xy
    have hy_lt_k : y.val < k := mem_finInitialSegment.mp hyI
    exact ⟨x, mem_inter.mpr ⟨hxB, mem_finInitialSegment.mpr (by omega)⟩⟩

private lemma sliceFamily_tildeSeq_self_of_lt {m n l u a : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (γ : Fin m) (R : Fin m → Finset ℕ) (ℒ : Fin m → Finset (Finset (Fin n)))
    (ha_lt : a + 1 < u) :
    sliceFamily (tildeSeq l γ u R ℒ γ) a = sliceFamily (ℒ γ) a := by
  refine Subset.antisymm (fun A hA ↦ ?_) fun A hA ↦ mem_sliceFamily.mpr
    ⟨by rw [tildeSeq_at_self]; exact subset_union_left (mem_sliceFamily.mp hA).1,
      (mem_sliceFamily.mp hA).2⟩
  rcases mem_sliceFamily.mp hA with ⟨hA_mem, hA_sz⟩
  rw [tildeSeq_at_self, mem_union] at hA_mem
  rcases hA_mem with hA_ℒ | hA_lift
  · exact mem_sliceFamily.mpr ⟨hA_ℒ, hA_sz⟩
  · rcases mem_boundaryLift.mp hA_lift with ⟨E, hE, hAE⟩
    rcases mem_sliceFamily.mp hE with ⟨hE_bd, hE_u⟩
    rw [mem_boundaryGeneratingFamily_iff] at hE_bd
    have hE_ne := generatingFamily_nonempty_of_mem hE_bd.1
    have hE_sub := hE_bd.2 ▸ subset_finInitialSegment_setMax E
    have hpred : ⟨l - 1, by omega⟩ ∈ E := pred_mem_of_setMax_eq hE_ne hE_bd.2
    have hsub : E.erase ⟨l - 1, by omega⟩ ⊆ A := by
      intro x hx
      rcases mem_erase.mp hx with ⟨hx_ne, hxE⟩
      have hxI : x ∈ finInitialSegment n (l - 1) := by
        have hlt := mem_finInitialSegment.mp (hE_sub hxE)
        have hne' : x.val ≠ l - 1 := fun h ↦ hx_ne (Fin.ext h)
        exact mem_finInitialSegment.mpr (by omega)
      have hx_inter : x ∈ E ∩ finInitialSegment n (l - 1) := mem_inter.mpr ⟨hxE, hxI⟩
      rw [← (mem_boundaryLiftSingle.mp hAE).2] at hx_inter
      exact (mem_inter.mp hx_inter).1
    have hcard_le := card_le_card hsub
    rw [card_erase_of_mem hpred, hE_u, hA_sz] at hcard_le
    omega

/-- **Concentric star rigidity from slicewise star cardinalities**: if `ℱ` is non-empty
cross-intersecting with `#(sliceFamily (ℱ j) a) = (n - 1).choose (a - 1)` for every `j : Fin m`
and `a ∈ R j`, and neither the `m = 2, n = k₁ + k₂` singleton-pair configuration `(iii)` nor the
`m ≥ 3, n = 2k, R j = {k}` configuration `(iv)` holds, then all `ℱ j` are concentric stars
`permFamily π (starFamily n hn (R j))`. -/
theorem rigidity_star_of_slice_card_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    (hnot_iii_param : ¬ (n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
      ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
        R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2}))
    (hnot_iv_param : ¬ (∃ k : ℕ, n = 2 * k ∧ 3 ≤ m ∧ ∀ j : Fin m, R j = {k}))
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsNonemptyCrossIntersecting R ℱ)
    (hslice_card : ∀ j : Fin m, ∀ a ∈ R j, #(sliceFamily (ℱ j) a) = (n - 1).choose (a - 1)) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, ℱ j = permFamily π (starFamily n hn (R j)) := by
  have hstar_forces_other : ∀ {j₁ j₂ : Fin m} {a₁ a₂ : ℕ} {x : Fin n},
      j₁ ≠ j₂ → a₁ ∈ R j₁ → a₂ ∈ R j₂ →
      sliceFamily (ℱ j₁) a₁ = Finset.starFamily x a₁ →
      sliceFamily (ℱ j₂) a₂ = Finset.starFamily x a₂ := by
    intro j₁ j₂ a₁ a₂ x hj₁₂ ha₁ ha₂ hst₁
    have ha₁_bd := mem_Icc.mp (hR j₁ ha₁)
    have ha₂_bd := mem_Icc.mp (hR j₂ ha₂)
    have hab_le : a₁ + a₂ ≤ n :=
      (Nat.add_le_add (le_max' (R j₁) a₁ ha₁) (le_max' (R j₂) a₂ ha₂)).trans
        ((max'_add_max'_le_twoLargestMax hm hRne hj₁₂).trans hn_k)
    have hsub_star : sliceFamily (ℱ j₂) a₂ ⊆ Finset.starFamily x a₂ := by
      intro B hB
      have hB_card := (mem_sliceFamily.mp hB).2
      refine Finset.mem_starFamily.mpr ⟨hB_card, ?_⟩
      by_contra hxB
      have hrem : a₁ - 1 ≤ #(((univ : Finset (Fin n)).erase x) \ B) := by
        rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ B, hxB⟩),
          card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hB_card]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hrem
      have hxT : x ∉ T := fun h ↦ notMem_erase _ _ (mem_sdiff.mp (hT_sub h)).1
      set A := insert x T
      have hA_card : #A = a₁ := by
        rw [card_insert_of_notMem hxT, hT_card, Nat.sub_add_cancel ha₁_bd.1]
      have hA_slice : A ∈ sliceFamily (ℱ j₁) a₁ := by
        rw [hst₁, Finset.mem_starFamily]
        exact ⟨hA_card, mem_insert_self x T⟩
      have hdisj : Disjoint A B := disjoint_left.mpr fun z hzA hzB ↦
        (mem_insert.mp hzA).elim (fun hzx ↦ hxB (hzx ▸ hzB))
          fun hzT ↦ (mem_sdiff.mp (hT_sub hzT)).2 hzB
      exact hℱ.crossIntersecting_of_ne hj₁₂ (sliceFamily_subset _ _ hA_slice)
        (sliceFamily_subset _ _ hB) hdisj
    refine eq_of_subset_of_card_le hsub_star ?_
    have hc := Finset.card_starFamily x ha₂_bd.1
    rw [Fintype.card_fin] at hc
    rw [hc, hslice_card j₂ a₂ ha₂]
  have hex_anchor : ∃ (j₁ : Fin m) (a₁ : ℕ) (x : Fin n),
      a₁ ∈ R j₁ ∧ sliceFamily (ℱ j₁) a₁ = Finset.starFamily x a₁ := by
    by_cases h1 : ∃ j : Fin m, 1 ∈ R j
    · obtain ⟨j₁, hj₁⟩ := h1
      have hc1 : #(sliceFamily (ℱ j₁) 1) = 1 := by
        rw [hslice_card j₁ 1 hj₁, Nat.sub_self, Nat.choose_zero_right]
      obtain ⟨A, hA_eq⟩ := card_eq_one.mp hc1
      have hA_sz : #A = 1 := (mem_sliceFamily.mp (hA_eq ▸ mem_singleton_self A)).2
      obtain ⟨x, hx_eq⟩ := card_eq_one.mp hA_sz
      refine ⟨j₁, 1, x, hj₁, ?_⟩
      ext B
      rw [hA_eq, hx_eq, mem_singleton, Finset.mem_starFamily]
      exact ⟨fun hB ↦ ⟨by rw [hB, card_singleton], by rw [hB]; exact mem_singleton_self x⟩,
        fun ⟨hBc, hxB⟩ ↦ by
          obtain ⟨y, rfl⟩ := card_eq_one.mp hBc
          rw [mem_singleton.mp hxB]⟩
    · push Not at h1
      have hge2 : ∀ j : Fin m, ∀ a ∈ R j, 2 ≤ a := fun j a ha ↦ by
        have ha1 := (mem_Icc.mp (hR j ha)).1
        have hne1 : a ≠ 1 := fun h ↦ h1 j (h ▸ ha)
        omega
      have hex_pair_lt : ∃ (j₁ j₂ : Fin m) (a₁ a₂ : ℕ),
          j₁ ≠ j₂ ∧ a₁ ∈ R j₁ ∧ a₂ ∈ R j₂ ∧ a₁ + a₂ < n := by
        by_contra! hge_n
        have heq_n : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∀ a₁ ∈ R j₁, ∀ a₂ ∈ R j₂, a₁ + a₂ = n := by
          intro j₁ j₂ hj₁₂ a₁ ha₁ a₂ ha₂
          have hle := (Nat.add_le_add (le_max' (R j₁) a₁ ha₁) (le_max' (R j₂) a₂ ha₂)).trans
            ((max'_add_max'_le_twoLargestMax hm hRne hj₁₂).trans hn_k)
          have hge := hge_n j₁ j₂ a₁ a₂ hj₁₂ ha₁ ha₂
          omega
        have hsing : ∀ j : Fin m, ∃ r : ℕ, R j = {r} := by
          intro j
          obtain ⟨r, hr⟩ := hRne j
          let j' : Fin m := if j = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hjj' : j ≠ j' := by
            dsimp [j']; split_ifs with h <;> intro heq
            · rw [h] at heq
              have hv := Fin.ext_iff.mp heq; dsimp at hv; omega
            · exact h heq
          obtain ⟨s, hs⟩ := hRne j'
          refine ⟨r, ?_⟩
          ext a; rw [mem_singleton]
          refine ⟨fun ha ↦ ?_, fun heq ↦ heq ▸ hr⟩
          have h1_eq := heq_n j j' hjj' a ha s hs
          have h2_eq := heq_n j j' hjj' r hr s hs
          omega
        obtain ⟨i₁, i₂, hi₁₂, hi₁_max, hi₂_max, _⟩ := twoLargestMax_spec hm hRne
        obtain ⟨r₁, hr₁⟩ := hsing i₁
        obtain ⟨r₂, hr₂⟩ := hsing i₂
        have hr₁_eq : r₁ = (twoLargestMax m R).1 := by rw [← hi₁_max]; simp [hr₁]
        have hr₂_eq : r₂ = (twoLargestMax m R).2 := by rw [← hi₂_max]; simp [hr₂]
        have hn_eq_k : n = (twoLargestMax m R).1 + (twoLargestMax m R).2 := by
          have h := heq_n i₁ i₂ hi₁₂ r₁ (hr₁ ▸ mem_singleton_self r₁)
            r₂ (hr₂ ▸ mem_singleton_self r₂)
          omega
        by_cases hm2 : m = 2
        · exact hnot_iii_param ⟨hn_eq_k, hm2, i₁, i₂, hi₁₂, hr₁_eq ▸ hr₁, hr₂_eq ▸ hr₂⟩
        · have hm3 : 3 ≤ m := by omega
          have hex_i₃ : ∃ i₃ : Fin m, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
            have hc : 1 ≤ #(((univ : Finset (Fin m)).erase i₁).erase i₂) := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hi₁₂.symm, mem_univ i₂⟩),
                card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin]
              omega
            obtain ⟨i₃, hi₃⟩ := card_pos.mp hc
            exact ⟨i₃, (mem_erase.mp (mem_erase.mp hi₃).2).1, (mem_erase.mp hi₃).1⟩
          obtain ⟨i₃, hi₃₁, hi₃₂⟩ := hex_i₃
          obtain ⟨r₃, hr₃⟩ := hsing i₃
          have h13 := heq_n i₁ i₃ hi₃₁.symm r₁ (hr₁ ▸ mem_singleton_self r₁)
            r₃ (hr₃ ▸ mem_singleton_self r₃)
          have h23 := heq_n i₂ i₃ hi₃₂.symm r₂ (hr₂ ▸ mem_singleton_self r₂)
            r₃ (hr₃ ▸ mem_singleton_self r₃)
          have h12 := heq_n i₁ i₂ hi₁₂ r₁ (hr₁ ▸ mem_singleton_self r₁)
            r₂ (hr₂ ▸ mem_singleton_self r₂)
          apply hnot_iv_param
          refine ⟨r₁, by omega, hm3, fun j ↦ ?_⟩
          obtain ⟨rj, hrj⟩ := hsing j
          by_cases hji₁ : j = i₁
          · rw [hji₁, hr₁]
          · have hj1 := heq_n j i₁ hji₁ rj (hrj ▸ mem_singleton_self rj)
              r₁ (hr₁ ▸ mem_singleton_self r₁)
            have hrj_eq : rj = r₁ := by omega
            rw [hrj, hrj_eq]
      obtain ⟨j₁, j₂, a₁, a₂, hj₁₂, ha₁, ha₂, hlt⟩ := hex_pair_lt
      have hcross_sl : Set.CrossIntersecting
          (sliceFamily (ℱ j₁) a₁ : Set (Finset (Fin n)))
          (sliceFamily (ℱ j₂) a₂ : Set (Finset (Fin n))) :=
        (hℱ.crossIntersecting_of_ne hj₁₂).mono (sliceFamily_subset _ _) (sliceFamily_subset _ _)
      obtain ⟨x, hst₁, _⟩ := Finset.exists_eq_starFamily_of_crossIntersecting_of_add_lt
        (hge2 j₁ a₁ ha₁) (hge2 j₂ a₂ ha₂) hlt
        (sized_sliceFamily (ℱ j₁) a₁) (sized_sliceFamily (ℱ j₂) a₂) hcross_sl
        (hslice_card j₁ a₁ ha₁) (hslice_card j₂ a₂ ha₂)
      exact ⟨j₁, a₁, x, ha₁, hst₁⟩
  obtain ⟨j₁, a₁, x, ha₁, hst₁⟩ := hex_anchor
  let j₂ : Fin m := if j₁ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₁₂ : j₁ ≠ j₂ := by
    dsimp [j₂]; split_ifs with h <;> intro heq
    · rw [h] at heq
      have hv := Fin.ext_iff.mp heq; dsimp at hv; omega
    · exact h heq
  obtain ⟨a₂, ha₂⟩ := hRne j₂
  have hst₂ : sliceFamily (ℱ j₂) a₂ = Finset.starFamily x a₂ :=
    hstar_forces_other hj₁₂ ha₁ ha₂ hst₁
  have hall_slices : ∀ j : Fin m, ∀ a ∈ R j, sliceFamily (ℱ j) a = Finset.starFamily x a := by
    intro j a ha
    by_cases hj : j = j₁
    · subst hj
      exact hstar_forces_other hj₁₂.symm ha₂ ha hst₂
    · exact hstar_forces_other (Ne.symm hj) ha₁ ha hst₁
  have hall_starAt : ∀ j : Fin m, ℱ j = starFamilyAt n (R j) x := by
    intro j
    rw [← biUnion_sliceFamily_of_subset (hℱ.subset j),
      ← biUnion_sliceFamily_of_subset (starFamilyAt_subset_uniformFamily n (R j) x)]
    refine biUnion_congr rfl fun a ha ↦ ?_
    rw [hall_slices j a ha]
    ext C
    simp only [Finset.mem_starFamily, mem_sliceFamily, mem_starFamilyAt]
    exact ⟨fun ⟨hC, hxC⟩ ↦ ⟨⟨hC ▸ ha, hxC⟩, hC⟩, fun ⟨⟨_, hxC⟩, hC⟩ ↦ ⟨hC, hxC⟩⟩
  obtain ⟨π, hπ_img⟩ := exists_perm_image_eq (S := ({⟨0, hn⟩} : Finset (Fin n))) (T := {x})
    (by rw [card_singleton, card_singleton])
  have hπ0 : π ⟨0, hn⟩ = x := by
    rw [image_singleton] at hπ_img
    exact singleton_injective hπ_img
  refine ⟨π, fun j ↦ ?_⟩
  rw [starFamily_def, permFamily_starFamilyAt, hπ0, hall_starAt j]

/-- **Structure of any slicewise L-initial maximizer via `tildeSeq` descent**: for any slicewise
L-initial, monotone, left-compressed maximizer `ℒ` with `#(starFamily n hn (R γ)) ≤ #(ℒ γ)`,
unless the boundary parameters satisfy `(iii)` (`m = 2`, `n = k₁ + k₂` with singleton `R`s),
either:
- `∀ j, ℒ j = starFamily n hn (R j)`, or
- `ℒ γ = M1Init n (otherMaxMin m R γ) (R γ)` and `ℒ α = M2Init n (otherMaxMin m R γ) (R α)` for
  all `α ≠ γ` (with `starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ`). -/
theorem lex_maximizer_dichotomy {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    (hnot_iii_param : ¬ (n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
      ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
        R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2}))
    {γ : Fin m} {ℒ : Fin m → Finset (Finset (Fin n))}
    (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hlex : ∀ j : Fin m, ∀ r ∈ R j, IsLexInitSeg (sliceFamily (ℒ j) r) r)
    (hstar_γ : #(starFamily n hn (R γ)) ≤ #(ℒ γ)) :
    (∀ j : Fin m, ℒ j = starFamily n hn (R j)) ∨
      (starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ ∧
        ℒ γ = M1Init n (otherMaxMin m R γ) (R γ) ∧
        ∀ α : Fin m, α ≠ γ → ℒ α = M2Init n (otherMaxMin m R γ) (R α)) := by
  suffices hrec : ∀ (W : ℕ) (ℒ' : Fin m → Finset (Finset (Fin n))),
      (∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ' α)) = W →
      IsMaxCrossIntersectingSum R ℒ' →
      (∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ' j)) →
      (∀ j : Fin m, IsLeftCompressed (ℒ' j)) →
      (∀ j : Fin m, ∀ r ∈ R j, IsLexInitSeg (sliceFamily (ℒ' j) r) r) →
      #(starFamily n hn (R γ)) ≤ #(ℒ' γ) →
      (∀ j : Fin m, ℒ' j = starFamily n hn (R j)) ∨
        (starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ ∧
          ℒ' γ = M1Init n (otherMaxMin m R γ) (R γ) ∧
          ∀ α : Fin m, α ≠ γ → ℒ' α = M2Init n (otherMaxMin m R γ) (R α)) from
    hrec _ ℒ rfl hmax hmono hlc hlex hstar_γ
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro ℒ' hW hmax' hmono' hlc' hlex' hstar'
    obtain ⟨h0_in_F, h0_gen, h0_in_gen, hl_le1⟩ :=
      l319_properties hm hn hRne hR hn_k hmax' (hlex' γ) hstar'
    set l := (univ : Finset (Fin m)).sup fun j : Fin m ↦ familyExtent n (R j) (ℒ' j) with hl_def
    by_cases hl : l ≤ 1
    · exact Or.inl (hl_le1 fun j ↦
        (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ' k)) (mem_univ j)).trans
          (hl_def ▸ hl))
    · have hl1 : 1 < l := by omega
      obtain ⟨u, hu1_le, hul_lt, hBu_ne⟩ := exists_boundary_gamma_lt hm hn hRne hR hn_k hmax'
        hmono' hlc' hl_def hl1 h0_gen h0_in_gen
      rcases eq_or_lt_of_le hu1_le with rfl | hu1_gt
      · obtain ⟨hl_other, hℒ'_γ, hℒ'_α, hsum_m⟩ :=
          case2_structure hm hn hRne hR hn_k hmax' hmono' hlc' hl_def hl1 hBu_ne
        have hmf := maximal_f hm hn hRne hR hn_k γ (by omega) hl_other
        have hstar_valid : IsNonemptyCrossIntersecting R (fun j ↦ starFamily n hn (R j)) := by
          rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff]
          refine ⟨fun j ↦ starFamily_subset_uniformFamily n hn (R j), fun j ↦ ?_,
            fun _ _ _ A hA B hB ↦ not_disjoint_iff.mpr
              ⟨⟨0, hn⟩, (mem_starFamily.mp hA).2, (mem_starFamily.mp hB).2⟩⟩
          obtain ⟨a, ha⟩ := hRne j
          have ha_bd := mem_Icc.mp (hR j ha)
          exact ⟨finInitialSegment n a, mem_starFamily.mpr
            ⟨by rwa [card_finInitialSegment_of_le ha_bd.2],
              mem_finInitialSegment.mpr (by dsimp; omega)⟩⟩
        have hstar_le_max : starSumBound m n R ≤ mConfigSum m n l R γ := by
          rw [← hsum_m, starSumBound_eq_sum_card_starFamily hn hR]
          exact hmax'.sum_le hstar_valid
        have hk_le_max : mConfigSum m n (otherMaxMin m R γ) R γ ≤ mConfigSum m n l R γ := by
          set kTilde := otherMaxMin m R γ
          have hk1 : 1 ≤ kTilde := one_le_otherMaxMin hm hRne hR γ
          let ℳ : Fin m → Finset (Finset (Fin n)) :=
            fun j ↦ if j = γ then M1Init n kTilde (R γ) else M2Init n kTilde (R j)
          have hℳ_valid : IsNonemptyCrossIntersecting R ℳ := by
            rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
            refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
            · by_cases hj : j = γ
              · subst hj; simp [ℳ, M1Init_subset_uniformFamily]
              · simp [ℳ, hj, M2Init_subset_uniformFamily]
            · by_cases hj : j = γ
              · subst hj; simp only [ℳ, ite_true]
                obtain ⟨a, ha⟩ := hRne j
                have ha_bd := mem_Icc.mp (hR j ha)
                exact ⟨finInitialSegment n a, mem_M1Init.mpr
                  ⟨by rwa [card_finInitialSegment_of_le ha_bd.2], ⟨0, hn⟩, mem_inter.mpr
                    ⟨mem_finInitialSegment.mpr (by dsimp; omega),
                     mem_finInitialSegment.mpr (by dsimp; omega)⟩⟩⟩
              · simp only [ℳ, hj, ite_false]
                have hb_ge := otherMaxMin_le hRne hj
                have hb_mem := max'_mem (R j) (hRne j)
                have hb_le_n := (mem_Icc.mp (hR j hb_mem)).2
                exact ⟨finInitialSegment n ((R j).max' (hRne j)), mem_M2Init.mpr
                  ⟨by rwa [card_finInitialSegment_of_le hb_le_n], finInitialSegment_mono hb_ge⟩⟩
            · rw [mem_coe] at hA hB
              by_cases hi : i = γ
              · subst hi; have hj : j ≠ i := hij.symm
                simp only [ℳ, ite_true, hj, ite_false] at hA hB
                exact crossIntersecting_M1Init_M2Init n kTilde (R i) (R j) hA hB
              · by_cases hj : j = γ
                · subst hj; simp only [ℳ, hi, ite_false, ite_true] at hA hB
                  exact fun hd ↦ crossIntersecting_M1Init_M2Init n kTilde (R j) (R i) hB hA hd.symm
                · simp only [ℳ, hi, hj, ite_false] at hA hB
                  exact not_disjoint_iff.mpr ⟨⟨0, hn⟩,
                    (mem_M2Init.mp hA).2 (mem_finInitialSegment.mpr (by dsimp; omega)),
                    (mem_M2Init.mp hB).2 (mem_finInitialSegment.mpr (by dsimp; omega))⟩
          have hle := hmax'.sum_le hℳ_valid
          rw [hsum_m,
            ← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℳ j)) (mem_univ γ)] at hle
          have h1 : #(ℳ γ) = #(M1Init n kTilde (R γ)) := by simp [ℳ]
          have h2 : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℳ α) =
              ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(M2Init n kTilde (R α)) :=
            sum_congr rfl fun α hα ↦ by simp [ℳ, (mem_erase.mp hα).1]
          rw [mConfigSum_def]; omega
        have heq_mf : mConfigSum m n l R γ =
            max (starSumBound m n R) (mConfigSum m n (otherMaxMin m R γ) R γ) :=
          _root_.le_antisymm hmf.1 (max_le hstar_le_max hk_le_max)
        rcases eq_or_lt_of_le hl_other with h_eq_other | hl_lt
        · exact Or.inr ⟨h_eq_other ▸ hstar_le_max, h_eq_other ▸ hℒ'_γ,
            fun α hα ↦ h_eq_other ▸ hℒ'_α α hα⟩
        · exact False.elim (hnot_iii_param (hmf.2 hl1 hl_lt heq_mf))
      · obtain ⟨h1_valid, h1_γ, h1_ne, h1_sum⟩ :=
          new_cross_inter1 hm hRne hR hn_k hmax' hmono' hlc' hl_def hu1_gt hul_lt (γ := γ)
        obtain ⟨h2_valid, _, _, h2_sum⟩ :=
          new_cross_inter2 hm hn hRne hR hn_k hmax' hmono' hlc' hl_def hu1_gt hul_lt
            h0_in_F h0_gen h0_in_gen
        let Bγ := sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ' γ) l) u
        let B := fun α : Fin m ↦ sliceFamily (boundaryGeneratingFamily n (R α) (ℒ' α) l) (l + 1 - u)
        let gain := #Bγ * ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1)
        let loss := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
          #(B α) * ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ))
        let gain2 := #Bγ * ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u)
        let loss2 := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
          #(B α) * ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1)
        have hln : l ≤ n := hl_def ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ' k)
        obtain ⟨E, hE⟩ := hBu_ne
        have hE_gen := (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE).1).1
        have hE_u := (mem_sliceFamily.mp hE).2
        have hu_le_max : u ≤ (R γ).max' (hRne γ) := by
          have := (isGeneratingSet_iff_max' (hRne γ)).mp (mem_generatingFamily.mp hE_gen); omega
        obtain ⟨α₀, hα₀γ, hφE⟩ :=
          keylemma_exists_for hm hRne hR hn_k hmax' hmono' hlc' hl_def hu1_gt hul_lt.le hE
        have hF_gen := (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hφE).1).1
        have hF_card := (mem_sliceFamily.mp hφE).2
        have hv_le_max : l + 1 - u ≤ (R α₀).max' (hRne α₀) := by
          have := (isGeneratingSet_iff_max' (hRne α₀)).mp (mem_generatingFamily.mp hF_gen); omega
        have hmax_sum_le : (R γ).max' (hRne γ) + (R α₀).max' (hRne α₀) ≤ n :=
          (max'_add_max'_le_twoLargestMax hm hRne hα₀γ.symm).trans hn_k
        have ha_max := max'_mem (R γ) (hRne γ)
        have hb_max := max'_mem (R α₀) (hRne α₀)
        have hgain_pos : 1 ≤ gain := by
          have hB_pos : 1 ≤ #Bγ := card_pos.mpr ⟨E, hE⟩
          have hterm_pos : 1 ≤ guardedChoose (n - l) (((R γ).max' (hRne γ) : ℤ) - u + 1) := by
            rw [guardedChoose_of_nonneg _ (by omega)]; exact Nat.choose_pos (by omega)
          exact Nat.mul_pos hB_pos (hterm_pos.trans (single_le_sum (s := R γ)
            (f := fun a : ℕ ↦ guardedChoose (n - l) ((a : ℤ) - u + 1))
            (fun _ _ ↦ Nat.zero_le _) ha_max))
        have hgain2_pos : 1 ≤ gain2 := by
          have hB_pos : 1 ≤ #Bγ := card_pos.mpr ⟨E, hE⟩
          have hterm_pos : 1 ≤ guardedChoose (n - l) (((R γ).max' (hRne γ) : ℤ) - u) := by
            rw [guardedChoose_of_nonneg _ (by omega)]; exact Nat.choose_pos (by omega)
          exact Nat.mul_pos hB_pos (hterm_pos.trans (single_le_sum (s := R γ)
            (f := fun a : ℕ ↦ guardedChoose (n - l) ((a : ℤ) - u))
            (fun _ _ ↦ Nat.zero_le _) ha_max))
        have h1_le : gain ≤ loss := by
          have := hmax'.sum_le h1_valid
          dsimp only [gain, loss, Bγ, B]; omega
        have h2_le : loss2 ≤ gain2 := by
          have := hmax'.sum_le h2_valid
          dsimp only [loss2, gain2, Bγ, B]; omega
        have hLHS_eq : loss * gain2 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a ∈ R γ,
            (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) *
              guardedChoose (n - l) ((a : ℤ) - u)) := by
          dsimp only [loss, gain2]; rw [sum_mul]; refine sum_congr rfl fun α _ ↦ ?_
          rw [mul_mul_mul_comm, sum_mul, mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
          rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        have hRHS_eq : gain * loss2 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a ∈ R γ,
            (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) *
              guardedChoose (n - l) ((a : ℤ) - u + 1)) := by
          rw [mul_comm gain loss2]; dsimp only [loss2, gain]; rw [sum_mul]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [mul_mul_mul_comm, sum_mul, mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
          rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        have hterm_le : ∀ α ∈ (univ : Finset (Fin m)).erase γ, ∀ b ∈ R α, ∀ a ∈ R γ,
            (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) *
              guardedChoose (n - l) ((a : ℤ) - u)) ≤
            (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) *
              guardedChoose (n - l) ((a : ℤ) - u + 1)) := by
          intro α hα b hb a ha
          refine Nat.mul_le_mul_left _ (guardedChoose_mul_le_succ ?_)
          have hab : a + b ≤ n := (Nat.add_le_add (le_max' (R γ) a ha) (le_max' (R α) b hb)).trans
            ((max'_add_max'_le_twoLargestMax hm hRne (mem_erase.mp hα).1.symm).trans hn_k)
          omega
        have hprod_le : loss * gain2 ≤ gain * loss2 := by
          rw [hLHS_eq, hRHS_eq]
          exact sum_le_sum fun α hα ↦ sum_le_sum fun b hb ↦ sum_le_sum fun a ha ↦
            hterm_le α hα b hb a ha
        have heq_gl : gain = loss := by
          refine _root_.le_antisymm h1_le ?_
          by_contra! hlt
          have hmul₁ := Nat.mul_lt_mul_of_pos_right hlt hgain2_pos
          have hmul₂ := Nat.mul_le_mul_left gain h2_le
          omega
        have hprod_eq : loss * gain2 = gain * loss2 := by
          refine _root_.le_antisymm hprod_le ?_
          rw [← heq_gl]
          exact Nat.mul_le_mul_left gain h2_le
        obtain ⟨hlex_valid, hlex_cards⟩ := h1_valid.lexInitTransform
        let ℒ'' : Fin m → Finset (Finset (Fin n)) :=
          fun j ↦ lexInitTransform (R j) (tildeSeq l γ u R ℒ' j)
        have hℒ''_max : IsMaxCrossIntersectingSum R ℒ'' := by
          refine isMaxCrossIntersectingSum_iff.mpr ⟨hlex_valid, fun ℱ' hℱ' ↦ ?_⟩
          have hs1 : ∑ j : Fin m, #(ℒ'' j) = ∑ j : Fin m, #(tildeSeq l γ u R ℒ' j) :=
            sum_congr rfl fun j _ ↦ hlex_cards j
          have hs2 : ∑ j : Fin m, #(tildeSeq l γ u R ℒ' j) = ∑ j : Fin m, #(ℒ' j) := by
            dsimp only [gain, loss, Bγ, B] at heq_gl; omega
          rw [hs1, hs2]; exact hmax'.sum_le hℱ'
        have hother_sum : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ'' α) + loss = W := by
          rw [← hW, ← sum_add_distrib]
          refine sum_congr rfl fun α hα ↦ ?_
          have hc : #(ℒ'' α) = #(tildeSeq l γ u R ℒ' α) := hlex_cards α
          have hne := h1_ne α (mem_erase.mp hα).1
          dsimp only [B]; omega
        have hW_lt : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ'' α) < W := by omega
        have hγ_gt : #(ℒ' γ) < #(ℒ'' γ) := by
          have hc : #(ℒ'' γ) = #(tildeSeq l γ u R ℒ' γ) := hlex_cards γ
          dsimp only [gain, Bγ] at hgain_pos
          omega
        have hstar'' : #(starFamily n hn (R γ)) ≤ #(ℒ'' γ) := by omega
        have hrec_res := ih _ hW_lt ℒ'' rfl hℒ''_max (fun j ↦ hℒ''_max.isMonotoneFamily j)
          (fun j ↦ isLeftCompressed_lexInitTransform (R j) _)
          (fun j r hr ↦ isLexInitSeg_sliceFamily_lexInitTransform hr _) hstar''
        rcases hrec_res with hall_star'' | ⟨hstar_le_m, hℒ''_γ, hℒ''_α⟩
        · have hγ_card : #(ℒ'' γ) = #(starFamily n hn (R γ)) := congrArg card (hall_star'' γ)
          omega
        · exfalso
          set kTilde := otherMaxMin m R γ
          have hk1 : 1 ≤ kTilde := one_le_otherMaxMin hm hRne hR γ
          have hk_le_b₀ : kTilde ≤ (R α₀).max' (hRne α₀) := otherMaxMin_le hRne hα₀γ
          have hkn : kTilde ≤ n := by
            have := (mem_Icc.mp (hR α₀ hb_max)).2; omega
          have hk2 : 2 ≤ kTilde := by
            by_contra! hk_lt
            have hk_eq1 : kTilde = 1 := by omega
            have hM1_one : M1Init n 1 (R γ) = starFamily n hn (R γ) := by
              ext A; rw [mem_M1Init, mem_starFamily]
              refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, fun h0 ↦
                ⟨⟨0, hn⟩, mem_inter.mpr ⟨h0, mem_finInitialSegment.mpr (by dsimp; omega)⟩⟩⟩
              have hx_lt := mem_finInitialSegment.mp (mem_inter.mp hx).2
              have hx0 : x = ⟨0, hn⟩ := Fin.ext (by dsimp at hx_lt ⊢; omega)
              exact hx0 ▸ (mem_inter.mp hx).1
            rw [hk_eq1, hM1_one] at hℒ''_γ
            have hγ_card : #(ℒ'' γ) = #(starFamily n hn (R γ)) := congrArg card hℒ''_γ
            omega
          have hc_pos : 0 < #(B α₀) * #Bγ :=
            Nat.mul_pos (card_pos.mpr ⟨_, hφE⟩) (card_pos.mpr ⟨E, hE⟩)
          have hterm_eq : ∀ a ∈ R γ,
              (#(B α₀) * #Bγ) *
                (guardedChoose (n - l) (((R α₀).max' (hRne α₀) : ℤ) - ((l + 1 - u : ℕ) : ℤ)) *
                  guardedChoose (n - l) ((a : ℤ) - u)) =
              (#(B α₀) * #Bγ) *
                (guardedChoose (n - l) (((R α₀).max' (hRne α₀) : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) *
                  guardedChoose (n - l) ((a : ℤ) - u + 1)) := by
            intro a ha
            refine _root_.le_antisymm
              (hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) _ hb_max a ha) ?_
            by_contra! hlt_a
            have hlt_tot : loss * gain2 < gain * loss2 := by
              rw [hLHS_eq, hRHS_eq]
              refine sum_lt_sum (fun α hα ↦ sum_le_sum fun b hb ↦ sum_le_sum fun a' ha' ↦
                  hterm_le α hα b hb a' ha')
                ⟨α₀, mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩, ?_⟩
              refine sum_lt_sum (fun b hb ↦ sum_le_sum fun a' ha' ↦
                  hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) b hb a' ha')
                ⟨(R α₀).max' (hRne α₀), hb_max, ?_⟩
              exact sum_lt_sum (fun a' ha' ↦
                hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) _ hb_max a' ha') ⟨a, ha, hlt_a⟩
            omega
          set a₀ := (R γ).max' (hRne γ)
          set b₀ := (R α₀).max' (hRne α₀)
          have hab₀_eq : a₀ + b₀ = n := by
            by_contra hne_n
            have hlt_n : a₀ + b₀ < n := lt_of_le_of_ne hmax_sum_le hne_n
            have hlt_c := Nat.mul_lt_mul_of_pos_left
              (guardedChoose_mul_lt_succ (N := n - l)
                (p := (b₀ : ℤ) - ((l + 1 - u : ℕ) : ℤ)) (q := (a₀ : ℤ) - u)
                (by omega) (by omega) (by omega)) hc_pos
            have heq_c := hterm_eq a₀ ha_max
            omega
          have ha_dichot : ∀ a ∈ R γ, a = a₀ ∨ a + 1 < u := by
            intro a ha
            by_cases hau : u ≤ a
            · left
              have ha_le : a ≤ a₀ := le_max' (R γ) a ha
              by_contra hne_a
              have hlt_n : a + b₀ < n := by omega
              have hlt_c := Nat.mul_lt_mul_of_pos_left
                (guardedChoose_mul_lt_succ (N := n - l)
                  (p := (b₀ : ℤ) - ((l + 1 - u : ℕ) : ℤ)) (q := (a : ℤ) - u)
                  (by omega) (by omega) (by omega)) hc_pos
              have heq_c := hterm_eq a ha
              omega
            · right
              by_contra! hge_u1
              have ha_eq : a = u - 1 := by omega
              have heq_c := hterm_eq a ha
              have hneg : ((a : ℤ) - u) < 0 := by omega
              have hz_lhs : guardedChoose (n - l) ((a : ℤ) - u) = 0 :=
                guardedChoose_of_neg (n - l) hneg
              have hz_rhs1 : 1 ≤ guardedChoose (n - l)
                  ((b₀ : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) := by
                rw [guardedChoose_of_nonneg _ (by omega)]
                exact Nat.choose_pos (by omega)
              have hz_rhs2 : guardedChoose (n - l) ((a : ℤ) - u + 1) = 1 := by
                rw [show (a : ℤ) - u + 1 = (0 : ℕ) by omega, guardedChoose_ofNat,
                  Nat.choose_zero_right]
              rw [hz_lhs, mul_zero, mul_zero, hz_rhs2, mul_one] at heq_c
              have hrhs_pos : 0 < (#(B α₀) * #Bγ) *
                  guardedChoose (n - l) ((b₀ : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) :=
                Nat.mul_pos hc_pos hz_rhs1
              omega
          by_cases hex_small : ∃ a ∈ R γ, a + 1 < u
          · obtain ⟨a, ha, ha_lt⟩ := hex_small
            have ha_bd := mem_Icc.mp (hR γ ha)
            have hsl_tilde : sliceFamily (tildeSeq l γ u R ℒ' γ) a = sliceFamily (ℒ' γ) a :=
              sliceFamily_tildeSeq_self_of_lt (by omega) hln γ R ℒ' ha_lt
            have hcard_sl : #(sliceFamily (ℒ' γ) a) = #(sliceFamily (M1Init n kTilde (R γ)) a) := by
              have hc1 : #(sliceFamily (ℒ'' γ) a) = #(sliceFamily (tildeSeq l γ u R ℒ' γ) a) := by
                dsimp only [ℒ'']
                rw [sliceFamily_lexInitTransform ha, card_lexInitSeg_of_le]
                have hle := (sized_sliceFamily (tildeSeq l γ u R ℒ' γ) a).card_le
                simpa [Fintype.card_fin] using hle
              rw [← hsl_tilde, ← hc1, hℒ''_γ]
            have hsl_eq : sliceFamily (ℒ' γ) a = sliceFamily (M1Init n kTilde (R γ)) a :=
              (hlex' γ a ha).eq_of_card_eq (isLexInitSeg_sliceFamily_M1Init ha) hcard_sl
            have hsub_all : ∀ α : Fin m, α ≠ γ → ℒ' α ⊆ ℒ'' α := by
              intro α hαγ B' hB'
              rw [hℒ''_α α hαγ, mem_M2Init]
              have hB'_R : #B' ∈ R α := mem_uniformFamily.mp (hmax'.valid.subset α hB')
              refine ⟨hB'_R, fun x hxI ↦ ?_⟩
              by_contra hxB'
              have hab' : a + #B' ≤ n :=
                (Nat.add_le_add (le_max' (R γ) a ha) (le_max' (R α) #B' hB'_R)).trans
                  ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
              have hrem : a - 1 ≤ #(((univ : Finset (Fin n)).erase x) \ B') := by
                rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ B', hxB'⟩),
                  card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
                omega
              obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hrem
              have hxT : x ∉ T := fun h ↦ notMem_erase _ _ (mem_sdiff.mp (hT_sub h)).1
              set A := insert x T
              have hA_card : #A = a := by
                rw [card_insert_of_notMem hxT, hT_card, Nat.sub_add_cancel ha_bd.1]
              have hA_sl : A ∈ sliceFamily (M1Init n kTilde (R γ)) a :=
                mem_sliceFamily.mpr ⟨mem_M1Init.mpr ⟨hA_card ▸ ha,
                  ⟨x, mem_inter.mpr ⟨mem_insert_self x T, hxI⟩⟩⟩, hA_card⟩
              rw [← hsl_eq] at hA_sl
              have hdisj : Disjoint A B' := disjoint_left.mpr fun z hzA hzB' ↦
                (mem_insert.mp hzA).elim (fun hzx ↦ hxB' (hzx ▸ hzB'))
                  fun hzT ↦ (mem_sdiff.mp (hT_sub hzT)).2 hzB'
              exact hmax'.valid.crossIntersecting_of_ne hαγ.symm
                (sliceFamily_subset _ _ hA_sl) hB' hdisj
            have hW_le : W ≤ ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ'' α) := by
              rw [← hW]
              exact sum_le_sum fun α hα ↦ card_le_card (hsub_all α (mem_erase.mp hα).1)
            omega
          · push Not at hex_small
            have hRγ_eq : R γ = {a₀} := by
              ext a; rw [mem_singleton]
              refine ⟨fun ha ↦ (ha_dichot a ha).resolve_right (by have := hex_small a ha; omega),
                fun h ↦ h ▸ ha_max⟩
            have hiii : m = 2 ∧ R α₀ = {b₀} := by
              by_contra hnot_iii
              have hlt_st := mConfigSum_lt_starSumBound_of_add_eq hm hRne hR hn_k hα₀γ hRγ_eq
                hb_max hab₀_eq hk2 hk_le_b₀ hnot_iii
              omega
            have hn_eq_k : n = (twoLargestMax m R).1 + (twoLargestMax m R).2 := by
              have hsum_le := max'_add_max'_le_twoLargestMax hm hRne hα₀γ.symm
              change a₀ + b₀ ≤ (twoLargestMax m R).1 + (twoLargestMax m R).2 at hsum_le
              omega
            obtain ⟨i₁, i₂, hi₁₂, hi₁_max, hi₂_max, _⟩ := twoLargestMax_spec hm hRne
            have hpair : ∀ x : Fin m, x = γ ∨ x = α₀ := by
              intro x; by_contra! hne
              have hc : #({x, γ, α₀} : Finset (Fin m)) = 3 := by
                rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair hα₀γ.symm]
              have hle := card_le_univ ({x, γ, α₀} : Finset (Fin m))
              rw [hc, Fintype.card_fin] at hle; omega
            refine hnot_iii_param ⟨hn_eq_k, hiii.1, i₁, i₂, hi₁₂, ?_, ?_⟩
            · rcases hpair i₁ with rfl | rfl
              · exact hRγ_eq.trans (congrArg singleton hi₁_max)
              · exact hiii.2.trans (congrArg singleton hi₁_max)
            · rcases hpair i₂ with rfl | rfl
              · exact hRγ_eq.trans (congrArg singleton hi₂_max)
              · exact hiii.2.trans (congrArg singleton hi₂_max)

end DichotomyAndStarRigidity

/-! ### 2. Complete Theorem `maintheorem` -/

section MainTheoremComplete

/-- **Main Theorem (`maintheorem` of `arXiv:2411.18426`)**:
Let `m ≥ 2`, `n > 0`, and `R j ⊆ Icc 1 n` be non-empty size sets with `k₁ + k₂ ≤ n`, where
`(k₁, k₂) = twoLargestMax m R`. Then:
1. For every non-empty cross-intersecting sequence `ℱ`, `∑ j, #(ℱ j) ≤ mainBound m n R`.
2. For any `ℱ : Fin m → Finset (Finset (Fin n))`, `ℱ` is non-empty cross-intersecting with
   `∑ j, #(ℱ j) = mainBound m n R` if and only if `IsExtremalMainConfig hn R ℱ` holds (i.e. `ℱ`
   has one of the four extremal structures `(i)`–`(iv)` up to ground-set permutations). -/
theorem maintheorem {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    (ℱ : Fin m → Finset (Finset (Fin n))) :
    (IsNonemptyCrossIntersecting R ℱ → ∑ j : Fin m, #(ℱ j) ≤ mainBound m n R) ∧
      ((IsNonemptyCrossIntersecting R ℱ ∧ ∑ j : Fin m, #(ℱ j) = mainBound m n R) ↔
        IsExtremalMainConfig hn R ℱ) := by
  refine ⟨maintheorem_upper_bound hm hn hRne hR hn_k,
    ⟨fun ⟨hℱ, hsum⟩ ↦ ?_, maintheorem_sufficiency hm hn hRne hR hn_k⟩⟩
  rw [isExtremalMainConfig_iff]
  by_cases hiii_param : n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
      ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
        R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2}
  · rcases hiii_param with ⟨hn_eq, hm2, i₁, i₂, h₁₂, hRi₁, hRi₂⟩
    obtain ⟨hsub₂, hpos₂, hlt₂, hℱi₁⟩ :=
      rigidity_case_iii hm2 hR hn_eq h₁₂ hRi₁ hRi₂ hℱ hsum
    exact Or.inr (Or.inr (Or.inl ⟨hn_eq, hm2, i₁, i₂, h₁₂, hRi₁, hRi₂, hsub₂, hpos₂, hlt₂, hℱi₁⟩))
  · by_cases hiv_param : ∃ k : ℕ, n = 2 * k ∧ 3 ≤ m ∧ ∀ j : Fin m, R j = {k}
    · rcases hiv_param with ⟨k, hn_2k, hm3, hRk⟩
      have hk1 : 1 ≤ k := (mem_Icc.mp (hR ⟨0, by omega⟩ (hRk _ ▸ mem_singleton_self k))).1
      have hmain_eq : mainBound m n R = m * (n - 1).choose (k - 1) := by
        have hstar_eq : starSumBound m n R = m * (n - 1).choose (k - 1) := by
          rw [starSumBound_def]
          calc ∑ j : Fin m, ∑ a ∈ R j, (n - 1).choose (a - 1)
              = ∑ _ : Fin m, (n - 1).choose (k - 1) :=
                sum_congr rfl fun j _ ↦ by rw [hRk j, sum_singleton]
            _ = m * (n - 1).choose (k - 1) := by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← hstar_eq, mainBound_def, max_eq_left]
        refine Finset.sup_le fun γ _ ↦ ?_
        have hother_eq : otherMaxMin m R γ = k := by
          obtain ⟨j, _, hj⟩ := exists_eq_otherMaxMin hm hRne γ
          rw [← hj]; simp [hRk j]
        rw [hother_eq]
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · rw [mConfigSum_one_eq_starSumBound hn hR γ]
        · exact (mConfigSum_lt_starSumBound_of_add_eq hm hRne hR hn_k
            (show (if γ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩) ≠ γ by
              split_ifs with h <;> intro heq
              · rw [h] at heq; have hv := Fin.ext_iff.mp heq; dsimp at hv; omega
              · exact h heq.symm)
            (hRk γ) (by rw [hRk]; exact mem_singleton_self k) (by omega) hk2 le_rfl
            (fun h ↦ by omega)).le
      obtain ⟨𝒢, h𝒢_sz, h𝒢_int, h𝒢_card, hℱ_eq⟩ :=
        rigidity_case_iv hm3 hk1 hn_2k hRk hℱ (hsum.trans hmain_eq)
      exact Or.inr (Or.inr (Or.inr ⟨k, hn_2k, hm3, hRk, 𝒢, h𝒢_sz, h𝒢_int, h𝒢_card, hℱ_eq⟩))
    · have hℱ_max : IsMaxCrossIntersectingSum R ℱ :=
        isMaxCrossIntersectingSum_iff.mpr ⟨hℱ, fun ℱ' hℱ' ↦
          (maintheorem_upper_bound hm hn hRne hR hn_k hℱ').trans_eq hsum.symm⟩
      obtain ⟨γ, hγ_star⟩ :=
        exists_star_le_of_isMaxCrossIntersectingSum (by omega) hn hRne hR hℱ_max
      obtain ⟨hlex_valid, hlex_cards⟩ := hℱ.lexInitTransform
      let ℒ : Fin m → Finset (Finset (Fin n)) := fun j ↦ lexInitTransform (R j) (ℱ j)
      have hℒ_max : IsMaxCrossIntersectingSum R ℒ := by
        refine isMaxCrossIntersectingSum_iff.mpr ⟨hlex_valid, fun ℱ' hℱ' ↦ ?_⟩
        have hs : ∑ j : Fin m, #(ℒ j) = ∑ j : Fin m, #(ℱ j) := sum_congr rfl fun j _ ↦ hlex_cards j
        rw [hs]; exact hℱ_max.sum_le hℱ'
      have hstar_ℒ : #(starFamily n hn (R γ)) ≤ #(ℒ γ) := by rw [hlex_cards γ]; exact hγ_star
      have hdich := lex_maximizer_dichotomy hm hn hRne hR hn_k hiii_param hℒ_max
        (fun j ↦ hℒ_max.isMonotoneFamily j) (fun j ↦ isLeftCompressed_lexInitTransform (R j) (ℱ j))
        (fun j r hr ↦ isLexInitSeg_sliceFamily_lexInitTransform hr (ℱ j)) hstar_ℒ
      rcases hdich with hall_star | ⟨hstar_le_m, hℒ_γ, hℒ_α⟩
      · have hslice_card : ∀ j : Fin m, ∀ a ∈ R j,
            #(sliceFamily (ℱ j) a) = (n - 1).choose (a - 1) := by
          intro j a ha
          have ha_bd := mem_Icc.mp (hR j ha)
          have h1 : #(sliceFamily (ℒ j) a) = #(sliceFamily (ℱ j) a) := by
            dsimp only [ℒ]
            rw [sliceFamily_lexInitTransform ha, card_lexInitSeg_of_le]
            have hle := (sized_sliceFamily (ℱ j) a).card_le
            simpa [Fintype.card_fin] using hle
          rw [← h1, hall_star j]
          have hst_eq : sliceFamily (starFamily n hn (R j)) a = Finset.starFamily ⟨0, hn⟩ a := by
            ext C; simp only [mem_sliceFamily, mem_starFamily, Finset.mem_starFamily]
            exact ⟨fun ⟨⟨_, h0⟩, hc⟩ ↦ ⟨hc, h0⟩, fun ⟨hc, h0⟩ ↦ ⟨⟨hc ▸ ha, h0⟩, hc⟩⟩
          rw [hst_eq]
          have hc := Finset.card_starFamily (⟨0, hn⟩ : Fin n) ha_bd.1
          simpa [Fintype.card_fin] using hc
        have hsum_star : mainBound m n R = starSumBound m n R := by
          rw [← hsum, starSumBound_eq_sum_card_starFamily hn hR]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← hlex_cards j]; exact congrArg card (hall_star j)
        have hbound_all : ∀ δ : Fin m,
            mConfigSum m n (otherMaxMin m R δ) R δ ≤ starSumBound m n R := fun δ ↦ by
          rw [← hsum_star]; exact mConfigSum_otherMaxMin_le_mainBound m n R δ
        obtain ⟨π, hπ⟩ := rigidity_star_of_slice_card_eq hm hn hRne hR hn_k hiii_param hiv_param
          hℱ hslice_card
        exact Or.inl ⟨hbound_all, π, hπ⟩
      · have hcard_γ : #(ℱ γ) = #(M1Init n (otherMaxMin m R γ) (R γ)) := by
          rw [← hlex_cards γ]; exact congrArg card hℒ_γ
        have hcard_α : ∀ α : Fin m, α ≠ γ →
            #(ℱ α) = #(M2Init n (otherMaxMin m R γ) (R α)) := fun α hα ↦ by
          rw [← hlex_cards α]; exact congrArg card (hℒ_α α hα)
        have hm_eq_main : mConfigSum m n (otherMaxMin m R γ) R γ = mainBound m n R := by
          rw [← hsum, ← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℱ j)) (mem_univ γ),
            mConfigSum_def, hcard_γ]
          congr 1
          exact sum_congr rfl fun α hα ↦ (hcard_α α (mem_erase.mp hα).1).symm
        obtain ⟨π, hπγ, hπα⟩ := rigidity_case_ii hm hRne hR hn_k hℱ hcard_γ hcard_α
        exact Or.inr (Or.inl ⟨γ, hstar_le_m, hm_eq_main, π, hπγ, hπα⟩)

end MainTheoremComplete

end Papers.arxiv_2411_18426
end
