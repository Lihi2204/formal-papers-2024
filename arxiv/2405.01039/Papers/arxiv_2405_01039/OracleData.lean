module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_01039.OracleChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ando–Fujishige Orthant-Flip Theorem and Complete Vertex Oracle Data

This module proves the Ando–Fujishige orthant-flip theorem and implements the `O(n^2)`-time,
`O(n^2)`-space computation of the complete vertex data `(O, satPos, satNeg, depPos, depNeg)` for
an extreme point `x` of a bisubmodular polyhedron.

## Main definitions

* `flipSubset`, `restrictOutside`, `orthantUpset`: Orthant-flip combinatorics on signed subsets.
* `VertexOracleData`: Complete vertex oracle representation stored in `2 * n^2 + 3 * n` cells.
* `computeVertexDataM`: `O(n^2)`-time, `O(n^2)`-oracle-call computation of `VertexOracleData`.

## Main results

* `orthantFlip_spec`: Ando–Fujishige orthant-flip theorem characterizing opposite-sign saturation.
* `computeVertexDataM_spec`, `computeVertexDataM_time_le`: Exact correctness and `≤ 15*n^2 + 4*n`
  tick bound.
-/

public section

namespace Papers.arxiv_2405_01039

open Cslib.Algorithms.Lean Finset Set

section OracleData

variable {n : ℕ}

/-! ### Ando–Fujishige orthant-flip theorem and complete `VertexOracleData` (`O(n^2)`) -/

/-- Flip the signs of all elements in a subset `U : Finset (Fin n)` inside an orthant `O`. -/
def flipSubset (O : SignedSubset (Fin n)) (U : Finset (Fin n)) : SignedSubset (Fin n) where
  pos := (O.pos \ U) ∪ (O.neg ∩ U)
  neg := (O.neg \ U) ∪ (O.pos ∩ U)
  disjoint := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at h1 h2
    rcases h1 with ⟨hp, hnu⟩ | ⟨hn, hu⟩ <;> rcases h2 with ⟨hn', hnu'⟩ | ⟨hp', hu'⟩
    · exact Finset.disjoint_left.1 O.disjoint hp hn'
    · exact hnu hu'
    · exact hnu' hu
    · exact Finset.disjoint_right.1 O.disjoint hn hp'

/-- Restrict a signed subset `O` to `Finset.univ \ U`. -/
def restrictOutside (O : SignedSubset (Fin n)) (U : Finset (Fin n)) : SignedSubset (Fin n) where
  pos := O.pos \ U
  neg := O.neg \ U
  disjoint := O.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset

private lemma restrictOutside_le (O : SignedSubset (Fin n)) (U : Finset (Fin n)) :
    restrictOutside O U ≤ O :=
  ⟨Finset.sdiff_subset, Finset.sdiff_subset⟩

private lemma restrictOutside_le_flipSubset (O : SignedSubset (Fin n)) (U : Finset (Fin n)) :
    restrictOutside O U ≤ flipSubset O U :=
  ⟨Finset.subset_union_left, Finset.subset_union_left⟩

lemma isOrthant_flipSubset {O : SignedSubset (Fin n)} (hO : IsOrthant O)
    (U : Finset (Fin n)) : IsOrthant (flipSubset O U) := by
  rw [isOrthant_iff]
  intro k
  simp only [flipSubset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  rcases isOrthant_iff.1 hO k with hp | hn <;> by_cases hu : k ∈ U
  · exact Or.inr (Or.inr ⟨hp, hu⟩)
  · exact Or.inl (Or.inl ⟨hp, hu⟩)
  · exact Or.inl (Or.inr ⟨hn, hu⟩)
  · exact Or.inr (Or.inl ⟨hn, hu⟩)

lemma charVec_flipSubset {O : SignedSubset (Fin n)} (hO : IsOrthant O)
    (U : Finset (Fin n)) (k : Fin n) :
    (flipSubset O U).charVec k = if k ∈ U then -O.charVec k else O.charVec k := by
  rcases isOrthant_iff.1 hO k with hp | hn
  · have hnn : k ∉ O.neg := Finset.disjoint_left.1 O.disjoint hp
    rw [SignedSubset.charVec_of_mem_pos hp]
    by_cases hu : k ∈ U
    · have hmem : k ∈ (flipSubset O U).neg := by simp [flipSubset, hp, hu]
      simp only [hu, ↓reduceIte, SignedSubset.charVec_of_mem_neg hmem]
    · have hmem : k ∈ (flipSubset O U).pos := by simp [flipSubset, hp, hu]
      simp only [hu, ↓reduceIte, SignedSubset.charVec_of_mem_pos hmem]
  · have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hn
    rw [SignedSubset.charVec_of_mem_neg hn]
    by_cases hu : k ∈ U
    · have hmem : k ∈ (flipSubset O U).pos := by simp [flipSubset, hn, hu]
      simp only [hu, ↓reduceIte, SignedSubset.charVec_of_mem_pos hmem]; omega
    · have hmem : k ∈ (flipSubset O U).neg := by simp [flipSubset, hn, hu]
      simp only [hu, ↓reduceIte, SignedSubset.charVec_of_mem_neg hmem]

/-- The orthant-upset `U(i)` consisting of all coordinates `k` whose chain-sign dependence set
`dep(x, σ_k k)` contains `i` in its support. -/
noncomputable def orthantUpset
    (chainDep : Fin n → SignedSubset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k : Fin n => i ∈ (chainDep k).support)

/-- **Ando–Fujishige Orthant-Flip Theorem**: Given a tight orthant `O ∈ ℱ(x)` and the chain-sign
dependence sets `chainDep k = if k ∈ O.pos then depPos f x k else depNeg f x k`, the element `i`
is saturated in the opposite sign of `O` iff `flipSubset O (orthantUpset chainDep i) ∈ ℱ(x)`,
and moreover `restrictOutside O (orthantUpset chainDep i) ∈ ℱ(x)` and every `k ∈ U(i)` belongs
to the opposite dependence set with flipped sign. -/
theorem orthantFlip_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ bisubmodularPolyhedron f)
    {O : SignedSubset (Fin n)} (hO : IsOrthant O) (hOtight : O ∈ tightFamily f x)
    (chainDep : Fin n → SignedSubset (Fin n))
    (hdep : ∀ k : Fin n,
      chainDep k = if k ∈ O.pos then depPos f x k else depNeg f x k)
    (i : Fin n) :
    let U := orthantUpset chainDep i
    restrictOutside O U ∈ tightFamily f x ∧
    (i ∈ O.pos →
      (i ∈ satNeg f x ↔ flipSubset O U ∈ tightFamily f x) ∧
      (i ∈ satNeg f x →
        depNeg f x i ≤ flipSubset O U ∧
        ∀ k ∈ U, k ∈ (depNeg f x i).support)) ∧
    (i ∈ O.neg →
      (i ∈ satPos f x ↔ flipSubset O U ∈ tightFamily f x) ∧
      (i ∈ satPos f x →
        depPos f x i ≤ flipSubset O U ∧
        ∀ k ∈ U, k ∈ (depPos f x i).support)) := by
  intro U
  have hchainDep_tight : ∀ k : Fin n,
      chainDep k ∈ tightFamily f x ∧ chainDep k ≤ O ∧
      (k ∈ O.pos → k ∈ (chainDep k).pos) ∧ (k ∈ O.neg → k ∈ (chainDep k).neg) := by
    intro k
    rw [hdep k]
    by_cases hkp : k ∈ O.pos
    · simp only [hkp, ↓reduceIte]
      have hsat : k ∈ satPos f x := (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hkp⟩
      have ⟨hD, hk, hmin⟩ := depPos_mem_tightFamily hf.isBisubmodular hx hsat
      exact ⟨hD, hmin O hOtight hkp, fun _ => hk,
        fun hkn => absurd hkn (Finset.disjoint_left.1 O.disjoint hkp)⟩
    · simp only [hkp, ↓reduceIte]
      have hkn : k ∈ O.neg := (isOrthant_iff.1 hO k).resolve_left hkp
      have hsat : k ∈ satNeg f x := (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hkn⟩
      have ⟨hD, hk, hmin⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx hsat
      exact ⟨hD, hmin O hOtight hkn, False.elim, fun _ => hk⟩
  -- `k ∉ U → (chainDep k).support` is disjoint from `U`.
  have hdisj_U : ∀ k : Fin n, k ∉ U → ∀ r ∈ (chainDep k).support, r ∉ U := by
    intro k hkU r hr hrU
    apply hkU
    simp only [U, orthantUpset, Finset.mem_filter, Finset.mem_univ, true_and] at hrU ⊢
    have ⟨hDk_tight, hDk_le, _, _⟩ := hchainDep_tight k
    have hle_r : chainDep r ≤ chainDep k := by
      rw [hdep r]
      by_cases hrp : r ∈ O.pos
      · simp only [hrp, ↓reduceIte]
        have hr_in : r ∈ (chainDep k).pos := by
          rcases SignedSubset.mem_support.1 hr with hp | hn
          · exact hp
          · exact absurd (hDk_le.2 hn) (Finset.disjoint_left.1 O.disjoint hrp)
        have hsat := (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hrp⟩
        exact (depPos_mem_tightFamily hf.isBisubmodular hx hsat).2.2 _ hDk_tight hr_in
      · simp only [hrp, ↓reduceIte]
        have hrn : r ∈ O.neg := (isOrthant_iff.1 hO r).resolve_left hrp
        have hr_in : r ∈ (chainDep k).neg := by
          rcases SignedSubset.mem_support.1 hr with hp | hn
          · exact absurd (hDk_le.1 hp) (Finset.disjoint_right.1 O.disjoint hrn)
          · exact hn
        have hsat := (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hrn⟩
        exact (depNeg_mem_tightFamily hf.isBisubmodular hx hsat).2.2 _ hDk_tight hr_in
    exact SignedSubset.support_mono hle_r hrU
  -- Part 1: `restrictOutside O U ∈ ℱ(x)` by taking reduced union of `chainDep k` over `k ∉ U`.
  have hbelow_tight : restrictOutside O U ∈ tightFamily f x := by
    have hfold : ∀ S : Finset (Fin n), (∀ k ∈ S, k ∉ U) →
        ∃ B ∈ tightFamily f x, B ≤ O ∧ S ⊆ B.support ∧ ∀ r ∈ B.support, r ∉ U := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨∅, empty_mem_tightFamily hf.map_empty x,
          SignedSubset.empty_le O, Finset.empty_subset _,
          fun r hr => by simp at hr⟩
      | @insert a s ha ih =>
        intro hnotU
        obtain ⟨B, hBt, hBO, hsB, hBnotU⟩ := ih fun k hk => hnotU k (Finset.mem_insert_of_mem hk)
        have haU : a ∉ U := hnotU a (Finset.mem_insert_self a s)
        have ⟨hDa_t, hDa_O, hap, han⟩ := hchainDep_tight a
        have hU_t := (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx hBt hDa_t).1
        have hinfo := conformal_le_union_inter hBO hDa_O
        refine ⟨B.reducedUnion (chainDep a), hU_t, hinfo.1, ?_, ?_⟩
        · intro k hk
          rw [hinfo.2.1, Finset.mem_union]
          rcases Finset.mem_insert.1 hk with rfl | hks
          · right
            rcases isOrthant_iff.1 hO k with hp | hn
            · exact SignedSubset.mem_support.2 (Or.inl (hap hp))
            · exact SignedSubset.mem_support.2 (Or.inr (han hn))
          · exact Or.inl (hsB hks)
        · intro r hr
          rw [hinfo.2.1, Finset.mem_union] at hr
          rcases hr with hrB | hrD
          · exact hBnotU r hrB
          · exact hdisj_U a haU r hrD
    obtain ⟨B, hBt, hBO, hsub, hnotU⟩ :=
      hfold (Finset.univ \ U) fun k hk => (Finset.mem_sdiff.1 hk).2
    have hBeq : B = restrictOutside O U := by
      refine eq_of_le_of_support_eq hBO (restrictOutside_le O U) ?_
      ext k
      constructor
      · intro hk
        have hkU : k ∉ U := hnotU k hk
        simp only [SignedSubset.mem_support, restrictOutside, Finset.mem_sdiff]
        rcases isOrthant_iff.1 hO k with hp | hn
        · exact Or.inl ⟨hp, hkU⟩
        · exact Or.inr ⟨hn, hkU⟩
      · intro hk
        simp only [SignedSubset.mem_support, restrictOutside, Finset.mem_sdiff] at hk
        have hkU : k ∉ U := hk.elim (fun h => h.2) (fun h => h.2)
        exact hsub (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hkU⟩)
    exact hBeq ▸ hBt
  -- Helper: any `A ∈ ℱ(x)` with opposite sign at `i` forces flipped signs on all `k ∈ U`.
  have hforce_U : ∀ A ∈ tightFamily f x, A.charVec i = -O.charVec i →
      ∀ k ∈ U, A.charVec k = -O.charVec k := by
    intro A hAt hAi k hkU
    have hi_in : i ∈ (chainDep k).support :=
      (Finset.mem_filter.1 hkU).2
    have ⟨hDk_t, hDk_le, hkp_in, hkn_in⟩ := hchainDep_tight k
    by_cases hki : k = i
    · subst hki; exact hAi
    · -- Construct the arc in `G(x)` connecting `k` and `i` from `i ∈ (chainDep k).support`.
      have hG_mem : ∀ v : Fin n → ℤ, v ∈ (vertexGraphRaw f x).arcs →
          dotInt v A.charVec ≤ 0 := fun v hv => by
        have hvG : v ∈ (vertexSignedPoset f x).arcs := by
          rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx]
          exact (vertexGraphRaw f x).subset_transitiveClosure hv
        exact (mem_vertexSignedPoset_iff.1 hvG).2 A hAt
      rcases isOrthant_iff.1 hO k with hkp | hkn <;>
        rcases isOrthant_iff.1 hO i with hip | hin
      · have hi_p : i ∈ (depPos f x k).pos := by
          rw [hdep k] at hi_in; simp only [hkp, ↓reduceIte] at hi_in
          rcases SignedSubset.mem_support.1 hi_in with hp | hn
          · exact hp
          · have hle' := hDk_le
            rw [hdep k] at hle'; simp only [hkp, ↓reduceIte] at hle'
            exact absurd (hle'.2 hn) (Finset.disjoint_left.1 O.disjoint hip)
        have hks : k ∈ satPos f x :=
          (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hkp⟩
        have harc : arcDiff k i ∈ (vertexGraphRaw f x).arcs :=
          mem_vertexGraphRaw_iff.2 (Or.inr (Or.inr (Or.inl ⟨k, i, hki, Or.inl ⟨hks, hi_p⟩, rfl⟩)))
        have hdot := hG_mem _ harc
        rw [dotInt_arcDiff, hAi, SignedSubset.charVec_of_mem_pos hip] at hdot
        rw [SignedSubset.charVec_of_mem_pos hkp]
        rcases SignedSubset.charVec_range A k with h | h | h <;> omega
      · have hi_n : i ∈ (depPos f x k).neg := by
          rw [hdep k] at hi_in; simp only [hkp, ↓reduceIte] at hi_in
          rcases SignedSubset.mem_support.1 hi_in with hp | hn
          · have hle' := hDk_le
            rw [hdep k] at hle'; simp only [hkp, ↓reduceIte] at hle'
            exact absurd (hle'.1 hp) (Finset.disjoint_right.1 O.disjoint hin)
          · exact hn
        have hks : k ∈ satPos f x :=
          (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hkp⟩
        have harc : arcPos k i ∈ (vertexGraphRaw f x).arcs :=
          mem_vertexGraphRaw_iff.2
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, i, hki, Or.inl ⟨hks, hi_n⟩, rfl⟩))))
        have hdot := hG_mem _ harc
        rw [dotInt_arcPos, hAi, SignedSubset.charVec_of_mem_neg hin] at hdot
        rw [SignedSubset.charVec_of_mem_pos hkp]
        rcases SignedSubset.charVec_range A k with h | h | h <;> omega
      · have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
        have hi_p : i ∈ (depNeg f x k).pos := by
          rw [hdep k] at hi_in; simp only [hnp, ↓reduceIte] at hi_in
          rcases SignedSubset.mem_support.1 hi_in with hp | hn
          · exact hp
          · have hle' := hDk_le
            rw [hdep k] at hle'; simp only [hnp, ↓reduceIte] at hle'
            exact absurd (hle'.2 hn) (Finset.disjoint_left.1 O.disjoint hip)
        have hks : k ∈ satNeg f x :=
          (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hkn⟩
        have harc : arcNeg k i ∈ (vertexGraphRaw f x).arcs :=
          mem_vertexGraphRaw_iff.2
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, i, hki, Or.inl ⟨hks, hi_p⟩, rfl⟩))))
        have hdot := hG_mem _ harc
        rw [dotInt_arcNeg, hAi, SignedSubset.charVec_of_mem_pos hip] at hdot
        rw [SignedSubset.charVec_of_mem_neg hkn]
        rcases SignedSubset.charVec_range A k with h | h | h <;> omega
      · have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
        have hi_n : i ∈ (depNeg f x k).neg := by
          rw [hdep k] at hi_in; simp only [hnp, ↓reduceIte] at hi_in
          rcases SignedSubset.mem_support.1 hi_in with hp | hn
          · have hle' := hDk_le
            rw [hdep k] at hle'; simp only [hnp, ↓reduceIte] at hle'
            exact absurd (hle'.1 hp) (Finset.disjoint_right.1 O.disjoint hin)
          · exact hn
        have hks : k ∈ satNeg f x :=
          (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨O, hOtight, hkn⟩
        have harc : arcDiff i k ∈ (vertexGraphRaw f x).arcs :=
          mem_vertexGraphRaw_iff.2
            (Or.inr (Or.inr (Or.inl ⟨i, k, Ne.symm hki, Or.inr ⟨hks, hi_n⟩, rfl⟩)))
        have hdot := hG_mem _ harc
        rw [dotInt_arcDiff, hAi, SignedSubset.charVec_of_mem_neg hin] at hdot
        rw [SignedSubset.charVec_of_mem_neg hkn]
        rcases SignedSubset.charVec_range A k with h | h | h <;> omega
  -- From `A ∈ ℱ(x)` with `A.charVec i = -O.charVec i`,
  -- `(restrictOutside O U).conformalUnion A = flipSubset O U`.
  have hflip_of_opp : ∀ A ∈ tightFamily f x, A.charVec i = -O.charVec i →
      flipSubset O U ∈ tightFamily f x := by
    intro A hAt hAi
    have hconf := tightFamily_closed_conformalUnion hf.isBisubmodular hx hbelow_tight hAt
    have heq : (restrictOutside O U).conformalUnion A = flipSubset O U := by
      have hcv : ∀ k : Fin n, ((restrictOutside O U).conformalUnion A).charVec k =
          (flipSubset O U).charVec k := by
        intro k
        rw [charVec_flipSubset hO U k]
        by_cases hkU : k ∈ U
        · have hk_not : k ∉ (restrictOutside O U).support := by
            simp [SignedSubset.mem_support, restrictOutside, hkU]
          have hAk := hforce_U A hAt hAi k hkU
          simp only [hkU, ↓reduceIte, ← hAk]
          rcases SignedSubset.charVec_range A k with h | h | h
          · rw [h]
            exact SignedSubset.charVec_of_mem_pos
              (SignedSubset.mem_conformalUnion_pos.2
                (Or.inr ⟨fun hn => hk_not (SignedSubset.mem_support.2 (Or.inr hn)),
                  SignedSubset.charVec_eq_one_iff.1 h⟩))
          · rw [h]
            exact SignedSubset.charVec_of_mem_neg
              (SignedSubset.mem_conformalUnion_neg.2
                (Or.inr ⟨fun hp => hk_not (SignedSubset.mem_support.2 (Or.inl hp)),
                  SignedSubset.charVec_eq_neg_one_iff.1 h⟩))
          · exfalso
            rcases isOrthant_iff.1 hO k with hp | hn
            · rw [SignedSubset.charVec_of_mem_pos hp] at hAk; omega
            · rw [SignedSubset.charVec_of_mem_neg hn] at hAk; omega
        · simp only [hkU, ↓reduceIte]
          rcases isOrthant_iff.1 hO k with hp | hn
          · rw [SignedSubset.charVec_of_mem_pos hp]
            exact SignedSubset.charVec_of_mem_pos
              (SignedSubset.mem_conformalUnion_pos.2 (Or.inl (Finset.mem_sdiff.2 ⟨hp, hkU⟩)))
          · rw [SignedSubset.charVec_of_mem_neg hn]
            exact SignedSubset.charVec_of_mem_neg
              (SignedSubset.mem_conformalUnion_neg.2 (Or.inl (Finset.mem_sdiff.2 ⟨hn, hkU⟩)))
      ext k
      · rw [← SignedSubset.charVec_eq_one_iff, hcv k, SignedSubset.charVec_eq_one_iff]
      · rw [← SignedSubset.charVec_eq_neg_one_iff, hcv k, SignedSubset.charVec_eq_neg_one_iff]
    exact heq ▸ hconf
  have hiU : i ∈ U := by
    simp only [U, orthantUpset, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases isOrthant_iff.1 hO i with hp | hn
    · exact SignedSubset.mem_support.2 (Or.inl ((hchainDep_tight i).2.2.1 hp))
    · exact SignedSubset.mem_support.2 (Or.inr ((hchainDep_tight i).2.2.2 hn))
  refine ⟨hbelow_tight, ?_, ?_⟩
  · intro hip
    have hi_flip_neg : i ∈ (flipSubset O U).neg := by simp [flipSubset, hip, hiU]
    have hiff : i ∈ satNeg f x ↔ flipSubset O U ∈ tightFamily f x := by
      constructor
      · intro hsat
        have ⟨hD, hiD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx hsat
        exact hflip_of_opp _ hD (by
          rw [SignedSubset.charVec_of_mem_neg hiD, SignedSubset.charVec_of_mem_pos hip])
      · intro hft
        exact (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨_, hft, hi_flip_neg⟩
    refine ⟨hiff, fun hsat => ?_⟩
    have ⟨hD, hiD, hmin⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx hsat
    refine ⟨hmin _ (hiff.1 hsat) hi_flip_neg, fun k hkU => ?_⟩
    have hck := hforce_U _ hD (by
      rw [SignedSubset.charVec_of_mem_neg hiD, SignedSubset.charVec_of_mem_pos hip]) k hkU
    rcases isOrthant_iff.1 hO k with hkp | hkn
    · rw [SignedSubset.charVec_of_mem_pos hkp] at hck
      exact SignedSubset.mem_support.2 (Or.inr (SignedSubset.charVec_eq_neg_one_iff.1 hck))
    · rw [SignedSubset.charVec_of_mem_neg hkn] at hck
      exact SignedSubset.mem_support.2 (Or.inl (SignedSubset.charVec_eq_one_iff.1 (by omega)))
  · intro hin
    have hi_flip_pos : i ∈ (flipSubset O U).pos := by simp [flipSubset, hin, hiU]
    have hiff : i ∈ satPos f x ↔ flipSubset O U ∈ tightFamily f x := by
      constructor
      · intro hsat
        have ⟨hD, hiD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx hsat
        exact hflip_of_opp _ hD (by
          rw [SignedSubset.charVec_of_mem_pos hiD, SignedSubset.charVec_of_mem_neg hin]; omega)
      · intro hft
        exact (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨_, hft, hi_flip_pos⟩
    refine ⟨hiff, fun hsat => ?_⟩
    have ⟨hD, hiD, hmin⟩ := depPos_mem_tightFamily hf.isBisubmodular hx hsat
    refine ⟨hmin _ (hiff.1 hsat) hi_flip_pos, fun k hkU => ?_⟩
    have hck := hforce_U _ hD (by
      rw [SignedSubset.charVec_of_mem_pos hiD, SignedSubset.charVec_of_mem_neg hin]; omega) k hkU
    rcases isOrthant_iff.1 hO k with hkp | hkn
    · rw [SignedSubset.charVec_of_mem_pos hkp] at hck
      exact SignedSubset.mem_support.2 (Or.inr (SignedSubset.charVec_eq_neg_one_iff.1 hck))
    · rw [SignedSubset.charVec_of_mem_neg hkn] at hck
      exact SignedSubset.mem_support.2 (Or.inl (SignedSubset.charVec_eq_one_iff.1 (by omega)))

/-- Complete vertex oracle data computed in `O(n^2)` time & oracle calls and occupying `O(n^2)`
working-memory cells: a tight orthant `orthant`, saturation flags `satPosB`/`satNegB`, and
dependence sets `depPosTbl`/`depNegTbl`. -/
structure VertexOracleData (n : ℕ) where
  /-- A tight orthant `O ∈ ℱ(x)`. -/
  orthant : SignedSubset (Fin n)
  /-- `satPosB i = true ↔ i ∈ sat^{(+)}(x)`. -/
  satPosB : Fin n → Bool
  /-- `satNegB i = true ↔ i ∈ sat^{(-)}(x)`. -/
  satNegB : Fin n → Bool
  /-- `depPosTbl i = dep(x, +i)` whenever `satPosB i = true`. -/
  depPosTbl : Fin n → SignedSubset (Fin n)
  /-- `depNegTbl i = dep(x, -i)` whenever `satNegB i = true`. -/
  depNegTbl : Fin n → SignedSubset (Fin n)

/-- Working memory footprint (in elementary cells: one cell per sign/boolean entry) of
`VertexOracleData n`: `n` (orthant) `+ 2n` (saturation flags) `+ 2n^2` (`dep` tables). -/
def VertexOracleData.spaceCells (n : ℕ) : ℕ :=
  2 * n ^ 2 + 3 * n

theorem VertexOracleData.spaceCells_eq (n : ℕ) :
    VertexOracleData.spaceCells n = 2 * n ^ 2 + 3 * n := by rfl

/-- Semantic correctness predicate certifying that `data : VertexOracleData n` matches the exact
mathematical objects at `(f, x)`. -/
def VertexOracleData.IsValid (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (data : VertexOracleData n) : Prop :=
  IsOrthant data.orthant ∧
  data.orthant ∈ tightFamily f x ∧
  (∀ i : Fin n, data.satPosB i = true ↔ i ∈ satPos f x) ∧
  (∀ i : Fin n, data.satNegB i = true ↔ i ∈ satNeg f x) ∧
  (∀ i : Fin n, i ∈ satPos f x → data.depPosTbl i = depPos f x i) ∧
  (∀ i : Fin n, i ∈ satNeg f x → data.depNegTbl i = depNeg f x i)

theorem VertexOracleData.IsValid.isOrthant {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {d : VertexOracleData n} (hd : d.IsValid f x) : IsOrthant d.orthant := by exact hd.1

theorem VertexOracleData.IsValid.orthant_mem_tightFamily {f : SignedSubset (Fin n) → ℝ}
    {x : Fin n → ℝ} {d : VertexOracleData n} (hd : d.IsValid f x) :
    d.orthant ∈ tightFamily f x := by exact hd.2.1

theorem VertexOracleData.IsValid.satPos_iff {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {d : VertexOracleData n} (hd : d.IsValid f x) (i : Fin n) :
    d.satPosB i = true ↔ i ∈ satPos f x := by exact hd.2.2.1 i

theorem VertexOracleData.IsValid.satNeg_iff {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {d : VertexOracleData n} (hd : d.IsValid f x) (i : Fin n) :
    d.satNegB i = true ↔ i ∈ satNeg f x := by exact hd.2.2.2.1 i

theorem VertexOracleData.IsValid.depPos_eq {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {d : VertexOracleData n} (hd : d.IsValid f x) {i : Fin n} (hi : i ∈ satPos f x) :
    d.depPosTbl i = depPos f x i := by exact hd.2.2.2.2.1 i hi

theorem VertexOracleData.IsValid.depNeg_eq {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {d : VertexOracleData n} (hd : d.IsValid f x) {i : Fin n} (hi : i ∈ satNeg f x) :
    d.depNegTbl i = depNeg f x i := by exact hd.2.2.2.2.2 i hi

/-- Compute `dep(x, σ_k k)` for every element `k` along the reverse chain `L`
(`≤ 4 * n^2` ticks). -/
noncomputable def computeChainDepsAuxM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (O : SignedSubset (Fin n)) (acc : Fin n → SignedSubset (Fin n)) :
    List (Fin n × Bool × SignedSubset (Fin n) × ℝ) → TimeM ℕ (Fin n → SignedSubset (Fin n))
  | [] => pure acc
  | (e, s, prev, valPrev) :: rest => do
    let top := if s then prev.insertPos e else prev.insertNeg e
    let valTop := if s then valPrev + x e else valPrev - x e
    let guard := O.erase e
    let res ← peelRevChainM f x guard top valTop rest
    computeChainDepsAuxM f x O (Function.update acc e res.1) rest

theorem computeChainDepsAuxM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (O : SignedSubset (Fin n)) (acc : Fin n → SignedSubset (Fin n))
    (L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)) :
    (computeChainDepsAuxM f x O acc L).time ≤ 4 * L.length ^ 2 := by
  induction L generalizing acc with
  | nil => simp [computeChainDepsAuxM, TimeM.time_pure]
  | cons hd rest ih =>
    rcases hd with ⟨e, s, prev, valPrev⟩
    simp only [computeChainDepsAuxM, TimeM.time_bind, List.length_cons]
    have h1 := peelRevChainM_time_le f x (O.erase e)
      (if s then prev.insertPos e else prev.insertNeg e)
      (if s then valPrev + x e else valPrev - x e) rest
    have h2 := ih (Function.update acc e
      (peelRevChainM f x (O.erase e) (if s then prev.insertPos e else prev.insertNeg e)
        (if s then valPrev + x e else valPrev - x e) rest).ret.1)
    nlinarith

theorem computeChainDepsAuxM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ bisubmodularPolyhedron f)
    {O : SignedSubset (Fin n)} (hO : IsOrthant O)
    (acc : Fin n → SignedSubset (Fin n))
    {top : SignedSubset (Fin n)} {valTop : ℝ}
    {L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)}
    (hchain : ValidRevChain f x top valTop L) (htop_le : top ≤ O)
    (hacc : ∀ k ∉ top.support,
      acc k = if k ∈ O.pos then depPos f x k else depNeg f x k) :
    ∀ k : Fin n,
      (computeChainDepsAuxM f x O acc L).ret k =
        if k ∈ O.pos then depPos f x k else depNeg f x k := by
  induction hchain generalizing acc with
  | nil =>
    intro k
    simp only [computeChainDepsAuxM, TimeM.ret_pure]
    exact hacc k (by simp)
  | @cons e s prev top' valPrev valTop' rest he_not htop' hval' htight' hrest ih =>
    have hprev_le_top' : prev ≤ top' := by
      rw [htop']
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun i hi => by
          rw [SignedSubset.pos_insertNeg]; exact Finset.mem_erase.2
            ⟨fun h => he_not (h ▸ SignedSubset.mem_support.2 (Or.inl hi)), hi⟩,
          fun i hi => by rw [SignedSubset.neg_insertNeg]; exact Finset.mem_insert_of_mem hi⟩
      · simp only [↓reduceIte]
        exact ⟨fun i hi => by rw [SignedSubset.pos_insertPos]; exact Finset.mem_insert_of_mem hi,
          fun i hi => by
            rw [SignedSubset.neg_insertPos]; exact Finset.mem_erase.2
              ⟨fun h => he_not (h ▸ SignedSubset.mem_support.2 (Or.inr hi)), hi⟩⟩
    have hprev_le : prev ≤ O := le_trans hprev_le_top' htop_le
    have htop'_supp : top'.support = insert e prev.support := by
      rw [htop']
      cases s <;> ext k <;>
        simp [SignedSubset.mem_support, SignedSubset.pos_insertPos, SignedSubset.neg_insertPos,
          SignedSubset.pos_insertNeg, SignedSubset.neg_insertNeg] <;> tauto
    have hval_eq : (if s then valPrev + x e else valPrev - x e) = evalSigned x top' := by
      rw [htop', hrest.mem_tight.2]
      cases s
      · simp [evalSigned_insertNeg_of_notMem x he_not]
      · simp [evalSigned_insertPos_of_notMem x he_not]
    have hpeel_e :
        (peelRevChainM f x (O.erase e) top'
          (if s then valPrev + x e else valPrev - x e) rest).ret.1 =
          if e ∈ O.pos then depPos f x e else depNeg f x e := by
      have hpeel_eq :
          (peelRevChainM f x (O.erase e) top'
            (if s then valPrev + x e else valPrev - x e) rest).ret.1 =
          (peelRevChainM f x prev top'
            (if s then valPrev + x e else valPrev - x e) rest).ret.1 := by
        refine peelRevChainM_congr_guard hrest (fun a ha => ?_) _ _
        have ha_ne_e : a ≠ e := fun h => he_not (h ▸ ha)
        have ha_in_Oe : a ∈ (O.erase e).support := by
          rw [support_erase_eq', Finset.mem_erase]
          exact ⟨ha_ne_e, hO.support_eq.symm ▸ Finset.mem_univ a⟩
        exact ⟨fun _ => ha, fun _ => ha_in_Oe⟩
      rw [hpeel_eq]
      cases hs : s
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hval_eq ⊢
        have he_neg_top' : e ∈ top'.neg := by
          rw [htop', hs]; simp [SignedSubset.neg_insertNeg]
        have he_neg_O : e ∈ O.neg := htop_le.2 he_neg_top'
        have he_not_pos : e ∉ O.pos := Finset.disjoint_right.1 O.disjoint he_neg_O
        simp only [he_not_pos, ↓reduceIte]
        have hsat : e ∈ satNeg f x :=
          (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨top', htight', he_neg_top'⟩
        have ⟨hDt, heD, hmin⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx hsat
        have hD_le_top' : depNeg f x e ≤ top' := hmin top' htight' he_neg_top'
        refine peelRevChainM_eq_target hf hx hrest.mem_tight.1 hprev_le hprev_le hDt
          (le_trans hD_le_top' htop_le) ?_ hrest hprev_le htight' hval_eq hD_le_top' htop_le ?_
        · intro A hAt hAO hprot
          have heA_supp : e ∈ A.support :=
            hprot e he_not (SignedSubset.mem_support.2 (Or.inr heD))
          have heA_neg : e ∈ A.neg := by
            rcases SignedSubset.mem_support.1 heA_supp with hp | hn
            · exact absurd (hAO.1 hp) he_not_pos
            · exact hn
          exact hmin A hAt heA_neg
        · intro k hk
          have hkp : k ∉ prev.support := hk.elim id id
          by_cases hke : k = e
          · subst hke
            exact ⟨fun _ => SignedSubset.mem_support.2 (Or.inr heD),
              fun _ => SignedSubset.mem_support.2 (Or.inr he_neg_top')⟩
          · have hk_not_top' : k ∉ top'.support := by
              rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hkp⟩
            have hk_not_D : k ∉ (depNeg f x e).support := fun h =>
              hk_not_top' (SignedSubset.support_mono hD_le_top' h)
            simp [hk_not_top', hk_not_D]
      · simp only [hs, ↓reduceIte] at hval_eq ⊢
        have he_pos_top' : e ∈ top'.pos := by
          rw [htop', hs]; simp [SignedSubset.pos_insertPos]
        have he_pos_O : e ∈ O.pos := htop_le.1 he_pos_top'
        simp only [he_pos_O, ↓reduceIte]
        have hsat : e ∈ satPos f x :=
          (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨top', htight', he_pos_top'⟩
        have ⟨hDt, heD, hmin⟩ := depPos_mem_tightFamily hf.isBisubmodular hx hsat
        have hD_le_top' : depPos f x e ≤ top' := hmin top' htight' he_pos_top'
        refine peelRevChainM_eq_target hf hx hrest.mem_tight.1 hprev_le hprev_le hDt
          (le_trans hD_le_top' htop_le) ?_ hrest hprev_le htight' hval_eq hD_le_top' htop_le ?_
        · intro A hAt hAO hprot
          have heA_supp : e ∈ A.support :=
            hprot e he_not (SignedSubset.mem_support.2 (Or.inl heD))
          have heA_pos : e ∈ A.pos := by
            rcases SignedSubset.mem_support.1 heA_supp with hp | hn
            · exact hp
            · exact absurd (hAO.2 hn) (Finset.disjoint_left.1 O.disjoint he_pos_O)
          exact hmin A hAt heA_pos
        · intro k hk
          have hkp : k ∉ prev.support := hk.elim id id
          by_cases hke : k = e
          · subst hke
            exact ⟨fun _ => SignedSubset.mem_support.2 (Or.inl heD),
              fun _ => SignedSubset.mem_support.2 (Or.inl he_pos_top')⟩
          · have hk_not_top' : k ∉ top'.support := by
              rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hkp⟩
            have hk_not_D : k ∉ (depPos f x e).support := fun h =>
              hk_not_top' (SignedSubset.support_mono hD_le_top' h)
            simp [hk_not_top', hk_not_D]
    intro k
    simp only [computeChainDepsAuxM, TimeM.ret_bind]
    have hacc' : ∀ j ∉ prev.support,
        Function.update acc e
          (peelRevChainM f x (O.erase e) top'
            (if s then valPrev + x e else valPrev - x e) rest).ret.1 j =
          if j ∈ O.pos then depPos f x j else depNeg f x j := by
      intro j hj
      by_cases hje : j = e
      · subst hje; simp only [Function.update_self]; exact hpeel_e
      · rw [Function.update_of_ne hje]
        exact hacc j (by rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hje, hj⟩)
    rw [← htop']
    exact ih (Function.update acc e _) hprev_le hacc' k

/-- Compute opposite-sign saturation and dependence sets for each `i ∈ L` via the Ando–Fujishige
orthant-flip theorem and reverse-chain peeling (`≤ (6 * n + 3) * L.length` ticks). -/
noncomputable def computeOppDepsAuxM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (O : SignedSubset (Fin n)) (revChain : List (Fin n × Bool × SignedSubset (Fin n) × ℝ))
    (chainDep : Fin n → SignedSubset (Fin n))
    (satOpp : Fin n → Bool) (oppDep : Fin n → SignedSubset (Fin n)) :
    List (Fin n) → TimeM ℕ ((Fin n → Bool) × (Fin n → SignedSubset (Fin n)))
  | [] => pure (satOpp, oppDep)
  | i :: rest => do
    TimeM.tick (2 * n + 1)
    let U := orthantUpset chainDep i
    let Oflip := flipSubset O U
    let vflip := evalSigned x Oflip
    let ok ← isTightQueryM f Oflip vflip
    if ok then
      let guard := restrictOutside O U
      let res ← peelRevChainM f x guard Oflip vflip revChain
      computeOppDepsAuxM f x O revChain chainDep
        (Function.update satOpp i true) (Function.update oppDep i res.1) rest
    else
      computeOppDepsAuxM f x O revChain chainDep
        (Function.update satOpp i false) oppDep rest

theorem computeOppDepsAuxM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (O : SignedSubset (Fin n)) (revChain : List (Fin n × Bool × SignedSubset (Fin n) × ℝ))
    (chainDep : Fin n → SignedSubset (Fin n))
    (satOpp : Fin n → Bool) (oppDep : Fin n → SignedSubset (Fin n))
    (L : List (Fin n)) :
    (computeOppDepsAuxM f x O revChain chainDep satOpp oppDep L).time ≤
      L.length * (2 * n + 3 + 4 * revChain.length) := by
  induction L generalizing satOpp oppDep with
  | nil => simp [computeOppDepsAuxM, TimeM.time_pure]
  | cons i rest ih =>
    simp only [computeOppDepsAuxM, TimeM.time_bind, TimeM.time_tick, isTightQueryM_time,
      List.length_cons]
    split_ifs
    · simp only [TimeM.time_bind]
      have h1 := peelRevChainM_time_le f x (restrictOutside O (orthantUpset chainDep i))
        (flipSubset O (orthantUpset chainDep i))
        (evalSigned x (flipSubset O (orthantUpset chainDep i))) revChain
      have h2 := ih (Function.update satOpp i true)
        (Function.update oppDep i (peelRevChainM f x (restrictOutside O (orthantUpset chainDep i))
          (flipSubset O (orthantUpset chainDep i))
          (evalSigned x (flipSubset O (orthantUpset chainDep i))) revChain).ret.1)
      nlinarith
    · have h2 := ih (Function.update satOpp i false) oppDep
      nlinarith

/-- Complete `O(n^2)` vertex-data procedure computing `(O, satPos, satNeg, depPos, depNeg)` for
any extreme point `x ∈ P_*(f)`. -/
noncomputable def computeVertexDataM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    TimeM ℕ (VertexOracleData n) := do
  let chainRes ← buildTightChainM f x
  let O := chainRes.1
  let revChain := chainRes.2.2
  let chainDep ← computeChainDepsAuxM f x O (fun _ => ∅) revChain
  let oppRes ← computeOppDepsAuxM f x O revChain chainDep (fun _ => false) (fun _ => ∅)
    (List.finRange n)
  let satOpp := oppRes.1
  let oppDep := oppRes.2
  pure
    { orthant := O
      satPosB := fun i => if i ∈ O.pos then true else satOpp i
      satNegB := fun i => if i ∈ O.pos then satOpp i else true
      depPosTbl := fun i => if i ∈ O.pos then chainDep i else oppDep i
      depNegTbl := fun i => if i ∈ O.pos then oppDep i else chainDep i }

theorem computeVertexDataM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (computeVertexDataM f x).time ≤ 15 * n ^ 2 + 4 * n := by
  simp only [computeVertexDataM, TimeM.time_bind, TimeM.time_pure]
  have h1 := buildTightChainM_time_le f x
  have hlen := buildTightChainM_length_le f x
  have h2 := computeChainDepsAuxM_time_le f x (buildTightChainM f x).ret.1 (fun _ => ∅)
    (buildTightChainM f x).ret.2.2
  have h3 := computeOppDepsAuxM_time_le f x (buildTightChainM f x).ret.1
    (buildTightChainM f x).ret.2.2
    (computeChainDepsAuxM f x (buildTightChainM f x).ret.1 (fun _ => ∅)
      (buildTightChainM f x).ret.2.2).ret
    (fun _ => false) (fun _ => ∅) (List.finRange n)
  rw [List.length_finRange] at h3
  have hsq : ((buildTightChainM f x).ret.2.2).length ^ 2 ≤ n ^ 2 :=
    Nat.pow_le_pow_left hlen 2
  nlinarith

theorem computeVertexDataM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (computeVertexDataM f x).ret.IsValid f x ∧
      (computeVertexDataM f x).time ≤ 15 * n ^ 2 + 4 * n := by
  refine ⟨?_, computeVertexDataM_time_le f x⟩
  have ⟨hO, hchain, _, _⟩ := buildTightChainM_spec hf hx
  set O := (buildTightChainM f x).ret.1
  set revChain := (buildTightChainM f x).ret.2.2
  have hOtight : O ∈ tightFamily f x := hchain.mem_tight.1
  have hchainDep : ∀ k : Fin n,
      (computeChainDepsAuxM f x O (fun _ => ∅) revChain).ret k =
        if k ∈ O.pos then depPos f x k else depNeg f x k :=
    computeChainDepsAuxM_spec hf hx.1 hO (fun _ => ∅) hchain le_rfl
      (fun k hk => absurd (hO.support_eq.symm ▸ Finset.mem_univ k) hk)
  set chainDep := (computeChainDepsAuxM f x O (fun _ => ∅) revChain).ret
  -- Prove correctness of `computeOppDepsAuxM` on any list `L`.
  have hopp_aux : ∀ L : List (Fin n), ∀ satOpp oppDep,
      (∀ i ∉ L,
        (i ∈ O.pos → (satOpp i = true ↔ i ∈ satNeg f x) ∧
          (i ∈ satNeg f x → oppDep i = depNeg f x i)) ∧
        (i ∈ O.neg → (satOpp i = true ↔ i ∈ satPos f x) ∧
          (i ∈ satPos f x → oppDep i = depPos f x i))) →
      ∀ i : Fin n,
        (i ∈ O.pos →
          ((computeOppDepsAuxM f x O revChain chainDep satOpp oppDep L).ret.1 i = true ↔
            i ∈ satNeg f x) ∧
          (i ∈ satNeg f x →
            (computeOppDepsAuxM f x O revChain chainDep satOpp oppDep L).ret.2 i =
              depNeg f x i)) ∧
        (i ∈ O.neg →
          ((computeOppDepsAuxM f x O revChain chainDep satOpp oppDep L).ret.1 i = true ↔
            i ∈ satPos f x) ∧
          (i ∈ satPos f x →
            (computeOppDepsAuxM f x O revChain chainDep satOpp oppDep L).ret.2 i =
              depPos f x i)) := by
    intro L
    induction L with
    | nil =>
      intro satOpp oppDep hinv i
      simpa [computeOppDepsAuxM, TimeM.ret_pure] using hinv i (List.not_mem_nil)
    | cons j rest ih =>
      intro satOpp oppDep hinv i
      simp only [computeOppDepsAuxM, TimeM.ret_bind]
      set U := orthantUpset chainDep j
      set Oflip := flipSubset O U
      have hflip_spec := orthantFlip_spec hf hx.1 hO hOtight chainDep hchainDep j
      have hOflip_orth : IsOrthant Oflip := isOrthant_flipSubset hO U
      by_cases hok : (isTightQueryM f Oflip (evalSigned x Oflip)).ret = true
      · simp only [hok, ↓reduceIte]
        have hOflip_tight : Oflip ∈ tightFamily f x :=
          mem_tightFamily_iff.2 ((isTightQueryM_ret f Oflip _).1 hok)
        refine ih _ _ (fun k hk => ?_) i
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self, true_iff]
          constructor
          · intro hkp
            have hsat : k ∈ satNeg f x := (hflip_spec.2.1 hkp).1.2 hOflip_tight
            refine ⟨hsat, fun _ => ?_⟩
            have ⟨hD, hkD, hmin⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hsat
            have ⟨hD_le, hU_sub⟩ := (hflip_spec.2.1 hkp).2 hsat
            refine peelRevChainM_eq_target hf hx.1 hflip_spec.1 (restrictOutside_le O U)
              (restrictOutside_le_flipSubset O U) hD hD_le ?_ hchain le_rfl hOflip_tight rfl
              hD_le le_rfl ?_
            · intro A hAt hAO hprot
              have hkU : k ∈ U := by
                simp only [U, orthantUpset, Finset.mem_filter, Finset.mem_univ, true_and,
                  hchainDep k, hkp, ↓reduceIte]
                have hsk := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩
                exact SignedSubset.mem_support.2
                  (Or.inl (depPos_mem_tightFamily hf.isBisubmodular hx.1 hsk).2.1)
              have hk_not_g : k ∉ (restrictOutside O U).support := by
                simp [SignedSubset.mem_support, restrictOutside, hkU]
              have hkA_supp := hprot k hk_not_g (SignedSubset.mem_support.2 (Or.inr hkD))
              have hk_neg_Oflip : k ∈ Oflip.neg := by simp [Oflip, flipSubset, hkp, hkU]
              have hkA_neg : k ∈ A.neg := by
                rcases SignedSubset.mem_support.1 hkA_supp with hp | hn
                · exact absurd (hAO.1 hp) (Finset.disjoint_right.1 Oflip.disjoint hk_neg_Oflip)
                · exact hn
              exact hmin A hAt hkA_neg
            · intro r hr
              have hr_in_O : r ∈ O.support := hO.support_eq.symm ▸ Finset.mem_univ r
              have hr_not_g : r ∉ (restrictOutside O U).support :=
                hr.resolve_left (not_not.2 hr_in_O)
              have hrU : r ∈ U := by
                by_contra hnu
                apply hr_not_g
                rcases isOrthant_iff.1 hO r with hp | hn
                · exact SignedSubset.mem_support.2 (Or.inl (Finset.mem_sdiff.2 ⟨hp, hnu⟩))
                · exact SignedSubset.mem_support.2 (Or.inr (Finset.mem_sdiff.2 ⟨hn, hnu⟩))
              exact ⟨fun _ => hU_sub r hrU,
                fun _ => hOflip_orth.support_eq.symm ▸ Finset.mem_univ r⟩
          · intro hkn
            have hsat : k ∈ satPos f x := (hflip_spec.2.2 hkn).1.2 hOflip_tight
            refine ⟨hsat, fun _ => ?_⟩
            have ⟨hD, hkD, hmin⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hsat
            have ⟨hD_le, hU_sub⟩ := (hflip_spec.2.2 hkn).2 hsat
            refine peelRevChainM_eq_target hf hx.1 hflip_spec.1 (restrictOutside_le O U)
              (restrictOutside_le_flipSubset O U) hD hD_le ?_ hchain le_rfl hOflip_tight rfl
              hD_le le_rfl ?_
            · intro A hAt hAO hprot
              have hkU : k ∈ U := by
                have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
                simp only [U, orthantUpset, Finset.mem_filter, Finset.mem_univ, true_and,
                  hchainDep k, hnp, ↓reduceIte]
                have hsk := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩
                exact SignedSubset.mem_support.2
                  (Or.inr (depNeg_mem_tightFamily hf.isBisubmodular hx.1 hsk).2.1)
              have hk_not_g : k ∉ (restrictOutside O U).support := by
                simp [SignedSubset.mem_support, restrictOutside, hkU]
              have hkA_supp := hprot k hk_not_g (SignedSubset.mem_support.2 (Or.inl hkD))
              have hk_pos_Oflip : k ∈ Oflip.pos := by simp [Oflip, flipSubset, hkn, hkU]
              have hkA_pos : k ∈ A.pos := by
                rcases SignedSubset.mem_support.1 hkA_supp with hp | hn
                · exact hp
                · exact absurd (hAO.2 hn) (Finset.disjoint_left.1 Oflip.disjoint hk_pos_Oflip)
              exact hmin A hAt hkA_pos
            · intro r hr
              have hr_in_O : r ∈ O.support := hO.support_eq.symm ▸ Finset.mem_univ r
              have hr_not_g : r ∉ (restrictOutside O U).support :=
                hr.resolve_left (not_not.2 hr_in_O)
              have hrU : r ∈ U := by
                by_contra hnu
                apply hr_not_g
                rcases isOrthant_iff.1 hO r with hp | hn
                · exact SignedSubset.mem_support.2 (Or.inl (Finset.mem_sdiff.2 ⟨hp, hnu⟩))
                · exact SignedSubset.mem_support.2 (Or.inr (Finset.mem_sdiff.2 ⟨hn, hnu⟩))
              exact ⟨fun _ => hU_sub r hrU,
                fun _ => hOflip_orth.support_eq.symm ▸ Finset.mem_univ r⟩
        · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
          exact hinv k (by simp [hkj, hk])
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        have hOflip_not : Oflip ∉ tightFamily f x := fun h =>
          hok ((isTightQueryM_ret f Oflip _).2 (mem_tightFamily_iff.1 h))
        refine ih _ _ (fun k hk => ?_) i
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self, Bool.false_eq_true, false_iff]
          constructor
          · intro hkp
            have hnsat : k ∉ satNeg f x := fun hs => hOflip_not ((hflip_spec.2.1 hkp).1.1 hs)
            exact ⟨hnsat, fun hs => absurd hs hnsat⟩
          · intro hkn
            have hnsat : k ∉ satPos f x := fun hs => hOflip_not ((hflip_spec.2.2 hkn).1.1 hs)
            exact ⟨hnsat, fun hs => absurd hs hnsat⟩
        · rw [Function.update_of_ne hkj]
          exact hinv k (by simp [hkj, hk])
  have hopp := hopp_aux (List.finRange n) (fun _ => false) (fun _ => ∅)
    (fun i hi => absurd (List.mem_finRange i) hi)
  simp only [computeVertexDataM, TimeM.ret_bind, TimeM.ret_pure, VertexOracleData.IsValid]
  change IsOrthant O ∧ O ∈ tightFamily f x ∧
    (∀ i, (if i ∈ O.pos then true else (computeOppDepsAuxM f x O revChain chainDep
      (fun _ => false) (fun _ => ∅) (List.finRange n)).ret.1 i) = true ↔ i ∈ satPos f x) ∧
    (∀ i, (if i ∈ O.pos then (computeOppDepsAuxM f x O revChain chainDep
      (fun _ => false) (fun _ => ∅) (List.finRange n)).ret.1 i else true) = true ↔
      i ∈ satNeg f x) ∧
    (∀ i, i ∈ satPos f x → (if i ∈ O.pos then chainDep i else (computeOppDepsAuxM f x O revChain
      chainDep (fun _ => false) (fun _ => ∅) (List.finRange n)).ret.2 i) = depPos f x i) ∧
    (∀ i, i ∈ satNeg f x → (if i ∈ O.pos then (computeOppDepsAuxM f x O revChain chainDep
      (fun _ => false) (fun _ => ∅) (List.finRange n)).ret.2 i else chainDep i) = depNeg f x i)
  refine ⟨hO, hOtight, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hip : i ∈ O.pos
    · simp only [hip, ↓reduceIte, true_iff]
      exact (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hip⟩
    · simp only [hip, ↓reduceIte]
      have hin : i ∈ O.neg := (isOrthant_iff.1 hO i).resolve_left hip
      exact (hopp i).2 hin |>.1
  · intro i
    by_cases hip : i ∈ O.pos
    · simp only [hip, ↓reduceIte]
      exact (hopp i).1 hip |>.1
    · simp only [hip, ↓reduceIte, true_iff]
      have hin : i ∈ O.neg := (isOrthant_iff.1 hO i).resolve_left hip
      exact (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hin⟩
  · intro i hsat
    by_cases hip : i ∈ O.pos
    · simp only [hip, ↓reduceIte]
      have h := hchainDep i; simp only [hip, ↓reduceIte] at h; exact h
    · simp only [hip, ↓reduceIte]
      have hin : i ∈ O.neg := (isOrthant_iff.1 hO i).resolve_left hip
      exact (hopp i).2 hin |>.2 hsat
  · intro i hsat
    by_cases hip : i ∈ O.pos
    · simp only [hip, ↓reduceIte]
      exact (hopp i).1 hip |>.2 hsat
    · simp only [hip, ↓reduceIte]
      have h := hchainDep i; simp only [hip, ↓reduceIte] at h; exact h


lemma mem_flipSubset_pos (O : SignedSubset (Fin n)) (U : Finset (Fin n)) (k : Fin n) :
    k ∈ (flipSubset O U).pos ↔ (k ∈ O.pos ∧ k ∉ U) ∨ (k ∈ O.neg ∧ k ∈ U) := by
  simp [flipSubset]

lemma mem_flipSubset_neg (O : SignedSubset (Fin n)) (U : Finset (Fin n)) (k : Fin n) :
    k ∈ (flipSubset O U).neg ↔ (k ∈ O.neg ∧ k ∉ U) ∨ (k ∈ O.pos ∧ k ∈ U) := by
  simp [flipSubset]

lemma mem_orthantUpset (chainDep : Fin n → SignedSubset (Fin n)) (i k : Fin n) :
    k ∈ orthantUpset chainDep i ↔ i ∈ (chainDep k).support := by
  simp [orthantUpset]

end OracleData

end Papers.arxiv_2405_01039
