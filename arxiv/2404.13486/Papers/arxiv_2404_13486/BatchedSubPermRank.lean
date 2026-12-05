module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.BatchedSubPermScan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Batched Block-Diagonal Rank Alignment for Sub-Permutation Extension

This module defines the global encodings `blockSubPermCol`, `blockRowEmb`, `blockColEmb` for
block-diagonal sub-permutations on a `BlockPartition n`, and proves the pure rank-alignment lemmas
linking segmented 0/1 prefix sums (`segExclRank`, `segTotal`) to `extendLeftBlockDiag` and
`extendRightBlockDiag` (used by `BatchedSubPermLeft.lean` and `BatchedSubPermRight.lean`).

## Main definitions

- `blockSubPermCol`, `blockRowEmb`, `blockColEmb`: global index encodings of per-block
  sub-permutations and their row/column compaction embeddings.

## Main results

- `segRank_leftExt_occ`, `segRank_leftExt_free`: exact characterization of `extendLeftBlockDiag`
  and `blockRowEmb` via segmented row-occupancy and free-column prefix sums.
- `segRank_rightExt_occ`, `segRank_rightExt_free`: exact characterization of `extendRightBlockDiag`
  and `blockColEmb` via segmented column-occupancy and free-row prefix sums.
-/

public section

namespace Papers.arxiv_2404_13486

section WVec6Getters

/-- Coordinate `0` of `wvec6` via `getD`. -/
theorem wvec6_getD_0 {w : ℕ} (a b c d e f z : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList.getD 0 z = a := by rw [wvec6_toList]; rfl

/-- Coordinate `1` of `wvec6` via `getD`. -/
theorem wvec6_getD_1 {w : ℕ} (a b c d e f z : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList.getD 1 z = b := by rw [wvec6_toList]; rfl

/-- Coordinate `2` of `wvec6` via `getD`. -/
theorem wvec6_getD_2 {w : ℕ} (a b c d e f z : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList.getD 2 z = c := by rw [wvec6_toList]; rfl

/-- Coordinate `3` of `wvec6` via `getD`. -/
theorem wvec6_getD_3 {w : ℕ} (a b c d e f z : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList.getD 3 z = d := by rw [wvec6_toList]; rfl

/-- Coordinate `4` of `wvec6` via `getD`. -/
theorem wvec6_getD_4 {w : ℕ} (a b c d e f z : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList.getD 4 z = e := by rw [wvec6_toList]; rfl

/-- Coordinate `5` of `wvec6` via `getD`. -/
theorem wvec6_getD_5 {w : ℕ} (a b c d e f z : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList.getD 5 z = f := by rw [wvec6_toList]; rfl

end WVec6Getters

section BlockEncodingsAndRankAlignment

/-- Global column index encoding of a family of per-block sub-permutations `A` on `P`: returns
`(P.globalIdx t c).val < n` when `A t r = some c` and `n` when `A t r = none`. -/
noncomputable def blockSubPermCol {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (x : Fin n) : ℕ :=
  Option.elim (A (P.blockOf x) (P.localIdx x)) n fun c ↦ (P.globalIdx (P.blockOf x) c).val

/-- `blockSubPermCol P A x ≤ n` for all `x : Fin n`. -/
theorem blockSubPermCol_le {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (x : Fin n) :
    blockSubPermCol P A x ≤ n := by
  unfold blockSubPermCol
  cases A (P.blockOf x) (P.localIdx x) with
  | none => exact le_rfl
  | some c => exact le_of_lt (P.globalIdx (P.blockOf x) c).isLt

/-- Evaluation of `blockSubPermCol P A` at `P.globalIdx t r`. -/
theorem blockSubPermCol_globalIdx {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (t : Fin P.sizes.length) (r : Fin P.sizes[t.val]) :
    blockSubPermCol P A (P.globalIdx t r) =
      Option.elim (A t r) n fun c ↦ (P.globalIdx t c).val := by
  unfold blockSubPermCol
  have hblk : P.blockOf (P.globalIdx t r) = t := P.blockOf_globalIdx t r
  have hloc : P.globalIdx (P.blockOf (P.globalIdx t r)) (P.localIdx (P.globalIdx t r)) =
      P.globalIdx t r := (P.blockOf_spec _).2.2
  have hinj := P.globalIdx_inj hloc
  have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (r' : Fin P.sizes[t'.val]),
      r'.val = r.val →
      Option.elim (A t' r') n (fun c ↦ (P.globalIdx t' c).val) =
        Option.elim (A t r) n (fun c ↦ (P.globalIdx t c).val) := by
    intro t' ht r' hr'; subst ht; rw [Fin.ext hr']
  exact hcast _ hblk _ hinj.2

/-- Injectivity of `blockSubPermCol P A` on occupied global slots. -/
theorem blockSubPermCol_inj {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    {x₁ x₂ : Fin n} (h1 : blockSubPermCol P A x₁ < n)
    (heq : blockSubPermCol P A x₁ = blockSubPermCol P A x₂) : x₁ = x₂ := by
  have hx₁ := (P.blockOf_spec x₁).2.2
  have hx₂ := (P.blockOf_spec x₂).2.2
  rw [← hx₁] at h1 heq ⊢
  rw [← hx₂] at heq ⊢
  rw [blockSubPermCol_globalIdx] at h1 heq
  rw [blockSubPermCol_globalIdx] at heq
  cases hA1 : A (P.blockOf x₁) (P.localIdx x₁) with
  | none => rw [hA1, Option.elim_none] at h1; omega
  | some c₁ =>
    rw [hA1, Option.elim_some] at heq
    cases hA2 : A (P.blockOf x₂) (P.localIdx x₂) with
    | none =>
      rw [hA2, Option.elim_none] at heq
      have := (P.globalIdx (P.blockOf x₁) c₁).isLt; omega
    | some c₂ =>
      rw [hA2, Option.elim_some] at heq
      have hg : P.globalIdx (P.blockOf x₁) c₁ = P.globalIdx (P.blockOf x₂) c₂ := Fin.ext heq
      have hinj := P.globalIdx_inj hg
      have ht : P.blockOf x₁ = P.blockOf x₂ := hinj.1
      have hsame : ∀ (t₁ t₂ : Fin P.sizes.length) (ht : t₁ = t₂)
          (r₁ : Fin P.sizes[t₁.val]) (r₂ : Fin P.sizes[t₂.val])
          (c₁ : Fin P.sizes[t₁.val]) (c₂ : Fin P.sizes[t₂.val]),
          c₁.val = c₂.val → A t₁ r₁ = some c₁ → A t₂ r₂ = some c₂ →
          P.globalIdx t₁ r₁ = P.globalIdx t₂ r₂ := by
        intro t₁ t₂ ht r₁ r₂ c₁ c₂ hc h1' h2'; subst ht
        have hc' : c₁ = c₂ := Fin.ext hc; clear hc; subst hc'
        rw [(A t₁).inj h1' h2']
      exact hsame _ _ ht _ _ c₁ c₂ hinj.2 hA1 hA2

/-- Global shifted-row embedding `blockRowEmb P A x'`: equals `(P.globalIdx t r).val < n` when
`x' = P.globalIdx t ⟨s_t - kA_t + i, _⟩` corresponds to `r = compactLeftEmb (A t) i`, and `n` on
the top `s_t - kA_t` padding rows of block `t`. -/
noncomputable def blockRowEmb {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (x' : Fin n) : ℕ :=
  let t := P.blockOf x'
  let r' := P.localIdx x'
  let s := P.sizes[t.val]
  let kA := (subPermNonzeros (A t)).length
  if h : s - kA ≤ r'.val then
    have hkA : kA ≤ s := le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
    have hr'_lt : r'.val < s := r'.isLt
    (P.globalIdx t (compactLeftEmb (A t) ⟨r'.val - (s - kA), by omega⟩)).val
  else n

/-- Evaluation of `blockRowEmb P A` at `P.globalIdx t r'`. -/
theorem blockRowEmb_globalIdx {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (t : Fin P.sizes.length) (r' : Fin P.sizes[t.val]) :
    blockRowEmb P A (P.globalIdx t r') =
      let s := P.sizes[t.val]
      let kA := (subPermNonzeros (A t)).length
      if h : s - kA ≤ r'.val then
        have hkA : kA ≤ s := le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
        (P.globalIdx t (compactLeftEmb (A t) ⟨r'.val - (s - kA), by have := r'.isLt; omega⟩)).val
      else n := by
  unfold blockRowEmb
  have hblk : P.blockOf (P.globalIdx t r') = t := P.blockOf_globalIdx t r'
  have hinj := P.globalIdx_inj (P.blockOf_spec (P.globalIdx t r')).2.2
  have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (u : Fin P.sizes[t'.val]),
      u.val = r'.val →
      (if h : P.sizes[t'.val] - (subPermNonzeros (A t')).length ≤ u.val then
        have hkA : (subPermNonzeros (A t')).length ≤ P.sizes[t'.val] :=
          le_trans (subPermNonzeros_spec (A t')).2.2.2 (min_le_left ..)
        (P.globalIdx t' (compactLeftEmb (A t')
          ⟨u.val - (P.sizes[t'.val] - (subPermNonzeros (A t')).length),
            by have := u.isLt; omega⟩)).val
      else n) =
      (if h : P.sizes[t.val] - (subPermNonzeros (A t)).length ≤ r'.val then
        have hkA : (subPermNonzeros (A t)).length ≤ P.sizes[t.val] :=
          le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
        (P.globalIdx t (compactLeftEmb (A t)
          ⟨r'.val - (P.sizes[t.val] - (subPermNonzeros (A t)).length),
            by have := r'.isLt; omega⟩)).val
      else n) := by
    intro t' ht u hu; subst ht; rw [Fin.ext hu]
  exact hcast _ hblk _ hinj.2

/-- Global compacted-column embedding `blockColEmb P B y'`: equals `(P.globalIdx t c).val < n` when
`y' = P.globalIdx t ⟨j, _⟩` (`j < kB_t`) corresponds to `c = compactRightEmb (B t) j`, and `n` on
the right `s_t - kB_t` padding columns of block `t`. -/
noncomputable def blockColEmb {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (y' : Fin n) : ℕ :=
  let t := P.blockOf y'
  let c' := P.localIdx y'
  let kB := (subPermNonzerosCol (B t)).length
  if h : c'.val < kB then
    (P.globalIdx t (compactRightEmb (B t) ⟨c'.val, h⟩)).val
  else n

/-- Evaluation of `blockColEmb P B` at `P.globalIdx t c'`. -/
theorem blockColEmb_globalIdx {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (t : Fin P.sizes.length) (c' : Fin P.sizes[t.val]) :
    blockColEmb P B (P.globalIdx t c') =
      let kB := (subPermNonzerosCol (B t)).length
      if h : c'.val < kB then
        (P.globalIdx t (compactRightEmb (B t) ⟨c'.val, h⟩)).val
      else n := by
  unfold blockColEmb
  have hblk : P.blockOf (P.globalIdx t c') = t := P.blockOf_globalIdx t c'
  have hinj := P.globalIdx_inj (P.blockOf_spec (P.globalIdx t c')).2.2
  have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (u : Fin P.sizes[t'.val]),
      u.val = c'.val →
      (if h : u.val < (subPermNonzerosCol (B t')).length then
        (P.globalIdx t' (compactRightEmb (B t') ⟨u.val, h⟩)).val
      else n) =
      (if h : c'.val < (subPermNonzerosCol (B t)).length then
        (P.globalIdx t (compactRightEmb (B t) ⟨c'.val, h⟩)).val
      else n) := by
    intro t' ht u hu; subst ht; rw [Fin.ext hu]
  exact hcast _ hblk _ hinj.2

/-- Exact alignment of segmented row-occupancy ranks with `extendLeftBlockDiag P A` and
`blockRowEmb P A` on occupied rows of `A`. -/
theorem segRank_leftExt_occ {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let rowOccA : Fin n → ℕ := fun x ↦ if blockSubPermCol P A x < n then 1 else 0
    (∀ t : Fin P.sizes.length, segTotal P rowOccA t = (subPermNonzeros (A t)).length) ∧
    (∀ (t : Fin P.sizes.length) (r c : Fin P.sizes[t.val]), A t r = some c →
      let x := P.globalIdx t r
      let kA := (subPermNonzeros (A t)).length
      let rk := segExclRank P rowOccA x
      rk < kA ∧
      (P.sizes[t.val]'t.isLt - kA) + rk < P.sizes[t.val]'t.isLt ∧
      ∀ hlt : (P.sizes[t.val]'t.isLt - kA) + rk < P.sizes[t.val]'t.isLt,
        let r' : Fin (P.sizes[t.val]'t.isLt) := ⟨(P.sizes[t.val]'t.isLt - kA) + rk, hlt⟩
        extendLeftBlockDiag P A (P.globalIdx t r') = P.globalIdx t c ∧
        blockRowEmb P A (P.globalIdx t r') = x.val) := by
  intro rowOccA
  have hbit_eq : ∀ (t : Fin P.sizes.length) (r : Fin P.sizes[t.val]),
      rowOccA (P.globalIdx t r) = if (A t r).isSome then 1 else 0 := fun t r ↦ by
    dsimp only [rowOccA]; rw [blockSubPermCol_globalIdx]
    cases h : A t r with
    | none => simp
    | some c => simp [(P.globalIdx t c).isLt]
  have htot : ∀ t : Fin P.sizes.length, segTotal P rowOccA t = (subPermNonzeros (A t)).length := by
    intro t
    rw [segTotal_eq_sum_finRange]
    simp_rw [hbit_eq t]
    rw [sum_finRange_ite, (compactLeftEmb_rank_eq (A t)).1]
  refine ⟨htot, fun t r c hAr ↦ ?_⟩
  have hspec := compactLeft_spec (A t)
  have hr_range : r ∈ Set.range (compactLeftEmb (A t)) := by
    by_contra hnot; rw [hspec.1 r hnot] at hAr; cases hAr
  rcases hr_range with ⟨i, hi⟩
  have hrk : segExclRank P rowOccA (P.globalIdx t r) = i.val := by
    rw [segExclRank_globalIdx]
    simp_rw [hbit_eq t]
    rw [sum_take_finRange_ite _ r.val (le_of_lt r.isLt), ← hi]
    exact (compactLeftEmb_rank_eq (A t)).2 i
  have hkA_le : (subPermNonzeros (A t)).length ≤ P.sizes[t.val] :=
    le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
  refine ⟨hrk ▸ i.isLt, by omega, fun hlt ↦ ⟨?_, ?_⟩⟩
  · rw [extendLeftBlockDiag_globalIdx]
    congr 1
    let A' := compactLeftSubPerm (A t)
    let hA_tot : ∀ j : Fin (subPermNonzeros (A t)).length, ∃ y, A' j = some y := fun j ↦
      ⟨((subPermNonzeros (A t))[j.val]).2, hspec.2.2 j⟩
    have hext := (extendLeftSubPerm_spec A' hA_tot).2.1 i c
    have hA'i : A' i = some c := (hspec.2.1 i c).mp (hi.symm ▸ hAr)
    have hr'_eq : (⟨(P.sizes[t.val] - (subPermNonzeros (A t)).length) +
        segExclRank P rowOccA (P.globalIdx t r), hlt⟩ : Fin P.sizes[t.val]) =
        ⟨i.val + (P.sizes[t.val] - (subPermNonzeros (A t)).length), by omega⟩ :=
      Fin.ext (by dsimp only [Fin.val_mk]; omega)
    rw [hr'_eq]
    exact hext.mpr hA'i
  · rw [blockRowEmb_globalIdx]
    have hge : P.sizes[t.val] - (subPermNonzeros (A t)).length ≤
        (P.sizes[t.val] - (subPermNonzeros (A t)).length) +
          segExclRank P rowOccA (P.globalIdx t r) := Nat.le_add_right ..
    simp only [hge, ↓reduceDIte]
    have hidx : (⟨(P.sizes[t.val] - (subPermNonzeros (A t)).length) +
        segExclRank P rowOccA (P.globalIdx t r) -
          (P.sizes[t.val] - (subPermNonzeros (A t)).length), by omega⟩ :
        Fin (subPermNonzeros (A t)).length) = i := Fin.ext (by dsimp only [Fin.val_mk]; omega)
    rw [hidx, hi]

/-- Exact alignment of segmented free-column ranks with `extendLeftBlockDiag P A` and
`blockRowEmb P A` on unoccupied columns of `A`. -/
theorem segRank_leftExt_free {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let colFreeA : Fin n → ℕ := fun x ↦
      if ((A (P.blockOf x)).symm (P.localIdx x)).isSome then 0 else 1
    ∀ (t : Fin P.sizes.length) (c : Fin P.sizes[t.val]), (A t).symm c = none →
      let x := P.globalIdx t c
      let kA := (subPermNonzeros (A t)).length
      let rk := segExclRank P colFreeA x
      rk < P.sizes[t.val]'t.isLt - kA ∧
      ∀ hlt : rk < P.sizes[t.val]'t.isLt,
        let r' : Fin (P.sizes[t.val]'t.isLt) := ⟨rk, hlt⟩
        extendLeftBlockDiag P A (P.globalIdx t r') = x ∧
        blockRowEmb P A (P.globalIdx t r') = n := by
  intro colFreeA t c hAc
  have hbit_eq : ∀ (c' : Fin P.sizes[t.val]),
      colFreeA (P.globalIdx t c') = if ¬ ((A t).symm c').isSome then 1 else 0 := fun c' ↦ by
    dsimp only [colFreeA]
    have hblk : P.blockOf (P.globalIdx t c') = t := P.blockOf_globalIdx t c'
    have hinj := P.globalIdx_inj (P.blockOf_spec (P.globalIdx t c')).2.2
    have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (u : Fin P.sizes[t'.val]),
        u.val = c'.val →
        (if ((A t').symm u).isSome then 0 else 1) =
          if ¬ ((A t).symm c').isSome then 1 else 0 := by
      intro t' ht u hu; subst ht; rw [Fin.ext hu]
      cases ((A t').symm c').isSome <;> rfl
    exact hcast _ hblk _ hinj.2
  let A' := compactLeftSubPerm (A t)
  let hA_tot : ∀ j : Fin (subPermNonzeros (A t)).length, ∃ y, A' j = some y := fun j ↦
    ⟨((subPermNonzeros (A t))[j.val]).2, (compactLeft_spec (A t)).2.2 j⟩
  let occ : Finset (Fin P.sizes[t.val]) := Finset.univ.filter fun y ↦ (A'.symm y).isSome
  have hocc_iff : ∀ y : Fin P.sizes[t.val], y ∈ occ ↔ ((A t).symm y).isSome := fun y ↦ by
    simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨i, hi⟩
      have hAi : A' i = some y := A'.eq_some_iff.mp hi
      exact ⟨compactLeftEmb (A t) i,
        (A t).eq_some_iff.mpr (((compactLeft_spec (A t)).2.1 i y).mpr hAi)⟩
    · rintro ⟨r, hr⟩
      have hAr : A t r = some y := (A t).eq_some_iff.mp hr
      have hr_rng : r ∈ Set.range (compactLeftEmb (A t)) := by
        by_contra hnot; rw [(compactLeft_spec (A t)).1 r hnot] at hAr; cases hAr
      rcases hr_rng with ⟨i, rfl⟩
      exact ⟨i, A'.eq_some_iff.mpr (((compactLeft_spec (A t)).2.1 i y).mp hAr)⟩
  have hrk : segExclRank P colFreeA (P.globalIdx t c) = freePrefixRank occ c := by
    rw [segExclRank_globalIdx]
    simp_rw [hbit_eq]
    rw [sum_take_finRange_ite _ c.val (le_of_lt c.isLt), freePrefixRank_eq_card]
    congr 1; ext y; simp [hocc_iff]
  have hc_not : c ∉ occ := by rw [hocc_iff, hAc]; simp
  have hspec := extendLeftSubPerm_spec A' hA_tot
  have hcard_occ : occ.card = (subPermNonzeros (A t)).length := by
    have hEq : occ = Finset.univ.filter fun y ↦ ((A t).symm y).isSome := by
      ext y; simp [hocc_iff]
    rw [hEq, (compactRightEmb_rank_eq (A t)).1]
    have h1 : (subPermNonzerosCol (A t)).length = (subPermNonzeros (A t).symm).length := by
      rw [subPermNonzerosCol_eq_symm]
    rw [h1]
    have hcard1 := (compactLeftEmb_rank_eq (A t)).1
    have hcard2 := (compactLeftEmb_rank_eq (A t).symm).1
    rw [← hcard1, ← hcard2]
    exact Finset.card_bij
      (fun y hy ↦ (A t).symm y |>.get (Finset.mem_filter.mp hy).2)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hget : (A t).symm y = some (((A t).symm y).get hy) := (Option.some_get hy).symm
        have hfw : A t (((A t).symm y).get hy) = some y := (A t).eq_some_iff.mp hget
        simp [hfw])
      (fun y₁ hy₁ y₂ hy₂ hEq' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        have h1' : (A t) (((A t).symm y₁).get hy₁) = some y₁ :=
          (A t).eq_some_iff.mp (Option.some_get hy₁).symm
        have h2' : (A t) (((A t).symm y₂).get hy₂) = some y₂ :=
          (A t).eq_some_iff.mp (Option.some_get hy₂).symm
        rw [hEq'] at h1'
        exact Option.some.inj (h1'.symm.trans h2'))
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨(A t r).get hr, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1' : (A t).symm ((A t r).get hr) = some r :=
            (A t).eq_some_iff.mpr (Option.some_get hr).symm
          simp [h1']
        · have h1' : (A t).symm ((A t r).get hr) = some r :=
            (A t).eq_some_iff.mpr (Option.some_get hr).symm
          exact Option.some.inj ((Option.some_get _).trans h1'))
  have hrk_lt : freePrefixRank occ c < P.sizes[t.val] - (subPermNonzeros (A t)).length := by
    have := (freePrefixRank_spec occ).1 c hc_not
    omega
  refine ⟨hrk ▸ hrk_lt, fun hlt ↦ ⟨?_, ?_⟩⟩
  · rw [extendLeftBlockDiag_globalIdx]
    congr 1
    have hr'_eq : (⟨segExclRank P colFreeA (P.globalIdx t c), hlt⟩ : Fin P.sizes[t.val]) =
        ⟨freePrefixRank occ c, by omega⟩ := Fin.ext hrk
    rw [hr'_eq]
    have hA'c : A'.symm c = none := by
      cases h : A'.symm c with
      | none => rfl
      | some i => exact absurd (by simp [occ, h]) hc_not
    have hsym : (extendLeftSubPerm A' hA_tot).symm c = ⟨freePrefixRank occ c, by omega⟩ :=
      Fin.ext (hspec.2.2 c hA'c)
    rw [← hsym]
    exact (extendLeftSubPerm A' hA_tot).apply_symm_apply c
  · rw [blockRowEmb_globalIdx]
    have hnot : ¬ (P.sizes[t.val] - (subPermNonzeros (A t)).length ≤
        segExclRank P colFreeA (P.globalIdx t c)) := by omega
    simp only [hnot, ↓reduceDIte]

/-- Exact alignment of segmented column-occupancy ranks with `extendRightBlockDiag P B` and
`blockColEmb P B` on occupied columns of `B`. -/
theorem segRank_rightExt_occ {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let colOccB : Fin n → ℕ := fun x ↦
      if ((B (P.blockOf x)).symm (P.localIdx x)).isSome then 1 else 0
    (∀ t : Fin P.sizes.length, segTotal P colOccB t = (subPermNonzerosCol (B t)).length) ∧
    (∀ (t : Fin P.sizes.length) (r c : Fin P.sizes[t.val]), B t r = some c →
      let kB := (subPermNonzerosCol (B t)).length
      let rk := segExclRank P colOccB (P.globalIdx t c)
      rk < kB ∧
      ∀ hlt : rk < P.sizes[t.val]'t.isLt,
        let c' : Fin (P.sizes[t.val]'t.isLt) := ⟨rk, hlt⟩
        extendRightBlockDiag P B (P.globalIdx t r) = P.globalIdx t c' ∧
        blockColEmb P B (P.globalIdx t c') = (P.globalIdx t c).val) := by
  intro colOccB
  have hbit_eq : ∀ (t : Fin P.sizes.length) (c : Fin P.sizes[t.val]),
      colOccB (P.globalIdx t c) = if ((B t).symm c).isSome then 1 else 0 := fun t c ↦ by
    dsimp only [colOccB]
    have hblk : P.blockOf (P.globalIdx t c) = t := P.blockOf_globalIdx t c
    have hinj := P.globalIdx_inj (P.blockOf_spec (P.globalIdx t c)).2.2
    have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (u : Fin P.sizes[t'.val]),
        u.val = c.val →
        (if ((B t').symm u).isSome then 1 else 0) = if ((B t).symm c).isSome then 1 else 0 := by
      intro t' ht u hu; subst ht; rw [Fin.ext hu]
    exact hcast _ hblk _ hinj.2
  have htot : ∀ t : Fin P.sizes.length,
      segTotal P colOccB t = (subPermNonzerosCol (B t)).length := by
    intro t; rw [segTotal_eq_sum_finRange]; simp_rw [hbit_eq t]
    rw [sum_finRange_ite, (compactRightEmb_rank_eq (B t)).1]
  refine ⟨htot, fun t r c hBr ↦ ?_⟩
  have hspec := compactRight_spec (B t)
  have hc_rng : c ∈ Set.range (compactRightEmb (B t)) := by
    by_contra hnot
    have hnone := hspec.1 c hnot
    have hsym := (B t).eq_some_iff.mpr hBr
    rw [hnone] at hsym; cases hsym
  rcases hc_rng with ⟨j, hj⟩
  have hrk : segExclRank P colOccB (P.globalIdx t c) = j.val := by
    rw [segExclRank_globalIdx]
    simp_rw [hbit_eq t]
    rw [sum_take_finRange_ite _ c.val (le_of_lt c.isLt), ← hj]
    exact (compactRightEmb_rank_eq (B t)).2 j
  have hkB_le : (subPermNonzerosCol (B t)).length ≤ P.sizes[t.val] :=
    le_trans (subPermNonzerosCol_spec (B t)).2.2.2 (min_le_left ..)
  refine ⟨hrk ▸ j.isLt, fun hlt ↦ ⟨?_, ?_⟩⟩
  · rw [extendRightBlockDiag_globalIdx]
    congr 1
    let B' := compactRightSubPerm (B t)
    let hB_tot : ∀ i : Fin (subPermNonzerosCol (B t)).length, ∃ y, B' y = some i := fun i ↦
      ⟨((subPermNonzerosCol (B t))[i.val]).2, hspec.2.2 i⟩
    have hext := (extendRightSubPerm_spec B' hB_tot).2.2 r j
    have hB'r : B' r = some j := (hspec.2.1 r j).mp (hj.symm ▸ hBr)
    have hEq := hext.mpr hB'r
    exact hEq.trans (Fin.ext (by dsimp only [Fin.val_mk]; exact hrk.symm))
  · rw [blockColEmb_globalIdx]
    have hlt' : segExclRank P colOccB (P.globalIdx t c) < (subPermNonzerosCol (B t)).length :=
      hrk ▸ j.isLt
    simp only [hlt', ↓reduceDIte]
    have hj_eq : (⟨segExclRank P colOccB (P.globalIdx t c), hlt'⟩ :
        Fin (subPermNonzerosCol (B t)).length) = j := Fin.ext hrk
    rw [hj_eq, hj]

/-- Exact alignment of segmented free-row ranks with `extendRightBlockDiag P B` on unoccupied rows
of `B`. -/
theorem segRank_rightExt_free {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let rowFreeB : Fin n → ℕ := fun x ↦ if blockSubPermCol P B x < n then 0 else 1
    ∀ (t : Fin P.sizes.length) (r : Fin P.sizes[t.val]), B t r = none →
      let kB := (subPermNonzerosCol (B t)).length
      let rk := segExclRank P rowFreeB (P.globalIdx t r)
      kB + rk < P.sizes[t.val]'t.isLt ∧
      (extendRightBlockDiag P B (P.globalIdx t r)).val = P.blockStart t + kB + rk := by
  intro rowFreeB t r hBr
  have hbit_eq : ∀ (r' : Fin P.sizes[t.val]),
      rowFreeB (P.globalIdx t r') = if ¬ (B t r').isSome then 1 else 0 := fun r' ↦ by
    dsimp only [rowFreeB]; rw [blockSubPermCol_globalIdx]
    cases h : B t r' with
    | none => simp
    | some c => simp [(P.globalIdx t c).isLt]
  let B' := compactRightSubPerm (B t)
  let hB_tot : ∀ j : Fin (subPermNonzerosCol (B t)).length, ∃ y, B' y = some j := fun j ↦
    ⟨((subPermNonzerosCol (B t))[j.val]).2, (compactRight_spec (B t)).2.2 j⟩
  let occ : Finset (Fin P.sizes[t.val]) := Finset.univ.filter fun y ↦ (B' y).isSome
  have hocc_iff : ∀ y : Fin P.sizes[t.val], y ∈ occ ↔ (B t y).isSome := fun y ↦ by
    simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨compactRightEmb (B t) j, ((compactRight_spec (B t)).2.1 y j).mpr hj⟩
    · rintro ⟨c, hc⟩
      have hc_rng : c ∈ Set.range (compactRightEmb (B t)) := by
        by_contra hnot
        have hnone := (compactRight_spec (B t)).1 c hnot
        have hsym := (B t).eq_some_iff.mpr hc
        rw [hnone] at hsym; cases hsym
      rcases hc_rng with ⟨j, rfl⟩
      exact ⟨j, ((compactRight_spec (B t)).2.1 y j).mp hc⟩
  have hrk : segExclRank P rowFreeB (P.globalIdx t r) = freePrefixRank occ r := by
    rw [segExclRank_globalIdx]
    simp_rw [hbit_eq]
    rw [sum_take_finRange_ite _ r.val (le_of_lt r.isLt), freePrefixRank_eq_card]
    congr 1; ext y; simp [hocc_iff]
  have hr_not : r ∉ occ := by rw [hocc_iff, hBr]; simp
  have hB'r : B' r = none := by
    cases h : B' r with
    | none => rfl
    | some j =>
      have : r ∈ occ := by simp [occ, h]
      exact absurd this hr_not
  have hspec := extendRightSubPerm_spec B' hB_tot
  have hval := hspec.2.1 r
  rw [hB'r] at hval
  dsimp only [] at hval
  have hocc_rfl : ({r | (B' r).isSome = true} : Finset (Fin P.sizes[t.val])) = occ := rfl
  rw [hocc_rfl] at hval
  have hlt : (subPermNonzerosCol (B t)).length + freePrefixRank occ r < P.sizes[t.val] := by
    rw [← hval]; exact (extendRightSubPerm B' hB_tot r).isLt
  refine ⟨hrk ▸ hlt, ?_⟩
  rw [extendRightBlockDiag_globalIdx, BlockPartition.globalIdx_val, hval, hrk, ← Nat.add_assoc]

end BlockEncodingsAndRankAlignment

end Papers.arxiv_2404_13486
