module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov and U. A. Rozikov,
   "A many-loci system with evolution characterized by uncountable linear operators",
   arXiv:2409.19687 (v1), https://arxiv.org/abs/2409.19687v1. Copyright (c) 2024 B. A. Omirov
   and U. A. Rozikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2409_19687.FiberLinearization

/-!
# Zero-Locus Vanishing (`Z(c)`) and Equivariant Simplex Dimension Reduction

This module formalizes the zero-locus (`Z(c)`) vanishing property and equivariant simplex
dimension reduction from Section 2 (Remark 2, lines 524–533) of B. A. Omirov and U. A. Rozikov,
*A many-loci system with evolution characterized by uncountable linear operators*
(`arXiv:2409.19687v1`).

For any marginal vector `c` in the standard `(m - 1)`-simplex with zero-locus set
`zeroLocus c = {i : Fin m | c i = 0}`, all odd and even coordinates of `x ∈ fiberSimplex c`
and of `manyLociOp A x` vanish identically on `zeroLocus c`. Along any equivalence
`e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}` (with `r = m - (zeroLocus c).card`), restricting
`x` via `restrictFiberVec e` maps `fiberSimplex c` bijectively onto the reduced fiber
`fiberSimplex (c ∘ Subtype.val ∘ e)` in dimension `2 * r`, whose marginal has strictly positive
coordinates everywhere, and intertwines `manyLociOp A` with `manyLociOp (reducedMatrix A e)`.

## Main declarations

* Zero-locus set and coordinate vanishing:
  `zeroLocus`, `zeroLocus_eq_empty_iff_forall_pos`, `card_zeroLocus_lt_of_mem_stdSimplex`,
  `card_compl_zeroLocus`, `apply_oddIdx_eq_zero_of_mem_zeroLocus`,
  `apply_evenIdx_eq_zero_of_mem_zeroLocus`, `manyLociOp_oddIdx_eq_zero_of_mem_zeroLocus`,
  `manyLociOp_evenIdx_eq_zero_of_mem_zeroLocus`.
* Reduced interaction matrix and equivariant fiber bijection:
  `reducedMatrix`, `isSymm_reducedMatrix`, `reducedMatrix_entries_mem_Icc`, `restrictFiberVec`,
  `locusSum_restrictFiberVec`, `pos_comp_equiv_compl_zeroLocus`, `restrictFiberVec_mem_stdSimplex`,
  `restrictFiberVec_mem_fiberSimplex`, `zeroLocus_locusSum_restrictFiberVec_eq_empty`,
  `restrictFiberVec_manyLociOp`, `restrictFiberVec_iterate_manyLociOp`, `restrictFiberVec_injOn`,
  `bijOn_restrictFiberVec_fiberSimplex`.

## Source correspondence

* Section 2, zero set `Z(c)` and simplex reduction remark (lines 524–533):
  `zeroLocus`, `zeroLocus_eq_empty_iff_forall_pos`, `card_compl_zeroLocus`,
  `apply_oddIdx_eq_zero_of_mem_zeroLocus`, `apply_evenIdx_eq_zero_of_mem_zeroLocus`,
  `manyLociOp_oddIdx_eq_zero_of_mem_zeroLocus`, `manyLociOp_evenIdx_eq_zero_of_mem_zeroLocus`,
  `reducedMatrix`, `restrictFiberVec`, `restrictFiberVec_mem_stdSimplex`,
  `restrictFiberVec_manyLociOp`, `restrictFiberVec_iterate_manyLociOp`, `restrictFiberVec_injOn`,
  `bijOn_restrictFiberVec_fiberSimplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19687

open Convexity Matrix Finset

/-! ### 4. Zero-Locus Vanishing (`Z(c)`) and Equivariant Simplex Reduction -/

section ZeroLocusReduction

/-- The zero-locus set `Z(c) = {i : Fin m | c i = 0}` of a marginal vector `c`. -/
noncomputable def zeroLocus {m : ℕ} (c : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter (fun i ↦ c i = 0)

theorem zeroLocus_def {m : ℕ} (c : Fin m → ℝ) :
    zeroLocus c = univ.filter (fun i ↦ c i = 0) := by rfl

@[simp, grind =]
theorem mem_zeroLocus_iff {m : ℕ} {c : Fin m → ℝ} {i : Fin m} :
    i ∈ zeroLocus c ↔ c i = 0 := by
  simp [zeroLocus_def]

/-- For `c` in the standard `(m - 1)`-simplex, `zeroLocus c = ∅` if and only if every coordinate
`c i` is strictly positive. -/
theorem zeroLocus_eq_empty_iff_forall_pos {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    zeroLocus c = ∅ ↔ ∀ i : Fin m, 0 < c i := by
  obtain ⟨hc0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h i ↦ lt_of_le_of_ne (hc0 i) ?_, fun h i hi ↦ (h i).ne' (mem_zeroLocus_iff.mp hi)⟩
  intro hci
  exact h i (mem_zeroLocus_iff.mpr hci.symm)

/-- For `c` in the standard `(m - 1)`-simplex, `(zeroLocus c).card < m` (at least one coordinate of
`c` is nonzero). -/
theorem card_zeroLocus_lt_of_mem_stdSimplex {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    (zeroLocus c).card < m := by
  obtain ⟨-, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  by_contra hge
  have hle : (univ : Finset (Fin m)).card ≤ (zeroLocus c).card := by
    simpa [Fintype.card_fin] using Nat.not_lt.mp hge
  have hall : zeroLocus c = univ := eq_of_subset_of_card_le (subset_univ _) hle
  have hzero : ∑ i : Fin m, c i = 0 :=
    sum_eq_zero fun i hi ↦ mem_zeroLocus_iff.mp (hall.symm ▸ hi)
  linarith

/-- The number of non-vanishing loci `{i : Fin m // i ∉ zeroLocus c}` equals
`m - (zeroLocus c).card`. -/
theorem card_compl_zeroLocus {m : ℕ} (c : Fin m → ℝ) :
    Fintype.card {i : Fin m // i ∉ zeroLocus c} = m - (zeroLocus c).card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- For `x ∈ fiberSimplex c` and `i ∈ zeroLocus c`, the odd coordinate `x (oddIdx i)` vanishes. -/
theorem apply_oddIdx_eq_zero_of_mem_zeroLocus {m : ℕ} {c : Fin m → ℝ}
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) {i : Fin m} (hi : i ∈ zeroLocus c) :
    x (oddIdx i) = 0 := by
  obtain ⟨hxS, hxc⟩ := mem_fiberSimplex_iff.mp hx
  obtain ⟨hx0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hxS
  have hsum : x (oddIdx i) + x (evenIdx i) = 0 := by
    have hci := congrFun hxc i
    rw [locusSum_apply, mem_zeroLocus_iff.mp hi] at hci
    exact hci
  linarith [hx0 (oddIdx i), hx0 (evenIdx i)]

/-- For `x ∈ fiberSimplex c` and `i ∈ zeroLocus c`, the even coordinate `x (evenIdx i)` vanishes. -/
theorem apply_evenIdx_eq_zero_of_mem_zeroLocus {m : ℕ} {c : Fin m → ℝ}
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) {i : Fin m} (hi : i ∈ zeroLocus c) :
    x (evenIdx i) = 0 := by
  obtain ⟨hxS, hxc⟩ := mem_fiberSimplex_iff.mp hx
  obtain ⟨hx0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hxS
  have hsum : x (oddIdx i) + x (evenIdx i) = 0 := by
    have hci := congrFun hxc i
    rw [locusSum_apply, mem_zeroLocus_iff.mp hi] at hci
    exact hci
  linarith [hx0 (oddIdx i), hx0 (evenIdx i)]

/-- For `x ∈ fiberSimplex c` and `i ∈ zeroLocus c`, `manyLociOp A x (oddIdx i) = 0`. -/
theorem manyLociOp_oddIdx_eq_zero_of_mem_zeroLocus {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c)
    {i : Fin m} (hi : i ∈ zeroLocus c) :
    manyLociOp A x (oddIdx i) = 0 := by
  rw [manyLociOp_oddIdx, apply_oddIdx_eq_zero_of_mem_zeroLocus hx hi,
    apply_evenIdx_eq_zero_of_mem_zeroLocus hx hi]
  simp

/-- For `x ∈ fiberSimplex c` and `i ∈ zeroLocus c`, `manyLociOp A x (evenIdx i) = 0`. -/
theorem manyLociOp_evenIdx_eq_zero_of_mem_zeroLocus {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c)
    {i : Fin m} (hi : i ∈ zeroLocus c) :
    manyLociOp A x (evenIdx i) = 0 := by
  rw [manyLociOp_evenIdx, apply_oddIdx_eq_zero_of_mem_zeroLocus hx hi,
    apply_evenIdx_eq_zero_of_mem_zeroLocus hx hi]
  simp

/-- Principal `r × r` submatrix of `A` restricted to `{i : Fin m // i ∉ zeroLocus c}` along an
indexing equivalence `e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}`. -/
def reducedMatrix {m r : ℕ} {c : Fin m → ℝ} (A : Matrix (Fin m) (Fin m) ℝ)
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) : Matrix (Fin r) (Fin r) ℝ :=
  A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)

theorem reducedMatrix_def {m r : ℕ} {c : Fin m → ℝ} (A : Matrix (Fin m) (Fin m) ℝ)
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) :
    reducedMatrix A e = A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) := by rfl

@[simp, grind =]
theorem reducedMatrix_apply {m r : ℕ} {c : Fin m → ℝ} (A : Matrix (Fin m) (Fin m) ℝ)
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) (j k : Fin r) :
    reducedMatrix A e j k = A (e j).1 (e k).1 := by rfl

/-- Principal submatrix reduction preserves matrix symmetry. -/
theorem isSymm_reducedMatrix {m r : ℕ} {c : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hsym : A.IsSymm) (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) :
    (reducedMatrix A e).IsSymm := by
  ext j k
  exact hsym.apply (e j).1 (e k).1

/-- Principal submatrix reduction preserves entry bounds in `[0, 1]`. -/
theorem reducedMatrix_entries_mem_Icc {m r : ℕ} {c : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c})
    (j k : Fin r) :
    reducedMatrix A e j k ∈ Set.Icc 0 1 :=
  hA (e j).1 (e k).1

/-- Restrict a paired locus vector `x : Fin (2 * m) → ℝ` to `Fin (2 * r) → ℝ` along an indexing
equivalence `e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}` on the non-vanishing loci. -/
def restrictFiberVec {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) (x : Fin (2 * m) → ℝ) : Fin (2 * r) → ℝ :=
  fun k ↦
    let j : Fin r := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then x (oddIdx (e j).1) else x (evenIdx (e j).1)

theorem restrictFiberVec_def {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) (x : Fin (2 * m) → ℝ) :
    restrictFiberVec e x = fun k ↦
      let j : Fin r := ⟨k.val / 2, by omega⟩
      if k.val % 2 = 0 then x (oddIdx (e j).1) else x (evenIdx (e j).1) := by rfl

@[simp, grind =]
theorem restrictFiberVec_oddIdx {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) (x : Fin (2 * m) → ℝ) (j : Fin r) :
    restrictFiberVec e x (oddIdx j) = x (oddIdx (e j).1) := by
  have hmod : (oddIdx j).val % 2 = 0 := by simp only [oddIdx_val]; omega
  have hhalf : (⟨(oddIdx j).val / 2, by omega⟩ : Fin r) = j :=
    Fin.ext (by simp only [oddIdx_val]; omega)
  rw [restrictFiberVec_def]; dsimp only; simp only [hmod, ↓reduceIte, hhalf]

@[simp, grind =]
theorem restrictFiberVec_evenIdx {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) (x : Fin (2 * m) → ℝ) (j : Fin r) :
    restrictFiberVec e x (evenIdx j) = x (evenIdx (e j).1) := by
  have hmod : ¬ (evenIdx j).val % 2 = 0 := by simp only [evenIdx_val]; omega
  have hhalf : (⟨(evenIdx j).val / 2, by omega⟩ : Fin r) = j :=
    Fin.ext (by simp only [evenIdx_val]; omega)
  rw [restrictFiberVec_def]; dsimp only; simp only [hmod, ↓reduceIte, hhalf]

private lemma sum_comp_equiv_compl_zeroLocus {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) {g : Fin m → ℝ}
    (hg : ∀ i ∈ zeroLocus c, g i = 0) :
    ∑ j : Fin r, g (e j).1 = ∑ i : Fin m, g i := by
  let eCompl : {i : Fin m // i ∉ zeroLocus c} ≃ ↥((zeroLocus c)ᶜ) :=
    Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl.symm
  have h1 : ∑ j : Fin r, g (e j).1 = ∑ u : ↥((zeroLocus c)ᶜ), g u.1 :=
    (e.trans eCompl).sum_comp fun u ↦ g u.1
  rw [h1, Finset.sum_coe_sort (zeroLocus c)ᶜ g]
  have hsplit := Finset.sum_add_sum_compl (zeroLocus c) g
  have hzero : ∑ i ∈ zeroLocus c, g i = 0 := sum_eq_zero hg
  linarith

/-- For any `x` with `locusSum x = c`, the locus sum of `restrictFiberVec e x` is the restricted
marginal `c ∘ Subtype.val ∘ e`. -/
theorem locusSum_restrictFiberVec {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) {x : Fin (2 * m) → ℝ} (hx : locusSum x = c) :
    locusSum (restrictFiberVec e x) = c ∘ Subtype.val ∘ e := by
  ext j
  have hj := congrFun hx (e j).1
  simpa [locusSum_apply] using hj

/-- For `c` in the standard `(m - 1)`-simplex, every restricted marginal coordinate `c (e j).1` is
strictly positive. -/
theorem pos_comp_equiv_compl_zeroLocus {m r : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights)
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) (j : Fin r) :
    0 < c (e j).1 := by
  obtain ⟨hc0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  have hne : c (e j).1 ≠ 0 := fun h0 ↦ (e j).2 (mem_zeroLocus_iff.mpr h0)
  exact lt_of_le_of_ne (hc0 (e j).1) hne.symm

/-- Restricting any `x ∈ fiberSimplex c` along `e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}` yields a
point in the reduced standard `(2r - 1)`-simplex. -/
theorem restrictFiberVec_mem_stdSimplex {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c})
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) :
    restrictFiberVec e x ∈ Set.range fun s : StdSimplex ℝ (Fin (2 * r)) => ⇑s.weights := by
  obtain ⟨hxS, hxc⟩ := mem_fiberSimplex_iff.mp hx
  obtain ⟨hx0, hx1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hxS
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rcases exists_eq_oddIdx_or_evenIdx k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [restrictFiberVec_oddIdx]
      exact hx0 (oddIdx (e j).1)
    · rw [restrictFiberVec_evenIdx]
      exact hx0 (evenIdx (e j).1)
  · rw [sum_fin_two_mul]
    simp only [restrictFiberVec_oddIdx, restrictFiberVec_evenIdx]
    have hsum := sum_comp_equiv_compl_zeroLocus e
      (g := fun i ↦ x (oddIdx i) + x (evenIdx i)) fun i hi ↦ by
        rw [apply_oddIdx_eq_zero_of_mem_zeroLocus hx hi,
          apply_evenIdx_eq_zero_of_mem_zeroLocus hx hi, add_zero]
    rw [hsum, ← sum_fin_two_mul, hx1]

/-- Restricting `x ∈ fiberSimplex c` lands in the reduced fiber
`fiberSimplex (c ∘ Subtype.val ∘ e)`. -/
theorem restrictFiberVec_mem_fiberSimplex {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c})
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) :
    restrictFiberVec e x ∈ fiberSimplex (c ∘ Subtype.val ∘ e) :=
  mem_fiberSimplex_iff.mpr
    ⟨restrictFiberVec_mem_stdSimplex e hx,
      locusSum_restrictFiberVec e (mem_fiberSimplex_iff.mp hx).2⟩

/-- For `x ∈ fiberSimplex c`, the restricted marginal `locusSum (restrictFiberVec e x)` has empty
zero-locus (`∀ j : Fin r, 0 < c (e j).1`). -/
theorem zeroLocus_locusSum_restrictFiberVec_eq_empty {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c})
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) :
    zeroLocus (locusSum (restrictFiberVec e x)) = ∅ := by
  have hx_red := restrictFiberVec_mem_stdSimplex e hx
  have hc_red := locusSum_mem_stdSimplex hx_red
  obtain ⟨hxS, hxc⟩ := mem_fiberSimplex_iff.mp hx
  have hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights :=
    hxc ▸ locusSum_mem_stdSimplex hxS
  rw [zeroLocus_eq_empty_iff_forall_pos hc_red, locusSum_restrictFiberVec e hxc]
  exact pos_comp_equiv_compl_zeroLocus hc e

/-- `restrictFiberVec e` intertwines `manyLociOp A` on `fiberSimplex c` with
`manyLociOp (reducedMatrix A e)` on the reduced simplex. -/
theorem restrictFiberVec_manyLociOp {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c})
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) :
    restrictFiberVec e (manyLociOp A x) =
      manyLociOp (reducedMatrix A e) (restrictFiberVec e x) := by
  refine ext_oddIdx_evenIdx (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [restrictFiberVec_oddIdx, manyLociOp_oddIdx, manyLociOp_oddIdx, restrictFiberVec_oddIdx]
    congr 1
    symm
    simp only [reducedMatrix_apply, restrictFiberVec_oddIdx, restrictFiberVec_evenIdx]
    exact sum_comp_equiv_compl_zeroLocus e
      (g := fun i ↦ A (e j).1 i *
        (x (evenIdx (e j).1) * x (oddIdx i) - x (oddIdx (e j).1) * x (evenIdx i)))
      fun i hi ↦ by
        rw [apply_oddIdx_eq_zero_of_mem_zeroLocus hx hi,
          apply_evenIdx_eq_zero_of_mem_zeroLocus hx hi]
        ring
  · rw [restrictFiberVec_evenIdx, manyLociOp_evenIdx, manyLociOp_evenIdx, restrictFiberVec_evenIdx]
    congr 1
    symm
    simp only [reducedMatrix_apply, restrictFiberVec_oddIdx, restrictFiberVec_evenIdx]
    exact sum_comp_equiv_compl_zeroLocus e
      (g := fun i ↦ A (e j).1 i *
        (x (evenIdx (e j).1) * x (oddIdx i) - x (oddIdx (e j).1) * x (evenIdx i)))
      fun i hi ↦ by
        rw [apply_oddIdx_eq_zero_of_mem_zeroLocus hx hi,
          apply_evenIdx_eq_zero_of_mem_zeroLocus hx hi]
        ring

/-- When all entries of `A` lie in `[0, 1]`, `restrictFiberVec e` intertwines every iterate
`(manyLociOp A)^[n]` on `fiberSimplex c` with `(manyLociOp (reducedMatrix A e))^[n]`. -/
theorem restrictFiberVec_iterate_manyLociOp {m r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c})
    {x : Fin (2 * m) → ℝ} (hx : x ∈ fiberSimplex c) (n : ℕ) :
    restrictFiberVec e (((manyLociOp A)^[n]) x) =
      ((manyLociOp (reducedMatrix A e))^[n]) (restrictFiberVec e x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      restrictFiberVec_manyLociOp A e (mapsTo_iterate_manyLociOp_fiberSimplex hA c n hx),
      ih, Function.iterate_succ_apply']

/-- `restrictFiberVec e` is injective on `fiberSimplex c`. -/
theorem restrictFiberVec_injOn {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) :
    Set.InjOn (restrictFiberVec e) (fiberSimplex c) := by
  intro x₁ hx₁ x₂ hx₂ h
  refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hi : i ∈ zeroLocus c
    · rw [apply_oddIdx_eq_zero_of_mem_zeroLocus hx₁ hi,
        apply_oddIdx_eq_zero_of_mem_zeroLocus hx₂ hi]
    · let j : Fin r := e.symm ⟨i, hi⟩
      have hej : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have hj := congrFun h (oddIdx j)
      simpa only [restrictFiberVec_oddIdx, hej] using hj
  · by_cases hi : i ∈ zeroLocus c
    · rw [apply_evenIdx_eq_zero_of_mem_zeroLocus hx₁ hi,
        apply_evenIdx_eq_zero_of_mem_zeroLocus hx₂ hi]
    · let j : Fin r := e.symm ⟨i, hi⟩
      have hej : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have hj := congrFun h (evenIdx j)
      simpa only [restrictFiberVec_evenIdx, hej] using hj

/-- `restrictFiberVec e` maps `fiberSimplex c` bijectively onto the reduced fiber
`fiberSimplex (c ∘ Subtype.val ∘ e)`. -/
theorem bijOn_restrictFiberVec_fiberSimplex {m r : ℕ} {c : Fin m → ℝ}
    (e : Fin r ≃ {i : Fin m // i ∉ zeroLocus c}) :
    Set.BijOn (restrictFiberVec e) (fiberSimplex c) (fiberSimplex (c ∘ Subtype.val ∘ e)) := by
  refine ⟨fun x hx ↦ restrictFiberVec_mem_fiberSimplex e hx, restrictFiberVec_injOn e, ?_⟩
  intro y hy
  obtain ⟨hyS, hyc⟩ := mem_fiberSimplex_iff.mp hy
  obtain ⟨hy0, hy1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hyS
  let x : Fin (2 * m) → ℝ := fun k ↦
    let i : Fin m := ⟨k.val / 2, by omega⟩
    if hi : i ∈ zeroLocus c then 0
    else if k.val % 2 = 0 then y (oddIdx (e.symm ⟨i, hi⟩))
    else y (evenIdx (e.symm ⟨i, hi⟩))
  have hx_odd (i : Fin m) :
      x (oddIdx i) = if hi : i ∈ zeroLocus c then 0 else y (oddIdx (e.symm ⟨i, hi⟩)) := by
    have hmod : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
    have hhalf : (⟨(oddIdx i).val / 2, by omega⟩ : Fin m) = i :=
      Fin.ext (by simp only [oddIdx_val]; omega)
    dsimp only [x]
    simp only [hhalf, hmod, ↓reduceIte]
  have hx_even (i : Fin m) :
      x (evenIdx i) = if hi : i ∈ zeroLocus c then 0 else y (evenIdx (e.symm ⟨i, hi⟩)) := by
    have hmod : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
    have hhalf : (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i :=
      Fin.ext (by simp only [evenIdx_val]; omega)
    dsimp only [x]
    simp only [hhalf, hmod, ↓reduceIte]
  have hxy : restrictFiberVec e x = y := by
    refine ext_oddIdx_evenIdx (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [restrictFiberVec_oddIdx, hx_odd]
      simp [(e j).2]
    · rw [restrictFiberVec_evenIdx, hx_even]
      simp [(e j).2]
  have hx_loc : locusSum x = c := by
    ext i
    rw [locusSum_apply, hx_odd, hx_even]
    by_cases hi : i ∈ zeroLocus c
    · simp [hi, mem_zeroLocus_iff.mp hi]
    · simp only [hi, ↓reduceDIte]
      have hj := congrFun hyc (e.symm ⟨i, hi⟩)
      rw [locusSum_apply] at hj
      simpa using hj
  have hxS : x ∈ Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [hx_odd]
        by_cases hi : i ∈ zeroLocus c <;> simp [hi, hy0]
      · rw [hx_even]
        by_cases hi : i ∈ zeroLocus c <;> simp [hi, hy0]
    · rw [sum_fin_two_mul]
      have hsum := sum_comp_equiv_compl_zeroLocus e
        (g := fun i ↦ x (oddIdx i) + x (evenIdx i)) fun i hi ↦ by
          rw [hx_odd, hx_even]
          simp [hi]
      rw [← hsum]
      have hcongr : ∑ j : Fin r, (x (oddIdx (e j).1) + x (evenIdx (e j).1)) =
          ∑ j : Fin r, (y (oddIdx j) + y (evenIdx j)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← restrictFiberVec_oddIdx e x j, ← restrictFiberVec_evenIdx e x j, hxy]
      rw [hcongr, ← sum_fin_two_mul, hy1]
  exact ⟨x, mem_fiberSimplex_iff.mpr ⟨hxS, hx_loc⟩, hxy⟩

end ZeroLocusReduction


end Papers.arxiv_2409_19687
