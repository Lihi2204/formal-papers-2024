module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v2),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import PaperLib.Combinatorics.Derangements.RefinedEulerian
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Barycentric Subdivision `h`-Vectors and Integer-Indexed Refined Eulerian Numbers

Formalization under standard Lean axioms of the first quarter of Section 3 (`main.tex` lines
449–470) of Lili Mu and Volkmar Welker, *Total positivity and two inequalities by Athanasiadis and
Tzanaki* (`arXiv:2404.03500v2`):

1. **Integer-indexed refined Eulerian numbers and vanishing characterization**:
   `refinedEulerianInt` extends `Nat.refinedEulerianNumber` to all integer row/column indices
   `i, j : ℤ`, proving the zero characterization on `0 ≤ i, j < d` (`\eqref{eq:posentry}`), the
   full integer-index characterization, and explicit out-of-range witnesses when `i, j : ℤ` lie
   outside `{0, …, d - 1}`.
2. **Barycentric subdivision `h`-vector transformation (`\label{baryh}`, Brenti–Welker)**:
   Counting strict chains of nonempty faces of `K` in
   `TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K` by their top face via ordered
   set partitions (`s! * Nat.stirlingSecond u s`), proving the refined Worpitzky identity and the
   exact Stirling–binomial factorization of `Nat.refinedEulerianMatrix`, and establishing that
   `Nat.refinedEulerianMatrix` transforms the `h`-vector of any finite `(d - 2)`-dimensional
   simplicial precomplex to the `h`-vector of its barycentric subdivision.

## Main declarations

* Integer-indexed refined Eulerian numbers:
  - `Papers.«arxiv-2404.03500».refinedEulerianInt`
  - `Papers.«arxiv-2404.03500».refinedEulerianInt_eq_zero_iff`
  - `Papers.«arxiv-2404.03500».refinedEulerianInt_eq_zero_iff_full`
  - `Papers.«arxiv-2404.03500».refinedEulerianInt_neg_one_left_counterexample`
  - `Papers.«arxiv-2404.03500».refinedEulerianInt_neg_one_right_counterexample`
  - `Papers.«arxiv-2404.03500».refinedEulerianInt_ge_left_counterexample`
* Barycentric subdivision enumeration and `h`-vector transformation:
  - `Papers.«arxiv-2404.03500».barycentricSubdivision_faces_finite`
  - `Papers.«arxiv-2404.03500».barycentricSubdivision_augFaceCount`
  - `Papers.«arxiv-2404.03500».sum_choose_mul_refinedEulerianNumber`
  - `Papers.«arxiv-2404.03500».refinedEulerianNumber_eq_sum_stirlingSecond`
  - `Papers.«arxiv-2404.03500».refinedEulerianMatrix_apply_eq_sum`
  - `Papers.«arxiv-2404.03500».barycentricSubdivision_hNumber_eq_sum`
  - `Papers.«arxiv-2404.03500».barycentricSubdivision_hVector_eq_mulVec_int`
  - `Papers.«arxiv-2404.03500».barycentricSubdivision_hVector_eq_mulVec_real`
  - `Papers.«arxiv-2404.03500».barycentricSubdivision_top_hNumber_eq_refinedEulerian_zero`

## Source correspondence

* `main.tex` lines 449–462, Equation (3) (`\label{eq:posentry}`):
  `refinedEulerianInt`, `refinedEulerianInt_eq_zero_iff`, `refinedEulerianInt_eq_zero_iff_full`.
* `main.tex` lines 465–470, Lemma 3.1 (`\label{baryh}`, Brenti–Welker `[BW08, Theorem 1]`):
  `barycentricSubdivision_augFaceCount`, `refinedEulerianMatrix_apply_eq_sum`,
  `barycentricSubdivision_hVector_eq_mulVec_int`,
  `barycentricSubdivision_hVector_eq_mulVec_real`.

-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_03500

/-! ### 1. Integer-indexed refined Eulerian numbers and vanishing characterization -/

/-- Integer-indexed refined Eulerian number `A(d, i, j)` for `d : ℕ` and `i, j : ℤ`, agreeing with
`Nat.refinedEulerianNumber d i.toNat j.toNat` for `0 ≤ i, j` and vanishing when `i < 0` or
`j < 0` (as well as when `i ≥ d` or `j ≥ d`). -/
def refinedEulerianInt (d : ℕ) (i j : ℤ) : ℕ :=
  if 0 ≤ i ∧ 0 ≤ j then d.refinedEulerianNumber i.toNat j.toNat else 0

/-- Definitional expansion of `refinedEulerianInt`. -/
theorem refinedEulerianInt_def (d : ℕ) (i j : ℤ) :
    refinedEulerianInt d i j =
      if 0 ≤ i ∧ 0 ≤ j then d.refinedEulerianNumber i.toNat j.toNat else 0 := rfl

/-- On natural-number casts, `refinedEulerianInt` agrees with `Nat.refinedEulerianNumber`. -/
@[simp, grind =]
theorem refinedEulerianInt_natCast (d i j : ℕ) :
    refinedEulerianInt d (i : ℤ) (j : ℤ) = d.refinedEulerianNumber i j := by
  simp [refinedEulerianInt_def]

/-- Row-index vanishing for negative `i : ℤ`. -/
theorem refinedEulerianInt_eq_zero_of_neg_left {d : ℕ} {i j : ℤ} (hi : i < 0) :
    refinedEulerianInt d i j = 0 := by
  rw [refinedEulerianInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hi)]

/-- Column-index vanishing for negative `j : ℤ`. -/
theorem refinedEulerianInt_eq_zero_of_neg_right {d : ℕ} {i j : ℤ} (hj : j < 0) :
    refinedEulerianInt d i j = 0 := by
  rw [refinedEulerianInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hj)]

/-- Upper row-index vanishing: `refinedEulerianInt d i j = 0` whenever `(d : ℤ) ≤ i`. -/
theorem refinedEulerianInt_eq_zero_of_le_left {d : ℕ} {i j : ℤ} (hi : (d : ℤ) ≤ i) :
    refinedEulerianInt d i j = 0 := by
  rw [refinedEulerianInt_def]
  split_ifs with h
  · exact Nat.refinedEulerianNumber_eq_zero_of_le_left (by omega)
  · rfl

/-- Upper column-index vanishing: `refinedEulerianInt d i j = 0` whenever `(d : ℤ) ≤ j`. -/
theorem refinedEulerianInt_eq_zero_of_le_right {d : ℕ} {i j : ℤ} (hj : (d : ℤ) ≤ j) :
    refinedEulerianInt d i j = 0 := by
  rw [refinedEulerianInt_def]
  split_ifs with h
  · exact Nat.refinedEulerianNumber_eq_zero_of_le_right (by omega)
  · rfl

/-- Zero characterization of `refinedEulerianInt d i j` across the matrix index range
`0 ≤ i < d` and `0 ≤ j < d`. -/
theorem refinedEulerianInt_eq_zero_iff {d : ℕ} {i j : ℤ}
    (hi0 : 0 ≤ i) (hid : i < (d : ℤ)) (hj0 : 0 ≤ j) (hjd : j < (d : ℤ)) :
    refinedEulerianInt d i j = 0 ↔
      (i = 0 ∧ j ≠ 0) ∨ (i = (d : ℤ) - 1 ∧ j ≠ (d : ℤ) - 1) := by
  rw [refinedEulerianInt_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hj0⟩ h,
    Nat.refinedEulerianNumber_eq_zero_iff (by omega) (by omega)]
  constructor <;> intro h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Strict-positivity characterization of `refinedEulerianInt d i j` across `0 ≤ i < d` and
`0 ≤ j < d`. -/
theorem refinedEulerianInt_pos_iff {d : ℕ} {i j : ℤ}
    (hi0 : 0 ≤ i) (hid : i < (d : ℤ)) (hj0 : 0 ≤ j) (hjd : j < (d : ℤ)) :
    0 < refinedEulerianInt d i j ↔
      (i ≠ 0 ∨ j = 0) ∧ (i ≠ (d : ℤ) - 1 ∨ j = (d : ℤ) - 1) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, refinedEulerianInt_eq_zero_iff hi0 hid hj0 hjd]
  omega

/-- Unrestricted zero characterization of `refinedEulerianInt d i j` across all integer indices
`i, j : ℤ`. -/
theorem refinedEulerianInt_eq_zero_iff_full (d : ℕ) (i j : ℤ) :
    refinedEulerianInt d i j = 0 ↔
      i < 0 ∨ (d : ℤ) ≤ i ∨ j < 0 ∨ (d : ℤ) ≤ j ∨
        (i = 0 ∧ j ≠ 0) ∨ (i = (d : ℤ) - 1 ∧ j ≠ (d : ℤ) - 1) := by
  by_cases hi0 : i < 0
  · simp [refinedEulerianInt_eq_zero_of_neg_left hi0, hi0]
  · by_cases hid : (d : ℤ) ≤ i
    · simp [refinedEulerianInt_eq_zero_of_le_left hid, hid]
    · by_cases hj0 : j < 0
      · simp [refinedEulerianInt_eq_zero_of_neg_right hj0, hj0]
      · by_cases hjd : (d : ℤ) ≤ j
        · simp [refinedEulerianInt_eq_zero_of_le_right hjd, hjd]
        · rw [refinedEulerianInt_eq_zero_iff (by omega) (by omega) (by omega) (by omega)]
          simp [hi0, hid, hj0, hjd]

/-- Out-of-range row witness (`i = -1, j = 0`): `refinedEulerianInt d (-1) 0 = 0` while the
unrestricted matrix-range condition `(i = 0 ∧ j ≠ 0) ∨ (i = d - 1 ∧ j ≠ d - 1)` does not hold. -/
theorem refinedEulerianInt_neg_one_left_counterexample {d : ℕ} (hd : 1 ≤ d) :
    refinedEulerianInt d (-1) 0 = 0 ∧
      ¬ (((-1 : ℤ) = 0 ∧ (0 : ℤ) ≠ 0) ∨ ((-1 : ℤ) = (d : ℤ) - 1 ∧ (0 : ℤ) ≠ (d : ℤ) - 1)) := by
  refine ⟨refinedEulerianInt_eq_zero_of_neg_left (by omega), ?_⟩
  omega

/-- Out-of-range column witness (`i = 1, j = -1` for `3 ≤ d`): `refinedEulerianInt d 1 (-1) = 0`
while `(i = 0 ∧ j ≠ 0) ∨ (i = d - 1 ∧ j ≠ d - 1)` does not hold. -/
theorem refinedEulerianInt_neg_one_right_counterexample {d : ℕ} (hd : 3 ≤ d) :
    refinedEulerianInt d 1 (-1) = 0 ∧
      ¬ (((1 : ℤ) = 0 ∧ (-1 : ℤ) ≠ 0) ∨ ((1 : ℤ) = (d : ℤ) - 1 ∧ (-1 : ℤ) ≠ (d : ℤ) - 1)) := by
  refine ⟨refinedEulerianInt_eq_zero_of_neg_right (by omega), ?_⟩
  omega

/-- Out-of-range upper row witness (`i = d, j = 0` for `1 ≤ d`): `refinedEulerianInt d d 0 = 0`
while `(i = 0 ∧ j ≠ 0) ∨ (i = d - 1 ∧ j ≠ d - 1)` does not hold. -/
theorem refinedEulerianInt_ge_left_counterexample {d : ℕ} (hd : 1 ≤ d) :
    refinedEulerianInt d (d : ℤ) 0 = 0 ∧
      ¬ (((d : ℤ) = 0 ∧ (0 : ℤ) ≠ 0) ∨
        ((d : ℤ) = (d : ℤ) - 1 ∧ (0 : ℤ) ≠ (d : ℤ) - 1)) := by
  refine ⟨refinedEulerianInt_eq_zero_of_le_left le_rfl, ?_⟩
  omega

/-! ### 2. Barycentric subdivision chain enumeration and `h`-vector transformation -/

section BarycentricHVector

/-- Number of surjective maps `Fin u → Fin s`. -/
private def surjFinCount (u s : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin u → Fin s ↦ Function.Surjective f).card

private lemma surjFinCount_eq_zero_of_lt {u s : ℕ} (h : u < s) : surjFinCount u s = 0 := by
  rw [surjFinCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [Finset.mem_filter] at hf
  have hle := Fintype.card_le_of_surjective f hf.2
  simp only [Fintype.card_fin] at hle
  omega

/-- For any subset `I : Finset (Fin n)`, the functions `Fin u → Fin n` whose image equals `I`
biject with surjections `Fin u → Fin I.card`. -/
private lemma card_filter_image_eq_surjFinCount (u n : ℕ) (I : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin u → Fin n ↦ Finset.univ.image f = I).card =
      surjFinCount u I.card := by
  let e : ↥I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  rw [surjFinCount]
  refine Finset.card_bij
    (fun f hf ↦ fun a ↦ e ⟨f a, by
      rw [Finset.mem_filter] at hf
      rw [← hf.2]
      exact Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
    (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ h ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, fun k ↦ ?_⟩
    have hymem : (e.symm k).1 ∈ Finset.univ.image f := by
      rw [hf.2]
      exact (e.symm k).2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hymem
    refine ⟨a, ?_⟩
    have hsub : (⟨f a, by rw [← hf.2]; exact Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ :
        ↥I) = e.symm k := Subtype.ext ha
    exact (congrArg e hsub).trans (e.apply_symm_apply k)
  · funext a
    have ha := congrFun h a
    have hsub := e.injective ha
    exact congrArg Subtype.val hsub
  · rw [Finset.mem_filter] at hg
    refine ⟨fun a ↦ (e.symm (g a)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact (e.symm (g a)).2
      · intro hx
        obtain ⟨a, ha⟩ := hg.2 (e ⟨x, hx⟩)
        refine ⟨a, ?_⟩
        have h1 : e.symm (g a) = ⟨x, hx⟩ := by rw [ha, Equiv.symm_apply_apply]
        exact congrArg Subtype.val h1
    · funext a
      simp

private lemma pow_eq_sum_choose_mul_surjFinCount (u n : ℕ) :
    n ^ u = ∑ k ∈ Finset.range (n + 1), n.choose k * surjFinCount u k := by
  have hcard : (Finset.univ : Finset (Fin u → Fin n)).card = n ^ u := by
    simp
  rw [← hcard]
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin u → Fin n)),
      Finset.univ.image f ∈ (Finset.univ : Finset (Finset (Fin n))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have h1 : ∑ I : Finset (Fin n),
      (Finset.univ.filter fun f : Fin u → Fin n ↦ Finset.univ.image f = I).card =
      ∑ I : Finset (Fin n), surjFinCount u I.card :=
    Finset.sum_congr rfl fun I _ ↦ card_filter_image_eq_surjFinCount u n I
  rw [h1]
  have hmaps2 : ∀ I ∈ (Finset.univ : Finset (Finset (Fin n))), I.card ∈ Finset.range (n + 1) := by
    intro I _
    have hle : I.card ≤ n := by simpa using I.card_le_univ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = k),
      surjFinCount u I.card =
      (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = k)).card * surjFinCount u k := by
    rw [Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2], Finset.sum_const,
      smul_eq_mul]
  rw [hconst]
  have hpow : Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext I
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of surjections `Fin u → Fin s` equals `s! * u.stirlingSecond s`. -/
private lemma surjFinCount_eq_factorial_mul_stirlingSecond (u s : ℕ) :
    surjFinCount u s = s.factorial * u.stirlingSecond s := by
  induction s using Nat.strong_induction_on with
  | ind n ih =>
    have hsum1 := pow_eq_sum_choose_mul_surjFinCount u n
    have hsum2 := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n u
    have hsum2' : n ^ u =
        ∑ k ∈ Finset.range (n + 1), n.choose k * (k.factorial * u.stirlingSecond k) := by
      rw [hsum2]
      by_cases hle : u ≤ n
      · rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hle 1))]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          ring
        · intro k _ hku
          have hlt : u < k := by rw [Finset.mem_range] at hku; omega
          rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero, mul_zero]
      · symm
        rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ u + 1))]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          ring
        · intro k _ hkn
          have hlt : n < k := by rw [Finset.mem_range] at hkn; omega
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, mul_zero]
    have heq : ∑ k ∈ Finset.range (n + 1), n.choose k * surjFinCount u k =
        ∑ k ∈ Finset.range (n + 1), n.choose k * (k.factorial * u.stirlingSecond k) :=
      hsum1.symm.trans hsum2'
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, one_mul, one_mul] at heq
    have hpre : ∑ k ∈ Finset.range n, n.choose k * surjFinCount u k =
        ∑ k ∈ Finset.range n, n.choose k * (k.factorial * u.stirlingSecond k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
    rw [hpre] at heq
    exact Nat.add_left_cancel heq

/-- Finset of strict chains of `s` nonempty subsets of `σ` containing `σ` as top element. -/
private def topChainFinset {ι : Type*} [DecidableEq ι] (σ : Finset ι) (s : ℕ) :
    Finset (Finset (Finset ι)) :=
  σ.powerset.powersetCard s |>.filter fun C ↦
    σ ∈ C ∧ (∀ τ ∈ C, τ.Nonempty) ∧ ∀ τ₁ ∈ C, ∀ τ₂ ∈ C, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁

private lemma mem_topChainFinset_iff {ι : Type*} [DecidableEq ι] {σ : Finset ι} {s : ℕ}
    {C : Finset (Finset ι)} :
    C ∈ topChainFinset σ s ↔
      C.card = s ∧ σ ∈ C ∧ (∀ τ ∈ C, τ.Nonempty ∧ τ ⊆ σ) ∧
        ∀ τ₁ ∈ C, ∀ τ₂ ∈ C, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁ := by
  simp only [topChainFinset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, htop, hne, hch⟩
    exact ⟨hcard, htop, fun τ hτ ↦ ⟨hne τ hτ, hsub hτ⟩, hch⟩
  · rintro ⟨hcard, htop, hne, hch⟩
    exact ⟨⟨fun τ hτ ↦ (hne τ hτ).2, hcard⟩, htop, fun τ hτ ↦ (hne τ hτ).1, hch⟩

/-- Bijection between surjections `↥σ → Fin (m + 1)` and chains of `m + 1` nonempty subsets of `σ`
containing `σ`. -/
private lemma card_topChainFinset_succ {ι : Type*} [DecidableEq ι] (σ : Finset ι) (m : ℕ) :
    (topChainFinset σ (m + 1)).card = (m + 1).factorial * σ.card.stirlingSecond (m + 1) := by
  let S := Finset.univ.filter fun f : ↥σ → Fin (m + 1) ↦ Function.Surjective f
  have hScard : S.card = surjFinCount σ.card (m + 1) := by
    let e : ↥σ ≃ Fin σ.card := Fintype.equivFinOfCardEq (Fintype.card_coe σ)
    rw [surjFinCount]
    refine Finset.card_bij (fun f _ ↦ f ∘ e.symm)
      (fun f hf ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.comp e.symm.surjective⟩)
      (fun f₁ _ f₂ _ h ↦ funext fun x ↦ by simpa using congrFun h (e x))
      (fun g hg ↦ ⟨g ∘ e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.comp e.surjective⟩,
        by funext a; simp⟩)
  rw [← surjFinCount_eq_factorial_mul_stirlingSecond, ← hScard]
  symm
  let levelSet (f : ↥σ → Fin (m + 1)) (k : Fin (m + 1)) : Finset ι :=
    (Finset.univ.filter fun x : ↥σ ↦ f x ≤ k).map (Function.Embedding.subtype _)
  have hmem_level (f : ↥σ → Fin (m + 1)) (k : Fin (m + 1)) (z : ι) :
      z ∈ levelSet f k ↔ ∃ hz : z ∈ σ, f ⟨z, hz⟩ ≤ k := by
    simp [levelSet]
  refine Finset.card_bij (fun f _ ↦ Finset.univ.image (levelSet f))
    (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ h ↦ ?_) (fun C hC ↦ ?_)
  · have hfsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
    have hinj : Function.Injective (levelSet f) := by
      intro k₁ k₂ hk
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨x, hx⟩ := hfsurj k₂
        have h1 : x.1 ∈ levelSet f k₂ := (hmem_level f k₂ x.1).mpr ⟨x.2, hx.le⟩
        rw [← hk, hmem_level] at h1
        obtain ⟨_, hle⟩ := h1
        rw [hx] at hle
        exact not_le_of_gt hlt hle
      · obtain ⟨x, hx⟩ := hfsurj k₁
        have h1 : x.1 ∈ levelSet f k₁ := (hmem_level f k₁ x.1).mpr ⟨x.2, hx.le⟩
        rw [hk, hmem_level] at h1
        obtain ⟨_, hle⟩ := h1
        rw [hx] at hle
        exact not_le_of_gt hlt hle
    rw [mem_topChainFinset_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.mem_image]
      refine ⟨Fin.last m, Finset.mem_univ _, ?_⟩
      ext z
      rw [hmem_level]
      exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, Fin.le_last _⟩⟩
    · intro τ hτ
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hτ
      obtain ⟨x₀, hx₀⟩ := hfsurj 0
      refine ⟨⟨x₀.1, (hmem_level f k x₀.1).mpr ⟨x₀.2, by rw [hx₀]; exact Fin.zero_le k⟩⟩, ?_⟩
      intro z hz
      exact ((hmem_level f k z).mp hz).1
    · intro τ₁ hτ₁ τ₂ hτ₂
      obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hτ₁
      obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hτ₂
      rcases le_total k₁ k₂ with hle | hle
      · left
        intro z hz
        obtain ⟨hzσ, hfk⟩ := (hmem_level f k₁ z).mp hz
        exact (hmem_level f k₂ z).mpr ⟨hzσ, le_trans hfk hle⟩
      · right
        intro z hz
        obtain ⟨hzσ, hfk⟩ := (hmem_level f k₂ z).mp hz
        exact (hmem_level f k₁ z).mpr ⟨hzσ, le_trans hfk hle⟩
  · have hf₁surj : Function.Surjective f₁ := (Finset.mem_filter.mp hf₁).2
    have hf₂surj : Function.Surjective f₂ := (Finset.mem_filter.mp hf₂).2
    have hcard_notMem (f : ↥σ → Fin (m + 1)) (hfs : Function.Surjective f) (x : ↥σ) :
        ((Finset.univ.image (levelSet f)).filter fun τ ↦ x.1 ∉ τ).card = (f x).val := by
      have hinj : Function.Injective (levelSet f) := by
        intro k₁ k₂ hk
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨y, hy⟩ := hfs k₂
          have h1 : y.1 ∈ levelSet f k₂ := (hmem_level f k₂ y.1).mpr ⟨y.2, hy.le⟩
          rw [← hk, hmem_level] at h1
          exact not_le_of_gt hlt (hy ▸ h1.2)
        · obtain ⟨y, hy⟩ := hfs k₁
          have h1 : y.1 ∈ levelSet f k₁ := (hmem_level f k₁ y.1).mpr ⟨y.2, hy.le⟩
          rw [hk, hmem_level] at h1
          exact not_le_of_gt hlt (hy ▸ h1.2)
      have hflt : ((Finset.univ.image (levelSet f)).filter fun τ ↦ x.1 ∉ τ) =
          (Finset.univ.filter fun k : Fin (m + 1) ↦ k < f x).image (levelSet f) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hnot⟩
          rw [hmem_level] at hnot
          push Not at hnot
          exact ⟨k, hnot x.2, rfl⟩
        · rintro ⟨k, hlt, rfl⟩
          refine ⟨⟨k, rfl⟩, fun hmem ↦ ?_⟩
          obtain ⟨_, hle⟩ := (hmem_level f k x.1).mp hmem
          exact not_le_of_gt hlt hle
      rw [hflt, Finset.card_image_of_injective _ hinj]
      have hfin : (Finset.univ.filter fun k : Fin (m + 1) ↦ k < f x) = Finset.Iio (f x) := by
        ext k
        simp
      rw [hfin, Fin.card_Iio]
    funext x
    apply Fin.ext
    rw [← hcard_notMem f₁ hf₁surj x, ← hcard_notMem f₂ hf₂surj x, h]
  · rw [mem_topChainFinset_iff] at hC
    obtain ⟨hCcard, hσC, hCne, hCch⟩ := hC
    let g : ↥σ → Fin (m + 1) := fun x ↦
      ⟨(C.filter fun τ ↦ x.1 ∉ τ).card, by
        have hlt : (C.filter fun τ ↦ x.1 ∉ τ).card < C.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨σ, hσC, by simp [x.2]⟩)
        omega⟩
    let rk : ↥C → Fin (m + 1) := fun τ ↦
      ⟨(C.filter fun τ' ↦ τ' ⊂ τ.1).card, by
        have hlt : (C.filter fun τ' ↦ τ' ⊂ τ.1).card < C.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨τ.1, τ.2, ssubset_irrefl _⟩)
        omega⟩
    have hrk_strict : ∀ a b : ↥C, a.1 ⊂ b.1 → rk a < rk b := by
      intro a b hab
      rw [Fin.lt_def]
      refine Finset.card_lt_card ⟨fun τ' hτ' ↦ ?_, fun hsub ↦ ?_⟩
      · rw [Finset.mem_filter] at hτ' ⊢
        exact ⟨hτ'.1, hτ'.2.trans hab⟩
      · have ha_mem : a.1 ∈ C.filter (fun τ' ↦ τ' ⊂ b.1) := Finset.mem_filter.mpr ⟨a.2, hab⟩
        exact ssubset_irrefl a.1 (Finset.mem_filter.mp (hsub ha_mem)).2
    have hrk_inj : Function.Injective rk := by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      rcases hCch a.1 a.2 b.1 b.2 with hsub | hsub
      · exact (ne_of_lt (hrk_strict a b (ssubset_of_subset_of_ne hsub hne))) hab
      · exact (ne_of_gt (hrk_strict b a (ssubset_of_subset_of_ne hsub (Ne.symm hne)))) hab
    have hrk_bij : Function.Bijective rk := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hrk_inj, by simp [hCcard]⟩
    have hcmp : ∀ (x : ↥σ) (τ : ↥C), g x ≤ rk τ ↔ x.1 ∈ τ.1 := by
      intro x τ
      rw [Fin.le_def]
      constructor
      · intro hle
        by_contra hnot
        have hssub : C.filter (fun τ' ↦ τ' ⊂ τ.1) ⊂ C.filter (fun τ' ↦ x.1 ∉ τ') := by
          refine ⟨fun τ' hτ' ↦ ?_, fun hsub ↦ ?_⟩
          · rw [Finset.mem_filter] at hτ' ⊢
            exact ⟨hτ'.1, fun hx ↦ hnot (hτ'.2.1 hx)⟩
          · have hmem : τ.1 ∈ C.filter (fun τ' ↦ x.1 ∉ τ') := Finset.mem_filter.mpr ⟨τ.2, hnot⟩
            exact ssubset_irrefl τ.1 (Finset.mem_filter.mp (hsub hmem)).2
        exact not_lt_of_ge hle (Finset.card_lt_card hssub)
      · intro hx
        refine Finset.card_le_card fun τ' hτ' ↦ ?_
        rw [Finset.mem_filter] at hτ' ⊢
        refine ⟨hτ'.1, ?_⟩
        rcases hCch τ' hτ'.1 τ.1 τ.2 with hsub | hsub
        · exact ssubset_of_subset_of_ne hsub fun heq ↦ hτ'.2 (heq ▸ hx)
        · exact absurd (hsub hx) hτ'.2
    have hlevel_rk : ∀ τ : ↥C, levelSet g (rk τ) = τ.1 := by
      intro τ
      ext z
      rw [hmem_level]
      exact ⟨fun ⟨hz, hle⟩ ↦ (hcmp ⟨z, hz⟩ τ).mp hle,
        fun hz ↦ ⟨(hCne τ.1 τ.2).2 hz, (hcmp ⟨z, (hCne τ.1 τ.2).2 hz⟩ τ).mpr hz⟩⟩
    have hgsurj : Function.Surjective g := by
      intro k
      obtain ⟨τ, hτk⟩ := hrk_bij.2 k
      by_cases hk0 : k.val = 0
      · obtain ⟨z, hz⟩ := (hCne τ.1 τ.2).1
        have hzσ : z ∈ σ := (hCne τ.1 τ.2).2 hz
        refine ⟨⟨z, hzσ⟩, ?_⟩
        have hle : g ⟨z, hzσ⟩ ≤ k := hτk ▸ (hcmp ⟨z, hzσ⟩ τ).mpr hz
        apply Fin.ext
        rw [Fin.le_def] at hle
        omega
      · obtain ⟨τ', hτ'⟩ := hrk_bij.2 ⟨k.val - 1, by omega⟩
        have hlt_rk : rk τ' < rk τ := by
          rw [Fin.lt_def, hτ', hτk]
          change k.val - 1 < k.val
          omega
        have hnot_sub : ¬ τ.1 ⊆ τ'.1 := by
          intro hsub
          rcases eq_or_ne τ.1 τ'.1 with heq | hne
          · exact lt_irrefl _ (Subtype.ext heq ▸ hlt_rk)
          · exact lt_asymm hlt_rk (hrk_strict τ τ' (ssubset_of_subset_of_ne hsub hne))
        obtain ⟨z, hzτ, hznot⟩ := Finset.not_subset.mp hnot_sub
        have hzσ : z ∈ σ := (hCne τ.1 τ.2).2 hzτ
        refine ⟨⟨z, hzσ⟩, ?_⟩
        have hle1 : g ⟨z, hzσ⟩ ≤ rk τ := (hcmp ⟨z, hzσ⟩ τ).mpr hzτ
        have hgt1 : ¬ g ⟨z, hzσ⟩ ≤ rk τ' := fun h ↦ hznot ((hcmp ⟨z, hzσ⟩ τ').mp h)
        apply Fin.ext
        rw [Fin.le_def] at hle1 hgt1
        rw [hτk] at hle1
        rw [hτ'] at hgt1
        change (g ⟨z, hzσ⟩).val ≤ k.val at hle1
        change ¬ (g ⟨z, hzσ⟩).val ≤ k.val - 1 at hgt1
        omega
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgsurj⟩, ?_⟩
    ext τ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨τ₀, rfl⟩ := hrk_bij.2 k
      rw [hlevel_rk]
      exact τ₀.2
    · intro hτ
      exact ⟨rk ⟨τ, hτ⟩, hlevel_rk ⟨τ, hτ⟩⟩

/-- If `K` has finitely many faces, so does its barycentric subdivision. -/
theorem barycentricSubdivision_faces_finite {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.faces.Finite := by
  have : Finite (TauCeti.SetLike.Face K) := hK
  let _ : Fintype (TauCeti.SetLike.Face K) := Fintype.ofFinite _
  exact Set.toFinite _

/-- Every face `ρ` of `barycentricSubdivision K` contains its vertex-union `ρ.biUnion Subtype.val`
as its unique maximum element. -/
private lemma biUnion_mem_of_mem_barycentricSubdivision {ι : Type*}
    {K : PreAbstractSimplicialComplex ι}
    {ρ : Finset (TauCeti.SetLike.Face K)}
    (hρ : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) :
    ∃ σmax ∈ ρ, ∀ τ ∈ ρ, τ.1 ⊆ σmax.1 := by
  have hne := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ).1
  obtain ⟨σmax, hσmax, hmax⟩ := ρ.exists_max_image (fun x ↦ x.1.card) hne
  refine ⟨σmax, hσmax, fun τ hτ ↦ ?_⟩
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hτ hσmax with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub (hmax τ hτ)).symm.subset

/-- Augmented face-count formula for barycentric subdivision: for any finite simplicial precomplex
`K` with face cardinalities bounded by `D` and every `s : ℕ`,
`\tilde{f}_s(\mathrm{sd}(K)) = ∑_{u = 0}^D s! S(u, s) \tilde{f}_u(K)`. -/
theorem barycentricSubdivision_augFaceCount {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {D : ℕ} (hK : K.faces.Finite) (hD : ∀ σ ∈ K, σ.card ≤ D) (s : ℕ) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.augFaceCount s =
      ∑ u ∈ Finset.range (D + 1), s.factorial * u.stirlingSecond s * K.augFaceCount u := by
  classical
  rcases s with _ | m
  · rw [PreAbstractSimplicialComplex.augFaceCount_zero, Finset.sum_range_succ']
    simp
  · rw [PreAbstractSimplicialComplex.augFaceCount_succ]
    have hsd_fin := barycentricSubdivision_faces_finite hK
    rw [PreAbstractSimplicialComplex.faceCount_eq_card_filter hsd_fin m]
    let topOf : Finset (TauCeti.SetLike.Face K) → Finset ι := fun ρ ↦ ρ.biUnion Subtype.val
    let F := hsd_fin.toFinset.filter fun ρ ↦ ρ.card = m + 1
    have hmaps : ∀ ρ ∈ F, topOf ρ ∈ hK.toFinset := by
      intro ρ hρ
      have hρmem : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K :=
        (hsd_fin.mem_toFinset.mp (Finset.mem_filter.mp hρ).1)
      obtain ⟨σmax, hσmax, hsub⟩ := biUnion_mem_of_mem_barycentricSubdivision hρmem
      have hbi : topOf ρ = σmax.1 := by
        apply Finset.Subset.antisymm
        · exact Finset.biUnion_subset.mpr hsub
        · exact Finset.subset_biUnion_of_mem Subtype.val hσmax
      rw [hbi]
      exact hK.mem_toFinset.mpr σmax.2
    change F.card = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ σ ∈ hK.toFinset,
        (F.filter fun ρ ↦ topOf ρ = σ).card =
          (m + 1).factorial * σ.card.stirlingSecond (m + 1) := by
      intro σ hσ
      have hσK : σ ∈ K := hK.mem_toFinset.mp hσ
      rw [← card_topChainFinset_succ σ m]
      refine Finset.card_bij (fun ρ _ ↦ ρ.image Subtype.val)
        (fun ρ hρ ↦ ?_) (fun ρ₁ _ ρ₂ _ h ↦ ?_) (fun C hC ↦ ?_)
      · obtain ⟨hρF, htop⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρsd0, hρcard⟩ := Finset.mem_filter.mp hρF
        have hρsd : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K :=
          hsd_fin.mem_toFinset.mp hρsd0
        obtain ⟨σmax, hσmax, hsub⟩ := biUnion_mem_of_mem_barycentricSubdivision hρsd
        have hbi : σmax.1 = σ := by
          rw [← htop]
          exact Finset.Subset.antisymm
            (Finset.subset_biUnion_of_mem Subtype.val hσmax)
            (Finset.biUnion_subset.mpr hsub)
        have hinj : Set.InjOn (Subtype.val : TauCeti.SetLike.Face K → Finset ι) ↑ρ :=
          fun _ _ _ _ h ↦ Subtype.ext h
        rw [mem_topChainFinset_iff]
        refine ⟨by rw [Finset.card_image_of_injOn hinj, hρcard], ?_, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨σmax, hσmax, hbi⟩
        · intro τ hτ
          obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.mp hτ
          exact ⟨K.isRelLowerSet_faces.prop_of_mem τ₀.2, hbi ▸ hsub τ₀ hτ₀⟩
        · intro τ₁ hτ₁ τ₂ hτ₂
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hτ₁
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hτ₂
          exact TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
            hρsd ha hb
      · ext x
        have hx := Finset.ext_iff.mp h x.1
        constructor
        · intro hx1
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hx.mp (Finset.mem_image.mpr ⟨x, hx1, rfl⟩))
          exact Subtype.ext hyx ▸ hy
        · intro hx2
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hx.mpr (Finset.mem_image.mpr ⟨x, hx2, rfl⟩))
          exact Subtype.ext hyx ▸ hy
      · rw [mem_topChainFinset_iff] at hC
        obtain ⟨hCcard, hσC, hCne, hCch⟩ := hC
        let mkFace : { τ : Finset ι // τ ∈ C } → TauCeti.SetLike.Face K := fun τ ↦
          ⟨τ.1, K.isRelLowerSet_faces.mem_of_le hσK (hCne τ.1 τ.2).2 (hCne τ.1 τ.2).1⟩
        let ρ : Finset (TauCeti.SetLike.Face K) :=
          C.attach.map ⟨mkFace, fun _ _ hab ↦
            Subtype.ext (congrArg (Subtype.val : TauCeti.SetLike.Face K → Finset ι) hab)⟩
        have hρ_mem : ∀ x : TauCeti.SetLike.Face K, x ∈ ρ ↔ x.1 ∈ C := by
          intro x
          simp only [ρ, mkFace, Finset.mem_map, Finset.mem_attach, true_and]
          exact ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ τ.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
        have hρsd : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K := by
          rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
          refine ⟨⟨⟨σ, hσK⟩, (hρ_mem _).mpr hσC⟩, fun a ha b hb ↦ ?_⟩
          exact hCch a.1 ((hρ_mem a).mp ha) b.1 ((hρ_mem b).mp hb)
        have hρcard : ρ.card = m + 1 := by
          simp [ρ, hCcard]
        have htop : topOf ρ = σ := by
          apply Finset.Subset.antisymm
          · refine Finset.biUnion_subset.mpr fun x hx ↦ ?_
            exact (hCne x.1 ((hρ_mem x).mp hx)).2
          · exact Finset.subset_biUnion_of_mem Subtype.val ((hρ_mem ⟨σ, hσK⟩).mpr hσC)
        refine ⟨ρ, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hsd_fin.mem_toFinset.mpr hρsd, hρcard⟩, htop⟩, ?_⟩
        ext τ
        simp only [Finset.mem_image]
        exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (hρ_mem x).mp hx,
          fun hτ ↦ ⟨⟨τ, K.isRelLowerSet_faces.mem_of_le hσK (hCne τ hτ).2 (hCne τ hτ).1⟩,
            (hρ_mem _).mpr hτ, rfl⟩⟩
    rw [Finset.sum_congr rfl hfiber]
    let A : Finset (Finset ι) := insert ∅ hK.toFinset
    have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := by
      intro σ
      simp [A, Set.Finite.mem_toFinset]
      rfl
    have hsumA := PreAbstractSimplicialComplex.sum_augFaces_eq_sum_range hA hD
      (fun u ↦ (m + 1).factorial * u.stirlingSecond (m + 1))
    simp only [smul_eq_mul] at hsumA
    rw [Finset.sum_insert (fun h0 ↦ Finset.notMem_empty _
      (K.isRelLowerSet_faces.prop_of_mem (hK.mem_toFinset.mp h0)).choose_spec)] at hsumA
    simp only [Finset.card_empty, Nat.stirlingSecond_zero_succ, mul_zero, zero_add] at hsumA
    rw [hsumA]
    refine Finset.sum_congr rfl fun u _ ↦ by ring

private lemma sum_range_choose_sub :
    ∀ {N m : ℕ}, m ≤ N →
      ∑ t ∈ Finset.range (m + 1), (N - t).choose (m - t) = (N + 1).choose m
  | _, 0, _ => by simp
  | 0, _ + 1, hm => by omega
  | N + 1, m + 1, hm => by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hrec : ∑ k ∈ Finset.range (m + 1), (N + 1 - (k + 1)).choose (m + 1 - (k + 1)) =
        (N + 1).choose m := by
      simpa only [Nat.succ_sub_succ_eq_sub] using sum_range_choose_sub (Nat.le_of_succ_le_succ hm)
    rw [hrec, Nat.choose_succ_succ (N + 1) m, add_comm]

private lemma sum_Ico_choose_sub {d j u : ℕ} (hju : j ≤ u) (hud : u < d) :
    ∑ k ∈ Finset.Ico j (u + 1), (d - 1 - k).choose (u - k) = (d - j).choose (u - j) := by
  have hbij : ∑ k ∈ Finset.Ico j (u + 1), (d - 1 - k).choose (u - k) =
      ∑ t ∈ Finset.range (u - j + 1), (d - 1 - j - t).choose (u - j - t) := by
    refine Finset.sum_bij (fun k _ ↦ k - j)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun t ht ↦ ⟨j + t, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at ht; omega), by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have h1 : d - 1 - k = d - 1 - j - (k - j) := by omega
        have h2 : u - k = u - j - (k - j) := by omega
        rw [h1, h2])
  rw [hbij, sum_range_choose_sub (by omega : u - j ≤ d - 1 - j)]
  have hd : d - 1 - j + 1 = d - j := by omega
  rw [hd]

private lemma sum_choose_mul_stirlingSecond :
    ∀ (d s : ℕ), ∑ u ∈ Finset.range d, d.choose u * u.stirlingSecond s =
      (s + 1) * d.stirlingSecond (s + 1)
  | 0, s => by simp
  | d + 1, 0 => by
    rw [Finset.sum_range_succ']
    simp [Nat.stirlingSecond_one_right]
  | d + 1, r + 1 => by
    rw [Finset.sum_range_succ']
    have hchoose : ∀ u ∈ Finset.range d,
        (d + 1).choose (u + 1) * (u + 1).stirlingSecond (r + 1) =
          d.choose (u + 1) * (u + 1).stirlingSecond (r + 1) +
            d.choose u * (u + 1).stirlingSecond (r + 1) := by
      intro u _
      rw [Nat.choose_succ_succ, add_mul, add_comm]
    rw [Finset.sum_congr rfl hchoose, Finset.sum_add_distrib]
    have hpart1 : (∑ x ∈ Finset.range d, d.choose (x + 1) * (x + 1).stirlingSecond (r + 1)) +
        (d + 1).choose 0 * (0 : ℕ).stirlingSecond (r + 1) =
        d.stirlingSecond (r + 1) + (r + 2) * d.stirlingSecond (r + 2) := by
      have hfull : ∑ u ∈ Finset.range (d + 1), d.choose u * u.stirlingSecond (r + 1) =
          (∑ x ∈ Finset.range d, d.choose (x + 1) * (x + 1).stirlingSecond (r + 1)) +
            d.choose 0 * (0 : ℕ).stirlingSecond (r + 1) := Finset.sum_range_succ' _ d
      have hfull2 : ∑ u ∈ Finset.range (d + 1), d.choose u * u.stirlingSecond (r + 1) =
          (∑ u ∈ Finset.range d, d.choose u * u.stirlingSecond (r + 1)) +
            d.choose d * d.stirlingSecond (r + 1) := Finset.sum_range_succ _ d
      rw [Nat.choose_zero_right] at hfull ⊢
      rw [← hfull, hfull2, sum_choose_mul_stirlingSecond d (r + 1), Nat.choose_self, one_mul,
        add_comm]
    have hrew : (∑ x ∈ Finset.range d, d.choose (x + 1) * (x + 1).stirlingSecond (r + 1) +
        ∑ x ∈ Finset.range d, d.choose x * (x + 1).stirlingSecond (r + 1)) +
        (d + 1).choose 0 * (0 : ℕ).stirlingSecond (r + 1) =
        ((∑ x ∈ Finset.range d, d.choose (x + 1) * (x + 1).stirlingSecond (r + 1)) +
          (d + 1).choose 0 * (0 : ℕ).stirlingSecond (r + 1)) +
        ∑ x ∈ Finset.range d, d.choose x * (x + 1).stirlingSecond (r + 1) := by omega
    rw [hrew, hpart1]
    have hstirl : ∀ x ∈ Finset.range d,
        d.choose x * (x + 1).stirlingSecond (r + 1) =
          (r + 1) * (d.choose x * x.stirlingSecond (r + 1)) +
            d.choose x * x.stirlingSecond r := by
      intro x _
      rw [Nat.stirlingSecond_succ_succ]
      ring
    rw [Finset.sum_congr rfl hstirl, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_choose_mul_stirlingSecond d (r + 1), sum_choose_mul_stirlingSecond d r,
      Nat.stirlingSecond_succ_succ d (r + 1)]
    ring

/-- Auxiliary Stirling–binomial sum
`W(d, s, j) = ∑_{u = j}^{d - 1} s! S(u, s) \binom{d - 1 - j}{u - j}`. -/
private def worpitzkyRHS (d s j : ℕ) : ℕ :=
  ∑ u ∈ Finset.Ico j d, s.factorial * u.stirlingSecond s * (d - 1 - j).choose (u - j)

private lemma worpitzkyRHS_zero_mid {d j : ℕ} (hj : j < d) :
    worpitzkyRHS d 0 j = if j = 0 then 1 else 0 := by
  rw [worpitzkyRHS]
  split_ifs with hj0
  · subst hj0
    have hico : Finset.Ico 0 d = insert 0 (Finset.Ico 1 d) := by
      ext u
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico, Finset.sum_insert (by simp)]
    have hrest : ∑ u ∈ Finset.Ico 1 d,
        (0 : ℕ).factorial * u.stirlingSecond 0 * (d - 1 - 0).choose (u - 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_Ico] at hu
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
      simp
    rw [hrest]
    simp
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_Ico] at hu
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    simp

private lemma sum_Ico_worpitzkyRHS (d s j : ℕ) :
    ∑ k ∈ Finset.Ico j d, worpitzkyRHS d s k =
      ∑ u ∈ Finset.Ico j d, s.factorial * u.stirlingSecond s * (d - j).choose (u - j) := by
  simp only [worpitzkyRHS]
  have h1 : ∑ k ∈ Finset.Ico j d,
      ∑ u ∈ Finset.Ico k d, s.factorial * u.stirlingSecond s * (d - 1 - k).choose (u - k) =
      ∑ k ∈ Finset.Ico j d, ∑ u ∈ Finset.Ico j d,
        if k ≤ u then s.factorial * u.stirlingSecond s * (d - 1 - k).choose (u - k) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp only [Finset.mem_Ico, Finset.mem_filter]
    omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_Ico] at hu
  have h2 : (∑ k ∈ Finset.Ico j d,
      if k ≤ u then s.factorial * u.stirlingSecond s * (d - 1 - k).choose (u - k) else 0) =
      ∑ k ∈ Finset.Ico j (u + 1),
        s.factorial * u.stirlingSecond s * (d - 1 - k).choose (u - k) := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [h2, ← Finset.mul_sum, sum_Ico_choose_sub hu.1 hu.2]

private lemma sum_range_worpitzkyRHS (d s : ℕ) :
    ∑ k ∈ Finset.range d, worpitzkyRHS d s k =
      (s + 1).factorial * d.stirlingSecond (s + 1) := by
  have hico : Finset.range d = Finset.Ico 0 d := by
    ext k
    simp
  rw [hico, sum_Ico_worpitzkyRHS, ← hico]
  simp only [Nat.sub_zero]
  have hmul : ∑ u ∈ Finset.range d, s.factorial * u.stirlingSecond s * d.choose u =
      s.factorial * ∑ u ∈ Finset.range d, d.choose u * u.stirlingSecond s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hmul, sum_choose_mul_stirlingSecond, Nat.factorial_succ]
  ring

private lemma worpitzkyRHS_succ_succ {d : ℕ} (s : ℕ) {j : ℕ} (hj : j < d + 1) :
    worpitzkyRHS (d + 1) (s + 1) j =
      ∑ k ∈ Finset.range d, worpitzkyRHS d s k +
        ∑ k ∈ Finset.Ico j d, worpitzkyRHS d (s + 1) k := by
  rw [sum_range_worpitzkyRHS, sum_Ico_worpitzkyRHS, worpitzkyRHS]
  simp only [Nat.add_sub_cancel]
  have hsplit : Finset.Ico j (d + 1) = insert d (Finset.Ico j d) := by
    ext u
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.choose_self, mul_one]

/-- **Refined Worpitzky identity**: for every `d ≥ 1`, `s : ℕ`, and `j < d`,
`∑_{i = 0}^s \binom{d - 1 - i}{s - i} A(d, i, j) =
 ∑_{u = j}^{d - 1} s! S(u, s) \binom{d - 1 - j}{u - j}`. -/
theorem sum_choose_mul_refinedEulerianNumber {d : ℕ} (hd : 1 ≤ d) (s : ℕ) {j : ℕ} (hj : j < d) :
    ∑ i ∈ Finset.range (s + 1), (d - 1 - i).choose (s - i) * d.refinedEulerianNumber i j =
      ∑ u ∈ Finset.Ico j d, s.factorial * u.stirlingSecond s * (d - 1 - j).choose (u - j) := by
  change _ = worpitzkyRHS d s j
  induction d generalizing s j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [worpitzkyRHS]
      have hico : Finset.Ico 0 1 = {0} := by decide
      rw [hico, Finset.sum_singleton]
      rcases s with _ | s'
      · simp
      · simp only [Nat.stirlingSecond_zero_succ, mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Nat.refinedEulerianNumber_one]
        split_ifs with hi0
        · obtain ⟨rfl, _⟩ := hi0
          simp
        · simp
    · have hm1 : 1 ≤ m := by omega
      rcases s with _ | s'
      · simp [Nat.refinedEulerianNumber_zero_left (by omega : 1 ≤ m + 1), worpitzkyRHS_zero_mid hj]
      · rw [worpitzkyRHS_succ_succ s' hj]
        have hexp : ∀ i ∈ Finset.range (s' + 2),
            (m + 1 - 1 - i).choose (s' + 1 - i) * (m + 1).refinedEulerianNumber i j =
              (if 1 ≤ i then ∑ k ∈ Finset.range j,
                (m - i).choose (s' + 1 - i) * m.refinedEulerianNumber (i - 1) k else 0) +
              ∑ k ∈ Finset.Ico j m,
                ((m - 1 - i).choose (s' + 1 - i) +
                  if i ≤ s' then (m - 1 - i).choose (s' - i) else 0) *
                  m.refinedEulerianNumber i k := by
          intro i hi
          rw [Nat.add_sub_cancel, Nat.refinedEulerianNumber_succ hm1 i hj, mul_add]
          congr 1
          · split_ifs with hi1
            · rw [Finset.mul_sum]
            · rw [mul_zero]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases him : i < m
            · by_cases his : i ≤ s'
              · have hm_split : m - i = (m - 1 - i) + 1 := by omega
                have hs_split : s' + 1 - i = (s' - i) + 1 := by omega
                rw [ite_eq_left_iff.mpr fun h ↦ absurd his h, hm_split, hs_split,
                  Nat.choose_succ_succ, add_comm]
              · have his1 : i = s' + 1 := by rw [Finset.mem_range] at hi; omega
                subst his1
                simp
            · rw [Nat.refinedEulerianNumber_eq_zero_of_le_left (not_lt.mp him), mul_zero,
                mul_zero]
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
        have hfirst : (∑ i ∈ Finset.range (s' + 2),
            if 1 ≤ i then ∑ k ∈ Finset.range j,
              (m - i).choose (s' + 1 - i) * m.refinedEulerianNumber (i - 1) k else 0) =
            ∑ k ∈ Finset.range j, worpitzkyRHS m s' k := by
          rw [Finset.sum_range_succ']
          simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, add_zero, Nat.le_add_left,
            Nat.add_sub_cancel]
          have hshift : ∀ r ∈ Finset.range (s' + 1),
              (∑ k ∈ Finset.range j,
                (m - (r + 1)).choose (s' + 1 - (r + 1)) * m.refinedEulerianNumber r k) =
              ∑ k ∈ Finset.range j,
                (m - 1 - r).choose (s' - r) * m.refinedEulerianNumber r k := by
            intro r _
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hm_eq : m - (r + 1) = m - 1 - r := by omega
            have hs_eq : s' + 1 - (r + 1) = s' - r := by omega
            rw [hm_eq, hs_eq]
          rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact ih hm1 s' (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp hj))
        have hsecond : (∑ i ∈ Finset.range (s' + 2), ∑ k ∈ Finset.Ico j m,
            ((m - 1 - i).choose (s' + 1 - i) +
              if i ≤ s' then (m - 1 - i).choose (s' - i) else 0) *
              m.refinedEulerianNumber i k) =
            ∑ k ∈ Finset.Ico j m, worpitzkyRHS m (s' + 1) k +
              ∑ k ∈ Finset.Ico j m, worpitzkyRHS m s' k := by
          rw [Finset.sum_comm]
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k hk ↦ ih hm1 (s' + 1) (Finset.mem_Ico.mp hk).2
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.sum_range_succ]
            simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
            have hite : ∀ i ∈ Finset.range (s' + 1),
                (if i ≤ s' then (m - 1 - i).choose (s' - i) else 0) *
                  m.refinedEulerianNumber i k =
                (m - 1 - i).choose (s' - i) * m.refinedEulerianNumber i k := by
              intro i hi
              rw [ite_eq_left_iff.mpr fun h ↦
                absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h]
            rw [Finset.sum_congr rfl hite, ih hm1 s' (Finset.mem_Ico.mp hk).2]
        rw [hfirst, hsecond]
        have hunion : Finset.range m = Finset.range j ∪ Finset.Ico j m := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range j) (Finset.Ico j m) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rw [Finset.mem_range] at hk1
          rw [Finset.mem_Ico] at hk2
          omega
        rw [hunion, Finset.sum_union hdisj]
        omega

/-- Signed binomial inversion for `sum_choose_mul_refinedEulerianNumber`: expresses `A(d, i, j)`
over `ℤ` as a double Stirling–binomial sum for `i < d` and `j < d`. -/
theorem refinedEulerianNumber_eq_sum_stirlingSecond {d i j : ℕ} (hi : i < d) (hj : j < d) :
    (d.refinedEulerianNumber i j : ℤ) =
      ∑ s ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
          ∑ u ∈ Finset.Ico j d,
            (s.factorial * u.stirlingSecond s : ℤ) * ((d - 1 - j).choose (u - j) : ℤ) := by
  have hd : 1 ≤ d := by omega
  have hworp : ∀ s ∈ Finset.range (i + 1),
      (∑ u ∈ Finset.Ico j d,
        (s.factorial * u.stirlingSecond s : ℤ) * ((d - 1 - j).choose (u - j) : ℤ)) =
      ∑ r ∈ Finset.range (s + 1),
        ((d - 1 - r).choose (s - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ) := by
    intro s _
    have hnat := sum_choose_mul_refinedEulerianNumber hd s hj
    exact_mod_cast hnat.symm
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [hworp s hs]]
  have hrew : (∑ s ∈ Finset.range (i + 1),
      ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
        ∑ r ∈ Finset.range (s + 1),
          ((d - 1 - r).choose (s - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)) =
      ∑ s ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (i + 1),
        if r ≤ s then
          (-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ) *
            ((d - 1 - r).choose (s - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)
        else 0 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hflt : (Finset.range (i + 1)).filter (fun r ↦ r ≤ s) = Finset.range (s + 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      have hsle : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      omega
    rw [hflt]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrew, Finset.sum_comm]
  have hdiag : ∀ r ∈ Finset.range (i + 1),
      (∑ s ∈ Finset.range (i + 1),
        if r ≤ s then
          (-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ) *
            ((d - 1 - r).choose (s - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)
        else 0) =
      if r = i then (d.refinedEulerianNumber i j : ℤ) else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hbij : (∑ s ∈ Finset.range (i + 1),
        if r ≤ s then
          (-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ) *
            ((d - 1 - r).choose (s - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)
        else 0) =
        ∑ t ∈ Finset.range (i - r + 1),
          ((-1 : ℤ) ^ (i - r - t) * ((i - r).choose t : ℤ)) *
            (((d - 1 - r).choose (i - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ ↦ s - r)
        (fun s hs ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hs
          exact Finset.mem_range.mpr (by omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          rw [Finset.mem_filter] at hs₁ hs₂
          omega)
        (fun t ht ↦ ⟨r + t, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega), Nat.le_add_right r t⟩,
          Nat.add_sub_cancel_left r t⟩)
        (fun s hs ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hs
          have hrs : r ≤ s := hs.2
          have hsi : s ≤ i := Nat.lt_succ_iff.mp hs.1
          have hchoose : (d - 1 - r).choose (i - r) * (i - r).choose (s - r) =
              (d - 1 - r).choose (s - r) * (d - 1 - s).choose (i - s) := by
            have hc := Nat.choose_mul (n := d - 1 - r) (k := i - r) (s := s - r) (by omega)
            have h1 : d - 1 - r - (s - r) = d - 1 - s := by omega
            have h2 : i - r - (s - r) = i - s := by omega
            rw [h1, h2] at hc
            exact hc
          have hchooseZ : ((d - 1 - r).choose (i - r) : ℤ) * ((i - r).choose (s - r) : ℤ) =
              ((d - 1 - r).choose (s - r) : ℤ) * ((d - 1 - s).choose (i - s) : ℤ) := by
            exact_mod_cast hchoose
          have hpow : (-1 : ℤ) ^ (i - s) = (-1 : ℤ) ^ (i - r - (s - r)) := by
            congr 1
            omega
          calc
            (-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ) *
                ((d - 1 - r).choose (s - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)
                = (-1 : ℤ) ^ (i - r - (s - r)) *
                    (((d - 1 - r).choose (s - r) : ℤ) * ((d - 1 - s).choose (i - s) : ℤ)) *
                    (d.refinedEulerianNumber r j : ℤ) := by rw [hpow]; ring
            _ = ((-1 : ℤ) ^ (i - r - (s - r)) * ((i - r).choose (s - r) : ℤ)) *
                    (((d - 1 - r).choose (i - r) : ℤ) * (d.refinedEulerianNumber r j : ℤ)) := by
                  rw [← hchooseZ]; ring)
    rw [hbij, ← Finset.sum_mul]
    have halt : (∑ t ∈ Finset.range (i - r + 1), (-1 : ℤ) ^ (i - r - t) * ((i - r).choose t : ℤ)) =
        if r = i then 1 else 0 := by
      have hflip : (∑ t ∈ Finset.range (i - r + 1),
          (-1 : ℤ) ^ (i - r - t) * ((i - r).choose t : ℤ)) =
          ∑ m ∈ Finset.range (i - r + 1), (-1 : ℤ) ^ m * ((i - r).choose m : ℤ) := by
        refine Finset.sum_bij (fun t _ ↦ i - r - t)
          (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega))
          (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_range] at ht₁ ht₂; omega)
          (fun m hm ↦ ⟨i - r - m, Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega),
            by rw [Finset.mem_range] at hm; omega⟩)
          (fun t ht ↦ by
            rw [Finset.mem_range] at ht
            rw [Nat.choose_symm (by omega : t ≤ i - r)])
      rw [hflip, Int.alternating_sum_range_choose]
      split_ifs <;> omega
    rw [halt]
    split_ifs with hri_eq
    · subst hri_eq
      simp
    · simp
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
  simp

/-- Exact Stirling–binomial matrix factorization of `Nat.refinedEulerianMatrix ℝ d`:
for all `i, j : Fin d`, `A(d, i, j)` equals the `(i, j)`-entry of the triple product of the
binomial alternating matrix, the ordered Stirling matrix `s! S(u, s)`, and the upper/lower
triangular binomial matrix. -/
theorem refinedEulerianMatrix_apply_eq_sum (d : ℕ) (i j : Fin d) :
    Nat.refinedEulerianMatrix ℝ d i j =
      ∑ s : Fin d, ∑ u : Fin d,
        (if s ≤ i then (-1 : ℝ) ^ (i.val - s.val) * ((d - 1 - s.val).choose (i.val - s.val) : ℝ)
          else 0) *
        (s.val.factorial * u.val.stirlingSecond s.val : ℝ) *
        (if j ≤ u then ((d - 1 - j.val).choose (u.val - j.val) : ℝ) else 0) := by
  rw [Nat.refinedEulerianMatrix_apply]
  have hZ := refinedEulerianNumber_eq_sum_stirlingSecond i.isLt j.isLt
  have hR : (d.refinedEulerianNumber i.val j.val : ℝ) =
      ∑ s ∈ Finset.range (i.val + 1),
        ((-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)) *
          ∑ u ∈ Finset.Ico j.val d,
            (s.factorial * u.stirlingSecond s : ℝ) * ((d - 1 - j.val).choose (u - j.val) : ℝ) := by
    exact_mod_cast hZ
  rw [hR]
  have hfin_s : (∑ s : Fin d, ∑ u : Fin d,
      (if s ≤ i then (-1 : ℝ) ^ (i.val - s.val) * ((d - 1 - s.val).choose (i.val - s.val) : ℝ)
        else 0) *
      (s.val.factorial * u.val.stirlingSecond s.val : ℝ) *
      (if j ≤ u then ((d - 1 - j.val).choose (u.val - j.val) : ℝ) else 0)) =
      ∑ s ∈ Finset.range d, ∑ u ∈ Finset.range d,
        (if s ≤ i.val then (-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)
          else 0) *
        (s.factorial * u.stirlingSecond s : ℝ) *
        (if j.val ≤ u then ((d - 1 - j.val).choose (u - j.val) : ℝ) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hfin_s]
  have hs_sub : (∑ s ∈ Finset.range d, ∑ u ∈ Finset.range d,
      (if s ≤ i.val then (-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)
        else 0) *
      (s.factorial * u.stirlingSecond s : ℝ) *
      (if j.val ≤ u then ((d - 1 - j.val).choose (u - j.val) : ℝ) else 0)) =
      ∑ s ∈ Finset.range (i.val + 1), ∑ u ∈ Finset.range d,
        ((-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)) *
        (s.factorial * u.stirlingSecond s : ℝ) *
        (if j.val ≤ u then ((d - 1 - j.val).choose (u - j.val) : ℝ) else 0) := by
    have hrewrite : (∑ s ∈ Finset.range d, ∑ u ∈ Finset.range d,
        (if s ≤ i.val then (-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)
          else 0) *
        (s.factorial * u.stirlingSecond s : ℝ) *
        (if j.val ≤ u then ((d - 1 - j.val).choose (u - j.val) : ℝ) else 0)) =
        ∑ s ∈ Finset.range d, if s ≤ i.val then ∑ u ∈ Finset.range d,
          ((-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)) *
          (s.factorial * u.stirlingSecond s : ℝ) *
          (if j.val ≤ u then ((d - 1 - j.val).choose (u - j.val) : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hsi
      · rfl
      · simp
    rw [hrewrite, ← Finset.sum_filter]
    have hflt : (Finset.range d).filter (fun s ↦ s ≤ i.val) = Finset.range (i.val + 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      have hid := i.isLt
      omega
    rw [hflt]
  rw [hs_sub]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  have hrewrite_u : (∑ u ∈ Finset.range d,
      ((-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)) *
        (s.factorial * u.stirlingSecond s : ℝ) *
        if j.val ≤ u then ((d - 1 - j.val).choose (u - j.val) : ℝ) else 0) =
      ∑ u ∈ Finset.range d, if j.val ≤ u then
        ((-1 : ℝ) ^ (i.val - s) * ((d - 1 - s).choose (i.val - s) : ℝ)) *
          ((s.factorial * u.stirlingSecond s : ℝ) * ((d - 1 - j.val).choose (u - j.val) : ℝ))
      else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hju
    · ring
    · simp
  rw [hrewrite_u, ← Finset.sum_filter]
  have hflt_u : (Finset.range d).filter (fun u ↦ j.val ≤ u) = Finset.Ico j.val d := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hflt_u]

/-- **Lemma 3.1 (`\label{baryh}`, scalar entrywise form over `ℤ`)**: for any `d ≥ 1`, any finite
simplicial precomplex `K` of face cardinality at most `d - 1`, and any `i < d`,
`h_i(\mathrm{sd}(K), d - 1) = ∑_{j = 0}^{d - 1} A(d, i, j) h_j(K, d - 1)`. -/
theorem barycentricSubdivision_hNumber_eq_sum {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d - 1) {i : ℕ} (hi : i < d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.hNumber (d - 1) i =
      ∑ j ∈ Finset.range d, (d.refinedEulerianNumber i j : ℤ) * K.hNumber (d - 1) j := by
  have hsd_fin := barycentricSubdivision_faces_finite hK
  have hsd_bound : ∀ ρ ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex, ρ.card ≤ d - 1 := fun ρ hρ ↦
    TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision hd hρ
  rw [PreAbstractSimplicialComplex.hNumber_eq_sum (by omega : i ≤ d - 1)]
  have hexp : ∀ s ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ) *
        ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex.augFaceCount s : ℤ) =
      ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
        ∑ u ∈ Finset.range d,
          (s.factorial * u.stirlingSecond s : ℤ) *
            ∑ j ∈ Finset.range (u + 1), ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j := by
    intro s _
    have hsd_aug : ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.augFaceCount s : ℤ) =
        ∑ u ∈ Finset.range (d - 1 + 1),
          (s.factorial * u.stirlingSecond s : ℤ) * (K.augFaceCount u : ℤ) := by
      exact_mod_cast barycentricSubdivision_augFaceCount hK hd s
    have hdr : d - 1 + 1 = d := by omega
    have hexp1 : ∀ u ∈ Finset.range d,
        (s.factorial * u.stirlingSecond s : ℤ) * (K.augFaceCount u : ℤ) =
          (s.factorial * u.stirlingSecond s : ℤ) *
            ∑ j ∈ Finset.range (u + 1), ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j := by
      intro u hu
      have hu_le : u ≤ d - 1 := by rw [Finset.mem_range] at hu; omega
      rw [PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber hu_le]
    rw [hsd_aug, hdr]
    congr 1
    exact Finset.sum_congr rfl hexp1
  rw [Finset.sum_congr rfl hexp]
  have hswap1 : (∑ s ∈ Finset.range (i + 1),
      ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
        ∑ u ∈ Finset.range d,
          (s.factorial * u.stirlingSecond s : ℤ) *
            ∑ j ∈ Finset.range (u + 1),
              ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j) =
      ∑ s ∈ Finset.range (i + 1), ∑ u ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if j ≤ u then
          ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
            (s.factorial * u.stirlingSecond s : ℤ) *
            ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j
        else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mul_sum]
    have hflt : (Finset.range d).filter (fun j ↦ j ≤ u) = Finset.range (u + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hud := Finset.mem_range.mp hu
      omega
    have hrewrite : (∑ j ∈ Finset.range d,
        if j ≤ u then
          ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
            (s.factorial * u.stirlingSecond s : ℤ) *
            ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j
        else 0) =
        ∑ j ∈ Finset.range (u + 1),
          ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
            (s.factorial * u.stirlingSecond s : ℤ) *
            ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j := by
      rw [← hflt, Finset.sum_filter]
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap1]
  have hcomm : (∑ s ∈ Finset.range (i + 1), ∑ u ∈ Finset.range d, ∑ j ∈ Finset.range d,
      if j ≤ u then
        ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
          (s.factorial * u.stirlingSecond s : ℤ) *
          ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j
      else 0) =
      ∑ j ∈ Finset.range d,
        (∑ s ∈ Finset.range (i + 1),
          ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
            ∑ u ∈ Finset.Ico j d,
              (s.factorial * u.stirlingSecond s : ℤ) * ((d - 1 - j).choose (u - j) : ℤ)) *
          K.hNumber (d - 1) j := by
    rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    have hflt : (Finset.range d).filter (fun u ↦ j ≤ u) = Finset.Ico j d := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hrewrite : (∑ u ∈ Finset.range d,
        if j ≤ u then
          ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
            (s.factorial * u.stirlingSecond s : ℤ) *
            ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j
        else 0) =
        ∑ u ∈ Finset.Ico j d,
          ((-1 : ℤ) ^ (i - s) * ((d - 1 - s).choose (i - s) : ℤ)) *
            (s.factorial * u.stirlingSecond s : ℤ) *
            ((d - 1 - j).choose (u - j) : ℤ) * K.hNumber (d - 1) j := by
      rw [← hflt, Finset.sum_filter]
    rw [hrewrite]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hcomm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← refinedEulerianNumber_eq_sum_stirlingSecond hi (Finset.mem_range.mp hj)]

/-- **Lemma 3.1 (`\label{baryh}`, vector-transformation form over `ℤ`)**: for every `d : ℕ` and
every finite simplicial precomplex `K` with `∀ σ ∈ K, σ.card ≤ d - 1`,
`h^{\mathrm{sd}(K)} = (A(d, i, j))_{0 ≤ i, j < d} *ᵥ h^K`. -/
theorem barycentricSubdivision_hVector_eq_mulVec_int {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (d : ℕ) (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d - 1) :
    (fun i : Fin d ↦ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.hNumber (d - 1) i.val) =
      Nat.refinedEulerianMatrix ℤ d *ᵥ (fun j : Fin d ↦ K.hNumber (d - 1) j.val) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hdot : (∑ x : Fin d, Nat.refinedEulerianMatrix ℤ d i x * K.hNumber (d - 1) x.val) =
      ∑ j ∈ Finset.range d, (d.refinedEulerianNumber i.val j : ℤ) * K.hNumber (d - 1) j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.refinedEulerianMatrix_apply]
  rw [hdot]
  exact barycentricSubdivision_hNumber_eq_sum hK hd i.isLt

/-- **Lemma 3.1 (`\label{baryh}`, real `h`-vector transformation form)**: for every `d : ℕ` and
every finite simplicial precomplex `K` with `∀ σ ∈ K, σ.card ≤ d - 1`,
`h^{\mathrm{sd}(K)} = H_{\mathrm{sd}} \, h^K` in `Fin d → ℝ`, where
`H_{\mathrm{sd}} = Nat.refinedEulerianMatrix ℝ d`. -/
theorem barycentricSubdivision_hVector_eq_mulVec_real {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (d : ℕ) (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d - 1) :
    (fun i : Fin d ↦ (((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.hNumber (d - 1) i.val : ℤ) : ℝ)) =
      Nat.refinedEulerianMatrix ℝ d *ᵥ
        (fun j : Fin d ↦ ((K.hNumber (d - 1) j.val : ℤ) : ℝ)) := by
  ext i
  have hZ := congrFun (barycentricSubdivision_hVector_eq_mulVec_int d hK hd) i
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
    Nat.refinedEulerianMatrix_apply, Int.cast_natCast] at hR ⊢
  exact hR

/-- Benchmark sanity check for Lemma 3.1 on the `(d - 2)`-simplex: its `h`-vector is
`(1, 0, …, 0)`, so its barycentric subdivision has `h`-vector `(A(d, i, 0))_{0 ≤ i < d}`. -/
theorem barycentricSubdivision_top_hNumber_eq_refinedEulerian_zero {d : ℕ} (hd : 1 ≤ d)
    {i : ℕ} (hi : i < d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (⊤ : PreAbstractSimplicialComplex (Fin (d - 1)))).toPreAbstractSimplicialComplex.hNumber
        (d - 1) i = (d.refinedEulerianNumber i 0 : ℤ) := by
  have hK : ((⊤ : PreAbstractSimplicialComplex (Fin (d - 1))).faces).Finite := Set.toFinite _
  have hbound : ∀ σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin (d - 1))), σ.card ≤ d - 1 := by
    intro σ _
    simpa using Finset.card_le_univ σ
  rw [barycentricSubdivision_hNumber_eq_sum hK hbound hi]
  have htop_h : ∀ j : ℕ, j < d →
      (⊤ : PreAbstractSimplicialComplex (Fin (d - 1))).hNumber (d - 1) j =
        if j = 0 then 1 else 0 := by
    intro j hj
    rw [PreAbstractSimplicialComplex.hNumber_eq_sum (by omega : j ≤ d - 1)]
    split_ifs with hj0
    · subst hj0
      simp
    · have haug : ∀ u ∈ Finset.range (j + 1),
          ((⊤ : PreAbstractSimplicialComplex (Fin (d - 1))).augFaceCount u : ℤ) =
            ((d - 1).choose u : ℤ) := by
        intro u _
        rcases u with _ | u'
        · simp
        · rw [PreAbstractSimplicialComplex.augFaceCount_succ,
            PreAbstractSimplicialComplex.faceCount_eq_card_filter hK u']
          have hflt : (hK.toFinset.filter fun σ ↦ σ.card = u' + 1) =
              (Finset.univ : Finset (Fin (d - 1))).powersetCard (u' + 1) := by
            ext σ
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_powersetCard,
              Finset.subset_univ, true_and]
            change (σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin (d - 1))) ∧ σ.card = u' + 1) ↔
              σ.card = u' + 1
            have htop_mem : σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin (d - 1))) ↔ σ.Nonempty := by
              rfl
            rw [htop_mem]
            exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc⟩⟩
          rw [hflt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun u hu ↦ by rw [haug u hu]]
      have halt : (∑ u ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (j - u) * ((d - 1 - u).choose (j - u) : ℤ) * ((d - 1).choose u : ℤ)) =
          ((d - 1).choose j : ℤ) *
            ∑ u ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - u) * (j.choose u : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huj : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hch : (d - 1).choose j * j.choose u = (d - 1).choose u * (d - 1 - u).choose (j - u) :=
          Nat.choose_mul huj
        have hchZ : ((d - 1).choose j : ℤ) * (j.choose u : ℤ) =
            ((d - 1).choose u : ℤ) * ((d - 1 - u).choose (j - u) : ℤ) := by
          exact_mod_cast hch
        calc
          (-1 : ℤ) ^ (j - u) * ((d - 1 - u).choose (j - u) : ℤ) * ((d - 1).choose u : ℤ)
              = (-1 : ℤ) ^ (j - u) *
                  (((d - 1).choose u : ℤ) * ((d - 1 - u).choose (j - u) : ℤ)) := by ring
          _ = ((d - 1).choose j : ℤ) * ((-1 : ℤ) ^ (j - u) * (j.choose u : ℤ)) := by
                rw [← hchZ]; ring
      rw [halt]
      have hflip : (∑ u ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - u) * (j.choose u : ℤ)) =
          ∑ m ∈ Finset.range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) := by
        refine Finset.sum_bij (fun u _ ↦ j - u)
          (fun u hu ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hu; omega))
          (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_range] at hu₁ hu₂; omega)
          (fun m hm ↦ ⟨j - m, Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega),
            by rw [Finset.mem_range] at hm; omega⟩)
          (fun u hu ↦ by rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))])
      rw [hflip, Int.alternating_sum_range_choose_of_ne hj0, mul_zero]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [htop_h j (Finset.mem_range.mp hj)]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hd) h]

end BarycentricHVector


end Papers.arxiv_2404_03500
