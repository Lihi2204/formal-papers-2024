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

public import PaperLib.Dynamics.QuadraticStochastic.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Many-Loci Quadratic Stochastic Operator and Cubic Matrix Representation

This module formalizes Section 1 of B. A. Omirov and U. A. Rozikov, *A many-loci system with
evolution characterized by uncountable linear operators* (`arXiv:2409.19687v1`).

For `m : ℕ` paired loci indexed by `Fin (2 * m)`, each locus `i : Fin m` carries an odd gamete
coordinate `oddIdx i` (corresponding to `2i - 1`) and an even gamete coordinate `evenIdx i`
(corresponding to `2i`). Given an interaction matrix `A : Matrix (Fin m) (Fin m) ℝ`, the
many-loci evolution operator `manyLociOp A` acts on `Fin (2 * m) → ℝ` by quadratic
recombination exchanges between `oddIdx i` and `evenIdx i`, specializing at `m = 2` to the
two-loci Ewens operator `twoLociOp`. When all entries of `A` lie in `[0, 1]`, `manyLociOp A`
preserves the standard simplex (`Set.range fun s : Convexity.StdSimplex ℝ (Fin (2 * m)) =>
⇑s.weights`) and coincides on the simplex with the quadratic stochastic operator
`Dynamics.quadraticMap (manyLociCubic A)` of an explicit symmetric cubic stochastic array.

## Main declarations

* Paired locus coordinates and projections:
  `oddIdx`, `evenIdx`, `oddProj`, `evenProj`, `ext_oddIdx_evenIdx`, `sum_fin_two_mul`.
* Two-loci and many-loci evolution operators:
  `twoLociOp`, `manyLociOp`, `manyLociOp_congr_offDiag`, `manyLociOp_fin_one`,
  `manyLociOp_zero_matrix`, `manyLociOp_zero_row_unchanged`, `manyLociOp_fin_two_eq_twoLociOp`,
  `continuous_manyLociOp`, `sum_manyLociOp`.
* Simplex invariance and cubic stochastic representation:
  `mapsTo_manyLociOp_stdSimplex`, `mapsTo_iterate_manyLociOp_stdSimplex`,
  `mapsTo_twoLociOp_stdSimplex`, `manyLociOp_oddIdx_eq_quadratic`,
  `manyLociOp_evenIdx_eq_quadratic`, `manyLociCubic`, `isCubicStochastic_manyLociCubic`,
  `quadraticMap_manyLociCubic_of_mem_stdSimplex`, `cubicSlice_manyLociCubic_fin_two`.

## Source correspondence

* Section 1.2.2, Eq. (1.3) (lines 309–317):
  `twoLociOp`, `mapsTo_twoLociOp_stdSimplex`.
* Section 1.3, Eq. (1.5) (lines 339–348):
  `manyLociOp`, `manyLociOp_oddIdx`, `manyLociOp_evenIdx`, `manyLociOp_fin_one`,
  `manyLociOp_fin_two_eq_twoLociOp`, `sum_manyLociOp`.
* Section 1.3, Lemma 1 (lines 350–364):
  `mapsTo_manyLociOp_stdSimplex`, `mapsTo_iterate_manyLociOp_stdSimplex`.
* Section 1.3, Remark 1, Eq. (1.8), and `m = 2` matrices `\mathbb{P}_1`–`\mathbb{P}_4`
  (lines 377–415):
  `manyLociOp_oddIdx_eq_quadratic`, `manyLociOp_evenIdx_eq_quadratic`, `manyLociCubic`,
  `isCubicStochastic_manyLociCubic`, `quadraticMap_manyLociCubic_oddIdx`,
  `quadraticMap_manyLociCubic_evenIdx`, `quadraticMap_manyLociCubic_of_mem_stdSimplex`,
  `cubicSlice_manyLociCubic_fin_two`.

## Formalization Notes

* In Section 1.3 (line 385), the dimension upper bound of the cubic matrix
  `\mathbb{P} = (P_{ij,k})_{i,j,k=1}^{2m-1}` is an incidental index-bound typo for `2m` (as shown
  by the `4 × 4` matrices `\mathbb{P}_1, \dots, \mathbb{P}_4` immediately following for `m = 2`).
-/

public section

namespace Papers.arxiv_2409_19687

open Convexity Dynamics Matrix Finset
open scoped Topology

/-! ### 1. Paired Locus Coordinates on `Fin (2 * m)` -/

section PairedCoordinates

/-- The odd-slot index in `Fin (2 * m)` associated with locus `i : Fin m`, representing
`2 * i.val` (corresponding to `2i - 1` in 1-based indexing). -/
def oddIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by omega⟩

/-- The even-slot index in `Fin (2 * m)` associated with locus `i : Fin m`, representing
`2 * i.val + 1` (corresponding to `2i` in 1-based indexing). -/
def evenIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩

theorem oddIdx_def {m : ℕ} (i : Fin m) : oddIdx i = ⟨2 * i.val, by omega⟩ := by rfl
theorem evenIdx_def {m : ℕ} (i : Fin m) : evenIdx i = ⟨2 * i.val + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem oddIdx_val {m : ℕ} (i : Fin m) : (oddIdx i).val = 2 * i.val := by rfl

@[simp, grind =]
theorem evenIdx_val {m : ℕ} (i : Fin m) : (evenIdx i).val = 2 * i.val + 1 := by rfl

private lemma half_oddIdx {m : ℕ} (i : Fin m) :
    (⟨(oddIdx i).val / 2, by omega⟩ : Fin m) = i :=
  Fin.ext (by simp only [oddIdx_val]; omega)

private lemma half_evenIdx {m : ℕ} (i : Fin m) :
    (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i :=
  Fin.ext (by simp only [evenIdx_val]; omega)

/-- `oddIdx` is injective. -/
theorem oddIdx_injective {m : ℕ} : Function.Injective (oddIdx (m := m)) := fun i j hij ↦ by
  ext; have hv := congrArg Fin.val hij; simp only [oddIdx_val] at hv; omega

/-- `evenIdx` is injective. -/
theorem evenIdx_injective {m : ℕ} : Function.Injective (evenIdx (m := m)) := fun i j hij ↦ by
  ext; have hv := congrArg Fin.val hij; simp only [evenIdx_val] at hv; omega

@[simp] theorem oddIdx_inj {m : ℕ} {i j : Fin m} : oddIdx i = oddIdx j ↔ i = j :=
  oddIdx_injective.eq_iff

@[simp] theorem evenIdx_inj {m : ℕ} {i j : Fin m} : evenIdx i = evenIdx j ↔ i = j :=
  evenIdx_injective.eq_iff

@[simp]
theorem oddIdx_ne_evenIdx {m : ℕ} (i j : Fin m) : oddIdx i ≠ evenIdx j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [oddIdx_val, evenIdx_val] at hv; omega

@[simp]
theorem evenIdx_ne_oddIdx {m : ℕ} (i j : Fin m) : evenIdx i ≠ oddIdx j :=
  (oddIdx_ne_evenIdx j i).symm

/-- Every index `k : Fin (2 * m)` is either `oddIdx i` or `evenIdx i` for a locus `i : Fin m`. -/
theorem exists_eq_oddIdx_or_evenIdx {m : ℕ} (k : Fin (2 * m)) :
    (∃ i : Fin m, k = oddIdx i) ∨ (∃ i : Fin m, k = evenIdx i) := by
  by_cases hk : k.val % 2 = 0
  · exact Or.inl ⟨⟨k.val / 2, by omega⟩, Fin.ext (by simp only [oddIdx_val]; omega)⟩
  · exact Or.inr ⟨⟨k.val / 2, by omega⟩, Fin.ext (by simp only [evenIdx_val]; omega)⟩

/-- Extensionality on `Fin (2 * m)` functions via their values at `oddIdx i` and `evenIdx i`. -/
theorem ext_oddIdx_evenIdx {m : ℕ} {α : Type*} {x y : Fin (2 * m) → α}
    (hodd : ∀ i : Fin m, x (oddIdx i) = y (oddIdx i))
    (heven : ∀ i : Fin m, x (evenIdx i) = y (evenIdx i)) : x = y := by
  ext k
  rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hodd i
  · exact heven i

private def pairedFinEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim oddIdx evenIdx
  invFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩ else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv s := by
    rcases s with i | i
    · have hmod : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
      simp only [Sum.elim_inl, hmod, ↓reduceDIte, half_oddIdx]
    · have hmod : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
      simp only [Sum.elim_inr, hmod, ↓reduceDIte, half_evenIdx]
  right_inv k := by
    rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hmod : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
      simp only [hmod, ↓reduceDIte, half_oddIdx, Sum.elim_inl]
    · have hmod : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
      simp only [hmod, ↓reduceDIte, half_evenIdx, Sum.elim_inr]

/-- Summation over `Fin (2 * m)` splits as a sum over locus pairs `f (oddIdx i) + f (evenIdx i)`. -/
theorem sum_fin_two_mul {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * m) → M) :
    ∑ k : Fin (2 * m), f k = ∑ i : Fin m, (f (oddIdx i) + f (evenIdx i)) := by
  rw [← (pairedFinEquiv m).sum_comp]
  simp [pairedFinEquiv, Fintype.sum_sum_type, sum_add_distrib]

/-- Projection onto the odd-indexed coordinates `i ↦ x (oddIdx i)` of a paired locus vector. -/
def oddProj {m : ℕ} {α : Type*} (x : Fin (2 * m) → α) : Fin m → α := fun i ↦ x (oddIdx i)

/-- Projection onto the even-indexed coordinates `i ↦ x (evenIdx i)` of a paired locus vector. -/
def evenProj {m : ℕ} {α : Type*} (x : Fin (2 * m) → α) : Fin m → α := fun i ↦ x (evenIdx i)

theorem oddProj_def {m : ℕ} {α : Type*} (x : Fin (2 * m) → α) :
    oddProj x = fun i ↦ x (oddIdx i) := by rfl

theorem evenProj_def {m : ℕ} {α : Type*} (x : Fin (2 * m) → α) :
    evenProj x = fun i ↦ x (evenIdx i) := by rfl

@[simp, grind =] theorem oddProj_apply {m : ℕ} {α : Type*} (x : Fin (2 * m) → α) (i : Fin m) :
    oddProj x i = x (oddIdx i) := by rfl

@[simp, grind =] theorem evenProj_apply {m : ℕ} {α : Type*} (x : Fin (2 * m) → α) (i : Fin m) :
    evenProj x i = x (evenIdx i) := by rfl

@[fun_prop] theorem continuous_oddProj {m : ℕ} {α : Type*} [TopologicalSpace α] :
    Continuous (oddProj (m := m) (α := α)) := continuous_pi fun i ↦ continuous_apply (oddIdx i)

@[fun_prop] theorem continuous_evenProj {m : ℕ} {α : Type*} [TopologicalSpace α] :
    Continuous (evenProj (m := m) (α := α)) := continuous_pi fun i ↦ continuous_apply (evenIdx i)

end PairedCoordinates

/-! ### 2. Two-Loci Ewens Operator and Many-Loci Evolution Operator -/

section Operators

/-- The two-loci Ewens evolution operator on `Fin 4 → ℝ` with recombination parameters `a, b`. -/
def twoLociOp (a b : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + a * (x 1 * x 2 - x 0 * x 3),
    x 1 - a * (x 1 * x 2 - x 0 * x 3),
    x 2 - b * (x 1 * x 2 - x 0 * x 3),
    x 3 + b * (x 1 * x 2 - x 0 * x 3)]

theorem twoLociOp_def (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLociOp a b x =
      ![x 0 + a * (x 1 * x 2 - x 0 * x 3),
        x 1 - a * (x 1 * x 2 - x 0 * x 3),
        x 2 - b * (x 1 * x 2 - x 0 * x 3),
        x 3 + b * (x 1 * x 2 - x 0 * x 3)] := by rfl

@[simp] theorem twoLociOp_zero (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLociOp a b x 0 = x 0 + a * (x 1 * x 2 - x 0 * x 3) := by rfl
@[simp] theorem twoLociOp_one (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLociOp a b x 1 = x 1 - a * (x 1 * x 2 - x 0 * x 3) := by rfl
@[simp] theorem twoLociOp_two (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLociOp a b x 2 = x 2 - b * (x 1 * x 2 - x 0 * x 3) := by rfl
@[simp] theorem twoLociOp_three (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLociOp a b x 3 = x 3 + b * (x 1 * x 2 - x 0 * x 3) := by rfl

/-- The many-loci quadratic evolution operator `W` on `Fin (2 * m) → ℝ` parameterized by an
interaction matrix `A : Matrix (Fin m) (Fin m) ℝ`. -/
def manyLociOp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ) :
    Fin (2 * m) → ℝ :=
  fun k ↦
    let i : Fin m := ⟨k.val / 2, by omega⟩
    let δ : ℝ := ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j))
    if k.val % 2 = 0 then x (oddIdx i) + δ else x (evenIdx i) - δ

theorem manyLociOp_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ) :
    manyLociOp A x = fun k ↦
      let i : Fin m := ⟨k.val / 2, by omega⟩
      let δ : ℝ :=
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j))
      if k.val % 2 = 0 then x (oddIdx i) + δ else x (evenIdx i) - δ := by rfl

@[simp, grind =]
theorem manyLociOp_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ)
    (i : Fin m) :
    manyLociOp A x (oddIdx i) =
      x (oddIdx i) +
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
  have hmod : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
  rw [manyLociOp_def]; dsimp only
  simp only [hmod, ↓reduceIte, half_oddIdx]

@[simp, grind =]
theorem manyLociOp_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ)
    (i : Fin m) :
    manyLociOp A x (evenIdx i) =
      x (evenIdx i) -
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
  have hmod : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
  rw [manyLociOp_def]; dsimp only
  simp only [hmod, ↓reduceIte, half_evenIdx]

/-- The `j = i` diagonal term vanishes in the odd coordinate of `manyLociOp A x`. -/
theorem manyLociOp_oddIdx_eq_erase {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ)
    (i : Fin m) :
    manyLociOp A x (oddIdx i) =
      x (oddIdx i) +
        ∑ j ∈ univ.erase i,
          A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
  rw [manyLociOp_oddIdx, ← add_sum_erase _ _ (mem_univ i)]; simp [mul_comm]

/-- The `j = i` diagonal term vanishes in the even coordinate of `manyLociOp A x`. -/
theorem manyLociOp_evenIdx_eq_erase {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ)
    (i : Fin m) :
    manyLociOp A x (evenIdx i) =
      x (evenIdx i) -
        ∑ j ∈ univ.erase i,
          A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
  rw [manyLociOp_evenIdx, ← add_sum_erase _ _ (mem_univ i)]; simp [mul_comm]

/-- `manyLociOp A` depends only on the off-diagonal entries of `A`. -/
theorem manyLociOp_congr_offDiag {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAB : ∀ i j, i ≠ j → A i j = B i j) : manyLociOp A = manyLociOp B := by
  funext x
  refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [manyLociOp_oddIdx_eq_erase, manyLociOp_oddIdx_eq_erase]; congr 1
    exact sum_congr rfl fun j hj ↦ by rw [hAB i j (mem_erase.mp hj).1.symm]
  · rw [manyLociOp_evenIdx_eq_erase, manyLociOp_evenIdx_eq_erase]; congr 1
    exact sum_congr rfl fun j hj ↦ by rw [hAB i j (mem_erase.mp hj).1.symm]

/-- For a single locus (`m = 1`), `manyLociOp A` is the identity map on `Fin 2 → ℝ`. -/
theorem manyLociOp_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) : manyLociOp A = id := by
  funext x
  refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i; rw [manyLociOp_oddIdx, Fin.sum_univ_one]; dsimp; ring
  · fin_cases i; rw [manyLociOp_evenIdx, Fin.sum_univ_one]; dsimp; ring

/-- When `A = 0`, `manyLociOp 0` is the identity map on `Fin (2 * m) → ℝ`. -/
@[simp]
theorem manyLociOp_zero_matrix (m : ℕ) : manyLociOp (0 : Matrix (Fin m) (Fin m) ℝ) = id := by
  funext x; refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_) <;> simp

/-- If every off-diagonal entry in row `i₀` of `A` vanishes, then locus `i₀` is fixed pointwise by
`manyLociOp A`. -/
theorem manyLociOp_zero_row_unchanged {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {i₀ : Fin m}
    (hrow : ∀ j ≠ i₀, A i₀ j = 0) (x : Fin (2 * m) → ℝ) :
    manyLociOp A x (oddIdx i₀) = x (oddIdx i₀) ∧
      manyLociOp A x (evenIdx i₀) = x (evenIdx i₀) := by
  have hsum : ∑ j ∈ univ.erase i₀,
      A i₀ j * (x (evenIdx i₀) * x (oddIdx j) - x (oddIdx i₀) * x (evenIdx j)) = 0 :=
    sum_eq_zero fun j hj ↦ by simp [hrow j (mem_erase.mp hj).1]
  rw [manyLociOp_oddIdx_eq_erase, manyLociOp_evenIdx_eq_erase, hsum, add_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- For `m = 2`, `manyLociOp A` coincides with `twoLociOp (A 0 1) (A 1 0)`. -/
theorem manyLociOp_fin_two_eq_twoLociOp {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (ha : A 0 1 = a) (hb : A 1 0 = b) : manyLociOp A = twoLociOp a b := by
  funext x; ext k
  have o0 : oddIdx (0 : Fin 2) = 0 := rfl
  have e0 : evenIdx (0 : Fin 2) = 1 := rfl
  have o1 : oddIdx (1 : Fin 2) = 2 := rfl
  have e1 : evenIdx (1 : Fin 2) = 3 := rfl
  fin_cases k
  · change manyLociOp A x 0 = twoLociOp a b x 0
    rw [← o0, manyLociOp_oddIdx, Fin.sum_univ_two, o0, e0, o1, e1, ha, twoLociOp_zero]; ring
  · change manyLociOp A x 1 = twoLociOp a b x 1
    rw [← e0, manyLociOp_evenIdx, Fin.sum_univ_two, o0, e0, o1, e1, ha, twoLociOp_one]; ring
  · change manyLociOp A x 2 = twoLociOp a b x 2
    rw [← o1, manyLociOp_oddIdx, Fin.sum_univ_two, o0, e0, o1, e1, hb, twoLociOp_two]; ring
  · change manyLociOp A x 3 = twoLociOp a b x 3
    rw [← e1, manyLociOp_evenIdx, Fin.sum_univ_two, o0, e0, o1, e1, hb, twoLociOp_three]; ring

/-- The many-loci operator `manyLociOp A` is continuous on `Fin (2 * m) → ℝ`. -/
@[fun_prop]
theorem continuous_manyLociOp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (manyLociOp A) := by
  rw [continuous_pi_iff]; intro k
  rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    [simp only [manyLociOp_oddIdx]; simp only [manyLociOp_evenIdx]] <;> fun_prop

/-- `manyLociOp A` preserves total coordinate mass. -/
theorem sum_manyLociOp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ) :
    ∑ k : Fin (2 * m), manyLociOp A x k = ∑ k : Fin (2 * m), x k := by
  rw [sum_fin_two_mul, sum_fin_two_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [manyLociOp_oddIdx, manyLociOp_evenIdx]; ring

end Operators

/-! ### 3. Simplex Invariance and Cubic Stochastic Representation -/

section SimplexAndCubic

private lemma one_sub_sum_mul_evenIdx_ge_sum_oddIdx {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {x : Fin (2 * m) → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (i : Fin m) :
    ∑ j : Fin m, x (oddIdx j) ≤ 1 - ∑ j : Fin m, A i j * x (evenIdx j) := by
  have hsum : ∑ j : Fin m, x (oddIdx j) + ∑ j : Fin m, x (evenIdx j) = 1 := by
    rw [← sum_add_distrib, ← sum_fin_two_mul, hx1]
  have hle : ∑ j : Fin m, A i j * x (evenIdx j) ≤ ∑ j : Fin m, x (evenIdx j) :=
    sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hx0 (evenIdx j)) (hA i j).2
  linarith

private lemma one_sub_sum_mul_oddIdx_ge_sum_evenIdx {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {x : Fin (2 * m) → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (i : Fin m) :
    ∑ j : Fin m, x (evenIdx j) ≤ 1 - ∑ j : Fin m, A i j * x (oddIdx j) := by
  have hsum : ∑ j : Fin m, x (oddIdx j) + ∑ j : Fin m, x (evenIdx j) = 1 := by
    rw [← sum_add_distrib, ← sum_fin_two_mul, hx1]
  have hle : ∑ j : Fin m, A i j * x (oddIdx j) ≤ ∑ j : Fin m, x (oddIdx j) :=
    sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hx0 (oddIdx j)) (hA i j).2
  linarith

private lemma manyLociOp_oddIdx_linear_combine {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    manyLociOp A x (oddIdx i) =
      x (oddIdx i) * (1 - ∑ j : Fin m, A i j * x (evenIdx j)) +
        x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) := by
  have h1 : ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j)) =
      x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin m, A i j * (x (oddIdx i) * x (evenIdx j)) =
      x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [manyLociOp_oddIdx]
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, h2]
  ring

private lemma manyLociOp_evenIdx_linear_combine {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    manyLociOp A x (evenIdx i) =
      x (evenIdx i) * (1 - ∑ j : Fin m, A i j * x (oddIdx j)) +
        x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) := by
  have h1 : ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j)) =
      x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin m, A i j * (x (oddIdx i) * x (evenIdx j)) =
      x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [manyLociOp_evenIdx]
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, h2]
  ring

/-- If every entry of `A` lies in `[0, 1]`, then `manyLociOp A` maps the standard simplex on
`Fin (2 * m)` into itself. -/
theorem mapsTo_manyLociOp_stdSimplex {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) :
    Set.MapsTo (manyLociOp A)
      (Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights)
      (Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun k ↦ ?_, (sum_manyLociOp A x).trans hx1⟩
  rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hge : x (oddIdx i) * ∑ j : Fin m, x (oddIdx j) +
        x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) ≤ manyLociOp A x (oddIdx i) := by
      rw [manyLociOp_oddIdx_linear_combine]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (one_sub_sum_mul_evenIdx_ge_sum_oddIdx hA hx0 hx1 i) (hx0 (oddIdx i))) le_rfl
    have hnn : 0 ≤ x (oddIdx i) * ∑ j : Fin m, x (oddIdx j) +
        x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) :=
      add_nonneg (mul_nonneg (hx0 (oddIdx i)) (sum_nonneg fun j _ ↦ hx0 (oddIdx j)))
        (mul_nonneg (hx0 (evenIdx i)) (sum_nonneg fun j _ ↦ mul_nonneg (hA i j).1 (hx0 (oddIdx j))))
    exact hnn.trans hge
  · have hge : x (evenIdx i) * ∑ j : Fin m, x (evenIdx j) +
        x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) ≤ manyLociOp A x (evenIdx i) := by
      rw [manyLociOp_evenIdx_linear_combine]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (one_sub_sum_mul_oddIdx_ge_sum_evenIdx hA hx0 hx1 i) (hx0 (evenIdx i))) le_rfl
    have hnn : 0 ≤ x (evenIdx i) * ∑ j : Fin m, x (evenIdx j) +
        x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) :=
      add_nonneg (mul_nonneg (hx0 (evenIdx i)) (sum_nonneg fun j _ ↦ hx0 (evenIdx j)))
        (mul_nonneg (hx0 (oddIdx i)) (sum_nonneg fun j _ ↦ mul_nonneg (hA i j).1 (hx0 (evenIdx j))))
    exact hnn.trans hge

/-- Every iterate `(manyLociOp A)^[n]` preserves the standard simplex on `Fin (2 * m)` when
every entry of `A` lies in `[0, 1]`. -/
theorem mapsTo_iterate_manyLociOp_stdSimplex {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (n : ℕ) :
    Set.MapsTo ((manyLociOp A)^[n])
      (Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights)
      (Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) :=
  (mapsTo_manyLociOp_stdSimplex hA).iterate n

/-- For `a, b ∈ [0, 1]`, the two-loci Ewens operator `twoLociOp a b` maps the standard `3`-simplex
into itself. -/
theorem mapsTo_twoLociOp_stdSimplex {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    Set.MapsTo (twoLociOp a b)
      (Set.range fun s : StdSimplex ℝ (Fin 4) => ⇑s.weights)
      (Set.range fun s : StdSimplex ℝ (Fin 4) => ⇑s.weights) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, a], ![b, 0]]
  have hA : ∀ i j : Fin 2, A i j ∈ Set.Icc 0 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, ha, hb]
  rw [← manyLociOp_fin_two_eq_twoLociOp (A := A) (by simp [A]) (by simp [A])]
  exact mapsTo_manyLociOp_stdSimplex hA

/-- Homogeneous quadratic rewrite of `manyLociOp A x (oddIdx i)` when `∑ k, x k = 1`. -/
theorem manyLociOp_oddIdx_eq_quadratic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {x : Fin (2 * m) → ℝ} (hx1 : ∑ k, x k = 1) (i : Fin m) :
    manyLociOp A x (oddIdx i) =
      x (oddIdx i) * ∑ j : Fin m, (x (oddIdx j) + (1 - A i j) * x (evenIdx j)) +
        x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) := by
  have hsum : ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) = 1 := by rwa [← sum_fin_two_mul]
  have h3 : ∑ j : Fin m, (x (oddIdx j) + (1 - A i j) * x (evenIdx j)) =
      ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) - ∑ j : Fin m, A i j * x (evenIdx j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [manyLociOp_oddIdx_linear_combine, h3, hsum]

/-- Homogeneous quadratic rewrite of `manyLociOp A x (evenIdx i)` when `∑ k, x k = 1`. -/
theorem manyLociOp_evenIdx_eq_quadratic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {x : Fin (2 * m) → ℝ} (hx1 : ∑ k, x k = 1) (i : Fin m) :
    manyLociOp A x (evenIdx i) =
      x (evenIdx i) * ∑ j : Fin m, (x (evenIdx j) + (1 - A i j) * x (oddIdx j)) +
        x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) := by
  have hsum : ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) = 1 := by rwa [← sum_fin_two_mul]
  have h3 : ∑ j : Fin m, (x (evenIdx j) + (1 - A i j) * x (oddIdx j)) =
      ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) - ∑ j : Fin m, A i j * x (oddIdx j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [manyLociOp_evenIdx_linear_combine, h3, hsum]

private noncomputable def manyLociCubicRaw {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ :=
  fun p q k ↦
    let i : Fin m := ⟨p.val / 2, by omega⟩
    let j : Fin m := ⟨q.val / 2, by omega⟩
    if p.val % 2 = 0 then
      if q.val % 2 = 0 then if k = oddIdx i then 1 else 0
      else (if k = oddIdx i then 1 - A i j else 0) + (if k = evenIdx i then A i j else 0)
    else
      if q.val % 2 = 0 then
        (if k = evenIdx i then 1 - A i j else 0) + (if k = oddIdx i then A i j else 0)
      else if k = evenIdx i then 1 else 0

private lemma manyLociCubicRaw_oddIdx_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubicRaw A (oddIdx i) (oddIdx j) k = if k = oddIdx i then 1 else 0 := by
  have hp : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
  have hq : (oddIdx j).val % 2 = 0 := by simp only [oddIdx_val]; omega
  dsimp only [manyLociCubicRaw]
  simp only [hp, hq, ↓reduceIte, half_oddIdx]

private lemma manyLociCubicRaw_evenIdx_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubicRaw A (evenIdx i) (evenIdx j) k = if k = evenIdx i then 1 else 0 := by
  have hp : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
  have hq : ¬ (evenIdx j).val % 2 = 0 := by simp only [evenIdx_val]; omega
  dsimp only [manyLociCubicRaw]
  simp only [hp, hq, ↓reduceIte, half_evenIdx]

private lemma manyLociCubicRaw_oddIdx_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubicRaw A (oddIdx i) (evenIdx j) k =
      (if k = oddIdx i then 1 - A i j else 0) + (if k = evenIdx i then A i j else 0) := by
  have hp : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
  have hq : ¬ (evenIdx j).val % 2 = 0 := by simp only [evenIdx_val]; omega
  dsimp only [manyLociCubicRaw]
  simp only [hp, hq, ↓reduceIte, half_oddIdx, half_evenIdx]

private lemma manyLociCubicRaw_evenIdx_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubicRaw A (evenIdx i) (oddIdx j) k =
      (if k = evenIdx i then 1 - A i j else 0) + (if k = oddIdx i then A i j else 0) := by
  have hp : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
  have hq : (oddIdx j).val % 2 = 0 := by simp only [oddIdx_val]; omega
  dsimp only [manyLociCubicRaw]
  simp only [hp, hq, ↓reduceIte, half_evenIdx, half_oddIdx]

/-- Symmetric cubic array representing the homogeneous quadratic form of `manyLociOp A`. -/
noncomputable def manyLociCubic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ :=
  fun p q k ↦
    let i : Fin m := ⟨p.val / 2, by omega⟩
    let j : Fin m := ⟨q.val / 2, by omega⟩
    let term1 : ℝ :=
      if p.val % 2 = 0 then
        if q.val % 2 = 0 then if k = oddIdx i then 1 else 0
        else (if k = oddIdx i then 1 - A i j else 0) + (if k = evenIdx i then A i j else 0)
      else
        if q.val % 2 = 0 then
          (if k = evenIdx i then 1 - A i j else 0) + (if k = oddIdx i then A i j else 0)
        else if k = evenIdx i then 1 else 0
    let term2 : ℝ :=
      if q.val % 2 = 0 then
        if p.val % 2 = 0 then if k = oddIdx j then 1 else 0
        else (if k = oddIdx j then 1 - A j i else 0) + (if k = evenIdx j then A j i else 0)
      else
        if p.val % 2 = 0 then
          (if k = evenIdx j then 1 - A j i else 0) + (if k = oddIdx j then A j i else 0)
        else if k = evenIdx j then 1 else 0
    (term1 + term2) / 2

private lemma manyLociCubic_eq_symmetrizeCubic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    manyLociCubic A = symmetrizeCubic (manyLociCubicRaw A) := rfl

/-- `manyLociCubic A` is symmetric in its first two parent indices. -/
theorem manyLociCubic_swap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p q k : Fin (2 * m)) :
    manyLociCubic A q p k = manyLociCubic A p q k := by
  rw [manyLociCubic_eq_symmetrizeCubic]
  exact isSymmetricCubic_symmetrizeCubic (manyLociCubicRaw A) q p k

@[simp]
theorem manyLociCubic_oddIdx_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubic A (oddIdx i) (oddIdx j) k =
      ((if k = oddIdx i then (1 : ℝ) else 0) + (if k = oddIdx j then 1 else 0)) / 2 := by
  rw [manyLociCubic_eq_symmetrizeCubic, symmetrizeCubic_apply, manyLociCubicRaw_oddIdx_oddIdx,
    manyLociCubicRaw_oddIdx_oddIdx]

@[simp]
theorem manyLociCubic_evenIdx_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubic A (evenIdx i) (evenIdx j) k =
      ((if k = evenIdx i then (1 : ℝ) else 0) + (if k = evenIdx j then 1 else 0)) / 2 := by
  rw [manyLociCubic_eq_symmetrizeCubic, symmetrizeCubic_apply, manyLociCubicRaw_evenIdx_evenIdx,
    manyLociCubicRaw_evenIdx_evenIdx]

@[simp]
theorem manyLociCubic_oddIdx_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubic A (oddIdx i) (evenIdx j) k =
      (((if k = oddIdx i then 1 - A i j else 0) + (if k = evenIdx i then A i j else 0)) +
        ((if k = evenIdx j then 1 - A j i else 0) + (if k = oddIdx j then A j i else 0))) / 2 := by
  rw [manyLociCubic_eq_symmetrizeCubic, symmetrizeCubic_apply, manyLociCubicRaw_oddIdx_evenIdx,
    manyLociCubicRaw_evenIdx_oddIdx]

@[simp]
theorem manyLociCubic_evenIdx_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (k : Fin (2 * m)) :
    manyLociCubic A (evenIdx i) (oddIdx j) k =
      (((if k = evenIdx i then 1 - A i j else 0) + (if k = oddIdx i then A i j else 0)) +
        ((if k = oddIdx j then 1 - A j i else 0) + (if k = evenIdx j then A j i else 0))) / 2 := by
  rw [manyLociCubic_eq_symmetrizeCubic, symmetrizeCubic_apply, manyLociCubicRaw_evenIdx_oddIdx,
    manyLociCubicRaw_oddIdx_evenIdx]

/-- When all entries of `A` lie in `[0, 1]`, `manyLociCubic A` is cubic stochastic. -/
theorem isCubicStochastic_manyLociCubic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) : IsCubicStochastic (manyLociCubic A) := by
  have hraw : IsCubicStochastic (manyLociCubicRaw A) := by
    rw [isCubicStochastic_iff]
    refine ⟨fun p q k ↦ ?_, fun p q ↦ ?_⟩
    · dsimp [manyLociCubicRaw]
      set i : Fin m := ⟨p.val / 2, by omega⟩
      set j : Fin m := ⟨q.val / 2, by omega⟩
      have h0 : 0 ≤ A i j := (hA i j).1
      have h1 : 0 ≤ 1 - A i j := sub_nonneg.mpr (hA i j).2
      split_ifs <;> linarith
    · dsimp [manyLociCubicRaw]
      split_ifs <;> simp [sum_add_distrib]
  rw [manyLociCubic_eq_symmetrizeCubic]
  exact hraw.symmetrizeCubic

/-- Closed form for `quadraticMap (manyLociCubic A) x (oddIdx i)` on all `x : Fin (2 * m) → ℝ`. -/
theorem quadraticMap_manyLociCubic_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    quadraticMap (manyLociCubic A) x (oddIdx i) =
      (∑ k, x k) * x (oddIdx i) +
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
  rw [manyLociCubic_eq_symmetrizeCubic, quadraticMap_symmetrizeCubic, quadraticMap_apply]
  have hrow (p : Fin (2 * m)) :
      ∑ q : Fin (2 * m), manyLociCubicRaw A p q (oddIdx i) * x p * x q =
        ∑ j : Fin m,
          (manyLociCubicRaw A p (oddIdx j) (oddIdx i) * x p * x (oddIdx j) +
           manyLociCubicRaw A p (evenIdx j) (oddIdx i) * x p * x (evenIdx j)) :=
    sum_fin_two_mul fun q ↦ manyLociCubicRaw A p q (oddIdx i) * x p * x q
  simp_rw [hrow]
  rw [sum_fin_two_mul]
  have hodd (i' : Fin m) :
      ∑ j : Fin m,
        (manyLociCubicRaw A (oddIdx i') (oddIdx j) (oddIdx i) * x (oddIdx i') * x (oddIdx j) +
         manyLociCubicRaw A (oddIdx i') (evenIdx j) (oddIdx i) * x (oddIdx i') * x (evenIdx j)) =
      if i' = i then
        x (oddIdx i) * ∑ j : Fin m, (x (oddIdx j) + (1 - A i j) * x (evenIdx j))
      else 0 := by
    simp only [manyLociCubicRaw_oddIdx_oddIdx, manyLociCubicRaw_oddIdx_evenIdx, oddIdx_inj,
      oddIdx_ne_evenIdx, ↓reduceIte, add_zero]
    by_cases hii : i' = i
    · subst hii; simp only [↓reduceIte, one_mul, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    · simp [hii, Ne.symm hii]
  have heven (i' : Fin m) :
      ∑ j : Fin m,
        (manyLociCubicRaw A (evenIdx i') (oddIdx j) (oddIdx i) * x (evenIdx i') * x (oddIdx j) +
         manyLociCubicRaw A (evenIdx i') (evenIdx j) (oddIdx i) * x (evenIdx i') * x (evenIdx j)) =
      if i' = i then x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) else 0 := by
    simp only [manyLociCubicRaw_evenIdx_oddIdx, manyLociCubicRaw_evenIdx_evenIdx,
      oddIdx_ne_evenIdx, oddIdx_inj, ↓reduceIte, zero_add]
    by_cases hii : i' = i
    · subst hii; simp only [↓reduceIte, zero_mul, add_zero, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    · simp [hii, Ne.symm hii]
  simp_rw [hodd, heven]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_fin_two_mul]
  have h1 : ∑ j : Fin m, (x (oddIdx j) + (1 - A i j) * x (evenIdx j)) =
      ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) - ∑ j : Fin m, A i j * x (evenIdx j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) =
      x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) -
        x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; ring

/-- Closed form for `quadraticMap (manyLociCubic A) x (evenIdx i)` on all `x : Fin (2 * m) → ℝ`. -/
theorem quadraticMap_manyLociCubic_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    quadraticMap (manyLociCubic A) x (evenIdx i) =
      (∑ k, x k) * x (evenIdx i) -
        ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) := by
  rw [manyLociCubic_eq_symmetrizeCubic, quadraticMap_symmetrizeCubic, quadraticMap_apply]
  have hrow (p : Fin (2 * m)) :
      ∑ q : Fin (2 * m), manyLociCubicRaw A p q (evenIdx i) * x p * x q =
        ∑ j : Fin m,
          (manyLociCubicRaw A p (oddIdx j) (evenIdx i) * x p * x (oddIdx j) +
           manyLociCubicRaw A p (evenIdx j) (evenIdx i) * x p * x (evenIdx j)) :=
    sum_fin_two_mul fun q ↦ manyLociCubicRaw A p q (evenIdx i) * x p * x q
  simp_rw [hrow]
  rw [sum_fin_two_mul]
  have hodd (i' : Fin m) :
      ∑ j : Fin m,
        (manyLociCubicRaw A (oddIdx i') (oddIdx j) (evenIdx i) * x (oddIdx i') * x (oddIdx j) +
         manyLociCubicRaw A (oddIdx i') (evenIdx j) (evenIdx i) * x (oddIdx i') * x (evenIdx j)) =
      if i' = i then x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) else 0 := by
    simp only [manyLociCubicRaw_oddIdx_oddIdx, manyLociCubicRaw_oddIdx_evenIdx, evenIdx_ne_oddIdx,
      evenIdx_inj, ↓reduceIte, zero_add]
    by_cases hii : i' = i
    · subst hii; simp only [↓reduceIte, zero_mul, zero_add, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    · simp [hii, Ne.symm hii]
  have heven (i' : Fin m) :
      ∑ j : Fin m,
        (manyLociCubicRaw A (evenIdx i') (oddIdx j) (evenIdx i) * x (evenIdx i') * x (oddIdx j) +
         manyLociCubicRaw A (evenIdx i') (evenIdx j) (evenIdx i) *
           x (evenIdx i') * x (evenIdx j)) =
      if i' = i then
        x (evenIdx i) * ∑ j : Fin m, (x (evenIdx j) + (1 - A i j) * x (oddIdx j))
      else 0 := by
    simp only [manyLociCubicRaw_evenIdx_oddIdx, manyLociCubicRaw_evenIdx_evenIdx, evenIdx_inj,
      evenIdx_ne_oddIdx, ↓reduceIte, add_zero]
    by_cases hii : i' = i
    · subst hii; simp only [↓reduceIte, one_mul, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    · simp [hii, Ne.symm hii]
  simp_rw [hodd, heven]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_fin_two_mul]
  have h1 : ∑ j : Fin m, (x (evenIdx j) + (1 - A i j) * x (oddIdx j)) =
      ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) - ∑ j : Fin m, A i j * x (oddIdx j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin m, A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) =
      x (evenIdx i) * ∑ j : Fin m, A i j * x (oddIdx j) -
        x (oddIdx i) * ∑ j : Fin m, A i j * x (evenIdx j) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; ring

/-- On the hyperplane `∑ k, x k = 1`, `quadraticMap (manyLociCubic A)` agrees with
`manyLociOp A`. -/
theorem quadraticMap_manyLociCubic_of_sum_eq_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {x : Fin (2 * m) → ℝ} (hx1 : ∑ k, x k = 1) :
    quadraticMap (manyLociCubic A) x = manyLociOp A x := by
  refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [quadraticMap_manyLociCubic_oddIdx, hx1, one_mul, manyLociOp_oddIdx]
  · rw [quadraticMap_manyLociCubic_evenIdx, hx1, one_mul, manyLociOp_evenIdx]

/-- On the standard simplex, `quadraticMap (manyLociCubic A)` agrees with `manyLociOp A`. -/
theorem quadraticMap_manyLociCubic_of_mem_stdSimplex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {x : Fin (2 * m) → ℝ}
    (hx : x ∈ Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) :
    quadraticMap (manyLociCubic A) x = manyLociOp A x :=
  quadraticMap_manyLociCubic_of_sum_eq_one A (StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).2

/-- The `k`-th slice matrix `(P_{ij,k})_{i,j}` of a cubic array `P : ι → ι → ι → R`. -/
def cubicSlice {ι R : Type*} (P : ι → ι → ι → R) (k : ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ P i j k

@[simp]
theorem cubicSlice_apply {ι R : Type*} (P : ι → ι → ι → R) (k i j : ι) :
    cubicSlice P k i j = P i j k := by rfl

/-- For `m = 2`, the four slice matrices of `manyLociCubic A` coincide entrywise with the explicit
`4 × 4` matrices `\mathbb{P}_1, \mathbb{P}_2, \mathbb{P}_3, \mathbb{P}_4`. -/
theorem cubicSlice_manyLociCubic_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cubicSlice (manyLociCubic A) 0 = Matrix.of ![
      ![1, 1 / 2, 1 / 2, (1 - A 0 1) / 2],
      ![1 / 2, 0, A 0 1 / 2, 0],
      ![1 / 2, A 0 1 / 2, 0, 0],
      ![(1 - A 0 1) / 2, 0, 0, 0]] ∧
    cubicSlice (manyLociCubic A) 1 = Matrix.of ![
      ![0, 1 / 2, 0, A 0 1 / 2],
      ![1 / 2, 1, (1 - A 0 1) / 2, 1 / 2],
      ![0, (1 - A 0 1) / 2, 0, 0],
      ![A 0 1 / 2, 1 / 2, 0, 0]] ∧
    cubicSlice (manyLociCubic A) 2 = Matrix.of ![
      ![0, 0, 1 / 2, A 1 0 / 2],
      ![0, 0, (1 - A 1 0) / 2, 0],
      ![1 / 2, (1 - A 1 0) / 2, 1, 1 / 2],
      ![A 1 0 / 2, 0, 1 / 2, 0]] ∧
    cubicSlice (manyLociCubic A) 3 = Matrix.of ![
      ![0, 0, 0, (1 - A 1 0) / 2],
      ![0, 0, A 1 0 / 2, 1 / 2],
      ![0, A 1 0 / 2, 0, 1 / 2],
      ![(1 - A 1 0) / 2, 1 / 2, 1 / 2, 1]] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext p q
    rw [cubicSlice_apply]
    fin_cases p <;> fin_cases q <;>
      simp [manyLociCubic, oddIdx_def, evenIdx_def]

end SimplexAndCubic


end Papers.arxiv_2409_19687
