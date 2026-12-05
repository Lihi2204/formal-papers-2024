module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjun Sheng, Yisheng Song, "The analytic
   criterion of strict copositivity for a 4th-order 3-dimensional tensor", arXiv:2411.07596,
   https://arxiv.org/abs/2411.07596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic

/-!
# Binary Symmetric Tensor Constructors, Vanishing Diagonals, and 2x2 Matrix Copositivity

Formalization under standard Lean axioms of the foundational definition bridges, binary
symmetric tensor constructors and coordinate expansions, vanishing-diagonal adjacent-entry
nonnegativity, and analytic $2 \times 2$ matrix copositivity criteria from Section 2 of
Mingjun Sheng and Yisheng Song, *The analytic criterion of strict copositivity for a 4th-order
3-dimensional tensor* (`arXiv:2411.07596` (`v1`)).

## Main declarations

* `Papers.arxiv_2411_07596.isPosSemidef_iff_forall_ne_zero`: equivalence between positive
  semidefiniteness on all vectors and on nonzero vectors for positive order `0 < m`.
* `Papers.arxiv_2411_07596.homogForm_three_two_of_isSymmetric`,
  `Papers.arxiv_2411_07596.homogForm_four_two_of_isSymmetric`,
  `Papers.arxiv_2411_07596.mkSymmThreeTwo`, and `Papers.arxiv_2411_07596.mkSymmFourTwo`:
  canonical binary symmetric cubic and quartic constructors and homogeneous polynomial expansions.
* `Papers.arxiv_2411_07596.adj_diag_nonneg_of_isCopositive`: vanishing of a diagonal entry of a
  copositive symmetric tensor forces all adjacent single-off-diagonal entries to be nonnegative.
* `Papers.arxiv_2411_07596.isCopositive_matrix_fin_two_iff`,
  `Papers.arxiv_2411_07596.isCopositive_ofMatrix_fin_two_iff`, and
  `Papers.arxiv_2411_07596.isStrictlyCopositive_ofMatrix_fin_two_iff`: analytic copositivity and
  strict copositivity characterizations for symmetric $2 \times 2$ real matrices.

## Source correspondence

* `arXiv:2411.07596` (`v1`), Section 2:
  - Definition 2.1 -> `CubicTensor.IsCopositive`, `CubicTensor.IsStrictlyCopositive`,
    `CubicTensor.IsPosSemidef`, `CubicTensor.IsPosDef`, `isPosSemidef_iff_forall_ne_zero`
  - `\label{lem:21}` -> `adj_diag_nonneg_of_isCopositive`
  - `\label{lem:22}` -> `isCopositive_matrix_fin_two_iff`, `isCopositive_ofMatrix_fin_two_iff`,
    `isStrictlyCopositive_ofMatrix_fin_two_iff`

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2411_07596

/-! ### Section 1: Definition bridges and binary symmetric coordinate expansions -/

/-- For positive tensor order `0 < m`, positive semidefiniteness of a real cubic tensor is
equivalent to nonnegativity of its homogeneous form on all nonzero vectors. -/
theorem isPosSemidef_iff_forall_ne_zero {m n : ℕ} (hm : 0 < m) (T : CubicTensor m n ℝ) :
    T.IsPosSemidef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 ≤ T.homogForm x := by
  rw [CubicTensor.isPosSemidef_iff]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [CubicTensor.homogForm_zero hm T]
  · exact h x hx

private lemma exists_perm_three_two :
    ∀ idx jdx : Fin 3 → Fin 2,
      CubicTensor.countModeIdx idx 1 = CubicTensor.countModeIdx jdx 1 →
        ∃ π : Equiv.Perm (Fin 3), idx ∘ π = jdx := by
  decide

private lemma exists_perm_four_two :
    ∀ idx jdx : Fin 4 → Fin 2,
      CubicTensor.countModeIdx idx 1 = CubicTensor.countModeIdx jdx 1 →
        ∃ π : Equiv.Perm (Fin 4), idx ∘ π = jdx := by
  decide

private lemma sum_fin_three_two {R : Type*} [AddCommMonoid R] (f : (Fin 3 → Fin 2) → R) :
    (∑ idx : Fin 3 → Fin 2, f idx) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
        f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  have heq : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
        ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    revert idx; decide
  rw [heq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private lemma sum_fin_four_two {R : Type*} [AddCommMonoid R] (f : (Fin 4 → Fin 2) → R) :
    (∑ idx : Fin 4 → Fin 2, f idx) =
      f ![0, 0, 0, 0] + f ![0, 0, 0, 1] + f ![0, 0, 1, 0] + f ![0, 0, 1, 1] +
        f ![0, 1, 0, 0] + f ![0, 1, 0, 1] + f ![0, 1, 1, 0] + f ![0, 1, 1, 1] +
        f ![1, 0, 0, 0] + f ![1, 0, 0, 1] + f ![1, 0, 1, 0] + f ![1, 0, 1, 1] +
        f ![1, 1, 0, 0] + f ![1, 1, 0, 1] + f ![1, 1, 1, 0] + f ![1, 1, 1, 1] := by
  have heq : (Finset.univ : Finset (Fin 4 → Fin 2)) =
      {![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1],
        ![0, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 1],
        ![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 0, 1, 1],
        ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1]} := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    revert idx; decide
  rw [heq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private lemma eq_of_isSymmetric_three_two {T : CubicTensor 3 2 ℝ} (hSymm : T.IsSymmetric)
    {idx jdx : Fin 3 → Fin 2}
    (hc : CubicTensor.countModeIdx idx 1 = CubicTensor.countModeIdx jdx 1) :
    T jdx = T idx := by
  obtain ⟨π, rfl⟩ := exists_perm_three_two idx jdx hc
  exact (CubicTensor.isSymmetric_iff _).mp hSymm π idx

private lemma eq_of_isSymmetric_four_two {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    {idx jdx : Fin 4 → Fin 2}
    (hc : CubicTensor.countModeIdx idx 1 = CubicTensor.countModeIdx jdx 1) :
    T jdx = T idx := by
  obtain ⟨π, rfl⟩ := exists_perm_four_two idx jdx hc
  exact (CubicTensor.isSymmetric_iff _).mp hSymm π idx

/-- Coordinate expansion of the homogeneous form of a symmetric 3rd-order 2-dimensional real
tensor. -/
theorem homogForm_three_two_of_isSymmetric {T : CubicTensor 3 2 ℝ} (hSymm : T.IsSymmetric)
    (x : Fin 2 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0] * x 0 ^ 3 + 3 * T ![0, 0, 1] * x 0 ^ 2 * x 1 +
        3 * T ![0, 1, 1] * x 0 * x 1 ^ 2 + T ![1, 1, 1] * x 1 ^ 3 := by
  rw [CubicTensor.homogForm_def, sum_fin_three_two]
  rw [eq_of_isSymmetric_three_two hSymm (idx := ![0, 0, 1]) (jdx := ![0, 1, 0]) (by decide),
    eq_of_isSymmetric_three_two hSymm (idx := ![0, 0, 1]) (jdx := ![1, 0, 0]) (by decide),
    eq_of_isSymmetric_three_two hSymm (idx := ![0, 1, 1]) (jdx := ![1, 0, 1]) (by decide),
    eq_of_isSymmetric_three_two hSymm (idx := ![0, 1, 1]) (jdx := ![1, 1, 0]) (by decide)]
  simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Coordinate expansion of the homogeneous form of a symmetric 4th-order 2-dimensional real
tensor. -/
theorem homogForm_four_two_of_isSymmetric {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    (x : Fin 2 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
        6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        T ![1, 1, 1, 1] * x 1 ^ 4 := by
  rw [CubicTensor.homogForm_def, sum_fin_four_two]
  rw [eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 0, 1]) (jdx := ![0, 0, 1, 0]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 0, 1]) (jdx := ![0, 1, 0, 0]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 0, 1]) (jdx := ![1, 0, 0, 0]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 1, 1]) (jdx := ![0, 1, 0, 1]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 1, 1]) (jdx := ![0, 1, 1, 0]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 1, 1]) (jdx := ![1, 0, 0, 1]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 1, 1]) (jdx := ![1, 0, 1, 0]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 0, 1, 1]) (jdx := ![1, 1, 0, 0]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 1, 1, 1]) (jdx := ![1, 0, 1, 1]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 1, 1, 1]) (jdx := ![1, 1, 0, 1]) (by decide),
    eq_of_isSymmetric_four_two hSymm (idx := ![0, 1, 1, 1]) (jdx := ![1, 1, 1, 0]) (by decide)]
  simp only [Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Canonical constructor for a symmetric 3rd-order 2-dimensional real tensor with distinct
entries `(a, b, c, d)` indexed by the multiplicity of mode `1`. -/
def mkSymmThreeTwo (a b c d : ℝ) : CubicTensor 3 2 ℝ :=
  fun idx ↦
    if CubicTensor.countModeIdx idx 1 = 0 then a
    else if CubicTensor.countModeIdx idx 1 = 1 then b
    else if CubicTensor.countModeIdx idx 1 = 2 then c
    else d

/-- Definitional unfolding of `mkSymmThreeTwo`. -/
theorem mkSymmThreeTwo_def (a b c d : ℝ) :
    mkSymmThreeTwo a b c d =
      fun idx ↦
        if CubicTensor.countModeIdx idx 1 = 0 then a
        else if CubicTensor.countModeIdx idx 1 = 1 then b
        else if CubicTensor.countModeIdx idx 1 = 2 then c
        else d := by
  rfl

/-- Evaluation of `mkSymmThreeTwo` at `![0, 0, 0]`. -/
@[simp, grind =]
theorem mkSymmThreeTwo_000 (a b c d : ℝ) : mkSymmThreeTwo a b c d ![0, 0, 0] = a := by
  rw [mkSymmThreeTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 0, 0] : Fin 3 → Fin 2) 1 = 0 by decide]

/-- Evaluation of `mkSymmThreeTwo` at `![0, 0, 1]`. -/
@[simp, grind =]
theorem mkSymmThreeTwo_001 (a b c d : ℝ) : mkSymmThreeTwo a b c d ![0, 0, 1] = b := by
  rw [mkSymmThreeTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 0, 1] : Fin 3 → Fin 2) 1 = 1 by decide]

/-- Evaluation of `mkSymmThreeTwo` at `![0, 1, 1]`. -/
@[simp, grind =]
theorem mkSymmThreeTwo_011 (a b c d : ℝ) : mkSymmThreeTwo a b c d ![0, 1, 1] = c := by
  rw [mkSymmThreeTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 1, 1] : Fin 3 → Fin 2) 1 = 2 by decide]

/-- Evaluation of `mkSymmThreeTwo` at `![1, 1, 1]`. -/
@[simp, grind =]
theorem mkSymmThreeTwo_111 (a b c d : ℝ) : mkSymmThreeTwo a b c d ![1, 1, 1] = d := by
  rw [mkSymmThreeTwo_def]
  simp [show CubicTensor.countModeIdx (![1, 1, 1] : Fin 3 → Fin 2) 1 = 3 by decide]

/-- Every tensor constructed via `mkSymmThreeTwo` is symmetric. -/
theorem isSymmetric_mkSymmThreeTwo (a b c d : ℝ) : (mkSymmThreeTwo a b c d).IsSymmetric := by
  rw [CubicTensor.isSymmetric_iff]
  intro π idx
  simp only [mkSymmThreeTwo_def, CubicTensor.countModeIdx_comp_perm]

/-- Canonical constructor for a symmetric 4th-order 2-dimensional real tensor with distinct
entries `(a, b, c, d, e)` indexed by the multiplicity of mode `1`. -/
def mkSymmFourTwo (a b c d e : ℝ) : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if CubicTensor.countModeIdx idx 1 = 0 then a
    else if CubicTensor.countModeIdx idx 1 = 1 then b
    else if CubicTensor.countModeIdx idx 1 = 2 then c
    else if CubicTensor.countModeIdx idx 1 = 3 then d
    else e

/-- Definitional unfolding of `mkSymmFourTwo`. -/
theorem mkSymmFourTwo_def (a b c d e : ℝ) :
    mkSymmFourTwo a b c d e =
      fun idx ↦
        if CubicTensor.countModeIdx idx 1 = 0 then a
        else if CubicTensor.countModeIdx idx 1 = 1 then b
        else if CubicTensor.countModeIdx idx 1 = 2 then c
        else if CubicTensor.countModeIdx idx 1 = 3 then d
        else e := by
  rfl

/-- Evaluation of `mkSymmFourTwo` at `![0, 0, 0, 0]`. -/
@[simp, grind =]
theorem mkSymmFourTwo_0000 (a b c d e : ℝ) : mkSymmFourTwo a b c d e ![0, 0, 0, 0] = a := by
  rw [mkSymmFourTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 0, 0, 0] : Fin 4 → Fin 2) 1 = 0 by decide]

/-- Evaluation of `mkSymmFourTwo` at `![0, 0, 0, 1]`. -/
@[simp, grind =]
theorem mkSymmFourTwo_0001 (a b c d e : ℝ) : mkSymmFourTwo a b c d e ![0, 0, 0, 1] = b := by
  rw [mkSymmFourTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 0, 0, 1] : Fin 4 → Fin 2) 1 = 1 by decide]

/-- Evaluation of `mkSymmFourTwo` at `![0, 0, 1, 1]`. -/
@[simp, grind =]
theorem mkSymmFourTwo_0011 (a b c d e : ℝ) : mkSymmFourTwo a b c d e ![0, 0, 1, 1] = c := by
  rw [mkSymmFourTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 0, 1, 1] : Fin 4 → Fin 2) 1 = 2 by decide]

/-- Evaluation of `mkSymmFourTwo` at `![0, 1, 1, 1]`. -/
@[simp, grind =]
theorem mkSymmFourTwo_0111 (a b c d e : ℝ) : mkSymmFourTwo a b c d e ![0, 1, 1, 1] = d := by
  rw [mkSymmFourTwo_def]
  simp [show CubicTensor.countModeIdx (![0, 1, 1, 1] : Fin 4 → Fin 2) 1 = 3 by decide]

/-- Evaluation of `mkSymmFourTwo` at `![1, 1, 1, 1]`. -/
@[simp, grind =]
theorem mkSymmFourTwo_1111 (a b c d e : ℝ) : mkSymmFourTwo a b c d e ![1, 1, 1, 1] = e := by
  rw [mkSymmFourTwo_def]
  simp [show CubicTensor.countModeIdx (![1, 1, 1, 1] : Fin 4 → Fin 2) 1 = 4 by decide]

/-- Every tensor constructed via `mkSymmFourTwo` is symmetric. -/
theorem isSymmetric_mkSymmFourTwo (a b c d e : ℝ) : (mkSymmFourTwo a b c d e).IsSymmetric := by
  rw [CubicTensor.isSymmetric_iff]
  intro π idx
  simp only [mkSymmFourTwo_def, CubicTensor.countModeIdx_comp_perm]

/-- Membership of every entry of `mkSymmFourTwo a b c d e` in a set `S` containing `a..e`. -/
theorem mkSymmFourTwo_mem_of_mem {S : Set ℝ} {a b c d e : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (idx : Fin 4 → Fin 2) :
    mkSymmFourTwo a b c d e idx ∈ S := by
  rw [congrFun (mkSymmFourTwo_def a b c d e) idx]
  split_ifs <;> assumption

/-! ### Section 2: Vanishing diagonal and adjacent off-diagonal entries -/

/-- If a symmetric copositive cubic tensor `T` has a vanishing `i`-th diagonal entry
`T (fun _ ↦ i) = 0`, then every adjacent entry `T (Function.update (fun _ ↦ i) k j)` with at most
one index different from `i` is nonnegative. -/
theorem adj_diag_nonneg_of_isCopositive {m n : ℕ} {T : CubicTensor m n ℝ}
    (hSymm : T.IsSymmetric) (hCopos : T.IsCopositive) {i : Fin n}
    (hii : T (fun _ ↦ i) = 0) (j : Fin n) (k : Fin m) :
    0 ≤ T (Function.update (fun _ ↦ i) k j) := by
  by_cases hij : j = i
  · subst hij
    rw [Function.update_eq_self, hii]
  · have hm : 0 < m := Fin.pos k
    set v := T (Function.update (fun _ ↦ i) k j)
    let S0 : Finset (Fin m → Fin n) :=
      Finset.univ.filter fun idx ↦ ∀ l, idx l = i ∨ idx l = j
    let S1 : Finset (Fin m → Fin n) :=
      S0.filter fun idx ↦ (Finset.univ.filter fun l ↦ idx l = j).card = 1
    let S2 : Finset (Fin m → Fin n) :=
      S0.filter fun idx ↦ 2 ≤ (Finset.univ.filter fun l ↦ idx l = j).card
    let B : ℝ := ∑ idx ∈ S2, |T idx|
    by_contra hv_not_nonneg
    have hv_neg : v < 0 := lt_of_not_ge hv_not_nonneg
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let t : ℝ := max 1 ((B + 1) / (-(m : ℝ) * v))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    let x : Fin n → ℝ := fun r ↦ if r = i then t else if r = j then 1 else 0
    have hx_nonneg : ∀ r : Fin n, 0 ≤ x r := fun r ↦ by
      dsimp only [x]
      split_ifs
      · exact ht_pos.le
      · exact zero_le_one
      · exact le_rfl
    have hform_nonneg : 0 ≤ T.homogForm x := (CubicTensor.isCopositive_iff T).mp hCopos x hx_nonneg
    have hform_S0 : T.homogForm x = ∑ idx ∈ S0, T idx * ∏ l : Fin m, x (idx l) := by
      rw [CubicTensor.homogForm_def, ← Finset.sum_subset (Finset.subset_univ S0)]
      intro idx _ hnot
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot
      obtain ⟨l, hli, hlj⟩ := hnot
      have hxl : x (idx l) = 0 := by simp [x, hli, hlj]
      rw [Finset.prod_eq_zero (Finset.mem_univ l) hxl, mul_zero]
    have hprod_S0 : ∀ idx ∈ S0,
        (∏ l : Fin m, x (idx l)) = t ^ (m - (Finset.univ.filter fun l ↦ idx l = j).card) := by
      intro idx hidx
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      let Fj := Finset.univ.filter fun l : Fin m ↦ idx l = j
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin m ↦ idx l = j)]
      have hp1 : (∏ l ∈ Fj, x (idx l)) = 1 := by
        refine Finset.prod_eq_one fun l hl ↦ ?_
        have hlj : idx l = j := (Finset.mem_filter.mp hl).2
        simp [x, hlj, hij]
      have hp2 : (∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ ¬ idx l = j), x (idx l)) =
          t ^ (m - Fj.card) := by
        have hval : ∀ l ∈ Finset.univ.filter (fun l : Fin m ↦ ¬ idx l = j), x (idx l) = t := by
          intro l hl
          have hnotj : idx l ≠ j := (Finset.mem_filter.mp hl).2
          have hli : idx l = i := (hidx l).resolve_right hnotj
          simp [x, hli]
        rw [Finset.prod_congr rfl hval, Finset.prod_const]
        have hcard : Fj.card + (Finset.univ.filter fun l : Fin m ↦ ¬ idx l = j).card = m := by
          simpa [Fj] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun l : Fin m ↦ idx l = j)
        congr 1
        omega
      rw [hp1, one_mul, hp2]
    have hsplit : (∑ idx ∈ S0, T idx * ∏ l : Fin m, x (idx l)) =
        (∑ idx ∈ S0.filter (fun idx ↦ (Finset.univ.filter fun l ↦ idx l = j).card = 0),
          T idx * ∏ l : Fin m, x (idx l)) +
        (∑ idx ∈ S1, T idx * ∏ l : Fin m, x (idx l)) +
        (∑ idx ∈ S2, T idx * ∏ l : Fin m, x (idx l)) := by
      have hdisj01 : Disjoint
          (S0.filter fun idx ↦ (Finset.univ.filter fun l ↦ idx l = j).card = 0) S1 := by
        rw [Finset.disjoint_filter]
        intro _ _ h0 h1; omega
      have hdisj01_2 : Disjoint
          (S0.filter (fun idx ↦ (Finset.univ.filter fun l ↦ idx l = j).card = 0) ∪ S1) S2 := by
        rw [Finset.disjoint_left]
        intro idx h01 h2
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2
        rcases h01 with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
      have hunion : S0 =
          (S0.filter (fun idx ↦ (Finset.univ.filter fun l ↦ idx l = j).card = 0) ∪ S1) ∪ S2 := by
        ext idx
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          rcases (Finset.univ.filter fun l ↦ idx l = j).card with _ | _ | c
          · exact Or.inl (Or.inl ⟨h, rfl⟩)
          · exact Or.inl (Or.inr ⟨h, rfl⟩)
          · exact Or.inr ⟨h, by omega⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
    have hsum0 : (∑ idx ∈ S0.filter (fun idx ↦ (Finset.univ.filter fun l ↦ idx l = j).card = 0),
        T idx * ∏ l : Fin m, x (idx l)) = 0 := by
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      rcases Finset.mem_filter.mp hidx with ⟨hmemS0, hcard0⟩
      have hall : ∀ l : Fin m, idx l ≠ j := by
        simpa [Finset.card_eq_zero, Finset.filter_eq_empty_iff] using hcard0
      have hmem : ∀ l : Fin m, idx l = i ∨ idx l = j := (Finset.mem_filter.mp hmemS0).2
      have hconst : idx = fun _ ↦ i := funext fun l ↦ (hmem l).resolve_right (hall l)
      rw [hconst, hii, zero_mul]
    have hS1_eq : S1 = Finset.univ.image (fun l : Fin m ↦ Function.update (fun _ ↦ i) l j) := by
      ext idx
      simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hmem, hcard⟩
        obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcard
        refine ⟨l, funext fun r ↦ ?_⟩
        by_cases hrl : r = l
        · subst hrl
          have hr_in : r ∈ Finset.univ.filter (fun s ↦ idx s = j) := by rw [hl]; simp
          simp [(Finset.mem_filter.mp hr_in).2]
        · have hr_notin : r ∉ Finset.univ.filter (fun s ↦ idx s = j) := by
            rw [hl]; simp [hrl]
          have hnotj : idx r ≠ j := fun e ↦ hr_notin (Finset.mem_filter.mpr ⟨Finset.mem_univ r, e⟩)
          rw [Function.update_of_ne hrl, (hmem r).resolve_right hnotj]
      · rintro ⟨l, rfl⟩
        refine ⟨fun r ↦ ?_, ?_⟩
        · by_cases hrl : r = l
          · subst hrl; right; simp
          · left; simp [hrl]
        · have hf : (Finset.univ.filter fun r : Fin m ↦
              Function.update (fun _ : Fin m ↦ i) l j r = j) = {l} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hrl : r = l
            · subst hrl; simp
            · simp [hrl, Ne.symm hij]
          rw [hf, Finset.card_singleton]
    have hinj : Function.Injective (fun l : Fin m ↦ Function.update (fun _ : Fin m ↦ i) l j) := by
      intro l₁ l₂ heq
      by_contra hne
      have hval := congrFun heq l₁
      simp [hne, hij] at hval
    have hsum1 : (∑ idx ∈ S1, T idx * ∏ l : Fin m, x (idx l)) =
        (m : ℝ) * v * t ^ (m - 1) := by
      have hterm : ∀ l : Fin m,
          T (Function.update (fun _ ↦ i) l j) *
            (∏ r : Fin m, x (Function.update (fun _ ↦ i) l j r)) = v * t ^ (m - 1) := by
        intro l
        have hmemS1 : Function.update (fun _ ↦ i) l j ∈ S1 := by
          rw [hS1_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
        have hmemS0 : Function.update (fun _ ↦ i) l j ∈ S0 := (Finset.mem_filter.mp hmemS1).1
        have hcard1 : (Finset.univ.filter fun r ↦
            Function.update (fun _ ↦ i) l j r = j).card = 1 := (Finset.mem_filter.mp hmemS1).2
        rw [hprod_S0 _ hmemS0, hcard1]
        have hperm : Function.update (fun _ : Fin m ↦ i) k j ∘ Equiv.swap k l =
            Function.update (fun _ : Fin m ↦ i) l j := by
          funext r
          simp only [Function.comp_apply]
          by_cases hrl : r = l
          · subst hrl
            rw [Equiv.swap_apply_right, Function.update_self, Function.update_self]
          · by_cases hrk : r = k
            · subst hrk
              rw [Equiv.swap_apply_left, Function.update_of_ne (Ne.symm hrl),
                Function.update_of_ne hrl]
            · rw [Equiv.swap_apply_of_ne_of_ne hrk hrl, Function.update_of_ne hrk,
                Function.update_of_ne hrl]
        have hT : T (Function.update (fun _ ↦ i) l j) = v := by
          rw [← hperm]
          exact (CubicTensor.isSymmetric_iff T).mp hSymm (Equiv.swap k l) _
        rw [hT]
      rw [hS1_eq, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
    · have hS2_empty : S2 = ∅ := by
        ext idx
        simp only [S2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hcard2
        have hle : (Finset.univ.filter fun l : Fin m ↦ idx l = j).card ≤ m := by
          calc
            (Finset.univ.filter fun l : Fin m ↦ idx l = j).card ≤ Finset.univ.card :=
              Finset.card_filter_le _ _
            _ = m := Fintype.card_fin m
        omega
      rw [hform_S0, hsplit, hsum0, zero_add, hsum1, hS2_empty, Finset.sum_empty, add_zero,
        ← hm1] at hform_nonneg
      norm_num at hform_nonneg
      linarith
    · have hsum2_le : (∑ idx ∈ S2, T idx * ∏ l : Fin m, x (idx l)) ≤ B * t ^ (m - 2) := by
        calc
          (∑ idx ∈ S2, T idx * ∏ l : Fin m, x (idx l))
              ≤ ∑ idx ∈ S2, |T idx| * ∏ l : Fin m, x (idx l) := by
                refine Finset.sum_le_sum fun idx _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (le_abs_self _)
                  (Finset.prod_nonneg fun l _ ↦ hx_nonneg _)
          _ ≤ ∑ idx ∈ S2, |T idx| * t ^ (m - 2) := by
                refine Finset.sum_le_sum fun idx hidx ↦ ?_
                have hmemS0 : idx ∈ S0 := (Finset.mem_filter.mp hidx).1
                have hcard2 : 2 ≤ (Finset.univ.filter fun l ↦ idx l = j).card :=
                  (Finset.mem_filter.mp hidx).2
                rw [hprod_S0 idx hmemS0]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ ht1 (by omega)) (abs_nonneg _)
          _ = B * t ^ (m - 2) := by rw [← Finset.sum_mul]
      have hform_upper : T.homogForm x ≤ (m : ℝ) * v * t ^ (m - 1) + B * t ^ (m - 2) := by
        rw [hform_S0, hsplit, hsum0, zero_add, hsum1]
        linarith [hsum2_le]
      have hmv_pos : 0 < -(m : ℝ) * v := by nlinarith
      have ht_bound : (B + 1) / (-(m : ℝ) * v) ≤ t := le_max_right _ _
      have hmul_t : B + 1 ≤ t * (-(m : ℝ) * v) := (div_le_iff₀ hmv_pos).mp ht_bound
      have hpow_eq : t ^ (m - 2) * t = t ^ (m - 1) := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      have hpow2_pos : 0 < t ^ (m - 2) := pow_pos ht_pos _
      have hstrict : (m : ℝ) * v * t ^ (m - 1) + B * t ^ (m - 2) < 0 := by
        have h1 : (B + 1) * t ^ (m - 2) ≤ (t * (-(m : ℝ) * v)) * t ^ (m - 2) :=
          mul_le_mul_of_nonneg_right hmul_t hpow2_pos.le
        have h2 : (t * (-(m : ℝ) * v)) * t ^ (m - 2) = -(m : ℝ) * v * (t ^ (m - 2) * t) := by
          ring
        rw [h2, hpow_eq] at h1
        linarith
      linarith

/-! ### Section 3: Analytic copositivity of 2×2 symmetric matrices -/

/-- A symmetric $2 \times 2$ real matrix `M` is copositive if and only if
`0 ≤ M 0 0`, `0 ≤ M 1 1`, and `0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1)`. -/
theorem isCopositive_matrix_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm) :
    M.IsCopositive ↔ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1) := by
  rw [PaperLib.Matrix.isCopositive_iff]
  have h10 : M 1 0 = M 0 1 := Matrix.IsSymm.apply hSymm 0 1
  have hquad (x : Fin 2 → ℝ) :
      x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  constructor
  · intro h
    have hm00 : 0 ≤ M 0 0 := by
      have := h ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)
      rw [hquad] at this
      norm_num at this
      exact this
    have hm11 : 0 ≤ M 1 1 := by
      have := h ![0, 1] (fun i ↦ by fin_cases i <;> norm_num)
      rw [hquad] at this
      norm_num at this
      exact this
    refine ⟨hm00, hm11, ?_⟩
    rcases hm00.eq_or_lt with h00 | h00
    · rw [← h00, zero_mul, Real.sqrt_zero, add_zero]
      by_contra hneg
      have hlt : M 0 1 < 0 := lt_of_not_ge hneg
      let t : ℝ := (|M 1 1| + 1) / (-2 * M 0 1)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      have hv := h ![t, 1] (fun i ↦ by fin_cases i <;> simp [ht.le])
      rw [hquad, ← h00] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      have hmul : 2 * M 0 1 * t = -(|M 1 1| + 1) := by
        dsimp only [t]
        field_simp [hlt.ne]
      have hle_abs : M 1 1 ≤ |M 1 1| := le_abs_self _
      linarith
    · rcases hm11.eq_or_lt with h11 | h11
      · rw [← h11, mul_zero, Real.sqrt_zero, add_zero]
        by_contra hneg
        have hlt : M 0 1 < 0 := lt_of_not_ge hneg
        let t : ℝ := (|M 0 0| + 1) / (-2 * M 0 1)
        have ht : 0 < t := div_pos (by positivity) (by linarith)
        have hv := h ![1, t] (fun i ↦ by fin_cases i <;> simp [ht.le])
        rw [hquad, ← h11] at hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
        have hmul : 2 * M 0 1 * 1 * t = -(|M 0 0| + 1) := by
          dsimp only [t]
          field_simp [hlt.ne]
        have hle_abs : M 0 0 ≤ |M 0 0| := le_abs_self _
        linarith
      · have hv := h ![Real.sqrt (M 1 1), Real.sqrt (M 0 0)] (fun i ↦ by
          fin_cases i <;> simp [Real.sqrt_nonneg])
        rw [hquad] at hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt h11.le,
          Real.sq_sqrt h00.le] at hv
        rw [Real.sqrt_mul h00.le]
        have hpos : 0 < Real.sqrt (M 0 0) * Real.sqrt (M 1 1) :=
          mul_pos (Real.sqrt_pos.mpr h00) (Real.sqrt_pos.mpr h11)
        have hid : M 0 0 * M 1 1 + 2 * M 0 1 * Real.sqrt (M 1 1) * Real.sqrt (M 0 0) +
            M 1 1 * M 0 0 =
            2 * (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) *
              (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) := by
          have hs0 : Real.sqrt (M 0 0) * Real.sqrt (M 0 0) = M 0 0 := Real.mul_self_sqrt h00.le
          have hs1 : Real.sqrt (M 1 1) * Real.sqrt (M 1 1) = M 1 1 := Real.mul_self_sqrt h11.le
          calc
            M 0 0 * M 1 1 + 2 * M 0 1 * Real.sqrt (M 1 1) * Real.sqrt (M 0 0) + M 1 1 * M 0 0
                = (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) *
                    (Real.sqrt (M 1 1) * Real.sqrt (M 1 1)) +
                  2 * M 0 1 * Real.sqrt (M 1 1) * Real.sqrt (M 0 0) +
                  (Real.sqrt (M 1 1) * Real.sqrt (M 1 1)) *
                    (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) := by rw [hs0, hs1]
            _ = 2 * (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) *
                  (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) := by ring
        rw [hid] at hv
        nlinarith
  · rintro ⟨hm00, hm11, hα⟩ x hx
    rw [hquad]
    have hs0 : Real.sqrt (M 0 0) ^ 2 = M 0 0 := Real.sq_sqrt hm00
    have hs1 : Real.sqrt (M 1 1) ^ 2 = M 1 1 := Real.sq_sqrt hm11
    have hsm : Real.sqrt (M 0 0 * M 1 1) = Real.sqrt (M 0 0) * Real.sqrt (M 1 1) :=
      Real.sqrt_mul hm00 _
    rw [hsm] at hα
    have hdecomp :
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 =
          (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 +
            2 * (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) * (x 0 * x 1) := by
      calc
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2
            = Real.sqrt (M 0 0) ^ 2 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 +
                Real.sqrt (M 1 1) ^ 2 * x 1 ^ 2 := by rw [hs0, hs1]
        _ = (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 +
              2 * (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) * (x 0 * x 1) := by ring
    rw [hdecomp]
    have hx01 : 0 ≤ x 0 * x 1 := mul_nonneg (hx 0) (hx 1)
    nlinarith [sq_nonneg (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1)]

/-- A symmetric $2 \times 2$ real matrix viewed as an order-2 cubic tensor is copositive if and
only if `0 ≤ M 0 0`, `0 ≤ M 1 1`, and `0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1)`. -/
theorem isCopositive_ofMatrix_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm) :
    (CubicTensor.ofMatrix M).IsCopositive ↔
      0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1) := by
  rw [← isCopositive_matrix_fin_two_iff hSymm, CubicTensor.isCopositive_iff,
    PaperLib.Matrix.isCopositive_iff]
  simp_rw [CubicTensor.homogForm_two_eq_dotProduct_mulVec, CubicTensor.toMatrix_ofMatrix]

/-- A symmetric $2 \times 2$ real matrix viewed as an order-2 cubic tensor is strictly copositive
if and only if `0 < M 0 0`, `0 < M 1 1`, and `0 < M 0 1 + Real.sqrt (M 0 0 * M 1 1)`. -/
theorem isStrictlyCopositive_ofMatrix_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) :
    (CubicTensor.ofMatrix M).IsStrictlyCopositive ↔
      0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M 0 1 + Real.sqrt (M 0 0 * M 1 1) := by
  rw [CubicTensor.isStrictlyCopositive_iff]
  have h10 : M 1 0 = M 0 1 := Matrix.IsSymm.apply hSymm 0 1
  have hquad (x : Fin 2 → ℝ) :
      (CubicTensor.ofMatrix M).homogForm x =
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    rw [CubicTensor.homogForm_two_eq_dotProduct_mulVec, CubicTensor.toMatrix_ofMatrix]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  constructor
  · intro h
    have hm00 : 0 < M 0 0 := by
      have hne : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
        have := congrFun e 0; norm_num at this
      have hv := h ![1, 0] (fun i ↦ by fin_cases i <;> norm_num) hne
      rw [hquad] at hv
      norm_num at hv
      exact hv
    have hm11 : 0 < M 1 1 := by
      have hne : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
        have := congrFun e 1; norm_num at this
      have hv := h ![0, 1] (fun i ↦ by fin_cases i <;> norm_num) hne
      rw [hquad] at hv
      norm_num at hv
      exact hv
    refine ⟨hm00, hm11, ?_⟩
    have hne : (![Real.sqrt (M 1 1), Real.sqrt (M 0 0)] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
      have h0 := congrFun e 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
      exact (Real.sqrt_pos.mpr hm11).ne' h0
    have hv := h ![Real.sqrt (M 1 1), Real.sqrt (M 0 0)]
      (fun i ↦ by fin_cases i <;> simp [Real.sqrt_nonneg]) hne
    rw [hquad] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt hm11.le,
      Real.sq_sqrt hm00.le] at hv
    rw [Real.sqrt_mul hm00.le]
    have hpos : 0 < Real.sqrt (M 0 0) * Real.sqrt (M 1 1) :=
      mul_pos (Real.sqrt_pos.mpr hm00) (Real.sqrt_pos.mpr hm11)
    have hid : M 0 0 * M 1 1 + 2 * M 0 1 * Real.sqrt (M 1 1) * Real.sqrt (M 0 0) +
        M 1 1 * M 0 0 =
        2 * (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) *
          (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) := by
      have hs0 : Real.sqrt (M 0 0) * Real.sqrt (M 0 0) = M 0 0 := Real.mul_self_sqrt hm00.le
      have hs1 : Real.sqrt (M 1 1) * Real.sqrt (M 1 1) = M 1 1 := Real.mul_self_sqrt hm11.le
      calc
        M 0 0 * M 1 1 + 2 * M 0 1 * Real.sqrt (M 1 1) * Real.sqrt (M 0 0) + M 1 1 * M 0 0
            = (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) *
                (Real.sqrt (M 1 1) * Real.sqrt (M 1 1)) +
              2 * M 0 1 * Real.sqrt (M 1 1) * Real.sqrt (M 0 0) +
              (Real.sqrt (M 1 1) * Real.sqrt (M 1 1)) *
                (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) := by rw [hs0, hs1]
        _ = 2 * (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) *
              (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) := by ring
    rw [hid] at hv
    nlinarith
  · rintro ⟨hm00, hm11, hα⟩ x hx hne
    rw [hquad]
    have hs0 : Real.sqrt (M 0 0) ^ 2 = M 0 0 := Real.sq_sqrt hm00.le
    have hs1 : Real.sqrt (M 1 1) ^ 2 = M 1 1 := Real.sq_sqrt hm11.le
    rw [Real.sqrt_mul hm00.le] at hα
    have hdecomp :
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 =
          (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 +
            2 * (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) * (x 0 * x 1) := by
      calc
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2
            = Real.sqrt (M 0 0) ^ 2 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 +
                Real.sqrt (M 1 1) ^ 2 * x 1 ^ 2 := by rw [hs0, hs1]
        _ = (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 +
              2 * (M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) * (x 0 * x 1) := by ring
    rw [hdecomp]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx 1) hx1.symm
      rw [hx0]
      have hpos : 0 < Real.sqrt (M 1 1) * x 1 := mul_pos (Real.sqrt_pos.mpr hm11) hx1_pos
      nlinarith [sq_pos_of_pos hpos]
    · by_cases hx1 : x 1 = 0
      · have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hx0)
        rw [hx1]
        have hpos : 0 < Real.sqrt (M 0 0) * x 0 := mul_pos (Real.sqrt_pos.mpr hm00) hx0_pos
        nlinarith [sq_pos_of_pos hpos]
      · have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hx0)
        have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx 1) (Ne.symm hx1)
        have hx01 : 0 < x 0 * x 1 := mul_pos hx0_pos hx1_pos
        nlinarith [sq_nonneg (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1)]

end Papers.arxiv_2411_07596
