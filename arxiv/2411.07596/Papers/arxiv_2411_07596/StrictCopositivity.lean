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

public import PaperLib.LinearAlgebra.StructuredTensor.Positivity

import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Criteria for Strict Copositivity of 4th-Order 3-Dimensional Tensors

Formalization under standard Lean axioms of Section 3 of Mingjun Sheng and Yisheng Song,
*The analytic criterion of strict copositivity for a 4th-order 3-dimensional tensor*
(`arXiv:2411.07596` (`v1`)).

## Main declarations

* `Papers.arxiv_2411_07596.mkSymmFourThree`,
  `Papers.arxiv_2411_07596.isSymmetric_mkSymmFourThree`,
  `Papers.arxiv_2411_07596.eq_mkSymmFourThree_of_isSymmetric`,
  `Papers.arxiv_2411_07596.homogForm_mkSymmFourThree`,
  `Papers.arxiv_2411_07596.homogForm_four_three_of_isSymmetric`: 15-parameter symmetric `(4, 3)`
  tensor constructor via mode-index multiplicities and exact 15-term ternary quartic expansion of
  `CubicTensor.homogForm`.
* `Papers.arxiv_2411_07596.isStrictlyCopositive_iff_eq_zero_and_exists_pos`,
  `Papers.arxiv_2411_07596.not_exists_pos_of_dim_zero`: intermediate-value characterization of
  strict copositivity via boundary-free vanishing on $\mathbb{R}_+^n$ together with a single
  positive witness on $\mathbb{R}_+^n \setminus \{0\}$, plus sharpness at $n = 0$.
* `Papers.arxiv_2411_07596.isStrictlyCopositive_four_three_unit_iff`: exact analytic criterion for
  strict copositivity of symmetric `(4, 3)` tensors with unit-magnitude entries $|t_{ijkl}| = 1$,
  $t_{iiii} = t_{iijj} = 1$, and $t_{iiij} t_{ijjj} = -1$.
* `Papers.arxiv_2411_07596.isStrictlyCopositive_four_three_neg_pair_iff`: exact analytic criterion
  $0 \le t_{0012} + t_{0112} + t_{0122}$ when $t_{iiii} = t_{iiij} = 1$, $t_{iijj} = -1$, and
  $t_{iijk} \in \{-1, 0, 1\}$.
* `Papers.arxiv_2411_07596.isStrictlyCopositive_four_three_of_sum_nonneg`,
  `Papers.arxiv_2411_07596.isStrictlyCopositive_four_three_of_entry_bounds`: sufficient entrywise
  comparison criteria for strict copositivity of general symmetric `(4, 3)` tensors.
* `Papers.arxiv_2411_07596.isStrictlyCopositive_four_three_neg_triple_iff`: exact analytic
  criterion when $t_{iiii} = t_{iiij} = 1$, $t_{iijk} = -1$, and $t_{iijj} \in \{-1, 0, 1\}$.
* `Papers.arxiv_2411_07596.unitStrictlyCoposWitness`,
  `Papers.arxiv_2411_07596.unitNonStrictlyCoposWitness`,
  `Papers.arxiv_2411_07596.negPairStrictlyCoposWitness`,
  `Papers.arxiv_2411_07596.negPairNonStrictlyCoposWitness`,
  `Papers.arxiv_2411_07596.sumNonnegWitness`,
  `Papers.arxiv_2411_07596.entryBoundsWitness`,
  `Papers.arxiv_2411_07596.negTripleStrictlyCoposWitness`,
  `Papers.arxiv_2411_07596.negTripleNonStrictlyCoposWitness`: concrete intended-domain witnesses
  establishing joint hypothesis satisfiability and strict separation for every criterion.

## Source correspondence

* `arXiv:2411.07596` (`v1`), Section 3:
  - `\label{thm:31}` -> `isStrictlyCopositive_iff_eq_zero_and_exists_pos` (generalized to arbitrary
    order `m` and `0 < n` without symmetry), `not_exists_pos_of_dim_zero`
  - `\label{thm:32}` -> `isStrictlyCopositive_four_three_unit_iff`
  - `\label{thm:33}` -> `isStrictlyCopositive_four_three_neg_pair_iff`
  - `\label{cor:34}` -> `isStrictlyCopositive_four_three_of_sum_nonneg`
  - `\label{cor:35}` -> `isStrictlyCopositive_four_three_of_entry_bounds`
  - `\label{thm:36}` -> `isStrictlyCopositive_four_three_neg_triple_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_07596

/-! ### Section 1: Symmetric `(4, 3)` constructor and homogeneous quartic expansion -/

/-- Construct a symmetric 4th-order 3-dimensional real tensor `CubicTensor 4 3 ℝ` from its 15
independent sorted-index entries via mode-index multiplicities `(c₀, c₁, c₂)`. -/
def mkSymmFourThree (t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
    t0011 t0022 t1122 t0012 t0112 t0122 : ℝ) : CubicTensor 4 3 ℝ :=
  fun idx ↦ match (CubicTensor.countModeIdx idx 0, CubicTensor.countModeIdx idx 1,
      CubicTensor.countModeIdx idx 2) with
    | (4, 0, 0) => t0000 | (0, 4, 0) => t1111 | (0, 0, 4) => t2222
    | (3, 1, 0) => t0001 | (3, 0, 1) => t0002 | (1, 3, 0) => t0111
    | (0, 3, 1) => t1112 | (1, 0, 3) => t0222 | (0, 1, 3) => t1222
    | (2, 2, 0) => t0011 | (2, 0, 2) => t0022 | (0, 2, 2) => t1122
    | (2, 1, 1) => t0012 | (1, 2, 1) => t0112 | (1, 1, 2) => t0122
    | _ => 0

/-- Definitional unfolding of `mkSymmFourThree` in terms of `CubicTensor.countModeIdx`. -/
theorem mkSymmFourThree_def (t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
    t0011 t0022 t1122 t0012 t0112 t0122 : ℝ) (idx : Fin 4 → Fin 3) :
    mkSymmFourThree t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
      t0011 t0022 t1122 t0012 t0112 t0122 idx =
    match (CubicTensor.countModeIdx idx 0, CubicTensor.countModeIdx idx 1,
        CubicTensor.countModeIdx idx 2) with
    | (4, 0, 0) => t0000 | (0, 4, 0) => t1111 | (0, 0, 4) => t2222
    | (3, 1, 0) => t0001 | (3, 0, 1) => t0002 | (1, 3, 0) => t0111
    | (0, 3, 1) => t1112 | (1, 0, 3) => t0222 | (0, 1, 3) => t1222
    | (2, 2, 0) => t0011 | (2, 0, 2) => t0022 | (0, 2, 2) => t1122
    | (2, 1, 1) => t0012 | (1, 2, 1) => t0112 | (1, 1, 2) => t0122
    | _ => 0 := rfl

private lemma countModeIdx_four (a b c d i : Fin 3) :
    CubicTensor.countModeIdx ![a, b, c, d] i =
      (if a = i then 1 else 0) + (if b = i then 1 else 0) +
        (if c = i then 1 else 0) + (if d = i then 1 else 0) := by
  rw [CubicTensor.countModeIdx_def, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr!

/-- Every tensor built by `mkSymmFourThree` is symmetric across all mode permutations. -/
theorem isSymmetric_mkSymmFourThree (t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
    t0011 t0022 t1122 t0012 t0112 t0122 : ℝ) :
    (mkSymmFourThree t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
      t0011 t0022 t1122 t0012 t0112 t0122).IsSymmetric := by
  rw [CubicTensor.isSymmetric_iff]
  intro π idx
  simp only [mkSymmFourThree_def, CubicTensor.countModeIdx_comp_perm]

@[simp, grind =] theorem mkSymmFourThree_0000 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 0, 0, 0] = a := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_1111 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![1, 1, 1, 1] = b := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_2222 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![2, 2, 2, 2] = c := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0001 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 0, 0, 1] = d := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0002 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 0, 0, 2] = e := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0111 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 1, 1, 1] = f := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_1112 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![1, 1, 1, 2] = g := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0222 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 2, 2, 2] = h := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_1222 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![1, 2, 2, 2] = i := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0011 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 0, 1, 1] = j := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0022 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 0, 2, 2] = k := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_1122 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![1, 1, 2, 2] = l := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0012 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 0, 1, 2] = m := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0112 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 1, 1, 2] = n := by
  simp [mkSymmFourThree_def, countModeIdx_four]
@[simp, grind =] theorem mkSymmFourThree_0122 (a b c d e f g h i j k l m n o : ℝ) :
    mkSymmFourThree a b c d e f g h i j k l m n o ![0, 1, 2, 2] = o := by
  simp [mkSymmFourThree_def, countModeIdx_four]

private lemma symm_swap01 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b c d : Fin 3) :
    T ![b, a, c, d] = T ![a, b, c, d] := by
  have h := (CubicTensor.isSymmetric_iff T).mp hSymm (Equiv.swap 0 1) ![a, b, c, d]
  convert h using 2; funext k; fin_cases k <;> rfl

private lemma symm_swap12 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, c, b, d] = T ![a, b, c, d] := by
  have h := (CubicTensor.isSymmetric_iff T).mp hSymm (Equiv.swap 1 2) ![a, b, c, d]
  convert h using 2; funext k; fin_cases k <;> rfl

private lemma symm_swap23 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, b, d, c] = T ![a, b, c, d] := by
  have h := (CubicTensor.isSymmetric_iff T).mp hSymm (Equiv.swap 2 3) ![a, b, c, d]
  convert h using 2; funext k; fin_cases k <;> rfl

private def minMax3 (x y : Fin 3) : Fin 3 × Fin 3 := if y < x then (y, x) else (x, y)

private lemma symm_minMax01 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b c d : Fin 3) :
    T ![(minMax3 a b).1, (minMax3 a b).2, c, d] = T ![a, b, c, d] := by
  dsimp only [minMax3]; split_ifs <;> [exact symm_swap01 hSymm a b c d; rfl]

private lemma symm_minMax12 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, (minMax3 b c).1, (minMax3 b c).2, d] = T ![a, b, c, d] := by
  dsimp only [minMax3]; split_ifs <;> [exact symm_swap12 hSymm a b c d; rfl]

private lemma symm_minMax23 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, b, (minMax3 c d).1, (minMax3 c d).2] = T ![a, b, c, d] := by
  dsimp only [minMax3]; split_ifs <;> [exact symm_swap23 hSymm a b c d; rfl]

/-- Every symmetric `(4, 3)` tensor coincides with `mkSymmFourThree` applied to its 15 sorted
representatives. -/
theorem eq_mkSymmFourThree_of_isSymmetric {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T = mkSymmFourThree
      (T ![0, 0, 0, 0]) (T ![1, 1, 1, 1]) (T ![2, 2, 2, 2])
      (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![0, 1, 1, 1])
      (T ![1, 1, 1, 2]) (T ![0, 2, 2, 2]) (T ![1, 2, 2, 2])
      (T ![0, 0, 1, 1]) (T ![0, 0, 2, 2]) (T ![1, 1, 2, 2])
      (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) := by
  set S := mkSymmFourThree
      (T ![0, 0, 0, 0]) (T ![1, 1, 1, 1]) (T ![2, 2, 2, 2])
      (T ![0, 0, 0, 1]) (T ![0, 0, 0, 2]) (T ![0, 1, 1, 1])
      (T ![1, 1, 1, 2]) (T ![0, 2, 2, 2]) (T ![1, 2, 2, 2])
      (T ![0, 0, 1, 1]) (T ![0, 0, 2, 2]) (T ![1, 1, 2, 2])
      (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2])
  have hSymmS : S.IsSymmetric := isSymmetric_mkSymmFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hSorted : ∀ a b c d : Fin 3, a ≤ b → b ≤ c → c ≤ d →
      T ![a, b, c, d] = S ![a, b, c, d] := by
    intro a b c d hab hbc hcd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | contradiction | simp [S]
  funext idx
  have hidx : idx = ![idx 0, idx 1, idx 2, idx 3] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hidx]
  set p1 := minMax3 (idx 0) (idx 1)
  set p2 := minMax3 p1.2 (idx 2)
  set p3 := minMax3 p2.2 (idx 3)
  set p4 := minMax3 p1.1 p2.1
  set p5 := minMax3 p4.2 p3.1
  set p6 := minMax3 p4.1 p5.1
  have hT : T ![idx 0, idx 1, idx 2, idx 3] = T ![p6.1, p6.2, p5.2, p3.2] := by
    rw [← symm_minMax01 hSymm (idx 0) (idx 1), ← symm_minMax12 hSymm p1.1 p1.2,
      ← symm_minMax23 hSymm p1.1 p2.1, ← symm_minMax01 hSymm p1.1 p2.1,
      ← symm_minMax12 hSymm p4.1 p4.2, ← symm_minMax01 hSymm p4.1 p5.1]
  have hS : S ![idx 0, idx 1, idx 2, idx 3] = S ![p6.1, p6.2, p5.2, p3.2] := by
    rw [← symm_minMax01 hSymmS (idx 0) (idx 1), ← symm_minMax12 hSymmS p1.1 p1.2,
      ← symm_minMax23 hSymmS p1.1 p2.1, ← symm_minMax01 hSymmS p1.1 p2.1,
      ← symm_minMax12 hSymmS p4.1 p4.2, ← symm_minMax01 hSymmS p4.1 p5.1]
  have hord : p6.1 ≤ p6.2 ∧ p6.2 ≤ p5.2 ∧ p5.2 ≤ p3.2 := by
    dsimp only [p6, p5, p4, p3, p2, p1, minMax3]
    split_ifs <;> simp only [Fin.le_iff_val_le_val, Fin.lt_def] at * <;> omega
  rw [hT, hS]
  exact hSorted p6.1 p6.2 p5.2 p3.2 hord.1 hord.2.1 hord.2.2

private lemma equiv_symm_entry {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric)
    (a b c d a' b' c' d' : Fin 3)
    (h0 : CubicTensor.countModeIdx ![a, b, c, d] 0 =
      CubicTensor.countModeIdx ![a', b', c', d'] 0)
    (h1 : CubicTensor.countModeIdx ![a, b, c, d] 1 =
      CubicTensor.countModeIdx ![a', b', c', d'] 1)
    (h2 : CubicTensor.countModeIdx ![a, b, c, d] 2 =
      CubicTensor.countModeIdx ![a', b', c', d'] 2) :
    T ![a, b, c, d] = T ![a', b', c', d'] := by
  conv_lhs => rw [eq_mkSymmFourThree_of_isSymmetric hSymm]
  conv_rhs => rw [eq_mkSymmFourThree_of_isSymmetric hSymm]
  simp only [mkSymmFourThree_def, h0, h1, h2]

private def equivFourThree : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 4 → Fin 3) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun idx := (idx 0, idx 1, idx 2, idx 3)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin3_4 (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, f a b c d =
      (f 0 0 0 0 + f 1 1 1 1 + f 2 2 2 2) +
      (f 0 0 0 1 + f 0 0 1 0 + f 0 1 0 0 + f 1 0 0 0) +
      (f 0 0 0 2 + f 0 0 2 0 + f 0 2 0 0 + f 2 0 0 0) +
      (f 0 1 1 1 + f 1 0 1 1 + f 1 1 0 1 + f 1 1 1 0) +
      (f 1 1 1 2 + f 1 1 2 1 + f 1 2 1 1 + f 2 1 1 1) +
      (f 0 2 2 2 + f 2 0 2 2 + f 2 2 0 2 + f 2 2 2 0) +
      (f 1 2 2 2 + f 2 1 2 2 + f 2 2 1 2 + f 2 2 2 1) +
      (f 0 0 1 1 + f 0 1 0 1 + f 0 1 1 0 + f 1 0 0 1 + f 1 0 1 0 + f 1 1 0 0) +
      (f 0 0 2 2 + f 0 2 0 2 + f 0 2 2 0 + f 2 0 0 2 + f 2 0 2 0 + f 2 2 0 0) +
      (f 1 1 2 2 + f 1 2 1 2 + f 1 2 2 1 + f 2 1 1 2 + f 2 1 2 1 + f 2 2 1 1) +
      (f 0 0 1 2 + f 0 0 2 1 + f 0 1 0 2 + f 0 1 2 0 + f 0 2 0 1 + f 0 2 1 0 +
        f 1 0 0 2 + f 1 0 2 0 + f 1 2 0 0 + f 2 0 0 1 + f 2 0 1 0 + f 2 1 0 0) +
      (f 0 1 1 2 + f 0 1 2 1 + f 0 2 1 1 + f 1 0 1 2 + f 1 0 2 1 + f 1 1 0 2 +
        f 1 1 2 0 + f 1 2 0 1 + f 1 2 1 0 + f 2 0 1 1 + f 2 1 0 1 + f 2 1 1 0) +
      (f 0 1 2 2 + f 0 2 1 2 + f 0 2 2 1 + f 1 0 2 2 + f 1 2 0 2 + f 1 2 2 0 +
        f 2 0 1 2 + f 2 0 2 1 + f 2 1 0 2 + f 2 1 2 0 + f 2 2 0 1 + f 2 2 1 0) := by
  simp only [Fin.sum_univ_three]
  ring

private lemma orbit_31 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b : Fin 3)
    (x : Fin 3 → ℝ) :
    T ![a, a, a, b] * (x a * x a * x a * x b) + T ![a, a, b, a] * (x a * x a * x b * x a) +
      T ![a, b, a, a] * (x a * x b * x a * x a) + T ![b, a, a, a] * (x b * x a * x a * x a) =
      4 * (T ![a, a, a, b] * x a ^ 3 * x b) := by
  have h1 := symm_swap23 hSymm a a a b; have h2 := (symm_swap12 hSymm a a b a).trans h1
  have h3 := (symm_swap01 hSymm a b a a).trans h2
  rw [h1, h2, h3]; ring

private lemma orbit_31_rev {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b : Fin 3)
    (x : Fin 3 → ℝ) :
    T ![a, b, b, b] * (x a * x b * x b * x b) + T ![b, a, b, b] * (x b * x a * x b * x b) +
      T ![b, b, a, b] * (x b * x b * x a * x b) + T ![b, b, b, a] * (x b * x b * x b * x a) =
      4 * (T ![a, b, b, b] * x a * x b ^ 3) := by
  have h1 := symm_swap01 hSymm a b b b; have h2 := (symm_swap12 hSymm b a b b).trans h1
  have h3 := (symm_swap23 hSymm b b a b).trans h2
  rw [h1, h2, h3]; ring

private lemma orbit_22 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (a b : Fin 3)
    (x : Fin 3 → ℝ) :
    T ![a, a, b, b] * (x a * x a * x b * x b) + T ![a, b, a, b] * (x a * x b * x a * x b) +
      T ![a, b, b, a] * (x a * x b * x b * x a) + T ![b, a, a, b] * (x b * x a * x a * x b) +
      T ![b, a, b, a] * (x b * x a * x b * x a) + T ![b, b, a, a] * (x b * x b * x a * x a) =
      6 * (T ![a, a, b, b] * x a ^ 2 * x b ^ 2) := by
  have h1 := symm_swap12 hSymm a a b b; have h2 := (symm_swap23 hSymm a b a b).trans h1
  have h3 := (symm_swap01 hSymm a b a b).trans h1; have h4 := (symm_swap23 hSymm b a a b).trans h3
  have h5 := (symm_swap12 hSymm b a b a).trans h4
  rw [h1, h2, h3, h4, h5]; ring

private lemma orbit_211_a {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (x : Fin 3 → ℝ) :
    T ![0, 0, 1, 2] * (x 0 * x 0 * x 1 * x 2) + T ![0, 0, 2, 1] * (x 0 * x 0 * x 2 * x 1) +
      T ![0, 1, 0, 2] * (x 0 * x 1 * x 0 * x 2) + T ![0, 1, 2, 0] * (x 0 * x 1 * x 2 * x 0) +
      T ![0, 2, 0, 1] * (x 0 * x 2 * x 0 * x 1) + T ![0, 2, 1, 0] * (x 0 * x 2 * x 1 * x 0) +
      T ![1, 0, 0, 2] * (x 1 * x 0 * x 0 * x 2) + T ![1, 0, 2, 0] * (x 1 * x 0 * x 2 * x 0) +
      T ![1, 2, 0, 0] * (x 1 * x 2 * x 0 * x 0) + T ![2, 0, 0, 1] * (x 2 * x 0 * x 0 * x 1) +
      T ![2, 0, 1, 0] * (x 2 * x 0 * x 1 * x 0) + T ![2, 1, 0, 0] * (x 2 * x 1 * x 0 * x 0) =
      12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2) := by
  have ha := symm_swap23 hSymm 0 0 1 2; have hb := symm_swap12 hSymm 0 0 1 2
  have hc := (symm_swap23 hSymm 0 1 0 2).trans hb; have hd := (symm_swap12 hSymm 0 0 2 1).trans ha
  have he := (symm_swap23 hSymm 0 2 0 1).trans hd; have hf := (symm_swap01 hSymm 0 1 0 2).trans hb
  have hg := (symm_swap23 hSymm 1 0 0 2).trans hf; have hh := (symm_swap12 hSymm 1 0 2 0).trans hg
  have hi := (symm_swap01 hSymm 0 2 0 1).trans hd; have hj := (symm_swap23 hSymm 2 0 0 1).trans hi
  have hk := (symm_swap12 hSymm 2 0 1 0).trans hj
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk]; ring

private lemma orbit_211_b {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (x : Fin 3 → ℝ) :
    T ![0, 1, 1, 2] * (x 0 * x 1 * x 1 * x 2) + T ![0, 1, 2, 1] * (x 0 * x 1 * x 2 * x 1) +
      T ![0, 2, 1, 1] * (x 0 * x 2 * x 1 * x 1) + T ![1, 0, 1, 2] * (x 1 * x 0 * x 1 * x 2) +
      T ![1, 0, 2, 1] * (x 1 * x 0 * x 2 * x 1) + T ![1, 1, 0, 2] * (x 1 * x 1 * x 0 * x 2) +
      T ![1, 1, 2, 0] * (x 1 * x 1 * x 2 * x 0) + T ![1, 2, 0, 1] * (x 1 * x 2 * x 0 * x 1) +
      T ![1, 2, 1, 0] * (x 1 * x 2 * x 1 * x 0) + T ![2, 0, 1, 1] * (x 2 * x 0 * x 1 * x 1) +
      T ![2, 1, 0, 1] * (x 2 * x 1 * x 0 * x 1) + T ![2, 1, 1, 0] * (x 2 * x 1 * x 1 * x 0) =
      12 * (T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2) := by
  have ha := symm_swap23 hSymm 0 1 1 2; have hb := (symm_swap12 hSymm 0 1 2 1).trans ha
  have hc := symm_swap01 hSymm 0 1 1 2; have hd := (symm_swap23 hSymm 1 0 1 2).trans hc
  have he := (symm_swap12 hSymm 1 0 1 2).trans hc; have hf := (symm_swap23 hSymm 1 1 0 2).trans he
  have hg := (symm_swap12 hSymm 1 0 2 1).trans hd; have hh := (symm_swap23 hSymm 1 2 0 1).trans hg
  have hi := (symm_swap01 hSymm 0 2 1 1).trans hb; have hj := (symm_swap12 hSymm 2 0 1 1).trans hi
  have hk := (symm_swap23 hSymm 2 1 0 1).trans hj
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk]; ring

private lemma orbit_211_c {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) (x : Fin 3 → ℝ) :
    T ![0, 1, 2, 2] * (x 0 * x 1 * x 2 * x 2) + T ![0, 2, 1, 2] * (x 0 * x 2 * x 1 * x 2) +
      T ![0, 2, 2, 1] * (x 0 * x 2 * x 2 * x 1) + T ![1, 0, 2, 2] * (x 1 * x 0 * x 2 * x 2) +
      T ![1, 2, 0, 2] * (x 1 * x 2 * x 0 * x 2) + T ![1, 2, 2, 0] * (x 1 * x 2 * x 2 * x 0) +
      T ![2, 0, 1, 2] * (x 2 * x 0 * x 1 * x 2) + T ![2, 0, 2, 1] * (x 2 * x 0 * x 2 * x 1) +
      T ![2, 1, 0, 2] * (x 2 * x 1 * x 0 * x 2) + T ![2, 1, 2, 0] * (x 2 * x 1 * x 2 * x 0) +
      T ![2, 2, 0, 1] * (x 2 * x 2 * x 0 * x 1) + T ![2, 2, 1, 0] * (x 2 * x 2 * x 1 * x 0) =
      12 * (T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  have ha := symm_swap12 hSymm 0 1 2 2; have hb := (symm_swap23 hSymm 0 2 1 2).trans ha
  have hc := symm_swap01 hSymm 0 1 2 2; have hd := (symm_swap12 hSymm 1 0 2 2).trans hc
  have he := (symm_swap23 hSymm 1 2 0 2).trans hd; have hf := (symm_swap01 hSymm 0 2 1 2).trans ha
  have hg := (symm_swap23 hSymm 2 0 1 2).trans hf; have hh := (symm_swap12 hSymm 2 0 1 2).trans hf
  have hi := (symm_swap23 hSymm 2 1 0 2).trans hh; have hj := (symm_swap12 hSymm 2 0 2 1).trans hg
  have hk := (symm_swap23 hSymm 2 2 0 1).trans hj
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk]; ring

/-- Exact 15-term homogeneous quartic expansion of `T.homogForm x` for any symmetric 4th-order
3-dimensional real tensor `T`. -/
theorem homogForm_four_three_of_isSymmetric {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric) (x : Fin 3 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 +
      4 * (T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + T ![0, 0, 0, 2] * x 0 ^ 3 * x 2 +
        T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 + T ![1, 1, 1, 2] * x 1 ^ 3 * x 2 +
        T ![0, 2, 2, 2] * x 0 * x 2 ^ 3 + T ![1, 2, 2, 2] * x 1 * x 2 ^ 3) +
      6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
      12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  rw [CubicTensor.homogForm_def, ← Equiv.sum_comp equivFourThree]
  simp only [Fintype.sum_prod_type]
  have heq : ∀ a b c d : Fin 3,
      (∏ i : Fin 4, x (equivFourThree (a, b, c, d) i)) = x a * x b * x c * x d := by
    intro a b c d
    rw [Fin.prod_univ_four]
    rfl
  simp_rw [heq]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      T ![a, b, c, d] * (x a * x b * x c * x d)) = _
  rw [sum_fin3_4, orbit_31 hSymm 0 1, orbit_31 hSymm 0 2, orbit_31_rev hSymm 0 1,
    orbit_31 hSymm 1 2, orbit_31_rev hSymm 0 2, orbit_31_rev hSymm 1 2,
    orbit_22 hSymm 0 1, orbit_22 hSymm 0 2, orbit_22 hSymm 1 2,
    orbit_211_a hSymm x, orbit_211_b hSymm x, orbit_211_c hSymm x]
  ring

/-- Exact 15-term ternary quartic expansion of `(mkSymmFourThree ...).homogForm x`. -/
theorem homogForm_mkSymmFourThree (t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
    t0011 t0022 t1122 t0012 t0112 t0122 : ℝ) (x : Fin 3 → ℝ) :
    (mkSymmFourThree t0000 t1111 t2222 t0001 t0002 t0111 t1112 t0222 t1222
      t0011 t0022 t1122 t0012 t0112 t0122).homogForm x =
      t0000 * x 0 ^ 4 + t1111 * x 1 ^ 4 + t2222 * x 2 ^ 4 +
      4 * (t0001 * x 0 ^ 3 * x 1 + t0002 * x 0 ^ 3 * x 2 +
        t0111 * x 0 * x 1 ^ 3 + t1112 * x 1 ^ 3 * x 2 +
        t0222 * x 0 * x 2 ^ 3 + t1222 * x 1 * x 2 ^ 3) +
      6 * (t0011 * x 0 ^ 2 * x 1 ^ 2 + t0022 * x 0 ^ 2 * x 2 ^ 2 +
        t1122 * x 1 ^ 2 * x 2 ^ 2) +
      12 * (t0012 * x 0 ^ 2 * x 1 * x 2 + t0112 * x 0 * x 1 ^ 2 * x 2 +
        t0122 * x 0 * x 1 * x 2 ^ 2) := by
  rw [homogForm_four_three_of_isSymmetric
    (isSymmetric_mkSymmFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
  simp

/-! ### Section 2: Intermediate-value characterization of strict copositivity -/

/-- A real cubic tensor `T` in positive dimension `0 < n` is strictly copositive if and only if
`T.homogForm x = 0` has only the trivial root `x = 0` on the nonnegative orthant $\mathbb{R}_+^n$
and `T.homogForm y > 0` holds at some nonzero nonnegative vector `y`. -/
theorem isStrictlyCopositive_iff_eq_zero_and_exists_pos {m n : ℕ} (hn : 0 < n)
    (T : CubicTensor m n ℝ) :
    T.IsStrictlyCopositive ↔
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → T.homogForm x = 0 → x = 0) ∧
        ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧ 0 < T.homogForm y := by
  rw [CubicTensor.isStrictlyCopositive_iff]
  constructor
  · intro hSC
    refine ⟨fun x hx0 hzero ↦ by by_contra hx; linarith [hSC x hx0 hx], ?_⟩
    let y : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have hy0 : ∀ i : Fin n, 0 ≤ y i := fun i ↦ by
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [y]
      · simp [y, Pi.single_eq_of_ne hi]
    have hy_ne : y ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 ⟨0, hn⟩; simp [y] at h1
    exact ⟨y, hy0, hy_ne, hSC y hy0 hy_ne⟩
  · rintro ⟨hZero, y, hy0, hy_ne, hy_pos⟩ u hu0 hu_ne
    by_contra hnot; push Not at hnot
    have hu_neg : T.homogForm u < 0 :=
      lt_of_le_of_ne hnot fun heq ↦ hu_ne (hZero u hu0 heq)
    let g : ℝ → ℝ := fun t ↦ T.homogForm ((1 - t) • u + t • y)
    have hlin : Continuous (fun t : ℝ ↦ (1 - t) • u + t • y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hg_cont : Continuous g := (CubicTensor.continuous_homogForm T).comp hlin
    have hg0 : g 0 = T.homogForm u := by simp [g]
    have hg1 : g 1 = T.homogForm y := by simp [g]
    have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨hg0 ▸ hu_neg.le, hg1 ▸ hy_pos.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hg_cont.continuousOn hmem
    let z : Fin n → ℝ := (1 - t) • u + t • y
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hz0 : ∀ i : Fin n, 0 ≤ z i := fun i ↦
      add_nonneg (mul_nonneg ht1 (hu0 i)) (mul_nonneg ht0 (hy0 i))
    have hz_eq : z = 0 := hZero z hz0 hgt
    rcases lt_or_ge 0 (1 - t) with hlt1 | hle1
    · apply hu_ne; funext i
      have hzi : (1 - t) * u i + t * y i = 0 := by simpa [z] using congrFun hz_eq i
      have hty : 0 ≤ t * y i := mul_nonneg ht0 (hy0 i)
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlt1) (hu0 i)
    · have hlt0 : 0 < t := by linarith
      apply hy_ne; funext i
      have hzi : (1 - t) * u i + t * y i = 0 := by simpa [z] using congrFun hz_eq i
      have h1tu : 0 ≤ (1 - t) * u i := mul_nonneg ht1 (hu0 i)
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlt0) (hy0 i)

/-- Sharpness of `0 < n` in `isStrictlyCopositive_iff_eq_zero_and_exists_pos`: in dimension `n = 0`,
every tensor is vacuously strictly copositive while no nonzero vector `y` exists. -/
theorem not_exists_pos_of_dim_zero (T : CubicTensor 4 0 ℝ) :
    T.IsStrictlyCopositive ∧
      ¬ ∃ y : Fin 0 → ℝ, (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧ 0 < T.homogForm y := by
  rw [CubicTensor.isStrictlyCopositive_iff]
  refine ⟨fun x _ hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx,
    fun ⟨y, _, hy, _⟩ ↦ hy (funext fun i ↦ Fin.elim0 i)⟩

/-! ### Section 3: Nonnegative sector decomposition of extremal ternary quartics -/

private lemma three_nonneg_sectors {P : ℝ → ℝ → ℝ → Prop} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → P u (u + v) (u + v + w))
    (h1 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → P u (u + v + w) (u + v))
    (h2 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → P (u + v) u (u + v + w))
    (h3 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → P (u + v) (u + v + w) u)
    (h4 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → P (u + v + w) u (u + v))
    (h5 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → P (u + v + w) (u + v) u) :
    P a b c := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · convert h0 a (b - a) (c - b) ha (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc) using 1 <;> ring
  · rcases le_total a c with hac | hca
    · convert h1 a (c - a) (b - c) ha (sub_nonneg.mpr hac) (sub_nonneg.mpr hcb) using 1 <;> ring
    · convert h3 c (a - c) (b - a) hc (sub_nonneg.mpr hca) (sub_nonneg.mpr hab) using 1 <;> ring
  · rcases le_total a c with hac | hca
    · convert h2 b (a - b) (c - a) hb (sub_nonneg.mpr hba) (sub_nonneg.mpr hac) using 1 <;> ring
    · convert h4 b (c - b) (a - c) hb (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca) using 1 <;> ring
  · convert h5 c (b - c) (a - b) hc (sub_nonneg.mpr hcb) (sub_nonneg.mpr hba) using 1 <;> ring

private lemma uvw_eq_zero_of_pow_four {u v w r : ℝ} (hr : 0 ≤ r)
    (h : u ^ 4 + v ^ 4 + w ^ 4 + r ≤ 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hv4 : 0 ≤ v ^ 4 := by positivity
  have hw4 : 0 ≤ w ^ 4 := by positivity
  exact ⟨(pow_eq_zero_iff (by norm_num)).mp (by linarith : u ^ 4 = 0),
    (pow_eq_zero_iff (by norm_num)).mp (by linarith : v ^ 4 = 0),
    (pow_eq_zero_iff (by norm_num)).mp (by linarith : w ^ 4 = 0)⟩

private lemma uvw_eq_zero_of_sq_skew {u v w r : ℝ} (hr : 0 ≤ r)
    (h : u ^ 4 + v ^ 4 + (2 * u * w - w ^ 2) ^ 2 + r ≤ 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hv4 : 0 ≤ v ^ 4 := by positivity
  have hsq : 0 ≤ (2 * u * w - w ^ 2) ^ 2 := by positivity
  have hu : u = 0 := (pow_eq_zero_iff (by norm_num)).mp (by linarith : u ^ 4 = 0)
  have hv : v = 0 := (pow_eq_zero_iff (by norm_num)).mp (by linarith : v ^ 4 = 0)
  have hw0 : w ^ 4 = 0 := by
    have hsq0 : (2 * u * w - w ^ 2) ^ 2 = 0 := by linarith
    rw [hu] at hsq0; nlinarith
  exact ⟨hu, hv, (pow_eq_zero_iff (by norm_num)).mp hw0⟩

private lemma eq_zero_of_quartic_sectors {Q : ℝ → ℝ → ℝ → ℝ}
    (h0 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ Q u (u + v) (u + v + w) - (u ^ 4 + v ^ 4 + w ^ 4))
    (h1 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ Q u (u + v + w) (u + v) - (u ^ 4 + v ^ 4 + w ^ 4))
    (h2 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ Q (u + v) u (u + v + w) - (u ^ 4 + v ^ 4 + w ^ 4))
    (h3 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ Q (u + v) (u + v + w) u - (u ^ 4 + v ^ 4 + w ^ 4))
    (h4 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ Q (u + v + w) u (u + v) - (u ^ 4 + v ^ 4 + w ^ 4))
    (h5 : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ Q (u + v + w) (u + v) u - (u ^ 4 + v ^ 4 + w ^ 4))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hle : Q a b c ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  revert hle
  refine three_nonneg_sectors (P := fun x y z ↦ Q x y z ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0)
    ha hb hc ?_ ?_ ?_ ?_ ?_ ?_
  · intro u v w hu hv hw h; obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v)
      (w := w) (h0 u v w hu hv hw) (by linarith); exact ⟨hu0, by linarith, by linarith⟩
  · intro u v w hu hv hw h; obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v)
      (w := w) (h1 u v w hu hv hw) (by linarith); exact ⟨hu0, by linarith, by linarith⟩
  · intro u v w hu hv hw h; obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v)
      (w := w) (h2 u v w hu hv hw) (by linarith); exact ⟨by linarith, hu0, by linarith⟩
  · intro u v w hu hv hw h; obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v)
      (w := w) (h3 u v w hu hv hw) (by linarith); exact ⟨by linarith, by linarith, hu0⟩
  · intro u v w hu hv hw h; obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v)
      (w := w) (h4 u v w hu hv hw) (by linarith); exact ⟨by linarith, hu0, by linarith⟩
  · intro u v w hu hv hw h; obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v)
      (w := w) (h5 u v w hu hv hw) (by linarith); exact ⟨by linarith, by linarith, hu0⟩

private def quartic32A (a b c : ℝ) : ℝ :=
  (a + b + c) ^ 4 - 8 * (a * b ^ 3 + a * c ^ 3 + b * c ^ 3) - 24 * a * b * c * (a + b)

private def quartic32B (a b c : ℝ) : ℝ :=
  (a + b + c) ^ 4 - 8 * (a * b ^ 3 + a ^ 3 * c + b * c ^ 3) - 24 * a * b * c * (a + b)

private def quartic33A (a b c : ℝ) : ℝ :=
  (a + b + c) ^ 4 - 12 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) -
    12 * a * b * c * (2 * a + c)

private def quartic33B (a b c : ℝ) : ℝ :=
  (a + b + c) ^ 4 - 12 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) -
    12 * a * b * c * (a + b + c)

private def quartic36 (a b c : ℝ) : ℝ :=
  (a + b + c) ^ 4 - 6 * b ^ 2 * c ^ 2 - 24 * a * b * c * (a + b + c)

private lemma eq_zero_of_quartic32A_nonpos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : quartic32A a b c ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  revert h
  refine three_nonneg_sectors (P := fun x y z ↦ quartic32A x y z ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0)
    ha hb hc ?_ ?_ ?_ ?_ ?_ ?_
  · intro u v w hu hv hw hle; have hr : 0 ≤ quartic32A u (u + v) (u + v + w) -
        (u ^ 4 + v ^ 4 + (2 * u * w - w ^ 2) ^ 2) := by dsimp only [quartic32A]; ring_nf; positivity
    obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_sq_skew (u := u) (v := v) (w := w) hr (by linarith)
    exact ⟨hu0, by linarith, by linarith⟩
  · intro u v w hu hv hw hle; have hr : 0 ≤ quartic32A u (u + v + w) (u + v) -
        (u ^ 4 + v ^ 4 + w ^ 4) := by dsimp only [quartic32A]; ring_nf; positivity
    obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v) (w := w) hr (by linarith)
    exact ⟨hu0, by linarith, by linarith⟩
  · intro u v w hu hv hw hle; have hr : 0 ≤ quartic32A (u + v) u (u + v + w) -
        (u ^ 4 + v ^ 4 + (2 * u * w - w ^ 2) ^ 2) := by dsimp only [quartic32A]; ring_nf; positivity
    obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_sq_skew (u := u) (v := v) (w := w) hr (by linarith)
    exact ⟨by linarith, hu0, by linarith⟩
  · intro u v w hu hv hw hle; have hr : 0 ≤ quartic32A (u + v) (u + v + w) u -
        (u ^ 4 + v ^ 4 + w ^ 4) := by dsimp only [quartic32A]; ring_nf; positivity
    obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v) (w := w) hr (by linarith)
    exact ⟨by linarith, by linarith, hu0⟩
  · intro u v w hu hv hw hle; have hr : 0 ≤ quartic32A (u + v + w) u (u + v) -
        (u ^ 4 + v ^ 4 + w ^ 4) := by dsimp only [quartic32A]; ring_nf; positivity
    obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v) (w := w) hr (by linarith)
    exact ⟨by linarith, hu0, by linarith⟩
  · intro u v w hu hv hw hle; have hr : 0 ≤ quartic32A (u + v + w) (u + v) u -
        (u ^ 4 + v ^ 4 + w ^ 4) := by dsimp only [quartic32A]; ring_nf; positivity
    obtain ⟨hu0, hv0, hw0⟩ := uvw_eq_zero_of_pow_four (u := u) (v := v) (w := w) hr (by linarith)
    exact ⟨by linarith, by linarith, hu0⟩

private lemma eq_zero_of_quartic32B_nonpos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : quartic32B a b c ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  eq_zero_of_quartic_sectors
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic32B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic32B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic32B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic32B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic32B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic32B]; ring_nf; positivity) ha hb hc h

private lemma eq_zero_of_quartic33A_nonpos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : quartic33A a b c ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  eq_zero_of_quartic_sectors
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33A]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33A]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33A]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33A]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33A]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33A]; ring_nf; positivity) ha hb hc h

private lemma eq_zero_of_quartic33B_nonpos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : quartic33B a b c ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  eq_zero_of_quartic_sectors
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33B]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic33B]; ring_nf; positivity) ha hb hc h

private lemma eq_zero_of_quartic36_nonpos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : quartic36 a b c ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  eq_zero_of_quartic_sectors
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic36]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic36]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic36]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic36]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic36]; ring_nf; positivity)
    (fun _ _ _ _ _ _ ↦ by dsimp only [quartic36]; ring_nf; positivity) ha hb hc h

/-! ### Section 4: Unit-entry symmetric `(4, 3)` tensors -/

private def unitBasePoly (s01 s02 s12 a b c : ℝ) : ℝ :=
  a ^ 4 + b ^ 4 + c ^ 4 +
    4 * (s01 * a ^ 3 * b + s02 * a ^ 3 * c - s01 * a * b ^ 3 +
      s12 * b ^ 3 * c - s02 * a * c ^ 3 - s12 * b * c ^ 3) +
    6 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) +
    12 * (-a ^ 2 * b * c - a * b ^ 2 * c + a * b * c ^ 2)

private lemma eq_zero_of_unitBasePoly_nonpos {s01 s02 s12 a b c : ℝ}
    (hs01 : s01 = 1 ∨ s01 = -1) (hs02 : s02 = 1 ∨ s02 = -1) (hs12 : s12 = 1 ∨ s12 = -1)
    (hp0 : 0 ≤ s01 + s02) (hp1 : 0 ≤ -s01 + s12)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : unitBasePoly s01 s02 s12 a b c ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases hs01 with rfl | rfl <;> rcases hs02 with rfl | rfl <;> rcases hs12 with rfl | rfl
  · have heq : unitBasePoly 1 1 1 a b c = quartic32A a b c := by
      dsimp only [unitBasePoly, quartic32A]; ring
    exact eq_zero_of_quartic32A_nonpos ha hb hc (heq ▸ hle)
  · linarith
  · have heq : unitBasePoly 1 (-1) 1 a b c = quartic32B a b c := by
      dsimp only [unitBasePoly, quartic32B]; ring
    exact eq_zero_of_quartic32B_nonpos ha hb hc (heq ▸ hle)
  · linarith
  · have heq : unitBasePoly (-1) 1 1 a b c = quartic32A b a c := by
      dsimp only [unitBasePoly, quartic32A]; ring
    obtain ⟨hb0, ha0, hc0⟩ := eq_zero_of_quartic32A_nonpos hb ha hc (heq ▸ hle)
    exact ⟨ha0, hb0, hc0⟩
  · have heq : unitBasePoly (-1) 1 (-1) a b c = quartic32B b a c := by
      dsimp only [unitBasePoly, quartic32B]; ring
    obtain ⟨hb0, ha0, hc0⟩ := eq_zero_of_quartic32B_nonpos hb ha hc (heq ▸ hle)
    exact ⟨ha0, hb0, hc0⟩
  · linarith
  · linarith

private lemma eq_neg_of_abs_one_and_mul_neg_one {u v : ℝ} (hu : |u| = 1) (huv : u * v = -1) :
    v = -u := by
  have hsq : u ^ 2 = 1 := by rw [← sq_abs, hu, one_pow]
  rcases mul_eq_zero.mp (by linear_combination huv + hsq : u * (v + u) = 0) with h0 | h0
  · exfalso; rw [h0, abs_zero] at hu; norm_num at hu
  · linarith

private lemma homogForm_e0 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T.homogForm ![1, 0, 0] = T ![0, 0, 0, 0] := by
  rw [homogForm_four_three_of_isSymmetric hSymm]; simp

private lemma mkSymmFourThree_diag_one (a b c d e f g h i j k l : ℝ) :
    ∀ idx : Fin 3, mkSymmFourThree 1 1 1 a b c d e f g h i j k l ![idx, idx, idx, idx] = 1 :=
  fun idx ↦ by fin_cases idx <;> simp

private lemma mkSymmFourThree_threeOne_one (t0000 t1111 t2222 p01 p02 p12 c0 c1 c2 : ℝ) :
    ∀ i j : Fin 3, i ≠ j →
      mkSymmFourThree t0000 t1111 t2222 1 1 1 1 1 1 p01 p02 p12 c0 c1 c2 ![i, i, i, j] = 1 :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
    first | contradiction | simp [mkSymmFourThree_def, countModeIdx_four]

private lemma mkSymmFourThree_twoTwo_eq (t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p c0 c1 c2 : ℝ) :
    ∀ i j : Fin 3, i ≠ j →
      mkSymmFourThree t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p p p c0 c1 c2 ![i, i, j, j] = p :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
    first | contradiction | simp [mkSymmFourThree_def, countModeIdx_four]

private lemma mkSymmFourThree_twoOneOne_mem (t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p01 p02 p12
    c0 c1 c2 : ℝ) (hc0 : c0 ∈ ({-1, 0, 1} : Set ℝ)) (hc1 : c1 ∈ ({-1, 0, 1} : Set ℝ))
    (hc2 : c2 ∈ ({-1, 0, 1} : Set ℝ)) :
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      mkSymmFourThree t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p01 p02 p12 c0 c1 c2
        ![i, i, j, k] ∈ ({-1, 0, 1} : Set ℝ) :=
  fun i j k hij hik hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | simp [mkSymmFourThree_def, countModeIdx_four, hc0, hc1, hc2]

private lemma mkSymmFourThree_twoOneOne_eq (t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p01 p02 p12
    c : ℝ) : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      mkSymmFourThree t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p01 p02 p12 c c c ![i, i, j, k] = c :=
  fun i j k hij hik hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | simp [mkSymmFourThree_def, countModeIdx_four]

private lemma mkSymmFourThree_twoTwo_mem (t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p01 p02 p12
    c0 c1 c2 : ℝ) (hp01 : p01 ∈ ({-1, 0, 1} : Set ℝ)) (hp02 : p02 ∈ ({-1, 0, 1} : Set ℝ))
    (hp12 : p12 ∈ ({-1, 0, 1} : Set ℝ)) :
    ∀ i j : Fin 3, i ≠ j →
      mkSymmFourThree t0000 t1111 t2222 b0 b1 b2 b3 b4 b5 p01 p02 p12 c0 c1 c2
        ![i, i, j, j] ∈ ({-1, 0, 1} : Set ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
    first | contradiction | simp [mkSymmFourThree_def, countModeIdx_four, hp01, hp02, hp12]

private lemma homogForm_111_pos_of_sc {T : CubicTensor 4 3 ℝ} (hSC : T.IsStrictlyCopositive) :
    0 < T.homogForm ![1, 1, 1] :=
  (CubicTensor.isStrictlyCopositive_iff T).mp hSC ![1, 1, 1]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)

private lemma isStrictlyCopositive_of_zero_only_diag_one {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric) (h0 : T ![0, 0, 0, 0] = 1)
    (hZero : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → T.homogForm x = 0 → x = 0) :
    T.IsStrictlyCopositive :=
  (isStrictlyCopositive_iff_eq_zero_and_exists_pos (by decide : 0 < 3) T).mpr
    ⟨hZero, ![1, 0, 0], fun i ↦ by fin_cases i <;> norm_num,
      fun h ↦ by have hz := congrFun h 0; norm_num at hz,
      by rw [homogForm_e0 hSymm, h0]; norm_num⟩

/-- Analytic necessary and sufficient condition for strict copositivity of a symmetric `(4, 3)`
tensor with $|t_{ijkl}| = 1$, $t_{iiii} = t_{iijj} = 1$, and $t_{iiij} t_{ijjj} = -1$ for all
$i \neq j$. -/
theorem isStrictlyCopositive_four_three_unit_iff {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric) (hUnit : ∀ idx, |T idx| = 1)
    (hDiag : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hPair : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (hSkew : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] * T ![i, j, j, j] = -1) :
    T.IsStrictlyCopositive ↔
      (T ![0, 0, 1, 2] = 1 ∨ T ![0, 1, 1, 2] = 1 ∨ T ![0, 1, 2, 2] = 1) ∧
        ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
          T ![i, i, j, k] = -1 → 0 ≤ T ![i, i, i, j] + T ![i, i, i, k] := by
  have hs01 : T ![0, 1, 1, 1] = -T ![0, 0, 0, 1] :=
    eq_neg_of_abs_one_and_mul_neg_one (hUnit ![0, 0, 0, 1]) (hSkew 0 1 (by decide))
  have hs02 : T ![0, 2, 2, 2] = -T ![0, 0, 0, 2] :=
    eq_neg_of_abs_one_and_mul_neg_one (hUnit ![0, 0, 0, 2]) (hSkew 0 2 (by decide))
  have hs12 : T ![1, 2, 2, 2] = -T ![1, 1, 1, 2] :=
    eq_neg_of_abs_one_and_mul_neg_one (hUnit ![1, 1, 1, 2]) (hSkew 1 2 (by decide))
  have h10 : T ![1, 1, 1, 0] = T ![0, 1, 1, 1] := equiv_symm_entry hSymm 1 1 1 0 0 1 1 1
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
  have h20 : T ![2, 2, 2, 0] = T ![0, 2, 2, 2] := equiv_symm_entry hSymm 2 2 2 0 0 2 2 2
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
  have h21 : T ![2, 2, 2, 1] = T ![1, 2, 2, 2] := equiv_symm_entry hSymm 2 2 2 1 1 2 2 2
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
  have hc0_pm := eq_or_eq_neg_of_abs_eq (hUnit ![0, 0, 1, 2])
  have hc1_pm := eq_or_eq_neg_of_abs_eq (hUnit ![0, 1, 1, 2])
  have hc2_pm := eq_or_eq_neg_of_abs_eq (hUnit ![0, 1, 2, 2])
  have hs01_pm := eq_or_eq_neg_of_abs_eq (hUnit ![0, 0, 0, 1])
  have hs02_pm := eq_or_eq_neg_of_abs_eq (hUnit ![0, 0, 0, 2])
  have hs12_pm := eq_or_eq_neg_of_abs_eq (hUnit ![1, 1, 1, 2])
  have hExp (x : Fin 3 → ℝ) : T.homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
      4 * (T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + T ![0, 0, 0, 2] * x 0 ^ 3 * x 2 -
        T ![0, 0, 0, 1] * x 0 * x 1 ^ 3 + T ![1, 1, 1, 2] * x 1 ^ 3 * x 2 -
        T ![0, 0, 0, 2] * x 0 * x 2 ^ 3 - T ![1, 1, 1, 2] * x 1 * x 2 ^ 3) +
      6 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) +
      12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
    rw [homogForm_four_three_of_isSymmetric hSymm, hDiag 0, hDiag 1, hDiag 2,
      hPair 0 1 (by decide), hPair 0 2 (by decide), hPair 1 2 (by decide), hs01, hs02, hs12]
    ring
  constructor
  · intro hSC
    have h111 : 0 < T.homogForm ![1, 1, 1] := homogForm_111_pos_of_sc hSC
    rw [CubicTensor.isStrictlyCopositive_iff] at hSC
    rw [hExp] at h111
    have hor : T ![0, 0, 1, 2] = 1 ∨ T ![0, 1, 1, 2] = 1 ∨ T ![0, 1, 2, 2] = 1 := by
      rcases hc0_pm with h0 | h0 <;> rcases hc1_pm with h1 | h1 <;> rcases hc2_pm with h2 | h2
      · exact Or.inl h0
      · exact Or.inl h0
      · exact Or.inl h0
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · rw [h0, h1, h2] at h111; norm_num at h111
    refine ⟨hor, fun i j k hij hjk hik hiijk ↦ ?_⟩
    have hc0_le : T ![0, 0, 1, 2] ≤ 1 := (le_abs_self _).trans_eq (hUnit ![0, 0, 1, 2])
    have hc1_le : T ![0, 1, 1, 2] ≤ 1 := (le_abs_self _).trans_eq (hUnit ![0, 1, 1, 2])
    have hc2_le : T ![0, 1, 2, 2] ≤ 1 := (le_abs_self _).trans_eq (hUnit ![0, 1, 2, 2])
    have hsym_0021 : T ![0, 0, 2, 1] = T ![0, 0, 1, 2] := equiv_symm_entry hSymm 0 0 2 1 0 0 1 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have hsym_1102 : T ![1, 1, 0, 2] = T ![0, 1, 1, 2] := equiv_symm_entry hSymm 1 1 0 2 0 1 1 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have hsym_1120 : T ![1, 1, 2, 0] = T ![0, 1, 1, 2] := equiv_symm_entry hSymm 1 1 2 0 0 1 1 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have hsym_2201 : T ![2, 2, 0, 1] = T ![0, 1, 2, 2] := equiv_symm_entry hSymm 2 2 0 1 0 1 2 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have hsym_2210 : T ![2, 2, 1, 0] = T ![0, 1, 2, 2] := equiv_symm_entry hSymm 2 2 1 0 0 1 2 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have h311 (hc0 : T ![0, 0, 1, 2] = -1) (h01 : T ![0, 0, 0, 1] = -1)
        (h02 : T ![0, 0, 0, 2] = -1) : False := by
      have h := hSC ![3, 1, 1] (fun l ↦ by fin_cases l <;> norm_num)
        (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)
      rw [hExp, hc0, h01, h02] at h; norm_num at h; linarith
    have h131 (hc1 : T ![0, 1, 1, 2] = -1) (h01 : T ![0, 0, 0, 1] = 1)
        (h12 : T ![1, 1, 1, 2] = -1) : False := by
      have h := hSC ![1, 3, 1] (fun l ↦ by fin_cases l <;> norm_num)
        (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)
      rw [hExp, hc1, h01, h12] at h; norm_num at h; linarith
    have h113 (hc2 : T ![0, 1, 2, 2] = -1) (h02 : T ![0, 0, 0, 2] = 1)
        (h12 : T ![1, 1, 1, 2] = 1) : False := by
      have h := hSC ![1, 1, 3] (fun l ↦ by fin_cases l <;> norm_num)
        (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)
      rw [hExp, hc2, h02, h12] at h; norm_num at h; linarith
    have hstep0 (hc0 : T ![0, 0, 1, 2] = -1) : 0 ≤ T ![0, 0, 0, 1] + T ![0, 0, 0, 2] := by
      by_contra hneg; rcases hs01_pm with ha | ha <;> rcases hs02_pm with hb | hb <;>
        first | exact absurd (by linarith : 0 ≤ T ![0, 0, 0, 1] + T ![0, 0, 0, 2]) hneg |
          exact h311 hc0 ha hb
    have hstep1 (hc1 : T ![0, 1, 1, 2] = -1) : 0 ≤ T ![1, 1, 1, 0] + T ![1, 1, 1, 2] := by
      rw [h10, hs01]; by_contra hneg
      rcases hs01_pm with ha | ha <;> rcases hs12_pm with hb | hb <;>
        first | exact absurd (by linarith : 0 ≤ -T ![0, 0, 0, 1] + T ![1, 1, 1, 2]) hneg |
          exact h131 hc1 ha hb
    have hstep2 (hc2 : T ![0, 1, 2, 2] = -1) : 0 ≤ T ![2, 2, 2, 0] + T ![2, 2, 2, 1] := by
      rw [h20, h21, hs02, hs12]; by_contra hneg
      rcases hs02_pm with ha | ha <;> rcases hs12_pm with hb | hb <;>
        first | exact absurd (by linarith : 0 ≤ -T ![0, 0, 0, 2] + -T ![1, 1, 1, 2]) hneg |
          exact h113 hc2 ha hb
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | exact hstep0 hiijk |
        (rw [add_comm]; exact hstep0 (hsym_0021.symm.trans hiijk)) |
        exact hstep1 (hsym_1102.symm.trans hiijk) |
        (rw [add_comm]; exact hstep1 (hsym_1120.symm.trans hiijk)) |
        exact hstep2 (hsym_2201.symm.trans hiijk) |
        (rw [add_comm]; exact hstep2 (hsym_2210.symm.trans hiijk))
  · rintro ⟨hor, hcond⟩
    refine isStrictlyCopositive_of_zero_only_diag_one hSymm (hDiag 0) ?_
    have hcond0 : T ![0, 0, 1, 2] = -1 → 0 ≤ T ![0, 0, 0, 1] + T ![0, 0, 0, 2] :=
      hcond 0 1 2 (by decide) (by decide) (by decide)
    have hcond1 : T ![0, 1, 1, 2] = -1 → 0 ≤ -T ![0, 0, 0, 1] + T ![1, 1, 1, 2] := fun hc1 ↦ by
      have hs : T ![1, 1, 0, 2] = -1 := (equiv_symm_entry hSymm 1 1 0 2 0 1 1 2
        (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
        (by simp [countModeIdx_four])).trans hc1
      have h := hcond 1 0 2 (by decide) (by decide) (by decide) hs
      rwa [h10, hs01] at h
    have hcond2 : T ![0, 1, 2, 2] = -1 → 0 ≤ -T ![0, 0, 0, 2] - T ![1, 1, 1, 2] := fun hc2 ↦ by
      have hs : T ![2, 2, 0, 1] = -1 := (equiv_symm_entry hSymm 2 2 0 1 0 1 2 2
        (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
        (by simp [countModeIdx_four])).trans hc2
      have h := hcond 2 0 1 (by decide) (by decide) (by decide) hs
      rw [h20, h21, hs02, hs12] at h; linarith
    have hc0_ge : -1 ≤ T ![0, 0, 1, 2] := by rcases hc0_pm with h | h <;> linarith
    have hc1_ge : -1 ≤ T ![0, 1, 1, 2] := by rcases hc1_pm with h | h <;> linarith
    have hc2_ge : -1 ≤ T ![0, 1, 2, 2] := by rcases hc2_pm with h | h <;> linarith
    have hc0_nn : 0 ≤ T ![0, 0, 1, 2] + 1 := by linarith
    have hc1_nn : 0 ≤ T ![0, 1, 1, 2] + 1 := by linarith
    have hc2_nn : 0 ≤ T ![0, 1, 2, 2] + 1 := by linarith
    set s01 := T ![0, 0, 0, 1]; set s02 := T ![0, 0, 0, 2]; set s12 := T ![1, 1, 1, 2]
    have hdom :
        (0 ≤ s01 + s02 ∧ 0 ≤ -s01 + s12 ∧ T ![0, 1, 2, 2] = 1) ∨
        (0 ≤ s01 + s02 ∧ 0 ≤ -s02 - s12 ∧ T ![0, 1, 1, 2] = 1) ∨
        (0 ≤ -s01 + s12 ∧ 0 ≤ -s02 - s12 ∧ T ![0, 0, 1, 2] = 1) := by
      by_cases hp0 : 0 ≤ s01 + s02
      · by_cases hp1 : 0 ≤ -s01 + s12
        · by_cases hp2 : 0 ≤ -s02 - s12
          · rcases hor with h0 | h1 | h2
            · exact Or.inr (Or.inr ⟨hp1, hp2, h0⟩)
            · exact Or.inr (Or.inl ⟨hp0, hp2, h1⟩)
            · exact Or.inl ⟨hp0, hp1, h2⟩
          · exact Or.inl ⟨hp0, hp1, hc2_pm.elim id fun h ↦ absurd (hcond2 h) hp2⟩
        · have hs12_eq : s12 = -1 := by
            rcases hs01_pm with ha | ha <;> rcases hs12_pm with hb | hb <;>
              first | exact hb | linarith
          have hp2 : 0 ≤ -s02 - s12 := by rcases hs02_pm with hb | hb <;> linarith
          exact Or.inr (Or.inl ⟨hp0, hp2, hc1_pm.elim id fun h ↦ absurd (hcond1 h) hp1⟩)
      · have hs0_both : s01 = -1 ∧ s02 = -1 := by
          rcases hs01_pm with ha | ha <;> rcases hs02_pm with hb | hb <;>
            first | exact ⟨ha, hb⟩ | linarith
        have hp1 : 0 ≤ -s01 + s12 := by rcases hs12_pm with hb | hb <;> linarith [hs0_both.1]
        have hp2 : 0 ≤ -s02 - s12 := by rcases hs12_pm with hb | hb <;> linarith [hs0_both.2]
        exact Or.inr (Or.inr ⟨hp1, hp2, hc0_pm.elim id fun h ↦ absurd (hcond0 h) hp0⟩)
    intro x hx0 hzero; have hx00 := hx0 0; have hx01 := hx0 1; have hx02 := hx0 2
    rw [hExp] at hzero
    rcases hdom with ⟨hp0, hp1, hc2⟩ | ⟨hp0, hp2, hc1⟩ | ⟨hp1, hp2, hc0⟩
    · have hle : unitBasePoly s01 s02 s12 (x 0) (x 1) (x 2) ≤ 0 := by
        have hdiff : 0 ≤ 12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
            12 * (T ![0, 1, 1, 2] + 1) * x 0 * x 1 ^ 2 * x 2 := by positivity
        dsimp only [unitBasePoly]; rw [hc2] at hzero; linarith
      obtain ⟨hz0, hz1, hz2⟩ := eq_zero_of_unitBasePoly_nonpos hs01_pm hs02_pm hs12_pm
        hp0 hp1 hx00 hx01 hx02 hle
      funext i; fin_cases i <;> assumption
    · have hns12 : -s12 = 1 ∨ -s12 = -1 := by rcases hs12_pm with h | h <;> simp [h]
      have hle : unitBasePoly s02 s01 (-s12) (x 0) (x 2) (x 1) ≤ 0 := by
        have hdiff : 0 ≤ 12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
            12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by positivity
        dsimp only [unitBasePoly]; rw [hc1] at hzero; linarith
      obtain ⟨hz0, hz2, hz1⟩ := eq_zero_of_unitBasePoly_nonpos hs02_pm hs01_pm hns12
        (by linarith) (by linarith) hx00 hx02 hx01 hle
      funext i; fin_cases i <;> assumption
    · have hns12 : -s12 = 1 ∨ -s12 = -1 := by rcases hs12_pm with h | h <;> simp [h]
      have hns02 : -s02 = 1 ∨ -s02 = -1 := by rcases hs02_pm with h | h <;> simp [h]
      have hns01 : -s01 = 1 ∨ -s01 = -1 := by rcases hs01_pm with h | h <;> simp [h]
      have hle : unitBasePoly (-s12) (-s02) (-s01) (x 2) (x 1) (x 0) ≤ 0 := by
        have hdiff : 0 ≤ 12 * (T ![0, 1, 1, 2] + 1) * x 0 * x 1 ^ 2 * x 2 +
            12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by positivity
        dsimp only [unitBasePoly]; rw [hc0] at hzero; linarith
      obtain ⟨hz2, hz1, hz0⟩ := eq_zero_of_unitBasePoly_nonpos hns12 hns02 hns01
        (by linarith) (by linarith) hx02 hx01 hx00 hle
      funext i; fin_cases i <;> assumption

/-! ### Section 5: Symmetric `(4, 3)` tensors with negative `(2, 2)` entries and monotonicity -/

private lemma mem_neg_one_zero_one_cases {r : ℝ} (hr : r ∈ ({-1, 0, 1} : Set ℝ)) :
    r = -1 ∨ r = 0 ∨ r = 1 := by
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr

private lemma symm_31_0111 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T ![0, 1, 1, 1] = T ![1, 1, 1, 0] :=
  equiv_symm_entry hSymm 0 1 1 1 1 1 1 0
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])

private lemma symm_31_0222 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T ![0, 2, 2, 2] = T ![2, 2, 2, 0] :=
  equiv_symm_entry hSymm 0 2 2 2 2 2 2 0
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])

private lemma symm_31_1222 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T ![1, 2, 2, 2] = T ![2, 2, 2, 1] :=
  equiv_symm_entry hSymm 1 2 2 2 2 2 2 1
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])

private lemma symm_211_0112 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T ![0, 1, 1, 2] = T ![1, 1, 0, 2] :=
  equiv_symm_entry hSymm 0 1 1 2 1 1 0 2
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])

private lemma symm_211_0122 {T : CubicTensor 4 3 ℝ} (hSymm : T.IsSymmetric) :
    T ![0, 1, 2, 2] = T ![2, 2, 0, 1] :=
  equiv_symm_entry hSymm 0 1 2 2 2 2 0 1
    (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])

/-- Analytic necessary and sufficient condition for strict copositivity of a symmetric `(4, 3)`
tensor with $t_{iiii} = t_{iiij} = 1$, $t_{iijj} = -1$, and $t_{iijk} \in \{-1, 0, 1\}$ for
pairwise distinct indices: $0 \le t_{0012} + t_{0112} + t_{0122}$. -/
theorem isStrictlyCopositive_four_three_neg_pair_iff {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric)
    (hDiag : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hThreeOne : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 1)
    (hTwoTwo : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = -1)
    (hTwoOneOne : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      T ![i, i, j, k] ∈ ({-1, 0, 1} : Set ℝ)) :
    T.IsStrictlyCopositive ↔
      0 ≤ T ![0, 0, 1, 2] + T ![0, 1, 1, 2] + T ![0, 1, 2, 2] := by
  have ht0111 : T ![0, 1, 1, 1] = 1 := (symm_31_0111 hSymm).trans (hThreeOne 1 0 (by decide))
  have ht0222 : T ![0, 2, 2, 2] = 1 := (symm_31_0222 hSymm).trans (hThreeOne 2 0 (by decide))
  have ht1222 : T ![1, 2, 2, 2] = 1 := (symm_31_1222 hSymm).trans (hThreeOne 2 1 (by decide))
  have hc0 := mem_neg_one_zero_one_cases (hTwoOneOne 0 1 2 (by decide) (by decide) (by decide))
  have hc1 := mem_neg_one_zero_one_cases
    ((symm_211_0112 hSymm).symm ▸ hTwoOneOne 1 0 2 (by decide) (by decide) (by decide))
  have hc2 := mem_neg_one_zero_one_cases
    ((symm_211_0122 hSymm).symm ▸ hTwoOneOne 2 0 1 (by decide) (by decide) (by decide))
  have hExp (x : Fin 3 → ℝ) : T.homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
      4 * (x 0 ^ 3 * x 1 + x 0 ^ 3 * x 2 + x 0 * x 1 ^ 3 +
        x 1 ^ 3 * x 2 + x 0 * x 2 ^ 3 + x 1 * x 2 ^ 3) -
      6 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) +
      12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
    rw [homogForm_four_three_of_isSymmetric hSymm, hDiag 0, hDiag 1, hDiag 2,
      hThreeOne 0 1 (by decide), hThreeOne 0 2 (by decide), ht0111,
      hThreeOne 1 2 (by decide), ht0222, ht1222,
      hTwoTwo 0 1 (by decide), hTwoTwo 0 2 (by decide), hTwoTwo 1 2 (by decide)]
    ring
  constructor
  · intro hSC
    have h111 : 0 < T.homogForm ![1, 1, 1] := homogForm_111_pos_of_sc hSC
    rw [hExp] at h111
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h111
    rcases hc0 with h0 | h0 | h0 <;> rcases hc1 with h1 | h1 | h1 <;>
      rcases hc2 with h2 | h2 | h2 <;> linarith
  · intro hsum
    refine isStrictlyCopositive_of_zero_only_diag_one hSymm (hDiag 0) fun x hx0 hzero ↦ ?_
    have hx00 := hx0 0; have hx01 := hx0 1; have hx02 := hx0 2
    rw [hExp] at hzero
    have hcase :
        (0 ≤ T ![0, 0, 1, 2] ∧ 0 ≤ T ![0, 1, 1, 2] ∧ 0 ≤ T ![0, 1, 2, 2]) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ 0 ≤ T ![0, 1, 2, 2]) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧ 0 ≤ T ![0, 1, 1, 2]) ∨
        (T ![0, 1, 1, 2] = -1 ∧ T ![0, 0, 1, 2] = 1 ∧ 0 ≤ T ![0, 1, 2, 2]) ∨
        (T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧ 0 ≤ T ![0, 0, 1, 2]) ∨
        (T ![0, 1, 2, 2] = -1 ∧ T ![0, 0, 1, 2] = 1 ∧ 0 ≤ T ![0, 1, 1, 2]) ∨
        (T ![0, 1, 2, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ 0 ≤ T ![0, 0, 1, 2]) := by
      rcases hc0 with h0 | h0 | h0 <;> rcases hc1 with h1 | h1 | h1 <;>
        rcases hc2 with h2 | h2 | h2 <;>
        rw [h0, h1, h2] at hsum ⊢ <;>
        first | (norm_num at hsum; done) | norm_num
    rcases hcase with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have hle : quartic33B (x 0) (x 1) (x 2) ≤ 0 := by
        have hd : 0 ≤ 12 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 +
            12 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
            12 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by positivity
        dsimp only [quartic33B]; linarith
      obtain ⟨hz0, hz1, hz2⟩ := eq_zero_of_quartic33B_nonpos hx00 hx01 hx02 hle
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 12 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by positivity
      obtain ⟨hz0, hz1, hz2⟩ := eq_zero_of_quartic33A_nonpos hx00 hx01 hx02
        (by dsimp only [quartic33A]; rw [ha, hb] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 12 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 := by positivity
      obtain ⟨hz0, hz2, hz1⟩ := eq_zero_of_quartic33A_nonpos hx00 hx02 hx01
        (by dsimp only [quartic33A]; rw [ha, hb] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 12 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by positivity
      obtain ⟨hz1, hz0, hz2⟩ := eq_zero_of_quartic33A_nonpos hx01 hx00 hx02
        (by dsimp only [quartic33A]; rw [ha, hb] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 12 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 := by positivity
      obtain ⟨hz1, hz2, hz0⟩ := eq_zero_of_quartic33A_nonpos hx01 hx02 hx00
        (by dsimp only [quartic33A]; rw [ha, hb] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 12 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 := by positivity
      obtain ⟨hz2, hz0, hz1⟩ := eq_zero_of_quartic33A_nonpos hx02 hx00 hx01
        (by dsimp only [quartic33A]; rw [ha, hb] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 12 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 := by positivity
      obtain ⟨hz2, hz1, hz0⟩ := eq_zero_of_quartic33A_nonpos hx02 hx01 hx00
        (by dsimp only [quartic33A]; rw [ha, hb] at hzero; linarith)
      funext i; fin_cases i <;> assumption

/-- Sufficient condition for strict copositivity of a symmetric `(4, 3)` tensor with
$t_{iiii} = t_{iiij} = 1$ and $t_{iijj}, t_{iijk} \in \{-1, 0, 1\}$:
$0 \le t_{0012} + t_{0112} + t_{0122}$. -/
theorem isStrictlyCopositive_four_three_of_sum_nonneg {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric)
    (hDiag : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hThreeOne : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 1)
    (hTwoTwo : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] ∈ ({-1, 0, 1} : Set ℝ))
    (hTwoOneOne : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      T ![i, i, j, k] ∈ ({-1, 0, 1} : Set ℝ))
    (hSum : 0 ≤ T ![0, 0, 1, 2] + T ![0, 1, 1, 2] + T ![0, 1, 2, 2]) :
    T.IsStrictlyCopositive := by
  let S : CubicTensor 4 3 ℝ := mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1)
    (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2])
  have hS_sc : S.IsStrictlyCopositive := by
    refine (isStrictlyCopositive_four_three_neg_pair_iff
      (isSymmetric_mkSymmFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (mkSymmFourThree_diag_one _ _ _ _ _ _ _ _ _ _ _ _)
      (mkSymmFourThree_threeOne_one _ _ _ _ _ _ _ _ _)
      (mkSymmFourThree_twoTwo_eq _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun i j k hij hik hjk ↦ ?_)).mpr (by simpa [S] using hSum)
    have hEq : S ![i, i, j, k] = T ![i, i, j, k] := by
      conv_rhs => rw [eq_mkSymmFourThree_of_isSymmetric hSymm]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | contradiction | simp [S, mkSymmFourThree_def, countModeIdx_four]
    change S ![i, i, j, k] ∈ _; rw [hEq]; exact hTwoOneOne i j k hij hik hjk
  rw [CubicTensor.isStrictlyCopositive_iff] at hS_sc ⊢
  intro x hx0 hx_ne
  have ht0111 : T ![0, 1, 1, 1] = 1 := (symm_31_0111 hSymm).trans (hThreeOne 1 0 (by decide))
  have ht0222 : T ![0, 2, 2, 2] = 1 := (symm_31_0222 hSymm).trans (hThreeOne 2 0 (by decide))
  have ht1222 : T ![1, 2, 2, 2] = 1 := (symm_31_1222 hSymm).trans (hThreeOne 2 1 (by decide))
  have hp01 : -1 ≤ T ![0, 0, 1, 1] := by
    rcases mem_neg_one_zero_one_cases (hTwoTwo 0 1 (by decide)) with h | h | h <;> linarith
  have hp02 : -1 ≤ T ![0, 0, 2, 2] := by
    rcases mem_neg_one_zero_one_cases (hTwoTwo 0 2 (by decide)) with h | h | h <;> linarith
  have hp12 : -1 ≤ T ![1, 1, 2, 2] := by
    rcases mem_neg_one_zero_one_cases (hTwoTwo 1 2 (by decide)) with h | h | h <;> linarith
  have hle : S.homogForm x ≤ T.homogForm x := by
    rw [homogForm_four_three_of_isSymmetric hSymm, hDiag 0, hDiag 1, hDiag 2,
      hThreeOne 0 1 (by decide), hThreeOne 0 2 (by decide), ht0111,
      hThreeOne 1 2 (by decide), ht0222, ht1222]
    dsimp only [S]
    rw [homogForm_mkSymmFourThree]
    have hq01 : 0 ≤ T ![0, 0, 1, 1] + 1 := by linarith
    have hq02 : 0 ≤ T ![0, 0, 2, 2] + 1 := by linarith
    have hq12 : 0 ≤ T ![1, 1, 2, 2] + 1 := by linarith
    have hd : 0 ≤ 6 * ((T ![0, 0, 1, 1] + 1) * x 0 ^ 2 * x 1 ^ 2 +
        (T ![0, 0, 2, 2] + 1) * x 0 ^ 2 * x 2 ^ 2 +
        (T ![1, 1, 2, 2] + 1) * x 1 ^ 2 * x 2 ^ 2) := by positivity
    linarith
  exact (hS_sc x hx0 hx_ne).trans_le hle

/-- Entrywise lower-bound sufficient condition for strict copositivity of a general symmetric
`(4, 3)` tensor: $t_{iiii} \ge 1$, $t_{iiij} \ge 1$, $t_{iijj} \ge -1$, and $t_{iijk} \ge 0$ for
pairwise distinct indices. -/
theorem isStrictlyCopositive_four_three_of_entry_bounds {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric)
    (hDiag : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hThreeOne : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, i, j])
    (hTwoTwo : ∀ i j : Fin 3, i ≠ j → -1 ≤ T ![i, i, j, j])
    (hTwoOneOne : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 0 ≤ T ![i, i, j, k]) :
    T.IsStrictlyCopositive := by
  let S : CubicTensor 4 3 ℝ := mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) 0 0 0
  have hS_sc : S.IsStrictlyCopositive := (isStrictlyCopositive_four_three_neg_pair_iff
    (isSymmetric_mkSymmFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (mkSymmFourThree_diag_one _ _ _ _ _ _ _ _ _ _ _ _)
    (mkSymmFourThree_threeOne_one _ _ _ _ _ _ _ _ _)
    (mkSymmFourThree_twoTwo_eq _ _ _ _ _ _ _ _ _ _ _ _ _)
    (mkSymmFourThree_twoOneOne_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp) (by simp) (by simp))).mpr (by simp)
  rw [CubicTensor.isStrictlyCopositive_iff] at hS_sc ⊢
  intro x hx0 hx_ne
  have hx00 := hx0 0; have hx01 := hx0 1; have hx02 := hx0 2
  have ht0111 : 1 ≤ T ![0, 1, 1, 1] := (symm_31_0111 hSymm) ▸ hThreeOne 1 0 (by decide)
  have ht0222 : 1 ≤ T ![0, 2, 2, 2] := (symm_31_0222 hSymm) ▸ hThreeOne 2 0 (by decide)
  have ht1222 : 1 ≤ T ![1, 2, 2, 2] := (symm_31_1222 hSymm) ▸ hThreeOne 2 1 (by decide)
  have hc1 : 0 ≤ T ![0, 1, 1, 2] :=
    (symm_211_0112 hSymm) ▸ hTwoOneOne 1 0 2 (by decide) (by decide) (by decide)
  have hc2 : 0 ≤ T ![0, 1, 2, 2] :=
    (symm_211_0122 hSymm) ▸ hTwoOneOne 2 0 1 (by decide) (by decide) (by decide)
  have hd0 := hDiag 0; have hd1 := hDiag 1; have hd2 := hDiag 2
  have ht0001 := hThreeOne 0 1 (by decide)
  have ht0002 := hThreeOne 0 2 (by decide)
  have ht1112 := hThreeOne 1 2 (by decide)
  have hp01 := hTwoTwo 0 1 (by decide)
  have hp02 := hTwoTwo 0 2 (by decide)
  have hp12 := hTwoTwo 1 2 (by decide)
  have hc0 := hTwoOneOne 0 1 2 (by decide) (by decide) (by decide)
  have hle : S.homogForm x ≤ T.homogForm x := by
    rw [homogForm_four_three_of_isSymmetric hSymm]
    dsimp only [S]
    rw [homogForm_mkSymmFourThree]
    have ha0 : 0 ≤ T ![0, 0, 0, 0] - 1 := by linarith
    have ha1 : 0 ≤ T ![1, 1, 1, 1] - 1 := by linarith
    have ha2 : 0 ≤ T ![2, 2, 2, 2] - 1 := by linarith
    have hb01 : 0 ≤ T ![0, 0, 0, 1] - 1 := by linarith
    have hb02 : 0 ≤ T ![0, 0, 0, 2] - 1 := by linarith
    have hb10 : 0 ≤ T ![0, 1, 1, 1] - 1 := by linarith
    have hb12 : 0 ≤ T ![1, 1, 1, 2] - 1 := by linarith
    have hb20 : 0 ≤ T ![0, 2, 2, 2] - 1 := by linarith
    have hb21 : 0 ≤ T ![1, 2, 2, 2] - 1 := by linarith
    have hq01 : 0 ≤ T ![0, 0, 1, 1] + 1 := by linarith
    have hq02 : 0 ≤ T ![0, 0, 2, 2] + 1 := by linarith
    have hq12 : 0 ≤ T ![1, 1, 2, 2] + 1 := by linarith
    have hdiff : 0 ≤
        (T ![0, 0, 0, 0] - 1) * x 0 ^ 4 + (T ![1, 1, 1, 1] - 1) * x 1 ^ 4 +
        (T ![2, 2, 2, 2] - 1) * x 2 ^ 4 +
        4 * ((T ![0, 0, 0, 1] - 1) * x 0 ^ 3 * x 1 + (T ![0, 0, 0, 2] - 1) * x 0 ^ 3 * x 2 +
          (T ![0, 1, 1, 1] - 1) * x 0 * x 1 ^ 3 + (T ![1, 1, 1, 2] - 1) * x 1 ^ 3 * x 2 +
          (T ![0, 2, 2, 2] - 1) * x 0 * x 2 ^ 3 + (T ![1, 2, 2, 2] - 1) * x 1 * x 2 ^ 3) +
        6 * ((T ![0, 0, 1, 1] + 1) * x 0 ^ 2 * x 1 ^ 2 +
          (T ![0, 0, 2, 2] + 1) * x 0 ^ 2 * x 2 ^ 2 +
          (T ![1, 1, 2, 2] + 1) * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
          T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by positivity
    linarith
  exact (hS_sc x hx0 hx_ne).trans_le hle

/-! ### Section 6: Symmetric `(4, 3)` tensors with negative `(2, 1, 1)` entries -/

private lemma mem_two_iff_nonneg {a b c : ℝ}
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) (hc : c ∈ ({0, 1} : Set ℝ)) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  have hmem : ∀ r : ℝ, r ∈ ({0, 1} : Set ℝ) → 0 ≤ r := fun r hr ↦ by
    rcases Set.mem_insert_iff.mp hr with h | h <;> [linarith; linarith [Set.mem_singleton_iff.mp h]]
  exact ⟨hmem a ha, hmem b hb, hmem c hc⟩

/-- Analytic necessary and sufficient condition for strict copositivity of a symmetric `(4, 3)`
tensor with $t_{iiii} = t_{iiij} = 1$, $t_{iijk} = -1$, and $t_{iijj} \in \{-1, 0, 1\}$ for
pairwise distinct indices: $t_{iijj} \in \{0, 1\}$ for all $i \neq j$ and at least two of
$\{t_{0011}, t_{0022}, t_{1122}\}$ equal $1$. -/
theorem isStrictlyCopositive_four_three_neg_triple_iff {T : CubicTensor 4 3 ℝ}
    (hSymm : T.IsSymmetric)
    (hDiag : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hThreeOne : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 1)
    (hTwoOneOne : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → T ![i, i, j, k] = -1)
    (hTwoTwo : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] ∈ ({-1, 0, 1} : Set ℝ)) :
    T.IsStrictlyCopositive ↔
      (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] ∈ ({0, 1} : Set ℝ)) ∧
        ((T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
          (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
          (T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1)) := by
  have ht0111 : T ![0, 1, 1, 1] = 1 := (symm_31_0111 hSymm).trans (hThreeOne 1 0 (by decide))
  have ht0222 : T ![0, 2, 2, 2] = 1 := (symm_31_0222 hSymm).trans (hThreeOne 2 0 (by decide))
  have ht1222 : T ![1, 2, 2, 2] = 1 := (symm_31_1222 hSymm).trans (hThreeOne 2 1 (by decide))
  have hc0 : T ![0, 0, 1, 2] = -1 := hTwoOneOne 0 1 2 (by decide) (by decide) (by decide)
  have hc1 : T ![0, 1, 1, 2] = -1 :=
    (symm_211_0112 hSymm).trans (hTwoOneOne 1 0 2 (by decide) (by decide) (by decide))
  have hc2 : T ![0, 1, 2, 2] = -1 :=
    (symm_211_0122 hSymm).trans (hTwoOneOne 2 0 1 (by decide) (by decide) (by decide))
  have hExp (x : Fin 3 → ℝ) : T.homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
      4 * (x 0 ^ 3 * x 1 + x 0 ^ 3 * x 2 + x 0 * x 1 ^ 3 +
        x 1 ^ 3 * x 2 + x 0 * x 2 ^ 3 + x 1 * x 2 ^ 3) +
      6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) -
      12 * (x 0 ^ 2 * x 1 * x 2 + x 0 * x 1 ^ 2 * x 2 + x 0 * x 1 * x 2 ^ 2) := by
    rw [homogForm_four_three_of_isSymmetric hSymm, hDiag 0, hDiag 1, hDiag 2,
      hThreeOne 0 1 (by decide), hThreeOne 0 2 (by decide), ht0111,
      hThreeOne 1 2 (by decide), ht0222, ht1222, hc0, hc1, hc2]
    ring
  constructor
  · intro hSC
    have h111 : 0 < T.homogForm ![1, 1, 1] := homogForm_111_pos_of_sc hSC
    rw [hExp] at h111
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h111
    have hp01 := mem_neg_one_zero_one_cases (hTwoTwo 0 1 (by decide))
    have hp02 := mem_neg_one_zero_one_cases (hTwoTwo 0 2 (by decide))
    have hp12 := mem_neg_one_zero_one_cases (hTwoTwo 1 2 (by decide))
    have hsplit :
        T ![0, 0, 1, 1] ∈ ({0, 1} : Set ℝ) ∧ T ![0, 0, 2, 2] ∈ ({0, 1} : Set ℝ) ∧
        T ![1, 1, 2, 2] ∈ ({0, 1} : Set ℝ) ∧
        ((T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
          (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
          (T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1)) := by
      rcases hp01 with h01 | h01 | h01 <;> rcases hp02 with h02 | h02 | h02 <;>
        rcases hp12 with h12 | h12 | h12 <;>
        rw [h01, h02, h12] at h111 ⊢ <;>
        first | (norm_num at h111; done) | simp
    refine ⟨fun i j hij ↦ ?_, hsplit.2.2.2⟩
    have h10 : T ![1, 1, 0, 0] = T ![0, 0, 1, 1] := equiv_symm_entry hSymm 1 1 0 0 0 0 1 1
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have h20 : T ![2, 2, 0, 0] = T ![0, 0, 2, 2] := equiv_symm_entry hSymm 2 2 0 0 0 0 2 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    have h21 : T ![2, 2, 1, 1] = T ![1, 1, 2, 2] := equiv_symm_entry hSymm 2 2 1 1 1 1 2 2
      (by simp [countModeIdx_four]) (by simp [countModeIdx_four]) (by simp [countModeIdx_four])
    fin_cases i <;> fin_cases j <;> first | contradiction | exact hsplit.1 | exact hsplit.2.1 |
      (change T ![1, 1, 0, 0] ∈ _; exact h10 ▸ hsplit.1) | exact hsplit.2.2.1 |
      (change T ![2, 2, 0, 0] ∈ _; exact h20 ▸ hsplit.2.1) |
      (change T ![2, 2, 1, 1] ∈ _; exact h21 ▸ hsplit.2.2.1)
  · rintro ⟨h01_mem, htwo⟩
    refine isStrictlyCopositive_of_zero_only_diag_one hSymm (hDiag 0) ?_
    obtain ⟨hp01_nn, hp02_nn, hp12_nn⟩ := mem_two_iff_nonneg
      (h01_mem 0 1 (by decide)) (h01_mem 0 2 (by decide)) (h01_mem 1 2 (by decide))
    intro x hx0 hzero
    have hx00 := hx0 0; have hx01 := hx0 1; have hx02 := hx0 2
    rw [hExp] at hzero
    rcases htwo with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : 0 ≤ 6 * T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 := by positivity
      obtain ⟨hz0, hz1, hz2⟩ := eq_zero_of_quartic36_nonpos hx00 hx01 hx02
        (by dsimp only [quartic36]; rw [h1, h2] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 6 * T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 := by positivity
      obtain ⟨hz1, hz0, hz2⟩ := eq_zero_of_quartic36_nonpos hx01 hx00 hx02
        (by dsimp only [quartic36]; rw [h1, h2] at hzero; linarith)
      funext i; fin_cases i <;> assumption
    · have hd : 0 ≤ 6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 := by positivity
      obtain ⟨hz2, hz0, hz1⟩ := eq_zero_of_quartic36_nonpos hx02 hx00 hx01
        (by dsimp only [quartic36]; rw [h1, h2] at hzero; linarith)
      funext i; fin_cases i <;> assumption

/-! ### Section 7: Intended-domain joint-satisfiability and separation witnesses -/

/-- Non-degenerate unit-entry symmetric `(4, 3)` tensor with $(t_{0012}, t_{0112}, t_{0122}) =
(-1, -1, 1)$ that is strictly copositive. -/
def unitStrictlyCoposWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 1 1 (-1) 1 (-1) (-1) 1 1 1 (-1) (-1) 1

/-- Non-degenerate unit-entry symmetric `(4, 3)` tensor satisfying $|t_{ijkl}| = 1$,
$t_{iiii} = t_{iijj} = 1$, and $t_{iiij} t_{ijjj} = -1$ that fails strict copositivity. -/
def unitNonStrictlyCoposWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 (-1) (-1) 1 1 1 (-1) 1 1 1 (-1) 1 1

private lemma abs_mkSymmFourThree_eq_one_of_pm {a0 a1 a2 b0 b1 b2 b3 b4 b5 c0 c1 c2 d0 d1 d2 : ℝ}
    (ha0 : |a0| = 1) (ha1 : |a1| = 1) (ha2 : |a2| = 1) (hb0 : |b0| = 1) (hb1 : |b1| = 1)
    (hb2 : |b2| = 1) (hb3 : |b3| = 1) (hb4 : |b4| = 1) (hb5 : |b5| = 1) (hc0 : |c0| = 1)
    (hc1 : |c1| = 1) (hc2 : |c2| = 1) (hd0 : |d0| = 1) (hd1 : |d1| = 1) (hd2 : |d2| = 1)
    (idx : Fin 4 → Fin 3) :
    |mkSymmFourThree a0 a1 a2 b0 b1 b2 b3 b4 b5 c0 c1 c2 d0 d1 d2 idx| = 1 := by
  have hAux : ∀ i0 i1 i2 i3 : Fin 3,
      |mkSymmFourThree a0 a1 a2 b0 b1 b2 b3 b4 b5 c0 c1 c2 d0 d1 d2 ![i0, i1, i2, i3]| = 1 := by
    intro i0 i1 i2 i3
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
      simp [mkSymmFourThree_def, countModeIdx_four, ha0, ha1, ha2, hb0, hb1, hb2, hb3, hb4, hb5,
        hc0, hc1, hc2, hd0, hd1, hd2]
  have hidx : idx = ![idx 0, idx 1, idx 2, idx 3] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hidx]
  exact hAux (idx 0) (idx 1) (idx 2) (idx 3)

/-- Joint satisfiability and separation for `isStrictlyCopositive_four_three_unit_iff`:
`unitStrictlyCoposWitness` is strictly copositive whereas `unitNonStrictlyCoposWitness` is not,
and both satisfy all standing unit-entry hypotheses. -/
theorem unitWitnesses_strictlyCopositive_and_not :
    unitStrictlyCoposWitness.IsSymmetric ∧ (∀ idx, |unitStrictlyCoposWitness idx| = 1) ∧
    (∀ i : Fin 3, unitStrictlyCoposWitness ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → unitStrictlyCoposWitness ![i, i, j, j] = 1) ∧
    (∀ i j : Fin 3, i ≠ j →
      unitStrictlyCoposWitness ![i, i, i, j] * unitStrictlyCoposWitness ![i, j, j, j] = -1) ∧
    unitStrictlyCoposWitness.IsStrictlyCopositive ∧
    unitNonStrictlyCoposWitness.IsSymmetric ∧ (∀ idx, |unitNonStrictlyCoposWitness idx| = 1) ∧
    (∀ i : Fin 3, unitNonStrictlyCoposWitness ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → unitNonStrictlyCoposWitness ![i, i, j, j] = 1) ∧
    (∀ i j : Fin 3, i ≠ j →
      unitNonStrictlyCoposWitness ![i, i, i, j] *
        unitNonStrictlyCoposWitness ![i, j, j, j] = -1) ∧
    ¬ unitNonStrictlyCoposWitness.IsStrictlyCopositive := by
  have hSym1 := isSymmetric_mkSymmFourThree 1 1 1 1 1 (-1) 1 (-1) (-1) 1 1 1 (-1) (-1) 1
  have hUnit1 : ∀ idx, |unitStrictlyCoposWitness idx| = 1 :=
    abs_mkSymmFourThree_eq_one_of_pm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDiag1 := mkSymmFourThree_diag_one 1 1 (-1) 1 (-1) (-1) 1 1 1 (-1) (-1) 1
  have hPair1 := mkSymmFourThree_twoTwo_eq 1 1 1 1 1 (-1) 1 (-1) (-1) 1 (-1) (-1) 1
  have hSkew1 : ∀ i j : Fin 3, i ≠ j →
      unitStrictlyCoposWitness ![i, i, i, j] * unitStrictlyCoposWitness ![i, j, j, j] = -1 :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | contradiction |
      simp [unitStrictlyCoposWitness, mkSymmFourThree_def, countModeIdx_four]
  have hSC1 : unitStrictlyCoposWitness.IsStrictlyCopositive := by
    dsimp only [unitStrictlyCoposWitness]
    rw [isStrictlyCopositive_four_three_unit_iff hSym1 hUnit1 hDiag1 hPair1 hSkew1]
    refine ⟨Or.inr (Or.inr (by simp)), fun i j k hij hjk hik hneg ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | contradiction
      | (simp [mkSymmFourThree_def, countModeIdx_four] at hneg; norm_num at hneg; done)
      | simp [mkSymmFourThree_def, countModeIdx_four]
  have hSym2 := isSymmetric_mkSymmFourThree 1 1 1 (-1) (-1) 1 1 1 (-1) 1 1 1 (-1) 1 1
  have hUnit2 : ∀ idx, |unitNonStrictlyCoposWitness idx| = 1 :=
    abs_mkSymmFourThree_eq_one_of_pm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDiag2 := mkSymmFourThree_diag_one (-1) (-1) 1 1 1 (-1) 1 1 1 (-1) 1 1
  have hPair2 := mkSymmFourThree_twoTwo_eq 1 1 1 (-1) (-1) 1 1 1 (-1) 1 (-1) 1 1
  have hSkew2 : ∀ i j : Fin 3, i ≠ j →
      unitNonStrictlyCoposWitness ![i, i, i, j] *
        unitNonStrictlyCoposWitness ![i, j, j, j] = -1 :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | contradiction | simp [unitNonStrictlyCoposWitness, mkSymmFourThree_def,
          countModeIdx_four]
  have hNSC2 : ¬ unitNonStrictlyCoposWitness.IsStrictlyCopositive := by
    dsimp only [unitNonStrictlyCoposWitness]
    rw [isStrictlyCopositive_four_three_unit_iff hSym2 hUnit2 hDiag2 hPair2 hSkew2]
    rintro ⟨_, hcond⟩
    have h0 := hcond 0 1 2 (by decide) (by decide) (by decide) (by simp)
    simp at h0; norm_num at h0
  exact ⟨hSym1, hUnit1, hDiag1, hPair1, hSkew1, hSC1,
    hSym2, hUnit2, hDiag2, hPair2, hSkew2, hNSC2⟩

/-- Strictly copositive witness for `isStrictlyCopositive_four_three_neg_pair_iff` at the sharp
boundary sum $t_{0012} + t_{0112} + t_{0122} = (-1) + 1 + 0 = 0$. -/
def negPairStrictlyCoposWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 1 0

/-- Non-strictly-copositive witness satisfying all standing hypotheses of
`isStrictlyCopositive_four_three_neg_pair_iff` with sum $(-1) + 0 + 0 = -1 < 0$. -/
def negPairNonStrictlyCoposWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 0 0

/-- Joint satisfiability and separation for `isStrictlyCopositive_four_three_neg_pair_iff`. -/
theorem negPairWitnesses_strictlyCopositive_and_not :
    negPairStrictlyCoposWitness.IsSymmetric ∧
    (∀ i : Fin 3, negPairStrictlyCoposWitness ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → negPairStrictlyCoposWitness ![i, i, i, j] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → negPairStrictlyCoposWitness ![i, i, j, j] = -1) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      negPairStrictlyCoposWitness ![i, i, j, k] ∈ ({-1, 0, 1} : Set ℝ)) ∧
    negPairStrictlyCoposWitness.IsStrictlyCopositive ∧
    negPairNonStrictlyCoposWitness.IsSymmetric ∧
    (∀ i : Fin 3, negPairNonStrictlyCoposWitness ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → negPairNonStrictlyCoposWitness ![i, i, i, j] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → negPairNonStrictlyCoposWitness ![i, i, j, j] = -1) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      negPairNonStrictlyCoposWitness ![i, i, j, k] ∈ ({-1, 0, 1} : Set ℝ)) ∧
    ¬ negPairNonStrictlyCoposWitness.IsStrictlyCopositive := by
  have hSym1 := isSymmetric_mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 1 0
  have hDiag1 := mkSymmFourThree_diag_one 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 1 0
  have h31_1 := mkSymmFourThree_threeOne_one 1 1 1 (-1) (-1) (-1) (-1) 1 0
  have h22_1 := mkSymmFourThree_twoTwo_eq 1 1 1 1 1 1 1 1 1 (-1) (-1) 1 0
  have h211_1 := mkSymmFourThree_twoOneOne_mem 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 1 0
    (by simp) (by simp) (by simp)
  have hSC1 : negPairStrictlyCoposWitness.IsStrictlyCopositive := by
    dsimp only [negPairStrictlyCoposWitness]
    rw [isStrictlyCopositive_four_three_neg_pair_iff hSym1 hDiag1 h31_1 h22_1 h211_1]; simp
  have hSym2 := isSymmetric_mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 0 0
  have hDiag2 := mkSymmFourThree_diag_one 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 0 0
  have h31_2 := mkSymmFourThree_threeOne_one 1 1 1 (-1) (-1) (-1) (-1) 0 0
  have h22_2 := mkSymmFourThree_twoTwo_eq 1 1 1 1 1 1 1 1 1 (-1) (-1) 0 0
  have h211_2 := mkSymmFourThree_twoOneOne_mem 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 0 0
    (by simp) (by simp) (by simp)
  have hNSC2 : ¬ negPairNonStrictlyCoposWitness.IsStrictlyCopositive := by
    dsimp only [negPairNonStrictlyCoposWitness]
    rw [isStrictlyCopositive_four_three_neg_pair_iff hSym2 hDiag2 h31_2 h22_2 h211_2]; simp
  exact ⟨hSym1, hDiag1, h31_1, h22_1, h211_1, hSC1, hSym2, hDiag2, h31_2, h22_2, h211_2, hNSC2⟩

/-- Non-constant symmetric `(4, 3)` witness with mixed $(2, 2)$ entries $(-1, 0, 1)$ and $(2, 1, 1)$
entries $(-1, 1, 0)$, certified strictly copositive by
`isStrictlyCopositive_four_three_of_sum_nonneg`. -/
def sumNonnegWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 1 1 1 1 1 1 (-1) 0 1 (-1) 1 0

/-- `sumNonnegWitness` satisfies all hypotheses of `isStrictlyCopositive_four_three_of_sum_nonneg`
with non-constant $(2, 2)$ entries and is strictly copositive. -/
theorem isStrictlyCopositive_sumNonnegWitness :
    sumNonnegWitness.IsStrictlyCopositive ∧ sumNonnegWitness ![0, 0, 1, 1] = -1 ∧
      sumNonnegWitness ![0, 0, 2, 2] = 0 ∧ sumNonnegWitness ![1, 1, 2, 2] = 1 :=
  ⟨isStrictlyCopositive_four_three_of_sum_nonneg
    (isSymmetric_mkSymmFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (mkSymmFourThree_diag_one 1 1 1 1 1 1 (-1) 0 1 (-1) 1 0)
    (mkSymmFourThree_threeOne_one 1 1 1 (-1) 0 1 (-1) 1 0)
    (mkSymmFourThree_twoTwo_mem 1 1 1 1 1 1 1 1 1 (-1) 0 1 (-1) 1 0 (by simp) (by simp) (by simp))
    (mkSymmFourThree_twoOneOne_mem 1 1 1 1 1 1 1 1 1 (-1) 0 1 (-1) 1 0
      (by simp) (by simp) (by simp))
    (by simp [sumNonnegWitness]),
    by simp [sumNonnegWitness], by simp [sumNonnegWitness], by simp [sumNonnegWitness]⟩

/-- Non-unit symmetric `(4, 3)` witness with real entries outside $\{-1, 0, 1\}$, certified strictly
copositive by `isStrictlyCopositive_four_three_of_entry_bounds`. -/
def entryBoundsWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 2 3 1 2 1 1 3 1 2 (-1) 0 2 0 1 3

/-- `entryBoundsWitness` is strictly copositive via
`isStrictlyCopositive_four_three_of_entry_bounds`. -/
theorem isStrictlyCopositive_entryBoundsWitness :
    entryBoundsWitness.IsStrictlyCopositive ∧ entryBoundsWitness ![0, 0, 0, 0] = 2 ∧
      entryBoundsWitness ![0, 0, 1, 1] = -1 ∧ entryBoundsWitness ![0, 1, 2, 2] = 3 :=
  ⟨isStrictlyCopositive_four_three_of_entry_bounds
    (isSymmetric_mkSymmFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun i ↦ by fin_cases i <;> simp [entryBoundsWitness])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      first | contradiction | simp [entryBoundsWitness, mkSymmFourThree_def, countModeIdx_four])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      simp [entryBoundsWitness, mkSymmFourThree_def, countModeIdx_four] <;> norm_num)
    (fun i j k hij hik hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | simp [entryBoundsWitness, mkSymmFourThree_def, countModeIdx_four]),
    by simp [entryBoundsWitness], by simp [entryBoundsWitness], by simp [entryBoundsWitness]⟩

/-- Strictly copositive witness for `isStrictlyCopositive_four_three_neg_triple_iff` with
$(t_{0011}, t_{0022}, t_{1122}) = (1, 1, 0)$. -/
def negTripleStrictlyCoposWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 1 1 1 1 1 1 1 1 0 (-1) (-1) (-1)

/-- Non-strictly-copositive witness satisfying all standing hypotheses of
`isStrictlyCopositive_four_three_neg_triple_iff` (and even $t_{iijj} \in \{0, 1\}$) with only one
unit $(2, 2)$ entry $(t_{0011}, t_{0022}, t_{1122}) = (1, 0, 0)$. -/
def negTripleNonStrictlyCoposWitness : CubicTensor 4 3 ℝ :=
  mkSymmFourThree 1 1 1 1 1 1 1 1 1 1 0 0 (-1) (-1) (-1)

/-- Joint satisfiability and separation for `isStrictlyCopositive_four_three_neg_triple_iff`. -/
theorem negTripleWitnesses_strictlyCopositive_and_not :
    negTripleStrictlyCoposWitness.IsSymmetric ∧
    (∀ i : Fin 3, negTripleStrictlyCoposWitness ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → negTripleStrictlyCoposWitness ![i, i, i, j] = 1) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      negTripleStrictlyCoposWitness ![i, i, j, k] = -1) ∧
    (∀ i j : Fin 3, i ≠ j →
      negTripleStrictlyCoposWitness ![i, i, j, j] ∈ ({-1, 0, 1} : Set ℝ)) ∧
    negTripleStrictlyCoposWitness.IsStrictlyCopositive ∧
    negTripleNonStrictlyCoposWitness.IsSymmetric ∧
    (∀ i : Fin 3, negTripleNonStrictlyCoposWitness ![i, i, i, i] = 1) ∧
    (∀ i j : Fin 3, i ≠ j → negTripleNonStrictlyCoposWitness ![i, i, i, j] = 1) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      negTripleNonStrictlyCoposWitness ![i, i, j, k] = -1) ∧
    (∀ i j : Fin 3, i ≠ j →
      negTripleNonStrictlyCoposWitness ![i, i, j, j] ∈ ({-1, 0, 1} : Set ℝ)) ∧
    ¬ negTripleNonStrictlyCoposWitness.IsStrictlyCopositive := by
  have hSym1 := isSymmetric_mkSymmFourThree 1 1 1 1 1 1 1 1 1 1 1 0 (-1) (-1) (-1)
  have hDiag1 := mkSymmFourThree_diag_one 1 1 1 1 1 1 1 1 0 (-1) (-1) (-1)
  have h31_1 := mkSymmFourThree_threeOne_one 1 1 1 1 1 0 (-1) (-1) (-1)
  have h211_1 := mkSymmFourThree_twoOneOne_eq 1 1 1 1 1 1 1 1 1 1 1 0 (-1)
  have h22_1 := mkSymmFourThree_twoTwo_mem 1 1 1 1 1 1 1 1 1 1 1 0 (-1) (-1) (-1)
    (by simp) (by simp) (by simp)
  have hSC1 : negTripleStrictlyCoposWitness.IsStrictlyCopositive := by
    dsimp only [negTripleStrictlyCoposWitness]
    rw [isStrictlyCopositive_four_three_neg_triple_iff hSym1 hDiag1 h31_1 h211_1 h22_1]
    refine ⟨fun i j hij ↦ ?_, Or.inl ⟨by simp, by simp⟩⟩
    fin_cases i <;> fin_cases j <;> first | contradiction |
      simp [mkSymmFourThree_def, countModeIdx_four]
  have hSym2 := isSymmetric_mkSymmFourThree 1 1 1 1 1 1 1 1 1 1 0 0 (-1) (-1) (-1)
  have hDiag2 := mkSymmFourThree_diag_one 1 1 1 1 1 1 1 0 0 (-1) (-1) (-1)
  have h31_2 := mkSymmFourThree_threeOne_one 1 1 1 1 0 0 (-1) (-1) (-1)
  have h211_2 := mkSymmFourThree_twoOneOne_eq 1 1 1 1 1 1 1 1 1 1 0 0 (-1)
  have h22_2 := mkSymmFourThree_twoTwo_mem 1 1 1 1 1 1 1 1 1 1 0 0 (-1) (-1) (-1)
    (by simp) (by simp) (by simp)
  have hNSC2 : ¬ negTripleNonStrictlyCoposWitness.IsStrictlyCopositive := by
    dsimp only [negTripleNonStrictlyCoposWitness]
    rw [isStrictlyCopositive_four_three_neg_triple_iff hSym2 hDiag2 h31_2 h211_2 h22_2]; simp
  exact ⟨hSym1, hDiag1, h31_1, h211_1, h22_1, hSC1, hSym2, hDiag2, h31_2, h211_2, h22_2, hNSC2⟩

end Papers.arxiv_2411_07596
