module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihyun Lee, Kyungyong Lee, "An unexpected
   property of $\mathbf{g}$-vectors for rank 3 mutation-cyclic quivers", arXiv:2409.00599,
   https://arxiv.org/abs/2409.00599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_00599/README.md.
-/

public import Papers.arxiv_2409_00599.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Theory of Rank-3 Mutation-Cyclic Quivers

This module develops the structural properties of skew-symmetric `3 × 3` mutation-cyclic
exchange matrices used in Lee–Lee (`arXiv:2409.00599`, Sections 3–4):

1. **Directed 3-cycle characterization**: For skew-symmetric `B : Matrix (Fin 3) (Fin 3) ℤ`,
   `¬ IsAcyclicDiagram B` holds iff `B` forms an oriented 3-cycle `IsOrientedThreeCycle B`.
2. **Minimum weight bound `2 ≤ |B i j|`**: Every off-diagonal entry of a skew-symmetric
   mutation-cyclic `3 × 3` exchange matrix has absolute value at least `2`.
3. **$A$-matrix equals pseudo-Cartan companion**: Whenever `B₀` is skew-symmetric and
   mutation-cyclic, `aMatrixAtWord B₀ w = pseudoCartanCompanion (matrixAtWord B₀ w)` for every
   mutation word `w`.
4. **Canonical neighbors & Markov `(3,3,3)` witness**: Defines `outNeighbor` / `inNeighbor` on
   an oriented 3-cycle and proves `isMutationCyclic_markovExchangeMatrix` via preservation of the
   Markov invariant `x² + y² + z² = x y z` with `3 ≤ x, y, z`.

## Source correspondence

- `rank3_g_vec.tex` (`arXiv:2409.00599`):
  - Section 3 (`Mutation-cyclic`): `IsOrientedThreeCycle`,
    `IsSkewSymmetric.isOrientedThreeCycle_iff_not_isAcyclicDiagram`,
    `IsSkewSymmetric.two_le_abs_of_isMutationCyclic`,
    `IsSkewSymmetric.aMatrixAtWord_eq_pseudoCartanCompanion`.
  - Section 2.1 / 3.1 initial Markov quiver (`rank3initialquiver`): `markovExchangeMatrix`,
    `isMutationCyclic_markovExchangeMatrix`.
-/

public section

namespace Papers.arxiv_2409_00599

open Matrix TauCeti

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

/-! ### 1. Oriented 3-Cycles and Acyclicity for Rank-3 Skew-Symmetric Matrices -/

section OrientedThreeCycle

/-- A `3 × 3` matrix forms an *oriented 3-cycle* when arrows form either `0 → 1 → 2 → 0` or
`1 → 0 → 2 → 1`. -/
@[expose] def IsOrientedThreeCycle (B : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  (0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (0 < B 1 0 ∧ 0 < B 2 1 ∧ 0 < B 0 2)

theorem isOrientedThreeCycle_def (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsOrientedThreeCycle B =
      ((0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (0 < B 1 0 ∧ 0 < B 2 1 ∧ 0 < B 0 2)) := rfl

theorem isOrientedThreeCycle_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsOrientedThreeCycle B ↔
      (0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (0 < B 1 0 ∧ 0 < B 2 1 ∧ 0 < B 0 2) := Iff.rfl

/-- An oriented 3-cycle in `B` implies `¬ IsAcyclicDiagram B`. -/
theorem IsOrientedThreeCycle.not_isAcyclicDiagram {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hcyc : IsOrientedThreeCycle B) : ¬ IsAcyclicDiagram B := by
  rw [isAcyclicDiagram_iff]
  intro hacyc
  rcases hcyc with ⟨h01, h12, h20⟩ | ⟨h10, h21, h02⟩
  · have hloop : Relation.TransGen (HasDiagramArrow B) 0 0 :=
      Relation.TransGen.tail
        (Relation.TransGen.tail
          (Relation.TransGen.single ((hasDiagramArrow_iff B 0 1).mpr h01))
          ((hasDiagramArrow_iff B 1 2).mpr h12))
        ((hasDiagramArrow_iff B 2 0).mpr h20)
    exact hacyc 0 hloop
  · have hloop : Relation.TransGen (HasDiagramArrow B) 0 0 :=
      Relation.TransGen.tail
        (Relation.TransGen.tail
          (Relation.TransGen.single ((hasDiagramArrow_iff B 0 2).mpr h02))
          ((hasDiagramArrow_iff B 2 1).mpr h21))
        ((hasDiagramArrow_iff B 1 0).mpr h10)
    exact hacyc 0 hloop

private def vertexBalance (B : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3) : ℤ :=
  Int.sign (B x (x + 1)) + Int.sign (B x (x + 2))

private theorem sign_bounds (z : ℤ) :
    (0 < z → Int.sign z = 1) ∧ (z < 0 → Int.sign z = -1) ∧ (-1 ≤ Int.sign z) ∧
      (Int.sign z ≤ 1) := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [Int.sign_eq_neg_one_of_neg hz]; omega
  · simp [hz]
  · rw [Int.sign_eq_one_of_pos hz]; omega

private theorem vertexBalance_lt_of_hasDiagramArrow {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hncyc : ¬ IsOrientedThreeCycle B) {u v : Fin 3}
    (huv : HasDiagramArrow B u v) :
    vertexBalance B v < vertexBalance B u := by
  rw [hasDiagramArrow_iff] at huv
  rw [isOrientedThreeCycle_iff] at hncyc
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  have hb01 := sign_bounds (B 0 1)
  have hb12 := sign_bounds (B 1 2)
  have hb20 := sign_bounds (B 2 0)
  have h0 : vertexBalance B 0 = Int.sign (B 0 1) - Int.sign (B 2 0) := by
    simp [vertexBalance, h02]; omega
  have h1 : vertexBalance B 1 = Int.sign (B 1 2) - Int.sign (B 0 1) := by
    simp [vertexBalance, h10]; omega
  have h2 : vertexBalance B 2 = Int.sign (B 2 0) - Int.sign (B 1 2) := by
    simp [vertexBalance, h21]; omega
  have hsign_pos (z : ℤ) (hz : Int.sign z = 1) : 0 < z := by
    rcases lt_trichotomy z 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h] at hz; omega
    · simp [h] at hz
    · exact h
  have hsign_neg (z : ℤ) (hz : Int.sign z = -1) : z < 0 := by
    rcases lt_trichotomy z 0 with h | h | h
    · exact h
    · simp [h] at hz
    · rw [Int.sign_eq_one_of_pos h] at hz; omega
  have hno_pos : ¬ (Int.sign (B 0 1) = 1 ∧ Int.sign (B 1 2) = 1 ∧ Int.sign (B 2 0) = 1) := by
    rintro ⟨a, b, c⟩
    exact hncyc (Or.inl ⟨hsign_pos _ a, hsign_pos _ b, hsign_pos _ c⟩)
  have hno_neg : ¬ (Int.sign (B 0 1) = -1 ∧ Int.sign (B 1 2) = -1 ∧ Int.sign (B 2 0) = -1) := by
    rintro ⟨a, b, c⟩
    exact hncyc (Or.inr ⟨by have := hsign_neg _ a; omega,
      by have := hsign_neg _ b; omega, by have := hsign_neg _ c; omega⟩)
  rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
  · have := hB.apply_self 0; omega
  · rw [h0, h1, hb01.1 huv]; omega
  · rw [h0, h2, hb20.2.1 (by omega)]; omega
  · rw [h1, h0, hb01.2.1 (by omega)]; omega
  · have := hB.apply_self 1; omega
  · rw [h1, h2, hb12.1 huv]; omega
  · rw [h2, h0, hb20.1 huv]; omega
  · rw [h2, h1, hb12.2.1 (by omega)]; omega
  · have := hB.apply_self 2; omega

/-- If a `3 × 3` skew-symmetric matrix does not form an oriented 3-cycle, it is acyclic. -/
theorem IsSkewSymmetric.isAcyclicDiagram_of_not_isOrientedThreeCycle
    {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSkewSymmetric B)
    (hncyc : ¬ IsOrientedThreeCycle B) : IsAcyclicDiagram B := by
  rw [isAcyclicDiagram_iff]
  intro i hi
  have hlt : ∀ {a b : Fin 3}, Relation.TransGen (HasDiagramArrow B) a b →
      vertexBalance B b < vertexBalance B a := by
    intro a b hab
    induction hab with
    | single hstep => exact vertexBalance_lt_of_hasDiagramArrow hB hncyc hstep
    | tail _ hstep ih => exact lt_trans (vertexBalance_lt_of_hasDiagramArrow hB hncyc hstep) ih
  exact lt_irrefl _ (hlt hi)

/-- A `3 × 3` skew-symmetric matrix is non-acyclic iff it forms an oriented 3-cycle. -/
theorem IsSkewSymmetric.isOrientedThreeCycle_iff_not_isAcyclicDiagram
    {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSkewSymmetric B) :
    IsOrientedThreeCycle B ↔ ¬ IsAcyclicDiagram B :=
  ⟨IsOrientedThreeCycle.not_isAcyclicDiagram,
    fun h ↦ by_contra fun hncyc ↦ h (hB.isAcyclicDiagram_of_not_isOrientedThreeCycle hncyc)⟩

/-- Any mutation-cyclic `3 × 3` skew-symmetric matrix forms an oriented 3-cycle. -/
theorem IsSkewSymmetric.isOrientedThreeCycle_of_isMutationCyclic
    {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSkewSymmetric B) (hmc : IsMutationCyclic B) :
    IsOrientedThreeCycle B :=
  (hB.isOrientedThreeCycle_iff_not_isAcyclicDiagram).mpr (by simpa using hmc [])

/-- Mutation-cyclicity is preserved under any mutation sequence `w`. -/
theorem IsMutationCyclic.matrixAtWord {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hmc : IsMutationCyclic B) (w : List I) : IsMutationCyclic (TauCeti.matrixAtWord B w) := by
  intro v
  rw [← TauCeti.matrixAtWord_append]
  exact hmc (w ++ v)

end OrientedThreeCycle

/-! ### 2. Minimum Weight Bound `2 ≤ |B i j|` and $A$-Matrix = Pseudo-Cartan Companion -/

section WeightBoundAndAMatrix

private theorem small_prod_le_max {a b c : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hbc : b ≤ c) (hac : a ≤ c) (hmin : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1) :
    a * b ≤ c := by
  rcases hmin with ha1 | hb1 | hc1
  · have : a = 1 := by omega
    rw [this, one_mul]; exact hbc
  · have : b = 1 := by omega
    rw [this, mul_one]; exact hac
  · have : c = 1 := by omega
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    rw [ha1, hb1, this]; norm_num

private theorem oriented_three_cycle_triple {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hc : IsOrientedThreeCycle B) {a b k : Fin 3}
    (hab : a ≠ b) (hbk : b ≠ k) (hka : k ≠ a) :
    (0 < B a b ∧ 0 < B b k ∧ 0 < B k a) ∨ (0 < B b a ∧ 0 < B k b ∧ 0 < B a k) := by
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hab
      | exact absurd rfl hbk
      | exact absurd rfl hka
      | rcases hc with ⟨h01, h12, h20⟩ | ⟨h10', h21', h02'⟩ <;>
        first | exact Or.inl ⟨by omega, by omega, by omega⟩
              | exact Or.inr ⟨by omega, by omega, by omega⟩

private theorem contradiction_of_prod_le_cycle {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hmc : IsMutationCyclic B) {a b k : Fin 3}
    (hab : a ≠ b) (hbk : b ≠ k) (hka : k ≠ a)
    (hprod : |B b k| * |B k a| ≤ |B a b|) : False := by
  have hcyc := oriented_three_cycle_triple hB
    (hB.isOrientedThreeCycle_of_isMutationCyclic hmc) hab hbk hka
  have hB' : IsSkewSymmetric (squareMatrixMutation B k) := hB.matrixAtWord [k]
  have hcyc' : IsOrientedThreeCycle (squareMatrixMutation B k) := by
    have h := (hB.matrixAtWord [k]).isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord [k])
    rwa [TauCeti.matrixAtWord_singleton] at h
  have htri' := oriented_three_cycle_triple hB' hcyc' hab hbk hka
  have hbak : B a k = -B k a := hB.apply_symm k a
  have hkbk : B k b = -B b k := hB.apply_symm b k
  have hba : B b a = -B a b := hB.apply_symm a b
  have h'ba : squareMatrixMutation B k b a = -squareMatrixMutation B k a b := hB'.apply_symm a b
  rcases hcyc with ⟨habp, hbkp, hkap⟩ | ⟨hbap, hkbp, hakp⟩
  · have hbab : squareMatrixMutation B k a b = B a b - B k a * B b k := by
      rw [squareMatrixMutation_eq_paper]; simp only [hka.symm, hbk, or_self, ↓reduceIte]
      rw [Int.sign_eq_neg_one_of_neg (by omega : B a k < 0),
        max_eq_left (by nlinarith : 0 ≤ B a k * B k b), hbak, hkbk]; ring
    have hbbk : squareMatrixMutation B k b k < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rw [abs_of_pos hbkp] at hprod; rw [abs_of_pos hkap] at hprod; rw [abs_of_pos habp] at hprod
    rcases htri' with ⟨_, hbkp', _⟩ | ⟨hbap', _, _⟩
    · exact absurd hbkp' (not_lt.mpr hbbk.le)
    · rw [h'ba, hbab] at hbap'; nlinarith
  · have habn : B a b < 0 := by omega
    have hbkn : B b k < 0 := by omega
    have hkan : B k a < 0 := by omega
    have hbab : squareMatrixMutation B k a b = B a b + B a k * B k b := by
      rw [squareMatrixMutation_eq_paper]; simp only [hka.symm, hbk, or_self, ↓reduceIte]
      rw [Int.sign_eq_one_of_pos hakp, max_eq_left (by nlinarith : 0 ≤ B a k * B k b)]; ring
    have hbkb : squareMatrixMutation B k k b < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rw [abs_of_neg hbkn] at hprod; rw [abs_of_neg hkan] at hprod; rw [abs_of_neg habn] at hprod
    rcases htri' with ⟨habp', _, _⟩ | ⟨_, hkbp', _⟩
    · rw [hbak, hkbk] at hbab; nlinarith
    · exact absurd hkbp' (not_lt.mpr hbkb.le)

/-- In a `3 × 3` skew-symmetric mutation-cyclic exchange matrix, every off-diagonal entry has
absolute value at least `2`. -/
theorem IsSkewSymmetric.two_le_abs_of_isMutationCyclic {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hmc : IsMutationCyclic B) {i j : Fin 3} (hij : i ≠ j) :
    2 ≤ |B i j| := by
  have hcyc : IsOrientedThreeCycle B := hB.isOrientedThreeCycle_of_isMutationCyclic hmc
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  have hge1 : 1 ≤ |B 0 1| ∧ 1 ≤ |B 1 2| ∧ 1 ≤ |B 2 0| := by
    rcases hcyc with ⟨h01, h12, h20⟩ | ⟨h10', h21', h02'⟩
    · refine ⟨by rw [abs_of_pos h01]; omega, by rw [abs_of_pos h12]; omega,
        by rw [abs_of_pos h20]; omega⟩
    · have h01n : B 0 1 < 0 := by omega
      have h12n : B 1 2 < 0 := by omega
      have h20n : B 2 0 < 0 := by omega
      refine ⟨by rw [abs_of_neg h01n]; omega, by rw [abs_of_neg h12n]; omega,
        by rw [abs_of_neg h20n]; omega⟩
  have hall : 2 ≤ |B 0 1| ∧ 2 ≤ |B 1 2| ∧ 2 ≤ |B 2 0| := by
    by_contra hlt
    have hmin : |B 0 1| ≤ 1 ∨ |B 1 2| ≤ 1 ∨ |B 2 0| ≤ 1 := by omega
    by_cases hm01 : |B 1 2| ≤ |B 0 1| ∧ |B 2 0| ≤ |B 0 1|
    · exact contradiction_of_prod_le_cycle hB hmc (by decide) (by decide) (by decide)
        (small_prod_le_max hge1.2.1 hge1.2.2 hge1.1 hm01.2 hm01.1 (by tauto))
    · by_cases hm12 : |B 0 1| ≤ |B 1 2| ∧ |B 2 0| ≤ |B 1 2|
      · exact contradiction_of_prod_le_cycle hB hmc (by decide) (by decide) (by decide)
          (small_prod_le_max hge1.2.2 hge1.1 hge1.2.1 hm12.1 hm12.2 (by tauto))
      · have hm20 : |B 0 1| ≤ |B 2 0| ∧ |B 1 2| ≤ |B 2 0| := by omega
        exact contradiction_of_prod_le_cycle hB hmc (by decide) (by decide) (by decide)
          (small_prod_le_max hge1.1 hge1.2.1 hge1.2.2 hm20.2 hm20.1 hmin)
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact hall.1
  · rw [h02, abs_neg]; exact hall.2.2
  · rw [h10, abs_neg]; exact hall.1
  · exact absurd rfl hij
  · exact hall.2.1
  · exact hall.2.2
  · rw [h21, abs_neg]; exact hall.2.1
  · exact absurd rfl hij

/-- Every off-diagonal entry of `TauCeti.matrixAtWord B₀ w` has absolute value at least `2` when
`B₀` is skew-symmetric and mutation-cyclic. -/
theorem IsSkewSymmetric.two_le_abs_matrixAtWord {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) (w : List (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) :
    2 ≤ |TauCeti.matrixAtWord B₀ w i j| :=
  (hB₀.matrixAtWord w).two_le_abs_of_isMutationCyclic (hmc.matrixAtWord w) hij

private theorem squareMatrixMutation_eq_paper_of_ne {B : Matrix (Fin 3) (Fin 3) ℤ} {k i j : Fin 3}
    (hik : i ≠ k) (hjk : j ≠ k) :
    squareMatrixMutation B k i j =
      B i j + Int.sign (B i k) * max (B i k * B k j) 0 := by
  rw [squareMatrixMutation_eq_paper]
  simp [hik, hjk]

private theorem cycle_opposite_mutation_abs {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hc : IsOrientedThreeCycle B) {k : Fin 3}
    (hc' : IsOrientedThreeCycle (squareMatrixMutation B k))
    {i j : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    |B i k| * |B k j| - |B i j| = |squareMatrixMutation B k i j| := by
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  have h' : IsSkewSymmetric (squareMatrixMutation B k) := hB.matrixAtWord [k]
  have h'21 := h'.apply_symm 1 2
  have h'02 := h'.apply_symm 2 0
  have h'10 := h'.apply_symm 0 1
  rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | exact absurd rfl hij
      | rcases hc with ⟨h01, h12, h20⟩ | ⟨h10', h21', h02'⟩
  · have hb12 : squareMatrixMutation B 0 1 2 = B 1 2 - B 0 1 * B 2 0 := by
      rw [squareMatrixMutation_eq_paper_of_ne hik hjk,
        Int.sign_eq_neg_one_of_neg (by omega : B 1 0 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 1 0 * B 0 2), h10, h02]; ring
    have hb20 : squareMatrixMutation B 0 2 0 < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rcases hc' with ⟨_, _, hb20p⟩ | ⟨_, hb21p, _⟩
    · exact absurd hb20p (not_lt.mpr hb20.le)
    · have : squareMatrixMutation B 0 1 2 < 0 := by rw [h'21] at hb21p; omega
      rw [abs_of_neg this, hb12, abs_of_neg (by omega : B 1 0 < 0),
        abs_of_neg (by omega : B 0 2 < 0), abs_of_pos h12, h10, h02]; ring
  · have hb12 : squareMatrixMutation B 0 1 2 = B 1 2 + B 1 0 * B 0 2 := by
      rw [squareMatrixMutation_eq_paper_of_ne hik hjk, Int.sign_eq_one_of_pos h10',
        max_eq_left (by nlinarith : 0 ≤ B 1 0 * B 0 2)]; ring
    have hb02 : squareMatrixMutation B 0 0 2 < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rcases hc' with ⟨_, hb12p, _⟩ | ⟨_, _, hb02p⟩
    · rw [abs_of_pos hb12p, hb12, abs_of_pos h10', abs_of_pos h02',
        abs_of_neg (by omega : B 1 2 < 0)]; ring
    · exact absurd hb02p (not_lt.mpr hb02.le)
  · have hb21 : squareMatrixMutation B 0 2 1 = -(B 1 2 - B 0 1 * B 2 0) := by
      rw [h'21, squareMatrixMutation_eq_paper_of_ne hjk hik,
        Int.sign_eq_neg_one_of_neg (by omega : B 1 0 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 1 0 * B 0 2), h10, h02]; ring
    have hb20 : squareMatrixMutation B 0 2 0 < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rcases hc' with ⟨_, _, hb20p⟩ | ⟨_, hb21p, _⟩
    · exact absurd hb20p (not_lt.mpr hb20.le)
    · rw [abs_of_pos hb21p, hb21, abs_of_pos h20, abs_of_pos h01,
        abs_of_neg (by omega : B 2 1 < 0), h21]; ring
  · have hb21 : squareMatrixMutation B 0 2 1 = -(B 1 2 + B 1 0 * B 0 2) := by
      rw [h'21, squareMatrixMutation_eq_paper_of_ne hjk hik, Int.sign_eq_one_of_pos h10',
        max_eq_left (by nlinarith : 0 ≤ B 1 0 * B 0 2)]; ring
    have hb02 : squareMatrixMutation B 0 0 2 < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rcases hc' with ⟨_, hb12p, _⟩ | ⟨_, _, hb02p⟩
    · have : squareMatrixMutation B 0 2 1 < 0 := by rw [h'21]; omega
      rw [abs_of_neg this, hb21, abs_of_neg (by omega : B 2 0 < 0),
        abs_of_neg (by omega : B 0 1 < 0), abs_of_pos h21', h02, h10, h21]; ring
    · exact absurd hb02p (not_lt.mpr hb02.le)
  · have hb02 : squareMatrixMutation B 1 0 2 = -(B 2 0 - B 1 2 * B 0 1) := by
      rw [h'02, squareMatrixMutation_eq_paper_of_ne hjk hik,
        Int.sign_eq_neg_one_of_neg (by omega : B 2 1 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 2 1 * B 1 0), h21, h10]; ring
    have hb01 : squareMatrixMutation B 1 0 1 < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rcases hc' with ⟨hb01p, _, _⟩ | ⟨_, _, hb02p⟩
    · exact absurd hb01p (not_lt.mpr hb01.le)
    · rw [abs_of_pos hb02p, hb02, abs_of_pos h01, abs_of_pos h12,
        abs_of_neg (by omega : B 0 2 < 0), h02]; ring
  · have hb02 : squareMatrixMutation B 1 0 2 = -(B 2 0 + B 2 1 * B 1 0) := by
      rw [h'02, squareMatrixMutation_eq_paper_of_ne hjk hik, Int.sign_eq_one_of_pos h21',
        max_eq_left (by nlinarith : 0 ≤ B 2 1 * B 1 0)]; ring
    have hb10 : squareMatrixMutation B 1 1 0 < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rcases hc' with ⟨_, _, hb20p⟩ | ⟨hb10p, _, _⟩
    · have : squareMatrixMutation B 1 0 2 < 0 := by rw [h'02]; omega
      rw [abs_of_neg this, hb02, abs_of_neg (by omega : B 0 1 < 0),
        abs_of_neg (by omega : B 1 2 < 0), abs_of_pos h02', h10, h21, h02]; ring
    · exact absurd hb10p (not_lt.mpr hb10.le)
  · have hb20 : squareMatrixMutation B 1 2 0 = B 2 0 - B 1 2 * B 0 1 := by
      rw [squareMatrixMutation_eq_paper_of_ne hik hjk,
        Int.sign_eq_neg_one_of_neg (by omega : B 2 1 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 2 1 * B 1 0), h21, h10]; ring
    have hb01 : squareMatrixMutation B 1 0 1 < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rcases hc' with ⟨hb01p, _, _⟩ | ⟨_, _, hb02p⟩
    · exact absurd hb01p (not_lt.mpr hb01.le)
    · have : squareMatrixMutation B 1 2 0 < 0 := by rw [h'02] at hb02p; omega
      rw [abs_of_neg this, hb20, abs_of_neg (by omega : B 2 1 < 0),
        abs_of_neg (by omega : B 1 0 < 0), abs_of_pos h20, h21, h10]; ring
  · have hb20 : squareMatrixMutation B 1 2 0 = B 2 0 + B 2 1 * B 1 0 := by
      rw [squareMatrixMutation_eq_paper_of_ne hik hjk, Int.sign_eq_one_of_pos h21',
        max_eq_left (by nlinarith : 0 ≤ B 2 1 * B 1 0)]; ring
    have hb10 : squareMatrixMutation B 1 1 0 < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rcases hc' with ⟨_, _, hb20p⟩ | ⟨hb10p, _, _⟩
    · rw [abs_of_pos hb20p, hb20, abs_of_pos h21', abs_of_pos h10',
        abs_of_neg (by omega : B 2 0 < 0)]; ring
    · exact absurd hb10p (not_lt.mpr hb10.le)
  · have hb01 : squareMatrixMutation B 2 0 1 = B 0 1 - B 2 0 * B 1 2 := by
      rw [squareMatrixMutation_eq_paper_of_ne hik hjk,
        Int.sign_eq_neg_one_of_neg (by omega : B 0 2 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 0 2 * B 2 1), h02, h21]; ring
    have hb12 : squareMatrixMutation B 2 1 2 < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rcases hc' with ⟨_, hb12p, _⟩ | ⟨hb10p, _, _⟩
    · exact absurd hb12p (not_lt.mpr hb12.le)
    · have : squareMatrixMutation B 2 0 1 < 0 := by rw [h'10] at hb10p; omega
      rw [abs_of_neg this, hb01, abs_of_neg (by omega : B 0 2 < 0),
        abs_of_neg (by omega : B 2 1 < 0), abs_of_pos h01, h02, h21]; ring
  · have hb01 : squareMatrixMutation B 2 0 1 = B 0 1 + B 0 2 * B 2 1 := by
      rw [squareMatrixMutation_eq_paper_of_ne hik hjk, Int.sign_eq_one_of_pos h02',
        max_eq_left (by nlinarith : 0 ≤ B 0 2 * B 2 1)]; ring
    have hb21 : squareMatrixMutation B 2 2 1 < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rcases hc' with ⟨hb01p, _, _⟩ | ⟨_, hb21p, _⟩
    · rw [abs_of_pos hb01p, hb01, abs_of_pos h02', abs_of_pos h21',
        abs_of_neg (by omega : B 0 1 < 0)]; ring
    · exact absurd hb21p (not_lt.mpr hb21.le)
  · have hb10 : squareMatrixMutation B 2 1 0 = -(B 0 1 - B 2 0 * B 1 2) := by
      rw [h'10, squareMatrixMutation_eq_paper_of_ne hjk hik,
        Int.sign_eq_neg_one_of_neg (by omega : B 0 2 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 0 2 * B 2 1), h02, h21]; ring
    have hb12 : squareMatrixMutation B 2 1 2 < 0 := by rw [squareMatrixMutation_apply_col]; omega
    rcases hc' with ⟨_, hb12p, _⟩ | ⟨hb10p, _, _⟩
    · exact absurd hb12p (not_lt.mpr hb12.le)
    · rw [abs_of_pos hb10p, hb10, abs_of_pos h12, abs_of_pos h20,
        abs_of_neg (by omega : B 1 0 < 0), h10]; ring
  · have hb10 : squareMatrixMutation B 2 1 0 = -(B 0 1 + B 0 2 * B 2 1) := by
      rw [h'10, squareMatrixMutation_eq_paper_of_ne hjk hik, Int.sign_eq_one_of_pos h02',
        max_eq_left (by nlinarith : 0 ≤ B 0 2 * B 2 1)]; ring
    have hb21 : squareMatrixMutation B 2 2 1 < 0 := by rw [squareMatrixMutation_apply_row]; omega
    rcases hc' with ⟨hb01p, _, _⟩ | ⟨_, hb21p, _⟩
    · have : squareMatrixMutation B 2 1 0 < 0 := by rw [h'10]; omega
      rw [abs_of_neg this, hb10, abs_of_neg (by omega : B 1 2 < 0),
        abs_of_neg (by omega : B 2 0 < 0), abs_of_pos h10', h21, h02, h10]; ring
    · exact absurd hb21p (not_lt.mpr hb21.le)

/-- Single-step $A$-mutation matches the pseudo-Cartan companion of `squareMatrixMutation` whenever
both `B` and `squareMatrixMutation B k` form oriented 3-cycles. -/
theorem IsSkewSymmetric.aMatrixStep_pseudoCartanCompanion {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hc : IsOrientedThreeCycle B) (k : Fin 3)
    (hc' : IsOrientedThreeCycle (squareMatrixMutation B k)) :
    aMatrixStep (pseudoCartanCompanion B) k =
      pseudoCartanCompanion (squareMatrixMutation B k) := by
  ext i j
  rw [aMatrixStep_apply hB.isSymm_pseudoCartanCompanion (fun x ↦ by simp),
    pseudoCartanCompanion_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    by_cases hmem : i = k ∨ j = k
    · simp only [hmem, ↓reduceIte, pseudoCartanCompanion_apply, hij]
      rcases hmem with rfl | rfl
      · rw [squareMatrixMutation_apply_row, abs_neg]
      · rw [squareMatrixMutation_apply_col, abs_neg]
    · push Not at hmem
      simp only [hmem.1, hmem.2, or_self, ↓reduceIte, pseudoCartanCompanion_apply,
        Ne.symm hmem.2, hij]
      exact cycle_opposite_mutation_abs hB hc hc' hmem.1 hmem.2 hij

/-- For a skew-symmetric mutation-cyclic `3 × 3` exchange matrix `B₀`, `aMatrixAtWord B₀ w` equals
`pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w)` for every mutation word `w`. -/
theorem IsSkewSymmetric.aMatrixAtWord_eq_pseudoCartanCompanion {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) (w : List (Fin 3)) :
    aMatrixAtWord B₀ w = pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    rw [aMatrixAtWord_append_singleton, ih, TauCeti.matrixAtWord_append,
      TauCeti.matrixAtWord_singleton]
    have hc : IsOrientedThreeCycle (TauCeti.matrixAtWord B₀ u) :=
      (hB₀.matrixAtWord u).isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord u)
    have hc' : IsOrientedThreeCycle (squareMatrixMutation (TauCeti.matrixAtWord B₀ u) k) := by
      have h' := (hB₀.matrixAtWord (u ++ [k])).isOrientedThreeCycle_of_isMutationCyclic
        (hmc.matrixAtWord (u ++ [k]))
      rwa [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton] at h'
    exact (hB₀.matrixAtWord u).aMatrixStep_pseudoCartanCompanion hc k hc'

end WeightBoundAndAMatrix

/-! ### 3. Canonical Cycle Neighbors and Markov `(3,3,3)` Witness -/

section NeighborsAndMarkov

/-- Unique out-neighbor of `i` in an oriented 3-cycle (`0 < B i (outNeighbor B i)`). -/
@[expose] def outNeighbor (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : Fin 3 :=
  if 0 < B i (i + 1) then i + 1 else i + 2

/-- Unique in-neighbor of `i` in an oriented 3-cycle (`0 < B (inNeighbor B i) i`). -/
@[expose] def inNeighbor (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : Fin 3 :=
  if 0 < B i (i + 1) then i + 2 else i + 1

theorem outNeighbor_def (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    outNeighbor B i = if 0 < B i (i + 1) then i + 1 else i + 2 := rfl

theorem inNeighbor_def (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    inNeighbor B i = if 0 < B i (i + 1) then i + 2 else i + 1 := rfl

/-- In an oriented 3-cycle `B`, `i`, `outNeighbor B i`, and `inNeighbor B i` are distinct and
satisfy `i → outNeighbor B i → inNeighbor B i → i`. -/
theorem IsSkewSymmetric.threeCycle_neighbors {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hc : IsOrientedThreeCycle B) (i : Fin 3) :
    i ≠ outNeighbor B i ∧ outNeighbor B i ≠ inNeighbor B i ∧ inNeighbor B i ≠ i ∧
      0 < B i (outNeighbor B i) ∧ 0 < B (outNeighbor B i) (inNeighbor B i) ∧
        0 < B (inNeighbor B i) i := by
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases hc with ⟨h01, h12, h20⟩ | ⟨h10', h21', h02'⟩
  · simp [outNeighbor_def, inNeighbor_def, h01, h12, h20]
  · simp [outNeighbor_def, inNeighbor_def, show ¬(0 < B 0 1) by omega, h02', h21', h10']
  · simp [outNeighbor_def, inNeighbor_def, h12, h20, h01]
  · simp [outNeighbor_def, inNeighbor_def, show ¬(0 < B 1 2) by omega, h10', h02', h21']
  · simp [outNeighbor_def, inNeighbor_def, h20, h01, h12]
  · simp [outNeighbor_def, inNeighbor_def, show ¬(0 < B 2 0) by omega, h21', h10', h02']

/-- For any distinct `a, b, c : Fin 3` in an oriented 3-cycle `B`, `B a c` and `B b c` have
strictly opposite nonzero signs. -/
theorem IsSkewSymmetric.threeCycle_col_opposite_signs {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsSkewSymmetric B) (hc : IsOrientedThreeCycle B) {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    B a c * B b c < 0 ∧
      ((0 < B a c ∧ B b c < 0) ∨ (B a c < 0 ∧ 0 < B b c)) := by
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hab
      | exact absurd rfl hbc
      | exact absurd rfl hca
      | rcases hc with ⟨h01, h12, h20⟩ | ⟨h10', h21', h02'⟩ <;>
        refine ⟨by nlinarith, ?_⟩ <;>
        first | (left; omega) | (right; omega)

/-- The Markov `(3,3,3)` exchange matrix from `rank3initialquiver` (Sections 2.1 & 3.1). -/
@[expose] def markovExchangeMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, -3, 3], ![3, 0, -3], ![-3, 3, 0]]

theorem markovExchangeMatrix_def :
    markovExchangeMatrix = Matrix.of ![![0, -3, 3], ![3, 0, -3], ![-3, 3, 0]] := rfl

@[simp, grind =]
theorem markovExchangeMatrix_apply (i j : Fin 3) :
    markovExchangeMatrix i j = ![![0, -3, 3], ![3, 0, -3], ![-3, 3, 0]] i j := rfl

/-- `markovExchangeMatrix` is skew-symmetric. -/
theorem isSkewSymmetric_markovExchangeMatrix : IsSkewSymmetric markovExchangeMatrix := by
  rw [isSkewSymmetric_iff_apply]
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> decide

private def markovInvariant (B : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  IsSkewSymmetric B ∧ IsOrientedThreeCycle B ∧
    3 ≤ |B 0 1| ∧ 3 ≤ |B 1 2| ∧ 3 ≤ |B 2 0| ∧
      |B 0 1| ^ 2 + |B 1 2| ^ 2 + |B 2 0| ^ 2 = |B 0 1| * |B 1 2| * |B 2 0|

private theorem markovInvariant_initial : markovInvariant markovExchangeMatrix := by
  refine ⟨isSkewSymmetric_markovExchangeMatrix, Or.inr ⟨by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

private theorem markov_step_ge_three {x y z : ℤ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    3 ≤ y * z - x ∧ (y * z - x) ^ 2 + y ^ 2 + z ^ 2 = (y * z - x) * y * z := by
  have hysq : 9 ≤ y ^ 2 := by nlinarith
  have hzsq : 9 ≤ z ^ 2 := by nlinarith
  have hmul : x * (y * z - x) = y ^ 2 + z ^ 2 := by linarith
  have hpos : 0 < y * z - x := by nlinarith
  have hne1 : y * z - x ≠ 1 := by
    intro h1
    have h4 : (2 * y - z) ^ 2 + 3 * z ^ 2 + 4 = 0 := by nlinarith
    nlinarith
  have hne2 : y * z - x ≠ 2 := by
    intro h2
    have hsq : (y - z) ^ 2 + 4 = 0 := by nlinarith
    nlinarith
  refine ⟨by omega, ?_⟩
  linear_combination heq

private theorem markovInvariant_squareMatrixMutation {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hinv : markovInvariant B) (k : Fin 3) :
    markovInvariant (squareMatrixMutation B k) := by
  obtain ⟨hB, hcyc, hx, hy, hz, heq⟩ := hinv
  have hB' : IsSkewSymmetric (squareMatrixMutation B k) := hB.matrixAtWord [k]
  have h10 := hB.apply_symm 0 1
  have h21 := hB.apply_symm 1 2
  have h02 := hB.apply_symm 2 0
  have h'10 := hB'.apply_symm 0 1
  have h'21 := hB'.apply_symm 1 2
  have h'02 := hB'.apply_symm 2 0
  rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases hcyc with ⟨h01, h12, h20⟩ | ⟨h10', h21', h02'⟩
  · rw [abs_of_pos h01] at hx heq
    rw [abs_of_pos h12] at hy heq
    rw [abs_of_pos h20] at hz heq
    have hs := markov_step_ge_three hy hx hz (by linarith)
    have hb12 : squareMatrixMutation B 0 1 2 = -(B 0 1 * B 2 0 - B 1 2) := by
      rw [squareMatrixMutation_eq_paper_of_ne (by decide) (by decide),
        Int.sign_eq_neg_one_of_neg (by omega : B 1 0 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 1 0 * B 0 2), h10, h02]; ring
    have hb01 : squareMatrixMutation B 0 0 1 = -B 0 1 := squareMatrixMutation_apply_row _ _ _
    have hb20 : squareMatrixMutation B 0 2 0 = -B 2 0 := squareMatrixMutation_apply_col _ _ _
    have h21p : 0 < squareMatrixMutation B 0 2 1 := by omega
    refine ⟨hB', Or.inr ⟨by omega, h21p, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [hb01, abs_neg, abs_of_pos h01]; exact hx
    · rw [abs_of_neg (by omega : squareMatrixMutation B 0 1 2 < 0), hb12, neg_neg]; exact hs.1
    · rw [hb20, abs_neg, abs_of_pos h20]; exact hz
    · rw [hb01, hb20, abs_neg, abs_neg, abs_of_pos h01, abs_of_pos h20,
        abs_of_neg (by omega : squareMatrixMutation B 0 1 2 < 0), hb12, neg_neg]
      linear_combination hs.2
  · have h01n : B 0 1 < 0 := by omega
    have h12n : B 1 2 < 0 := by omega
    have h20n : B 2 0 < 0 := by omega
    rw [abs_of_neg h01n] at hx heq
    rw [abs_of_neg h12n] at hy heq
    rw [abs_of_neg h20n] at hz heq
    have hs := markov_step_ge_three hy hx hz (by linarith)
    have hb12 : squareMatrixMutation B 0 1 2 = (-B 0 1) * (-B 2 0) - (-B 1 2) := by
      rw [squareMatrixMutation_eq_paper_of_ne (by decide) (by decide), Int.sign_eq_one_of_pos h10',
        max_eq_left (by nlinarith : 0 ≤ B 1 0 * B 0 2), h10, h02]; ring
    have hb01 : squareMatrixMutation B 0 0 1 = -B 0 1 := squareMatrixMutation_apply_row _ _ _
    have hb20 : squareMatrixMutation B 0 2 0 = -B 2 0 := squareMatrixMutation_apply_col _ _ _
    refine ⟨hB', Or.inl ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [hb01, abs_neg, abs_of_neg h01n]; exact hx
    · rw [abs_of_pos (by omega : 0 < squareMatrixMutation B 0 1 2), hb12]; exact hs.1
    · rw [hb20, abs_neg, abs_of_neg h20n]; exact hz
    · rw [hb01, hb20, abs_neg, abs_neg, abs_of_neg h01n, abs_of_neg h20n,
        abs_of_pos (by omega : 0 < squareMatrixMutation B 0 1 2), hb12]
      linear_combination hs.2
  · rw [abs_of_pos h01] at hx heq
    rw [abs_of_pos h12] at hy heq
    rw [abs_of_pos h20] at hz heq
    have hs := markov_step_ge_three hz hy hx (by linarith)
    have hb20 : squareMatrixMutation B 1 2 0 = -(B 1 2 * B 0 1 - B 2 0) := by
      rw [squareMatrixMutation_eq_paper_of_ne (by decide) (by decide),
        Int.sign_eq_neg_one_of_neg (by omega : B 2 1 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 2 1 * B 1 0), h21, h10]; ring
    have hb01 : squareMatrixMutation B 1 0 1 = -B 0 1 := squareMatrixMutation_apply_col _ _ _
    have hb12 : squareMatrixMutation B 1 1 2 = -B 1 2 := squareMatrixMutation_apply_row _ _ _
    have h02p : 0 < squareMatrixMutation B 1 0 2 := by omega
    refine ⟨hB', Or.inr ⟨by omega, by omega, h02p⟩, ?_, ?_, ?_, ?_⟩
    · rw [hb01, abs_neg, abs_of_pos h01]; exact hx
    · rw [hb12, abs_neg, abs_of_pos h12]; exact hy
    · rw [abs_of_neg (by omega : squareMatrixMutation B 1 2 0 < 0), hb20, neg_neg]; exact hs.1
    · rw [hb01, hb12, abs_neg, abs_neg, abs_of_pos h01, abs_of_pos h12,
        abs_of_neg (by omega : squareMatrixMutation B 1 2 0 < 0), hb20, neg_neg]
      linear_combination hs.2
  · have h01n : B 0 1 < 0 := by omega
    have h12n : B 1 2 < 0 := by omega
    have h20n : B 2 0 < 0 := by omega
    rw [abs_of_neg h01n] at hx heq
    rw [abs_of_neg h12n] at hy heq
    rw [abs_of_neg h20n] at hz heq
    have hs := markov_step_ge_three hz hy hx (by linarith)
    have hb20 : squareMatrixMutation B 1 2 0 = (-B 1 2) * (-B 0 1) - (-B 2 0) := by
      rw [squareMatrixMutation_eq_paper_of_ne (by decide) (by decide), Int.sign_eq_one_of_pos h21',
        max_eq_left (by nlinarith : 0 ≤ B 2 1 * B 1 0), h21, h10]; ring
    have hb01 : squareMatrixMutation B 1 0 1 = -B 0 1 := squareMatrixMutation_apply_col _ _ _
    have hb12 : squareMatrixMutation B 1 1 2 = -B 1 2 := squareMatrixMutation_apply_row _ _ _
    refine ⟨hB', Or.inl ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [hb01, abs_neg, abs_of_neg h01n]; exact hx
    · rw [hb12, abs_neg, abs_of_neg h12n]; exact hy
    · rw [abs_of_pos (by omega : 0 < squareMatrixMutation B 1 2 0), hb20]; exact hs.1
    · rw [hb01, hb12, abs_neg, abs_neg, abs_of_neg h01n, abs_of_neg h12n,
        abs_of_pos (by omega : 0 < squareMatrixMutation B 1 2 0), hb20]
      linear_combination hs.2
  · rw [abs_of_pos h01] at hx heq
    rw [abs_of_pos h12] at hy heq
    rw [abs_of_pos h20] at hz heq
    have hs := markov_step_ge_three hx hz hy (by linarith)
    have hb01 : squareMatrixMutation B 2 0 1 = -(B 2 0 * B 1 2 - B 0 1) := by
      rw [squareMatrixMutation_eq_paper_of_ne (by decide) (by decide),
        Int.sign_eq_neg_one_of_neg (by omega : B 0 2 < 0),
        max_eq_left (by nlinarith : 0 ≤ B 0 2 * B 2 1), h02, h21]; ring
    have hb12 : squareMatrixMutation B 2 1 2 = -B 1 2 := squareMatrixMutation_apply_col _ _ _
    have hb20 : squareMatrixMutation B 2 2 0 = -B 2 0 := squareMatrixMutation_apply_row _ _ _
    have h10p : 0 < squareMatrixMutation B 2 1 0 := by omega
    refine ⟨hB', Or.inr ⟨h10p, by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_neg (by omega : squareMatrixMutation B 2 0 1 < 0), hb01, neg_neg]; exact hs.1
    · rw [hb12, abs_neg, abs_of_pos h12]; exact hy
    · rw [hb20, abs_neg, abs_of_pos h20]; exact hz
    · rw [hb12, hb20, abs_neg, abs_neg, abs_of_pos h12, abs_of_pos h20,
        abs_of_neg (by omega : squareMatrixMutation B 2 0 1 < 0), hb01, neg_neg]
      linear_combination hs.2
  · have h01n : B 0 1 < 0 := by omega
    have h12n : B 1 2 < 0 := by omega
    have h20n : B 2 0 < 0 := by omega
    rw [abs_of_neg h01n] at hx heq
    rw [abs_of_neg h12n] at hy heq
    rw [abs_of_neg h20n] at hz heq
    have hs := markov_step_ge_three hx hz hy (by linarith)
    have hb01 : squareMatrixMutation B 2 0 1 = (-B 2 0) * (-B 1 2) - (-B 0 1) := by
      rw [squareMatrixMutation_eq_paper_of_ne (by decide) (by decide), Int.sign_eq_one_of_pos h02',
        max_eq_left (by nlinarith : 0 ≤ B 0 2 * B 2 1), h02, h21]; ring
    have hb12 : squareMatrixMutation B 2 1 2 = -B 1 2 := squareMatrixMutation_apply_col _ _ _
    have hb20 : squareMatrixMutation B 2 2 0 = -B 2 0 := squareMatrixMutation_apply_row _ _ _
    refine ⟨hB', Or.inl ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos (by omega : 0 < squareMatrixMutation B 2 0 1), hb01]; exact hs.1
    · rw [hb12, abs_neg, abs_of_neg h12n]; exact hy
    · rw [hb20, abs_neg, abs_of_neg h20n]; exact hz
    · rw [hb12, hb20, abs_neg, abs_neg, abs_of_neg h12n, abs_of_neg h20n,
        abs_of_pos (by omega : 0 < squareMatrixMutation B 2 0 1), hb01]
      linear_combination hs.2

/-- The Markov `(3,3,3)` exchange matrix `markovExchangeMatrix` is mutation-cyclic. -/
theorem isMutationCyclic_markovExchangeMatrix : IsMutationCyclic markovExchangeMatrix := by
  have hinv : ∀ w : List (Fin 3),
      markovInvariant (TauCeti.matrixAtWord markovExchangeMatrix w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact markovInvariant_initial
    | append_singleton u k ih =>
      rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton]
      exact markovInvariant_squareMatrixMutation ih k
  intro w
  exact (hinv w).2.1.not_isAcyclicDiagram

end NeighborsAndMarkov

end Papers.arxiv_2409_00599
