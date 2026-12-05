module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Multilinear
public import Papers.arxiv_2406_07557.Models
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Classification of $4$-Dimensional Anticommutative $3$-Ary Algebras ($\mathfrak{ACom}^3_4$)

This module formalizes Section 3 (*The algebraic classification of four dimensional
anticommutative $3$-ary algebras ($\mathfrak{ACom}^3_4$)*) of Ivan Kaygorodov and Yury Volkov,
*Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`).

Using Filippov's bijective correspondence `AlgebraVariety.filippovFromMatrix` /
`AlgebraVariety.filippovMatrix` between $4 \times 4$ complex matrices and $4$-dimensional
anticommutative $3$-ary algebras (`AlgebraVariety.alternatingMultilinearVariety ℂ 3 4`), we
construct the fifteen canonical $3$-ary algebra structures `acom3_4StructOfModel m` and verify
their explicit $3$-ary multiplication tables on the standard basis $e_1, e_2, e_3, e_4$.

## Main declarations

* `Papers.«arxiv-2406.07557».acom3_4StructOfModel`: the $4$-dimensional anticommutative $3$-ary
  algebra (`MultilinearAlgStruct ℂ 3 4`) attached to each `Heisenberg5Model` via
  `AlgebraVariety.filippovFromMatrix`.
* `Papers.«arxiv-2406.07557».acom3_4StructOfModel_mem_alternating`: membership in
  `AlgebraVariety.alternatingMultilinearVariety ℂ 3 4`.
* `Papers.«arxiv-2406.07557».acom3_4_mult_table_h01` through
  `Papers.«arxiv-2406.07557».acom3_4_mult_table_h15`: explicit $3$-ary bracket multiplication
  tables for all fifteen families.
* `Papers.«arxiv-2406.07557».acom3_4_isomorphic_iff_isCongruent` and
  `Papers.«arxiv-2406.07557».acom3_4_degeneratesTo_iff_congruenceDegeneratesTo`: isomorphism and
  Zariski-closure degeneration equivalence with $4 \times 4$ matrix congruence.

## Source correspondence

* `main.tex`, lines 993–1105 (classification table of
  $\mathfrak{ACom}^3_4$ and Corollary on its degeneration graph).

## Formalization notes

* In `main.tex`, line 1021, the table entry for $\mathfrak{H}_{07}$ lists
  $[e_1, e_2, e_4] = -e_1 - e_2$. Under the sign convention
  $A^{\mu}_{i, j} = (-1)^{i-1} c^{j}_{i_1, i_2, i_3}$ (`main.tex`, line 998) and the matrix of
  $\mathfrak{H}_{07}$ (`main.tex`, lines 321–325), row $3$ ($i = 3$, sign $(-1)^2 = +1$) is
  $(1, 1, 0, 0)$, so $[e_1, e_2, e_4] = e_1 + e_2$ (`acom3_4_mult_table_h07`).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Four-Dimensional Anticommutative $3$-Ary Models via Filippov's Correspondence -/

section Models3Ary

/-- The $4$-dimensional anticommutative $3$-ary algebra (`MultilinearAlgStruct ℂ 3 4`) associated
to a five-dimensional noncommutative Heisenberg model `m` via Filippov's matrix-to-tensor map
`filippovFromMatrix`. -/
noncomputable def acom3_4StructOfModel (m : Heisenberg5Model) : MultilinearAlgStruct ℂ 3 4 :=
  filippovFromMatrix m.toMatrix

lemma acom3_4StructOfModel_def (m : Heisenberg5Model) :
    acom3_4StructOfModel m = filippovFromMatrix m.toMatrix := rfl

theorem acom3_4StructOfModel_mem_alternating (m : Heisenberg5Model) :
    acom3_4StructOfModel m ∈ alternatingMultilinearVariety ℂ 3 4 :=
  filippovFromMatrix_mem_alternating m.toMatrix

theorem acom3_4StructOfModel_ne_zero (m : Heisenberg5Model) :
    acom3_4StructOfModel m ≠ 0 := by
  intro h0
  have hmat : filippovMatrix (acom3_4StructOfModel m) = filippovMatrix 0 :=
    congrArg filippovMatrix h0
  rw [acom3_4StructOfModel_def, filippovMatrix_filippovFromMatrix, map_zero] at hmat
  exact Heisenberg5Model.toMatrix_ne_zero m hmat

/-- Two $4$-dimensional anticommutative $3$-ary models are isomorphic if and only if their
defining $4 \times 4$ matrices are congruent. -/
theorem acom3_4_isomorphic_iff_isCongruent (m₁ m₂ : Heisenberg5Model) :
    MultilinearIsomorphic (acom3_4StructOfModel m₁) (acom3_4StructOfModel m₂) ↔
      Matrix.IsCongruent m₁.toMatrix m₂.toMatrix := by
  rw [acom3_4StructOfModel, acom3_4StructOfModel,
    multilinearIsomorphic_iff_isCongruent_filippovMatrix (K := ℂ) (by decide)
      (filippovFromMatrix_mem_alternating m₁.toMatrix)
      (filippovFromMatrix_mem_alternating m₂.toMatrix),
    filippovMatrix_filippovFromMatrix, filippovMatrix_filippovFromMatrix]

/-- One $4$-dimensional anticommutative $3$-ary model degenerates to another in
`alternatingMultilinearVariety ℂ 3 4` if and only if its defining $4 \times 4$ matrix degenerates
by congruence to the other's matrix. -/
theorem acom3_4_degeneratesTo_iff_congruenceDegeneratesTo (m₁ m₂ : Heisenberg5Model) :
    MultilinearDegeneratesTo (acom3_4StructOfModel m₁) (acom3_4StructOfModel m₂) ↔
      Matrix.CongruenceDegeneratesTo m₁.toMatrix m₂.toMatrix := by
  rw [acom3_4StructOfModel, acom3_4StructOfModel,
    multilinearDegeneratesTo_iff_congruenceDegeneratesTo_filippovMatrix (K := ℂ) (by decide)
      (filippovFromMatrix_mem_alternating m₁.toMatrix)
      (filippovFromMatrix_mem_alternating m₂.toMatrix),
    filippovMatrix_filippovFromMatrix, filippovMatrix_filippovFromMatrix]

end Models3Ary

/-! ### Explicit $3$-Ary Multiplication Tables (`main.tex`, lines 1003–1095) -/

section MultiplicationTables

/-- Evaluate a $3$-ary structure constant tensor on the standard basis vectors at ordered
basis triple `(i₁, i₂, i₃)`. -/
noncomputable def evalTriple (c : MultilinearAlgStruct ℂ 3 4)
    (i₁ i₂ i₃ : Fin 4) : Fin 4 → ℂ :=
  c.toMultilinearMap ![Pi.single i₁ 1, Pi.single i₂ 1, Pi.single i₃ 1]

lemma evalTriple_def (c : MultilinearAlgStruct ℂ 3 4) (i₁ i₂ i₃ : Fin 4) :
    evalTriple c i₁ i₂ i₃ =
      c.toMultilinearMap ![Pi.single i₁ 1, Pi.single i₂ 1, Pi.single i₃ 1] := rfl

private lemma evalTriple_apply (c : MultilinearAlgStruct ℂ 3 4)
    (i₁ i₂ i₃ j : Fin 4) :
    evalTriple c i₁ i₂ i₃ j = c (![i₁, i₂, i₃], j) := by
  rw [evalTriple_def]
  exact c.toMultilinearMap_single ![i₁, i₂, i₃] j

private lemma succAbove_three_eq : (3 : Fin 4).succAbove = ![0, 1, 2] := by
  ext r; fin_cases r <;> rfl

private lemma succAbove_two_eq : (2 : Fin 4).succAbove = ![0, 1, 3] := by
  ext r; fin_cases r <;> rfl

private lemma succAbove_one_eq : (1 : Fin 4).succAbove = ![0, 2, 3] := by
  ext r; fin_cases r <;> rfl

private lemma succAbove_zero_eq : (0 : Fin 4).succAbove = ![1, 2, 3] := by
  ext r; fin_cases r <;> rfl

private lemma filippov_triple_012 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 0 1 2 j = -A 3 j := by
  have h := congrFun (congrFun (filippovMatrix_filippovFromMatrix A) 3) j
  rw [filippovMatrix_apply, succAbove_three_eq,
    ← evalTriple_apply (filippovFromMatrix A) 0 1 2 j] at h
  norm_num at h
  linear_combination -h

private lemma filippov_triple_013 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 0 1 3 j = A 2 j := by
  have h := congrFun (congrFun (filippovMatrix_filippovFromMatrix A) 2) j
  rw [filippovMatrix_apply, succAbove_two_eq,
    ← evalTriple_apply (filippovFromMatrix A) 0 1 3 j] at h
  norm_num at h
  exact h

private lemma filippov_triple_023 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 0 2 3 j = -A 1 j := by
  have h := congrFun (congrFun (filippovMatrix_filippovFromMatrix A) 1) j
  rw [filippovMatrix_apply, succAbove_one_eq,
    ← evalTriple_apply (filippovFromMatrix A) 0 2 3 j] at h
  norm_num at h
  linear_combination -h

private lemma filippov_triple_123 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 1 2 3 j = A 0 j := by
  have h := congrFun (congrFun (filippovMatrix_filippovFromMatrix A) 0) j
  rw [filippovMatrix_apply, succAbove_zero_eq,
    ← evalTriple_apply (filippovFromMatrix A) 1 2 3 j] at h
  norm_num at h
  exact h

/-- Multiplication table of $\mathfrak{H}_{01}$ in $\mathfrak{ACom}^3_4$:
$[e_2, e_3, e_4] = e_1$, all other ordered triples zero. -/
theorem acom3_4_mult_table_h01 :
    evalTriple (acom3_4StructOfModel .h01) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h01) 0 1 3 = 0 ∧
    evalTriple (acom3_4StructOfModel .h01) 0 2 3 = 0 ∧
    evalTriple (acom3_4StructOfModel .h01) 1 2 3 = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h01, filippov_triple_012,
        matH01_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h01, filippov_triple_013,
        matH01_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h01, filippov_triple_023,
        matH01_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h01, filippov_triple_123,
        matH01_apply]

/-- Multiplication table of $\mathfrak{H}_{02}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_3, e_4] = -e_1 - e_2$, $[e_2, e_3, e_4] = -e_2$. -/
theorem acom3_4_mult_table_h02 :
    evalTriple (acom3_4StructOfModel .h02) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h02) 0 1 3 = 0 ∧
    evalTriple (acom3_4StructOfModel .h02) 0 2 3 = -Pi.single 0 1 - Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel .h02) 1 2 3 = -Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h02, filippov_triple_012,
        matH02_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h02, filippov_triple_013,
        matH02_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h02, filippov_triple_023,
        matH02_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h02, filippov_triple_123,
        matH02_apply]

/-- Multiplication table of $\mathfrak{H}_{03}^\lambda$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_3, e_4] = -\lambda e_1$, $[e_2, e_3, e_4] = e_2$. -/
theorem acom3_4_mult_table_h03 (lam : ℂ) :
    evalTriple (acom3_4StructOfModel (.h03 lam)) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel (.h03 lam)) 0 1 3 = 0 ∧
    evalTriple (acom3_4StructOfModel (.h03 lam)) 0 2 3 = -lam • Pi.single 0 1 ∧
    evalTriple (acom3_4StructOfModel (.h03 lam)) 1 2 3 = Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h03, filippov_triple_012,
        matH03_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h03, filippov_triple_013,
        matH03_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h03, filippov_triple_023,
        matH03_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h03, filippov_triple_123,
        matH03_apply]

/-- Multiplication table of $\mathfrak{H}_{04}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_4] = e_2 + e_3$, $[e_1, e_3, e_4] = e_3$, $[e_2, e_3, e_4] = e_1$. -/
theorem acom3_4_mult_table_h04 :
    evalTriple (acom3_4StructOfModel .h04) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h04) 0 1 3 = Pi.single 1 1 + Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h04) 0 2 3 = Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h04) 1 2 3 = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h04, filippov_triple_012,
        matH04_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h04, filippov_triple_013,
        matH04_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h04, filippov_triple_023,
        matH04_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h04, filippov_triple_123,
        matH04_apply]

/-- Multiplication table of $\mathfrak{H}_{05}^\lambda$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_4] = \lambda e_2$, $[e_1, e_3, e_4] = -e_3$, $[e_2, e_3, e_4] = e_1$. -/
theorem acom3_4_mult_table_h05 (lam : ℂ) :
    evalTriple (acom3_4StructOfModel (.h05 lam)) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel (.h05 lam)) 0 1 3 = lam • Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel (.h05 lam)) 0 2 3 = -Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel (.h05 lam)) 1 2 3 = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h05, filippov_triple_012,
        matH05_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h05, filippov_triple_013,
        matH05_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h05, filippov_triple_023,
        matH05_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h05, filippov_triple_123,
        matH05_apply]

/-- Multiplication table of $\mathfrak{H}_{06}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_3, e_4] = -e_3$, $[e_2, e_3, e_4] = e_2$. -/
theorem acom3_4_mult_table_h06 :
    evalTriple (acom3_4StructOfModel .h06) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h06) 0 1 3 = 0 ∧
    evalTriple (acom3_4StructOfModel .h06) 0 2 3 = -Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h06) 1 2 3 = Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h06, filippov_triple_012,
        matH06_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h06, filippov_triple_013,
        matH06_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h06, filippov_triple_023,
        matH06_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h06, filippov_triple_123,
        matH06_apply]

/-- Multiplication table of $\mathfrak{H}_{07}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_4] = e_1 + e_2$, $[e_1, e_3, e_4] = e_2 + e_3$, $[e_2, e_3, e_4] = e_3$. -/
theorem acom3_4_mult_table_h07 :
    evalTriple (acom3_4StructOfModel .h07) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h07) 0 1 3 = Pi.single 0 1 + Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel .h07) 0 2 3 = Pi.single 1 1 + Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h07) 1 2 3 = Pi.single 2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h07, filippov_triple_012,
        matH07_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h07, filippov_triple_013,
        matH07_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h07, filippov_triple_023,
        matH07_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h07, filippov_triple_123,
        matH07_apply]

/-- Multiplication table of $\mathfrak{H}_{08}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_3] = -e_1 - e_2$, $[e_1, e_2, e_4] = -e_2 - e_3$,
$[e_1, e_3, e_4] = -e_3 - e_4$, $[e_2, e_3, e_4] = -e_4$. -/
theorem acom3_4_mult_table_h08 :
    evalTriple (acom3_4StructOfModel .h08) 0 1 2 = -Pi.single 0 1 - Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel .h08) 0 1 3 = -Pi.single 1 1 - Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h08) 0 2 3 = -Pi.single 2 1 - Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h08) 1 2 3 = -Pi.single 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h08, filippov_triple_012,
        matH08_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h08, filippov_triple_013,
        matH08_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h08, filippov_triple_023,
        matH08_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h08, filippov_triple_123,
        matH08_apply]

/-- Multiplication table of $\mathfrak{H}_{09}^\lambda$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_3] = -\lambda e_2$, $[e_1, e_2, e_4] = \lambda e_1 + e_2$,
$[e_1, e_3, e_4] = -e_4$, $[e_2, e_3, e_4] = e_3$. -/
theorem acom3_4_mult_table_h09 (lam : ℂ) :
    evalTriple (acom3_4StructOfModel (.h09 lam)) 0 1 2 = -lam • Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel (.h09 lam)) 0 1 3 = lam • Pi.single 0 1 + Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel (.h09 lam)) 0 2 3 = -Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel (.h09 lam)) 1 2 3 = Pi.single 2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h09, filippov_triple_012,
        matH09_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h09, filippov_triple_013,
        matH09_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h09, filippov_triple_023,
        matH09_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h09, filippov_triple_123,
        matH09_apply]

/-- Multiplication table of $\mathfrak{H}_{10}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_4] = e_4$, $[e_1, e_3, e_4] = -e_3$, $[e_2, e_3, e_4] = e_1$. -/
theorem acom3_4_mult_table_h10 :
    evalTriple (acom3_4StructOfModel .h10) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h10) 0 1 3 = Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h10) 0 2 3 = -Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h10) 1 2 3 = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h10, filippov_triple_012,
        matH10_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h10, filippov_triple_013,
        matH10_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h10, filippov_triple_023,
        matH10_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h10, filippov_triple_123,
        matH10_apply]

/-- Multiplication table of $\mathfrak{H}_{11}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_3] = -e_2 - e_3$, $[e_1, e_2, e_4] = -e_3 - e_4$,
$[e_1, e_3, e_4] = -e_4$, $[e_2, e_3, e_4] = e_1$. -/
theorem acom3_4_mult_table_h11 :
    evalTriple (acom3_4StructOfModel .h11) 0 1 2 = -Pi.single 1 1 - Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h11) 0 1 3 = -Pi.single 2 1 - Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h11) 0 2 3 = -Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h11) 1 2 3 = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h11, filippov_triple_012,
        matH11_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h11, filippov_triple_013,
        matH11_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h11, filippov_triple_023,
        matH11_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h11, filippov_triple_123,
        matH11_apply]

/-- Multiplication table of $\mathfrak{H}_{12}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_3] = -e_3 - e_4$, $[e_1, e_2, e_4] = -e_4$,
$[e_1, e_3, e_4] = -e_1 - e_2$, $[e_2, e_3, e_4] = -e_2$. -/
theorem acom3_4_mult_table_h12 :
    evalTriple (acom3_4StructOfModel .h12) 0 1 2 = -Pi.single 2 1 - Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h12) 0 1 3 = -Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h12) 0 2 3 = -Pi.single 0 1 - Pi.single 1 1 ∧
    evalTriple (acom3_4StructOfModel .h12) 1 2 3 = -Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h12, filippov_triple_012,
        matH12_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h12, filippov_triple_013,
        matH12_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h12, filippov_triple_023,
        matH12_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h12, filippov_triple_123,
        matH12_apply]

/-- Multiplication table of $\mathfrak{H}_{13}^{\lambda;\mu}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_3] = -\lambda e_3$, $[e_1, e_2, e_4] = e_4$,
$[e_1, e_3, e_4] = -\mu e_1$, $[e_2, e_3, e_4] = e_2$. -/
theorem acom3_4_mult_table_h13 (lam mu : ℂ) :
    evalTriple (acom3_4StructOfModel (.h13 lam mu)) 0 1 2 = -lam • Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel (.h13 lam mu)) 0 1 3 = Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel (.h13 lam mu)) 0 2 3 = -mu • Pi.single 0 1 ∧
    evalTriple (acom3_4StructOfModel (.h13 lam mu)) 1 2 3 = Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h13, filippov_triple_012,
        matH13_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h13, filippov_triple_013,
        matH13_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h13, filippov_triple_023,
        matH13_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h13, filippov_triple_123,
        matH13_apply]

/-- Multiplication table of $\mathfrak{H}_{14}^\lambda$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_3] = -e_3 - e_4$, $[e_1, e_2, e_4] = -e_4$,
$[e_1, e_3, e_4] = -\lambda e_1$, $[e_2, e_3, e_4] = e_2$. -/
theorem acom3_4_mult_table_h14 (lam : ℂ) :
    evalTriple (acom3_4StructOfModel (.h14 lam)) 0 1 2 = -Pi.single 2 1 - Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel (.h14 lam)) 0 1 3 = -Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel (.h14 lam)) 0 2 3 = -lam • Pi.single 0 1 ∧
    evalTriple (acom3_4StructOfModel (.h14 lam)) 1 2 3 = Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h14, filippov_triple_012,
        matH14_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h14, filippov_triple_013,
        matH14_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h14, filippov_triple_023,
        matH14_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h14, filippov_triple_123,
        matH14_apply]

/-- Multiplication table of $\mathfrak{H}_{15}$ in $\mathfrak{ACom}^3_4$:
$[e_1, e_2, e_4] = e_4$, $[e_1, e_3, e_4] = -e_3$, $[e_2, e_3, e_4] = e_2$. -/
theorem acom3_4_mult_table_h15 :
    evalTriple (acom3_4StructOfModel .h15) 0 1 2 = 0 ∧
    evalTriple (acom3_4StructOfModel .h15) 0 1 3 = Pi.single 3 1 ∧
    evalTriple (acom3_4StructOfModel .h15) 0 2 3 = -Pi.single 2 1 ∧
    evalTriple (acom3_4StructOfModel .h15) 1 2 3 = Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h15, filippov_triple_012,
        matH15_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h15, filippov_triple_013,
        matH15_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h15, filippov_triple_023,
        matH15_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h15, filippov_triple_123,
        matH15_apply]

end MultiplicationTables

end Papers.arxiv_2406_07557
