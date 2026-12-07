/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parametrization Maps for 2 × 2 and 3 × 3 Copositive Matrices

Parametrization maps and entry-level APIs from Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* $2 \times 2$ copositive parametrization `paramTwoMat` ($\mathcal{CF}_2$).
* Positive null-vector recovery map `nullVecToMatrix3` ($f$), linear simplex map
  `simplexToPairwiseLinear` ($g$), and open-simplex boundary parametrization `boundaryParamOpen3`
  ($\Psi$ on $\mathrm{int}(\Delta_3)$).
* Desingularizing change of coordinates `coordChange3` ($\psi$), rational weights `coordWeight3`
  ($c_{ij}$), extended boundary parametrization `boundaryParam3` ($\Psi$), ray projection
  `projectOut3` ($\phi$), and full $3 \times 3$ parametrization `param3` ($\Phi$) on
  `paramDomain3`.

## Main declarations

* `Papers.arxiv_2401_06023.paramTwoMat`,
  `Papers.arxiv_2401_06023.dotProduct_paramTwoMat_mulVec`.
* `Papers.arxiv_2401_06023.nullVecToMatrix3`,
  `Papers.arxiv_2401_06023.simplexToPairwiseLinear`,
  `Papers.arxiv_2401_06023.boundaryParamOpen3`.
* `Papers.arxiv_2401_06023.coordChange3`, `Papers.arxiv_2401_06023.coordWeight3`,
  `Papers.arxiv_2401_06023.coordWeight3_symm`, `Papers.arxiv_2401_06023.boundaryParam3`.
* `Papers.arxiv_2401_06023.projectOut3`, `Papers.arxiv_2401_06023.projectOut3_eq_add_smul`,
  `Papers.arxiv_2401_06023.param3`, `Papers.arxiv_2401_06023.param3_diag`,
  `Papers.arxiv_2401_06023.paramDomain3`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 1, eq. (`paper.tex:79-86`): `paramTwoMat`.
* Section 3, Lemma 3 & Theorem 1 (`paper.tex:283-337`, `438-464`):
  `nullVecToMatrix3`, `simplexToPairwiseLinear`, `boundaryParamOpen3`.
* Section 4, Lemma 6 & Theorem 2 (`paper.tex:577-595`, `650-661`):
  `coordChange3`, `coordWeight3`, `boundaryParam3`.
* Section 5–6, Lemma 7 & Theorem 3 (`paper.tex:691-707`, `785-800`):
  `projectOut3`, `param3`, `paramDomain3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### 2 × 2 copositive parametrization map -/

/-- The bijective parametrization map for $2 \times 2$ copositive matrices $\mathcal{CF}_2$:
$(t_1, t_2, \lambda) \mapsto \begin{bmatrix} t_1^2 & -t_1 t_2 + \lambda \\
-t_1 t_2 + \lambda & t_2^2 \end{bmatrix}$. -/
def paramTwoMat (t₁ t₂ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmMatrix2 (t₁ ^ 2) (t₂ ^ 2) (-t₁ * t₂ + lam)

/-- Definitional formula for `paramTwoMat`. -/
theorem paramTwoMat_def (t₁ t₂ lam : ℝ) :
    paramTwoMat t₁ t₂ lam = symmMatrix2 (t₁ ^ 2) (t₂ ^ 2) (-t₁ * t₂ + lam) := by rfl

/-- Entry `(0, 0)` of `paramTwoMat`. -/
@[simp, grind =] theorem paramTwoMat_apply_zero_zero (t₁ t₂ lam : ℝ) :
    paramTwoMat t₁ t₂ lam 0 0 = t₁ ^ 2 := by simp [paramTwoMat_def]

/-- Entry `(0, 1)` of `paramTwoMat`. -/
@[simp, grind =] theorem paramTwoMat_apply_zero_one (t₁ t₂ lam : ℝ) :
    paramTwoMat t₁ t₂ lam 0 1 = -t₁ * t₂ + lam := by simp [paramTwoMat_def]

/-- Entry `(1, 0)` of `paramTwoMat`. -/
@[simp, grind =] theorem paramTwoMat_apply_one_zero (t₁ t₂ lam : ℝ) :
    paramTwoMat t₁ t₂ lam 1 0 = -t₁ * t₂ + lam := by simp [paramTwoMat_def]

/-- Entry `(1, 1)` of `paramTwoMat`. -/
@[simp, grind =] theorem paramTwoMat_apply_one_one (t₁ t₂ lam : ℝ) :
    paramTwoMat t₁ t₂ lam 1 1 = t₂ ^ 2 := by simp [paramTwoMat_def]

/-- Every `paramTwoMat` is symmetric. -/
@[simp] theorem isSymm_paramTwoMat (t₁ t₂ lam : ℝ) :
    (paramTwoMat t₁ t₂ lam).IsSymm :=
  isSymm_symmMatrix2 _ _ _

/-- Quadratic form of `paramTwoMat`. -/
theorem dotProduct_paramTwoMat_mulVec (t₁ t₂ lam : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (paramTwoMat t₁ t₂ lam *ᵥ x) =
      (t₁ * x 0 - t₂ * x 1) ^ 2 + 2 * lam * x 0 * x 1 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    paramTwoMat_apply_zero_zero, paramTwoMat_apply_zero_one,
    paramTwoMat_apply_one_zero, paramTwoMat_apply_one_one]
  ring

/-! ### Open curved-boundary parametrization maps -/

/-- The map $f(p)$ recovering the unique unit-diagonal symmetric $3 \times 3$ matrix having
positive null vector $p = (p_1, p_2, p_3)$. -/
noncomputable def nullVecToMatrix3 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  unitDiagSymm3
    ((p 2 ^ 2 - (p 0 ^ 2 + p 1 ^ 2)) / (2 * p 0 * p 1))
    ((p 1 ^ 2 - (p 0 ^ 2 + p 2 ^ 2)) / (2 * p 0 * p 2))
    ((p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2)) / (2 * p 1 * p 2))

/-- Definitional formula for `nullVecToMatrix3`. -/
theorem nullVecToMatrix3_def (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p =
      unitDiagSymm3
        ((p 2 ^ 2 - (p 0 ^ 2 + p 1 ^ 2)) / (2 * p 0 * p 1))
        ((p 1 ^ 2 - (p 0 ^ 2 + p 2 ^ 2)) / (2 * p 0 * p 2))
        ((p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2)) / (2 * p 1 * p 2)) := by rfl

/-- Symmetry of `nullVecToMatrix3 p`. -/
@[simp] theorem nullVecToMatrix3_isSymm (p : Fin 3 → ℝ) : (nullVecToMatrix3 p).IsSymm :=
  isSymm_unitDiagSymm3 _ _ _

/-- Diagonal entries of `nullVecToMatrix3 p` equal `1`. -/
@[simp] theorem nullVecToMatrix3_diag (p : Fin 3 → ℝ) (i : Fin 3) :
    nullVecToMatrix3 p i i = 1 :=
  unitDiagSymm3_diag _ _ _ i

/-- Entry `(0, 1)` of `nullVecToMatrix3 p`. -/
@[simp, grind =] theorem nullVecToMatrix3_apply_zero_one (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p 0 1 = (p 2 ^ 2 - (p 0 ^ 2 + p 1 ^ 2)) / (2 * p 0 * p 1) := by
  simp [nullVecToMatrix3_def]

/-- Entry `(1, 0)` of `nullVecToMatrix3 p`. -/
@[simp, grind =] theorem nullVecToMatrix3_apply_one_zero (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p 1 0 = (p 2 ^ 2 - (p 0 ^ 2 + p 1 ^ 2)) / (2 * p 0 * p 1) := by
  simp [nullVecToMatrix3_def]

/-- Entry `(0, 2)` of `nullVecToMatrix3 p`. -/
@[simp, grind =] theorem nullVecToMatrix3_apply_zero_two (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p 0 2 = (p 1 ^ 2 - (p 0 ^ 2 + p 2 ^ 2)) / (2 * p 0 * p 2) := by
  simp [nullVecToMatrix3_def]

/-- Entry `(2, 0)` of `nullVecToMatrix3 p`. -/
@[simp, grind =] theorem nullVecToMatrix3_apply_two_zero (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p 2 0 = (p 1 ^ 2 - (p 0 ^ 2 + p 2 ^ 2)) / (2 * p 0 * p 2) := by
  simp [nullVecToMatrix3_def]

/-- Entry `(1, 2)` of `nullVecToMatrix3 p`. -/
@[simp, grind =] theorem nullVecToMatrix3_apply_one_two (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p 1 2 = (p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2)) / (2 * p 1 * p 2) := by
  simp [nullVecToMatrix3_def]

/-- Entry `(2, 1)` of `nullVecToMatrix3 p`. -/
@[simp, grind =] theorem nullVecToMatrix3_apply_two_one (p : Fin 3 → ℝ) :
    nullVecToMatrix3 p 2 1 = (p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2)) / (2 * p 1 * p 2) := by
  simp [nullVecToMatrix3_def]

/-- The linear bijection $g(t_1, t_2, t_3) = (t_2 + t_3, t_1 + t_3, t_1 + t_2)$ from $\Delta_3$ to
$\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\}$. -/
def simplexToPairwiseLinear (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
  | 0 => t 1 + t 2
  | 1 => t 0 + t 2
  | 2 => t 0 + t 1

/-- Definitional formula for `simplexToPairwiseLinear`. -/
theorem simplexToPairwiseLinear_def (t : Fin 3 → ℝ) (i : Fin 3) :
    simplexToPairwiseLinear t i = match i with
    | 0 => t 1 + t 2
    | 1 => t 0 + t 2
    | 2 => t 0 + t 1 := by rfl

/-- Evaluation of `simplexToPairwiseLinear` at coordinate `0`. -/
@[simp, grind =] theorem simplexToPairwiseLinear_zero (t : Fin 3 → ℝ) :
    simplexToPairwiseLinear t 0 = t 1 + t 2 := by rfl

/-- Evaluation of `simplexToPairwiseLinear` at coordinate `1`. -/
@[simp, grind =] theorem simplexToPairwiseLinear_one (t : Fin 3 → ℝ) :
    simplexToPairwiseLinear t 1 = t 0 + t 2 := by rfl

/-- Evaluation of `simplexToPairwiseLinear` at coordinate `2`. -/
@[simp, grind =] theorem simplexToPairwiseLinear_two (t : Fin 3 → ℝ) :
    simplexToPairwiseLinear t 2 = t 0 + t 1 := by rfl

/-- Open-simplex curved-boundary parametrization $f \circ g$ on $\mathrm{int}(\Delta_3)$ with
entries $\frac{2 t_i t_j}{(1 - t_i)(1 - t_j)} - 1$. -/
noncomputable def boundaryParamOpen3 (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  unitDiagSymm3
    (2 * t 0 * t 1 / ((1 - t 0) * (1 - t 1)) - 1)
    (2 * t 0 * t 2 / ((1 - t 0) * (1 - t 2)) - 1)
    (2 * t 1 * t 2 / ((1 - t 1) * (1 - t 2)) - 1)

/-- Definitional formula for `boundaryParamOpen3`. -/
theorem boundaryParamOpen3_def (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t =
      unitDiagSymm3
        (2 * t 0 * t 1 / ((1 - t 0) * (1 - t 1)) - 1)
        (2 * t 0 * t 2 / ((1 - t 0) * (1 - t 2)) - 1)
        (2 * t 1 * t 2 / ((1 - t 1) * (1 - t 2)) - 1) := by rfl

/-- Symmetry of `boundaryParamOpen3 t`. -/
@[simp] theorem isSymm_boundaryParamOpen3 (t : Fin 3 → ℝ) : (boundaryParamOpen3 t).IsSymm :=
  isSymm_unitDiagSymm3 _ _ _

/-- Diagonal entries of `boundaryParamOpen3 t` equal `1`. -/
@[simp] theorem boundaryParamOpen3_diag (t : Fin 3 → ℝ) (i : Fin 3) :
    boundaryParamOpen3 t i i = 1 :=
  unitDiagSymm3_diag _ _ _ i

/-- Entry `(0, 1)` of `boundaryParamOpen3 t`. -/
@[simp, grind =] theorem boundaryParamOpen3_apply_zero_one (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t 0 1 = 2 * t 0 * t 1 / ((1 - t 0) * (1 - t 1)) - 1 := by
  simp [boundaryParamOpen3_def]

/-- Entry `(1, 0)` of `boundaryParamOpen3 t`. -/
@[simp, grind =] theorem boundaryParamOpen3_apply_one_zero (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t 1 0 = 2 * t 0 * t 1 / ((1 - t 0) * (1 - t 1)) - 1 := by
  simp [boundaryParamOpen3_def]

/-- Entry `(0, 2)` of `boundaryParamOpen3 t`. -/
@[simp, grind =] theorem boundaryParamOpen3_apply_zero_two (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t 0 2 = 2 * t 0 * t 2 / ((1 - t 0) * (1 - t 2)) - 1 := by
  simp [boundaryParamOpen3_def]

/-- Entry `(2, 0)` of `boundaryParamOpen3 t`. -/
@[simp, grind =] theorem boundaryParamOpen3_apply_two_zero (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t 2 0 = 2 * t 0 * t 2 / ((1 - t 0) * (1 - t 2)) - 1 := by
  simp [boundaryParamOpen3_def]

/-- Entry `(1, 2)` of `boundaryParamOpen3 t`. -/
@[simp, grind =] theorem boundaryParamOpen3_apply_one_two (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t 1 2 = 2 * t 1 * t 2 / ((1 - t 1) * (1 - t 2)) - 1 := by
  simp [boundaryParamOpen3_def]

/-- Entry `(2, 1)` of `boundaryParamOpen3 t`. -/
@[simp, grind =] theorem boundaryParamOpen3_apply_two_one (t : Fin 3 → ℝ) :
    boundaryParamOpen3 t 2 1 = 2 * t 1 * t 2 / ((1 - t 1) * (1 - t 2)) - 1 := by
  simp [boundaryParamOpen3_def]

/-! ### Desingularized boundary, ray projection, and full 3 × 3 parametrization -/

/-- Change-of-coordinates map
$\psi(t) = \left(\frac{t_3(1-t_1 t_2)}{(1-t_1)(1-t_2)},
\frac{t_2(1-t_1 t_3)}{(1-t_1)(1-t_3)}, \frac{t_1(1-t_2 t_3)}{(1-t_2)(1-t_3)}\right)$. -/
noncomputable def coordChange3 (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
  | 0 => t 2 * (1 - t 0 * t 1) / ((1 - t 0) * (1 - t 1))
  | 1 => t 1 * (1 - t 0 * t 2) / ((1 - t 0) * (1 - t 2))
  | 2 => t 0 * (1 - t 1 * t 2) / ((1 - t 1) * (1 - t 2))

/-- Definitional formula for `coordChange3`. -/
theorem coordChange3_def (t : Fin 3 → ℝ) (i : Fin 3) :
    coordChange3 t i = match i with
    | 0 => t 2 * (1 - t 0 * t 1) / ((1 - t 0) * (1 - t 1))
    | 1 => t 1 * (1 - t 0 * t 2) / ((1 - t 0) * (1 - t 2))
    | 2 => t 0 * (1 - t 1 * t 2) / ((1 - t 1) * (1 - t 2)) := by rfl

/-- Component `0` of `coordChange3`. -/
@[simp, grind =] theorem coordChange3_zero (t : Fin 3 → ℝ) :
    coordChange3 t 0 = t 2 * (1 - t 0 * t 1) / ((1 - t 0) * (1 - t 1)) := by rfl

/-- Component `1` of `coordChange3`. -/
@[simp, grind =] theorem coordChange3_one (t : Fin 3 → ℝ) :
    coordChange3 t 1 = t 1 * (1 - t 0 * t 2) / ((1 - t 0) * (1 - t 2)) := by rfl

/-- Component `2` of `coordChange3`. -/
@[simp, grind =] theorem coordChange3_two (t : Fin 3 → ℝ) :
    coordChange3 t 2 = t 0 * (1 - t 1 * t 2) / ((1 - t 1) * (1 - t 2)) := by rfl

/-- Rational boundary weight functions $c_{12}(t), c_{13}(t), c_{23}(t)$ appearing in
$\Psi$ and $\Phi$:
$c_{ij}(t) = \frac{t_k^2(1+t_i)(1+t_j)}{(1-t_i t_k)(1-t_j t_k)}$. -/
noncomputable def coordWeight3 (t : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 1
  else match i, j with
  | 0, 1 | 1, 0 => t 2 ^ 2 * (1 + t 0) * (1 + t 1) / ((1 - t 0 * t 2) * (1 - t 1 * t 2))
  | 0, 2 | 2, 0 => t 1 ^ 2 * (1 + t 0) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 1 * t 2))
  | _, _ => t 0 ^ 2 * (1 + t 1) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 0 * t 2))

/-- Definitional formula for `coordWeight3`. -/
theorem coordWeight3_def (t : Fin 3 → ℝ) (i j : Fin 3) :
    coordWeight3 t i j =
      if i = j then 1
      else match i, j with
      | 0, 1 | 1, 0 => t 2 ^ 2 * (1 + t 0) * (1 + t 1) / ((1 - t 0 * t 2) * (1 - t 1 * t 2))
      | 0, 2 | 2, 0 => t 1 ^ 2 * (1 + t 0) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 1 * t 2))
      | _, _ => t 0 ^ 2 * (1 + t 1) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 0 * t 2)) := by rfl

/-- Diagonal value of `coordWeight3`. -/
@[simp] theorem coordWeight3_diag (t : Fin 3 → ℝ) (i : Fin 3) :
    coordWeight3 t i i = 1 := by
  rw [coordWeight3_def]
  simp

/-- Value of `coordWeight3 t 0 1`. -/
@[simp, grind =] theorem coordWeight3_zero_one (t : Fin 3 → ℝ) :
    coordWeight3 t 0 1 =
      t 2 ^ 2 * (1 + t 0) * (1 + t 1) / ((1 - t 0 * t 2) * (1 - t 1 * t 2)) := by rfl

/-- Value of `coordWeight3 t 1 0`. -/
@[simp, grind =] theorem coordWeight3_one_zero (t : Fin 3 → ℝ) :
    coordWeight3 t 1 0 =
      t 2 ^ 2 * (1 + t 0) * (1 + t 1) / ((1 - t 0 * t 2) * (1 - t 1 * t 2)) := by rfl

/-- Value of `coordWeight3 t 0 2`. -/
@[simp, grind =] theorem coordWeight3_zero_two (t : Fin 3 → ℝ) :
    coordWeight3 t 0 2 =
      t 1 ^ 2 * (1 + t 0) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 1 * t 2)) := by rfl

/-- Value of `coordWeight3 t 2 0`. -/
@[simp, grind =] theorem coordWeight3_two_zero (t : Fin 3 → ℝ) :
    coordWeight3 t 2 0 =
      t 1 ^ 2 * (1 + t 0) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 1 * t 2)) := by rfl

/-- Value of `coordWeight3 t 1 2`. -/
@[simp, grind =] theorem coordWeight3_one_two (t : Fin 3 → ℝ) :
    coordWeight3 t 1 2 =
      t 0 ^ 2 * (1 + t 1) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 0 * t 2)) := by rfl

/-- Value of `coordWeight3 t 2 1`. -/
@[simp, grind =] theorem coordWeight3_two_one (t : Fin 3 → ℝ) :
    coordWeight3 t 2 1 =
      t 0 ^ 2 * (1 + t 1) * (1 + t 2) / ((1 - t 0 * t 1) * (1 - t 0 * t 2)) := by rfl

/-- Symmetry of `coordWeight3`. -/
theorem coordWeight3_symm (t : Fin 3 → ℝ) (i j : Fin 3) :
    coordWeight3 t i j = coordWeight3 t j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The desingularized curved-boundary parametrization $\Psi : \Delta_3 \to
\{A \in \partial\widehat{\mathcal{CF}}_3 : a_{12}+a_{13}+a_{23} \le -1\}$ with off-diagonal
entries $2 c_{ij}(t) - 1$. -/
noncomputable def boundaryParam3 (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  unitDiagSymm3
    (2 * coordWeight3 t 0 1 - 1)
    (2 * coordWeight3 t 0 2 - 1)
    (2 * coordWeight3 t 1 2 - 1)

/-- Definitional formula for `boundaryParam3`. -/
theorem boundaryParam3_def (t : Fin 3 → ℝ) :
    boundaryParam3 t =
      unitDiagSymm3
        (2 * coordWeight3 t 0 1 - 1)
        (2 * coordWeight3 t 0 2 - 1)
        (2 * coordWeight3 t 1 2 - 1) := by rfl

/-- Symmetry of `boundaryParam3 t`. -/
@[simp] theorem isSymm_boundaryParam3 (t : Fin 3 → ℝ) : (boundaryParam3 t).IsSymm :=
  isSymm_unitDiagSymm3 _ _ _

/-- Diagonal entries of `boundaryParam3 t` equal `1`. -/
@[simp] theorem boundaryParam3_diag (t : Fin 3 → ℝ) (i : Fin 3) :
    boundaryParam3 t i i = 1 :=
  unitDiagSymm3_diag _ _ _ i

/-- Entry `(0, 1)` of `boundaryParam3 t`. -/
@[simp, grind =] theorem boundaryParam3_apply_zero_one (t : Fin 3 → ℝ) :
    boundaryParam3 t 0 1 = 2 * coordWeight3 t 0 1 - 1 := by simp [boundaryParam3_def]

/-- Entry `(1, 0)` of `boundaryParam3 t`. -/
@[simp, grind =] theorem boundaryParam3_apply_one_zero (t : Fin 3 → ℝ) :
    boundaryParam3 t 1 0 = 2 * coordWeight3 t 0 1 - 1 := by simp [boundaryParam3_def]

/-- Entry `(0, 2)` of `boundaryParam3 t`. -/
@[simp, grind =] theorem boundaryParam3_apply_zero_two (t : Fin 3 → ℝ) :
    boundaryParam3 t 0 2 = 2 * coordWeight3 t 0 2 - 1 := by simp [boundaryParam3_def]

/-- Entry `(2, 0)` of `boundaryParam3 t`. -/
@[simp, grind =] theorem boundaryParam3_apply_two_zero (t : Fin 3 → ℝ) :
    boundaryParam3 t 2 0 = 2 * coordWeight3 t 0 2 - 1 := by simp [boundaryParam3_def]

/-- Entry `(1, 2)` of `boundaryParam3 t`. -/
@[simp, grind =] theorem boundaryParam3_apply_one_two (t : Fin 3 → ℝ) :
    boundaryParam3 t 1 2 = 2 * coordWeight3 t 1 2 - 1 := by simp [boundaryParam3_def]

/-- Entry `(2, 1)` of `boundaryParam3 t`. -/
@[simp, grind =] theorem boundaryParam3_apply_two_one (t : Fin 3 → ℝ) :
    boundaryParam3 t 2 1 = 2 * coordWeight3 t 1 2 - 1 := by simp [boundaryParam3_def]

/-- Ray projection $\phi(\lambda, A) = A + \lambda (A - A_{-1})$ from $(-1, -1, -1)$ onto
$\widehat{\mathcal{CF}}_3$. -/
def projectOut3 (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  unitDiagSymm3
    ((1 + lam) * A 0 1 + lam)
    ((1 + lam) * A 0 2 + lam)
    ((1 + lam) * A 1 2 + lam)

/-- Definitional formula for `projectOut3`. -/
theorem projectOut3_def (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A =
      unitDiagSymm3
        ((1 + lam) * A 0 1 + lam)
        ((1 + lam) * A 0 2 + lam)
        ((1 + lam) * A 1 2 + lam) := by rfl

/-- Symmetry of `projectOut3 lam A`. -/
@[simp] theorem isSymm_projectOut3 (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (projectOut3 lam A).IsSymm :=
  isSymm_unitDiagSymm3 _ _ _

/-- Diagonal entries of `projectOut3 lam A` equal `1`. -/
@[simp] theorem projectOut3_diag (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    projectOut3 lam A i i = 1 :=
  unitDiagSymm3_diag _ _ _ i

/-- Entry `(0, 1)` of `projectOut3 lam A`. -/
@[simp, grind =] theorem projectOut3_apply_zero_one (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A 0 1 = (1 + lam) * A 0 1 + lam := by simp [projectOut3_def]

/-- Entry `(1, 0)` of `projectOut3 lam A`. -/
@[simp, grind =] theorem projectOut3_apply_one_zero (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A 1 0 = (1 + lam) * A 0 1 + lam := by simp [projectOut3_def]

/-- Entry `(0, 2)` of `projectOut3 lam A`. -/
@[simp, grind =] theorem projectOut3_apply_zero_two (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A 0 2 = (1 + lam) * A 0 2 + lam := by simp [projectOut3_def]

/-- Entry `(2, 0)` of `projectOut3 lam A`. -/
@[simp, grind =] theorem projectOut3_apply_two_zero (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A 2 0 = (1 + lam) * A 0 2 + lam := by simp [projectOut3_def]

/-- Entry `(1, 2)` of `projectOut3 lam A`. -/
@[simp, grind =] theorem projectOut3_apply_one_two (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A 1 2 = (1 + lam) * A 1 2 + lam := by simp [projectOut3_def]

/-- Entry `(2, 1)` of `projectOut3 lam A`. -/
@[simp, grind =] theorem projectOut3_apply_two_one (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    projectOut3 lam A 2 1 = (1 + lam) * A 1 2 + lam := by simp [projectOut3_def]

/-- Matrix form $\phi(\lambda, A) = A + \lambda (A - \mathrm{unitDiagSymm3}(-1, -1, -1))$ on
unit-diagonal symmetric matrices. -/
theorem projectOut3_eq_add_smul {lam : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hdiag : ∀ i, A i i = 1) :
    projectOut3 lam A = A + lam • (A - unitDiagSymm3 (-1) (-1) (-1)) := by
  have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) := eq_unitDiagSymm3 hA hdiag
  conv_rhs => rw [hAq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitDiagSymm3_def] <;> ring

/-- Full parametrization $\Phi : \mathbb{R}_{\ge 0}^4 \times \Delta_3 \to \mathcal{CF}_3$ taking
diagonal parameters `s : Fin 3 → ℝ`, ray parameter `lam : ℝ`, and simplex weights `t : Fin 3 → ℝ`
to the symmetric matrix with diagonal `s i ^ 2` and off-diagonal entries
`(2 * s i * s j + lam) * coordWeight3 t i j - s i * s j`. -/
noncomputable def param3 (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  symmMatrix3 (s 0 ^ 2) (s 1 ^ 2) (s 2 ^ 2)
    ((2 * s 0 * s 1 + lam) * coordWeight3 t 0 1 - s 0 * s 1)
    ((2 * s 0 * s 2 + lam) * coordWeight3 t 0 2 - s 0 * s 2)
    ((2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2)

/-- Definitional formula for `param3`. -/
theorem param3_def (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t =
      symmMatrix3 (s 0 ^ 2) (s 1 ^ 2) (s 2 ^ 2)
        ((2 * s 0 * s 1 + lam) * coordWeight3 t 0 1 - s 0 * s 1)
        ((2 * s 0 * s 2 + lam) * coordWeight3 t 0 2 - s 0 * s 2)
        ((2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2) := by rfl

/-- Symmetry of `param3 s lam t`. -/
@[simp] theorem isSymm_param3 (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    (param3 s lam t).IsSymm :=
  isSymm_symmMatrix3 _ _ _ _ _ _

/-- Entry `(0, 0)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_zero_zero (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 0 0 = s 0 ^ 2 := by simp [param3_def]

/-- Entry `(1, 1)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_one_one (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 1 1 = s 1 ^ 2 := by simp [param3_def]

/-- Entry `(2, 2)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_two_two (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 2 2 = s 2 ^ 2 := by simp [param3_def]

/-- Entry `(0, 1)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_zero_one (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 0 1 = (2 * s 0 * s 1 + lam) * coordWeight3 t 0 1 - s 0 * s 1 := by
  simp [param3_def]

/-- Entry `(1, 0)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_one_zero (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 1 0 = (2 * s 0 * s 1 + lam) * coordWeight3 t 0 1 - s 0 * s 1 := by
  simp [param3_def]

/-- Entry `(0, 2)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_zero_two (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 0 2 = (2 * s 0 * s 2 + lam) * coordWeight3 t 0 2 - s 0 * s 2 := by
  simp [param3_def]

/-- Entry `(2, 0)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_two_zero (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 2 0 = (2 * s 0 * s 2 + lam) * coordWeight3 t 0 2 - s 0 * s 2 := by
  simp [param3_def]

/-- Entry `(1, 2)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_one_two (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 1 2 = (2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2 := by
  simp [param3_def]

/-- Entry `(2, 1)` of `param3 s lam t`. -/
@[simp, grind =] theorem param3_apply_two_one (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t 2 1 = (2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2 := by
  simp [param3_def]

/-- Diagonal entries of `param3 s lam t`. -/
theorem param3_diag (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) :
    param3 s lam t i i = s i ^ 2 := by
  fin_cases i <;> simp

/-- Domain $\mathbb{R}_{\ge 0}^3 \times \mathbb{R}_{\ge 0} \times \Delta_3$ of `param3`. -/
def paramDomain3 : Set ((Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ stdSimplex3}

/-- Definitional formula for `paramDomain3`. -/
theorem paramDomain3_def :
    paramDomain3 =
      {p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) |
        (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ stdSimplex3} := by rfl

/-- Membership characterization for `paramDomain3`. -/
@[simp, grind =] theorem mem_paramDomain3_iff {p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ)} :
    p ∈ paramDomain3 ↔ (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ stdSimplex3 := Iff.rfl

end Papers.arxiv_2401_06023
