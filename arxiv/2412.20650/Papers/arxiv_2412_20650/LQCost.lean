module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.MeanFieldBSDE

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Mean-Field Backward LQ Cost Functional, Optimal Control, and Assumption A3

This module formalizes the mean-field backward LQ cost functional `\label{cost functional}`
(`lines 229–242`), Problem (BLQ) and its value function `\label{inf}` (`lines 262–267`), the
exact quadratic variational expansion (`lines 296–340`), Assumption `A3` (`lines 370–371`), and the
single-population uniform convexity predicate for Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Running quadratic & bilinear forms**:
  `Papers.arxiv_2412_20650.runningBilinForm`,
  `Papers.arxiv_2412_20650.runningQuadForm`.
- **Cost functional & variation (`\label{cost functional}`, `lines 229–242, 304–338`)**:
  `Papers.arxiv_2412_20650.quadraticCostBilinOfTriple`,
  `Papers.arxiv_2412_20650.costLinearOfTriple`,
  `Papers.arxiv_2412_20650.costFirstVariation`,
  `Papers.arxiv_2412_20650.quadraticCostOfTriple`,
  `Papers.arxiv_2412_20650.quadraticCostOfTriple_congr`,
  `Papers.arxiv_2412_20650.quadraticCostOfTriple_congr_on_Icc`,
  `Papers.arxiv_2412_20650.quadraticCostOfTriple_add_smul`,
  `Papers.arxiv_2412_20650.costFunctional`,
  `Papers.arxiv_2412_20650.homogCostFunctional`,
  `Papers.arxiv_2412_20650.costFunctional_add_smul`.
- **Problem (BLQ) & Assumption A3 (`\label{inf}`, `lines 262–272, 370–371`)**:
  `Papers.arxiv_2412_20650.IsOptimalControl`,
  `Papers.arxiv_2412_20650.valueFunction`,
  `Papers.arxiv_2412_20650.valueFunction_eq_of_isOptimalControl`,
  `Papers.arxiv_2412_20650.IsAssumptionA3`,
  `Papers.arxiv_2412_20650.IsSinglePopUniformConvex`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 2 (`\label{cost functional}`, `lines 229–267`): cost functional,
    homogeneous cost functional $J_0$, and optimal control formulation.
  - Section 2 (`lines 294–341`): variational expansion of $J(\zeta; u^* + \varepsilon u) -
    J(\zeta; u^*)$ and first-order optimality conditions.
  - Section 3 (`lines 370–371`): Assumption `A3` (uniform convexity of $J_0(0; \cdot)$).

## Formalization Notes

- In `main.tex` (`lines 307, 337`), the proof of Theorem 2.1 writes `\frac{\varepsilon^2}{2}
  J_0(0; u)` for the quadratic
  term in $J(\zeta; u^* + \varepsilon u) - J(\zeta; u^*)$. Since $J_0$ itself already carries the
  leading factor $\frac{1}{2}$ from `\eqref{cost functional}` (`line 231`, confirmed by
  `line 449`), the exact quadratic term is $\varepsilon^2 J_0(0; u)$ (formalized in
  `costFunctional_add_smul`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace

section LQCost

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Running Block Bilinear & Quadratic Forms -/

/-- Block bilinear form associated with the running cost weighting matrix
$\begin{pmatrix} Q & S_1 & S_2 \\ S_1^\top & R_{11} & R_{12} \\ S_2^\top & R_{12}^\top & R_{22}
\end{pmatrix}$ (`\label{cost functional}`, `lines 233–240`). -/
def runningBilinForm (Q S1 : Matrix (Fin n) (Fin n) ℝ) (S2 : Matrix (Fin n) (Fin m) ℝ)
    (R11 : Matrix (Fin n) (Fin n) ℝ) (R12 : Matrix (Fin n) (Fin m) ℝ)
    (R22 : Matrix (Fin m) (Fin m) ℝ) (y₁ z₁ : EuclideanSpace ℝ (Fin n))
    (u₁ : EuclideanSpace ℝ (Fin m)) (y₂ z₂ : EuclideanSpace ℝ (Fin n))
    (u₂ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ + ⟪matVecMul S2 u₁, y₂⟫_ℝ +
    ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ + ⟪matVecMul R12 u₁, z₂⟫_ℝ +
    ⟪y₁, matVecMul S2 u₂⟫_ℝ + ⟪z₁, matVecMul R12 u₂⟫_ℝ + ⟪matVecMul R22 u₁, u₂⟫_ℝ

/-- Definitional expansion of `runningBilinForm`. -/
theorem runningBilinForm_def (Q S1 : Matrix (Fin n) (Fin n) ℝ) (S2 : Matrix (Fin n) (Fin m) ℝ)
    (R11 : Matrix (Fin n) (Fin n) ℝ) (R12 : Matrix (Fin n) (Fin m) ℝ)
    (R22 : Matrix (Fin m) (Fin m) ℝ) (y₁ z₁ : EuclideanSpace ℝ (Fin n))
    (u₁ : EuclideanSpace ℝ (Fin m)) (y₂ z₂ : EuclideanSpace ℝ (Fin n))
    (u₂ : EuclideanSpace ℝ (Fin m)) :
    runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂ =
      ⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ + ⟪matVecMul S2 u₁, y₂⟫_ℝ +
        ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ + ⟪matVecMul R12 u₁, z₂⟫_ℝ +
        ⟪y₁, matVecMul S2 u₂⟫_ℝ + ⟪z₁, matVecMul R12 u₂⟫_ℝ + ⟪matVecMul R22 u₁, u₂⟫_ℝ := by rfl

/-- Left additivity of `runningBilinForm`. -/
theorem runningBilinForm_add_left (Q S1 : Matrix (Fin n) (Fin n) ℝ) (S2 : Matrix (Fin n) (Fin m) ℝ)
    (R11 : Matrix (Fin n) (Fin n) ℝ) (R12 : Matrix (Fin n) (Fin m) ℝ)
    (R22 : Matrix (Fin m) (Fin m) ℝ) (y₁ z₁ : EuclideanSpace ℝ (Fin n))
    (u₁ : EuclideanSpace ℝ (Fin m)) (y₂ z₂ : EuclideanSpace ℝ (Fin n))
    (u₂ : EuclideanSpace ℝ (Fin m)) (y₃ z₃ : EuclideanSpace ℝ (Fin n))
    (u₃ : EuclideanSpace ℝ (Fin m)) :
    runningBilinForm Q S1 S2 R11 R12 R22 (y₁ + y₂) (z₁ + z₂) (u₁ + u₂) y₃ z₃ u₃ =
      runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₃ z₃ u₃ +
        runningBilinForm Q S1 S2 R11 R12 R22 y₂ z₂ u₂ y₃ z₃ u₃ := by
  simp only [runningBilinForm_def, matVecMul_add, inner_add_left]; ring

/-- Right additivity of `runningBilinForm`. -/
theorem runningBilinForm_add_right (Q S1 : Matrix (Fin n) (Fin n) ℝ)
    (S2 : Matrix (Fin n) (Fin m) ℝ) (R11 : Matrix (Fin n) (Fin n) ℝ)
    (R12 : Matrix (Fin n) (Fin m) ℝ) (R22 : Matrix (Fin m) (Fin m) ℝ)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m))
    (y₃ z₃ : EuclideanSpace ℝ (Fin n)) (u₃ : EuclideanSpace ℝ (Fin m)) :
    runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ (y₂ + y₃) (z₂ + z₃) (u₂ + u₃) =
      runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂ +
        runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₃ z₃ u₃ := by
  simp only [runningBilinForm_def, matVecMul_add, inner_add_right]; ring

/-- Left homogeneity of `runningBilinForm`. -/
theorem runningBilinForm_smul_left (Q S1 : Matrix (Fin n) (Fin n) ℝ)
    (S2 : Matrix (Fin n) (Fin m) ℝ) (R11 : Matrix (Fin n) (Fin n) ℝ)
    (R12 : Matrix (Fin n) (Fin m) ℝ) (R22 : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    runningBilinForm Q S1 S2 R11 R12 R22 (r • y₁) (r • z₁) (r • u₁) y₂ z₂ u₂ =
      r * runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂ := by
  simp only [runningBilinForm_def, matVecMul_smul, real_inner_smul_left]; ring

/-- Right homogeneity of `runningBilinForm`. -/
theorem runningBilinForm_smul_right (Q S1 : Matrix (Fin n) (Fin n) ℝ)
    (S2 : Matrix (Fin n) (Fin m) ℝ) (R11 : Matrix (Fin n) (Fin n) ℝ)
    (R12 : Matrix (Fin n) (Fin m) ℝ) (R22 : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ (r • y₂) (r • z₂) (r • u₂) =
      r * runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂ := by
  simp only [runningBilinForm_def, matVecMul_smul, real_inner_smul_right]; ring

/-- Symmetry of `runningBilinForm` when `Q`, `R11`, and `R22` are symmetric. -/
theorem runningBilinForm_symm {Q S1 : Matrix (Fin n) (Fin n) ℝ} (S2 : Matrix (Fin n) (Fin m) ℝ)
    {R11 : Matrix (Fin n) (Fin n) ℝ} (R12 : Matrix (Fin n) (Fin m) ℝ)
    {R22 : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR11 : R11.IsSymm) (hR22 : R22.IsSymm)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂ =
      runningBilinForm Q S1 S2 R11 R12 R22 y₂ z₂ u₂ y₁ z₁ u₁ := by
  rw [runningBilinForm_def, runningBilinForm_def,
    inner_matVecMul_symm hQ y₁ y₂, real_inner_comm y₁ (matVecMul Q y₂),
    inner_matVecMul_symm hR11 z₁ z₂, real_inner_comm z₁ (matVecMul R11 z₂),
    inner_matVecMul_symm hR22 u₁ u₂, real_inner_comm u₁ (matVecMul R22 u₂),
    real_inner_comm (matVecMul S1 z₁) y₂, real_inner_comm (matVecMul S2 u₁) y₂,
    real_inner_comm (matVecMul R12 u₁) z₂, real_inner_comm y₁ (matVecMul S1 z₂),
    real_inner_comm y₁ (matVecMul S2 u₂), real_inner_comm z₁ (matVecMul R12 u₂)]
  ring

/-- Running quadratic form $\langle Q y, y \rangle + 2 \langle S_1 z, y \rangle +
2 \langle S_2 u, y \rangle + \langle R_{11} z, z \rangle + 2 \langle R_{12} u, z \rangle +
\langle R_{22} u, u \rangle$ (`\label{cost functional}`, `lines 233–240`). -/
def runningQuadForm (Q S1 : Matrix (Fin n) (Fin n) ℝ) (S2 : Matrix (Fin n) (Fin m) ℝ)
    (R11 : Matrix (Fin n) (Fin n) ℝ) (R12 : Matrix (Fin n) (Fin m) ℝ)
    (R22 : Matrix (Fin m) (Fin m) ℝ) (y z : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪matVecMul Q y, y⟫_ℝ + 2 * ⟪matVecMul S1 z, y⟫_ℝ + 2 * ⟪matVecMul S2 u, y⟫_ℝ +
    ⟪matVecMul R11 z, z⟫_ℝ + 2 * ⟪matVecMul R12 u, z⟫_ℝ + ⟪matVecMul R22 u, u⟫_ℝ

/-- Definitional expansion of `runningQuadForm`. -/
theorem runningQuadForm_def (Q S1 : Matrix (Fin n) (Fin n) ℝ) (S2 : Matrix (Fin n) (Fin m) ℝ)
    (R11 : Matrix (Fin n) (Fin n) ℝ) (R12 : Matrix (Fin n) (Fin m) ℝ)
    (R22 : Matrix (Fin m) (Fin m) ℝ) (y z : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    runningQuadForm Q S1 S2 R11 R12 R22 y z u =
      ⟪matVecMul Q y, y⟫_ℝ + 2 * ⟪matVecMul S1 z, y⟫_ℝ + 2 * ⟪matVecMul S2 u, y⟫_ℝ +
        ⟪matVecMul R11 z, z⟫_ℝ + 2 * ⟪matVecMul R12 u, z⟫_ℝ + ⟪matVecMul R22 u, u⟫_ℝ := by rfl

/-- `runningQuadForm` is the diagonal of `runningBilinForm`. -/
theorem runningQuadForm_eq_runningBilinForm (Q S1 : Matrix (Fin n) (Fin n) ℝ)
    (S2 : Matrix (Fin n) (Fin m) ℝ) (R11 : Matrix (Fin n) (Fin n) ℝ)
    (R12 : Matrix (Fin n) (Fin m) ℝ) (R22 : Matrix (Fin m) (Fin m) ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    runningQuadForm Q S1 S2 R11 R12 R22 y z u =
      runningBilinForm Q S1 S2 R11 R12 R22 y z u y z u := by
  simp only [runningQuadForm_def, runningBilinForm_def, real_inner_comm y (matVecMul S1 z),
    real_inner_comm y (matVecMul S2 u), real_inner_comm z (matVecMul R12 u)]; ring

/-- Quadratic Taylor expansion of `runningQuadForm` along `(y₁ + ε • y₂, z₁ + ε • z₂, u₁ + ε • u₂)`.
-/
theorem runningQuadForm_add_smul {Q S1 : Matrix (Fin n) (Fin n) ℝ} (S2 : Matrix (Fin n) (Fin m) ℝ)
    {R11 : Matrix (Fin n) (Fin n) ℝ} (R12 : Matrix (Fin n) (Fin m) ℝ)
    {R22 : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR11 : R11.IsSymm) (hR22 : R22.IsSymm)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    runningQuadForm Q S1 S2 R11 R12 R22 (y₁ + ε • y₂) (z₁ + ε • z₂) (u₁ + ε • u₂) =
      runningQuadForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ +
        2 * ε * runningBilinForm Q S1 S2 R11 R12 R22 y₂ z₂ u₂ y₁ z₁ u₁ +
        ε ^ 2 * runningQuadForm Q S1 S2 R11 R12 R22 y₂ z₂ u₂ := by
  simp only [runningQuadForm_eq_runningBilinForm, runningBilinForm_add_left,
    runningBilinForm_add_right, runningBilinForm_smul_left, runningBilinForm_smul_right,
    runningBilinForm_symm S2 R12 hQ hR11 hR22 y₁ z₁ u₁ y₂ z₂ u₂]
  ring

/-! ### 2. Quadratic Cost Functional & Variational Expansion -/

/-- Symmetric bilinear part of `2 * quadraticCostOfTriple` on two admissible triples
`(Y₁, Z₁, u₁)` and `(Y₂, Z₂, u₂)`. -/
def quadraticCostBilinOfTriple (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (Y₁ Z₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ω, ⟪matVecMul w.G (Y₁ 0 ω), Y₂ 0 ω⟫_ℝ ∂P +
    ⟪matVecMul w.GHat (expectedProcess P Y₁ 0), expectedProcess P Y₂ 0⟫_ℝ +
    ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
      (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y₁ p.1 p.2) (Z₁ p.1 p.2) (u₁ p.1 p.2)
      (Y₂ p.1 p.2) (Z₂ p.1 p.2) (u₂ p.1 p.2) ∂((timeMeasure T).prod P) +
    ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
      (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y₁ t)
      (expectedProcess P Z₁ t) (expectedProcess P u₁ t) (expectedProcess P Y₂ t)
      (expectedProcess P Z₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T)

/-- Definitional expansion of `quadraticCostBilinOfTriple`. -/
theorem quadraticCostBilinOfTriple_def (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (Y₁ Z₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    quadraticCostBilinOfTriple P T w Y₁ Z₁ u₁ Y₂ Z₂ u₂ =
      ∫ ω, ⟪matVecMul w.G (Y₁ 0 ω), Y₂ 0 ω⟫_ℝ ∂P +
        ⟪matVecMul w.GHat (expectedProcess P Y₁ 0), expectedProcess P Y₂ 0⟫_ℝ +
        ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y₁ p.1 p.2) (Z₁ p.1 p.2) (u₁ p.1 p.2)
          (Y₂ p.1 p.2) (Z₂ p.1 p.2) (u₂ p.1 p.2) ∂((timeMeasure T).prod P) +
        ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y₁ t)
          (expectedProcess P Z₁ t) (expectedProcess P u₁ t) (expectedProcess P Y₂ t)
          (expectedProcess P Z₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T) := by rfl

/-- Linear nonhomogeneous part of `quadraticCostOfTriple` (`g, q, ρ₁, ρ₂` terms). -/
def costLinearOfTriple (P : Measure Ω) (T : ℝ≥0) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P +
    ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P)

/-- Definitional expansion of `costLinearOfTriple`. -/
theorem costLinearOfTriple_def (P : Measure Ω) (T : ℝ≥0) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    costLinearOfTriple P T nh Y Z u =
      ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P +
        ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by rfl

/-- First variation of `quadraticCostOfTriple` at `(Y, Z, u)` in direction `(δY, δZ, δu)`
(`lines 307–335` of `main.tex`). -/
def costFirstVariation (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (δu : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  quadraticCostBilinOfTriple P T w δY δZ δu Y Z u + costLinearOfTriple P T nh δY δZ δu

/-- Definitional expansion of `costFirstVariation`. -/
theorem costFirstVariation_def (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (δu : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    costFirstVariation P T w nh δY δZ δu Y Z u =
      quadraticCostBilinOfTriple P T w δY δZ δu Y Z u + costLinearOfTriple P T nh δY δZ δu := by
  rfl

/-- Quadratic cost functional `\label{cost functional}` (`lines 229–242` of `main.tex`) evaluated on
an arbitrary triple `(Y, Z, u)`. -/
def quadraticCostOfTriple (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (∫ ω, ⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ ∂P +
    ⟪matVecMul w.GHat (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ +
    2 * ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P +
    2 * ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) +
    ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
      (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
      ∂((timeMeasure T).prod P) +
    ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
      (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y t)
      (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T))

/-- Definitional expansion of `quadraticCostOfTriple`. -/
theorem quadraticCostOfTriple_def (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    quadraticCostOfTriple P T w nh Y Z u =
      (1 / 2 : ℝ) * (∫ ω, ⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ ∂P +
        ⟪matVecMul w.GHat (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ +
        2 * ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P +
        2 * ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) +
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
          ∂((timeMeasure T).prod P) +
        ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y t)
          (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T)) := by rfl

/-- `quadraticCostOfTriple` decomposed into `quadraticCostBilinOfTriple` and
`costLinearOfTriple`. -/
theorem quadraticCostOfTriple_eq_half_bilin_add_linear (P : Measure Ω) (T : ℝ≥0)
    (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    quadraticCostOfTriple P T w nh Y Z u =
      (1 / 2 : ℝ) * (quadraticCostBilinOfTriple P T w Y Z u Y Z u +
        2 * costLinearOfTriple P T nh Y Z u) := by
  simp only [quadraticCostOfTriple_def, quadraticCostBilinOfTriple, costLinearOfTriple,
    runningQuadForm_eq_runningBilinForm]; ring

/-- Under zero nonhomogeneous terms `nh = 0`, `costLinearOfTriple` vanishes. -/
@[simp] theorem costLinearOfTriple_zero (P : Measure Ω) (T : ℝ≥0)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    costLinearOfTriple P T (0 : NonhomogTerms Ω n m) Y Z u = 0 := by
  simp [costLinearOfTriple]

/-- Congruence of `quadraticCostOfTriple` under `P`-a.e. equality at `t = 0` and
`(timeMeasure T).prod P`-a.e. equality on `[0, T] × Ω`. -/
theorem quadraticCostOfTriple_congr [SFinite P] {T : ℝ≥0} {w : MeanFieldWeights n m}
    {nh : NonhomogTerms Ω n m} {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (h0 : Y₁ 0 =ᵐ[P] Y₂ 0)
    (hY : Function.uncurry Y₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Y₂)
    (hZ : Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂)
    (hu : Function.uncurry u₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry u₂) :
    quadraticCostOfTriple P T w nh Y₁ Z₁ u₁ = quadraticCostOfTriple P T w nh Y₂ Z₂ u₂ := by
  have hG : ∫ ω, ⟪matVecMul w.G (Y₁ 0 ω), Y₁ 0 ω⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul w.G (Y₂ 0 ω), Y₂ 0 ω⟫_ℝ ∂P :=
    integral_congr_ae (h0.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hE0 : expectedProcess P Y₁ 0 = expectedProcess P Y₂ 0 := by
    simp only [expectedProcess_apply]; exact integral_congr_ae h0
  have hg : ∫ ω, ⟪nh.g ω, Y₁ 0 ω⟫_ℝ ∂P = ∫ ω, ⟪nh.g ω, Y₂ 0 ω⟫_ℝ ∂P :=
    integral_congr_ae (h0.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hlin : ∫ p, (⟪nh.q p.1 p.2, Y₁ p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z₁ p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, u₁ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      ∫ p, (⟪nh.q p.1 p.2, Y₂ p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z₂ p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, u₂ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
    refine integral_congr_ae ?_
    filter_upwards [hY, hZ, hu] with p hpY hpZ hpu
    dsimp only [Function.uncurry] at hpY hpZ hpu; rw [hpY, hpZ, hpu]
  have hquad : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y₁ p.1 p.2) (Z₁ p.1 p.2)
        (u₁ p.1 p.2) ∂((timeMeasure T).prod P) =
      ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
        (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y₂ p.1 p.2) (Z₂ p.1 p.2) (u₂ p.1 p.2)
        ∂((timeMeasure T).prod P) := by
    refine integral_congr_ae ?_
    filter_upwards [hY, hZ, hu] with p hpY hpZ hpu
    dsimp only [Function.uncurry] at hpY hpZ hpu; rw [hpY, hpZ, hpu]
  have hhat : ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y₁ t)
        (expectedProcess P Z₁ t) (expectedProcess P u₁ t) ∂(timeMeasure T) =
      ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y₂ t)
        (expectedProcess P Z₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [expectedProcess_congr_ae_prod hY,
      expectedProcess_congr_ae_prod hZ, expectedProcess_congr_ae_prod hu] with t htY htZ htu
    rw [htY, htZ, htu]
  simp only [quadraticCostOfTriple_def, hG, hE0, hg, hlin, hquad, hhat]

/-- Congruence of `quadraticCostOfTriple` under pathwise indistinguishability of `Y` on `[0, T]`
and product-measure a.e. equality of `(Z, u)`. -/
theorem quadraticCostOfTriple_congr_on_Icc [SFinite P] {T : ℝ≥0} {w : MeanFieldWeights n m}
    {nh : NonhomogTerms Ω n m} {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y₁ t ω = Y₂ t ω)
    (hZ : Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂)
    (hu : Function.uncurry u₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry u₂) :
    quadraticCostOfTriple P T w nh Y₁ Z₁ u₁ = quadraticCostOfTriple P T w nh Y₂ Z₂ u₂ :=
  quadraticCostOfTriple_congr (hY.mono fun _ hω ↦ hω 0 ⟨le_rfl, zero_le⟩)
    (ae_prod_eq_of_ae_eq_on_Icc hY) hZ hu

private lemma integrable_runningBilinForm_prod {T : ℝ≥0}
    {Q S1 : ℝ → Matrix (Fin n) (Fin n) ℝ} {S2 : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R11 : ℝ → Matrix (Fin n) (Fin n) ℝ} {R12 : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R22 : ℝ → Matrix (Fin m) (Fin m) ℝ} (hQ : MemDetLinfty T Q) (hS1 : MemDetLinfty T S1)
    (hS2 : MemDetLinfty T S2) (hR11 : MemDetLinfty T R11) (hR12 : MemDetLinfty T R12)
    (hR22 : MemDetLinfty T R22) {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY₁ : MemProgressiveL2 ℱ P T Y₁)
    (hZ₁ : MemProgressiveL2 ℱ P T Z₁) (hu₁ : MemProgressiveL2 ℱ P T u₁)
    (hY₂ : MemProgressiveL2 ℱ P T Y₂) (hZ₂ : MemProgressiveL2 ℱ P T Z₂)
    (hu₂ : MemProgressiveL2 ℱ P T u₂) :
    Integrable (fun p : ℝ≥0 × Ω ↦ runningBilinForm (Q (p.1 : ℝ)) (S1 (p.1 : ℝ)) (S2 (p.1 : ℝ))
      (R11 (p.1 : ℝ)) (R12 (p.1 : ℝ)) (R22 (p.1 : ℝ)) (Y₁ p.1 p.2) (Z₁ p.1 p.2) (u₁ p.1 p.2)
      (Y₂ p.1 p.2) (Z₂ p.1 p.2) (u₂ p.1 p.2)) ((timeMeasure T).prod P) := by
  exact (((((((((hY₁.matVecMul hQ).2.integrable_inner hY₂.2).add
    ((hZ₁.matVecMul hS1).2.integrable_inner hY₂.2)).add
    ((hu₁.matVecMul hS2).2.integrable_inner hY₂.2)).add
    (hY₁.2.integrable_inner (hZ₂.matVecMul hS1).2)).add
    ((hZ₁.matVecMul hR11).2.integrable_inner hZ₂.2)).add
    ((hu₁.matVecMul hR12).2.integrable_inner hZ₂.2)).add
    (hY₁.2.integrable_inner (hu₂.matVecMul hS2).2)).add
    (hZ₁.2.integrable_inner (hu₂.matVecMul hR12).2)).add
    ((hu₁.matVecMul hR22).2.integrable_inner hu₂.2)

private lemma integrable_timeMeasure_of_prod_fst [IsProbabilityMeasure P] {T : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hf : Integrable (fun p : ℝ≥0 × Ω ↦ f p.1) ((timeMeasure T).prod P)) :
    Integrable f (timeMeasure T) ∧
      ∫ p, f p.1 ∂((timeMeasure T).prod P) = ∫ t, f t ∂(timeMeasure T) := by
  have hint := hf.integral_prod_left
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hf]; simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integrable_runningBilinForm_hat_time [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY₁ : MemProgressiveL2 ℱ P T Y₁)
    (hZ₁ : MemProgressiveL2 ℱ P T Z₁) (hu₁ : MemProgressiveL2 ℱ P T u₁)
    (hY₂ : MemProgressiveL2 ℱ P T Y₂) (hZ₂ : MemProgressiveL2 ℱ P T Z₂)
    (hu₂ : MemProgressiveL2 ℱ P T u₂) :
    Integrable (fun t : ℝ≥0 ↦ runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ))
      (w.S2Hat (t : ℝ)) (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
      (expectedProcess P Y₁ t) (expectedProcess P Z₁ t) (expectedProcess P u₁ t)
      (expectedProcess P Y₂ t) (expectedProcess P Z₂ t) (expectedProcess P u₂ t))
      (timeMeasure T) :=
  (integrable_timeMeasure_of_prod_fst (integrable_runningBilinForm_prod hw.memDetLinfty_QHat
    hw.memDetLinfty_S1Hat hw.memDetLinfty_S2Hat hw.memDetLinfty_R11Hat hw.memDetLinfty_R12Hat
    hw.memDetLinfty_R22Hat hY₁.expectedProcess hZ₁.expectedProcess hu₁.expectedProcess
    hY₂.expectedProcess hZ₂.expectedProcess hu₂.expectedProcess)).1

private lemma integrable_runningQuadForm_prod {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
      (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
      (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)) ((timeMeasure T).prod P) :=
  (integrable_runningBilinForm_prod hw.memDetLinfty_Q hw.memDetLinfty_S1 hw.memDetLinfty_S2
    hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22 hY hZ hu hY hZ hu).congr
    (.of_forall fun _ ↦ (runningQuadForm_eq_runningBilinForm _ _ _ _ _ _ _ _ _).symm)

private lemma integrable_runningQuadForm_hat_time [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ))
      (w.S2Hat (t : ℝ)) (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
      (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t))
      (timeMeasure T) :=
  (integrable_runningBilinForm_hat_time hw hY hZ hu hY hZ hu).congr
    (.of_forall fun _ ↦ (runningQuadForm_eq_runningBilinForm _ _ _ _ _ _ _ _ _).symm)

/-- Exact quadratic expansion of `quadraticCostOfTriple` along
`(Y, Z, u) + ε • (δY, δZ, δu)` under Assumption `A2`. -/
theorem quadraticCostOfTriple_add_smul [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {Y Z δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u δu : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY0 : MemAtTimeL2 ℱ P 0 (Y 0)) (hδY0 : MemAtTimeL2 ℱ P 0 (δY 0))
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) (hδY : MemProgressiveL2 ℱ P T δY)
    (hδZ : MemProgressiveL2 ℱ P T δZ) (hδu : MemProgressiveL2 ℱ P T δu) (ε : ℝ) :
    quadraticCostOfTriple P T w nh (Y + fun t ω ↦ ε • δY t ω) (Z + fun t ω ↦ ε • δZ t ω)
        (u + fun t ω ↦ ε • δu t ω) - quadraticCostOfTriple P T w nh Y Z u =
      ε * costFirstVariation P T w nh δY δZ δu Y Z u +
        ε ^ 2 * quadraticCostOfTriple P T w 0 δY δZ δu := by
  have hw := hnh.1
  have hY0_sm : MemAtTimeL2 ℱ P 0 (fun ω ↦ ε • δY 0 ω) := hδY0.smul ε
  have hY_sm := hδY.smul ε; have hZ_sm := hδZ.smul ε; have hu_sm := hδu.smul ε
  have hG_add : ∫ ω, ⟪matVecMul w.G ((Y + fun t ω ↦ ε • δY t ω) 0 ω),
        (Y + fun t ω ↦ ε • δY t ω) 0 ω⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ ∂P +
        2 * ε * ∫ ω, ⟪matVecMul w.G (δY 0 ω), Y 0 ω⟫_ℝ ∂P +
        ε ^ 2 * ∫ ω, ⟪matVecMul w.G (δY 0 ω), δY 0 ω⟫_ℝ ∂P := by
    have h1 := (hY0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hY0.2
    have h2 := ((hδY0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hY0.2).const_mul (2 * ε)
    have h3 := ((hδY0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hδY0.2).const_mul (ε ^ 2)
    have heq : (fun ω ↦ ⟪matVecMul w.G ((Y + fun t ω ↦ ε • δY t ω) 0 ω),
          (Y + fun t ω ↦ ε • δY t ω) 0 ω⟫_ℝ) =
        fun ω ↦ (⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ +
          2 * ε * ⟪matVecMul w.G (δY 0 ω), Y 0 ω⟫_ℝ) +
          ε ^ 2 * ⟪matVecMul w.G (δY 0 ω), δY 0 ω⟫_ℝ := by
      funext ω
      simp only [Pi.add_apply, matVecMul_add, matVecMul_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        inner_matVecMul_symm hw.isSymm_G (Y 0 ω) (δY 0 ω),
        real_inner_comm (Y 0 ω) (matVecMul w.G (δY 0 ω))]
      ring
    refine (congrArg (fun f ↦ ∫ ω, f ω ∂P) heq).trans ((integral_add (h1.add h2) h3).trans ?_)
    dsimp only [Pi.add_apply]; rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hE0 : expectedProcess P (Y + fun t ω ↦ ε • δY t ω) 0 =
      expectedProcess P Y 0 + ε • expectedProcess P δY 0 := by
    simp only [expectedProcess_apply, Pi.add_apply]
    rw [integral_add (hY0.2.integrable one_le_two) (hY0_sm.2.integrable one_le_two), integral_smul]
  have hGHat_add : ⟪matVecMul w.GHat (expectedProcess P (Y + fun t ω ↦ ε • δY t ω) 0),
        expectedProcess P (Y + fun t ω ↦ ε • δY t ω) 0⟫_ℝ =
      ⟪matVecMul w.GHat (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ +
        2 * ε * ⟪matVecMul w.GHat (expectedProcess P δY 0), expectedProcess P Y 0⟫_ℝ +
        ε ^ 2 * ⟪matVecMul w.GHat (expectedProcess P δY 0), expectedProcess P δY 0⟫_ℝ := by
    rw [hE0]; simp only [matVecMul_add, matVecMul_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      inner_matVecMul_symm hw.isSymm_GHat (expectedProcess P Y 0) (expectedProcess P δY 0),
      real_inner_comm (expectedProcess P Y 0) (matVecMul w.GHat (expectedProcess P δY 0))]
    ring
  have hg_add : ∫ ω, ⟪nh.g ω, (Y + fun t ω ↦ ε • δY t ω) 0 ω⟫_ℝ ∂P =
      ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P + ε * ∫ ω, ⟪nh.g ω, δY 0 ω⟫_ℝ ∂P := by
    have h1 := hnh.2.1.2.integrable_inner (𝕜 := ℝ) hY0.2
    have h2 := (hnh.2.1.2.integrable_inner (𝕜 := ℝ) hδY0.2).const_mul ε
    have heq : (fun ω ↦ ⟪nh.g ω, (Y + fun t ω ↦ ε • δY t ω) 0 ω⟫_ℝ) =
        fun ω ↦ ⟪nh.g ω, Y 0 ω⟫_ℝ + ε * ⟪nh.g ω, δY 0 ω⟫_ℝ := by
      funext ω; simp only [Pi.add_apply, inner_add_right, real_inner_smul_right]
    rw [heq, integral_add h1 h2, integral_const_mul]
  have hl_add : ∫ p, (⟪nh.q p.1 p.2, (Y + fun t ω ↦ ε • δY t ω) p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, (Z + fun t ω ↦ ε • δZ t ω) p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, (u + fun t ω ↦ ε • δu t ω) p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) +
        ε * ∫ p, (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
    have h1 := ((hnh.2.2.1.2.integrable_inner (𝕜 := ℝ) hY.2).add
      (hnh.2.2.2.1.2.integrable_inner (𝕜 := ℝ) hZ.2)).add
      (hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) hu.2)
    have h2 := (((hnh.2.2.1.2.integrable_inner (𝕜 := ℝ) hδY.2).add
      (hnh.2.2.2.1.2.integrable_inner (𝕜 := ℝ) hδZ.2)).add
      (hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) hδu.2)).const_mul ε
    have heq : (fun p : ℝ≥0 × Ω ↦ ⟪nh.q p.1 p.2, (Y + fun t ω ↦ ε • δY t ω) p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, (Z + fun t ω ↦ ε • δZ t ω) p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, (u + fun t ω ↦ ε • δu t ω) p.1 p.2⟫_ℝ) =
        fun p ↦ (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) +
          ε * (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
            ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) := by
      funext p; simp only [Pi.add_apply, inner_add_right, real_inner_smul_right]; ring
    refine (congrArg (fun f ↦ ∫ p, f p ∂((timeMeasure T).prod P)) heq).trans
      ((integral_add h1 h2).trans ?_)
    dsimp only [Pi.add_apply, Function.uncurry]; rw [integral_const_mul]
  have hQ_prod : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        ((Y + fun t ω ↦ ε • δY t ω) p.1 p.2) ((Z + fun t ω ↦ ε • δZ t ω) p.1 p.2)
        ((u + fun t ω ↦ ε • δu t ω) p.1 p.2) ∂((timeMeasure T).prod P) =
      ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
        (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
        ∂((timeMeasure T).prod P) +
      2 * ε * ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
        (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) ∂((timeMeasure T).prod P) +
      ε ^ 2 * ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
        (δu p.1 p.2) ∂((timeMeasure T).prod P) := by
    have h1 := integrable_runningQuadForm_prod hw hY hZ hu
    have h2 := (integrable_runningBilinForm_prod hw.memDetLinfty_Q hw.memDetLinfty_S1
      hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22
      hδY hδZ hδu hY hZ hu).const_mul (2 * ε)
    have h3 := (integrable_runningQuadForm_prod hw hδY hδZ hδu).const_mul (ε ^ 2)
    have hsQ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
      (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_Q)
    have hsR11 := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
      (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11)
    have hsR22 := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
      (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22)
    refine (integral_congr_ae ?_).trans ((integral_add (h1.add h2) h3).trans ?_)
    · filter_upwards [hsQ, hsR11, hsR22] with p hQp hR11p hR22p
      exact runningQuadForm_add_smul _ _ hQp hR11p hR22p _ _ _ _ _ _ ε
    · dsimp only [Pi.add_apply]; rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hQHat_time : ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
        (expectedProcess P (Y + fun t ω ↦ ε • δY t ω) t)
        (expectedProcess P (Z + fun t ω ↦ ε • δZ t ω) t)
        (expectedProcess P (u + fun t ω ↦ ε • δu t ω) t) ∂(timeMeasure T) =
      ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y t)
        (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) +
      2 * ε * ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
        (expectedProcess P δZ t) (expectedProcess P δu t) (expectedProcess P Y t)
        (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) +
      ε ^ 2 * ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
        (expectedProcess P δZ t) (expectedProcess P δu t) ∂(timeMeasure T) := by
    have h1 := integrable_runningQuadForm_hat_time hw hY hZ hu
    have h2 := (integrable_runningBilinForm_hat_time hw hδY hδZ hδu hY hZ hu).const_mul (2 * ε)
    have h3 := (integrable_runningQuadForm_hat_time hw hδY hδZ hδu).const_mul (ε ^ 2)
    have heY := expectedProcess_add_ae_time hY hY_sm
    have heZ := expectedProcess_add_ae_time hZ hZ_sm
    have heu := expectedProcess_add_ae_time hu hu_sm
    have hsm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ≥0 → Ω → E) (t : ℝ≥0) :
        expectedProcess P (fun s ω ↦ ε • v s ω) t = ε • expectedProcess P v t := by
      simp only [expectedProcess_apply, integral_smul]
    refine (integral_congr_ae ?_).trans ((integral_add (h1.add h2) h3).trans ?_)
    · filter_upwards [heY, heZ, heu, ae_timeMeasure_of_ae_Icc hw.ae_isSymm_QHat,
        ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11Hat,
        ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22Hat] with t htY htZ htu hQt hR11t hR22t
      rw [htY, htZ, htu, hsm δY t, hsm δZ t, hsm δu t]
      dsimp only [Pi.add_apply]; exact runningQuadForm_add_smul _ _ hQt hR11t hR22t _ _ _ _ _ _ ε
    · dsimp only [Pi.add_apply]; rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  simp only [quadraticCostOfTriple_def, costFirstVariation, quadraticCostBilinOfTriple,
    costLinearOfTriple, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, add_zero, integral_zero, mul_zero,
    hG_add, hGHat_add, hg_add, hl_add, hQ_prod, hQHat_time]
  ring

/-- Cost functional $J(\zeta; u)$ of Problem (BLQ) (`\label{cost functional}`, `lines 229–242` of
`main.tex`) evaluated at `(stateBSDEY, stateBSDEZ, u)`. -/
def costFunctional (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  quadraticCostOfTriple P T w nh (stateBSDEY hSW T c f ζ u) (stateBSDEZ hSW T c f ζ u) u

/-- Definitional expansion of `costFunctional`. -/
theorem costFunctional_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    costFunctional hSW T c w f nh ζ u =
      quadraticCostOfTriple P T w nh (stateBSDEY hSW T c f ζ u) (stateBSDEZ hSW T c f ζ u) u :=
  by rfl

/-- Homogeneous cost functional $J_0(\zeta; u)$ (`lines 266–267` of `main.tex`), obtained by
setting `f, g, q, ρ₁, ρ₂ = 0`. -/
def homogCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  costFunctional hSW T c w 0 0 ζ u

/-- Definitional expansion of `homogCostFunctional`. -/
theorem homogCostFunctional_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    homogCostFunctional hSW T c w ζ u = costFunctional hSW T c w 0 0 ζ u := by rfl

/-- Exact variational expansion
$J(\zeta; u^* + \varepsilon u) - J(\zeta; u^*) = \varepsilon \, D + \varepsilon^2 J_0(0; u)$
(`lines 304–338` of `main.tex`). -/
theorem costFunctional_add_smul (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) (huStar : MemProgressiveL2 ℱ P T uStar)
    (hu : MemProgressiveL2 ℱ P T u) (ε : ℝ) :
    costFunctional hSW T c w f nh ζ (uStar + fun t ω ↦ ε • u t ω) -
        costFunctional hSW T c w f nh ζ uStar =
      ε * costFirstVariation P T w nh (stateBSDEY hSW T c 0 0 u) (stateBSDEZ hSW T c 0 0 u) u
          (stateBSDEY hSW T c f ζ uStar) (stateBSDEZ hSW T c f ζ uStar) uStar +
        ε ^ 2 * homogCostFunctional hSW T c w 0 u := by
  have := hSW.isProbabilityMeasure
  have hc0 : IsAssumptionA1 ℱ P T c 0 := ⟨hc.1, memProgressiveL2_zero ℱ P T⟩
  have hζ0 := memAtTimeL2_zero ℱ P T (E := EuclideanSpace ℝ (Fin n))
  have hcongr := quadraticCostOfTriple_congr_on_Icc (w := w) (nh := nh)
    (stateBSDEY_add_smul_ae_eq_on_Icc hSW hc hζ huStar hu ε)
    (stateBSDEZ_add_smul_ae_eq_prod hSW hc hζ huStar hu ε)
    (.rfl : Function.uncurry (uStar + fun t ω ↦ ε • u t ω) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (uStar + fun t ω ↦ ε • u t ω))
  simp only [costFunctional_def, homogCostFunctional_def]
  rw [hcongr]
  exact quadraticCostOfTriple_add_smul hnh
    (memAtTimeL2_stateBSDEY_zero hSW hc hζ huStar)
    (memAtTimeL2_stateBSDEY_zero hSW hc0 hζ0 hu)
    (memContinuousL2_stateBSDEY hSW hc hζ huStar).memProgressiveL2
    (memProgressiveL2_stateBSDEZ hSW hc hζ huStar) huStar
    (memContinuousL2_stateBSDEY hSW hc0 hζ0 hu).memProgressiveL2
    (memProgressiveL2_stateBSDEZ hSW hc0 hζ0 hu) hu ε

/-! ### 3. Problem (BLQ), Value Function, and Assumption A3 -/

/-- Optimality predicate for Problem (BLQ) (`\label{inf}`, `lines 262–265` of `main.tex`). -/
@[expose] def IsOptimalControl (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  MemProgressiveL2 ℱ P T uStar ∧
    ∀ u, MemProgressiveL2 ℱ P T u →
      costFunctional hSW T c w f nh ζ uStar ≤ costFunctional hSW T c w f nh ζ u

/-- Definitional expansion of `IsOptimalControl`. -/
theorem isOptimalControl_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsOptimalControl hSW T c w f nh ζ uStar = (MemProgressiveL2 ℱ P T uStar ∧
      ∀ u, MemProgressiveL2 ℱ P T u →
        costFunctional hSW T c w f nh ζ uStar ≤ costFunctional hSW T c w f nh ζ u) := by rfl

/-- Characterization of `IsOptimalControl`. -/
@[simp, grind =] theorem isOptimalControl_iff (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsOptimalControl hSW T c w f nh ζ uStar ↔ MemProgressiveL2 ℱ P T uStar ∧
      ∀ u, MemProgressiveL2 ℱ P T u →
        costFunctional hSW T c w f nh ζ uStar ≤ costFunctional hSW T c w f nh ζ u := by rfl

namespace IsOptimalControl

/-- Necessary convexity condition `J_0(0; u) ≥ 0` from optimality in Problem (BLQ)
(`Theorem 2.1(i)`, `line 271` of `main.tex`). -/
theorem homogCostFunctional_nonneg {hSW : IsStandardWienerFiltration ℱ W P} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) (hopt : IsOptimalControl hSW T c w f nh ζ uStar)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hu : MemProgressiveL2 ℱ P T u) :
    0 ≤ homogCostFunctional hSW T c w 0 u := by
  have h1 := hopt.2 (uStar + fun t ω ↦ (1 : ℝ) • u t ω) (hopt.1.add (hu.smul 1))
  have h2 := hopt.2 (uStar + fun t ω ↦ (-1 : ℝ) • u t ω) (hopt.1.add (hu.smul (-1)))
  have e1 := costFunctional_add_smul hSW hc hnh hζ hopt.1 hu 1
  have e2 := costFunctional_add_smul hSW hc hnh hζ hopt.1 hu (-1)
  linarith

/-- Necessary first-order stationarity condition `costFirstVariation = 0` from optimality in
Problem (BLQ) (`lines 306–340` of `main.tex`). -/
theorem costFirstVariation_eq_zero {hSW : IsStandardWienerFiltration ℱ W P} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) (hopt : IsOptimalControl hSW T c w f nh ζ uStar)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hu : MemProgressiveL2 ℱ P T u) :
    costFirstVariation P T w nh (stateBSDEY hSW T c 0 0 u) (stateBSDEZ hSW T c 0 0 u) u
      (stateBSDEY hSW T c f ζ uStar) (stateBSDEZ hSW T c f ζ uStar) uStar = 0 := by
  set D := costFirstVariation P T w nh (stateBSDEY hSW T c 0 0 u) (stateBSDEZ hSW T c 0 0 u) u
    (stateBSDEY hSW T c f ζ uStar) (stateBSDEZ hSW T c f ζ uStar) uStar
  set q := homogCostFunctional hSW T c w 0 u
  have hq : 0 ≤ q := hopt.homogCostFunctional_nonneg hc hnh hζ hu
  let ε : ℝ := -D / (2 * (q + 1))
  have hmin := hopt.2 (uStar + fun t ω ↦ ε • u t ω) (hopt.1.add (hu.smul ε))
  have hexp := costFunctional_add_smul hSW hc hnh hζ hopt.1 hu ε
  have hquad : ε * D + ε ^ 2 * q = -D ^ 2 * (q + 2) / (4 * (q + 1) ^ 2) := by
    dsimp only [ε]; field_simp [show q + 1 ≠ 0 by linarith]; ring
  have hnonneg : 0 ≤ -D ^ 2 * (q + 2) / (4 * (q + 1) ^ 2) := by linarith
  have hnum : 0 ≤ -D ^ 2 * (q + 2) :=
    (div_nonneg_iff.mp hnonneg).elim And.left fun h ↦ by
      linarith [sq_pos_of_pos (show 0 < q + 1 by linarith)]
  have hD2 : D ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm hD2 (sq_nonneg D))

end IsOptimalControl

/-- Value function $V(\zeta) = \inf_{u \in \mathcal{U}[0, T]} J(\zeta; u)$ of Problem (BLQ)
(`\label{inf}`, `lines 263–265` of `main.tex`). -/
def valueFunction (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (ζ : Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ u, MemProgressiveL2 ℱ P T u ∧ r = costFunctional hSW T c w f nh ζ u}

/-- Definitional expansion of `valueFunction`. -/
theorem valueFunction_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) :
    valueFunction hSW T c w f nh ζ =
      sInf {r : ℝ | ∃ u, MemProgressiveL2 ℱ P T u ∧ r = costFunctional hSW T c w f nh ζ u} :=
  by rfl

/-- When `uStar` is an optimal control for Problem (BLQ), `valueFunction = costFunctional uStar`. -/
theorem valueFunction_eq_of_isOptimalControl {hSW : IsStandardWienerFiltration ℱ W P} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hopt : IsOptimalControl hSW T c w f nh ζ uStar) :
    valueFunction hSW T c w f nh ζ = costFunctional hSW T c w f nh ζ uStar := by
  refine IsLeast.csInf_eq ⟨⟨uStar, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact hopt.2 u hu

/-- **Assumption A3** (`lines 370–371` of `main.tex`): uniform convexity of the homogeneous cost
functional $J_0(0; u) \ge \alpha \, \mathbb{E}[\int_0^T |u(t)|^2 dt]$ for some $\alpha > 0$. -/
@[expose] def IsAssumptionA3 (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) : Prop :=
  ∃ α > 0, ∀ u, MemProgressiveL2 ℱ P T u →
    α * expectedTimeEnergy P T u ≤ homogCostFunctional hSW T c w 0 u

/-- Definitional expansion of `IsAssumptionA3`. -/
theorem isAssumptionA3_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    IsAssumptionA3 hSW T c w = (∃ α > 0, ∀ u, MemProgressiveL2 ℱ P T u →
      α * expectedTimeEnergy P T u ≤ homogCostFunctional hSW T c w 0 u) := by rfl

/-- Characterization of `IsAssumptionA3`. -/
@[simp, grind =] theorem isAssumptionA3_iff (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    IsAssumptionA3 hSW T c w ↔ ∃ α > 0, ∀ u, MemProgressiveL2 ℱ P T u →
      α * expectedTimeEnergy P T u ≤ homogCostFunctional hSW T c w 0 u := by rfl

/-- Single-population uniform convexity predicate `IsAssumptionA3 hSW T c.singlePop w.singlePop`
for the fluctuation subsystem (`c.singlePop`, `w.singlePop`) used in Section 3. -/
@[expose] def IsSinglePopUniformConvex (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) : Prop :=
  IsAssumptionA3 hSW T c.singlePop w.singlePop

/-- Definitional expansion of `IsSinglePopUniformConvex`. -/
theorem isSinglePopUniformConvex_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    IsSinglePopUniformConvex hSW T c w = IsAssumptionA3 hSW T c.singlePop w.singlePop := by rfl

/-- Characterization of `IsSinglePopUniformConvex`. -/
@[simp, grind =] theorem isSinglePopUniformConvex_iff (hSW : IsStandardWienerFiltration ℱ W P)
    (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    IsSinglePopUniformConvex hSW T c w ↔ IsAssumptionA3 hSW T c.singlePop w.singlePop := by rfl

end LQCost

end Papers.arxiv_2412_20650

end
