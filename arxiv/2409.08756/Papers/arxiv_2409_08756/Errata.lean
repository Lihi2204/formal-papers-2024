module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bubel, Jochen Schmid, Maximilian
   Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz, "Cubature-based uncertainty
   estimation for nonlinear regression models", arXiv:2409.08756 (v1),
   https://arxiv.org/abs/2409.08756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.McNameeStenger
public import Papers.arxiv_2409_08756.Models

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancies and Concrete Counterexamples

Compiling counterexamples on genuine carriers for typographical discrepancies in the compiled
source of Bubel et al., "Cubature-based uncertainty estimation for nonlinear regression models"
(`arXiv:2409.08756v1`):

1. **Intercept formula for the linearized quadratic least-squares estimator**
   (`appendix.tex`, Lemma 3, Eq. `(107)`): the displayed formula for
   $\hat{\theta}_0$ carries an extraneous square $(\sum_{i=1}^n x_{i,k} z_i)^2$ copied from the
   nonlinear formula, whereas the actual unique least-squares minimizer is linear in
   $\sum_{i=1}^n x_{i,k} z_i$ (as confirmed by the gradient equation and estimated model formula
   in the same lemma).
2. **Diagonal coordinate denominator in the Lu--Darmofal simplex generator**
   (`text.tex`, Section 2.3.3, Eq. `(46)`): the diagonal case $k = i$ is printed with
   denominator $\sqrt{n(n - i + 1)}$ instead of $\sqrt{n(n - i + 2)}$, which breaks unit norm,
   zero centroid, and fifth-degree Gaussian cubature exactness.
3. **McNamee--Stenger center weight parenthesization**
   (`text.tex`, Section 2.3.2, line 277): the displayed formula for $w_0$ is printed as
   $I_0 - n \cdot (I_2 / I_4)^2 \cdot (I_4 - (n - 1) / 2) \cdot I_{2,2}$ with a misplaced closing
   parenthesis before $\cdot I_{2,2}$, instead of the McNamee--Stenger (1967) formula
   $I_0 - n \cdot (I_2 / I_4)^2 \cdot (I_4 - ((n - 1) / 2) \cdot I_{2,2}) = 1 - n(7 - n)/18$.
   For every $n \ge 1$ and $\sigma \ne \pm 1$, this violates weight normalization
   $w_0 + 2 n w_1 + 2 n (n - 1) w_2 = 1$ and breaks degree-$0$ exactness.

## Main declarations

- `Papers.arxiv_2409_08756.printedLinearizedQuadTheta0`,
  `Papers.arxiv_2409_08756.counterexample_printedLinearizedQuadTheta0_not_minimizer`.
- `Papers.arxiv_2409_08756.printedLuDarmofalVertex`,
  `Papers.arxiv_2409_08756.counterexample_printedLuDarmofalVertex_not_unit_norm`,
  `Papers.arxiv_2409_08756.counterexample_printedLuDarmofalVertex_sum_ne_zero`.
- `Papers.arxiv_2409_08756.printedMcNameeStengerW0`,
  `Papers.arxiv_2409_08756.counterexample_printedMcNameeStengerW0_ne_weight0`,
  `Papers.arxiv_2409_08756.counterexample_printedMcNameeStengerW0_weight_sum_ne_one`.

## Source correspondence

- `appendix.tex`, lines 163–168 (Lemma 3).
- `text.tex`, lines 277–282 (Section 2.3.2) and lines 310–316 (Section 2.3.3).
- All discrepancies are documented in `README.md#formalization-notes` and refuted here via
  concrete counterexamples; the repaired statements are formalized in
  `PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/McNameeStenger.lean`,
  `PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/LuDarmofal.lean`,
  `Papers/arxiv_2409_08756/UncertaintyApproximation.lean`, and
  `Papers/arxiv_2409_08756/LinearizedQuadratic.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_08756

/-! ### 1. Linearized Quadratic Least-Squares Intercept Formula (`appendix.tex`, Lemma 3) -/

/-- The literal intercept expression $\hat{\theta}_0$ printed in `appendix.tex`, Eq. `(107)`
(with the extraneous exponent $2$ on $\sum_{i=1}^n x_{i,k} z_i$). -/
def printedLinearizedQuadTheta0 {n dx : ℕ} (α β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (θBar : Fin (dx + 1) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, z i -
    ∑ k : Fin dx,
      (β k / (α k * (n : ℝ))) * θBar k.succ * (∑ i : Fin n, xDesign i k * z i) ^ 2

/-- Linearized sum-of-squares objective for `quadModel α β` around `θBar`. -/
def linearizedQuadSse {n dx : ℕ} (α β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (θBar : Fin (dx + 1) → ℝ) (y : Fin n → ℝ)
    (θ : Fin (dx + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (y i - (quadModel α β (xDesign i) θBar +
      (θ 0 - θBar 0) +
      ∑ k : Fin dx,
        (α k * xDesign i k + β k * θBar k.succ * xDesign i k ^ 2) *
          (θ k.succ - θBar k.succ))) ^ 2

/-- Concrete counterexample on the 1-dimensional quadratic model (`α = ![1]`, `β = ![1]`),
4-run orthogonal corner design `univariateFactorialDesign = (-1, -1, 1, 1)`, reference
parameter `θBar = ![0, 1]`, and observations `y = ![0, 0, 4, 4]`: here $z = (1/2, 1/2, 9/2, 9/2)$
has $\sum_{i=1}^4 x_{i,1} z_i = 8 \ne 0$, so the printed formula `printedLinearizedQuadTheta0`
yields $\hat{\theta}_0 = -27/2$ and linearized objective value $784 > 0$, whereas the true
unique minimizer $\hat{\theta} = (1/2, 2)$ achieves $0$. -/
theorem counterexample_printedLinearizedQuadTheta0_not_minimizer :
    (let α : Fin 1 → ℝ := ![1]
    let β : Fin 1 → ℝ := ![1]
    let θBar : Fin 2 → ℝ := ![0, 1]
    let y : Fin 4 → ℝ := ![0, 0, 4, 4]
    let z : Fin 4 → ℝ := fun i ↦
      y i - (quadModel α β (univariateFactorialDesign i) θBar -
        (θBar 0 + ∑ k : Fin 1,
          (α k * univariateFactorialDesign i k +
            β k * θBar k.succ * univariateFactorialDesign i k ^ 2) * θBar k.succ))
    let θPrinted : Fin 2 → ℝ :=
      ![printedLinearizedQuadTheta0 α β univariateFactorialDesign θBar z,
        (1 / (1 * (4 : ℝ))) * ∑ i : Fin 4, univariateFactorialDesign i 0 * z i]
    let θTrue : Fin 2 → ℝ := ![1 / 2, 2]
    IsOrthogonalCornerDesign univariateFactorialDesign ∧
      linearizedQuadSse α β univariateFactorialDesign θBar y θTrue = 0 ∧
      linearizedQuadSse α β univariateFactorialDesign θBar y θPrinted = 784) := by
  refine ⟨isOrthogonalCornerDesign_univariateFactorialDesign, ?_, ?_⟩
  · norm_num [linearizedQuadSse, quadModel_apply, univariateFactorialDesign_def,
      Fin.sum_univ_four, Fin.sum_univ_one]
  · norm_num [linearizedQuadSse, printedLinearizedQuadTheta0, quadModel_apply,
      univariateFactorialDesign_def, Fin.sum_univ_four, Fin.sum_univ_one]

/-! ### 2. Lu--Darmofal Simplex Generator Diagonal Denominator (`text.tex`, Section 2.3.3) -/

/-- The literal simplex generator coordinate printed in `text.tex` Section 2.3.3 (Eq. `(46)`),
translated to 0-based `Fin n` / `Fin (n + 1)` indexing, where the diagonal case $k = i$ has
denominator $\sqrt{n(n - i + 1)}$ (1-based; $\sqrt{n(n - i)}$ in 0-based) instead of
$\sqrt{n(n - i + 2)}$ (1-based; $\sqrt{n(n - i + 1)}$ in 0-based). -/
def printedLuDarmofalVertex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun k : Fin n ↦
    if k.1 < i.1 then
      -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.1 : ℝ) + 1) * ((n : ℝ) - (k.1 : ℝ))))
    else if k.1 = i.1 then
      √(((n : ℝ) + 1) * ((n : ℝ) - (i.1 : ℝ)) / ((n : ℝ) * ((n : ℝ) - (i.1 : ℝ))))
    else
      0

/-- Concrete counterexample at $n = 2$, $i = 0$: the printed formula gives
$\|a^{(0)}\|^2 = 3/2 \ne 1$, violating the unit-norm property of the regular simplex. -/
theorem counterexample_printedLuDarmofalVertex_not_unit_norm :
    ‖printedLuDarmofalVertex 2 0‖ ^ 2 = 3 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_two, printedLuDarmofalVertex, WithLp.equiv_symm_apply, div_pow]

/-- Concrete counterexample at $n = 2$: the sum of the printed generators has non-zero first
coordinate $\sqrt{3/2} - 1 \ne 0$, violating the centered simplex property
$\sum_{i=0}^n a^{(i)} = 0$. -/
theorem counterexample_printedLuDarmofalVertex_sum_ne_zero :
    (∑ i : Fin 3, printedLuDarmofalVertex 2 i) 0 ≠ 0 := by
  simp only [Fin.sum_univ_three, PiLp.add_apply, printedLuDarmofalVertex,
    WithLp.equiv_symm_apply]
  norm_num
  intro h
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have heq : √3 / √2 = 1 := by
    rw [hsqrt4] at h
    linarith
  have hsq : (√3 / √2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) heq
  rw [div_pow, hsq3, hsq2] at hsq
  norm_num at hsq

/-! ### 3. McNamee--Stenger Center Weight Parenthesization (`text.tex`, Section 2.3.2) -/

/-- The literal McNamee–Stenger center weight $w_0$ printed in `text.tex` Section 2.3.2 (line
277), with the closing parenthesis placed before $\cdot I_{2,2}$:
$I_0 - n \cdot (I_2 / I_4)^2 \cdot (I_4 - (n - 1) / 2) \cdot I_{2,2}$
instead of $I_0 - n \cdot (I_2 / I_4)^2 \cdot (I_4 - ((n - 1) / 2) \cdot I_{2,2})$. -/
def printedMcNameeStengerW0 (n : ℕ) (σ : ℝ) : ℝ :=
  let I0 : ℝ := 1
  let I2 : ℝ := σ ^ 2
  let I4 : ℝ := 3 * σ ^ 4
  let I22 : ℝ := σ ^ 4
  I0 - (n : ℝ) * (I2 / I4) ^ 2 * (I4 - ((n : ℝ) - 1) / 2) * I22

/-- Concrete counterexample at $n = 2$, $\sigma = 1/10$: the printed formula gives
$w_0 = 49997/45000$, disagreeing with the McNamee–Stenger center weight
`PaperLib.Quadrature.mcNameeStengerWeight0 2 = 4/9`. -/
theorem counterexample_printedMcNameeStengerW0_ne_weight0 :
    printedMcNameeStengerW0 2 (1 / 10) = 49997 / 45000 ∧
      PaperLib.Quadrature.mcNameeStengerWeight0 2 = 4 / 9 ∧
      printedMcNameeStengerW0 2 (1 / 10) ≠ PaperLib.Quadrature.mcNameeStengerWeight0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [printedMcNameeStengerW0]
  · norm_num [PaperLib.Quadrature.mcNameeStengerWeight0_def]
  · norm_num [printedMcNameeStengerW0, PaperLib.Quadrature.mcNameeStengerWeight0_def]

/-- Concrete counterexample at $n = 2$, $\sigma = 1/10$: the printed center weight violates
weight normalization $w_0 + 2 n w_1 + 2 n (n - 1) w_2 = 1$ (evaluating to $8333 / 5000 \ne 1$),
breaking degree-0 exactness against the centered isotropic Gaussian measure. -/
theorem counterexample_printedMcNameeStengerW0_weight_sum_ne_one :
    printedMcNameeStengerW0 2 (1 / 10) +
        2 * (2 : ℝ) * PaperLib.Quadrature.mcNameeStengerWeight1 2 +
        2 * (2 : ℝ) * ((2 : ℝ) - 1) * PaperLib.Quadrature.mcNameeStengerWeight2 =
      8333 / 5000 ∧
    printedMcNameeStengerW0 2 (1 / 10) +
        2 * (2 : ℝ) * PaperLib.Quadrature.mcNameeStengerWeight1 2 +
        2 * (2 : ℝ) * ((2 : ℝ) - 1) * PaperLib.Quadrature.mcNameeStengerWeight2 ≠ 1 := by
  constructor <;>
    norm_num [printedMcNameeStengerW0, PaperLib.Quadrature.mcNameeStengerWeight1_def,
      PaperLib.Quadrature.mcNameeStengerWeight2_def]

end Papers.arxiv_2409_08756

end
