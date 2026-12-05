module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2407_01098.SamplingRealizations

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Straggler-Tolerant Chebyshev Semi-Iterative Method (`arXiv:2407.01098`)

Parameters, $2 \times 2$ block formulations, and finite-step unbiasedness in expectation for the
stationary Chebyshev semi-iterative method with straggling workers (`arXiv:2407.01098`):
1. Fixed Chebyshev scalar parameters `chebyshevDelta`, `chebyshevRho`, `chebyshevEta`, and
   `chebyshevNu` for spectral intervals $[\alpha, \beta] \subset (0, \infty)$ and range bounds.
2. Second-order scalar recurrences (`classicalChebyshevStep`, `stragglerChebyshevStep`),
   $2 \times 2$ block companions (`chebyshevBlockMatrix`, `stragglerChebyshevBlockMatrix`,
   `chebyshevBlockRhs`, `classicalChebyshevBlockIter`, `stragglerChebyshevBlockIter`), and block
   non-symmetry.
3. Closed-form block expansions, an explicit symmetric positive-definite $2 \times 2$ witness
   separating right-to-left from left-to-right ordered products, $\mathbb{E}[\widehat{C}_i] = C$,
   and iterate unbiasedness $\mathbb{E}[\widehat{d}_m] = d_m$.

## Main declarations

- `Papers.arxiv_2407_01098.chebyshevDelta`, `Papers.arxiv_2407_01098.chebyshevRho`,
  `Papers.arxiv_2407_01098.chebyshevEta`, `Papers.arxiv_2407_01098.chebyshevNu`,
  `Papers.arxiv_2407_01098.chebyshevRho_mem_Ioo`,
  `Papers.arxiv_2407_01098.chebyshevEta_mem_Ioo`.
- `Papers.arxiv_2407_01098.classicalChebyshevStep`,
  `Papers.arxiv_2407_01098.stragglerChebyshevStep`,
  `Papers.arxiv_2407_01098.chebyshevBlockMatrix`,
  `Papers.arxiv_2407_01098.stragglerChebyshevBlockMatrix`,
  `Papers.arxiv_2407_01098.classicalChebyshevBlockIter`,
  `Papers.arxiv_2407_01098.stragglerChebyshevBlockIter`,
  `Papers.arxiv_2407_01098.not_isSymm_chebyshevBlockMatrix`.
- `Papers.arxiv_2407_01098.classicalChebyshevBlockIter_eq_pow_add_sum`,
  `Papers.arxiv_2407_01098.stragglerChebyshevBlockIter_eq_revProd_add_sum`,
  `Papers.arxiv_2407_01098.stragglerChebyshevBlockIter_two_ne_leftToRight_fin_two`,
  `Papers.arxiv_2407_01098.IsCondUniformSubset.integral_stragglerChebyshevBlockMatrix_eq`,
  `Papers.arxiv_2407_01098.integral_stragglerChebyshevBlockIter_eq`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 4
(`\label{sec:cheby}`, lines 660–811).

## Formalization Notes

In the proof of `\label{thm2}` (`paper.tex`, line 789), the random matrix product is written in
left-to-right index order $\widehat{C}_j \cdots \widehat{C}_m$ whereas `\label{cheb2}`
($\widehat{d}_m = \widehat{C}_m \widehat{d}_{m-1} + b$) produces the right-to-left `revProd`
($\widehat{C}_m \cdots \widehat{C}_j$); see
`stragglerChebyshevBlockIter_two_ne_leftToRight_fin_two`. Expectation equality
$\mathbb{E}[\widehat{d}_m] = d_m$ is unaffected since $\mathbb{E}[\widehat{C}_i] = C$.
-/

public section

namespace Papers.arxiv_2407_01098

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

section ChebyshevParameters

/-- Midpoint $\delta = (\alpha + \beta) / 2$ of the spectral interval $[\alpha, \beta]$. -/
noncomputable def chebyshevDelta (α β : ℝ) : ℝ := (α + β) / 2

/-- Definitional unfolding of `chebyshevDelta`. -/
theorem chebyshevDelta_def (α β : ℝ) : chebyshevDelta α β = (α + β) / 2 := by rfl

/-- Asymptotic Chebyshev ratio
$\rho = \frac{\alpha + \beta}{\beta - \alpha} -
\sqrt{\left(\frac{\alpha + \beta}{\beta - \alpha}\right)^2 - 1}$. -/
noncomputable def chebyshevRho (α β : ℝ) : ℝ :=
  (α + β) / (β - α) - Real.sqrt (((α + β) / (β - α)) ^ 2 - 1)

/-- Definitional unfolding of `chebyshevRho`. -/
theorem chebyshevRho_def (α β : ℝ) :
    chebyshevRho α β = (α + β) / (β - α) - Real.sqrt (((α + β) / (β - α)) ^ 2 - 1) := by rfl

/-- Stationary Chebyshev momentum coefficient $\eta = \rho^2$. -/
noncomputable def chebyshevEta (α β : ℝ) : ℝ := (chebyshevRho α β) ^ 2

/-- Definitional unfolding of `chebyshevEta`. -/
theorem chebyshevEta_def (α β : ℝ) : chebyshevEta α β = (chebyshevRho α β) ^ 2 := by rfl

/-- Stationary Chebyshev residual step size $\nu = 2 \rho / \delta$. -/
noncomputable def chebyshevNu (α β : ℝ) : ℝ := 2 * chebyshevRho α β / chebyshevDelta α β

/-- Definitional unfolding of `chebyshevNu`. -/
theorem chebyshevNu_def (α β : ℝ) :
    chebyshevNu α β = 2 * chebyshevRho α β / chebyshevDelta α β := by rfl

private lemma one_lt_add_div_sub {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    1 < (α + β) / (β - α) := by
  rw [one_lt_div (sub_pos.mpr hαβ)]; linarith

private lemma chebyshevRadicand_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 < ((α + β) / (β - α)) ^ 2 - 1 := by
  have h1 := one_lt_add_div_sub hα hαβ; nlinarith

/-- For $0 < \alpha < \beta$, `chebyshevDelta α β` is strictly positive. -/
theorem chebyshevDelta_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : 0 < chebyshevDelta α β := by
  rw [chebyshevDelta_def]; linarith

/-- Conjugate-radical identity expressing `chebyshevRho α β` as the reciprocal of
$(\alpha + \beta) / (\beta - \alpha) + \sqrt{((\alpha + \beta) / (\beta - \alpha))^2 - 1}$. -/
theorem chebyshevRho_eq_inv {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    chebyshevRho α β =
      ((α + β) / (β - α) + Real.sqrt (((α + β) / (β - α)) ^ 2 - 1))⁻¹ := by
  have hrad := chebyshevRadicand_pos hα hαβ
  have hsq := Real.sq_sqrt hrad.le
  rw [chebyshevRho_def]; exact eq_inv_of_mul_eq_one_left (by nlinarith)

/-- For $0 < \alpha < \beta$, `chebyshevRho α β` lies strictly in `(0, 1)`. -/
theorem chebyshevRho_mem_Ioo {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 < chebyshevRho α β ∧ chebyshevRho α β < 1 := by
  rw [chebyshevRho_eq_inv hα hαβ]
  have hσ := one_lt_add_div_sub hα hαβ
  have hs := Real.sqrt_pos.mpr (chebyshevRadicand_pos hα hαβ)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Strict positivity of `chebyshevRho α β` for $0 < \alpha < \beta$. -/
theorem chebyshevRho_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : 0 < chebyshevRho α β := by
  exact (chebyshevRho_mem_Ioo hα hαβ).1

/-- Strict upper bound `chebyshevRho α β < 1` for $0 < \alpha < \beta$. -/
theorem chebyshevRho_lt_one {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : chebyshevRho α β < 1 := by
  exact (chebyshevRho_mem_Ioo hα hαβ).2

/-- For $0 < \alpha < \beta$, `chebyshevEta α β` lies strictly in `(0, 1)`. -/
theorem chebyshevEta_mem_Ioo {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 < chebyshevEta α β ∧ chebyshevEta α β < 1 := by
  obtain ⟨hpos, hlt⟩ := chebyshevRho_mem_Ioo hα hαβ
  rw [chebyshevEta_def]; exact ⟨sq_pos_of_pos hpos, by nlinarith⟩

/-- Strict positivity of `chebyshevEta α β` for $0 < \alpha < \beta$. -/
theorem chebyshevEta_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : 0 < chebyshevEta α β := by
  exact (chebyshevEta_mem_Ioo hα hαβ).1

/-- Strict upper bound `chebyshevEta α β < 1` for $0 < \alpha < \beta$. -/
theorem chebyshevEta_lt_one {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : chebyshevEta α β < 1 := by
  exact (chebyshevEta_mem_Ioo hα hαβ).2

/-- For $0 < \alpha < \beta$, `chebyshevNu α β` is strictly positive. -/
theorem chebyshevNu_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : 0 < chebyshevNu α β := by
  rw [chebyshevNu_def]
  exact div_pos (mul_pos two_pos (chebyshevRho_pos hα hαβ)) (chebyshevDelta_pos hα hαβ)

end ChebyshevParameters

section ChebyshevRecurrences

variable {ι : Type*}

/-- Single step of the classical stationary second-order Chebyshev iteration:
$z_+ = z + \eta (z - z_{\mathrm{prev}}) + \nu (v - A z)$. -/
def classicalChebyshevStep [Fintype ι] (A : Matrix ι ι ℝ) (η ν : ℝ)
    (v z_curr z_prev : ι → ℝ) : ι → ℝ :=
  z_curr + η • (z_curr - z_prev) + ν • (v - A *ᵥ z_curr)

/-- Definitional unfolding of `classicalChebyshevStep`. -/
theorem classicalChebyshevStep_def [Fintype ι] (A : Matrix ι ι ℝ) (η ν : ℝ)
    (v z_curr z_prev : ι → ℝ) :
    classicalChebyshevStep A η ν v z_curr z_prev =
      z_curr + η • (z_curr - z_prev) + ν • (v - A *ᵥ z_curr) := by rfl

/-- Rearranged form isolating the matrix-vector product:
$z_+ = z + \eta (z - z_{\mathrm{prev}}) + \nu v - \nu A z$. -/
theorem classicalChebyshevStep_eq_add_sub [Fintype ι] (A : Matrix ι ι ℝ) (η ν : ℝ)
    (v z_curr z_prev : ι → ℝ) :
    classicalChebyshevStep A η ν v z_curr z_prev =
      z_curr + η • (z_curr - z_prev) + ν • v - ν • (A *ᵥ z_curr) := by
  ext i; simp [classicalChebyshevStep_def]; ring

/-- Single step of the straggler-tolerant Chebyshev semi-iterative scheme:
$\widehat{z}_+ = \widehat{z} + \eta (\widehat{z} - \widehat{z}_{\mathrm{prev}}) + \nu v -
\widehat{\nu} D_U A \widehat{z}$. -/
def stragglerChebyshevStep [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : Finset ι) (z_curr z_prev : ι → ℝ) : ι → ℝ :=
  z_curr + η • (z_curr - z_prev) + ν • v -
    ν_hat • ((rowSelectionMatrix (R := ℝ) U * A) *ᵥ z_curr)

/-- Definitional unfolding of `stragglerChebyshevStep`. -/
theorem stragglerChebyshevStep_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : Finset ι) (z_curr z_prev : ι → ℝ) :
    stragglerChebyshevStep A η ν_hat ν v U z_curr z_prev =
      z_curr + η • (z_curr - z_prev) + ν • v -
        ν_hat • ((rowSelectionMatrix (R := ℝ) U * A) *ᵥ z_curr) := by rfl

/-- Equivalent formulation of `stragglerChebyshevStep` in terms of `partialMatVec`. -/
theorem stragglerChebyshevStep_eq_partialMatVec [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (η ν_hat ν : ℝ) (v : ι → ℝ) (U : Finset ι) (z_curr z_prev : ι → ℝ) :
    stragglerChebyshevStep A η ν_hat ν v U z_curr z_prev =
      z_curr + η • (z_curr - z_prev) + ν • v - ν_hat • partialMatVec A U z_curr := by
  rw [stragglerChebyshevStep_def, partialMatVec_eq_rowSelectionMatrix_mulVec]

/-- Full-observation specialization (`U = Finset.univ`, $\widehat{\nu} = \nu$). -/
@[simp, grind =]
theorem stragglerChebyshevStep_univ [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν : ℝ) (v z_curr z_prev : ι → ℝ) :
    stragglerChebyshevStep A η ν ν v Finset.univ z_curr z_prev =
      classicalChebyshevStep A η ν v z_curr z_prev := by
  rw [stragglerChebyshevStep_def, rowSelectionMatrix_univ, Matrix.one_mul,
    classicalChebyshevStep_eq_add_sub]

/-- Classical $2 \times 2$ block Chebyshev companion matrix
$C = \begin{bmatrix} (1 + \eta) I - \nu A & -\eta I \\ I & 0 \end{bmatrix}$ on `ι ⊕ ι`. -/
def chebyshevBlockMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) (η ν : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks ((1 + η) • 1 - ν • A) (-η • 1) 1 0

/-- Definitional unfolding of `chebyshevBlockMatrix`. -/
theorem chebyshevBlockMatrix_def [DecidableEq ι] (A : Matrix ι ι ℝ) (η ν : ℝ) :
    chebyshevBlockMatrix A η ν = Matrix.fromBlocks ((1 + η) • 1 - ν • A) (-η • 1) 1 0 := by rfl

/-- Straggler-tolerant $2 \times 2$ block Chebyshev companion matrix
$\widehat{C}_U = \begin{bmatrix} (1 + \eta) I - \widehat{\nu} D_U A & -\eta I \\ I & 0
\end{bmatrix}$ on `ι ⊕ ι`. -/
def stragglerChebyshevBlockMatrix [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat : ℝ) (U : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks ((1 + η) • 1 - ν_hat • (rowSelectionMatrix (R := ℝ) U * A)) (-η • 1) 1 0

/-- Definitional unfolding of `stragglerChebyshevBlockMatrix`. -/
theorem stragglerChebyshevBlockMatrix_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat : ℝ) (U : Finset ι) :
    stragglerChebyshevBlockMatrix A η ν_hat U =
      Matrix.fromBlocks
        ((1 + η) • 1 - ν_hat • (rowSelectionMatrix (R := ℝ) U * A)) (-η • 1) 1 0 := by rfl

/-- Full-observation specialization (`U = Finset.univ`) of `stragglerChebyshevBlockMatrix`. -/
@[simp, grind =]
theorem stragglerChebyshevBlockMatrix_univ [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν : ℝ) :
    stragglerChebyshevBlockMatrix A η ν Finset.univ = chebyshevBlockMatrix A η ν := by
  rw [stragglerChebyshevBlockMatrix_def, rowSelectionMatrix_univ, Matrix.one_mul,
    chebyshevBlockMatrix_def]

/-- Block right-hand side vector $b = \begin{bmatrix} \nu v \\ 0 \end{bmatrix}$ on `ι ⊕ ι`. -/
def chebyshevBlockRhs (ν : ℝ) (v : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (ν • v) 0

/-- Definitional unfolding of `chebyshevBlockRhs`. -/
theorem chebyshevBlockRhs_def (ν : ℝ) (v : ι → ℝ) :
    chebyshevBlockRhs ν v = Sum.elim (ν • v) 0 := by rfl

@[simp, grind =]
theorem chebyshevBlockRhs_inl (ν : ℝ) (v : ι → ℝ) (i : ι) :
    chebyshevBlockRhs ν v (Sum.inl i) = ν * v i := by rfl

@[simp, grind =]
theorem chebyshevBlockRhs_inr (ν : ℝ) (v : ι → ℝ) (i : ι) :
    chebyshevBlockRhs ν v (Sum.inr i) = 0 := by rfl

/-- Classical $2 \times 2$ block Chebyshev iterate $d_m = C d_{m-1} + b$ starting from $d_0$. -/
def classicalChebyshevBlockIter [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν : ℝ) (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) : ι ⊕ ι → ℝ :=
  affineMatrixIter (fun _ ↦ chebyshevBlockMatrix A η ν) (chebyshevBlockRhs ν v) d₀ m

/-- Definitional unfolding of `classicalChebyshevBlockIter`. -/
theorem classicalChebyshevBlockIter_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν : ℝ) (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    classicalChebyshevBlockIter A η ν v d₀ m =
      affineMatrixIter (fun _ ↦ chebyshevBlockMatrix A η ν) (chebyshevBlockRhs ν v) d₀ m := by rfl

@[simp, grind =]
theorem classicalChebyshevBlockIter_zero [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν : ℝ) (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) :
    classicalChebyshevBlockIter A η ν v d₀ 0 = d₀ := by
  rw [classicalChebyshevBlockIter_def, affineMatrixIter_zero]

@[simp, grind =]
theorem classicalChebyshevBlockIter_succ [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν : ℝ) (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    classicalChebyshevBlockIter A η ν v d₀ (m + 1) =
      chebyshevBlockMatrix A η ν *ᵥ classicalChebyshevBlockIter A η ν v d₀ m +
        chebyshevBlockRhs ν v := by
  rw [classicalChebyshevBlockIter_def, affineMatrixIter_succ, ← classicalChebyshevBlockIter_def]

/-- Straggler-tolerant $2 \times 2$ block Chebyshev iterate
$\widehat{d}_m = \widehat{C}_m \widehat{d}_{m-1} + b$ driven by row-subset sequence `U`. -/
def stragglerChebyshevBlockIter [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) : ι ⊕ ι → ℝ :=
  affineMatrixIter (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (U i))
    (chebyshevBlockRhs ν v) d₀ m

/-- Definitional unfolding of `stragglerChebyshevBlockIter`. -/
theorem stragglerChebyshevBlockIter_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m =
      affineMatrixIter (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (U i))
        (chebyshevBlockRhs ν v) d₀ m := by rfl

@[simp, grind =]
theorem stragglerChebyshevBlockIter_zero [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι) (d₀ : ι ⊕ ι → ℝ) :
    stragglerChebyshevBlockIter A η ν_hat ν v U d₀ 0 = d₀ := by
  rw [stragglerChebyshevBlockIter_def, affineMatrixIter_zero]

@[simp, grind =]
theorem stragglerChebyshevBlockIter_succ [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    stragglerChebyshevBlockIter A η ν_hat ν v U d₀ (m + 1) =
      stragglerChebyshevBlockMatrix A η ν_hat (U m) *ᵥ
        stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m + chebyshevBlockRhs ν v := by
  rw [stragglerChebyshevBlockIter_def, affineMatrixIter_succ, ← stragglerChebyshevBlockIter_def]

/-- Top-block projection of `classicalChebyshevBlockIter` satisfies `classicalChebyshevStep`. -/
theorem classicalChebyshevBlockIter_succ_comp_inl [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (η ν : ℝ) (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    classicalChebyshevBlockIter A η ν v d₀ (m + 1) ∘ Sum.inl =
      classicalChebyshevStep A η ν v (classicalChebyshevBlockIter A η ν v d₀ m ∘ Sum.inl)
        (classicalChebyshevBlockIter A η ν v d₀ m ∘ Sum.inr) := by
  rw [classicalChebyshevBlockIter_succ]; set d := classicalChebyshevBlockIter A η ν v d₀ m
  rw [chebyshevBlockMatrix_def, chebyshevBlockRhs_def, ← Sum.elim_comp_inl_inr d,
    Matrix.fromBlocks_mulVec]
  ext i
  simp only [Function.comp_apply, Pi.add_apply, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, classicalChebyshevStep_def,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bottom-block projection of `classicalChebyshevBlockIter` shifts the previous top block. -/
theorem classicalChebyshevBlockIter_succ_comp_inr [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (η ν : ℝ) (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    classicalChebyshevBlockIter A η ν v d₀ (m + 1) ∘ Sum.inr =
      classicalChebyshevBlockIter A η ν v d₀ m ∘ Sum.inl := by
  rw [classicalChebyshevBlockIter_succ]; set d := classicalChebyshevBlockIter A η ν v d₀ m
  rw [chebyshevBlockMatrix_def, chebyshevBlockRhs_def, ← Sum.elim_comp_inl_inr d,
    Matrix.fromBlocks_mulVec]; ext i; simp

/-- Top-block projection of `stragglerChebyshevBlockIter` satisfies `stragglerChebyshevStep`. -/
theorem stragglerChebyshevBlockIter_succ_comp_inl [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι)
    (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    stragglerChebyshevBlockIter A η ν_hat ν v U d₀ (m + 1) ∘ Sum.inl =
      stragglerChebyshevStep A η ν_hat ν v (U m)
        (stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m ∘ Sum.inl)
        (stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m ∘ Sum.inr) := by
  rw [stragglerChebyshevBlockIter_succ]; set d := stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m
  rw [stragglerChebyshevBlockMatrix_def, chebyshevBlockRhs_def, ← Sum.elim_comp_inl_inr d,
    Matrix.fromBlocks_mulVec]
  ext i
  simp only [Function.comp_apply, Pi.add_apply, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, stragglerChebyshevStep_def,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bottom-block projection of `stragglerChebyshevBlockIter` shifts the previous top block. -/
theorem stragglerChebyshevBlockIter_succ_comp_inr [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι)
    (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    stragglerChebyshevBlockIter A η ν_hat ν v U d₀ (m + 1) ∘ Sum.inr =
      stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m ∘ Sum.inl := by
  rw [stragglerChebyshevBlockIter_succ]; set d := stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m
  rw [stragglerChebyshevBlockMatrix_def, chebyshevBlockRhs_def, ← Sum.elim_comp_inl_inr d,
    Matrix.fromBlocks_mulVec]; ext i; simp

/-- On any nonempty index type, `chebyshevBlockMatrix A η ν` is non-symmetric for $\eta \neq -1$. -/
theorem not_isSymm_chebyshevBlockMatrix [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {η : ℝ} (hη : η ≠ -1) (ν : ℝ) :
    ¬ (chebyshevBlockMatrix A η ν).IsSymm := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; intro hSymm
  have hentry := congr_fun (congr_fun hSymm (Sum.inr i₀)) (Sum.inl i₀)
  simp only [Matrix.transpose_apply, chebyshevBlockMatrix_def, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    at hentry
  exact hη (by linarith)

/-- For $0 < \alpha < \beta$, `chebyshevBlockMatrix A (chebyshevEta α β) ν` is non-symmetric. -/
theorem not_isSymm_chebyshevBlockMatrix_of_pos [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (ν : ℝ) :
    ¬ (chebyshevBlockMatrix A (chebyshevEta α β) ν).IsSymm := by
  have hpos := chebyshevEta_pos hα hαβ; exact not_isSymm_chebyshevBlockMatrix A (by linarith) ν

/-- On any nonempty index type, `stragglerChebyshevBlockMatrix A η ν_hat U` is non-symmetric for
$\eta \neq -1$. -/
theorem not_isSymm_stragglerChebyshevBlockMatrix [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {η : ℝ} (hη : η ≠ -1) (ν_hat : ℝ) (U : Finset ι) :
    ¬ (stragglerChebyshevBlockMatrix A η ν_hat U).IsSymm := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; intro hSymm
  have hentry := congr_fun (congr_fun hSymm (Sum.inr i₀)) (Sum.inl i₀)
  simp only [Matrix.transpose_apply, stragglerChebyshevBlockMatrix_def, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    at hentry
  exact hη (by linarith)

end ChebyshevRecurrences

section UnbiasedBlockIteration

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Closed-form expansion $d_m = C^m d_0 + \left(\sum_{k=0}^{m-1} C^k\right) b$. -/
theorem classicalChebyshevBlockIter_eq_pow_add_sum (A : Matrix ι ι ℝ) (η ν : ℝ)
    (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    classicalChebyshevBlockIter A η ν v d₀ m =
      (chebyshevBlockMatrix A η ν ^ m) *ᵥ d₀ +
        (∑ k ∈ Finset.range m, chebyshevBlockMatrix A η ν ^ k) *ᵥ chebyshevBlockRhs ν v := by
  rw [classicalChebyshevBlockIter_def, affineMatrixIter_const_eq_pow_add_sum]

/-- Closed-form expansion of `stragglerChebyshevBlockIter` via right-to-left products `revProd`. -/
theorem stragglerChebyshevBlockIter_eq_revProd_add_sum (A : Matrix ι ι ℝ)
    (η ν_hat ν : ℝ) (v : ι → ℝ) (U : ℕ → Finset ι) (d₀ : ι ⊕ ι → ℝ) (m : ℕ) :
    stragglerChebyshevBlockIter A η ν_hat ν v U d₀ m =
      revProd (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (U i)) 0 m *ᵥ d₀ +
        (∑ k ∈ Finset.range m,
          revProd (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (U i)) (m - k) k) *ᵥ
          chebyshevBlockRhs ν v := by
  rw [stragglerChebyshevBlockIter_def, affineMatrixIter_eq_revProd_add_sum]

/-- Symmetric positive-definite $2 \times 2$ counterexample distinguishing the two-step straggler
Chebyshev block iterate ($\widehat{C}_1 \widehat{C}_0$) from the left-to-right product
$\widehat{C}_0 \widehat{C}_1$. -/
theorem stragglerChebyshevBlockIter_two_ne_leftToRight_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 2]
    let α : ℝ := 1; let β : ℝ := 2
    let η : ℝ := chebyshevEta α β; let ν : ℝ := chebyshevNu α β; let ν_hat : ℝ := 2 * ν
    let U : ℕ → Finset (Fin 2) := fun i ↦ if i = 0 then {0} else {1}
    let v : Fin 2 → ℝ := 0; let d₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![(1 : ℝ), 0] ![0, 0]
    A.PosDef ∧ (0 < α ∧ α < β) ∧ spectrum ℝ A ⊆ Set.Icc α β ∧
      stragglerChebyshevBlockIter A η ν_hat ν v U d₀ 2 ≠
        (stragglerChebyshevBlockMatrix A η ν_hat (U 0) *
          stragglerChebyshevBlockMatrix A η ν_hat (U 1)) *ᵥ d₀ +
          (stragglerChebyshevBlockMatrix A η ν_hat (U 1) + 1) *ᵥ chebyshevBlockRhs ν v := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 2]
  set η : ℝ := chebyshevEta 1 2; set ν : ℝ := chebyshevNu 1 2; set ν_hat : ℝ := 2 * ν
  set U : ℕ → Finset (Fin 2) := fun i ↦ if i = 0 then {0} else {1}
  set d₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![(1 : ℝ), 0] ![0, 0]
  refine ⟨Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    ⟨zero_lt_one, one_lt_two⟩, fun r hr ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨u, hu_ne, hAu⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu_ne (by ext i; fin_cases i <;> assumption)
      have h1 := congr_fun hAu 1
      simp only [A, Matrix.mulVec_diagonal, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h1
      have hr2 : r = 2 := mul_right_cancel₀ hu1 h1.symm; rw [hr2]; exact ⟨by norm_num, by norm_num⟩
    · have h0 := congr_fun hAu 0
      simp only [A, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        one_mul] at h0
      have hr1 : r = 1 := mul_right_cancel₀ hu0 (by linarith)
      rw [hr1]; exact ⟨by norm_num, by norm_num⟩
  · have hcoord := congr_fun heq (Sum.inr 0)
    have hν_pos : 0 < ν := chebyshevNu_pos zero_lt_one one_lt_two
    have hrhs_zero : chebyshevBlockRhs ν (0 : Fin 2 → ℝ) = 0 := by ext x; cases x <;> simp
    have hlhs : stragglerChebyshevBlockIter A η ν_hat ν (0 : Fin 2 → ℝ) U d₀ 2 (Sum.inr 0) =
        1 + η - ν_hat := by
      have hstep2 := congr_fun
        (stragglerChebyshevBlockIter_succ_comp_inr A η ν_hat ν (0 : Fin 2 → ℝ) U d₀ 1) 0
      have hstep1 := congr_fun
        (stragglerChebyshevBlockIter_succ_comp_inl A η ν_hat ν (0 : Fin 2 → ℝ) U d₀ 0) 0
      simp only [Function.comp_apply, stragglerChebyshevBlockIter_zero] at hstep2 hstep1
      rw [hstep2, hstep1]
      simp [stragglerChebyshevStep_def, U, d₀, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hrhs : (((stragglerChebyshevBlockMatrix A η ν_hat (U 0) *
          stragglerChebyshevBlockMatrix A η ν_hat (U 1)) *ᵥ d₀ +
          (stragglerChebyshevBlockMatrix A η ν_hat (U 1) + 1) *ᵥ
            chebyshevBlockRhs ν (0 : Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ)) (Sum.inr 0) = 1 + η := by
      rw [hrhs_zero, Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec]
      have hw : stragglerChebyshevBlockMatrix A η ν_hat (U 1) *ᵥ d₀ =
          Sum.elim ![1 + η, 0] ![1, 0] := by
        rw [stragglerChebyshevBlockMatrix_def, Matrix.fromBlocks_mulVec]
        ext x; rcases x with i | i <;> fin_cases i <;>
          simp [U, d₀, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hw, stragglerChebyshevBlockMatrix_def, Matrix.fromBlocks_mulVec]; simp
    rw [hlhs, hrhs] at hcoord; dsimp only [ν_hat] at hcoord; linarith

private noncomputable def fromBlocksTopLeftCLM :
    Matrix ι ι ℝ →L[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ Matrix.fromBlocks X 0 0 0
      map_add' := fun X Y ↦ by ext r c; rcases r with i | i <;> rcases c with j | j <;> simp
      map_smul' := fun c X ↦ by ext r s; rcases r with i | i <;> rcases s with j | j <;> simp }

private lemma stragglerChebyshevBlockMatrix_eq_sub_topLeft (A : Matrix ι ι ℝ)
    (η ν_hat : ℝ) (U : Finset ι) :
    stragglerChebyshevBlockMatrix A η ν_hat U =
      Matrix.fromBlocks ((1 + η) • 1) (-η • 1) 1 0 -
        ν_hat • fromBlocksTopLeftCLM (rowSelectionMatrix (R := ℝ) U * A) := by
  ext r c; rcases r with i | i <;> rcases c with j | j <;>
    simp [stragglerChebyshevBlockMatrix_def, fromBlocksTopLeftCLM]

/-- Integrability of the random Chebyshev block matrix $\widehat{C}_{S(\omega_0)}$. -/
theorem IsCondUniformSubset.integrable_stragglerChebyshevBlockMatrix [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S)
    (A : Matrix ι ι ℝ) (η ν_hat : ℝ) :
    Integrable (fun ω₀ ↦ stragglerChebyshevBlockMatrix A η ν_hat (S ω₀)) μ := by
  simp_rw [stragglerChebyshevBlockMatrix_eq_sub_topLeft]
  exact (integrable_const _).sub
    ((fromBlocksTopLeftCLM.integrable_comp (h.integrable_rowSelectionMatrix.mul_const A)).smul
      ν_hat)

/-- Expectation of the random Chebyshev block matrix for arbitrary $\widehat{\nu}$. -/
theorem IsCondUniformSubset.integral_stragglerChebyshevBlockMatrix [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S)
    (A : Matrix ι ι ℝ) (η ν_hat : ℝ) :
    ∫ ω₀, stragglerChebyshevBlockMatrix A η ν_hat (S ω₀) ∂μ =
      chebyshevBlockMatrix A η (((∫ ω₀, (T ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ν_hat) := by
  have hint_prod : Integrable (fun ω₀ ↦ rowSelectionMatrix (R := ℝ) (S ω₀) * A) μ :=
    h.integrable_rowSelectionMatrix.mul_const A
  have hint_clm := fromBlocksTopLeftCLM.integrable_comp hint_prod
  have hclm_int : ∫ ω₀, fromBlocksTopLeftCLM (rowSelectionMatrix (R := ℝ) (S ω₀) * A) ∂μ =
      fromBlocksTopLeftCLM (∫ ω₀, rowSelectionMatrix (R := ℝ) (S ω₀) * A ∂μ) :=
    fromBlocksTopLeftCLM.integral_comp_comm hint_prod
  have hmul : ∫ ω₀, rowSelectionMatrix (R := ℝ) (S ω₀) * A ∂μ =
      (∫ ω₀, rowSelectionMatrix (R := ℝ) (S ω₀) ∂μ) * A := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip A).integral_comp_comm
        h.integrable_rowSelectionMatrix
  simp_rw [stragglerChebyshevBlockMatrix_eq_sub_topLeft]
  have hsub := integral_sub
    (f := fun _ : Ω ↦ Matrix.fromBlocks ((1 + η) • (1 : Matrix ι ι ℝ)) (-η • 1) 1 0)
    (g := fun ω₀ ↦ ν_hat • fromBlocksTopLeftCLM (rowSelectionMatrix (R := ℝ) (S ω₀) * A))
    (integrable_const _) (hint_clm.smul ν_hat)
  simp only [integral_const, probReal_univ, one_smul, integral_smul] at hsub
  rw [hsub, hclm_int, hmul, h.integral_rowSelectionMatrix, smul_mul_assoc, Matrix.one_mul]
  ext r c; rcases r with i | i <;> rcases c with j | j <;>
    simp [chebyshevBlockMatrix_def, fromBlocksTopLeftCLM]
  ring

/-- Unbiased block operator identity: when $\widehat{\nu} = \frac{N}{\mathbb{E}[T]} \nu$,
$\mathbb{E}[\widehat{C}_S] = C$. -/
theorem IsCondUniformSubset.integral_stragglerChebyshevBlockMatrix_eq [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S)
    (A : Matrix ι ι ℝ) (η ν : ℝ) :
    ∫ ω₀, stragglerChebyshevBlockMatrix A η
        (((Fintype.card ι : ℝ) / ∫ ω', (T ω' : ℝ) ∂μ) * ν) (S ω₀) ∂μ =
      chebyshevBlockMatrix A η ν := by
  have hne_N : (Fintype.card ι : ℝ) ≠ 0 := by
    have := h.nonempty; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne_T : ∫ ω', (T ω' : ℝ) ∂μ ≠ 0 := h.integral_T_pos.ne'
  rw [h.integral_stragglerChebyshevBlockMatrix]; congr 1; field_simp

private lemma integrable_revProd_stragglerChebyshevBlockMatrix [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (A : Matrix ι ι ℝ) (η ν_hat : ℝ) (j k : ℕ) :
    Integrable
      (fun ω₀ ↦ revProd (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (S i ω₀)) j k) μ :=
  integrable_matrixRevProd_of_iIndepFun
    (hIndep.comp (fun _ U ↦ stragglerChebyshevBlockMatrix A η ν_hat U)
      (fun _ ↦ Measurable.of_discrete))
    (fun i ↦ (Measurable.of_discrete
      (f := fun U : Finset ι ↦ stragglerChebyshevBlockMatrix A η ν_hat U)).comp
      (hModel i).measurable_S)
    (fun i ↦ (hModel i).integrable_stragglerChebyshevBlockMatrix A η ν_hat) j k

/-- Integrability of the straggler-tolerant Chebyshev block iterate $\widehat{d}_m$. -/
theorem integrable_stragglerChebyshevBlockIter [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (A : Matrix ι ι ℝ) (η ν_hat ν : ℝ) (v : ι → ℝ) (f : ι ⊕ ι → ℝ) (m : ℕ) :
    Integrable (fun ω₀ ↦ stragglerChebyshevBlockIter A η ν_hat ν v (fun i ↦ S i ω₀) f m) μ := by
  simp_rw [stragglerChebyshevBlockIter_eq_revProd_add_sum]
  have hint1 : Integrable (fun ω₀ ↦
      revProd (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (S i ω₀)) 0 m *ᵥ f) μ := by
    simpa only [matrixMulVecCLM_apply] using (matrixMulVecCLM f).integrable_comp
      (integrable_revProd_stragglerChebyshevBlockMatrix hModel hIndep A η ν_hat 0 m)
  have hint2 : Integrable (fun ω₀ ↦
      (∑ k ∈ Finset.range m,
        revProd (fun i ↦ stragglerChebyshevBlockMatrix A η ν_hat (S i ω₀)) (m - k) k) *ᵥ
        chebyshevBlockRhs ν v) μ := by
    simpa only [matrixMulVecCLM_apply] using
      (matrixMulVecCLM (chebyshevBlockRhs ν v)).integrable_comp (integrable_finsetSum _ fun k _ ↦
        integrable_revProd_stragglerChebyshevBlockMatrix hModel hIndep A η ν_hat (m - k) k)
  exact hint1.add hint2

/-- Unbiasedness of the straggler-tolerant Chebyshev block iterate: when
$\widehat{\nu} = \frac{N}{\mathbb{E}[T_0]} \nu$ and $\mathbb{E}[T_i] = \mathbb{E}[T_0]$,
$\mathbb{E}[\widehat{d}_m] = d_m$ for every common initial state $f \in \mathbb{R}^{2N}$. -/
theorem integral_stragglerChebyshevBlockIter_eq [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (η ν : ℝ) (v : ι → ℝ) (f : ι ⊕ ι → ℝ) (m : ℕ) :
    let ν_hat := ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ν
    ∫ ω₀, stragglerChebyshevBlockIter A η ν_hat ν v (fun i ↦ S i ω₀) f m ∂μ =
      classicalChebyshevBlockIter A η ν v f m := by
  intro ν_hat
  let M : ℕ → Ω → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    fun i ω₀ ↦ stragglerChebyshevBlockMatrix A η ν_hat (S i ω₀)
  have hMeasM : ∀ i, Measurable (M i) := fun i ↦
    (Measurable.of_discrete
      (f := fun U : Finset ι ↦ stragglerChebyshevBlockMatrix A η ν_hat U)).comp
      (hModel i).measurable_S
  have hIndepM : iIndepFun M μ :=
    hIndep.comp (fun _ U ↦ stragglerChebyshevBlockMatrix A η ν_hat U)
      (fun _ ↦ Measurable.of_discrete)
  have hIntM : ∀ i, Integrable (M i) μ := fun i ↦
    (hModel i).integrable_stragglerChebyshevBlockMatrix A η ν_hat
  have hMeanM : ∀ i, ∫ ω₀, M i ω₀ ∂μ = chebyshevBlockMatrix A η ν := fun i ↦ by
    dsimp only [M, ν_hat]; rw [← hMeanT i]
    exact (hModel i).integral_stragglerChebyshevBlockMatrix_eq A η ν
  have hint_lead := integrable_revProd_stragglerChebyshevBlockMatrix hModel hIndep A η ν_hat 0 m
  have hint_term : ∀ k ∈ Finset.range m,
      Integrable (fun ω₀ ↦ revProd (fun i ↦ M i ω₀) (m - k) k) μ := fun k _ ↦
    integrable_revProd_stragglerChebyshevBlockMatrix hModel hIndep A η ν_hat (m - k) k
  have hint_sum := integrable_finsetSum _ hint_term
  have hint1 : Integrable (fun ω₀ ↦ revProd (fun i ↦ M i ω₀) 0 m *ᵥ f) μ := by
    simpa only [matrixMulVecCLM_apply] using (matrixMulVecCLM f).integrable_comp hint_lead
  have hint2 : Integrable (fun ω₀ ↦
      (∑ k ∈ Finset.range m, revProd (fun i ↦ M i ω₀) (m - k) k) *ᵥ chebyshevBlockRhs ν v) μ := by
    simpa only [matrixMulVecCLM_apply] using
      (matrixMulVecCLM (chebyshevBlockRhs ν v)).integrable_comp hint_sum
  simp_rw [stragglerChebyshevBlockIter_eq_revProd_add_sum]
  rw [integral_add hint1 hint2, ← integral_matrix_mulVec hint_lead f,
    ← integral_matrix_mulVec hint_sum (chebyshevBlockRhs ν v),
    integral_matrixRevProd_const_of_iIndepFun hIndepM hMeasM hIntM hMeanM 0 m,
    integral_finsetSum _ hint_term]
  have hsum_eq : (∑ k ∈ Finset.range m, ∫ ω₀, revProd (fun i ↦ M i ω₀) (m - k) k ∂μ) =
      ∑ k ∈ Finset.range m, chebyshevBlockMatrix A η ν ^ k :=
    Finset.sum_congr rfl fun k _ ↦
      integral_matrixRevProd_const_of_iIndepFun hIndepM hMeasM hIntM hMeanM (m - k) k
  rw [hsum_eq, ← classicalChebyshevBlockIter_eq_pow_add_sum]

/-- Identically distributed cardinality specialization of
`integral_stragglerChebyshevBlockIter_eq`. -/
theorem integral_stragglerChebyshevBlockIter_eq_of_identDistrib [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hIdent : ∀ i, IdentDistrib (T i) (T 0) μ μ)
    (A : Matrix ι ι ℝ) (η ν : ℝ) (v : ι → ℝ) (f : ι ⊕ ι → ℝ) (m : ℕ) :
    let ν_hat := ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ν
    ∫ ω₀, stragglerChebyshevBlockIter A η ν_hat ν v (fun i ↦ S i ω₀) f m ∂μ =
      classicalChebyshevBlockIter A η ν v f m := by
  refine integral_stragglerChebyshevBlockIter_eq hModel hIndep (fun i ↦ ?_) A η ν v f m
  simpa only [Function.comp_apply] using
    ((hIdent i).comp (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ)))).integral_eq

end UnbiasedBlockIteration

end Papers.arxiv_2407_01098
