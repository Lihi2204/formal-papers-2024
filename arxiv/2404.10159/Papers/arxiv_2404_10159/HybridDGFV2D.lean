module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.HybridDGFV2DProjections
public import Papers.arxiv_2404_10159.HybridDGFV1D

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hybrid DG/FV Method in 2D Plane-Parallel Geometry: Traces, Fluxes, and Appendix B Notes

Formalizes Sections 4--5 of Appendix B (`sec:appx`, `appendix.tex:411-560`) of `arXiv:2404.10159v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **2D Traces, Jumps, Averages & Fromm Reconstruction**: `\eqref{eq:trace_dg_2d}` for $\ell = 0$,
   Fromm edge traces `\eqref{eq:fromm_2d_1}` and 6-point stencils `\eqref{eq:fromm_2d}` for
   $\ell > 0$, and periodic interface compatibility.
2. **Weighted Symmetrization & Spectral $|\mathbf{B}^{(1)}|$, $|\mathbf{B}^{(3)}|$**:
   `symmReducedMatB1`, `isSymm_symmReducedMatB1`, `absReducedMatB1`, `absReducedMatB3`, and explicit
   formulas in $P_1$.
3. **2D Mixed Scheme and Periodic Conservation**:
   `IsHybrid2DSolution` (repairing $\mathbf{B}^{(2)} \mapsto \mathbf{B}^{(3)}$ and
   $\mathbf{D}^{(1)} \mapsto \mathbf{D}^{(3)}$ at `appendix.tex:457,466,474`), exact reduction
   canceling cross-flux volume terms (`isHybrid2DSolution_iff_simplified`), and periodic global
   conservation (`repairedHybrid2D_conservation`). See `HybridDGFV2DAnalysis.lean` for the
   $2 \times 2$ uniqueness witness and formal Appendix B discrepancy theorems.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

/-! ### Section 4: 2D Traces, Jumps, Averages, and Fromm Reconstruction -/

section Fromm2DAndTraces

private lemma fin_two_eq_one_add_one (M : ℕ) [NeZero M] : (2 : Fin M) = 1 + 1 :=
  Fin.ext (by change (2 : ℕ) % M = ((1 : ℕ) % M + (1 : ℕ) % M) % M; rw [← Nat.add_mod])

/-- 2D Fromm left vertical-edge value $u^-_{\ell, i+1/2, j}(\eta_j)$ (`\eqref{eq:fromm_2d_1}`,
`appendix.tex:522-523`). -/
def frommXMinus2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) : ℝ :=
  u i j + (u (i + 1) j - u (i - 1) j) / 4 + ((u i (j + 1) - u i (j - 1)) / 4) * eta

/-- 2D Fromm right vertical-edge value $u^+_{\ell, i+1/2, j}(\eta_j)$ (`\eqref{eq:fromm_2d_1}`,
`appendix.tex:526-528`). -/
def frommXPlus2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) : ℝ :=
  u (i + 1) j - (u (i + 2) j - u i j) / 4 +
    ((u (i + 1) (j + 1) - u (i + 1) (j - 1)) / 4) * eta

/-- 2D Fromm vertical-edge average $\avg{u_\ell}_{i+1/2, j}(\eta_j)$. -/
def frommXAvg2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) : ℝ :=
  (frommXPlus2D u i j eta + frommXMinus2D u i j eta) / 2

/-- 2D Fromm right vertical-edge jump $[\![u_\ell]\!]_{i+1/2, j}(\eta_j)$. -/
def frommXJumpRight2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) : ℝ :=
  frommXPlus2D u i j eta - frommXMinus2D u i j eta

/-- 2D Fromm left vertical-edge jump $[\![u_\ell]\!]_{i-1/2, j}(\eta_j)$ oriented
outward-minus-inward for cell $(i, j)$. -/
def frommXJumpLeft2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) : ℝ :=
  frommXMinus2D u (i - 1) j eta - frommXPlus2D u (i - 1) j eta

/-- 2D Fromm bottom horizontal-edge value $u^-_{\ell, i, j+1/2}(\xi_i)$ (`\eqref{eq:fromm_2d_1}`,
`appendix.tex:530-531`). -/
def frommZMinus2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) : ℝ :=
  u i j + ((u (i + 1) j - u (i - 1) j) / 4) * xi + (u i (j + 1) - u i (j - 1)) / 4

/-- 2D Fromm top horizontal-edge value $u^+_{\ell, i, j+1/2}(\xi_i)$ (`\eqref{eq:fromm_2d_1}`,
`appendix.tex:533-534`). -/
def frommZPlus2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) : ℝ :=
  u i (j + 1) + ((u (i + 1) (j + 1) - u (i - 1) (j + 1)) / 4) * xi -
    (u i (j + 2) - u i j) / 4

/-- 2D Fromm horizontal-edge average $\avg{u_\ell}_{i, j+1/2}(\xi_i)$. -/
def frommZAvg2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) : ℝ :=
  (frommZPlus2D u i j xi + frommZMinus2D u i j xi) / 2

/-- 2D Fromm top horizontal-edge jump $[\![u_\ell]\!]_{i, j+1/2}(\xi_i)$. -/
def frommZJumpRight2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) : ℝ :=
  frommZPlus2D u i j xi - frommZMinus2D u i j xi

/-- 2D Fromm bottom horizontal-edge jump $[\![u_\ell]\!]_{i, j-1/2}(\xi_i)$ oriented
outward-minus-inward for cell $(i, j)$. -/
def frommZJumpLeft2D {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) : ℝ :=
  frommZMinus2D u i (j - 1) xi - frommZPlus2D u i (j - 1) xi

lemma frommXMinus2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXMinus2D u i j eta =
      u i j + (u (i + 1) j - u (i - 1) j) / 4 + ((u i (j + 1) - u i (j - 1)) / 4) * eta := by rfl

lemma frommXPlus2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXPlus2D u i j eta = u (i + 1) j - (u (i + 2) j - u i j) / 4 +
      ((u (i + 1) (j + 1) - u (i + 1) (j - 1)) / 4) * eta := by rfl

lemma frommXAvg2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXAvg2D u i j eta = (frommXPlus2D u i j eta + frommXMinus2D u i j eta) / 2 := by rfl

lemma frommXJumpRight2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXJumpRight2D u i j eta = frommXPlus2D u i j eta - frommXMinus2D u i j eta := by rfl

lemma frommXJumpLeft2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXJumpLeft2D u i j eta =
      frommXMinus2D u (i - 1) j eta - frommXPlus2D u (i - 1) j eta := by rfl

lemma frommZMinus2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZMinus2D u i j xi =
      u i j + ((u (i + 1) j - u (i - 1) j) / 4) * xi + (u i (j + 1) - u i (j - 1)) / 4 := by rfl

lemma frommZPlus2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZPlus2D u i j xi = u i (j + 1) +
      ((u (i + 1) (j + 1) - u (i - 1) (j + 1)) / 4) * xi - (u i (j + 2) - u i j) / 4 := by rfl

lemma frommZAvg2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZAvg2D u i j xi = (frommZPlus2D u i j xi + frommZMinus2D u i j xi) / 2 := by rfl

lemma frommZJumpRight2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZJumpRight2D u i j xi = frommZPlus2D u i j xi - frommZMinus2D u i j xi := by rfl

lemma frommZJumpLeft2D_def {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZJumpLeft2D u i j xi =
      frommZMinus2D u i (j - 1) xi - frommZPlus2D u i (j - 1) xi := by rfl

/-- Exact 6-point stencil `\eqref{eq:fromm_2d}` (`appendix.tex:546-547`) for `frommXAvg2D`. -/
theorem frommXAvg2D_eq {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXAvg2D u i j eta =
      (-u (i + 2) j + 5 * u (i + 1) j + 5 * u i j - u (i - 1) j) / 8 +
        ((u (i + 1) (j + 1) + u i (j + 1) - u (i + 1) (j - 1) - u i (j - 1)) / 8) * eta := by
  rw [frommXAvg2D_def, frommXPlus2D_def, frommXMinus2D_def]; ring

/-- Exact 6-point stencil `\eqref{eq:fromm_2d}` (`appendix.tex:540-541`) for `frommXJumpRight2D`. -/
theorem frommXJumpRight2D_eq {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXJumpRight2D u i j eta =
      (-u (i + 2) j + 3 * u (i + 1) j - 3 * u i j + u (i - 1) j) / 4 +
        ((u (i + 1) (j + 1) - u i (j + 1) - u (i + 1) (j - 1) + u i (j - 1)) / 4) * eta := by
  rw [frommXJumpRight2D_def, frommXPlus2D_def, frommXMinus2D_def]; ring

/-- Antisymmetry `frommXJumpLeft2D u i j eta = -frommXJumpRight2D u (i - 1) j eta`. -/
theorem frommXJumpLeft2D_eq_neg {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z]
    (u : Fin M_x → Fin M_z → ℝ) (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXJumpLeft2D u i j eta = -frommXJumpRight2D u (i - 1) j eta := by
  rw [frommXJumpLeft2D_def, frommXJumpRight2D_def]; ring

/-- Exact 6-point stencil `\eqref{eq:fromm_2d}` (`appendix.tex:543-544`) for `frommXJumpLeft2D`. -/
theorem frommXJumpLeft2D_eq {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (eta : ℝ) :
    frommXJumpLeft2D u i j eta =
      (u (i + 1) j - 3 * u i j + 3 * u (i - 1) j - u (i - 2) j) / 4 -
        ((u i (j + 1) - u (i - 1) (j + 1) - u i (j - 1) + u (i - 1) (j - 1)) / 4) * eta := by
  rw [frommXJumpLeft2D_eq_neg, frommXJumpRight2D_eq]
  have htwo := fin_two_eq_one_add_one M_x
  have h1 : (i - 1) + 2 = i + 1 := by rw [htwo]; abel
  have h2 : (i - 1) + 1 = i := by abel
  have h3 : (i - 1) - 1 = i - 2 := by rw [htwo]; abel
  rw [h1, h2, h3]; ring

/-- Exact 6-point stencil `\eqref{eq:fromm_2d}` (`appendix.tex:555-556`) for `frommZAvg2D`. -/
theorem frommZAvg2D_eq {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZAvg2D u i j xi =
      (-u i (j + 2) + 5 * u i (j + 1) + 5 * u i j - u i (j - 1)) / 8 +
        ((u (i + 1) (j + 1) + u (i + 1) j - u (i - 1) (j + 1) - u (i - 1) j) / 8) * xi := by
  rw [frommZAvg2D_def, frommZPlus2D_def, frommZMinus2D_def]; ring

/-- Exact 6-point stencil `\eqref{eq:fromm_2d}` (`appendix.tex:549-550`) for `frommZJumpRight2D`. -/
theorem frommZJumpRight2D_eq {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZJumpRight2D u i j xi =
      (-u i (j + 2) + 3 * u i (j + 1) - 3 * u i j + u i (j - 1)) / 4 +
        ((u (i + 1) (j + 1) - u (i + 1) j - u (i - 1) (j + 1) + u (i - 1) j) / 4) * xi := by
  rw [frommZJumpRight2D_def, frommZPlus2D_def, frommZMinus2D_def]; ring

/-- Antisymmetry `frommZJumpLeft2D u i j xi = -frommZJumpRight2D u i (j - 1) xi`. -/
theorem frommZJumpLeft2D_eq_neg {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z]
    (u : Fin M_x → Fin M_z → ℝ) (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZJumpLeft2D u i j xi = -frommZJumpRight2D u i (j - 1) xi := by
  rw [frommZJumpLeft2D_def, frommZJumpRight2D_def]; ring

/-- Exact 6-point stencil `\eqref{eq:fromm_2d}` (`appendix.tex:552-553`) for `frommZJumpLeft2D`. -/
theorem frommZJumpLeft2D_eq {M_x M_z : ℕ} [NeZero M_x] [NeZero M_z] (u : Fin M_x → Fin M_z → ℝ)
    (i : Fin M_x) (j : Fin M_z) (xi : ℝ) :
    frommZJumpLeft2D u i j xi =
      (u i (j + 1) - 3 * u i j + 3 * u i (j - 1) - u i (j - 2)) / 4 -
        ((u (i + 1) j - u (i + 1) (j - 1) - u (i - 1) j + u (i - 1) (j - 1)) / 4) * xi := by
  rw [frommZJumpLeft2D_eq_neg, frommZJumpRight2D_eq]
  have htwo := fin_two_eq_one_add_one M_z
  have h1 : (j - 1) + 2 = j + 1 := by rw [htwo]; abel
  have h2 : (j - 1) + 1 = j := by abel
  have h3 : (j - 1) - 1 = j - 2 := by rw [htwo]; abel
  rw [h1, h2, h3]; ring

/-- Left trace $\mathbf{u}^-_{i+1/2, j}(z)$ on vertical interface $x_{i+1/2}$, using
`\eqref{eq:expr_sol_2d}` ($\xi_i = 1$) for $p = (0,0)$ and Fromm for $p \ne (0,0)$. -/
def hybrid2DTraceMinusXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ)
    (p : ReducedModeIdx N) : ℝ :=
  if p = reducedZeroIdx N then
    u.uBar i j p + u.uHat i j + (u.uCheck i j + u.uTilde i j) * eta2D M_z c d j z
  else frommXMinus2D (fun i' j' ↦ u.uBar i' j' p) i j (eta2D M_z c d j z)

/-- Right trace $\mathbf{u}^+_{i+1/2, j}(z)$ on vertical interface $x_{i+1/2}$, using
`\eqref{eq:expr_sol_2d}` ($\xi_{i+1} = -1$) for $p = (0,0)$ and Fromm for $p \ne (0,0)$. -/
def hybrid2DTracePlusXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ)
    (p : ReducedModeIdx N) : ℝ :=
  if p = reducedZeroIdx N then
    u.uBar (i + 1) j p - u.uHat (i + 1) j +
      (u.uCheck (i + 1) j - u.uTilde (i + 1) j) * eta2D M_z c d j z
  else frommXPlus2D (fun i' j' ↦ u.uBar i' j' p) i j (eta2D M_z c d j z)

/-- Vertical-face average $\avg{\mathbf{u}^h}_{i+1/2, j}(z)$. -/
def hybrid2DAvgXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    ReducedModeIdx N → ℝ :=
  fun p ↦ (hybrid2DTracePlusXRight c d u i j z p + hybrid2DTraceMinusXRight c d u i j z p) / 2

/-- Right vertical-face jump $[\![\mathbf{u}^h]\!]_{i+1/2, j}(z)$. -/
def hybrid2DJumpXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    ReducedModeIdx N → ℝ :=
  fun p ↦ hybrid2DTracePlusXRight c d u i j z p - hybrid2DTraceMinusXRight c d u i j z p

/-- Left vertical-face average $\avg{\mathbf{u}^h}_{i-1/2, j}(z)$. -/
def hybrid2DAvgXLeft {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    ReducedModeIdx N → ℝ :=
  hybrid2DAvgXRight c d u (i - 1) j z

/-- Left vertical-face jump $[\![\mathbf{u}^h]\!]_{i-1/2, j}(z)$ matching `\eqref{eq:trace_dg_2d}`.
-/
def hybrid2DJumpXLeft {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    ReducedModeIdx N → ℝ :=
  -hybrid2DJumpXRight c d u (i - 1) j z

/-- Bottom trace $\mathbf{u}^-_{i, j+1/2}(x)$ on horizontal interface $z_{j+1/2}$, using
`\eqref{eq:expr_sol_2d}` ($\eta_j = 1$) for $p = (0,0)$ and Fromm for $p \ne (0,0)$. -/
def hybrid2DTraceMinusZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ)
    (p : ReducedModeIdx N) : ℝ :=
  if p = reducedZeroIdx N then
    u.uBar i j p + u.uHat i j * xi2D M_x a b i x + u.uCheck i j + u.uTilde i j * xi2D M_x a b i x
  else frommZMinus2D (fun i' j' ↦ u.uBar i' j' p) i j (xi2D M_x a b i x)

/-- Top trace $\mathbf{u}^+_{i, j+1/2}(x)$ on horizontal interface $z_{j+1/2}$, using
`\eqref{eq:expr_sol_2d}` ($\eta_{j+1} = -1$) for $p = (0,0)$ and Fromm for $p \ne (0,0)$. -/
def hybrid2DTracePlusZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ)
    (p : ReducedModeIdx N) : ℝ :=
  if p = reducedZeroIdx N then
    u.uBar i (j + 1) p + u.uHat i (j + 1) * xi2D M_x a b i x - u.uCheck i (j + 1) -
      u.uTilde i (j + 1) * xi2D M_x a b i x
  else frommZPlus2D (fun i' j' ↦ u.uBar i' j' p) i j (xi2D M_x a b i x)

/-- Horizontal-face average $\avg{\mathbf{u}^h}_{i, j+1/2}(x)$. -/
def hybrid2DAvgZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    ReducedModeIdx N → ℝ :=
  fun p ↦ (hybrid2DTracePlusZRight a b u i j x p + hybrid2DTraceMinusZRight a b u i j x p) / 2

/-- Top horizontal-face jump $[\![\mathbf{u}^h]\!]_{i, j+1/2}(x)$. -/
def hybrid2DJumpZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    ReducedModeIdx N → ℝ :=
  fun p ↦ hybrid2DTracePlusZRight a b u i j x p - hybrid2DTraceMinusZRight a b u i j x p

/-- Bottom horizontal-face average $\avg{\mathbf{u}^h}_{i, j-1/2}(x)$. -/
def hybrid2DAvgZLeft {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    ReducedModeIdx N → ℝ :=
  hybrid2DAvgZRight a b u i (j - 1) x

/-- Bottom horizontal-face jump $[\![\mathbf{u}^h]\!]_{i, j-1/2}(x)$ matching
`\eqref{eq:trace_dg_2d}`. -/
def hybrid2DJumpZLeft {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    ReducedModeIdx N → ℝ :=
  -hybrid2DJumpZRight a b u i (j - 1) x

lemma hybrid2DTraceMinusXRight_def {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DTraceMinusXRight c d u i j z p =
      if p = reducedZeroIdx N then
        u.uBar i j p + u.uHat i j + (u.uCheck i j + u.uTilde i j) * eta2D M_z c d j z
      else frommXMinus2D (fun i' j' ↦ u.uBar i' j' p) i j (eta2D M_z c d j z) := by rfl

lemma hybrid2DTracePlusXRight_def {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DTracePlusXRight c d u i j z p =
      if p = reducedZeroIdx N then
        u.uBar (i + 1) j p - u.uHat (i + 1) j +
          (u.uCheck (i + 1) j - u.uTilde (i + 1) j) * eta2D M_z c d j z
      else frommXPlus2D (fun i' j' ↦ u.uBar i' j' p) i j (eta2D M_z c d j z) := by rfl

lemma hybrid2DAvgXRight_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DAvgXRight c d u i j z p =
      (hybrid2DTracePlusXRight c d u i j z p + hybrid2DTraceMinusXRight c d u i j z p) / 2 := by
  rfl

lemma hybrid2DJumpXRight_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DJumpXRight c d u i j z p =
      hybrid2DTracePlusXRight c d u i j z p - hybrid2DTraceMinusXRight c d u i j z p := by rfl

@[simp] lemma hybrid2DAvgXLeft_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    hybrid2DAvgXLeft c d u i j z = hybrid2DAvgXRight c d u (i - 1) j z := by rfl

@[simp] lemma hybrid2DJumpXLeft_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    hybrid2DJumpXLeft c d u i j z = -hybrid2DJumpXRight c d u (i - 1) j z := by rfl

lemma hybrid2DTraceMinusZRight_def {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DTraceMinusZRight a b u i j x p =
      if p = reducedZeroIdx N then
        u.uBar i j p + u.uHat i j * xi2D M_x a b i x + u.uCheck i j +
          u.uTilde i j * xi2D M_x a b i x
      else frommZMinus2D (fun i' j' ↦ u.uBar i' j' p) i j (xi2D M_x a b i x) := by rfl

lemma hybrid2DTracePlusZRight_def {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DTracePlusZRight a b u i j x p =
      if p = reducedZeroIdx N then
        u.uBar i (j + 1) p + u.uHat i (j + 1) * xi2D M_x a b i x - u.uCheck i (j + 1) -
          u.uTilde i (j + 1) * xi2D M_x a b i x
      else frommZPlus2D (fun i' j' ↦ u.uBar i' j' p) i j (xi2D M_x a b i x) := by rfl

lemma hybrid2DAvgZRight_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DAvgZRight a b u i j x p =
      (hybrid2DTracePlusZRight a b u i j x p + hybrid2DTraceMinusZRight a b u i j x p) / 2 := by
  rfl

lemma hybrid2DJumpZRight_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ)
    (p : ReducedModeIdx N) :
    hybrid2DJumpZRight a b u i j x p =
      hybrid2DTracePlusZRight a b u i j x p - hybrid2DTraceMinusZRight a b u i j x p := by rfl

@[simp] lemma hybrid2DAvgZLeft_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    hybrid2DAvgZLeft a b u i j x = hybrid2DAvgZRight a b u i (j - 1) x := by rfl

@[simp] lemma hybrid2DJumpZLeft_apply {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    hybrid2DJumpZLeft a b u i j x = -hybrid2DJumpZRight a b u i (j - 1) x := by rfl

@[fun_prop] theorem continuous_hybrid2DTraceMinusXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun z ↦ hybrid2DTraceMinusXRight c d u i j z p) := by
  simp only [hybrid2DTraceMinusXRight_def, frommXMinus2D_def]; split_ifs <;> fun_prop

@[fun_prop] theorem continuous_hybrid2DTracePlusXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun z ↦ hybrid2DTracePlusXRight c d u i j z p) := by
  simp only [hybrid2DTracePlusXRight_def, frommXPlus2D_def]; split_ifs <;> fun_prop

@[fun_prop] theorem continuous_hybrid2DTraceMinusZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun x ↦ hybrid2DTraceMinusZRight a b u i j x p) := by
  simp only [hybrid2DTraceMinusZRight_def, frommZMinus2D_def]; split_ifs <;> fun_prop

@[fun_prop] theorem continuous_hybrid2DTracePlusZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun x ↦ hybrid2DTracePlusZRight a b u i j x p) := by
  simp only [hybrid2DTracePlusZRight_def, frommZPlus2D_def]; split_ifs <;> fun_prop

@[fun_prop] theorem continuous_hybrid2DAvgXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun z ↦ hybrid2DAvgXRight c d u i j z p) := by
  simp only [hybrid2DAvgXRight_apply]; fun_prop

@[fun_prop] theorem continuous_hybrid2DJumpXRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun z ↦ hybrid2DJumpXRight c d u i j z p) := by
  simp only [hybrid2DJumpXRight_apply]; fun_prop

@[fun_prop] theorem continuous_hybrid2DAvgZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun x ↦ hybrid2DAvgZRight a b u i j x p) := by
  simp only [hybrid2DAvgZRight_apply]; fun_prop

@[fun_prop] theorem continuous_hybrid2DJumpZRight {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z)
    (p : ReducedModeIdx N) : Continuous (fun x ↦ hybrid2DJumpZRight a b u i j x p) := by
  simp only [hybrid2DJumpZRight_apply]; fun_prop

/-- Exact boundary evaluation match between `evalCell2D` and `hybrid2DTrace{Minus,Plus}{X,Z}Right`
on the $(0, 0)$ mode (`\eqref{eq:trace_dg_2d}`). -/
theorem evalCell2D_boundary_zero {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (u : Hybrid2DState M_x M_z N)
    (i : Fin M_x) (j : Fin M_z) (x z : ℝ) :
    evalCell2D a b c d u i j (xRight2D M_x a b i) z (reducedZeroIdx N) =
        hybrid2DTraceMinusXRight c d u i j z (reducedZeroIdx N) ∧
      evalCell2D a b c d u (i + 1) j (xLeft2D M_x a b (i + 1)) z (reducedZeroIdx N) =
        hybrid2DTracePlusXRight c d u i j z (reducedZeroIdx N) ∧
      evalCell2D a b c d u i j x (zRight2D M_z c d j) (reducedZeroIdx N) =
        hybrid2DTraceMinusZRight a b u i j x (reducedZeroIdx N) ∧
      evalCell2D a b c d u i (j + 1) x (zLeft2D M_z c d (j + 1)) (reducedZeroIdx N) =
        hybrid2DTracePlusZRight a b u i j x (reducedZeroIdx N) := by
  have hMx : 0 < M_x := NeZero.pos M_x; have hMz : 0 < M_z := NeZero.pos M_z
  simp only [evalCell2D_apply, ↓reduceIte, hybrid2DTraceMinusXRight_def,
    hybrid2DTracePlusXRight_def, hybrid2DTraceMinusZRight_def, hybrid2DTracePlusZRight_def,
    xi2D_xRight2D hMx hab, xi2D_xLeft2D hMx hab, eta2D_zRight2D hMz hcd, eta2D_zLeft2D hMz hcd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Fromm2DAndTraces

/-! ### Section 5: Weighted Symmetrization, $|\mathbf{B}^{(1)}|$, $|\mathbf{B}^{(3)}|$, and Scheme
-/

section Hybrid2DScheme

/-- Diagonal symmetrizing weight $W = \mathrm{diag}(w_{\ell,\kappa})$ with $w_{\ell,0} = 1$ and
$w_{\ell,\kappa} = \sqrt{2}$ for $\kappa > 0$ on `ReducedModeIdx N`. -/
def reducedWeightDiag (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  Matrix.diagonal fun p ↦ if p.1.2 = 0 then 1 else Real.sqrt 2

/-- Inverse diagonal weight $W^{-1} = \mathrm{diag}(w_{\ell,\kappa}^{-1})$ on `ReducedModeIdx N`. -/
def reducedWeightDiagInv (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  Matrix.diagonal fun p ↦ if p.1.2 = 0 then 1 else (Real.sqrt 2)⁻¹

/-- Symmetrized reduced 2D $x$-flux matrix $W \mathbf{B}^{(1)} W^{-1}$. -/
def symmReducedMatB1 (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  reducedWeightDiag N * reducedMatB1 N * reducedWeightDiagInv N

lemma reducedWeightDiag_def (N : ℕ) :
    reducedWeightDiag N = Matrix.diagonal fun p ↦ if p.1.2 = 0 then 1 else Real.sqrt 2 := by rfl

lemma reducedWeightDiagInv_def (N : ℕ) :
    reducedWeightDiagInv N =
      Matrix.diagonal fun p ↦ if p.1.2 = 0 then 1 else (Real.sqrt 2)⁻¹ := by rfl

lemma symmReducedMatB1_def (N : ℕ) :
    symmReducedMatB1 N =
      reducedWeightDiag N * reducedMatB1 N * reducedWeightDiagInv N := by rfl

private lemma reducedWeightDiag_mul_inv (N : ℕ) :
    reducedWeightDiag N * reducedWeightDiagInv N = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  simp only [reducedWeightDiag, reducedWeightDiagInv, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; by_cases h0 : i.1.2 = 0 <;> simp [h0, hs2]
  · simp [h]

private lemma reducedWeightDiagInv_mul_self (N : ℕ) :
    reducedWeightDiagInv N * reducedWeightDiag N = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  simp only [reducedWeightDiag, reducedWeightDiagInv, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; by_cases h0 : i.1.2 = 0 <;> simp [h0, hs2]
  · simp [h]

/-- Exact symmetry of $W \mathbf{B}^{(1)} W^{-1}$ for every $N \in \mathbb{N}$. -/
theorem isSymm_symmReducedMatB1 (N : ℕ) : (symmReducedMatB1 N).IsSymm := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff hs2 (by norm_num)]; linarith
  ext i j
  rcases i with ⟨⟨ℓ, κ⟩, hκℓ, hℓN⟩; rcases j with ⟨⟨ℓ', κ'⟩, hκ'ℓ', hℓ'N⟩
  simp only [Matrix.transpose_apply, symmReducedMatB1, reducedWeightDiag, reducedWeightDiagInv,
    Matrix.diagonal_mul, Matrix.mul_diagonal, reducedMatB1_apply]
  by_cases hκ : κ = 0 <;> by_cases hκ' : κ' = 0
  · subst hκ; subst hκ'; simp
  · subst hκ
    by_cases h1 : κ' = 1
    · subst h1
      simp only [hκ', ↓reduceIte, zero_add, show (0 : ℕ) ≠ 2 by omega, mul_one, one_mul]
      by_cases ha : ℓ' + 1 = ℓ
      · subst ha
        simp only [↓reduceIte, show ¬(ℓ' + 1 + 1 = ℓ') by omega,
          show ¬(ℓ' = ℓ' + 1 + 1) by omega, neg_zero, zero_add, sub_zero]
        have he : coeffE ℓ' 1 = coeffD (ℓ' + 1) 0 := by simpa using (coeffD_succ_sub ℓ' 1).symm
        rw [he, hhalf]; ring_nf
      · by_cases hc : ℓ' = ℓ + 1
        · subst hc
          simp only [↓reduceIte, show ¬(ℓ = ℓ + 1 + 1) by omega,
            show ¬(ℓ + 1 + 1 = ℓ) by omega, add_zero, zero_sub]
          have hf : coeffF (ℓ + 1) 1 = coeffC ℓ 0 := by simpa using (coeffC_sub ℓ 1).symm
          rw [hf, hhalf]; ring_nf
        · simp [ha, hc, show ℓ + 1 ≠ ℓ' from fun h ↦ hc h.symm,
            show ℓ ≠ ℓ' + 1 from fun h ↦ ha h.symm]
    · simp [hκ', h1, show (0 : ℕ) + 1 ≠ κ' by omega]
  · subst hκ'
    by_cases h1 : κ = 1
    · subst h1
      simp only [hκ, ↓reduceIte, zero_add, show (0 : ℕ) ≠ 2 by omega, mul_one, one_mul]
      by_cases ha : ℓ + 1 = ℓ'
      · subst ha
        simp only [↓reduceIte, show ¬(ℓ + 1 + 1 = ℓ) by omega,
          show ¬(ℓ = ℓ + 1 + 1) by omega, neg_zero, zero_add, sub_zero]
        have he : coeffE ℓ 1 = coeffD (ℓ + 1) 0 := by simpa using (coeffD_succ_sub ℓ 1).symm
        rw [he, hhalf]; ring_nf
      · by_cases hc : ℓ = ℓ' + 1
        · subst hc
          simp only [↓reduceIte, show ¬(ℓ' = ℓ' + 1 + 1) by omega,
            show ¬(ℓ' + 1 + 1 = ℓ') by omega, add_zero, zero_sub]
          have hf : coeffF (ℓ' + 1) 1 = coeffC ℓ' 0 := by simpa using (coeffC_sub ℓ' 1).symm
          rw [hf, hhalf]; ring_nf
        · simp [ha, hc, show ℓ' + 1 ≠ ℓ from fun h ↦ hc h.symm,
            show ℓ' ≠ ℓ + 1 from fun h ↦ ha h.symm]
    · simp [hκ, h1, show (0 : ℕ) + 1 ≠ κ by omega]
  · simp only [hκ, hκ', ↓reduceIte]
    by_cases h1 : κ' + 1 = κ
    · subst h1
      simp only [↓reduceIte, show κ' ≠ κ' + 1 + 1 by omega, show κ' + 1 + 1 ≠ κ' by omega,
        add_zero, zero_add]
      by_cases ha : ℓ' + 1 = ℓ
      · subst ha
        simp only [↓reduceIte, show ¬(ℓ' + 1 + 1 = ℓ') by omega,
          show ¬(ℓ' = ℓ' + 1 + 1) by omega, zero_sub, add_zero, Nat.cast_add, Nat.cast_one]
        rw [coeffF_succ_succ ℓ' κ']
      · by_cases hc : ℓ' = ℓ + 1
        · subst hc
          simp only [↓reduceIte, show ¬(ℓ = ℓ + 1 + 1) by omega,
            show ¬(ℓ + 1 + 1 = ℓ) by omega, sub_zero, neg_zero, zero_add,
            Nat.cast_add, Nat.cast_one]
          have he : coeffE ℓ ((κ' : ℤ) + 1) = coeffD (ℓ + 1) κ' := by
            simpa using (coeffD_succ_sub ℓ ((κ' : ℤ) + 1)).symm
          rw [he]
        · simp [ha, hc, show ℓ + 1 ≠ ℓ' from fun h ↦ hc h.symm,
            show ℓ ≠ ℓ' + 1 from fun h ↦ ha h.symm]
    · by_cases h2 : κ + 1 = κ'
      · subst h2
        simp only [↓reduceIte, show κ ≠ κ + 1 + 1 by omega, show κ + 1 + 1 ≠ κ by omega,
          add_zero, zero_add]
        by_cases ha : ℓ + 1 = ℓ'
        · subst ha
          simp only [↓reduceIte, show ¬(ℓ + 1 + 1 = ℓ) by omega,
            show ¬(ℓ = ℓ + 1 + 1) by omega, zero_sub, add_zero, Nat.cast_add, Nat.cast_one]
          rw [coeffF_succ_succ ℓ κ]
        · by_cases hc : ℓ = ℓ' + 1
          · subst hc
            simp only [↓reduceIte, show ¬(ℓ' = ℓ' + 1 + 1) by omega,
              show ¬(ℓ' + 1 + 1 = ℓ') by omega, sub_zero, neg_zero, zero_add,
              Nat.cast_add, Nat.cast_one]
            have he : coeffE ℓ' ((κ : ℤ) + 1) = coeffD (ℓ' + 1) κ := by
              simpa using (coeffD_succ_sub ℓ' ((κ : ℤ) + 1)).symm
            rw [he]
          · simp [ha, hc, show ℓ' + 1 ≠ ℓ from fun h ↦ hc h.symm,
              show ℓ' ≠ ℓ + 1 from fun h ↦ ha h.symm]
      · simp [h1, h2, show κ' ≠ κ + 1 from fun h ↦ h2 h.symm,
          show κ ≠ κ' + 1 from fun h ↦ h1 h.symm]

/-- Weighted spectral absolute value $|\mathbf{B}^{(1)}| = W^{-1}|W\mathbf{B}^{(1)}W^{-1}|W$
on `ReducedModeIdx N`. -/
def absReducedMatB1 (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  reducedWeightDiagInv N * symmMatrixAbs (symmReducedMatB1 N) (isSymm_symmReducedMatB1 N) *
    reducedWeightDiag N

/-- Spectral matrix absolute value $|\mathbf{B}^{(3)}|$ on `ReducedModeIdx N`. -/
def absReducedMatB3 (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  symmMatrixAbs (reducedMatB3 N) (isSymm_reducedMatB3 N)

lemma absReducedMatB1_def (N : ℕ) :
    absReducedMatB1 N = reducedWeightDiagInv N *
      symmMatrixAbs (symmReducedMatB1 N) (isSymm_symmReducedMatB1 N) * reducedWeightDiag N := by rfl

lemma absReducedMatB3_def (N : ℕ) :
    absReducedMatB3 N = symmMatrixAbs (reducedMatB3 N) (isSymm_reducedMatB3 N) := by rfl

/-- Case exhaustion for `ReducedModeIdx 1`. -/
lemma reducedMode1_cases (p : ReducedModeIdx 1) :
    p = ⟨(0, 0), by decide, by decide⟩ ∨ p = ⟨(1, 0), by decide, by decide⟩ ∨
      p = ⟨(1, 1), by decide, by decide⟩ := by
  rcases p with ⟨⟨ℓ, κ⟩, h1, h2⟩
  interval_cases ℓ <;> interval_cases κ <;> simp

/-- Sum over `ReducedModeIdx 1` splits into `(0, 0)`, `(1, 0)`, and `(1, 1)`. -/
lemma sum_reducedMode1 (f : ReducedModeIdx 1 → ℝ) :
    ∑ p : ReducedModeIdx 1, f p =
      f ⟨(0, 0), by decide, by decide⟩ + f ⟨(1, 0), by decide, by decide⟩ +
        f ⟨(1, 1), by decide, by decide⟩ := by
  have hs : (Finset.univ : Finset (ReducedModeIdx 1)) =
      {⟨(0, 0), by decide, by decide⟩, ⟨(1, 0), by decide, by decide⟩,
        ⟨(1, 1), by decide, by decide⟩} := by
    ext p; rcases reducedMode1_cases p with rfl | rfl | rfl <;> simp
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Explicit diagonal form of $|\mathbf{B}^{(1)}|$ in the reduced 2D $P_1$ case: entry $1/\sqrt{3}$
on $(0, 0)$ and $(1, 1)$, and $0$ on $(1, 0)$. -/
theorem absReducedMatB1_one_eq :
    absReducedMatB1 1 =
      Matrix.diagonal fun p : ReducedModeIdx 1 ↦ if p = ⟨(1, 0), by decide, by decide⟩ then 0
        else (Real.sqrt 3)⁻¹ := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let p0 : ReducedModeIdx 1 := ⟨(0, 0), by decide, by decide⟩
  let p1 : ReducedModeIdx 1 := ⟨(1, 0), by decide, by decide⟩
  let p2 : ReducedModeIdx 1 := ⟨(1, 1), by decide, by decide⟩
  have hM_entries (i j : ReducedModeIdx 1) :
      symmReducedMatB1 1 i j =
        if (i = p0 ∧ j = p2) ∨ (i = p2 ∧ j = p0) then -(Real.sqrt 3)⁻¹ else 0 := by
    have hp02 : coeffF 1 1 * (Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ := by
      rw [coeffF_def]
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Int.cast_one]
      have h23 : Real.sqrt ((1 + 1) * (1 + 1 - 1) / ((2 * 1 + 1) * (2 * 1 - 1))) =
          Real.sqrt 2 * (Real.sqrt 3)⁻¹ := by
        rw [show ((1 + 1 : ℝ) * (1 + 1 - 1) / ((2 * 1 + 1) * (2 * 1 - 1))) = 2 / 3 by norm_num,
          Real.sqrt_div (by norm_num), div_eq_mul_inv]
      rw [h23]; field_simp [hs2]
    have hp20 : Real.sqrt 2 * (-coeffC 0 0 / 2) = -(Real.sqrt 3)⁻¹ := by
      rw [coeffC_def]; simp only [Nat.cast_zero, Int.cast_zero]
      have h23 : Real.sqrt ((0 + 0 + 1) * (0 + 0 + 2) / ((2 * 0 + 3) * (2 * 0 + 1))) =
          Real.sqrt 2 * (Real.sqrt 3)⁻¹ := by
        rw [show ((0 + 0 + 1 : ℝ) * (0 + 0 + 2) / ((2 * 0 + 3) * (2 * 0 + 1))) = 2 / 3 by norm_num,
          Real.sqrt_div (by norm_num), div_eq_mul_inv]
      rw [h23]; field_simp [hs3]; linarith
    rcases reducedMode1_cases i with rfl | rfl | rfl <;>
      rcases reducedMode1_cases j with rfl | rfl | rfl <;>
      simp [symmReducedMatB1, reducedWeightDiag, reducedWeightDiagInv, Matrix.diagonal_mul,
        Matrix.mul_diagonal, reducedMatB1_apply, p0, p2, hp02, hp20]
  have hsq : symmReducedMatB1 1 * symmReducedMatB1 1 =
      (1 / 3 : ℝ) • Matrix.diagonal fun p : ReducedModeIdx 1 ↦ if p = p1 then 0 else 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_reducedMode1]
    rcases reducedMode1_cases i with rfl | rfl | rfl <;>
      rcases reducedMode1_cases j with rfl | rfl | rfl <;>
      simp [hM_entries, p0, p1, p2] <;> field_simp [hs3] <;> linarith
  have hpow : (symmReducedMatB1 1 * symmReducedMatB1 1) *
      (symmReducedMatB1 1 * symmReducedMatB1 1) =
      (1 / 3 : ℝ) • (symmReducedMatB1 1 * symmReducedMatB1 1) := by
    rw [hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
  have habs := symmMatrixAbs_eq_inv_sqrt_smul_sq (isSymm_symmReducedMatB1 1)
    (by norm_num : (0 : ℝ) < 1 / 3) hpow
  have hc : (Real.sqrt (1 / 3 : ℝ))⁻¹ * (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ := by
    have h13 : Real.sqrt (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    rw [h13, inv_inv]; field_simp [hs3]; linarith
  rw [absReducedMatB1_def, habs, hsq, smul_smul, hc, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  rcases reducedMode1_cases i with rfl | rfl | rfl <;>
    rcases reducedMode1_cases j with rfl | rfl | rfl <;>
    simp [reducedWeightDiag, reducedWeightDiagInv, p1]

/-- Explicit diagonal form of $|\mathbf{B}^{(3)}|$ in the reduced 2D $P_1$ case: entry $1/\sqrt{3}$
on $(0, 0)$ and $(1, 0)$, and $0$ on $(1, 1)$. -/
theorem absReducedMatB3_one_eq :
    absReducedMatB3 1 =
      Matrix.diagonal fun p : ReducedModeIdx 1 ↦ if p = ⟨(1, 1), by decide, by decide⟩ then 0
        else (Real.sqrt 3)⁻¹ := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let p0 : ReducedModeIdx 1 := ⟨(0, 0), by decide, by decide⟩
  let p1 : ReducedModeIdx 1 := ⟨(1, 0), by decide, by decide⟩
  let p2 : ReducedModeIdx 1 := ⟨(1, 1), by decide, by decide⟩
  have hB3 (i j : ReducedModeIdx 1) :
      reducedMatB3 1 i j =
        if (i = p0 ∧ j = p1) ∨ (i = p1 ∧ j = p0) then (Real.sqrt 3)⁻¹ else 0 := by
    have ha : coeffA 0 0 = (Real.sqrt 3)⁻¹ := by
      rw [coeffA_def]; simp [one_div]
    have hb : coeffB 1 0 = (Real.sqrt 3)⁻¹ := by rw [coeffB_succ, ha]
    rcases reducedMode1_cases i with rfl | rfl | rfl <;>
      rcases reducedMode1_cases j with rfl | rfl | rfl <;>
      simp [reducedMatB3_apply, p0, p1, ha, hb]
  have hsq : reducedMatB3 1 * reducedMatB3 1 =
      (1 / 3 : ℝ) • Matrix.diagonal fun p : ReducedModeIdx 1 ↦ if p = p2 then 0 else 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_reducedMode1]
    rcases reducedMode1_cases i with rfl | rfl | rfl <;>
      rcases reducedMode1_cases j with rfl | rfl | rfl <;>
      simp [hB3, p0, p1, p2] <;> field_simp [hs3] <;> linarith
  have hpow : (reducedMatB3 1 * reducedMatB3 1) * (reducedMatB3 1 * reducedMatB3 1) =
      (1 / 3 : ℝ) • (reducedMatB3 1 * reducedMatB3 1) := by
    rw [hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
  have habs := symmMatrixAbs_eq_inv_sqrt_smul_sq (isSymm_reducedMatB3 1)
    (by norm_num : (0 : ℝ) < 1 / 3) hpow
  have hc : (Real.sqrt (1 / 3 : ℝ))⁻¹ * (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ := by
    have h13 : Real.sqrt (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    rw [h13, inv_inv]; field_simp [hs3]; linarith
  rw [absReducedMatB3_def, habs, hsq, smul_smul, hc]
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]; split_ifs <;> simp

/-- Right vertical-face numerical flux
$\overrightarrow{\mathbf{B}^{(1)}\mathbf{u}^h}_{i+1/2, j}(z)$. -/
def xRightFlux2D {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (D1 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    ReducedModeIdx N → ℝ :=
  (reducedMatB1 N).mulVec (hybrid2DAvgXRight c d u i j z) -
    ((1 / 2 : ℝ) • D1.mulVec (hybrid2DJumpXRight c d u i j z))

/-- Left vertical-face numerical flux
$\overrightarrow{\mathbf{B}^{(1)}\mathbf{u}^h}_{i-1/2, j}(z)$. -/
def xLeftFlux2D {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (D1 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    ReducedModeIdx N → ℝ :=
  (reducedMatB1 N).mulVec (hybrid2DAvgXLeft c d u i j z) +
    ((1 / 2 : ℝ) • D1.mulVec (hybrid2DJumpXLeft c d u i j z))

/-- Top horizontal-face numerical flux
$\overrightarrow{\mathbf{B}^{(3)}\mathbf{u}^h}_{i, j+1/2}(x)$. -/
def zRightFlux2D {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    ReducedModeIdx N → ℝ :=
  (reducedMatB3 N).mulVec (hybrid2DAvgZRight a b u i j x) -
    ((1 / 2 : ℝ) • D3.mulVec (hybrid2DJumpZRight a b u i j x))

/-- Bottom horizontal-face numerical flux
$\overrightarrow{\mathbf{B}^{(3)}\mathbf{u}^h}_{i, j-1/2}(x)$. -/
def zLeftFlux2D {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    ReducedModeIdx N → ℝ :=
  (reducedMatB3 N).mulVec (hybrid2DAvgZLeft a b u i j x) +
    ((1 / 2 : ℝ) • D3.mulVec (hybrid2DJumpZLeft a b u i j x))

lemma xRightFlux2D_def {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z] (c d : ℝ)
    (D1 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    xRightFlux2D c d D1 u i j z = (reducedMatB1 N).mulVec (hybrid2DAvgXRight c d u i j z) -
      ((1 / 2 : ℝ) • D1.mulVec (hybrid2DJumpXRight c d u i j z)) := by rfl

lemma zRightFlux2D_def {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z] (a b : ℝ)
    (D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    zRightFlux2D a b D3 u i j x = (reducedMatB3 N).mulVec (hybrid2DAvgZRight a b u i j x) -
      ((1 / 2 : ℝ) • D3.mulVec (hybrid2DJumpZRight a b u i j x)) := by rfl

theorem xLeftFlux2D_eq_right_pred {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z] (c d : ℝ)
    (D1 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (z : ℝ) :
    xLeftFlux2D c d D1 u i j z = xRightFlux2D c d D1 u (i - 1) j z := by
  ext p
  simp only [xLeftFlux2D, xRightFlux2D_def, hybrid2DAvgXLeft_apply, hybrid2DJumpXLeft_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_neg, Pi.neg_apply]
  ring

theorem zLeftFlux2D_eq_right_pred {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z] (a b : ℝ)
    (D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (x : ℝ) :
    zLeftFlux2D a b D3 u i j x = zRightFlux2D a b D3 u i (j - 1) x := by
  ext p
  simp only [zLeftFlux2D, zRightFlux2D_def, hybrid2DAvgZLeft_apply, hybrid2DJumpZLeft_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_neg, Pi.neg_apply]
  ring

@[fun_prop] theorem continuous_xRightFlux2D {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (c d : ℝ) (D1 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (p : ReducedModeIdx N) :
    Continuous (fun z ↦ xRightFlux2D c d D1 u i j z p) := by
  simp only [xRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  fun_prop

@[fun_prop] theorem continuous_zRightFlux2D {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b : ℝ) (D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (p : ReducedModeIdx N) :
    Continuous (fun x ↦ zRightFlux2D a b D3 u i j x p) := by
  simp only [zRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  fun_prop

/-- Repaired 2D hybrid DG/FV system (`appendix.tex:441-479` with $\mathbf{B}^{(3)}$ and
$\mathbf{D}^{(3)}$ restored at `appendix.tex:457,466,474`), holding cellwise for every
`(i, j) : Fin M_x × Fin M_z`. -/
def IsHybrid2DSolution {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    (a b c d ε σ_t σ_a : ℝ) (D1 D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ)
    (fBar : Fin M_x → Fin M_z → ReducedModeIdx N → ℝ)
    (fHat fCheck fTilde : Fin M_x → Fin M_z → ℝ)
    (u : Hybrid2DState M_x M_z N) : Prop :=
  ∀ (i : Fin M_x) (j : Fin M_z),
    ((1 / (hxStep M_x a b * hzStep M_z c d)) •
        (fun p ↦ ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u i j z p - xLeftFlux2D c d D1 u i j z p) +
      (1 / (hxStep M_x a b * hzStep M_z c d)) •
        (fun p ↦ ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i j x p - zLeftFlux2D a b D3 u i j x p) +
      (ε * σ_a) • u.uBar i j + (σ_t / ε - ε * σ_a) • (reducedMatR N).mulVec (u.uBar i j) =
        ε • fBar i j) ∧
    ((3 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u i j z (reducedZeroIdx N) +
            xLeftFlux2D c d D1 u i j z (reducedZeroIdx N)) -
      (6 / hxStep M_x a b) * ((reducedMatB1 N).mulVec (u.uBar i j)) (reducedZeroIdx N) +
      (3 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          xi2D M_x a b i x * (zRightFlux2D a b D3 u i j x (reducedZeroIdx N) -
            zLeftFlux2D a b D3 u i j x (reducedZeroIdx N))) +
      ε * σ_a * u.uHat i j = ε * fHat i j) ∧
    ((3 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          eta2D M_z c d j z * (xRightFlux2D c d D1 u i j z (reducedZeroIdx N) -
            xLeftFlux2D c d D1 u i j z (reducedZeroIdx N))) -
      (6 / hzStep M_z c d) * ((reducedMatB3 N).mulVec (u.uBar i j)) (reducedZeroIdx N) +
      (3 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i j x (reducedZeroIdx N) +
            zLeftFlux2D a b D3 u i j x (reducedZeroIdx N)) +
      ε * σ_a * u.uCheck i j = ε * fCheck i j) ∧
    ((9 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          eta2D M_z c d j z * (xRightFlux2D c d D1 u i j z (reducedZeroIdx N) +
            xLeftFlux2D c d D1 u i j z (reducedZeroIdx N))) -
      (18 / (hxStep M_x a b ^ 2 * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            eta2D M_z c d j z * ((reducedMatB1 N).mulVec (evalCell2D a b c d u i j x z))
              (reducedZeroIdx N)) +
      (9 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          xi2D M_x a b i x * (zRightFlux2D a b D3 u i j x (reducedZeroIdx N) +
            zLeftFlux2D a b D3 u i j x (reducedZeroIdx N))) -
      (18 / (hxStep M_x a b * hzStep M_z c d ^ 2)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            xi2D M_x a b i x * ((reducedMatB3 N).mulVec (evalCell2D a b c d u i j x z))
              (reducedZeroIdx N)) +
      ε * σ_a * u.uTilde i j = ε * fTilde i j)

lemma isHybrid2DSolution_iff {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    {a b c d ε σ_t σ_a : ℝ} {D1 D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ}
    {fBar : Fin M_x → Fin M_z → ReducedModeIdx N → ℝ}
    {fHat fCheck fTilde : Fin M_x → Fin M_z → ℝ}
    {u : Hybrid2DState M_x M_z N} :
    IsHybrid2DSolution a b c d ε σ_t σ_a D1 D3 fBar fHat fCheck fTilde u ↔
      ∀ (i : Fin M_x) (j : Fin M_z),
        ((1 / (hxStep M_x a b * hzStep M_z c d)) •
            (fun p ↦ ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u i j z p - xLeftFlux2D c d D1 u i j z p) +
          (1 / (hxStep M_x a b * hzStep M_z c d)) •
            (fun p ↦ ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i j x p - zLeftFlux2D a b D3 u i j x p) +
          (ε * σ_a) • u.uBar i j + (σ_t / ε - ε * σ_a) • (reducedMatR N).mulVec (u.uBar i j) =
            ε • fBar i j) ∧
        ((3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u i j z (reducedZeroIdx N) +
                xLeftFlux2D c d D1 u i j z (reducedZeroIdx N)) -
          (6 / hxStep M_x a b) * ((reducedMatB1 N).mulVec (u.uBar i j)) (reducedZeroIdx N) +
          (3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              xi2D M_x a b i x * (zRightFlux2D a b D3 u i j x (reducedZeroIdx N) -
                zLeftFlux2D a b D3 u i j x (reducedZeroIdx N))) +
          ε * σ_a * u.uHat i j = ε * fHat i j) ∧
        ((3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              eta2D M_z c d j z * (xRightFlux2D c d D1 u i j z (reducedZeroIdx N) -
                xLeftFlux2D c d D1 u i j z (reducedZeroIdx N))) -
          (6 / hzStep M_z c d) * ((reducedMatB3 N).mulVec (u.uBar i j)) (reducedZeroIdx N) +
          (3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i j x (reducedZeroIdx N) +
                zLeftFlux2D a b D3 u i j x (reducedZeroIdx N)) +
          ε * σ_a * u.uCheck i j = ε * fCheck i j) ∧
        ((9 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              eta2D M_z c d j z * (xRightFlux2D c d D1 u i j z (reducedZeroIdx N) +
                xLeftFlux2D c d D1 u i j z (reducedZeroIdx N))) -
          (18 / (hxStep M_x a b ^ 2 * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
                eta2D M_z c d j z * ((reducedMatB1 N).mulVec (evalCell2D a b c d u i j x z))
                  (reducedZeroIdx N)) +
          (9 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              xi2D M_x a b i x * (zRightFlux2D a b D3 u i j x (reducedZeroIdx N) +
                zLeftFlux2D a b D3 u i j x (reducedZeroIdx N))) -
          (18 / (hxStep M_x a b * hzStep M_z c d ^ 2)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
                xi2D M_x a b i x * ((reducedMatB3 N).mulVec (evalCell2D a b c d u i j x z))
                  (reducedZeroIdx N)) +
          ε * σ_a * u.uTilde i j = ε * fTilde i j) := Iff.rfl

/-- Equivalent simplified form of `IsHybrid2DSolution` in which the two cross-flux volume
integrals vanish identically by `evalCell2D_crossFlux_eq_zero`. -/
theorem isHybrid2DSolution_iff_simplified {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    {a b c d ε σ_t σ_a : ℝ} (hab : a < b) (hcd : c < d)
    {D1 D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ}
    {fBar : Fin M_x → Fin M_z → ReducedModeIdx N → ℝ}
    {fHat fCheck fTilde : Fin M_x → Fin M_z → ℝ}
    {u : Hybrid2DState M_x M_z N} :
    IsHybrid2DSolution a b c d ε σ_t σ_a D1 D3 fBar fHat fCheck fTilde u ↔
      ∀ (i : Fin M_x) (j : Fin M_z),
        ((1 / (hxStep M_x a b * hzStep M_z c d)) •
            (fun p ↦ ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u i j z p - xLeftFlux2D c d D1 u i j z p) +
          (1 / (hxStep M_x a b * hzStep M_z c d)) •
            (fun p ↦ ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i j x p - zLeftFlux2D a b D3 u i j x p) +
          (ε * σ_a) • u.uBar i j + (σ_t / ε - ε * σ_a) • (reducedMatR N).mulVec (u.uBar i j) =
            ε • fBar i j) ∧
        ((3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u i j z (reducedZeroIdx N) +
                xLeftFlux2D c d D1 u i j z (reducedZeroIdx N)) -
          (6 / hxStep M_x a b) * ((reducedMatB1 N).mulVec (u.uBar i j)) (reducedZeroIdx N) +
          (3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              xi2D M_x a b i x * (zRightFlux2D a b D3 u i j x (reducedZeroIdx N) -
                zLeftFlux2D a b D3 u i j x (reducedZeroIdx N))) +
          ε * σ_a * u.uHat i j = ε * fHat i j) ∧
        ((3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              eta2D M_z c d j z * (xRightFlux2D c d D1 u i j z (reducedZeroIdx N) -
                xLeftFlux2D c d D1 u i j z (reducedZeroIdx N))) -
          (6 / hzStep M_z c d) * ((reducedMatB3 N).mulVec (u.uBar i j)) (reducedZeroIdx N) +
          (3 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i j x (reducedZeroIdx N) +
                zLeftFlux2D a b D3 u i j x (reducedZeroIdx N)) +
          ε * σ_a * u.uCheck i j = ε * fCheck i j) ∧
        ((9 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              eta2D M_z c d j z * (xRightFlux2D c d D1 u i j z (reducedZeroIdx N) +
                xLeftFlux2D c d D1 u i j z (reducedZeroIdx N))) +
          (9 / (hxStep M_x a b * hzStep M_z c d)) *
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              xi2D M_x a b i x * (zRightFlux2D a b D3 u i j x (reducedZeroIdx N) +
                zLeftFlux2D a b D3 u i j x (reducedZeroIdx N))) +
          ε * σ_a * u.uTilde i j = ε * fTilde i j) := by
  rw [isHybrid2DSolution_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  obtain ⟨hc1, hc2⟩ :=
    evalCell2D_crossFlux_eq_zero (NeZero.pos M_x) hab (NeZero.pos M_z) hcd u i j
  simp only [hc1, hc2, mul_zero, sub_zero]

/-- Periodic global conservation for `IsHybrid2DSolution` on $[a, b] \times [c, d]$. -/
theorem repairedHybrid2D_conservation {M_x M_z N : ℕ} [NeZero M_x] [NeZero M_z]
    {a b c d ε σ_t σ_a : ℝ} {D1 D3 : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ}
    {fBar : Fin M_x → Fin M_z → ReducedModeIdx N → ℝ}
    {fHat fCheck fTilde : Fin M_x → Fin M_z → ℝ}
    {u : Hybrid2DState M_x M_z N}
    (hsol : IsHybrid2DSolution a b c d ε σ_t σ_a D1 D3 fBar fHat fCheck fTilde u) :
    ∑ i : Fin M_x, ∑ j : Fin M_z, ε * σ_a * u.uBar i j (reducedZeroIdx N) =
      ∑ i : Fin M_x, ∑ j : Fin M_z, ε * fBar i j (reducedZeroIdx N) := by
  have hcomp (i : Fin M_x) (j : Fin M_z) :
      (1 / (hxStep M_x a b * hzStep M_z c d)) *
          ((∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u i j z (reducedZeroIdx N)) -
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u (i - 1) j z (reducedZeroIdx N))) +
        (1 / (hxStep M_x a b * hzStep M_z c d)) *
          ((∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i j x (reducedZeroIdx N)) -
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i (j - 1) x (reducedZeroIdx N))) +
        ε * σ_a * u.uBar i j (reducedZeroIdx N) =
      ε * fBar i j (reducedZeroIdx N) := by
    have h0 := congrFun ((isHybrid2DSolution_iff.mp hsol i j).1) (reducedZeroIdx N)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reducedMatR_mulVec_zeroIdx, mul_zero,
      add_zero, xLeftFlux2D_eq_right_pred, zLeftFlux2D_eq_right_pred] at h0
    have hfx := continuous_xRightFlux2D c d D1 u i j (reducedZeroIdx N)
    have hfx_p := continuous_xRightFlux2D c d D1 u (i - 1) j (reducedZeroIdx N)
    have hfz := continuous_zRightFlux2D a b D3 u i j (reducedZeroIdx N)
    have hfz_p := continuous_zRightFlux2D a b D3 u i (j - 1) (reducedZeroIdx N)
    rw [intervalIntegral.integral_sub (hfx.intervalIntegrable _ _) (hfx_p.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hfz.intervalIntegrable _ _)
        (hfz_p.intervalIntegrable _ _)] at h0
    linarith
  have hsum : (∑ i : Fin M_x, ∑ j : Fin M_z,
      ((1 / (hxStep M_x a b * hzStep M_z c d)) *
          ((∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u i j z (reducedZeroIdx N)) -
            (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
              xRightFlux2D c d D1 u (i - 1) j z (reducedZeroIdx N))) +
        (1 / (hxStep M_x a b * hzStep M_z c d)) *
          ((∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i j x (reducedZeroIdx N)) -
            (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
              zRightFlux2D a b D3 u i (j - 1) x (reducedZeroIdx N))) +
        ε * σ_a * u.uBar i j (reducedZeroIdx N))) =
      ∑ i : Fin M_x, ∑ j : Fin M_z, ε * fBar i j (reducedZeroIdx N) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcomp i j
  have hx_tele (j : Fin M_z) :
      (∑ i : Fin M_x,
        ((∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            xRightFlux2D c d D1 u i j z (reducedZeroIdx N)) -
          (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            xRightFlux2D c d D1 u (i - 1) j z (reducedZeroIdx N)))) = 0 := by
    have hshift : (∑ i : Fin M_x, ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u (i - 1) j z (reducedZeroIdx N)) =
        ∑ i : Fin M_x, ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u i j z (reducedZeroIdx N) :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin M_x)) (fun i ↦
        ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u i j z (reducedZeroIdx N))
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hz_tele (i : Fin M_x) :
      (∑ j : Fin M_z,
        ((∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
            zRightFlux2D a b D3 u i j x (reducedZeroIdx N)) -
          (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
            zRightFlux2D a b D3 u i (j - 1) x (reducedZeroIdx N)))) = 0 := by
    have hshift : (∑ j : Fin M_z, ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i (j - 1) x (reducedZeroIdx N)) =
        ∑ j : Fin M_z, ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i j x (reducedZeroIdx N) :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin M_z)) (fun j ↦
        ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i j x (reducedZeroIdx N))
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hx_all : (∑ i : Fin M_x, ∑ j : Fin M_z,
      ((∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u i j z (reducedZeroIdx N)) -
        (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xRightFlux2D c d D1 u (i - 1) j z (reducedZeroIdx N)))) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ hx_tele j
  have hz_all : (∑ i : Fin M_x, ∑ j : Fin M_z,
      ((∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i j x (reducedZeroIdx N)) -
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          zRightFlux2D a b D3 u i (j - 1) x (reducedZeroIdx N)))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hz_tele i
  rw [hx_all, hz_all, mul_zero, zero_add, zero_add] at hsum
  simpa only [Finset.mul_sum] using hsum

end Hybrid2DScheme

end Papers.arxiv_2404_10159
