module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, "Closing the duality
   gap of the generalized trace ratio problem", arXiv:2411.09187,
   https://arxiv.org/abs/2411.09187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.EReal.Basic

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Generalized Trace Ratio Problem: Definitions, Kronecker Identities, and Equivalences

This module formalizes the foundational definitions, Kronecker product identities, Stiefel
manifold compactness and attainment properties, Lagrangian dual formulations, semidefinite
programming relaxation, and problem equivalences for the generalized trace ratio problem `(GTRP)`.

Given positive definite matrices $G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$
and a matrix $B \in \mathbb{S}^{n \times n}$, `(GTRP)` maximizes
$$\Phi(X) = \frac{\mathrm{tr}(G X^\top B X)}{\mathrm{tr}(G X^\top A X)}$$
over the Stiefel manifold $\{X \in \mathbb{R}^{n \times p} : X^\top X = I_p\}$. Adding the
redundant constraint $X X^\top \preceq I_n$ yields `(GR)`, scaling by $\mathrm{tr}(G X^\top A X)$
yields `(GS)`, and combining both techniques yields `(GRS)`.

## Main declarations

- **Feasible sets and objectives**: `stiefelSet`, `redundantStiefelSet`, `traceRatioObj`,
  `scaledStiefelSet`, `scaledRedundantStiefelSet`, `gtrpValue`, `grValue`, `gsValue`, `grsValue`,
  `ngtrpObj`, `ngtrpValue`.
- **Lagrangians, dual values, and SDP relaxation**: `gtrpLagrangian`, `gtrpDualValue`,
  `grLagrangian`, `grDualValue`, `gsLagrangian`, `gsDualValue`, `grsLagrangian`, `grsDualValue`,
  `gtrpSdpFeasible`, `gtrpSdpValue`.
- **Kronecker identities and denominator positivity**: `trace_mul_transpose_mul_eq_vec`,
  `trace_mul_mul_transpose_eq_vec`, `kronecker_inv_eq`, `kronecker_mul_kronecker`,
  `trace_pos_of_posDef`.
- **Stiefel properties and problem equivalences**: `stiefelSet_nonempty`,
  `ne_zero_of_mem_stiefelSet`, `isCompact_stiefelSet`, `redundantStiefelSet_eq_stiefelSet`,
  `scaledStiefelSet_eq_stiefelSet`, `scaledRedundantStiefelSet_eq_stiefelSet`,
  `grValue_eq_gtrpValue`, `gsValue_eq_gtrpValue`, `grsValue_eq_gtrpValue`,
  `exists_mem_stiefelSet_traceRatioObj_eq_gtrpValue`, `gtrpValue_le_iff`,
  `gtrpValue_le_iff_trace_nonneg`, `ngtrpValue_eq_gtrpValue`, `gtrpValue_le_gtrpSdpValue`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2411.09187`):
- Section 1 (`\section{Introduction}`, lines 143–195): `(GTRP)`, `(GR)`, `(GS)`, `(GRS)`,
  Kronecker properties (a)–(c), and problem equivalences.
- Section 2 (`\label{lemma1}`, `\label{vGTRP}`, `\label{DGS}`): Stiefel redundant constraint,
  SDP relaxation, and Lagrangian dual of `(GRS)`.
- Section 3 (`\label{eq23}`, `\label{eq22}`, `\label{eq42}`–`\label{eq43}`): Lagrangian duals of
  `(GTRP)`, `(GR)`, and `(GS)`.
- Section 3.2 (Remark 1, lines 1150–1174): non-homogeneous generalized trace ratio problem
  `(NGTRP)` and its homogeneous reformulation.

## Formalization notes

- In Section 3.2 (Remark 1, lines 1158–1173 of `main.tex`), the
  identity $1 = \frac{1}{p}\mathrm{tr}(X^\top X) = \frac{1}{p\,\mathrm{tr}(G)}\mathrm{tr}(G
  X^\top X)$ includes an extraneous factor of $p$ in the denominator, since $X^\top X = I_p$
  yields $\mathrm{tr}(G X^\top X) = \mathrm{tr}(G)$. Accordingly, the exact equivalent shift is
  $\tilde{A} = A + \frac{\alpha}{\mathrm{tr}(G)} I_n$ and
  $\tilde{B} = B + \frac{\beta}{\mathrm{tr}(G)} I_n$ (`ngtrpValue_eq_gtrpValue`), whereas the
  uncorrected factor $1 / (p\,\mathrm{tr}(G))$ yields a distinct optimal value
  (`ngtrp_paper_shift_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09187

open scoped Matrix Kronecker MatrixOrder

/-! ### 1. Feasible sets, objectives, and optimal values -/

/-- The Stiefel manifold $\{X \in \mathbb{R}^{n \times p} : X^\top X = I_p\}$. -/
def stiefelSet (n p : ℕ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | Xᵀ * X = 1}

/-- Definitional formula for `stiefelSet`. -/
lemma stiefelSet_def (n p : ℕ) :
    stiefelSet n p = {X : Matrix (Fin n) (Fin p) ℝ | Xᵀ * X = 1} := rfl

/-- Membership characterization for `stiefelSet`. -/
@[simp, grind =]
lemma mem_stiefelSet_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ stiefelSet n p ↔ Xᵀ * X = 1 := Iff.rfl

/-- The Stiefel manifold augmented with the redundant matrix inequality $X X^\top \preceq I_n$. -/
def redundantStiefelSet (n p : ℕ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | Xᵀ * X = 1 ∧ X * Xᵀ ≤ 1}

/-- Definitional formula for `redundantStiefelSet`. -/
lemma redundantStiefelSet_def (n p : ℕ) :
    redundantStiefelSet n p = {X : Matrix (Fin n) (Fin p) ℝ | Xᵀ * X = 1 ∧ X * Xᵀ ≤ 1} := rfl

/-- Membership characterization for `redundantStiefelSet`. -/
@[simp, grind =]
lemma mem_redundantStiefelSet_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ redundantStiefelSet n p ↔ Xᵀ * X = 1 ∧ X * Xᵀ ≤ 1 := Iff.rfl

/-- The generalized trace ratio objective function
$\Phi(X) = \mathrm{tr}(G X^\top B X) / \mathrm{tr}(G X^\top A X)$. -/
noncomputable def traceRatioObj {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (G * Xᵀ * B * X).trace / (G * Xᵀ * A * X).trace

/-- Definitional formula for `traceRatioObj`. -/
lemma traceRatioObj_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    traceRatioObj G A B =
      fun X : Matrix (Fin n) (Fin p) ℝ ↦ (G * Xᵀ * B * X).trace / (G * Xᵀ * A * X).trace := rfl

/-- Evaluation formula for `traceRatioObj`. -/
@[simp, grind =]
lemma traceRatioObj_apply {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    traceRatioObj G A B X = (G * Xᵀ * B * X).trace / (G * Xᵀ * A * X).trace := rfl

/-- The scaled Stiefel feasible set for `(GS)`, consisting of nonzero matrices $X$ satisfying
$\mathrm{tr}(G X^\top A X)^{-1} (X^\top X) = \mathrm{tr}(G X^\top A X)^{-1} I_p$. -/
noncomputable def scaledStiefelSet {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | X ≠ 0 ∧ (G * Xᵀ * A * X).trace⁻¹ • (Xᵀ * X) = (G * Xᵀ * A * X).trace⁻¹ • 1}

/-- Definitional formula for `scaledStiefelSet`. -/
lemma scaledStiefelSet_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledStiefelSet G A = {X : Matrix (Fin n) (Fin p) ℝ |
      X ≠ 0 ∧ (G * Xᵀ * A * X).trace⁻¹ • (Xᵀ * X) = (G * Xᵀ * A * X).trace⁻¹ • 1} := rfl

/-- Membership characterization for `scaledStiefelSet`. -/
@[simp, grind =]
lemma mem_scaledStiefelSet_iff {n p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ scaledStiefelSet G A ↔
      X ≠ 0 ∧ (G * Xᵀ * A * X).trace⁻¹ • (Xᵀ * X) = (G * Xᵀ * A * X).trace⁻¹ • 1 := Iff.rfl

/-- The scaled redundant Stiefel feasible set for `(GRS)`, adding
$\mathrm{tr}(G X^\top A X)^{-1} (X X^\top) \preceq \mathrm{tr}(G X^\top A X)^{-1} I_n$ to
`scaledStiefelSet`. -/
noncomputable def scaledRedundantStiefelSet {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | X ≠ 0 ∧
    (G * Xᵀ * A * X).trace⁻¹ • (Xᵀ * X) = (G * Xᵀ * A * X).trace⁻¹ • 1 ∧
    (G * Xᵀ * A * X).trace⁻¹ • (X * Xᵀ) ≤ (G * Xᵀ * A * X).trace⁻¹ • 1}

/-- Definitional formula for `scaledRedundantStiefelSet`. -/
lemma scaledRedundantStiefelSet_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledRedundantStiefelSet G A = {X : Matrix (Fin n) (Fin p) ℝ | X ≠ 0 ∧
      (G * Xᵀ * A * X).trace⁻¹ • (Xᵀ * X) = (G * Xᵀ * A * X).trace⁻¹ • 1 ∧
      (G * Xᵀ * A * X).trace⁻¹ • (X * Xᵀ) ≤ (G * Xᵀ * A * X).trace⁻¹ • 1} := rfl

/-- Membership characterization for `scaledRedundantStiefelSet`. -/
@[simp, grind =]
lemma mem_scaledRedundantStiefelSet_iff {n p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ scaledRedundantStiefelSet G A ↔ X ≠ 0 ∧
      (G * Xᵀ * A * X).trace⁻¹ • (Xᵀ * X) = (G * Xᵀ * A * X).trace⁻¹ • 1 ∧
      (G * Xᵀ * A * X).trace⁻¹ • (X * Xᵀ) ≤ (G * Xᵀ * A * X).trace⁻¹ • 1 := Iff.rfl

/-- Optimal value of the generalized trace ratio problem `(GTRP)`. -/
noncomputable def gtrpValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (traceRatioObj G A B '' stiefelSet n p)

/-- Definitional formula for `gtrpValue`. -/
lemma gtrpValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    gtrpValue G A B = sSup (traceRatioObj G A B '' stiefelSet n p) := rfl

/-- Optimal value of the redundant-constraint reformulation `(GR)`. -/
noncomputable def grValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (traceRatioObj G A B '' redundantStiefelSet n p)

/-- Definitional formula for `grValue`. -/
lemma grValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    grValue G A B = sSup (traceRatioObj G A B '' redundantStiefelSet n p) := rfl

/-- Optimal value of the scaled reformulation `(GS)`. -/
noncomputable def gsValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (traceRatioObj G A B '' scaledStiefelSet G A)

/-- Definitional formula for `gsValue`. -/
lemma gsValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    gsValue G A B = sSup (traceRatioObj G A B '' scaledStiefelSet G A) := rfl

/-- Optimal value of the redundant and scaled reformulation `(GRS)`. -/
noncomputable def grsValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (traceRatioObj G A B '' scaledRedundantStiefelSet G A)

/-- Definitional formula for `grsValue`. -/
lemma grsValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    grsValue G A B = sSup (traceRatioObj G A B '' scaledRedundantStiefelSet G A) := rfl

/-- Objective function $(\mathrm{tr}(G X^\top B X) + \beta) / (\mathrm{tr}(G X^\top A X) + \alpha)$
of the non-homogeneous generalized trace ratio problem `(NGTRP)`. -/
noncomputable def ngtrpObj {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ((G * Xᵀ * B * X).trace + β) / ((G * Xᵀ * A * X).trace + α)

/-- Definitional formula for `ngtrpObj`. -/
lemma ngtrpObj_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) :
    ngtrpObj G A B α β = fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ((G * Xᵀ * B * X).trace + β) / ((G * Xᵀ * A * X).trace + α) := rfl

/-- Evaluation formula for `ngtrpObj`. -/
@[simp, grind =]
lemma ngtrpObj_apply {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    ngtrpObj G A B α β X = ((G * Xᵀ * B * X).trace + β) / ((G * Xᵀ * A * X).trace + α) := rfl

/-- Optimal value of the non-homogeneous generalized trace ratio problem `(NGTRP)` over
`stiefelSet n p`. -/
noncomputable def ngtrpValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) : ℝ :=
  sSup (ngtrpObj G A B α β '' stiefelSet n p)

/-- Definitional formula for `ngtrpValue`. -/
lemma ngtrpValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) :
    ngtrpValue G A B α β = sSup (ngtrpObj G A B α β '' stiefelSet n p) := rfl

/-! ### 2. Lagrangians, dual values, and SDP relaxation -/

/-- Lagrangian function $\Phi(X) + \mathrm{tr}(M(X^\top X - I_p))$ for `(GTRP)`. -/
noncomputable def gtrpLagrangian {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  traceRatioObj G A B X + (M * (Xᵀ * X - 1)).trace

/-- Definitional formula for `gtrpLagrangian`. -/
lemma gtrpLagrangian_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    gtrpLagrangian G A B M =
      fun X : Matrix (Fin n) (Fin p) ℝ ↦ traceRatioObj G A B X + (M * (Xᵀ * X - 1)).trace := rfl

/-- Evaluation formula for `gtrpLagrangian`. -/
@[simp, grind =]
lemma gtrpLagrangian_apply {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    gtrpLagrangian G A B M X = traceRatioObj G A B X + (M * (Xᵀ * X - 1)).trace := rfl

/-- Extended-real Lagrangian dual value $\inf_{M \in \mathbb{S}^p} \sup_{X \neq 0}
L_{\mathrm{GTRP}}(X, M)$ of `(GTRP)`. -/
noncomputable def gtrpDualValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : EReal :=
  ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
    ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
      ((gtrpLagrangian G A B M.1 X.1 : ℝ) : EReal)

/-- Definitional formula for `gtrpDualValue`. -/
lemma gtrpDualValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    gtrpDualValue G A B = ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
      ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
        ((gtrpLagrangian G A B M.1 X.1 : ℝ) : EReal) := rfl

/-- Lagrangian function $\Phi(X) + \mathrm{tr}(M(X^\top X - I_p)) + \mathrm{tr}(W(I_n - X X^\top))$
for `(GR)`. -/
noncomputable def grLagrangian {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  traceRatioObj G A B X + (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace

/-- Definitional formula for `grLagrangian`. -/
lemma grLagrangian_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    grLagrangian G A B M W = fun X : Matrix (Fin n) (Fin p) ℝ ↦
      traceRatioObj G A B X + (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace := rfl

/-- Evaluation formula for `grLagrangian`. -/
@[simp, grind =]
lemma grLagrangian_apply {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    grLagrangian G A B M W X =
      traceRatioObj G A B X + (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace := rfl

/-- Extended-real Lagrangian dual value $\inf_{M \in \mathbb{S}^p,\, W \succeq 0} \sup_{X \neq 0}
L_{\mathrm{GR}}(X, M, W)$ of `(GR)`. -/
noncomputable def grDualValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : EReal :=
  ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
    ⨅ W : {W : Matrix (Fin n) (Fin n) ℝ // W.PosSemidef},
      ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
        ((grLagrangian G A B M.1 W.1 X.1 : ℝ) : EReal)

/-- Definitional formula for `grDualValue`. -/
lemma grDualValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    grDualValue G A B = ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
      ⨅ W : {W : Matrix (Fin n) (Fin n) ℝ // W.PosSemidef},
        ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
          ((grLagrangian G A B M.1 W.1 X.1 : ℝ) : EReal) := rfl

/-- Lagrangian function $(\mathrm{tr}(G X^\top B X) + \mathrm{tr}(M(X^\top X - I_p))) /
\mathrm{tr}(G X^\top A X)$ for `(GS)`. -/
noncomputable def gsLagrangian {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ((G * Xᵀ * B * X).trace + (M * (Xᵀ * X - 1)).trace) / (G * Xᵀ * A * X).trace

/-- Definitional formula for `gsLagrangian`. -/
lemma gsLagrangian_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    gsLagrangian G A B M = fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ((G * Xᵀ * B * X).trace + (M * (Xᵀ * X - 1)).trace) / (G * Xᵀ * A * X).trace := rfl

/-- Evaluation formula for `gsLagrangian`. -/
@[simp, grind =]
lemma gsLagrangian_apply {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    gsLagrangian G A B M X =
      ((G * Xᵀ * B * X).trace + (M * (Xᵀ * X - 1)).trace) / (G * Xᵀ * A * X).trace := rfl

/-- Extended-real Lagrangian dual value $\inf_{M \in \mathbb{S}^p} \sup_{X \neq 0}
L_{\mathrm{GS}}(X, M)$ of `(GS)`. -/
noncomputable def gsDualValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : EReal :=
  ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
    ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
      ((gsLagrangian G A B M.1 X.1 : ℝ) : EReal)

/-- Definitional formula for `gsDualValue`. -/
lemma gsDualValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    gsDualValue G A B = ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
      ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
        ((gsLagrangian G A B M.1 X.1 : ℝ) : EReal) := rfl

/-- Lagrangian function $(\mathrm{tr}(G X^\top B X) - \mathrm{tr}(M(X^\top X - I_p)) +
\mathrm{tr}(W(I_n - X X^\top))) / \mathrm{tr}(G X^\top A X)$ for `(GRS)`. -/
noncomputable def grsLagrangian {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ((G * Xᵀ * B * X).trace - (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace) /
    (G * Xᵀ * A * X).trace

/-- Definitional formula for `grsLagrangian`. -/
lemma grsLagrangian_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    grsLagrangian G A B M W = fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ((G * Xᵀ * B * X).trace - (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace) /
        (G * Xᵀ * A * X).trace := rfl

/-- Evaluation formula for `grsLagrangian`. -/
@[simp, grind =]
lemma grsLagrangian_apply {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    grsLagrangian G A B M W X =
      ((G * Xᵀ * B * X).trace - (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace) /
        (G * Xᵀ * A * X).trace := rfl

/-- Extended-real Lagrangian dual value $\inf_{M \in \mathbb{S}^p,\, W \succeq 0} \sup_{X \neq 0}
L_{\mathrm{GRS}}(X, M, W)$ of `(GRS)`. -/
noncomputable def grsDualValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : EReal :=
  ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
    ⨅ W : {W : Matrix (Fin n) (Fin n) ℝ // W.PosSemidef},
      ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
        ((grsLagrangian G A B M.1 W.1 X.1 : ℝ) : EReal)

/-- Definitional formula for `grsDualValue`. -/
lemma grsDualValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    grsDualValue G A B = ⨅ M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsSymm},
      ⨅ W : {W : Matrix (Fin n) (Fin n) ℝ // W.PosSemidef},
        ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
          ((grsLagrangian G A B M.1 W.1 X.1 : ℝ) : EReal) := rfl

/-- Feasibility predicate for a scalar $\mu \in \mathbb{R}$ in the semidefinite programming
relaxation of `(GTRP)`: there exist symmetric $M \in \mathbb{S}^p$ and positive semidefinite
$W \in \mathbb{S}^n$ with
$\mu (G \otimes A) - G \otimes B + M \otimes I_n + I_p \otimes W \succeq 0$
and $\mathrm{tr}(M) + \mathrm{tr}(W) \le 0$. -/
def gtrpSdpFeasible {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℝ) : Prop :=
  ∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
    M.IsSymm ∧ W.PosSemidef ∧
      0 ≤ μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧
      M.trace + W.trace ≤ 0

/-- Definitional formula for `gtrpSdpFeasible`. -/
lemma gtrpSdpFeasible_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    gtrpSdpFeasible G A B μ = (∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      M.IsSymm ∧ W.PosSemidef ∧
        0 ≤ μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧
        M.trace + W.trace ≤ 0) := rfl

/-- Characterization of `gtrpSdpFeasible`. -/
@[simp, grind =]
lemma gtrpSdpFeasible_iff {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    gtrpSdpFeasible G A B μ ↔ ∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      M.IsSymm ∧ W.PosSemidef ∧
        0 ≤ μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧
        M.trace + W.trace ≤ 0 := Iff.rfl

/-- Optimal value $\inf \{\mu \in \mathbb{R} : \text{gtrpSdpFeasible } G\ A\ B\ \mu\}$ of the
semidefinite programming relaxation of `(GTRP)`. -/
noncomputable def gtrpSdpValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {μ : ℝ | gtrpSdpFeasible G A B μ}

/-- Definitional formula for `gtrpSdpValue`. -/
lemma gtrpSdpValue_def {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    gtrpSdpValue G A B = sInf {μ : ℝ | gtrpSdpFeasible G A B μ} := rfl

/-! ### 3. Kronecker product identities and positive definiteness -/

/-- Kronecker trace identity for a symmetric left factor:
$\mathrm{tr}(H X^\top Q X) = \mathrm{vec}(X)^\top (H \otimes Q) \mathrm{vec}(X)$ when
$H^\top = H$. -/
theorem trace_mul_transpose_mul_eq_vec {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    (Q : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    (H * Xᵀ * Q * X).trace = X.vec ⬝ᵥ (H ⊗ₖ Q) *ᵥ X.vec := by
  rw [hH.vec_dotProduct_kronecker_mulVec_vec X Q X, Matrix.trace_mul_comm (Xᵀ * Q * X) H]
  simp only [Matrix.mul_assoc]

/-- Kronecker trace identity for a symmetric factor on the right outer product:
$\mathrm{tr}(W X X^\top) = \mathrm{vec}(X)^\top (I_p \otimes W) \mathrm{vec}(X)$ when
$W^\top = W$. -/
theorem trace_mul_mul_transpose_eq_vec {n p : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (W * (X * Xᵀ)).trace =
      X.vec ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec := by
  rw [← trace_mul_transpose_mul_eq_vec (Matrix.isSymm_one (n := Fin p)) W X, Matrix.one_mul]
  calc (W * (X * Xᵀ)).trace
    _ = ((W * (X * Xᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (X * Xᵀ * W).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq]
    _ = (X * (Xᵀ * W)).trace := by rw [Matrix.mul_assoc]
    _ = (Xᵀ * W * X).trace := Matrix.trace_mul_comm X (Xᵀ * W)

/-- Inversion distributes over the Kronecker product of invertible square matrices:
$(G \otimes A)^{-1} = G^{-1} \otimes A^{-1}$. -/
theorem kronecker_inv_eq {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hA : IsUnit A) :
    (G ⊗ₖ A)⁻¹ = G⁻¹ ⊗ₖ A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG),
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_kronecker_one]

/-- Mixed-product property of the Kronecker product:
$(A \otimes C)(B \otimes D) = (AB) \otimes (CD)$. -/
theorem kronecker_mul_kronecker {l m n p q r : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin r) ℝ) :
    (A ⊗ₖ C) * (B ⊗ₖ D) = (A * B) ⊗ₖ (C * D) :=
  (Matrix.mul_kronecker_mul A B C D).symm

/-- For positive definite $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$, the quadratic trace
$\mathrm{tr}(G X^\top A X)$ is strictly positive whenever $X \neq 0$. -/
theorem trace_pos_of_posDef {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ≠ 0) :
    0 < (G * Xᵀ * A * X).trace := by
  have hGsymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  rw [trace_mul_transpose_mul_eq_vec hGsymm A X]
  have hXvec : X.vec ≠ 0 := mt Matrix.vec_eq_zero_iff.mp hX
  simpa only [star_trivial] using (hG.kronecker hA).dotProduct_mulVec_pos hXvec

/-! ### 4. Stiefel manifold properties and problem equivalences -/

/-- Continuity of finite sums of real-valued continuous functions. -/
private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The Stiefel manifold `stiefelSet n p` is nonempty whenever $p \le n$. -/
theorem stiefelSet_nonempty {n p : ℕ} (hp : p ≤ n) :
    (stiefelSet n p).Nonempty := by
  refine ⟨Matrix.of fun (i : Fin n) (j : Fin p) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, ?_⟩
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hj : (j : ℕ) < n := lt_of_lt_of_le j.2 hp
  rw [Finset.sum_eq_single ⟨j.1, hj⟩]
  · simp only [↓reduceIte, one_mul]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (Fin.ext h1))
    · exact False.elim (h1 (congrArg Fin.val h2))
    · rfl
  · intro i _ hi
    have hij : (i : ℕ) ≠ j.1 := fun h ↦ hi (Fin.ext h)
    simp [hij]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- When $p > 0$, every matrix on the Stiefel manifold `stiefelSet n p` is nonzero. -/
theorem ne_zero_of_mem_stiefelSet {n p : ℕ} (hp : 0 < p)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ stiefelSet n p) : X ≠ 0 := by
  rintro rfl
  rw [mem_stiefelSet_iff, Matrix.transpose_zero, Matrix.zero_mul] at hX
  have h01 : (0 : Matrix (Fin p) (Fin p) ℝ) ⟨0, hp⟩ ⟨0, hp⟩ =
      (1 : Matrix (Fin p) (Fin p) ℝ) ⟨0, hp⟩ ⟨0, hp⟩ := congrFun (congrFun hX _) _
  simp at h01

/-- Continuity of matrix entry projections on `Matrix (Fin n) (Fin p) ℝ`. -/
private lemma continuous_matrix_entry {n p : ℕ} (i : Fin n) (j : Fin p) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X i j) :=
  (continuous_apply j).comp (continuous_apply i)

/-- The Stiefel manifold `stiefelSet n p` is closed in `Matrix (Fin n) (Fin p) ℝ`. -/
theorem isClosed_stiefelSet (n p : ℕ) : IsClosed (stiefelSet n p) := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ Xᵀ * X) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_sum Finset.univ (fun k (X : Matrix (Fin n) (Fin p) ℝ) ↦ X k i * X k j)
      fun k _ ↦ (continuous_matrix_entry k i).mul (continuous_matrix_entry k j)
  exact isClosed_singleton.preimage hcont

/-- Every entry of a matrix in `stiefelSet n p` lies in `[-1, 1]`. -/
private lemma mem_Icc_of_mem_stiefelSet {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ stiefelSet n p) (i : Fin n) (j : Fin p) :
    X i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcol : ∑ k : Fin n, X k j ^ 2 = 1 := by
    have hjj : (Xᵀ * X) j j = (1 : Matrix (Fin p) (Fin p) ℝ) j j :=
      congrFun (congrFun hX j) j
    simpa [Matrix.mul_apply, sq] using hjj
  have hsq : X i j ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (X k j)) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

/-- The Stiefel manifold `stiefelSet n p` is compact in `Matrix (Fin n) (Fin p) ℝ`. -/
theorem isCompact_stiefelSet (n p : ℕ) : IsCompact (stiefelSet n p) := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin p ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_stiefelSet n p) fun X hX ↦ ?_
  simp only [Set.mem_univ_pi]
  exact fun i j ↦ mem_Icc_of_mem_stiefelSet hX i j

/-- Any matrix $X \in \mathbb{R}^{n \times p}$ with $X^\top X = I_p$ satisfies
$X X^\top \preceq I_n$. -/
theorem mul_transpose_self_le_one_of_mem_stiefelSet {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ stiefelSet n p) :
    X * Xᵀ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [mem_stiefelSet_iff] at hX
  rw [Matrix.le_iff]
  set P : Matrix (Fin n) (Fin n) ℝ := 1 - X * Xᵀ
  have hPh : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul]
    rfl
  have hPP : Pᴴ * P = P := by
    rw [hPh]
    calc (1 - X * Xᵀ) * (1 - X * Xᵀ)
      _ = 1 - X * Xᵀ - X * Xᵀ + X * (Xᵀ * X) * Xᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - X * Xᵀ := by
          rw [hX, Matrix.mul_one]
          abel
  rw [← hPP]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- Adding the redundant constraint $X X^\top \preceq I_n$ leaves the Stiefel feasible set
unchanged: `redundantStiefelSet n p = stiefelSet n p`. -/
theorem redundantStiefelSet_eq_stiefelSet (n p : ℕ) :
    redundantStiefelSet n p = stiefelSet n p := by
  ext X
  simp only [mem_redundantStiefelSet_iff, mem_stiefelSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mul_transpose_self_le_one_of_mem_stiefelSet h⟩⟩

/-- For positive definite $G$ and $A$ and $p > 0$, the scaled feasible set of `(GS)` coincides with
the Stiefel manifold `stiefelSet n p`. -/
theorem scaledStiefelSet_eq_stiefelSet {n p : ℕ} (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) :
    scaledStiefelSet G A = stiefelSet n p := by
  ext X
  simp only [mem_scaledStiefelSet_iff, mem_stiefelSet_iff]
  refine ⟨fun ⟨hX0, hEq⟩ ↦ ?_, fun hX ↦ ⟨ne_zero_of_mem_stiefelSet hp hX, by rw [hX]⟩⟩
  have hpos : 0 < (G * Xᵀ * A * X).trace := trace_pos_of_posDef hG hA hX0
  exact (smul_right_inj (inv_ne_zero hpos.ne')).mp hEq

/-- For positive definite $G$ and $A$ and $p > 0$, the scaled redundant feasible set of `(GRS)`
coincides with the Stiefel manifold `stiefelSet n p`. -/
theorem scaledRedundantStiefelSet_eq_stiefelSet {n p : ℕ} (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) :
    scaledRedundantStiefelSet G A = stiefelSet n p := by
  ext X
  simp only [mem_scaledRedundantStiefelSet_iff, mem_stiefelSet_iff]
  refine ⟨fun ⟨hX0, hEq, _⟩ ↦ ?_, fun hX ↦ ?_⟩
  · have hpos : 0 < (G * Xᵀ * A * X).trace := trace_pos_of_posDef hG hA hX0
    exact (smul_right_inj (inv_ne_zero hpos.ne')).mp hEq
  · have hX0 : X ≠ 0 := ne_zero_of_mem_stiefelSet hp hX
    have hnonneg : 0 ≤ (G * Xᵀ * A * X).trace⁻¹ :=
      inv_nonneg.mpr (trace_pos_of_posDef hG hA hX0).le
    have hle : X * Xᵀ ≤ 1 := mul_transpose_self_le_one_of_mem_stiefelSet hX
    refine ⟨hX0, by rw [hX], ?_⟩
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hle).smul hnonneg

/-- When $p = 0$, `stiefelSet n 0` is the singleton `{0}`. -/
private lemma stiefelSet_zero_eq (n : ℕ) : stiefelSet n 0 = {0} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨Subsingleton.elim _ _, fun X _ ↦ Subsingleton.elim X 0⟩

/-- Kronecker-product form of `traceRatioObj` for symmetric $G$:
$\Phi(X) = (\mathrm{vec}(X)^\top (G \otimes B) \mathrm{vec}(X)) /
(\mathrm{vec}(X)^\top (G \otimes A) \mathrm{vec}(X))$. -/
theorem traceRatioObj_eq_vec {n p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm)
    (A B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    traceRatioObj G A B X =
      (X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec) := by
  rw [traceRatioObj_apply, trace_mul_transpose_mul_eq_vec hG B X,
    trace_mul_transpose_mul_eq_vec hG A X]

/-- The optimal value of `(GR)` equals the optimal value of `(GTRP)`. -/
theorem grValue_eq_gtrpValue {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    grValue G A B = gtrpValue G A B := by
  rw [grValue_def, gtrpValue_def, redundantStiefelSet_eq_stiefelSet]

/-- For positive definite $G$ and $A$, the optimal value of `(GS)` equals the optimal value of
`(GTRP)`. -/
theorem gsValue_eq_gtrpValue {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) :
    gsValue G A B = gtrpValue G A B := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hemp : scaledStiefelSet G A = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hX ↦ hX.1 (Subsingleton.elim X 0)
    rw [gsValue_def, gtrpValue_def, hemp, stiefelSet_zero_eq, Set.image_empty,
      Set.image_singleton, Real.sSup_empty, csSup_singleton, traceRatioObj_apply]
    simp [Matrix.trace]
  · rw [gsValue_def, gtrpValue_def, scaledStiefelSet_eq_stiefelSet hp hG hA]

/-- For positive definite $G$ and $A$, the optimal value of `(GRS)` equals the optimal value of
`(GTRP)`. -/
theorem grsValue_eq_gtrpValue {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) :
    grsValue G A B = gtrpValue G A B := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hemp : scaledRedundantStiefelSet G A = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hX ↦ hX.1 (Subsingleton.elim X 0)
    rw [grsValue_def, gtrpValue_def, hemp, stiefelSet_zero_eq, Set.image_empty,
      Set.image_singleton, Real.sSup_empty, csSup_singleton, traceRatioObj_apply]
    simp [Matrix.trace]
  · rw [grsValue_def, gtrpValue_def, scaledRedundantStiefelSet_eq_stiefelSet hp hG hA]

/-- Continuity of `traceRatioObj G A B` on `stiefelSet n p` when $p > 0$ and $G, A$ are positive
definite. -/
private lemma continuousOn_traceRatioObj_stiefelSet {n p : ℕ} (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn (traceRatioObj G A B) (stiefelSet n p) := by
  have htr : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (G * Xᵀ * M * X).trace) := by
    intro M
    refine continuous_sum Finset.univ
      (fun i (X : Matrix (Fin n) (Fin p) ℝ) ↦ (G * Xᵀ * M * X) i i) fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine continuous_sum Finset.univ
      (fun j (X : Matrix (Fin n) (Fin p) ℝ) ↦
        (∑ k, (∑ l, G i l * X k l) * M k j) * X j i) fun j _ ↦ Continuous.mul ?_ ?_
    · refine continuous_sum Finset.univ
        (fun k (X : Matrix (Fin n) (Fin p) ℝ) ↦ (∑ l, G i l * X k l) * M k j) fun k _ ↦
        Continuous.mul ?_ continuous_const
      refine continuous_sum Finset.univ
        (fun l (X : Matrix (Fin n) (Fin p) ℝ) ↦ G i l * X k l) fun l _ ↦
        Continuous.mul continuous_const (continuous_matrix_entry k l)
    · exact continuous_matrix_entry j i
  refine (htr B).continuousOn.div (htr A).continuousOn fun X hX ↦ ?_
  exact (trace_pos_of_posDef hG hA (ne_zero_of_mem_stiefelSet hp hX)).ne'

/-- When $p \le n$ and $G, A$ are positive definite, `(GTRP)` attains its optimal value on
`stiefelSet n p`. -/
theorem exists_mem_stiefelSet_traceRatioObj_eq_gtrpValue {n p : ℕ} (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ X ∈ stiefelSet n p, traceRatioObj G A B X = gtrpValue G A B := by
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · refine ⟨0, by rw [stiefelSet_zero_eq, Set.mem_singleton_iff], ?_⟩
    rw [gtrpValue_def, stiefelSet_zero_eq, Set.image_singleton, csSup_singleton]
  · obtain ⟨X, hX, hmax⟩ := (isCompact_stiefelSet n p).exists_isMaxOn (stiefelSet_nonempty hp)
      (continuousOn_traceRatioObj_stiefelSet hpos hG hA B)
    refine ⟨X, hX, le_antisymm ?_ ?_⟩
    · exact le_csSup ⟨traceRatioObj G A B X, by rintro _ ⟨Y, hY, rfl⟩; exact hmax hY⟩
        ⟨X, hX, rfl⟩
    · exact csSup_le ⟨traceRatioObj G A B X, ⟨X, hX, rfl⟩⟩
        (by rintro _ ⟨Y, hY, rfl⟩; exact hmax hY)

/-- Upper-bound characterization of the optimal value of `(GTRP)`:
`gtrpValue G A B ≤ μ` if and only if `traceRatioObj G A B X ≤ μ` for all
$X \in \mathrm{stiefelSet}(n, p)$. -/
theorem gtrpValue_le_iff {n p : ℕ} (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    gtrpValue G A B ≤ μ ↔ ∀ X ∈ stiefelSet n p, traceRatioObj G A B X ≤ μ := by
  obtain ⟨X₀, hX₀, hEq⟩ := exists_mem_stiefelSet_traceRatioObj_eq_gtrpValue hp hG hA B
  refine ⟨fun hle X hX ↦ ?_, fun hle ↦ hEq ▸ hle X₀ hX₀⟩
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · rw [Subsingleton.elim X X₀, hEq]
    exact hle
  · have hbdd : BddAbove (traceRatioObj G A B '' stiefelSet n p) :=
      ((isCompact_stiefelSet n p).image_of_continuousOn
        (continuousOn_traceRatioObj_stiefelSet hpos hG hA B)).bddAbove
    exact (le_csSup hbdd ⟨X, hX, rfl⟩).trans hle

/-- Trace-inequality characterization of `gtrpValue G A B ≤ μ` for $0 < p \le n$ and positive
definite $G, A$: `gtrpValue G A B ≤ μ` if and only if
$0 \le \mathrm{tr}(G X^\top (\mu A - B) X)$ for every $X \in \mathrm{stiefelSet}(n, p)$. -/
theorem gtrpValue_le_iff_trace_nonneg {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    gtrpValue G A B ≤ μ ↔
      ∀ X ∈ stiefelSet n p, 0 ≤ (G * Xᵀ * (μ • A - B) * X).trace := by
  rw [gtrpValue_le_iff hp hG hA B μ]
  refine forall₂_congr fun X hX ↦ ?_
  have hden : 0 < (G * Xᵀ * A * X).trace :=
    trace_pos_of_posDef hG hA (ne_zero_of_mem_stiefelSet hpos hX)
  have htr : (G * Xᵀ * (μ • A - B) * X).trace =
      μ * (G * Xᵀ * A * X).trace - (G * Xᵀ * B * X).trace := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [traceRatioObj_apply, div_le_iff₀ hden, htr, sub_nonneg]

/-! ### 5. Non-homogeneous `(NGTRP)` equivalence and SDP weak duality -/

/-- On the Stiefel manifold $X^\top X = I_p$, shifting a symmetric matrix $M$ by
$(c / \mathrm{tr}(G)) I_n$ shifts $\mathrm{tr}(G X^\top M X)$ by $c$ whenever
$\mathrm{tr}(G) \neq 0$. -/
theorem trace_mul_transpose_mul_add_smul_one {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hGtr : G.trace ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ stiefelSet n p) :
    (G * Xᵀ * (M + (c / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)) * X).trace =
      (G * Xᵀ * M * X).trace + c := by
  rw [mem_stiefelSet_iff] at hX
  have hGX : (G * Xᵀ * X).trace = G.trace := by
    rw [Matrix.mul_assoc G Xᵀ X, hX, Matrix.mul_one]
  calc (G * Xᵀ * (M + (c / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)) * X).trace
    _ = (G * Xᵀ * M * X).trace + (c / G.trace) * (G * Xᵀ * X).trace := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    _ = (G * Xᵀ * M * X).trace + c := by
        rw [hGX, div_mul_cancel₀ c hGtr]

/-- Pointwise equivalence between the non-homogeneous objective `ngtrpObj G A B α β` and the
homogeneous objective `traceRatioObj G (A + (α / G.trace) • 1) (B + (β / G.trace) • 1)` on
`stiefelSet n p` when $p > 0$ and $G \succ 0$. -/
theorem ngtrpObj_eq_traceRatioObj {n p : ℕ} (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef)
    (A B : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ stiefelSet n p) :
    ngtrpObj G A B α β X =
      traceRatioObj G
        (A + (α / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (B + (β / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)) X := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hGtr : G.trace ≠ 0 := hG.trace_pos.ne'
  rw [ngtrpObj_apply, traceRatioObj_apply,
    trace_mul_transpose_mul_add_smul_one hGtr B β hX,
    trace_mul_transpose_mul_add_smul_one hGtr A α hX]

/-- Equivalence of optimal values between `(NGTRP)` and its homogeneous `(GTRP)` reformulation
when $p > 0$ and $G \succ 0$. -/
theorem ngtrpValue_eq_gtrpValue {n p : ℕ} (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef)
    (A B : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    ngtrpValue G A B α β =
      gtrpValue G
        (A + (α / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (B + (β / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [ngtrpValue_def, gtrpValue_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  exact ⟨fun ⟨X, hX, h⟩ ↦ ⟨X, hX, h ▸ (ngtrpObj_eq_traceRatioObj hp hG A B α β hX).symm⟩,
    fun ⟨X, hX, h⟩ ↦ ⟨X, hX, h ▸ ngtrpObj_eq_traceRatioObj hp hG A B α β hX⟩⟩

/-- Preserves positive definiteness of $A$ under nonnegative diagonal shift
$A + (\alpha / \mathrm{tr}(G)) I_n$ when $p > 0$, $G \succ 0$, and $\alpha \ge 0$. -/
theorem posDef_add_div_trace_one {n p : ℕ} (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    (A + (α / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hnonneg : 0 ≤ α / G.trace := div_nonneg hα hG.trace_pos.le
  exact hA.add_posSemidef (Matrix.PosSemidef.one.smul hnonneg)

/-- Counterexample showing that the extraneous factor $1 / p$ in Section 3.2 (Remark 1) of the
source paper changes the optimal value of `(NGTRP)` for $n = p = 2$, $G = I_2$, $A = I_2$,
$B = 0$, $\alpha = 0$, and $\beta = 2$. -/
theorem ngtrp_paper_shift_ne :
    let n : ℕ := 2
    let p : ℕ := 2
    let G : Matrix (Fin p) (Fin p) ℝ := 1
    let A : Matrix (Fin n) (Fin n) ℝ := 1
    let B : Matrix (Fin n) (Fin n) ℝ := 0
    let α : ℝ := 0
    let β : ℝ := 2
    gtrpValue G
        (A + (α / ((p : ℝ) * G.trace)) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (B + (β / ((p : ℝ) * G.trace)) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≠
      ngtrpValue G A B α β := by
  intro n p G A B α β
  have hGtr : G.trace = 2 := by simp [G, p]
  have h1mem : (1 : Matrix (Fin n) (Fin p) ℝ) ∈ stiefelSet n p := by
    rw [mem_stiefelSet_iff, Matrix.transpose_one, Matrix.one_mul]
  have himg1 : traceRatioObj G
      (A + (α / ((p : ℝ) * G.trace)) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (B + (β / ((p : ℝ) * G.trace)) • (1 : Matrix (Fin n) (Fin n) ℝ)) ''
      stiefelSet n p = {1 / 2} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨1, h1mem, ?_⟩, ?_⟩
    · simp only [traceRatioObj_apply, G, A, B, α, β, p, hGtr, Matrix.one_mul,
        Matrix.transpose_one, zero_div, zero_smul, add_zero, zero_add, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, Nat.cast_ofNat, smul_eq_mul]
      norm_num
    · rintro y ⟨X, hX, rfl⟩
      have htr : (Xᵀ * X).trace = 2 := by rw [mem_stiefelSet_iff.mp hX]; simp [p]
      simp only [traceRatioObj_apply, G, A, B, α, β, p, hGtr, Matrix.one_mul, zero_div,
        zero_smul, add_zero, zero_add]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, htr]
      norm_num
  have himg2 : ngtrpObj G A B α β '' stiefelSet n p = {1} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨1, h1mem, by simp [G, A, B, α, β, p]⟩, ?_⟩
    rintro y ⟨X, hX, rfl⟩
    have htr : (Xᵀ * X).trace = 2 := by rw [mem_stiefelSet_iff.mp hX]; simp [p]
    simp [G, A, B, α, β, htr]
  rw [gtrpValue_def, himg1, ngtrpValue_def, himg2, csSup_singleton, csSup_singleton]
  norm_num

/-- Every SDP-feasible scalar $\mu$ is an upper bound on `gtrpValue G A B` when $0 < p \le n$ and
$G, A$ are positive definite. -/
theorem le_of_gtrpSdpFeasible {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hfeas : gtrpSdpFeasible G A B μ) :
    gtrpValue G A B ≤ μ := by
  rw [gtrpValue_le_iff_trace_nonneg hpos hp hG hA B μ]
  intro X hX
  obtain ⟨M, W, hMsymm, hWpsd, hpsd, htr⟩ := hfeas
  have hGsymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have hWsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hWpsd.isHermitian
  have hquad : 0 ≤ X.vec ⬝ᵥ
      (μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec := by
    simpa only [star_trivial] using (Matrix.LE.le.posSemidef hpsd).dotProduct_mulVec_nonneg X.vec
  have hexpand : X.vec ⬝ᵥ
      (μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec =
      (G * Xᵀ * (μ • A - B) * X).trace + M.trace + (W * (X * Xᵀ)).trace := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [← trace_mul_transpose_mul_eq_vec hGsymm A X,
      ← trace_mul_transpose_mul_eq_vec hGsymm B X,
      ← trace_mul_transpose_mul_eq_vec hMsymm 1 X,
      ← trace_mul_mul_transpose_eq_vec hWsymm X]
    have hMtr : (M * Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * X).trace = M.trace := by
      rw [Matrix.mul_one, Matrix.mul_assoc M Xᵀ X, mem_stiefelSet_iff.mp hX, Matrix.mul_one]
    have hObj : μ * (G * Xᵀ * A * X).trace - (G * Xᵀ * B * X).trace =
        (G * Xᵀ * (μ • A - B) * X).trace := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    linarith
  have hWle : (W * (X * Xᵀ)).trace ≤ W.trace := by
    have hnonneg : 0 ≤ (W * (1 - X * Xᵀ)).trace :=
      hWpsd.trace_mul_nonneg (Matrix.le_iff.mp (mul_transpose_self_le_one_of_mem_stiefelSet hX))
    have hsub : (W * (1 - X * Xᵀ)).trace = W.trace - (W * (X * Xᵀ)).trace := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    linarith
  linarith

/-- Continuity of the quadratic form `v ↦ v ⬝ᵥ Q *ᵥ v` on `ι → ℝ`. -/
private lemma continuous_dotProduct_mulVec {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ Q *ᵥ v) := by
  refine continuous_sum Finset.univ _ fun i _ ↦ (continuous_apply i).mul ?_
  exact continuous_sum Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- Existence of a feasible scalar $\mu$ for the SDP relaxation of `(GTRP)` when $0 < p \le n$,
$G, A$ are positive definite, and $B$ is symmetric. -/
theorem exists_gtrpSdpFeasible {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    ∃ μ : ℝ, gtrpSdpFeasible G A B μ := by
  classical
  let S : Set (Fin p × Fin n → ℝ) := {v | ∑ i, v i ^ 2 = 1}
  let i₀ : Fin p × Fin n := (⟨0, hpos⟩, ⟨0, lt_of_lt_of_le hpos hp⟩)
  let v₀ : Fin p × Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hSne : S.Nonempty := ⟨v₀, by
    change ∑ i, v₀ i ^ 2 = 1
    rw [Finset.sum_eq_single i₀] <;> simp [v₀]⟩
  have hSclosed : IsClosed S := isClosed_singleton.preimage
    (continuous_sum Finset.univ _ fun i _ ↦ (continuous_apply i).pow 2)
  have hScompact : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin p × Fin n ↦
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))).of_isClosed_subset
      hSclosed fun v hv ↦ ?_
    simp only [Set.mem_univ_pi]
    intro i
    have hle : v i ^ 2 ≤ 1 := hv ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j))
      (Finset.mem_univ i)
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨v₁, hv₁, hmin⟩ :=
    hScompact.exists_isMinOn hSne (continuous_dotProduct_mulVec (G ⊗ₖ A)).continuousOn
  obtain ⟨v₂, hv₂, hmax⟩ :=
    hScompact.exists_isMaxOn hSne (continuous_dotProduct_mulVec (G ⊗ₖ B)).continuousOn
  have hv₁_ne : v₁ ≠ 0 := by rintro rfl; simp [S] at hv₁
  have hm_pos : 0 < v₁ ⬝ᵥ (G ⊗ₖ A) *ᵥ v₁ := by
    simpa only [star_trivial] using (hG.kronecker hA).dotProduct_mulVec_pos hv₁_ne
  let μ : ℝ := max 0 ((v₂ ⬝ᵥ (G ⊗ₖ B) *ᵥ v₂) / (v₁ ⬝ᵥ (G ⊗ₖ A) *ᵥ v₁))
  refine ⟨μ, 0, 0, Matrix.isSymm_zero, Matrix.PosSemidef.zero, ?_, by simp⟩
  rw [Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, add_zero,
    Matrix.nonneg_iff_posSemidef]
  have hHerm : (μ • (G ⊗ₖ A) - G ⊗ₖ B).IsHermitian := by
    have hGA : (G ⊗ₖ A).IsHermitian := (hG.kronecker hA).isHermitian
    have hGB : (G ⊗ₖ B).IsHermitian := by
      change (G ⊗ₖ B)ᴴ = G ⊗ₖ B
      rw [Matrix.conjTranspose_kronecker, hG.isHermitian.eq,
        Matrix.isHermitian_iff_isSymm.mpr hB]
    exact (hGA.smul (IsSelfAdjoint.all μ)).sub hGB
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  simp only [star_trivial]
  by_cases hv : v = 0
  · subst hv; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    have hs_pos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hk)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k))
    let r : ℝ := √(∑ i, v i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    let u : Fin p × Fin n → ℝ := r⁻¹ • v
    have huS : u ∈ S := by
      change ∑ i, (r⁻¹ • v) i ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
    have hu_nonneg : 0 ≤ u ⬝ᵥ (μ • (G ⊗ₖ A) - G ⊗ₖ B) *ᵥ u := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      calc u ⬝ᵥ (G ⊗ₖ B) *ᵥ u
        _ ≤ v₂ ⬝ᵥ (G ⊗ₖ B) *ᵥ v₂ := hmax huS
        _ = ((v₂ ⬝ᵥ (G ⊗ₖ B) *ᵥ v₂) / (v₁ ⬝ᵥ (G ⊗ₖ A) *ᵥ v₁)) *
              (v₁ ⬝ᵥ (G ⊗ₖ A) *ᵥ v₁) := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ μ * (v₁ ⬝ᵥ (G ⊗ₖ A) *ᵥ v₁) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hm_pos.le
        _ ≤ μ * (u ⬝ᵥ (G ⊗ₖ A) *ᵥ u) :=
            mul_le_mul_of_nonneg_left (hmin huS) (le_max_left _ _)
    have hv_eq : v = r • u := by ext i; simp [u, r, mul_inv_cancel_left₀ hr_pos.ne']
    rw [hv_eq]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg hr_pos.le (mul_nonneg hr_pos.le hu_nonneg)

/-- Weak duality between `(GTRP)` and its semidefinite programming relaxation: whenever
$0 < p \le n$, $G, A$ are positive definite, and $B$ is symmetric,
`gtrpValue G A B ≤ gtrpSdpValue G A B`. -/
theorem gtrpValue_le_gtrpSdpValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    gtrpValue G A B ≤ gtrpSdpValue G A B := by
  rw [gtrpSdpValue_def]
  exact le_csInf (exists_gtrpSdpFeasible hpos hp hG hA hB)
    fun μ hμ ↦ le_of_gtrpSdpFeasible hpos hp hG hA hμ

end Papers.arxiv_2411_09187
