module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13090.FundamentalLemma
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

import Mathlib.Algebra.Order.Star.Real

/-!
# Data-Enabled Predictive Control Models, Hankel Gramians, and Rank Identities

This module formalizes the model-based optimal control problem (OCP), data-enabled predictive
control (DeePC) matrices $\mathcal{S}$ and $\mathcal{P}$, data-driven quadratic program (DOCP),
setpoint-tracking extension, and exact spectral and rank properties from Section 2 (`main.tex`,
lines 145–179) and Section 5 (`main.tex`, line 374) of Philipp Schmitz, Manuel Schaller, Matthias
Voigt, and Karl Worthmann, *"Fast and memory-efficient optimization for large-scale data-driven
predictive control"* (`arXiv:2402.13090v1`):

1. **Model-based optimal control problem (OCP)**: quadratic stage-cost objective `ocpCost`,
   nonnegativity and strict positivity under positive definite weights `Q` and `R`, finite-horizon
   dynamics and initial-state feasibility `IsOCPFeasible`, and global optimality `IsOCPOptimal`.
2. **Data-enabled predictive control (DeePC) matrices and data-driven QP (DOCP)**: the Hankel
   Gramian matrix `deePCMatrixS` ($\mathcal{S}$), the initial-state constraint matrix
   `deePCMatrixP` ($\mathcal{P}$), the data-driven objective `docpCost`, global optimality
   `IsDOCPOptimal`, and the setpoint-tracking quadratic program (`ocpTrackingCost`,
   `docpTrackingLinearVec`, `docpTrackingCost`, `IsOCPTrackingOptimal`, `IsDOCPTrackingOptimal`).
3. **Spectral, kernel, and exact rank properties**: additive Hankel Gramian decomposition
   (`deePCMatrixS_eq_add`), objective agreement (`docpCost_deePCMatrixS_eq_ocpCost`,
   `ocpTrackingCost_blockHankel_eq_docpTrackingCost_add`), symmetry and positive semidefiniteness
   (`isSymm_deePCMatrixS`, `isHermitian_deePCMatrixS`, `posSemidef_deePCMatrixS`), kernel
   characterization and inclusion (`deePCMatrixS_mulVec_eq_zero_iff`,
   `ker_deePCMatrixS_le_ker_deePCMatrixP`), and exact rank identities $\mathrm{rank}(\mathcal{S}) =
   m L + n$ (`rank_deePCMatrixS`) and $\mathrm{rank}(\mathcal{P}) = n$ (`rank_deePCMatrixP`,
   `surjective_deePCMatrixP_mulVec`).

## Main declarations

- `Papers.«arxiv-2402.13090».ocpCost`, `Papers.«arxiv-2402.13090».IsOCPFeasible`,
  `Papers.«arxiv-2402.13090».IsOCPOptimal`.
- `Papers.«arxiv-2402.13090».deePCMatrixS`, `Papers.«arxiv-2402.13090».deePCMatrixP`,
  `Papers.«arxiv-2402.13090».docpCost`, `Papers.«arxiv-2402.13090».IsDOCPOptimal`.
- `Papers.«arxiv-2402.13090».ocpTrackingCost`, `Papers.«arxiv-2402.13090».docpTrackingLinearVec`,
  `Papers.«arxiv-2402.13090».docpTrackingCost`, `Papers.«arxiv-2402.13090».IsOCPTrackingOptimal`,
  `Papers.«arxiv-2402.13090».IsDOCPTrackingOptimal`,
  `Papers.«arxiv-2402.13090».ocpTrackingCost_blockHankel_eq_docpTrackingCost_add`.
- `Papers.«arxiv-2402.13090».deePCMatrixS_eq_add`,
  `Papers.«arxiv-2402.13090».docpCost_deePCMatrixS_eq_ocpCost`,
  `Papers.«arxiv-2402.13090».isSymm_deePCMatrixS`,
  `Papers.«arxiv-2402.13090».isHermitian_deePCMatrixS`,
  `Papers.«arxiv-2402.13090».posSemidef_deePCMatrixS`,
  `Papers.«arxiv-2402.13090».deePCMatrixS_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2402.13090».ker_deePCMatrixS_le_ker_deePCMatrixP`,
  `Papers.«arxiv-2402.13090».rank_deePCMatrixS`,
  `Papers.«arxiv-2402.13090».rank_deePCMatrixP`,
  `Papers.«arxiv-2402.13090».surjective_deePCMatrixP_mulVec`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- `\label{eq:ocp}` (`main.tex:145–150`): `ocpCost`, `IsOCPFeasible`, `IsOCPOptimal`.
- `\label{eq:docp}`, `\label{eq:S}`, and `\mathcal{P}` (`main.tex:151–174`): `deePCMatrixS`,
  `deePCMatrixP`, `docpCost`, `IsDOCPOptimal`, `deePCMatrixS_eq_add`,
  `docpCost_deePCMatrixS_eq_ocpCost`.
- Setpoint tracking (`main.tex:175, 374`): `ocpTrackingCost`, `docpTrackingLinearVec`,
  `docpTrackingCost`, `IsOCPTrackingOptimal`, `IsDOCPTrackingOptimal`,
  `ocpTrackingCost_blockHankel_eq_docpTrackingCost_add`.
- Ranks of `\mathcal{S}` and `\mathcal{P}` (`main.tex:175–179`): `posSemidef_deePCMatrixS`,
  `rank_deePCMatrixS`, `rank_deePCMatrixP`, `surjective_deePCMatrixP_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix

/-! ### 1. Model-based optimal control problem (OCP) -/

section ModelOCP

/-- Finite-horizon quadratic stage cost
$\frac{1}{2} \sum_{k=0}^{L-1} (x_k^\top Q x_k + u_k^\top R u_k)$ of the model-based optimal control
problem. -/
noncomputable def ocpCost {n m L : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin L, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))

/-- Definitional unfolding of `ocpCost`. -/
theorem ocpCost_def {n m L : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    ocpCost Q R x u =
      (1 / 2 : ℝ) * ∑ k : Fin L, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k)) := rfl

@[simp, grind =]
lemma ocpCost_zero {n m L : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    ocpCost Q R (0 : Fin L → Fin n → ℝ) (0 : Fin L → Fin m → ℝ) = 0 := by
  simp [ocpCost_def]

/-- Nonnegativity of `ocpCost` under positive semidefinite stage-cost matrices. -/
theorem ocpCost_nonneg_of_posSemidef {n m L : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    0 ≤ ocpCost Q R x u := by
  rw [ocpCost_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_)
  · simpa using hQ.dotProduct_mulVec_nonneg (x k)
  · simpa using hR.dotProduct_mulVec_nonneg (u k)

/-- Nonnegativity of `ocpCost` under positive definite stage-cost matrices. -/
theorem ocpCost_nonneg {n m L : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    0 ≤ ocpCost Q R x u :=
  ocpCost_nonneg_of_posSemidef hQ.posSemidef hR.posSemidef x u

/-- Under positive definite `Q` and `R`, `ocpCost Q R x u = 0` if and only if `x = 0` and
`u = 0`. -/
theorem ocpCost_eq_zero_iff {n m L : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ} :
    ocpCost Q R x u = 0 ↔ x = 0 ∧ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hu⟩ ↦ by rw [hx, hu, ocpCost_zero]⟩
  rw [ocpCost_def, mul_eq_zero] at h0
  have hsum : ∑ k : Fin L, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k)) = 0 :=
    h0.resolve_left (by norm_num)
  have hterm : ∀ k : Fin L, x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k) = 0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ add_nonneg
      (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (x j))
      (by simpa using hR.posSemidef.dotProduct_mulVec_nonneg (u j))).mp hsum k (Finset.mem_univ k)
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · by_contra hxk
    have hpos : 0 < x k ⬝ᵥ (Q *ᵥ x k) := by simpa using hQ.dotProduct_mulVec_pos hxk
    have hnonneg : 0 ≤ u k ⬝ᵥ (R *ᵥ u k) := by
      simpa using hR.posSemidef.dotProduct_mulVec_nonneg (u k)
    linarith [hterm k]
  · by_contra huk
    have hnonneg : 0 ≤ x k ⬝ᵥ (Q *ᵥ x k) := by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (x k)
    have hpos : 0 < u k ⬝ᵥ (R *ᵥ u k) := by simpa using hR.dotProduct_mulVec_pos huk
    linarith [hterm k]

/-- Strict positivity of `ocpCost` under positive definite `Q` and `R` whenever `x ≠ 0` or
`u ≠ 0`. -/
theorem ocpCost_pos {n m L : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ} (hxu : x ≠ 0 ∨ u ≠ 0) :
    0 < ocpCost Q R x u := by
  refine lt_of_le_of_ne (ocpCost_nonneg hQ hR x u) fun heq ↦ ?_
  obtain ⟨hx, hu⟩ := (ocpCost_eq_zero_iff hQ hR).mp heq.symm
  exact hxu.elim (fun h ↦ h hx) (fun h ↦ h hu)

/-- Feasibility of a length-$L$ trajectory `(x, u)` for the model-based OCP with dynamics `(A, B)`
and initial state `xInit` ($1 \le L$). -/
def IsOCPFeasible {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) : Prop :=
  IsLTITrajectory A B x u ∧ x ⟨0, hL⟩ = xInit

/-- Definitional unfolding of `IsOCPFeasible`. -/
theorem isOCPFeasible_def {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsOCPFeasible hL A B xInit x u = (IsLTITrajectory A B x u ∧ x ⟨0, hL⟩ = xInit) := rfl

@[simp, grind =]
lemma isOCPFeasible_iff {n m L : ℕ} {hL : 1 ≤ L}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {xInit : Fin n → ℝ} {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ} :
    IsOCPFeasible hL A B xInit x u ↔ IsLTITrajectory A B x u ∧ x ⟨0, hL⟩ = xInit :=
  Iff.rfl

/-- Global optimality of a length-$L$ trajectory `(x, u)` for the model-based OCP. -/
def IsOCPOptimal {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) : Prop :=
  IsOCPFeasible hL A B xInit x u ∧
    ∀ x' u', IsOCPFeasible hL A B xInit x' u' → ocpCost Q R x u ≤ ocpCost Q R x' u'

/-- Definitional unfolding of `IsOCPOptimal`. -/
theorem isOCPOptimal_def {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsOCPOptimal hL A B Q R xInit x u =
      (IsOCPFeasible hL A B xInit x u ∧
        ∀ x' u', IsOCPFeasible hL A B xInit x' u' → ocpCost Q R x u ≤ ocpCost Q R x' u') := rfl

@[simp, grind =]
lemma isOCPOptimal_iff {n m L : ℕ} {hL : 1 ≤ L}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {xInit : Fin n → ℝ} {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ} :
    IsOCPOptimal hL A B Q R xInit x u ↔
      IsOCPFeasible hL A B xInit x u ∧
        ∀ x' u', IsOCPFeasible hL A B xInit x' u' → ocpCost Q R x u ≤ ocpCost Q R x' u' :=
  Iff.rfl

end ModelOCP

/-! ### 2. DeePC matrices $\mathcal{S}$ and $\mathcal{P}$, data-driven QP, and setpoint tracking -/

section DeePCDefinitions

open scoped Kronecker in
/-- The $(N - L + 1) \times (N - L + 1)$ quadratic objective matrix
$\mathcal{S} = \begin{bmatrix} H_L(\tilde{x}_N) \\ H_L(\tilde{u}_N) \end{bmatrix}^\top
\mathrm{diag}(I_L \otimes Q, I_L \otimes R)
\begin{bmatrix} H_L(\tilde{x}_N) \\ H_L(\tilde{u}_N) \end{bmatrix}$ of data-enabled predictive
control. -/
def deePCMatrixS {n m N : ℕ} (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    Matrix (Fin (N - L + 1)) (Fin (N - L + 1)) ℝ :=
  (Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde))ᵀ *
    Matrix.fromBlocks ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) 0 0
      ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *
    Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde)

open scoped Kronecker in
/-- Definitional unfolding of `deePCMatrixS`. -/
theorem deePCMatrixS_def {n m N : ℕ} (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    deePCMatrixS L Q R xTilde uTilde =
      (Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde))ᵀ *
        Matrix.fromBlocks ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) 0 0
          ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *
        Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde) := rfl

/-- Initial-state equality constraint matrix
$\mathcal{P} = [I_n \;\; 0_{n \times n(L-1)}] H_L(\tilde{x}_N)$ of data-enabled predictive
control. -/
def deePCMatrixP {n N : ℕ} (L : ℕ) (xTilde : Fin N → Fin n → ℝ) :
    Matrix (Fin n) (Fin (N - L + 1)) ℝ :=
  initialBlockProj n L * blockHankel L xTilde

/-- Definitional unfolding of `deePCMatrixP`. -/
theorem deePCMatrixP_def {n N : ℕ} (L : ℕ) (xTilde : Fin N → Fin n → ℝ) :
    deePCMatrixP L xTilde = initialBlockProj n L * blockHankel L xTilde := rfl

/-- For $1 \le L$, multiplying $z$ by `deePCMatrixP L xTilde` extracts the initial $n$-block of
`blockHankel L xTilde *ᵥ z`. -/
theorem deePCMatrixP_mulVec {n N L : ℕ} (hL : 1 ≤ L)
    (xTilde : Fin N → Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) :
    deePCMatrixP L xTilde *ᵥ z =
      fun r ↦ (blockHankel L xTilde *ᵥ z) (⟨0, hL⟩, r) := by
  rw [deePCMatrixP_def, initialBlockProj_mul_blockHankel_mulVec hL]

/-- Quadratic objective $\frac{1}{2} z^\top S z$ of the data-driven optimal control problem
(DOCP). -/
noncomputable def docpCost {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (z : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z))

/-- Definitional unfolding of `docpCost`. -/
theorem docpCost_def {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (z : Fin q → ℝ) :
    docpCost S z = (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z)) := rfl

@[simp, grind =]
lemma docpCost_zero {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) :
    docpCost S 0 = 0 := by
  simp [docpCost_def]

/-- Global optimality of a weight vector $z \in \mathbb{R}^q$ for the equality-constrained
data-driven quadratic program $\min_z \frac{1}{2} z^\top S z$ subject to
$P z = x_{\mathrm{init}}$. -/
def IsDOCPOptimal {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (z : Fin q → ℝ) : Prop :=
  P *ᵥ z = xInit ∧ ∀ z' : Fin q → ℝ, P *ᵥ z' = xInit → docpCost S z ≤ docpCost S z'

/-- Definitional unfolding of `IsDOCPOptimal`. -/
theorem isDOCPOptimal_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (z : Fin q → ℝ) :
    IsDOCPOptimal S P xInit z =
      (P *ᵥ z = xInit ∧ ∀ z' : Fin q → ℝ, P *ᵥ z' = xInit → docpCost S z ≤ docpCost S z') := rfl

@[simp, grind =]
lemma isDOCPOptimal_iff {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {z : Fin q → ℝ} :
    IsDOCPOptimal S P xInit z ↔
      P *ᵥ z = xInit ∧ ∀ z' : Fin q → ℝ, P *ᵥ z' = xInit → docpCost S z ≤ docpCost S z' :=
  Iff.rfl

/-- Setpoint-tracking stage cost
$\frac{1}{2} \sum_{k=0}^{L-1} ((x_k - x_{\mathrm{ref},k})^\top Q (x_k - x_{\mathrm{ref},k}) +
(u_k - u_{\mathrm{ref},k})^\top R (u_k - u_{\mathrm{ref},k}))$. -/
noncomputable def ocpTrackingCost {n m L : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ)
    (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) : ℝ :=
  ocpCost Q R (x - xRef) (u - uRef)

/-- Definitional unfolding of `ocpTrackingCost`. -/
theorem ocpTrackingCost_def {n m L : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ)
    (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    ocpTrackingCost Q R xRef uRef x u = ocpCost Q R (x - xRef) (u - uRef) := rfl

open scoped Kronecker in
/-- Linear cost vector $q \in \mathbb{R}^{N - L + 1}$ induced by reference sequences `(xRef, uRef)`
in the setpoint-tracking data-driven quadratic program. -/
def docpTrackingLinearVec {n m N : ℕ} (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ) :
    Fin (N - L + 1) → ℝ :=
  -((Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde))ᵀ *ᵥ
    (Matrix.fromBlocks ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) 0 0
      ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *ᵥ
      Sum.elim (Function.uncurry xRef) (Function.uncurry uRef)))

open scoped Kronecker in
/-- Definitional unfolding of `docpTrackingLinearVec`. -/
theorem docpTrackingLinearVec_def {n m N : ℕ} (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ) :
    docpTrackingLinearVec L Q R xTilde uTilde xRef uRef =
      -((Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde))ᵀ *ᵥ
        (Matrix.fromBlocks ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) 0 0
          ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *ᵥ
          Sum.elim (Function.uncurry xRef) (Function.uncurry uRef))) := rfl

/-- Setpoint-tracking data-driven quadratic objective $\frac{1}{2} z^\top S z + q^\top z$. -/
noncomputable def docpTrackingCost {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (qVec : Fin q → ℝ)
    (z : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z)) + qVec ⬝ᵥ z

/-- Definitional unfolding of `docpTrackingCost`. -/
theorem docpTrackingCost_def {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (qVec : Fin q → ℝ)
    (z : Fin q → ℝ) :
    docpTrackingCost S qVec z = (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z)) + qVec ⬝ᵥ z := rfl

/-- Global optimality for the setpoint-tracking model-based OCP. -/
def IsOCPTrackingOptimal {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) : Prop :=
  IsOCPFeasible hL A B xInit x u ∧
    ∀ x' u', IsOCPFeasible hL A B xInit x' u' →
      ocpTrackingCost Q R xRef uRef x u ≤ ocpTrackingCost Q R xRef uRef x' u'

/-- Definitional unfolding of `IsOCPTrackingOptimal`. -/
theorem isOCPTrackingOptimal_def {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsOCPTrackingOptimal hL A B Q R xRef uRef xInit x u =
      (IsOCPFeasible hL A B xInit x u ∧
        ∀ x' u', IsOCPFeasible hL A B xInit x' u' →
          ocpTrackingCost Q R xRef uRef x u ≤ ocpTrackingCost Q R xRef uRef x' u') := rfl

@[simp, grind =]
lemma isOCPTrackingOptimal_iff {n m L : ℕ} {hL : 1 ≤ L}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {xRef : Fin L → Fin n → ℝ} {uRef : Fin L → Fin m → ℝ}
    {xInit : Fin n → ℝ} {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ} :
    IsOCPTrackingOptimal hL A B Q R xRef uRef xInit x u ↔
      IsOCPFeasible hL A B xInit x u ∧
        ∀ x' u', IsOCPFeasible hL A B xInit x' u' →
          ocpTrackingCost Q R xRef uRef x u ≤ ocpTrackingCost Q R xRef uRef x' u' := Iff.rfl

/-- Global optimality for the setpoint-tracking data-driven QP
$\min_z \frac{1}{2} z^\top S z + q^\top z$ subject to $P z = x_{\mathrm{init}}$. -/
def IsDOCPTrackingOptimal {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (qVec : Fin q → ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (z : Fin q → ℝ) : Prop :=
  P *ᵥ z = xInit ∧
    ∀ z' : Fin q → ℝ, P *ᵥ z' = xInit → docpTrackingCost S qVec z ≤ docpTrackingCost S qVec z'

/-- Definitional unfolding of `IsDOCPTrackingOptimal`. -/
theorem isDOCPTrackingOptimal_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (qVec : Fin q → ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (z : Fin q → ℝ) :
    IsDOCPTrackingOptimal S qVec P xInit z =
      (P *ᵥ z = xInit ∧
        ∀ z' : Fin q → ℝ, P *ᵥ z' = xInit →
          docpTrackingCost S qVec z ≤ docpTrackingCost S qVec z') := rfl

@[simp, grind =]
lemma isDOCPTrackingOptimal_iff {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} {qVec : Fin q → ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {z : Fin q → ℝ} :
    IsDOCPTrackingOptimal S qVec P xInit z ↔
      P *ᵥ z = xInit ∧
        ∀ z' : Fin q → ℝ, P *ᵥ z' = xInit →
          docpTrackingCost S qVec z ≤ docpTrackingCost S qVec z' := Iff.rfl

end DeePCDefinitions

/-! ### 3. Structural, spectral, and exact rank theorems -/

section StructuralAndRank

open scoped Kronecker in
private lemma dotProduct_one_kronecker_mulVec {L d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin L × Fin d → ℝ) :
    v ⬝ᵥ (((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ M) *ᵥ w) =
      ∑ k : Fin L, (fun r ↦ v (k, r)) ⬝ᵥ (M *ᵥ fun r ↦ w (k, r)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

open scoped Kronecker in
/-- Additive decomposition of `deePCMatrixS` into the sum of the state and input Hankel Gramians:
$\mathcal{S} = H_L(\tilde{x}_N)^\top (I_L \otimes Q) H_L(\tilde{x}_N) +
H_L(\tilde{u}_N)^\top (I_L \otimes R) H_L(\tilde{u}_N)$. -/
theorem deePCMatrixS_eq_add {n m N : ℕ} (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    deePCMatrixS L Q R xTilde uTilde =
      (blockHankel L xTilde)ᵀ * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) *
          blockHankel L xTilde +
        (blockHankel L uTilde)ᵀ * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *
          blockHankel L uTilde := by
  rw [deePCMatrixS_def, transpose_fromRows, fromCols_mul_fromBlocks, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromRows]

/-- Along any data-generated pair `(H_L(x̃) z, H_L(ũ) z)`, the data-driven quadratic cost
`docpCost (deePCMatrixS L Q R xTilde uTilde) z` equals the model-based `ocpCost`. -/
theorem docpCost_deePCMatrixS_eq_ocpCost {n m N : ℕ} (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) (z : Fin (N - L + 1) → ℝ) :
    docpCost (deePCMatrixS L Q R xTilde uTilde) z =
      ocpCost Q R
        (fun k r ↦ (blockHankel L xTilde *ᵥ z) (k, r))
        (fun k r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) := by
  open scoped Kronecker in
  rw [docpCost_def, ocpCost_def, deePCMatrixS_eq_add, add_mulVec, dotProduct_add]
  congr 1
  have hx : z ⬝ᵥ (((blockHankel L xTilde)ᵀ * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) *
        blockHankel L xTilde) *ᵥ z) =
      ∑ k : Fin L,
        (fun r ↦ (blockHankel L xTilde *ᵥ z) (k, r)) ⬝ᵥ
          (Q *ᵥ fun r ↦ (blockHankel L xTilde *ᵥ z) (k, r)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec,
      dotProduct_comm, dotProduct_one_kronecker_mulVec]
  have hu : z ⬝ᵥ (((blockHankel L uTilde)ᵀ * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *
        blockHankel L uTilde) *ᵥ z) =
      ∑ k : Fin L,
        (fun r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) ⬝ᵥ
          (R *ᵥ fun r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec,
      dotProduct_comm, dotProduct_one_kronecker_mulVec]
  rw [hx, hu, ← Finset.sum_add_distrib]

/-- Along `(H_L(x̃) z, H_L(ũ) z)` with symmetric stage-cost matrices `Q` and `R`, the tracking
objective `ocpTrackingCost` equals `docpTrackingCost` plus the constant reference cost
`ocpCost Q R xRef uRef`. -/
theorem ocpTrackingCost_blockHankel_eq_docpTrackingCost_add {n m N : ℕ} (L : ℕ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ) (z : Fin (N - L + 1) → ℝ) :
    ocpTrackingCost Q R xRef uRef
        (fun k r ↦ (blockHankel L xTilde *ᵥ z) (k, r))
        (fun k r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) =
      docpTrackingCost (deePCMatrixS L Q R xTilde uTilde)
          (docpTrackingLinearVec L Q R xTilde uTilde xRef uRef) z +
        ocpCost Q R xRef uRef := by
  open scoped Kronecker in
  let x : Fin L → Fin n → ℝ := fun k r ↦ (blockHankel L xTilde *ᵥ z) (k, r)
  let u : Fin L → Fin m → ℝ := fun k r ↦ (blockHankel L uTilde *ᵥ z) (k, r)
  have hquad_symm : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, M.IsSymm →
      ∀ a b : Fin d → ℝ, (a - b) ⬝ᵥ (M *ᵥ (a - b)) =
        a ⬝ᵥ (M *ᵥ a) - 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
    intro d M hM a b
    have hcomm : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
      calc b ⬝ᵥ (M *ᵥ a) = b ⬝ᵥ (Mᵀ *ᵥ a) := by rw [hM.eq]
        _ = a ⬝ᵥ (M *ᵥ b) := dotProduct_transpose_mulVec M b a
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  have hlin : docpTrackingLinearVec L Q R xTilde uTilde xRef uRef ⬝ᵥ z =
      -∑ k : Fin L, (x k ⬝ᵥ (Q *ᵥ xRef k) + u k ⬝ᵥ (R *ᵥ uRef k)) := by
    rw [docpTrackingLinearVec_def, neg_dotProduct, dotProduct_comm, dotProduct_transpose_mulVec,
      fromRows_mulVec, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_comm]
    have hsumElim : ∀ {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
        (a₁ b₁ : I₁ → ℝ) (a₂ b₂ : I₂ → ℝ),
        Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun a₁ b₁ a₂ b₂ ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hsumElim, dotProduct_one_kronecker_mulVec, dotProduct_one_kronecker_mulVec,
      Finset.sum_add_distrib]
    rfl
  rw [docpTrackingCost_def, ← docpCost_def, docpCost_deePCMatrixS_eq_ocpCost, hlin,
    ocpTrackingCost_def, ocpCost_def, ocpCost_def, ocpCost_def]
  have hsum : ∑ k : Fin L,
        ((x k - xRef k) ⬝ᵥ (Q *ᵥ (x k - xRef k)) + (u k - uRef k) ⬝ᵥ (R *ᵥ (u k - uRef k))) =
      (∑ k : Fin L, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))) -
        2 * (∑ k : Fin L, (x k ⬝ᵥ (Q *ᵥ xRef k) + u k ⬝ᵥ (R *ᵥ uRef k))) +
        ∑ k : Fin L, (xRef k ⬝ᵥ (Q *ᵥ xRef k) + uRef k ⬝ᵥ (R *ᵥ uRef k)) := by
    simp only [hquad_symm hQ, hquad_symm hR]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  change (1 / 2 : ℝ) * ∑ k : Fin L,
      ((x k - xRef k) ⬝ᵥ (Q *ᵥ (x k - xRef k)) + (u k - uRef k) ⬝ᵥ (R *ᵥ (u k - uRef k))) = _
  rw [hsum]
  ring

/-- Symmetry of `deePCMatrixS` whenever `Q` and `R` are symmetric. -/
theorem isSymm_deePCMatrixS {n m N : ℕ} (L : ℕ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    (deePCMatrixS L Q R xTilde uTilde).IsSymm := by
  open scoped Kronecker in
  rw [deePCMatrixS_eq_add]
  have hQ1 : ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q).IsSymm := isSymm_one.kronecker hQ
  have hR1 : ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R).IsSymm := isSymm_one.kronecker hR
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hQ1.eq,
    transpose_mul, transpose_mul, transpose_transpose, hR1.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Self-adjointness (`IsHermitian`) of `deePCMatrixS` whenever `Q` and `R` are symmetric. -/
theorem isHermitian_deePCMatrixS {n m N : ℕ} (L : ℕ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    (deePCMatrixS L Q R xTilde uTilde).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_deePCMatrixS L hQ hR xTilde uTilde)

private lemma posDef_fromBlocks_zero {I₁ I₂ : Type*} [Finite I₁] [Finite I₂]
    {M₁ : Matrix I₁ I₁ ℝ} {M₂ : Matrix I₂ I₂ ℝ}
    (h₁ : M₁.PosDef) (h₂ : M₂.PosDef) :
    (Matrix.fromBlocks M₁ 0 0 M₂).PosDef := by
  have := Fintype.ofFinite I₁
  have := Fintype.ofFinite I₂
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [isHermitian_fromBlocks_iff]
    exact ⟨h₁.isHermitian, by simp, by simp, h₂.isHermitian⟩
  · simp only [star_trivial, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    have hdot : v ⬝ᵥ Sum.elim (M₁ *ᵥ (v ∘ Sum.inl)) (M₂ *ᵥ (v ∘ Sum.inr)) =
        (v ∘ Sum.inl) ⬝ᵥ (M₁ *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (M₂ *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    have hle₁ : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (M₁ *ᵥ (v ∘ Sum.inl)) := by
      simpa using h₁.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have hle₂ : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (M₂ *ᵥ (v ∘ Sum.inr)) := by
      simpa using h₂.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    by_cases hv₁ : v ∘ Sum.inl = 0
    · have hv₂ : v ∘ Sum.inr ≠ 0 := by
        intro hv₂
        apply hv
        ext (i | j)
        · exact congr_fun hv₁ i
        · exact congr_fun hv₂ j
      exact add_pos_of_nonneg_of_pos hle₁ (by simpa using h₂.dotProduct_mulVec_pos hv₂)
    · exact add_pos_of_pos_of_nonneg (by simpa using h₁.dotProduct_mulVec_pos hv₁) hle₂

/-- Positive semidefiniteness of `deePCMatrixS` when `Q` and `R` are positive definite. -/
theorem posSemidef_deePCMatrixS {n m N : ℕ} (L : ℕ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    (deePCMatrixS L Q R xTilde uTilde).PosSemidef := by
  open scoped Kronecker in
  rw [deePCMatrixS_def]
  have hW : (Matrix.fromBlocks ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) 0 0
      ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R)).PosDef :=
    posDef_fromBlocks_zero hQ.one_kronecker hR.one_kronecker
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hW.posSemidef.conjTranspose_mul_mul_same
      (Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde))

/-- Kernel characterization of `deePCMatrixS`: when `Q` and `R` are positive definite,
$\mathcal{S} z = 0$ if and only if $H_L(\tilde{x}_N) z = 0$ and $H_L(\tilde{u}_N) z = 0$. -/
theorem deePCMatrixS_mulVec_eq_zero_iff {n m N : ℕ} {L : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    {z : Fin (N - L + 1) → ℝ} :
    deePCMatrixS L Q R xTilde uTilde *ᵥ z = 0 ↔
      blockHankel L xTilde *ᵥ z = 0 ∧ blockHankel L uTilde *ᵥ z = 0 := by
  have hpsd := posSemidef_deePCMatrixS L hQ hR xTilde uTilde
  rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial]
  have hcost : z ⬝ᵥ (deePCMatrixS L Q R xTilde uTilde *ᵥ z) =
      2 * ocpCost Q R
        (fun k r ↦ (blockHankel L xTilde *ᵥ z) (k, r))
        (fun k r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) := by
    rw [← docpCost_deePCMatrixS_eq_ocpCost, docpCost_def]; ring
  rw [hcost, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, ocpCost_eq_zero_iff hQ hR]
  constructor
  · rintro ⟨hx, hu⟩
    exact ⟨funext fun ⟨k, r⟩ ↦ congr_fun (congr_fun hx k) r,
      funext fun ⟨k, r⟩ ↦ congr_fun (congr_fun hu k) r⟩
  · rintro ⟨hx, hu⟩
    exact ⟨funext fun k ↦ funext fun r ↦ by simp [hx],
      funext fun k ↦ funext fun r ↦ by simp [hu]⟩

/-- When `Q` and `R` are positive definite, the kernel of `deePCMatrixS` is contained in the
kernel of `deePCMatrixP`. -/
theorem ker_deePCMatrixS_le_ker_deePCMatrixP {n m N : ℕ} (L : ℕ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    LinearMap.ker (deePCMatrixS L Q R xTilde uTilde).mulVecLin ≤
      LinearMap.ker (deePCMatrixP L xTilde).mulVecLin := by
  intro z hz
  rw [LinearMap.mem_ker, mulVecLin_apply, deePCMatrixS_mulVec_eq_zero_iff hQ hR] at hz
  rw [LinearMap.mem_ker, mulVecLin_apply, deePCMatrixP_def, ← mulVec_mulVec, hz.1, mulVec_zero]

private lemma rank_eq_of_ker_mulVecLin_eq {I₁ I₂ J : Type*} [Fintype J]
    {M₁ : Matrix I₁ J ℝ} {M₂ : Matrix I₂ J ℝ}
    (hker : LinearMap.ker M₁.mulVecLin = LinearMap.ker M₂.mulVecLin) :
    M₁.rank = M₂.rank := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
  have h₂ := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
  change M₁.rank + Module.finrank ℝ (LinearMap.ker M₁.mulVecLin) = _ at h₁
  change M₂.rank + Module.finrank ℝ (LinearMap.ker M₂.mulVecLin) = _ at h₂
  rw [hker] at h₁
  omega

/-- Under the assumptions of Willems' fundamental lemma and positive definite weights `Q` and `R`,
the DeePC matrix $\mathcal{S}$ has rank $m L + n$. -/
theorem rank_deePCMatrixS {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (deePCMatrixS L Q R xTilde uTilde).rank = m * L + n := by
  have hLN : L ≤ N := by
    have hpe' := (isPersistentlyExciting_iff.mp hpe).2.1
    omega
  let M := Matrix.fromRows (initialBlockProj n L * blockHankel L xTilde) (blockHankel L uTilde)
  have hker : LinearMap.ker (deePCMatrixS L Q R xTilde uTilde).mulVecLin =
      LinearMap.ker M.mulVecLin := by
    ext z
    simp only [LinearMap.mem_ker, mulVecLin_apply, deePCMatrixS_mulVec_eq_zero_iff hQ hR, M,
      fromRows_mulVec]
    constructor
    · rintro ⟨hx, hu⟩
      rw [← mulVec_mulVec, hx, hu, mulVec_zero]
      ext (_ | _) <;> rfl
    · intro hMz
      have hinit : (initialBlockProj n L * blockHankel L xTilde) *ᵥ z = 0 := by
        ext r; exact congr_fun hMz (Sum.inl r)
      have hu : blockHankel L uTilde *ᵥ z = 0 := by
        ext p; exact congr_fun hMz (Sum.inr p)
      let x : Fin L → Fin n → ℝ := Function.curry (blockHankel L xTilde *ᵥ z)
      have hx_uncurry : Function.uncurry x = blockHankel L xTilde *ᵥ z :=
        Function.uncurry_curry _
      have hu_uncurry : Function.uncurry (0 : Fin L → Fin m → ℝ) =
          blockHankel L uTilde *ᵥ z := hu.symm
      have hxtraj : IsLTITrajectory A B x 0 :=
        isLTITrajectory_of_blockHankel_mulVec hLN htraj hx_uncurry hu_uncurry
      have hx₀ : x ⟨0, hL⟩ = (0 : Fin L → Fin n → ℝ) ⟨0, hL⟩ := by
        rw [initialBlockProj_mul_blockHankel_mulVec hL] at hinit
        exact hinit
      have hx_zero : x = 0 :=
        eq_of_isLTITrajectory hxtraj (isLTITrajectory_zero A B) hL hx₀ rfl
      refine ⟨?_, hu⟩
      rw [← hx_uncurry, hx_zero]
      rfl
  rw [rank_eq_of_ker_mulVecLin_eq hker,
    rank_fromRows_initialBlockProj_blockHankel hL hctrl htraj hpe, Nat.add_comm]

/-- Under the assumptions of Willems' fundamental lemma, the initial-state matrix $\mathcal{P}$ has
full row rank $n$. -/
theorem rank_deePCMatrixP {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde) :
    (deePCMatrixP L xTilde).rank = n := by
  rw [deePCMatrixP_def]
  exact rank_initialBlockProj_mul_blockHankel hL hctrl htraj hpe

/-- Under the assumptions of Willems' fundamental lemma, `mulVec` of `deePCMatrixP L xTilde` is
surjective onto $\mathbb{R}^n$. -/
theorem surjective_deePCMatrixP_mulVec {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde) :
    Function.Surjective (deePCMatrixP L xTilde).mulVec := by
  rw [mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact rank_deePCMatrixP hL hctrl htraj hpe

end StructuralAndRank

end Papers.arxiv_2402_13090
