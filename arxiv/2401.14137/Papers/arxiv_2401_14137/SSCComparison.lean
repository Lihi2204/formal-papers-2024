module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Ferdinand Thein, "On the
   relation between approaches for boundary feedback control of hyperbolic systems",
   arXiv:2401.14137, https://arxiv.org/abs/2401.14137, DOI:
   https://doi.org/10.1016/j.ejcon.2025.101182. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14137.GenericLMI
import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Structural Stability Condition (SSC) Symmetrization and Main Comparison Theorem

Formalizes Sections 3 and 4 (`\label{sec:ssc_ansatz}`, `\label{sec:comparison}`, `\label{thm:main}`,
and Remarks 4.2–4.4) of Herty and Thein (arXiv:2401.14137):
1. The Structural Stability Condition (SSC) block formulation (`IsSSCHyperbolic`) and the
   square-root similarity-symmetrization transform
   $\mathbf{w} = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}$.
2. Theorem 4.1 (`\label{thm:main}`): every multi-dimensional constant-coefficient hyperbolic system
   satisfying the SSC properties (i)–(iii) admits a linear Lyapunov potential
   $\mu(\mathbf{x}) = \sum_{k=1}^d \frac{\alpha_k}{K} x_k + \ln K$ satisfying the modified LMI
   (`\label{ineq:control_LMI2}`) and exponential decay $L_1(t) \le L_1(0) e^{-Ct}$ on box domains.
3. Remarks 4.2–4.4: convexity comparison $L_1(t) \ge L_2(t)$ (`\label{ineq:lyapunov_comp}`) and time
   derivative bound $L_1'(t) \le -C L_1(t) \le -C L_2(t)$, spectral diagonalization of the
   boundary pencil $\mathbf{A}^*(\mathbf{n})$, and quadratic-form bounds for arbitrary or
   dissipative coupling matrices $\mathbf{B}^{sym}$.
4. Counterexamples and sharp repairs for the two sign/block-dimension discrepancies in Sections 3–4.

## Main declarations

- `Papers.«arxiv-2401.14137».IsSSCHyperbolic`,
  `Papers.«arxiv-2401.14137».isSSCHyperbolic_of_neg_eigenvalues`: SSC properties (i)–(iii).
- `Papers.«arxiv-2401.14137».sscTransformedA`, `Papers.«arxiv-2401.14137».sscTransformedB`,
  `Papers.«arxiv-2401.14137».ssc_pde_transform`: square-root symmetrization and PDE equivalence.
- `Papers.«arxiv-2401.14137».thm_main_lmi`, `Papers.«arxiv-2401.14137».thm_main_exp_decay_box`:
  Theorem 4.1 (`\label{thm:main}`).
- `Papers.«arxiv-2401.14137».lyapunovL2`, `Papers.«arxiv-2401.14137».lyapunovL1_ge_lyapunovL2`,
  `Papers.«arxiv-2401.14137».lyapunovL1_hasDerivAt_le_neg_lyapunovL2`,
  `Papers.«arxiv-2401.14137».boundaryPencil_spectral_quadForm`,
  `Papers.«arxiv-2401.14137».arbitrary_coupling_quadForm_bound`,
  `Papers.«arxiv-2401.14137».posSemidef_coupling_quadForm_nonpos`: Remarks 4.2–4.4.
- `Papers.«arxiv-2401.14137».erratum_ssc_sign_counterexample`,
  `Papers.«arxiv-2401.14137».erratum_ssc_offdiag_similarity_counterexample`: compiled-source
  discrepancy counterexamples.

## Source correspondence

- `main.tex` (`\label{sec:ssc_ansatz}`, lines 207–264;
  `\label{sec:comparison}`, `\label{thm:main}`, Remarks 4.2–4.4, lines 265–486).

## Formalization notes

- `main.tex` (lines 242 and 384): under `\eqref{eq:hyp_cons_sys2}`
  ($\partial_t \mathbf{U} + \sum_k \overline{\mathbf{A}}^{(k)}\partial_{x_k}\mathbf{U} =
  \overline{\mathbf{B}}\mathbf{U}$) and $\mathbf{B} = -(\mathbf{A}^{(0)})^{1/2}\overline{\mathbf{B}}
  (\mathbf{A}^{(0)})^{-1/2}$ (line 300), $-2\mathbf{w}^T\mathbf{B}\mathbf{w} =
  +\mathbf{q}^T(\mathbf{e}+\mathbf{e}^T)\mathbf{q}$, so printed Property (ii)
  $\mathbf{X}_2\overline{\mathbf{e}} + \overline{\mathbf{e}}^T\mathbf{X}_2 > 0$ makes the
  relaxation block destabilizing (`erratum_ssc_sign_counterexample`); dissipative relaxation
  requires $-(\mathbf{X}_2\overline{\mathbf{e}} + \overline{\mathbf{e}}^T\mathbf{X}_2) > 0$.
- `main.tex` (lines 230 and 309–310): off-diagonal blocks have sizes
  $\overline{\mathbf{b}}_k \in \mathbb{R}^{(n-r)\times r}$ and
  $\overline{\mathbf{c}}_k \in \mathbb{R}^{r\times(n-r)}$ with transformed blocks
  $\mathbf{b}_k = \mathbf{X}_1^{1/2}\overline{\mathbf{b}}_k\mathbf{X}_2^{-1/2}$ and
  $\mathbf{c}_k = \mathbf{X}_2^{1/2}\overline{\mathbf{c}}_k\mathbf{X}_1^{-1/2}$
  (`erratum_ssc_offdiag_similarity_counterexample`).
-/

public section

namespace Papers.arxiv_2401_14137

open Matrix MeasureTheory Set Topology

section SSCComparison

/-- If $X_1 > 0$, $X_1 M$ is symmetric, and every real root of $M$'s characteristic polynomial is
strictly negative, then $-(X_1^{1/2} M X_1^{-1/2})$ is positive definite. -/
theorem neg_symm_posDef_of_neg_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {X₁ M : Matrix n n ℝ} (hX₁ : X₁.PosDef) (hXM : (X₁ * M).IsSymm)
    (hroots : ∀ μ : ℝ, M.charpoly.IsRoot μ → μ < 0) :
    (-(X₁.covSqrt * M * X₁.posDefInvSqrt)).PosDef := by
  let A : Matrix n n ℝ := X₁.covSqrt * M * X₁.posDefInvSqrt
  have hAsymm : A.IsSymm := isSymm_covSqrt_conj_of_mul_isSymm hX₁ hXM
  obtain ⟨U, d, hU_unit, hU_orth, hUAU⟩ :=
    (Matrix.PosDef.one (n := n) (R := ℝ)).exists_simultaneous_congruence_diag
      (isHermitian_iff_isSymm.mpr hAsymm)
  have hUtU : Uᵀ * U = 1 := by simpa using hU_orth
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hUAU' : Uᵀ * A * U = diagonal d := by simpa using hUAU
  have hU_det : U.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U).mp hU_unit)
  have hAU : A * U = U * diagonal d := by
    calc
      A * U = (U * Uᵀ) * (A * U) := by rw [hUUt, Matrix.one_mul]
      _ = U * (Uᵀ * A * U) := by simp [Matrix.mul_assoc]
      _ = U * diagonal d := by rw [hUAU']
  have hchar : A.charpoly = (diagonal d).charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul hU_det hAU
  have hd_neg : ∀ i : n, d i < 0 := by
    intro i
    apply hroots
    rw [Polynomial.IsRoot, ← charpoly_covSqrt_conj hX₁ M,
      show X₁.covSqrt * M * X₁.posDefInvSqrt = A from rfl,
      hchar, charpoly_diagonal, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hUnegAU : Uᵀ * (-A) * U = diagonal (fun i ↦ -d i) := by
    simpa [Matrix.mul_neg, Matrix.neg_mul, diagonal_neg] using congr_arg Neg.neg hUAU'
  have hUnegAU_star : star U * (-A) * U = diagonal (fun i ↦ -d i) := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUnegAU
  rw [posDef_iff_forall_pos_of_congruence_diag hU_unit hUnegAU_star]
  exact fun i ↦ neg_pos.mpr (hd_neg i)

/-- Structural Stability Condition (SSC) properties (i)–(iii) (`\label{sec:ssc_ansatz}`,
lines 234–250, with dissipative relaxation sign matching `\eqref{eq:hyp_cons_sys2}` and
`\eqref{symm_hyp_sys}`) for a multi-dimensional constant-coefficient hyperbolic system with block
Jacobians $(\overline{\mathbf{a}}_k, \overline{\mathbf{b}}_k, \overline{\mathbf{c}}_k,
\overline{\mathbf{d}}_k)$ and invertible relaxation matrix $\overline{\mathbf{e}}$. -/
def IsSSCHyperbolic {m r d : ℕ}
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (eBar : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∃ (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ) (α : Fin d → ℝ),
    X₁.PosDef ∧
    X₂.PosDef ∧
    (∀ k : Fin d,
      (Matrix.fromBlocks X₁ 0 0 X₂ *
        Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)).IsSymm) ∧
    (-(X₂ * eBar + eBarᵀ * X₂)).PosDef ∧
    (-(X₁.covSqrt * (∑ k, α k • aBar k) * X₁.posDefInvSqrt)).PosDef

theorem isSSCHyperbolic_def {m r d : ℕ}
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (eBar : Matrix (Fin r) (Fin r) ℝ) :
    IsSSCHyperbolic aBar bBar cBar dBar eBar ↔
      ∃ (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ) (α : Fin d → ℝ),
        X₁.PosDef ∧
        X₂.PosDef ∧
        (∀ k : Fin d,
          (Matrix.fromBlocks X₁ 0 0 X₂ *
            Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)).IsSymm) ∧
        (-(X₂ * eBar + eBarᵀ * X₂)).PosDef ∧
        (-(X₁.covSqrt * (∑ k, α k • aBar k) * X₁.posDefInvSqrt)).PosDef :=
  Iff.rfl

/-- Constructor for `IsSSCHyperbolic` from Property (iii) stated directly in terms of negative
real roots of the characteristic polynomial of $\sum_{k=1}^d \alpha_k \overline{\mathbf{a}}_k$. -/
theorem isSSCHyperbolic_of_neg_eigenvalues {m r d : ℕ}
    {aBar : Fin d → Matrix (Fin m) (Fin m) ℝ}
    {bBar : Fin d → Matrix (Fin m) (Fin r) ℝ}
    {cBar : Fin d → Matrix (Fin r) (Fin m) ℝ}
    {dBar : Fin d → Matrix (Fin r) (Fin r) ℝ}
    {eBar : Matrix (Fin r) (Fin r) ℝ}
    {X₁ : Matrix (Fin m) (Fin m) ℝ} {X₂ : Matrix (Fin r) (Fin r) ℝ} {α : Fin d → ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hsymm : ∀ k : Fin d,
      (Matrix.fromBlocks X₁ 0 0 X₂ *
        Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)).IsSymm)
    (he : (-(X₂ * eBar + eBarᵀ * X₂)).PosDef)
    (hroots : ∀ μ : ℝ, (∑ k, α k • aBar k).charpoly.IsRoot μ → μ < 0) :
    IsSSCHyperbolic aBar bBar cBar dBar eBar := by
  refine ⟨X₁, X₂, α, hX₁, hX₂, hsymm, he, ?_⟩
  have hXa_symm : (X₁ * ∑ k, α k • aBar k).IsSymm := by
    have hsum : (∑ k, α k • (X₁ * aBar k)).IsSymm := by
      ext i j
      simp only [transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hk := congr_fun₂ (hsymm k) (Sum.inl j) (Sum.inl i)
      simpa [Matrix.fromBlocks_multiply, transpose_apply] using hk.symm
    simpa [Matrix.mul_sum, Matrix.mul_smul] using hsum
  exact neg_symm_posDef_of_neg_eigenvalues hX₁ hXa_symm hroots

/-- Dissipative relaxation condition $-(\mathbf{X}_2\overline{\mathbf{e}} +
\overline{\mathbf{e}}^T\mathbf{X}_2) > 0$ implies $\overline{\mathbf{e}}$ is invertible
(line 226). -/
theorem isUnit_eBar_of_dissipative {r : ℕ}
    {X₂ eBar : Matrix (Fin r) (Fin r) ℝ}
    (he : (-(X₂ * eBar + eBarᵀ * X₂)).PosDef) : IsUnit eBar := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hpos := he.dotProduct_mulVec_pos hv_ne
  simp only [star_trivial, neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add] at hpos
  have h1 : v ⬝ᵥ ((X₂ * eBar) *ᵥ v) = 0 := by
    rw [← mulVec_mulVec, hv0, mulVec_zero, dotProduct_zero]
  have h2 : v ⬝ᵥ ((eBarᵀ * X₂) *ᵥ v) = 0 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hv0, zero_dotProduct]
  linarith

/-- Symmetrized Jacobian matrices
$\mathbf{A}^{(k)} := (\mathbf{A}^{(0)})^{-1/2}(\mathbf{A}^{(0)}\overline{\mathbf{A}}^{(k)})
(\mathbf{A}^{(0)})^{-1/2}$ under $\mathbf{w} = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}$ (line 299). -/
noncomputable def sscTransformedA {m r d : ℕ}
    (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ)
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (k : Fin d) : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ :=
  let A0 := Matrix.fromBlocks X₁ 0 0 X₂
  let ABar := Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)
  A0.posDefInvSqrt * (A0 * ABar) * A0.posDefInvSqrt

theorem sscTransformedA_def {m r d : ℕ}
    (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ)
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (k : Fin d) :
    sscTransformedA X₁ X₂ aBar bBar cBar dBar k =
      (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt *
        (Matrix.fromBlocks X₁ 0 0 X₂ * Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)) *
        (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt := by
  rw [sscTransformedA]

/-- Symmetrized relaxation matrix
$\mathbf{B} := -(\mathbf{A}^{(0)})^{1/2}\overline{\mathbf{B}}(\mathbf{A}^{(0)})^{-1/2}$
(line 300). -/
noncomputable def sscTransformedB {m r : ℕ}
    (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ)
    (eBar : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ :=
  Neg.neg ((Matrix.fromBlocks X₁ 0 0 X₂).covSqrt *
    (Matrix.fromBlocks 0 0 0 eBar : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ) *
    (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt)

theorem sscTransformedB_def {m r : ℕ}
    (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ)
    (eBar : Matrix (Fin r) (Fin r) ℝ) :
    sscTransformedB X₁ X₂ eBar =
      -((Matrix.fromBlocks X₁ 0 0 X₂).covSqrt *
        (Matrix.fromBlocks 0 0 0 eBar : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ) *
        (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt) := by
  rw [sscTransformedB]

/-- Square root of a block-diagonal positive-definite matrix $\mathrm{diag}(X_1, X_2)$. -/
theorem covSqrt_fromBlocks_diag {m r : Type*} [Fintype m] [Fintype r]
    {X₁ : Matrix m m ℝ} {X₂ : Matrix r r ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) :
    (Matrix.fromBlocks X₁ 0 0 X₂).covSqrt =
      Matrix.fromBlocks X₁.covSqrt 0 0 X₂.covSqrt := by
  classical
  have hA0 : (Matrix.fromBlocks X₁ 0 0 X₂).PosDef := posDef_fromBlocks_diag hX₁ hX₂
  have hsq_pd : (Matrix.fromBlocks X₁.covSqrt 0 0 X₂.covSqrt).PosDef :=
    posDef_fromBlocks_diag hX₁.posDef_covSqrt hX₂.posDef_covSqrt
  refine ((hA0.posSemidef.eq_covSqrt_iff hsq_pd.posSemidef).mpr ?_).symm
  rw [Matrix.fromBlocks_multiply]
  simp [hX₁.posSemidef.covSqrt_mul_self, hX₂.posSemidef.covSqrt_mul_self]

/-- Inverse square root of a block-diagonal positive-definite matrix $\mathrm{diag}(X_1, X_2)$. -/
theorem posDefInvSqrt_fromBlocks_diag {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    {X₁ : Matrix m m ℝ} {X₂ : Matrix r r ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) :
    (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt =
      Matrix.fromBlocks X₁.posDefInvSqrt 0 0 X₂.posDefInvSqrt := by
  have hA0 : (Matrix.fromBlocks X₁ 0 0 X₂).PosDef := posDef_fromBlocks_diag hX₁ hX₂
  have hinv_pd : (Matrix.fromBlocks X₁.posDefInvSqrt 0 0 X₂.posDefInvSqrt).PosDef :=
    posDef_fromBlocks_diag hX₁.posDef_posDefInvSqrt hX₂.posDef_posDefInvSqrt
  refine ((hA0.eq_posDefInvSqrt_iff hinv_pd.posSemidef).mpr ?_).symm
  have hprod : Matrix.fromBlocks X₁ 0 0 X₂ *
      (Matrix.fromBlocks X₁.posDefInvSqrt 0 0 X₂.posDefInvSqrt *
        Matrix.fromBlocks X₁.posDefInvSqrt 0 0 X₂.posDefInvSqrt) = 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hX₁.posDefInvSqrt_mul_self, hX₂.posDefInvSqrt_mul_self,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX₁.det_pos.ne'),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX₂.det_pos.ne')]
  exact (inv_eq_right_inv hprod).symm

/-- Each transformed Jacobian matrix `sscTransformedA` is symmetric when $\mathbf{A}^{(0)}
\overline{\mathbf{A}}^{(k)}$ is symmetric (line 299). -/
theorem isSymm_sscTransformedA {m r d : ℕ}
    {X₁ : Matrix (Fin m) (Fin m) ℝ} {X₂ : Matrix (Fin r) (Fin r) ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (k : Fin d)
    (hsymm : (Matrix.fromBlocks X₁ 0 0 X₂ *
      Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)).IsSymm) :
    (sscTransformedA X₁ X₂ aBar bBar cBar dBar k).IsSymm := by
  have hA0 : (Matrix.fromBlocks X₁ 0 0 X₂).PosDef := posDef_fromBlocks_diag hX₁ hX₂
  have hS : (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt.IsSymm := hA0.isSymm_posDefInvSqrt
  rw [sscTransformedA_def]
  change ((Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt *
      (Matrix.fromBlocks X₁ 0 0 X₂ * Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)) *
      (Matrix.fromBlocks X₁ 0 0 X₂).posDefInvSqrt)ᵀ = _
  rw [transpose_mul, transpose_mul, hS.eq, hsymm.eq, ← Matrix.mul_assoc]

/-- Block formula for the symmetrized Jacobian `sscTransformedA` (lines 308–311, with repaired
off-diagonal similarity factors $\mathbf{b}_k = \mathbf{X}_1^{1/2}\overline{\mathbf{b}}_k
\mathbf{X}_2^{-1/2}$ and $\mathbf{c}_k = \mathbf{X}_2^{1/2}\overline{\mathbf{c}}_k
\mathbf{X}_1^{-1/2}$). -/
theorem sscTransformedA_eq_fromBlocks {m r d : ℕ}
    {X₁ : Matrix (Fin m) (Fin m) ℝ} {X₂ : Matrix (Fin r) (Fin r) ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (k : Fin d) :
    sscTransformedA X₁ X₂ aBar bBar cBar dBar k =
      Matrix.fromBlocks
        (X₁.covSqrt * aBar k * X₁.posDefInvSqrt)
        (X₁.covSqrt * bBar k * X₂.posDefInvSqrt)
        (X₂.covSqrt * cBar k * X₁.posDefInvSqrt)
        (X₂.covSqrt * dBar k * X₂.posDefInvSqrt) := by
  have h1 : X₁.posDefInvSqrt * X₁ = X₁.covSqrt := by
    calc
      X₁.posDefInvSqrt * X₁
        = X₁.posDefInvSqrt * (X₁.covSqrt * X₁.covSqrt) := by
            rw [hX₁.posSemidef.covSqrt_mul_self]
      _ = (X₁.posDefInvSqrt * X₁.covSqrt) * X₁.covSqrt := by simp [Matrix.mul_assoc]
      _ = X₁.covSqrt := by rw [hX₁.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]
  have h2 : X₂.posDefInvSqrt * X₂ = X₂.covSqrt := by
    calc
      X₂.posDefInvSqrt * X₂
        = X₂.posDefInvSqrt * (X₂.covSqrt * X₂.covSqrt) := by
            rw [hX₂.posSemidef.covSqrt_mul_self]
      _ = (X₂.posDefInvSqrt * X₂.covSqrt) * X₂.covSqrt := by simp [Matrix.mul_assoc]
      _ = X₂.covSqrt := by rw [hX₂.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]
  rw [sscTransformedA_def, posDefInvSqrt_fromBlocks_diag hX₁ hX₂,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [← Matrix.mul_assoc, h1, h2]

/-- Symmetry of $\mathbf{A}^{(k)}$ implies $\mathbf{c}_k = \mathbf{b}_k^T$. -/
theorem sscTransformedA_block_transpose {m r d : ℕ}
    {X₁ : Matrix (Fin m) (Fin m) ℝ} {X₂ : Matrix (Fin r) (Fin r) ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (aBar : Fin d → Matrix (Fin m) (Fin m) ℝ)
    (bBar : Fin d → Matrix (Fin m) (Fin r) ℝ)
    (cBar : Fin d → Matrix (Fin r) (Fin m) ℝ)
    (dBar : Fin d → Matrix (Fin r) (Fin r) ℝ)
    (k : Fin d)
    (hsymm : (Matrix.fromBlocks X₁ 0 0 X₂ *
      Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)).IsSymm) :
    X₂.covSqrt * cBar k * X₁.posDefInvSqrt =
      (X₁.covSqrt * bBar k * X₂.posDefInvSqrt)ᵀ := by
  have hAk := isSymm_sscTransformedA hX₁ hX₂ aBar bBar cBar dBar k hsymm
  rw [sscTransformedA_eq_fromBlocks hX₁ hX₂] at hAk
  ext i j
  have hij := congr_fun₂ hAk (Sum.inr i) (Sum.inl j)
  simpa [transpose_apply] using hij.symm

/-- Block formula for `sscTransformedB` (line 312). -/
theorem sscTransformedB_eq_fromBlocks {m r : ℕ}
    {X₁ : Matrix (Fin m) (Fin m) ℝ} {X₂ : Matrix (Fin r) (Fin r) ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (eBar : Matrix (Fin r) (Fin r) ℝ) :
    sscTransformedB X₁ X₂ eBar =
      Matrix.fromBlocks 0 0 0 (-(X₂.covSqrt * eBar * X₂.posDefInvSqrt)) := by
  rw [sscTransformedB_def, covSqrt_fromBlocks_diag hX₁ hX₂,
    posDefInvSqrt_fromBlocks_diag hX₁ hX₂, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  simp

/-- PDE variable-transformation equivalence (lines 281–302, `\eqref{symm_hyp_sys}`): if $\mathbf{U}$
satisfies $\partial_t\mathbf{U} + \sum_{k=1}^d \overline{\mathbf{A}}^{(k)}\partial_{x_k}\mathbf{U}
= \overline{\mathbf{B}}\mathbf{U}$ and $\mathbf{w} = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}$, then
$\partial_t\mathbf{w} + \sum_{k=1}^d \mathbf{A}^{(k)}\partial_{x_k}\mathbf{w} +
\mathbf{B}\mathbf{w} = 0$. -/
theorem ssc_pde_transform {m r d : ℕ}
    {X₁ : Matrix (Fin m) (Fin m) ℝ} {X₂ : Matrix (Fin r) (Fin r) ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    {aBar : Fin d → Matrix (Fin m) (Fin m) ℝ}
    {bBar : Fin d → Matrix (Fin m) (Fin r) ℝ}
    {cBar : Fin d → Matrix (Fin r) (Fin m) ℝ}
    {dBar : Fin d → Matrix (Fin r) (Fin r) ℝ}
    {eBar : Matrix (Fin r) (Fin r) ℝ}
    {U Ut : Fin m ⊕ Fin r → ℝ} {Ux : Fin d → Fin m ⊕ Fin r → ℝ}
    (hpdeU : Ut + ∑ k, Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k) *ᵥ Ux k =
      Matrix.fromBlocks 0 0 0 eBar *ᵥ U) :
    let A0 := Matrix.fromBlocks X₁ 0 0 X₂
    A0.covSqrt *ᵥ Ut +
      ∑ k, sscTransformedA X₁ X₂ aBar bBar cBar dBar k *ᵥ (A0.covSqrt *ᵥ Ux k) +
      sscTransformedB X₁ X₂ eBar *ᵥ (A0.covSqrt *ᵥ U) = 0 := by
  intro A0
  have hA0 : A0.PosDef := posDef_fromBlocks_diag hX₁ hX₂
  have hInvSq : A0.posDefInvSqrt * A0.covSqrt = 1 := hA0.posDefInvSqrt_mul_covSqrt
  have hInvA0 : A0.posDefInvSqrt * A0 = A0.covSqrt := by
    calc
      A0.posDefInvSqrt * A0
        = A0.posDefInvSqrt * (A0.covSqrt * A0.covSqrt) := by rw [hA0.posSemidef.covSqrt_mul_self]
      _ = (A0.posDefInvSqrt * A0.covSqrt) * A0.covSqrt := by simp [Matrix.mul_assoc]
      _ = A0.covSqrt := by rw [hInvSq, Matrix.one_mul]
  have htermA : ∀ k : Fin d,
      sscTransformedA X₁ X₂ aBar bBar cBar dBar k *ᵥ (A0.covSqrt *ᵥ Ux k) =
        A0.covSqrt *ᵥ (Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k) *ᵥ Ux k) := by
    intro k
    rw [sscTransformedA_def, mulVec_mulVec]
    have hm : (A0.posDefInvSqrt *
          (A0 * Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)) *
          A0.posDefInvSqrt) * A0.covSqrt =
        A0.covSqrt * Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k) := by
      calc
        (A0.posDefInvSqrt *
              (A0 * Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)) *
              A0.posDefInvSqrt) * A0.covSqrt
          = (A0.posDefInvSqrt * A0) *
              Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k) *
              (A0.posDefInvSqrt * A0.covSqrt) := by simp [Matrix.mul_assoc]
        _ = A0.covSqrt * Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k) := by
              rw [hInvA0, hInvSq, Matrix.mul_one]
    rw [hm, ← mulVec_mulVec]
  have htermB : sscTransformedB X₁ X₂ eBar *ᵥ (A0.covSqrt *ᵥ U) =
      -(A0.covSqrt *ᵥ (Matrix.fromBlocks 0 0 0 eBar *ᵥ U)) := by
    rw [sscTransformedB_def, neg_mulVec, mulVec_mulVec]
    have hm : (A0.covSqrt * Matrix.fromBlocks 0 0 0 eBar * A0.posDefInvSqrt) * A0.covSqrt =
        A0.covSqrt * Matrix.fromBlocks 0 0 0 eBar := by
      calc
        (A0.covSqrt * Matrix.fromBlocks 0 0 0 eBar * A0.posDefInvSqrt) * A0.covSqrt
          = A0.covSqrt * Matrix.fromBlocks 0 0 0 eBar * (A0.posDefInvSqrt * A0.covSqrt) := by
              simp [Matrix.mul_assoc]
        _ = A0.covSqrt * Matrix.fromBlocks 0 0 0 eBar := by rw [hInvSq, Matrix.mul_one]
    rw [hm, ← mulVec_mulVec]
  simp only [htermA, htermB, ← mulVec_sum, ← mulVec_add, hpdeU, add_neg_cancel]

/-- Property (ii) transfers under similarity by $\mathbf{X}_2^{1/2}$: if
$-(\mathbf{X}_2\overline{\mathbf{e}} + \overline{\mathbf{e}}^T\mathbf{X}_2) > 0$, then for
$\mathbf{e} = \mathbf{X}_2^{1/2}\overline{\mathbf{e}}\mathbf{X}_2^{-1/2}$,
$-(\mathbf{e} + \mathbf{e}^T) > 0$ (lines 317–330). -/
theorem sscTransformedB_e_symm_posDef {r : ℕ}
    {X₂ eBar : Matrix (Fin r) (Fin r) ℝ}
    (hX₂ : X₂.PosDef) (he : (-(X₂ * eBar + eBarᵀ * X₂)).PosDef) :
    let e := X₂.covSqrt * eBar * X₂.posDefInvSqrt
    (-(e + eᵀ)).PosDef := by
  intro e
  have hS : X₂.posDefInvSqrt.IsSymm := hX₂.isSymm_posDefInvSqrt
  have hSq : X₂.covSqrt * X₂.covSqrt = X₂ := hX₂.posSemidef.covSqrt_mul_self
  have hcong : -(e + eᵀ) =
      X₂.posDefInvSqrt * (-(X₂ * eBar + eBarᵀ * X₂)) * star X₂.posDefInvSqrt := by
    have hstar : star X₂.posDefInvSqrt = X₂.posDefInvSqrt := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hS.eq]
    rw [hstar]
    dsimp only [e]
    calc
      -(X₂.covSqrt * eBar * X₂.posDefInvSqrt +
          (X₂.covSqrt * eBar * X₂.posDefInvSqrt)ᵀ)
        = -(X₂.covSqrt * eBar * X₂.posDefInvSqrt +
            X₂.posDefInvSqrt * eBarᵀ * X₂.covSqrt) := by
            simp [transpose_mul, hS.eq, (isSymm_covSqrt X₂).eq, Matrix.mul_assoc]
      _ = -((X₂.posDefInvSqrt * X₂.covSqrt) * (X₂.covSqrt * eBar * X₂.posDefInvSqrt) +
            (X₂.posDefInvSqrt * eBarᵀ * X₂.covSqrt) * (X₂.covSqrt * X₂.posDefInvSqrt)) := by
            rw [hX₂.posDefInvSqrt_mul_covSqrt, hX₂.covSqrt_mul_posDefInvSqrt,
              Matrix.one_mul, Matrix.mul_one]
      _ = X₂.posDefInvSqrt * (-(X₂.covSqrt * X₂.covSqrt * eBar +
            eBarᵀ * (X₂.covSqrt * X₂.covSqrt))) * X₂.posDefInvSqrt := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = X₂.posDefInvSqrt * (-(X₂ * eBar + eBarᵀ * X₂)) * X₂.posDefInvSqrt := by
            rw [hSq]
  rw [hcong]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hX₂.posDef_posDefInvSqrt.isUnit).mpr he

/-- Linear Lyapunov potential $\mu(\mathbf{x}) = \sum_{k=1}^d \frac{\alpha_k}{K} x_k + \ln K$
constructed in the proof of Theorem 4.1 (lines 410, 420). -/
noncomputable def sscLinearPotential {d : ℕ} (α : Fin d → ℝ) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k, (α k / K) * x k + Real.log K

theorem sscLinearPotential_def {d : ℕ} (α : Fin d → ℝ) (K : ℝ) (x : Fin d → ℝ) :
    sscLinearPotential α K x = ∑ k, (α k / K) * x k + Real.log K := by
  rw [sscLinearPotential]

/-- Fréchet derivative of `sscLinearPotential α K`. -/
noncomputable def sscLinearPotentialFDeriv {d : ℕ} (α : Fin d → ℝ) (K : ℝ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin d, (α k / K) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k

theorem hasFDerivAt_sscLinearPotential {d : ℕ} (α : Fin d → ℝ) (K : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (sscLinearPotential α K) (sscLinearPotentialFDeriv α K) x := by
  have hlin : HasFDerivAt (fun y : Fin d → ℝ ↦ ∑ k : Fin d, (α k / K) * y k)
      (sscLinearPotentialFDeriv α K) x := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt
        (x := x)).const_smul (α k / K)
    simpa [sscLinearPotentialFDeriv, smul_eq_mul] using hsum
  unfold sscLinearPotential
  exact hlin.add_const (Real.log K)

@[simp]
theorem sscLinearPotentialFDeriv_single {d : ℕ} (α : Fin d → ℝ) (K : ℝ) (k : Fin d) :
    sscLinearPotentialFDeriv α K (Pi.single k 1) = α k / K := by
  simp [sscLinearPotentialFDeriv, Pi.single_apply]

/-- **Theorem 4.1 (`\label{thm:main}`, LMI feasibility part, lines 269–410):**
If the multi-dimensional constant-coefficient hyperbolic system satisfies the SSC properties
(i)–(iii) (`IsSSCHyperbolic`), then there exist symmetrizers $\mathbf{X}_1, \mathbf{X}_2 > 0$,
scaling $K > 0$, and decay rate $C > 0$ such that the linear Lyapunov potential
$\mu(\mathbf{x}) = \sum_{k=1}^d \frac{\alpha_k}{K} x_k + \ln K$ satisfies the modified LMI
(`\label{ineq:control_LMI2}`) on every spatial domain $\Omega \subset \mathbb{R}^d$. -/
theorem thm_main_lmi {m r d : ℕ}
    {aBar : Fin d → Matrix (Fin m) (Fin m) ℝ}
    {bBar : Fin d → Matrix (Fin m) (Fin r) ℝ}
    {cBar : Fin d → Matrix (Fin r) (Fin m) ℝ}
    {dBar : Fin d → Matrix (Fin r) (Fin r) ℝ}
    {eBar : Matrix (Fin r) (Fin r) ℝ}
    (hssc : IsSSCHyperbolic aBar bBar cBar dBar eBar) :
    ∃ (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ)
      (α : Fin d → ℝ) (K C : ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ 0 < K ∧ 0 < C ∧
      (∀ k : Fin d, (sscTransformedA X₁ X₂ aBar bBar cBar dBar k).IsSymm) ∧
      ∀ Ω : Set (Fin d → ℝ),
        (∀ x ∈ Ω, HasFDerivAt (sscLinearPotential α K) (sscLinearPotentialFDeriv α K) x) ∧
        IsModifiedLMIFeasible
          (fun _ ↦ sscTransformedA X₁ X₂ aBar bBar cBar dBar)
          (fun _ ↦ lmiRemainder (fun _ : Fin d ↦ 0) (sscTransformedB X₁ X₂ eBar))
          (fun _ k ↦ sscLinearPotentialFDeriv α K (Pi.single k 1)) Ω C := by
  obtain ⟨X₁, X₂, α, hX₁, hX₂, hsymm, he, ha⟩ := hssc
  let a : Fin d → Matrix (Fin m) (Fin m) ℝ := fun k ↦ X₁.covSqrt * aBar k * X₁.posDefInvSqrt
  let b : Fin d → Matrix (Fin m) (Fin r) ℝ := fun k ↦ X₁.covSqrt * bBar k * X₂.posDefInvSqrt
  let dMat : Fin d → Matrix (Fin r) (Fin r) ℝ := fun k ↦ X₂.covSqrt * dBar k * X₂.posDefInvSqrt
  let e : Matrix (Fin r) (Fin r) ℝ := X₂.covSqrt * eBar * X₂.posDefInvSqrt
  let Ablk : Matrix (Fin m) (Fin m) ℝ := ∑ k, α k • a k
  let Bblk : Matrix (Fin m) (Fin r) ℝ := ∑ k, α k • b k
  let Cblk : Matrix (Fin r) (Fin r) ℝ := ∑ k, α k • dMat k
  let Dblk : Matrix (Fin r) (Fin r) ℝ := -(e + eᵀ)
  have hAblk_eq : Ablk = X₁.covSqrt * (∑ k, α k • aBar k) * X₁.posDefInvSqrt := by
    simp only [Ablk, a, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hAblk_neg : (-Ablk).PosDef := by
    rw [hAblk_eq]
    exact ha
  have hCblk_symm : Cblk.IsSymm := by
    ext i j
    simp only [Cblk, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hAk := isSymm_sscTransformedA hX₁ hX₂ aBar bBar cBar dBar k (hsymm k)
    rw [sscTransformedA_eq_fromBlocks hX₁ hX₂] at hAk
    have hij := congr_fun₂ hAk (Sum.inr j) (Sum.inr i)
    simpa [dMat, transpose_apply] using hij.symm
  have hDblk_pd : Dblk.PosDef := sscTransformedB_e_symm_posDef hX₂ he
  obtain ⟨K, hK, hSchur⟩ := schur_negDef_of_large_damping hAblk_neg hCblk_symm hDblk_pd
  obtain ⟨cM, hcM, hM_lb⟩ := posDef_exists_lower_bound hSchur
  let C : ℝ := cM / K
  have hC : 0 < C := div_pos hcM hK
  refine ⟨X₁, X₂, α, K, C, hX₁, hX₂, hK, hC,
    fun k ↦ isSymm_sscTransformedA hX₁ hX₂ aBar bBar cBar dBar k (hsymm k), fun Ω ↦ ?_⟩
  refine ⟨fun x _ ↦ hasFDerivAt_sscLinearPotential α K x, ?_⟩
  rw [isModifiedLMIFeasible_def]
  refine ⟨hC, fun x _ ↦ ?_⟩
  simp only [sscLinearPotentialFDeriv_single]
  let M : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ :=
    -(Matrix.fromBlocks Ablk Bblk Bblkᵀ (Cblk - K • Dblk))
  have hblocks_eq :
      -(C • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ) +
          lmiRemainder (fun _ : Fin d ↦ 0) (sscTransformedB X₁ X₂ eBar) +
          ∑ k, (α k / K) • sscTransformedA X₁ X₂ aBar bBar cBar dBar k) =
        (1 / K) • M - C • 1 := by
    have hK_ne : K ≠ 0 := ne_of_gt hK
    have hsumA : ∑ k, α k • sscTransformedA X₁ X₂ aBar bBar cBar dBar k =
        Matrix.fromBlocks Ablk Bblk Bblkᵀ Cblk := by
      have hblock_k : ∀ k : Fin d,
          sscTransformedA X₁ X₂ aBar bBar cBar dBar k =
            Matrix.fromBlocks (a k) (b k) (b k)ᵀ (dMat k) := by
        intro k
        rw [sscTransformedA_eq_fromBlocks hX₁ hX₂,
          sscTransformedA_block_transpose hX₁ hX₂ aBar bBar cBar dBar k (hsymm k)]
      simp only [hblock_k]
      ext (i | i) (j | j) <;>
        simp [Ablk, Bblk, Cblk, Matrix.sum_apply, smul_eq_mul, transpose_apply]
    have hB_term : K • lmiRemainder (fun _ : Fin d ↦ 0) (sscTransformedB X₁ X₂ eBar) =
        Matrix.fromBlocks 0 0 0 (-(K • Dblk)) := by
      have hB : sscTransformedB X₁ X₂ eBar = Matrix.fromBlocks 0 0 0 (-e) :=
        sscTransformedB_eq_fromBlocks hX₁ hX₂ eBar
      rw [lmiRemainder_zero_dA, hB]
      ext (i | i) (j | j) <;> simp [Dblk, transpose_apply]; ring
    have hM_expand : M =
        -(K • lmiRemainder (fun _ : Fin d ↦ 0) (sscTransformedB X₁ X₂ eBar) +
            ∑ k, α k • sscTransformedA X₁ X₂ aBar bBar cBar dBar k) := by
      rw [hB_term, hsumA]
      dsimp only [M]
      ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]
    have hscale : (1 / K) • (∑ k, α k • sscTransformedA X₁ X₂ aBar bBar cBar dBar k) =
        ∑ k, (α k / K) • sscTransformedA X₁ X₂ aBar bBar cBar dBar k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    rw [hM_expand, ← hscale]
    ext i j
    simp [Matrix.sum_apply, smul_eq_mul]
    field_simp [hK_ne]
    ring
  rw [hblocks_eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact isHermitian_iff_isSymm.mpr
      ((hSchur.isHermitian.isSymm.smul (1 / K)).sub (Matrix.isSymm_one.smul C))
  · intro v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hlb : cM * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := hM_lb v
    have hKc : (1 / K) * cM = C := by
      dsimp only [C]
      ring
    have hnonneg_invK : 0 ≤ 1 / K := div_nonneg zero_le_one (le_of_lt hK)
    have hscaled_lb : (1 / K) * (cM * (v ⬝ᵥ v)) ≤ (1 / K) * (v ⬝ᵥ (M *ᵥ v)) :=
      mul_le_mul_of_nonneg_left hlb hnonneg_invK
    rw [← mul_assoc, hKc] at hscaled_lb
    linarith

/-- **Theorem 4.1 (`\label{thm:main}`, exponential $L_1$ decay on box domains, lines 269–411):**
For any constant-coefficient hyperbolic system in dimension $d + 1$ satisfying `IsSSCHyperbolic`,
there exist symmetrizers $\mathbf{X}_1, \mathbf{X}_2 > 0$, scaling $K > 0$, and decay rate $C > 0$
such that for every box $\Omega = [\mathbf{a}, \mathbf{b}] \subset \mathbb{R}^{d+1}$ and every
classical solution $\mathbf{w}$ of the transformed symmetric system `\eqref{symm_hyp_sys}` with
nonnegative boundary flux `TauCeti.boxBoundarySum`, $L_1(t) \le L_1(0) e^{-Ct}$ for $t \ge 0$. -/
theorem thm_main_exp_decay_box {m r d : ℕ}
    {aBar : Fin (d + 1) → Matrix (Fin m) (Fin m) ℝ}
    {bBar : Fin (d + 1) → Matrix (Fin m) (Fin r) ℝ}
    {cBar : Fin (d + 1) → Matrix (Fin r) (Fin m) ℝ}
    {dBar : Fin (d + 1) → Matrix (Fin r) (Fin r) ℝ}
    {eBar : Matrix (Fin r) (Fin r) ℝ}
    (hssc : IsSSCHyperbolic aBar bBar cBar dBar eBar) :
    ∃ (X₁ : Matrix (Fin m) (Fin m) ℝ) (X₂ : Matrix (Fin r) (Fin r) ℝ)
      (α : Fin (d + 1) → ℝ) (K C : ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ 0 < K ∧ 0 < C ∧
      ∀ {a b : Fin (d + 1) → ℝ} (_hab : a ≤ b)
        {w wt : ℝ → (Fin (d + 1) → ℝ) → (Fin m ⊕ Fin r) → ℝ}
        {Dw : ℝ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] (Fin m ⊕ Fin r) → ℝ},
        let A : (Fin (d + 1) → ℝ) → Fin (d + 1) → Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ :=
          fun _ ↦ sscTransformedA X₁ X₂ aBar bBar cBar dBar
        let B : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ := sscTransformedB X₁ X₂ eBar
        let μ : (Fin (d + 1) → ℝ) → ℝ := sscLinearPotential α K
        ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ w p.1 p.2) (Ici 0 ×ˢ Icc a b) →
        (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Set.pi Set.univ (fun i ↦ Ioo (a i) (b i)),
          HasFDerivAt (w t) (Dw t x) x) →
        (∀ t ∈ Ioi (0 : ℝ),
          ∃ ε > 0, Metric.ball t ε ⊆ Ioi 0 ∧
            AEStronglyMeasurable (fun x ↦ 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x))
              (volume.restrict (Icc a b)) ∧
            (∃ bound : (Fin (d + 1) → ℝ) → ℝ,
              Integrable bound (volume.restrict (Icc a b)) ∧
              ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ s ∈ Metric.ball t ε,
                ‖2 * (w s x ⬝ᵥ wt s x) * Real.exp (μ x)‖ ≤ bound x) ∧
            ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ s ∈ Metric.ball t ε,
              HasDerivAt (fun s' ↦ w s' x) (wt s x) s) →
        (∀ t ∈ Ioi (0 : ℝ),
          IntegrableOn (fun x ↦ ∑ k,
            (2 * (w t x ⬝ᵥ (A x k *ᵥ Dw t x (Pi.single k 1))) +
              (α k / K) * (w t x ⬝ᵥ (A x k *ᵥ w t x))) * Real.exp (μ x)) (Icc a b)) →
        (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Set.pi Set.univ (fun i ↦ Ioo (a i) (b i)),
          wt t x + ∑ k, A x k *ᵥ Dw t x (Pi.single k 1) + B *ᵥ w t x = 0) →
        (∀ t ∈ Ioi (0 : ℝ),
          0 ≤ TauCeti.boxBoundarySum a b (energyFlux A μ (w t))) →
        ∀ t ≥ 0, lyapunovL1 (Icc a b) μ w t ≤ lyapunovL1 (Icc a b) μ w 0 * Real.exp (-C * t) := by
  obtain ⟨X₁, X₂, α, K, C, hX₁, hX₂, hK, hC, hAsymm, hmain⟩ := thm_main_lmi hssc
  refine ⟨X₁, X₂, α, K, C, hX₁, hX₂, hK, hC,
    fun {a b} hab {w wt Dw} hw_cont hw_x hw_t hdiv_int hpde hbc ↦ ?_⟩
  have hzero_mat : (Matrix.of fun (_i _j : Fin m ⊕ Fin r) ↦ (0 : ℝ)) = 0 := by
    ext i j; rfl
  have hLMI : IsModifiedLMIFeasible
      (fun _ ↦ sscTransformedA X₁ X₂ aBar bBar cBar dBar)
      (fun _ ↦ lmiRemainder
        (fun _k : Fin (d + 1) ↦ Matrix.of fun (_i _j : Fin m ⊕ Fin r) ↦
          (0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) (Pi.single _k 1))
        (sscTransformedB X₁ X₂ eBar))
      (fun _x k ↦ sscLinearPotentialFDeriv α K (Pi.single k 1)) (Icc a b) C := by
    simpa only [zero_apply, hzero_mat] using (hmain (Icc a b)).2
  have hμ_cont : ContinuousOn (sscLinearPotential α K) (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_sscLinearPotential α K x).continuousAt).continuousOn
  have hdiv_int' : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun x ↦ ∑ k : Fin (d + 1),
        (2 * (w t x ⬝ᵥ
            (sscTransformedA X₁ X₂ aBar bBar cBar dBar k *ᵥ Dw t x (Pi.single k 1))) +
          w t x ⬝ᵥ (Matrix.of (fun (_i _j : Fin m ⊕ Fin r) ↦
              (0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) (Pi.single k 1)) *ᵥ w t x) +
          sscLinearPotentialFDeriv α K (Pi.single k 1) *
            (w t x ⬝ᵥ (sscTransformedA X₁ X₂ aBar bBar cBar dBar k *ᵥ w t x))) *
          Real.exp (sscLinearPotential α K x)) (Icc a b) := by
    intro t ht
    simpa only [zero_apply, hzero_mat, zero_mulVec, dotProduct_zero, add_zero,
      sscLinearPotentialFDeriv_single] using hdiv_int t ht
  exact lyapunovL1_exp_decay_box (DA := fun _ _ _ _ ↦ 0)
    (Dμ := fun _ ↦ sscLinearPotentialFDeriv α K) hab hLMI
    (fun _ _ k ↦ hAsymm k)
    (fun _ _ _ ↦ continuousOn_const)
    (fun x _ k i j ↦ hasFDerivAt_const (sscTransformedA X₁ X₂ aBar bBar cBar dBar k i j) x)
    hμ_cont
    (fun x _ ↦ hasFDerivAt_sscLinearPotential α K x)
    hw_cont hw_x hw_t hdiv_int' hpde hbc

end SSCComparison

/-! ### Remarks 4.2–4.4 (`main.tex` lines 414–486) -/

section Remarks

/-- The Yang–Yong weighted $L^2$ Lyapunov functional (`\label{eq:lyapunov_yy}`, line 257):
$L_2(t) = \int_\Omega \left(K + \sum_{k=1}^d \alpha_k x_k\right)
\mathbf{U}(t,\mathbf{x})^T \mathbf{A}^{(0)} \mathbf{U}(t,\mathbf{x})\,\mathrm{d}\mathbf{x}$. -/
noncomputable def lyapunovL2 {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (K : ℝ) (α : Fin d → ℝ)
    (A0 : Matrix ι ι ℝ) (U : ℝ → (Fin d → ℝ) → ι → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, (K + ∑ k, α k * x k) * (U t x ⬝ᵥ (A0 *ᵥ U t x))

theorem lyapunovL2_def {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (K : ℝ) (α : Fin d → ℝ)
    (A0 : Matrix ι ι ℝ) (U : ℝ → (Fin d → ℝ) → ι → ℝ) (t : ℝ) :
    lyapunovL2 Ω K α A0 U t =
      ∫ x in Ω, (K + ∑ k, α k * x k) * (U t x ⬝ᵥ (A0 *ᵥ U t x)) := by
  rw [lyapunovL2]

/-- Under $\mathbf{w} = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}$ with $\mathbf{A}^{(0)} > 0$,
$\mathbf{w}^T \mathbf{w} = \mathbf{U}^T \mathbf{A}^{(0)} \mathbf{U}$. -/
theorem quadForm_covSqrt_mulVec {ι : Type*} [Fintype ι]
    {A0 : Matrix ι ι ℝ} (hA0 : A0.PosDef) (u : ι → ℝ) :
    (A0.covSqrt *ᵥ u) ⬝ᵥ (A0.covSqrt *ᵥ u) = u ⬝ᵥ (A0 *ᵥ u) := by
  have hsym : A0.covSqrtᵀ = A0.covSqrt := (isSymm_covSqrt A0).eq
  have hsq : A0.covSqrt * A0.covSqrt = A0 := hA0.posSemidef.covSqrt_mul_self
  calc
    (A0.covSqrt *ᵥ u) ⬝ᵥ (A0.covSqrt *ᵥ u)
      = u ᵥ* A0.covSqrtᵀ ⬝ᵥ (A0.covSqrt *ᵥ u) := by rw [vecMul_transpose]
    _ = u ᵥ* A0.covSqrt ⬝ᵥ (A0.covSqrt *ᵥ u) := by rw [hsym]
    _ = u ᵥ* (A0.covSqrt * A0.covSqrt) ⬝ᵥ u := by rw [dotProduct_mulVec, vecMul_vecMul]
    _ = u ⬝ᵥ (A0 *ᵥ u) := by rw [hsq, ← dotProduct_mulVec]

/-- Convexity lower bound on the exponential Lyapunov weight (Remark 4.2, lines 427–434):
for $K > 0$,
$\exp\left(\sum_{k=1}^d \frac{\alpha_k}{K} x_k + \ln K\right) \ge K + \sum_{k=1}^d \alpha_k x_k$. -/
theorem exp_potential_ge_linear_weight {d : ℕ} {K : ℝ} (hK : 0 < K)
    (α x : Fin d → ℝ) :
    K + ∑ k, α k * x k ≤ Real.exp (sscLinearPotential α K x) := by
  rw [sscLinearPotential_def]
  let z : ℝ := ∑ k, (α k / K) * x k
  have hz : K * (z + 1) = K + ∑ k, α k * x k := by
    have hKz : K * z = ∑ k, α k * x k := by
      simp only [z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : K ≠ 0 := ne_of_gt hK
      field_simp [hne]
    linarith
  rw [Real.exp_add, Real.exp_log hK, mul_comm, ← hz]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (le_of_lt hK)

/-- **Remark 4.2 (`\label{ineq:lyapunov_comp}`, line 440):**
Under $\mathbf{w}(t,\mathbf{x}) = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}(t,\mathbf{x})$ and
$\mu(\mathbf{x}) = \sum_{k=1}^d \frac{\alpha_k}{K} x_k + \ln K$ with $K > 0$,
$L_1(t) \ge L_2(t)$. -/
theorem lyapunovL1_ge_lyapunovL2 {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω) {K : ℝ} (hK : 0 < K) (α : Fin d → ℝ)
    {A0 : Matrix ι ι ℝ} (hA0 : A0.PosDef)
    {U w : ℝ → (Fin d → ℝ) → ι → ℝ} (t : ℝ)
    (hw : ∀ x ∈ Ω, w t x = A0.covSqrt *ᵥ U t x)
    (hint2 : Integrable (fun x ↦ (K + ∑ k, α k * x k) * (U t x ⬝ᵥ (A0 *ᵥ U t x)))
      (volume.restrict Ω))
    (hint1 : Integrable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (sscLinearPotential α K x))
      (volume.restrict Ω)) :
    lyapunovL2 Ω K α A0 U t ≤ lyapunovL1 Ω (sscLinearPotential α K) w t := by
  rw [lyapunovL2_def, lyapunovL1_def]
  refine integral_mono_ae hint2 hint1 ((ae_restrict_iff' hΩ).mpr ?_)
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  dsimp only
  rw [hw x hx, quadForm_covSqrt_mulVec hA0]
  have hquad_nn : 0 ≤ U t x ⬝ᵥ (A0 *ᵥ U t x) := by
    simpa only [star_trivial] using hA0.posSemidef.dotProduct_mulVec_nonneg (U t x)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_potential_ge_linear_weight hK α x) hquad_nn

/-- **Remark 4.2 (lines 448–449):**
If $L_1$ has time derivative $L_1'(t)$ satisfying $L_1'(t) \le -C L_1(t)$ with $C > 0$, then under
$\mathbf{w} = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}$ and $\mu = \sum_k (\alpha_k/K) x_k + \ln K$,
$L_1'(t) \le -C L_1(t) \le -C L_2(t)$. -/
theorem lyapunovL1_hasDerivAt_le_neg_lyapunovL2 {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω) {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (α : Fin d → ℝ) {A0 : Matrix ι ι ℝ} (hA0 : A0.PosDef)
    {U w : ℝ → (Fin d → ℝ) → ι → ℝ} {t dL1 : ℝ}
    (hw : ∀ x ∈ Ω, w t x = A0.covSqrt *ᵥ U t x)
    (hint2 : Integrable (fun x ↦ (K + ∑ k, α k * x k) * (U t x ⬝ᵥ (A0 *ᵥ U t x)))
      (volume.restrict Ω))
    (hint1 : Integrable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (sscLinearPotential α K x))
      (volume.restrict Ω))
    (hderiv : HasDerivAt (lyapunovL1 Ω (sscLinearPotential α K) w) dL1 t)
    (hle : dL1 ≤ -C * lyapunovL1 Ω (sscLinearPotential α K) w t) :
    HasDerivAt (lyapunovL1 Ω (sscLinearPotential α K) w) dL1 t ∧
    dL1 ≤ -C * lyapunovL1 Ω (sscLinearPotential α K) w t ∧
    -C * lyapunovL1 Ω (sscLinearPotential α K) w t ≤ -C * lyapunovL2 Ω K α A0 U t := by
  have hcomp := lyapunovL1_ge_lyapunovL2 hΩ hK α hA0 t hw hint2 hint1
  exact ⟨hderiv, hle, by nlinarith⟩

/-- Boundary pencil matrix $\mathbf{A}^*(\nu) := \sum_{k=1}^d \nu_k \mathbf{A}^{(k)}$
(Remark 4.3, line 459). -/
def boundaryPencil {d : ℕ} {n : Type*}
    (A : Fin d → Matrix n n ℝ) (ν : Fin d → ℝ) : Matrix n n ℝ :=
  ∑ k, ν k • A k

theorem boundaryPencil_def {d : ℕ} {n : Type*}
    (A : Fin d → Matrix n n ℝ) (ν : Fin d → ℝ) :
    boundaryPencil A ν = ∑ k, ν k • A k := by
  rw [boundaryPencil]

/-- The boundary pencil $\mathbf{A}^*(\nu)$ is symmetric whenever each $\mathbf{A}^{(k)}$ is
symmetric. -/
theorem isSymm_boundaryPencil {d : ℕ} {n : Type*}
    {A : Fin d → Matrix n n ℝ} (hA : ∀ k : Fin d, (A k).IsSymm) (ν : Fin d → ℝ) :
    (boundaryPencil A ν).IsSymm := by
  ext i j
  simp only [boundaryPencil, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : A k j i = A k i j := by simpa [transpose_apply] using congr_fun₂ (hA k).eq i j
  rw [hk]

/-- **Remark 4.3 (line 463):**
On the boundary with outward unit normal $\mathbf{n}$, there exist an orthogonal matrix $\mathbf{T}$
and real eigenvalues $\lambda_i$ such that
$\mathbf{w}^T \mathbf{A}^*(\mathbf{n})\mathbf{w} =
\sum_i \lambda_i (\mathbf{T}^T \mathbf{w})_i^2$. -/
theorem boundaryPencil_spectral_quadForm {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A : Fin d → Matrix n n ℝ} (hA : ∀ k : Fin d, (A k).IsSymm) (nVec : Fin d → ℝ) :
    ∃ (T : Matrix n n ℝ) (lam : n → ℝ),
      Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
      Tᵀ * boundaryPencil A nVec * T = Matrix.diagonal lam ∧
      ∀ w : n → ℝ,
        w ⬝ᵥ (boundaryPencil A nVec *ᵥ w) = ∑ i : n, lam i * ((Tᵀ *ᵥ w) i) ^ 2 := by
  let H : Matrix n n ℝ := boundaryPencil A nVec
  obtain ⟨T, lam, _hT_unit, hT_orth, hTHT⟩ :=
    (Matrix.PosDef.one (n := n) (R := ℝ)).exists_simultaneous_congruence_diag
      (isHermitian_iff_isSymm.mpr (isSymm_boundaryPencil hA nVec))
  have hTtT : Tᵀ * T = 1 := by simpa using hT_orth
  have hTTt : T * Tᵀ = 1 := mul_eq_one_comm.mp hTtT
  have hTHT' : Tᵀ * H * T = Matrix.diagonal lam := by simpa using hTHT
  refine ⟨T, lam, hTtT, hTTt, hTHT', fun w ↦ ?_⟩
  let v : n → ℝ := Tᵀ *ᵥ w
  calc
    w ⬝ᵥ (H *ᵥ w)
      = (1 *ᵥ w) ⬝ᵥ (H *ᵥ (1 *ᵥ w)) := by simp
    _ = ((T * Tᵀ) *ᵥ w) ⬝ᵥ (H *ᵥ ((T * Tᵀ) *ᵥ w)) := by rw [hTTt]
    _ = (T *ᵥ v) ⬝ᵥ (H *ᵥ (T *ᵥ v)) := by rw [← mulVec_mulVec]
    _ = (T *ᵥ v) ᵥ* H ⬝ᵥ (T *ᵥ v) := dotProduct_mulVec _ _ _
    _ = (v ᵥ* Tᵀ ᵥ* H) ⬝ᵥ (T *ᵥ v) := by rw [← vecMul_transpose]
    _ = (v ᵥ* (Tᵀ * H)) ⬝ᵥ (T *ᵥ v) := by rw [vecMul_vecMul]
    _ = v ⬝ᵥ ((Tᵀ * H) *ᵥ (T *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ ((Tᵀ * H * T) *ᵥ v) := by rw [mulVec_mulVec]
    _ = v ⬝ᵥ (Matrix.diagonal lam *ᵥ v) := by rw [hTHT']
    _ = ∑ i : n, lam i * (v i) ^ 2 := by
        simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

/-- **Remark 4.4 (arbitrary coupling bound, line 474):**
For any real coupling matrix $\mathbf{B}$, there exists $C_B > 0$ such that
$-2\mathbf{w}^T\mathbf{B}\mathbf{w} = -2\mathbf{w}^T\mathbf{B}^{sym}\mathbf{w} \le
C_B (\mathbf{w} \cdot \mathbf{w})$ for all $\mathbf{w}$. -/
theorem arbitrary_coupling_quadForm_bound {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    ∃ CB > (0 : ℝ), ∀ w : n → ℝ,
      -2 * (w ⬝ᵥ (B *ᵥ w)) = -2 * (w ⬝ᵥ (symmPart B *ᵥ w)) ∧
      -2 * (w ⬝ᵥ (B *ᵥ w)) ≤ CB * (w ⬝ᵥ w) := by
  obtain ⟨K₀, hK₀, hbound⟩ := quadForm_rect_am_gm (-symmPart B) zero_lt_one
  refine ⟨1 + K₀, by linarith, fun w ↦ ?_⟩
  have hsym := dotProduct_symmPart_mulVec B w
  refine ⟨by rw [hsym], ?_⟩
  have hneg : -2 * (w ⬝ᵥ (B *ᵥ w)) = 2 * (w ⬝ᵥ ((-symmPart B) *ᵥ w)) := by
    rw [← hsym]
    simp only [neg_mulVec, dotProduct_neg]
    ring
  rw [hneg]
  have habs : 2 * (w ⬝ᵥ ((-symmPart B) *ᵥ w)) ≤ 2 * |w ⬝ᵥ ((-symmPart B) *ᵥ w)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
  have hww := hbound w w
  linarith

/-- **Remark 4.4 (dissipative coupling bound, line 480):**
When $\mathbf{B}^{sym} \ge 0$,
$-2\mathbf{w}^T\mathbf{B}\mathbf{w} = -2\mathbf{w}^T\mathbf{B}^{sym}\mathbf{w} \le 0$
for all $\mathbf{w}$. -/
theorem posSemidef_coupling_quadForm_nonpos {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} (hB : (symmPart B).PosSemidef) (w : n → ℝ) :
    -2 * (w ⬝ᵥ (B *ᵥ w)) = -2 * (w ⬝ᵥ (symmPart B *ᵥ w)) ∧
    -2 * (w ⬝ᵥ (B *ᵥ w)) ≤ 0 := by
  have hsym := dotProduct_symmPart_mulVec B w
  have hnn : 0 ≤ w ⬝ᵥ (symmPart B *ᵥ w) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg w
  exact ⟨by rw [hsym], by linarith⟩

end Remarks

section ErrataCounterexamples

private lemma covSqrt_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).covSqrt = 1 := by
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  exact ((h1pd.posSemidef.eq_covSqrt_iff h1pd.posSemidef).mpr (by simp)).symm

private lemma posDefInvSqrt_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).posDefInvSqrt = 1 := by
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  exact ((h1pd.eq_posDefInvSqrt_iff h1pd.posSemidef).mpr (by simp)).symm

/-- **Erratum counterexample 1 (Section 3, line 242 & Section 4, line 384):**
For $m = r = d = 1$, $\overline{\mathbf{a}}_1 = (-1)$, $\overline{\mathbf{b}}_1 =
\overline{\mathbf{c}}_1 = \overline{\mathbf{d}}_1 = (0)$, $\overline{\mathbf{e}} = (1)$,
$\mathbf{X}_1 = \mathbf{X}_2 = (1)$, and $\alpha_1 = 1$, all standing assumptions and the printed
positive-definiteness condition $\mathbf{X}_2\overline{\mathbf{e}} +
\overline{\mathbf{e}}^T\mathbf{X}_2 > 0$ hold, yet $-2\mathbf{w}^T\mathbf{B}\mathbf{w} =
+\mathbf{q}^T(\mathbf{e}+\mathbf{e}^T)\mathbf{q}$ (contradicting line 384) and the modified LMI
`\eqref{ineq:control_LMI2}` has no solution $(C, m_1)$ with $C > 0$. -/
theorem erratum_ssc_sign_counterexample :
    let X₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let aBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let bBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let cBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let dBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let eBar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let w0 : Fin 1 ⊕ Fin 1 → ℝ := Pi.single (Sum.inr 0) 1
    X₁.PosDef ∧ X₂.PosDef ∧ IsUnit eBar ∧
    (∀ k : Fin 1,
      (Matrix.fromBlocks X₁ 0 0 X₂ *
        Matrix.fromBlocks (aBar k) (bBar k) (cBar k) (dBar k)).IsSymm) ∧
    (X₂ * eBar + eBarᵀ * X₂).PosDef ∧
    (-(X₁.covSqrt * (∑ k : Fin 1, (1 : ℝ) • aBar k) * X₁.posDefInvSqrt)).PosDef ∧
    (-2 * (w0 ⬝ᵥ (sscTransformedB X₁ X₂ eBar *ᵥ w0)) ≠
      -2 * ((fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
        (((X₂.covSqrt * eBar * X₂.posDefInvSqrt) +
          (X₂.covSqrt * eBar * X₂.posDefInvSqrt)ᵀ) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))))) ∧
    ∀ (C : ℝ) (mVec : (Fin 1 → ℝ) → Fin 1 → ℝ), 0 < C →
      ¬ IsModifiedLMIFeasible
          (fun _ ↦ sscTransformedA X₁ X₂ aBar bBar cBar dBar)
          (fun _ ↦ lmiRemainder (fun _ : Fin 1 ↦ 0) (sscTransformedB X₁ X₂ eBar))
          mVec Set.univ C := by
  dsimp only
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hcov1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).covSqrt = 1 := covSqrt_one_fin1
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).posDefInvSqrt = 1 := posDefInvSqrt_one_fin1
  refine ⟨h1pd, h1pd, isUnit_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
  · have h2 : (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [h2]
    exact h1pd.smul zero_lt_two
  · simp [hcov1, hinv1, h1pd]
  · rw [sscTransformedB_eq_fromBlocks h1pd h1pd]
    simp [hcov1, hinv1, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    norm_num
  · intro C mVec _hC hfeas
    rw [isModifiedLMIFeasible_def] at hfeas
    have hpsd := (hfeas.2 0 trivial).dotProduct_mulVec_nonneg (Pi.single (Sum.inr 0) 1)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lmiRemainder_zero_dA, sscTransformedB_eq_fromBlocks h1pd h1pd,
      sscTransformedA_eq_fromBlocks h1pd h1pd] at hpsd
    simp [hcov1, hinv1, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] at hpsd
    linarith

/-- **Erratum counterexample 2 (Section 4, lines 309–310):**
For $m = r = 1$, $\mathbf{X}_1 = (1)$, $\mathbf{X}_2 = (4)$, $\overline{\mathbf{b}}_1 = (4)$, and
$\overline{\mathbf{c}}_1 = (1)$ (so $\mathbf{X}_1\overline{\mathbf{b}}_1 = (4) =
(\mathbf{X}_2\overline{\mathbf{c}}_1)^T$), the upper-right block of
$(\mathbf{A}^{(0)})^{-1/2}(\mathbf{A}^{(0)}\overline{\mathbf{A}}^{(1)})(\mathbf{A}^{(0)})^{-1/2}$
is $\mathbf{X}_1^{1/2}\overline{\mathbf{b}}_1\mathbf{X}_2^{-1/2} = (2)$, which differs from the
printed $\mathbf{X}_1^{1/2}\overline{\mathbf{b}}_1\mathbf{X}_1^{-1/2} = (4)$. -/
theorem erratum_ssc_offdiag_similarity_counterexample :
    let X₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X₂ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let bBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (4 : ℝ) • 1
    let cBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    X₁.PosDef ∧ X₂.PosDef ∧
    (Matrix.fromBlocks X₁ 0 0 X₂ * Matrix.fromBlocks 0 (bBar 0) (cBar 0) 0).IsSymm ∧
    sscTransformedA X₁ X₂ (fun _ ↦ 0) bBar cBar (fun _ ↦ 0) 0 (Sum.inl 0) (Sum.inr 0) ≠
      (X₁.covSqrt * bBar 0 * X₁.posDefInvSqrt) 0 0 := by
  dsimp only
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h4pd : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := h1pd.smul (by norm_num)
  have hcov1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).covSqrt = 1 := covSqrt_one_fin1
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).posDefInvSqrt = 1 := posDefInvSqrt_one_fin1
  have hinv4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).posDefInvSqrt = (1 / 2 : ℝ) • 1 := by
    have hhalf_pd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      h1pd.smul (by norm_num)
    refine ((h4pd.eq_posDefInvSqrt_iff hhalf_pd.posSemidef).mpr ?_).symm
    have hprod : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (((1 / 2 : ℝ) • 1) * ((1 / 2 : ℝ) • 1)) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    exact (inv_eq_right_inv hprod).symm
  refine ⟨h1pd, h4pd, ?_, ?_⟩
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks_multiply]
  · rw [sscTransformedA_eq_fromBlocks h1pd h4pd]
    simp [hcov1, hinv1, hinv4]

end ErrataCounterexamples

end Papers.arxiv_2401_14137
