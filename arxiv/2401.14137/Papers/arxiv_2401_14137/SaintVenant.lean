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

public import Papers.arxiv_2401_14137.SSCComparison
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linearized Two-Dimensional Saint-Venant SSC, LMI Feasibility, and Eigenstructure

Formalizes Section 5.1 (`\label{sec:ex_saintvenant}`, lines 490–630) and Appendix A
(`\label{app:eigenstruct}`, lines 944–1004) of Herty and Thein (arXiv:2401.14137):
1. Spatial Jacobians $\mathbf{A}^{(1)}, \mathbf{A}^{(2)}$ and drag-Coriolis matrix $\mathbf{B}$
   (`\eqref{eq:saintv_sys}`), symmetry, and $\mathbf{B}^{sym} = \mathrm{diag}(0, k, k)$ (refuting
   line 508's strict $\mathbf{B}^{sym} > 0$).
2. Joint `IsSSCHyperbolic` witness in the subcritical regime $0 < w^* < \sqrt{g H^*}$ with $k > 0$,
   plus `finSumFinEquiv` block reindexing to $\mathbf{A}^{(1)}, \mathbf{A}^{(2)}, \mathbf{B}$.
3. The Diagne–Bastin–Coron homogeneous Lyapunov functional `\eqref{eq:lyapunov_dia}`.
4. General 2D and 1D scaled LMI matrices $\mathbf{A}(\mathbf{m})$, conditions (i)–(iii),
   counterexample to `\eqref{constr_decay_rate}` (`erratum_sv_decay_rate_counterexample`), and
   sharp repair $C \le w^* + 2Lk - \sqrt{4L^2k^2 + gH^*}$ connected to `IsModifiedLMIFeasible`.
5. Characteristic polynomial, eigenvalues, orthogonal right eigenvectors, transformation matrix
   $\mathbf{T}(\nu)$, state transforms `\eqref{sv_vec_trafo}`, and boundary quadratic form.

## Main declarations

- `Papers.«arxiv-2401.14137».svA1`, `Papers.«arxiv-2401.14137».svA2Gen`,
  `Papers.«arxiv-2401.14137».svA2`, `Papers.«arxiv-2401.14137».svB`,
  `Papers.«arxiv-2401.14137».svBSymmPart_not_posDef`, `Papers.«arxiv-2401.14137».sv_isSSCHyperbolic`
- `Papers.«arxiv-2401.14137».svDiaMatrix`, `Papers.«arxiv-2401.14137».svDiaLyapunov`
- `Papers.«arxiv-2401.14137».svLMIMatrix2D`, `Papers.«arxiv-2401.14137».svLMIMatrix`,
  `Papers.«arxiv-2401.14137».svLMIMatrix_negSemidef_iff`,
  `Papers.«arxiv-2401.14137».erratum_sv_decay_rate_counterexample`,
  `Papers.«arxiv-2401.14137».svLMIMatrix_chi_two_L_negSemidef`,
  `Papers.«arxiv-2401.14137».sv_modifiedLMI_feasible`
- `Papers.«arxiv-2401.14137».svCharpoly_eq`,
  `Papers.«arxiv-2401.14137».svEigenvectorMatrix_diagonalizes`,
  `Papers.«arxiv-2401.14137».svPencil_quadForm_char`

## Source correspondence

- `main.tex` (`\label{sec:ex_saintvenant}`, lines 490–630;
  `\label{app:eigenstruct}`, lines 944–1004).

## Formalization notes

- `main.tex` (line 508): $\mathbf{B}^{sym} = \mathrm{diag}(0, k, k)$
  has $(0,0)$ entry $0$, so it is positive semidefinite for $k \ge 0$, not strictly positive
  definite (`svBSymmPart_not_posDef`).
- `main.tex` (lines 525–526, 533–534, 541–558,
  `\eqref{constr_decay_rate}`): $2\chi\mathbf{B}^{sym} = \mathrm{diag}(0, 2\chi k, 2\chi k)$ gives
  $-2\chi k$ rather than $-4\chi k$ on the $(1,1)$ and $(2,2)$ entries of $\mathbf{A}(\mathbf{m})$,
  yielding the sharp bound $C \le w^* + 2Lk - \sqrt{4L^2k^2 + gH^*}$ at $m = -1, \chi = 2L$
  (`erratum_sv_decay_rate_counterexample`, `svLMIMatrix_chi_two_L_negSemidef`).
-/

public section

namespace Papers.arxiv_2401_14137

open Matrix Polynomial MeasureTheory

section MatricesAndSSC

/-- First spatial Jacobian $\mathbf{A}^{(1)}$ of the linearized 2D Saint-Venant system. -/
noncomputable def svA1 (wStar g HStar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 => wStar | 0, 1 | 1, 0 => Real.sqrt (g * HStar) | _, _ => 0

theorem svA1_def (wStar g HStar : ℝ) :
    svA1 wStar g HStar = Matrix.of fun i j ↦ match i, j with
      | 0, 0 | 1, 1 | 2, 2 => wStar | 0, 1 | 1, 0 => Real.sqrt (g * HStar) | _, _ => 0 := by
  rw [svA1.eq_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem svA1_apply (wStar g HStar : ℝ) (i j : Fin 3) :
    svA1 wStar g HStar i j = match i, j with
      | 0, 0 | 1, 1 | 2, 2 => wStar | 0, 1 | 1, 0 => Real.sqrt (g * HStar) | _, _ => 0 := by
  rw [svA1_def, Matrix.of_apply]

/-- General second spatial Jacobian $\mathbf{A}^{(2)}$ with steady vertical velocity $v^*$. -/
noncomputable def svA2Gen (vStar g HStar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 => vStar | 0, 2 | 2, 0 => Real.sqrt (g * HStar) | _, _ => 0

theorem svA2Gen_def (vStar g HStar : ℝ) :
    svA2Gen vStar g HStar = Matrix.of fun i j ↦ match i, j with
      | 0, 0 | 1, 1 | 2, 2 => vStar | 0, 2 | 2, 0 => Real.sqrt (g * HStar) | _, _ => 0 := by
  rw [svA2Gen.eq_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem svA2Gen_apply (vStar g HStar : ℝ) (i j : Fin 3) :
    svA2Gen vStar g HStar i j = match i, j with
      | 0, 0 | 1, 1 | 2, 2 => vStar | 0, 2 | 2, 0 => Real.sqrt (g * HStar) | _, _ => 0 := by
  rw [svA2Gen_def, Matrix.of_apply]

/-- Second spatial Jacobian $\mathbf{A}^{(2)}$ at steady vertical velocity $v^* = 0$. -/
noncomputable def svA2 (g HStar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := svA2Gen 0 g HStar

theorem svA2_def (g HStar : ℝ) : svA2 g HStar = svA2Gen 0 g HStar := by rw [svA2]

@[simp] theorem svA2_apply (g HStar : ℝ) (i j : Fin 3) :
    svA2 g HStar i j = match i, j with
      | 0, 2 | 2, 0 => Real.sqrt (g * HStar) | _, _ => 0 := by
  rw [svA2_def, svA2Gen_apply]; fin_cases i <;> fin_cases j <;> rfl

/-- Coupling and drag-Coriolis matrix $\mathbf{B}$ of the linearized 2D Saint-Venant system. -/
def svB (k l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 1 | 2, 2 => k | 1, 2 => -l | 2, 1 => l | _, _ => 0

theorem svB_def (k l : ℝ) :
    svB k l = Matrix.of fun i j ↦ match i, j with
      | 1, 1 | 2, 2 => k | 1, 2 => -l | 2, 1 => l | _, _ => 0 := by
  rw [svB.eq_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem svB_apply (k l : ℝ) (i j : Fin 3) :
    svB k l i j = match i, j with
      | 1, 1 | 2, 2 => k | 1, 2 => -l | 2, 1 => l | _, _ => 0 := by rw [svB_def, Matrix.of_apply]

theorem svA1_isSymm (wStar g HStar : ℝ) : (svA1 wStar g HStar).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem svA2Gen_isSymm (vStar g HStar : ℝ) : (svA2Gen vStar g HStar).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem svA2_isSymm (g HStar : ℝ) : (svA2 g HStar).IsSymm := svA2Gen_isSymm 0 g HStar

theorem svBSymmPart_eq (k l : ℝ) : symmPart (svB k l) = Matrix.diagonal ![0, k, k] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem svBSymmPart_posSemidef {k : ℝ} (hk : 0 ≤ k) (l : ℝ) :
    (symmPart (svB k l)).PosSemidef := by
  rw [svBSymmPart_eq]; refine Matrix.PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> simp [hk]

/-- **Erratum counterexample (Section 5.1, line 508):**
$\mathbf{B}^{sym} = \mathrm{diag}(0, k, k)$ has vanishing $(0,0)$ entry and is never strictly
positive definite. -/
theorem svBSymmPart_not_posDef (k l : ℝ) : ¬ (symmPart (svB k l)).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos (x := Pi.single 0 1) (by simp)
  rw [svBSymmPart_eq] at hpos; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hpos

/-- Upper-left $1 \times 1$ block $\overline{\mathbf{a}}_k$ in the Saint-Venant SSC split. -/
def svSSCaBar (wStar : ℝ) : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ
  | 0 => Matrix.of fun _ _ ↦ wStar | 1 => 0

/-- Upper-right $1 \times 2$ block $\overline{\mathbf{b}}_k$ in the Saint-Venant SSC split. -/
noncomputable def svSSCbBar (g HStar : ℝ) : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => Matrix.of fun _ j ↦ if j = 0 then Real.sqrt (g * HStar) else 0
  | 1 => Matrix.of fun _ j ↦ if j = 1 then Real.sqrt (g * HStar) else 0

/-- Lower-left $2 \times 1$ block $\overline{\mathbf{c}}_k = \overline{\mathbf{b}}_k^T$. -/
noncomputable def svSSCcBar (g HStar : ℝ) (k : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  (svSSCbBar g HStar k)ᵀ

/-- Lower-right $2 \times 2$ block $\overline{\mathbf{d}}_k$ in the Saint-Venant SSC split. -/
def svSSCdBar (wStar : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => wStar • (1 : Matrix (Fin 2) (Fin 2) ℝ) | 1 => 0

/-- Relaxation $2 \times 2$ block $\overline{\mathbf{e}}$ matching
$\overline{\mathbf{B}}\mathbf{U} = -\mathbf{B}\mathbf{w}$ in `\eqref{eq:hyp_cons_sys2}`. -/
def svSSCeBar (k l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 | 1, 1 => -k | 0, 1 => l | 1, 0 => -l

/-- In the subcritical regime $0 < g, 0 < H^*, 0 < w^* < \sqrt{g H^*}, 0 < k$, the 2D
Saint-Venant system at $v^* = 0$ satisfies `IsSSCHyperbolic` with $\mathbf{X}_1 = (1)$,
$\mathbf{X}_2 = \mathbf{I}_2$, and $\alpha = (-1, 0)$. -/
theorem sv_isSSCHyperbolic {wStar g HStar k : ℝ}
    (hg : 0 < g) (hH : 0 < HStar) (hw : 0 < wStar) (_hsub : wStar < Real.sqrt (g * HStar))
    (hk : 0 < k) (l : ℝ) :
    IsSSCHyperbolic (svSSCaBar wStar) (svSSCbBar g HStar) (svSSCcBar g HStar)
      (svSSCdBar wStar) (svSSCeBar k l) := by
  have _hgH : 0 < g * HStar := mul_pos hg hH
  refine isSSCHyperbolic_of_neg_eigenvalues
    (X₁ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (X₂ := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (α := ![-(1 : ℝ), 0]) Matrix.PosDef.one Matrix.PosDef.one ?_ ?_ ?_
  · intro idx
    ext (i | i) (j | j) <;> fin_cases idx <;> fin_cases i <;> fin_cases j <;>
      simp [svSSCaBar, svSSCbBar, svSSCcBar, svSSCdBar]
  · have he : -(1 * svSSCeBar k l + (svSSCeBar k l)ᵀ * 1) = Matrix.diagonal ![2 * k, 2 * k] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [svSSCeBar] <;> ring
    rw [he]; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp [hk]
  · intro μ hroot
    have hM : (∑ x : Fin 2, (![-(1 : ℝ), 0] x) • svSSCaBar wStar x) =
        Matrix.diagonal (fun _ : Fin 1 ↦ -wStar) := by
      ext i j; fin_cases i; fin_cases j; simp [Fin.sum_univ_two, svSSCaBar]
    have hroot' : (Matrix.diagonal (fun _ : Fin 1 ↦ -wStar)).charpoly.IsRoot μ := hM ▸ hroot
    rw [Matrix.charpoly_diagonal, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hroot'
    linarith

private lemma finSumFinEquiv_symm_three :
    (finSumFinEquiv.symm (0 : Fin 3) : Fin 1 ⊕ Fin 2) = Sum.inl 0 ∧
      (finSumFinEquiv.symm (1 : Fin 3) : Fin 1 ⊕ Fin 2) = Sum.inr 0 ∧
      (finSumFinEquiv.symm (2 : Fin 3) : Fin 1 ⊕ Fin 2) = Sum.inr 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply finSumFinEquiv.injective <;> rw [Equiv.apply_symm_apply] <;> rfl

/-- Reindexing the first SSC block Jacobian along `finSumFinEquiv` recovers $\mathbf{A}^{(1)}$. -/
theorem svSSCA1_reindex (wStar g HStar : ℝ) :
    (Matrix.fromBlocks (svSSCaBar wStar 0) (svSSCbBar g HStar 0)
        (svSSCcBar g HStar 0) (svSSCdBar wStar 0)).reindex finSumFinEquiv finSumFinEquiv =
      svA1 wStar g HStar := by
  obtain ⟨h0, h1, h2⟩ := finSumFinEquiv_symm_three
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, h2,
      svSSCaBar, svSSCbBar, svSSCcBar, svSSCdBar]

/-- Reindexing the second SSC block Jacobian along `finSumFinEquiv` recovers $\mathbf{A}^{(2)}$. -/
theorem svSSCA2_reindex (wStar g HStar : ℝ) :
    (Matrix.fromBlocks (svSSCaBar wStar 1) (svSSCbBar g HStar 1)
        (svSSCcBar g HStar 1) (svSSCdBar wStar 1)).reindex finSumFinEquiv finSumFinEquiv =
      svA2 g HStar := by
  obtain ⟨h0, h1, h2⟩ := finSumFinEquiv_symm_three
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, h2,
      svSSCaBar, svSSCbBar, svSSCcBar, svSSCdBar]

/-- Reindexing the SSC relaxation block along `finSumFinEquiv` recovers $-\mathbf{B}$. -/
theorem svSSCB_reindex (k l : ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (svSSCeBar k l)).reindex
        finSumFinEquiv finSumFinEquiv = -svB k l := by
  obtain ⟨h0, h1, h2⟩ := finSumFinEquiv_symm_three
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, h2, svSSCeBar]

/-- Reindexing `sscTransformedB 1 1 (svSSCeBar k l)` recovers $\mathbf{B}$. -/
theorem svSSCTransformedB_reindex (k l : ℝ) :
    (sscTransformedB (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (svSSCeBar k l)).reindex finSumFinEquiv finSumFinEquiv = svB k l := by
  obtain ⟨h0, h1, h2⟩ := finSumFinEquiv_symm_three
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h2pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hinv2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).posDefInvSqrt = 1 :=
    ((h2pd.eq_posDefInvSqrt_iff h2pd.posSemidef).mpr (by simp)).symm
  have hcov2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).covSqrt = 1 :=
    ((h2pd.posSemidef.eq_covSqrt_iff h2pd.posSemidef).mpr (by simp)).symm
  rw [sscTransformedB_eq_fromBlocks h1pd h2pd, hcov2, hinv2, Matrix.one_mul, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, h2, svSSCeBar]

end MatricesAndSSC

section DiagneLyapunov

/-- Weight matrix $\mathcal{L} = \mathrm{diag}(1, H^*/g, H^*/g)$ (`\eqref{eq:lyapunov_dia}`). -/
noncomputable def svDiaMatrix (g HStar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, HStar / g, HStar / g]

theorem svDiaMatrix_def (g HStar : ℝ) :
    svDiaMatrix g HStar = Matrix.diagonal ![1, HStar / g, HStar / g] := by rw [svDiaMatrix]

@[simp] theorem svDiaMatrix_apply (g HStar : ℝ) (i j : Fin 3) :
    svDiaMatrix g HStar i j = Matrix.diagonal (![1, HStar / g, HStar / g] : Fin 3 → ℝ) i j := by
  rw [svDiaMatrix_def]

/-- Diagne–Bastin–Coron homogeneous Lyapunov functional `\eqref{eq:lyapunov_dia}`. -/
noncomputable def svDiaLyapunov (Ω : Set (Fin 2 → ℝ)) (g HStar : ℝ)
    (w : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, w t x ⬝ᵥ (svDiaMatrix g HStar *ᵥ w t x)

theorem svDiaLyapunov_def (Ω : Set (Fin 2 → ℝ)) (g HStar : ℝ)
    (w : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) (t : ℝ) :
    svDiaLyapunov Ω g HStar w t = ∫ x in Ω, w t x ⬝ᵥ (svDiaMatrix g HStar *ᵥ w t x) := by
  rw [svDiaLyapunov]

theorem svDiaMatrix_posDef {g HStar : ℝ} (hg : 0 < g) (hH : 0 < HStar) :
    (svDiaMatrix g HStar).PosDef := by
  rw [svDiaMatrix_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> simp [div_pos hH hg]

theorem svDiaLyapunov_nonneg (Ω : Set (Fin 2 → ℝ)) {g HStar : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ HStar)
    (w : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) (t : ℝ) : 0 ≤ svDiaLyapunov Ω g HStar w t := by
  rw [svDiaLyapunov_def]
  have hpsd : (svDiaMatrix g HStar).PosSemidef := by
    rw [svDiaMatrix_def]; refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp [div_nonneg hH hg]
  refine integral_nonneg fun x ↦ ?_
  have hq := hpsd.dotProduct_mulVec_nonneg (w t x)
  simp only [star_trivial] at hq; exact hq

end DiagneLyapunov

section ScaledLMIAndErratum

/-- General 2D scaled LMI matrix
$\mathbf{A}(\mathbf{m}) = C\,\mathbf{Id} - 2\chi\mathbf{B}^{sym} + m_1\mathbf{A}^{(1)} +
m_2\mathbf{A}^{(2)}$ (line 517; $(1,1)$ and $(2,2)$ entries carry $-2\chi k$, whereas lines
525–526 and 533–534 printed $-4\chi k$ by doubling the $1/2$ cancellation in $\mathbf{B}^{sym}$). -/
noncomputable def svLMIMatrix2D (wStar vStar g HStar k l C χ m₁ m₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * χ) • symmPart (svB k l) +
    m₁ • svA1 wStar g HStar + m₂ • svA2Gen vStar g HStar

theorem svLMIMatrix2D_def (wStar vStar g HStar k l C χ m₁ m₂ : ℝ) :
    svLMIMatrix2D wStar vStar g HStar k l C χ m₁ m₂ =
      C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * χ) • symmPart (svB k l) +
        m₁ • svA1 wStar g HStar + m₂ • svA2Gen vStar g HStar := by rw [svLMIMatrix2D]

@[simp] theorem svLMIMatrix2D_apply (wStar vStar g HStar k l C χ m₁ m₂ : ℝ) (i j : Fin 3) :
    svLMIMatrix2D wStar vStar g HStar k l C χ m₁ m₂ i j = match i, j with
      | 0, 0 => C + m₁ * wStar + m₂ * vStar
      | 0, 1 | 1, 0 => m₁ * Real.sqrt (g * HStar) | 0, 2 | 2, 0 => m₂ * Real.sqrt (g * HStar)
      | 1, 1 | 2, 2 => C - 2 * χ * k + m₁ * wStar + m₂ * vStar | _, _ => 0 := by
  rw [svLMIMatrix2D_def, svBSymmPart_eq]; fin_cases i <;> fin_cases j <;> simp

/-- Scaled 1D LMI matrix $\mathbf{A}(m) = C\,\mathbf{Id} - 2\chi\mathbf{B}^{sym} +
m\mathbf{A}^{(1)}$ at $v^* = 0$ with $m_1 = m, m_2 = 0$. -/
noncomputable def svLMIMatrix (wStar g HStar k C χ m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * χ) • symmPart (svB k 0) + m • svA1 wStar g HStar

theorem svLMIMatrix_def (wStar g HStar k C χ m : ℝ) :
    svLMIMatrix wStar g HStar k C χ m =
      C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * χ) • symmPart (svB k 0) +
        m • svA1 wStar g HStar := by rw [svLMIMatrix]

@[simp] theorem svLMIMatrix_apply (wStar g HStar k C χ m : ℝ) (i j : Fin 3) :
    svLMIMatrix wStar g HStar k C χ m i j = match i, j with
      | 0, 0 => C + m * wStar | 0, 1 | 1, 0 => m * Real.sqrt (g * HStar)
      | 1, 1 | 2, 2 => C - 2 * χ * k + m * wStar | _, _ => 0 := by
  rw [svLMIMatrix_def, svBSymmPart_eq]; fin_cases i <;> fin_cases j <;> simp

theorem svLMIMatrix2D_vStar_zero_m2_zero (wStar g HStar k l C χ m : ℝ) :
    svLMIMatrix2D wStar 0 g HStar k l C χ m 0 = svLMIMatrix wStar g HStar k C χ m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma neg_svLMIMatrix_quadForm (wStar g HStar k C χ m : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ ((-(svLMIMatrix wStar g HStar k C χ m)) *ᵥ x) =
      -(C + m * wStar) * (x 0) ^ 2 - 2 * (m * Real.sqrt (g * HStar)) * (x 0 * x 1) +
        -(C - 2 * χ * k + m * wStar) * (x 1) ^ 2 +
        -(C - 2 * χ * k + m * wStar) * (x 2) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec]; ring

/-- Negative semidefiniteness of $\mathbf{A}(m)$ holds whenever $C + m w^* < 0$, $\chi k > 0$,
and $(C + m w^*)(C - 2\chi k + m w^*) - m^2 g H^* \ge 0$. -/
theorem svLMIMatrix_negSemidef_of_minor {wStar g HStar k C χ m : ℝ}
    (hg : 0 ≤ g) (hH : 0 ≤ HStar) (hk : 0 < k) (hχ : 0 < χ)
    (h1 : C + m * wStar < 0)
    (hminor : m ^ 2 * (g * HStar) ≤ (C + m * wStar) * (C - 2 * χ * k + m * wStar)) :
    (-(svLMIMatrix wStar g HStar k C χ m)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
  simp only [star_trivial]; rw [neg_svLMIMatrix_quadForm]
  let a : ℝ := -(C + m * wStar)
  let b : ℝ := -(C - 2 * χ * k + m * wStar)
  let c : ℝ := m * Real.sqrt (g * HStar)
  have ha : 0 < a := by simp [a]; linarith
  have hb : 0 < b := by simp [b]; linarith [show 0 < 2 * χ * k by positivity]
  have hdet : c ^ 2 ≤ a * b := by
    rw [show c ^ 2 = m ^ 2 * (g * HStar) by simp [c, mul_pow, Real.sq_sqrt (mul_nonneg hg hH)]]
    simp only [a, b]; linarith
  have h22 : 0 ≤ a * (x 0) ^ 2 - 2 * c * (x 0 * x 1) + b * (x 1) ^ 2 := by
    have hmul : a * (a * (x 0) ^ 2 - 2 * c * (x 0 * x 1) + b * (x 1) ^ 2) =
        (a * x 0 - c * x 1) ^ 2 + (a * b - c ^ 2) * (x 1) ^ 2 := by ring
    nlinarith [add_nonneg (sq_nonneg (a * x 0 - c * x 1))
      (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (x 1)))]
  exact add_nonneg h22 (mul_nonneg (le_of_lt hb) (sq_nonneg _))

/-- Sharp necessary and sufficient characterization of $\mathbf{A}(m) \le 0$ for $\chi, k > 0$. -/
theorem svLMIMatrix_negSemidef_iff {wStar g HStar k C χ m : ℝ}
    (hg : 0 ≤ g) (hH : 0 ≤ HStar) (hk : 0 < k) (hχ : 0 < χ) :
    (-(svLMIMatrix wStar g HStar k C χ m)).PosSemidef ↔
      C + m * wStar ≤ 0 ∧
        m ^ 2 * (g * HStar) ≤ (C + m * wStar) * (C - 2 * χ * k + m * wStar) := by
  have hsq_c : (m * Real.sqrt (g * HStar)) ^ 2 = m ^ 2 * (g * HStar) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hg hH)]
  constructor
  · intro hpsd
    have hq0 := hpsd.dotProduct_mulVec_nonneg ![1, 0, 0]
    simp only [star_trivial, neg_svLMIMatrix_quadForm] at hq0
    have hv0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 ∧
        (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 ∧ (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := ⟨rfl, rfl, rfl⟩
    rw [hv0.1, hv0.2.1, hv0.2.2] at hq0
    have ha_nn : 0 ≤ -(C + m * wStar) := by linarith
    refine ⟨by linarith, ?_⟩
    let a : ℝ := -(C + m * wStar)
    let b : ℝ := -(C - 2 * χ * k + m * wStar)
    let c : ℝ := m * Real.sqrt (g * HStar)
    have hcab : c ^ 2 ≤ a * b := by
      rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
      · have hq1 := hpsd.dotProduct_mulVec_nonneg ![c, a, 0]
        simp only [star_trivial, neg_svLMIMatrix_quadForm] at hq1
        have hv1 : (![c, a, 0] : Fin 3 → ℝ) 0 = c ∧
            (![c, a, 0] : Fin 3 → ℝ) 1 = a ∧ (![c, a, 0] : Fin 3 → ℝ) 2 = 0 := ⟨rfl, rfl, rfl⟩
        rw [hv1.1, hv1.2.1, hv1.2.2] at hq1
        have hfact : a * (a * b - c ^ 2) =
            -(C + m * wStar) * c ^ 2 - 2 * (m * Real.sqrt (g * HStar)) * (c * a) +
              -(C - 2 * χ * k + m * wStar) * a ^ 2 +
              -(C - 2 * χ * k + m * wStar) * (0 : ℝ) ^ 2 := by simp only [a, b, c]; ring
        nlinarith [show 0 ≤ a * (a * b - c ^ 2) by linarith]
      · have ha0 : C + m * wStar = 0 := by linarith
        have hq2 := hpsd.dotProduct_mulVec_nonneg ![(b + 1) * c, 2 * c ^ 2, 0]
        simp only [star_trivial, neg_svLMIMatrix_quadForm] at hq2
        have hv2 : (![(b + 1) * c, 2 * c ^ 2, 0] : Fin 3 → ℝ) 0 = (b + 1) * c ∧
            (![(b + 1) * c, 2 * c ^ 2, 0] : Fin 3 → ℝ) 1 = 2 * c ^ 2 ∧
            (![(b + 1) * c, 2 * c ^ 2, 0] : Fin 3 → ℝ) 2 = 0 := ⟨rfl, rfl, rfl⟩
        rw [hv2.1, hv2.2.1, hv2.2.2] at hq2
        have hfact : -(4 * c ^ 4) =
            -(C + m * wStar) * ((b + 1) * c) ^ 2 -
              2 * (m * Real.sqrt (g * HStar)) * (((b + 1) * c) * (2 * c ^ 2)) +
              -(C - 2 * χ * k + m * wStar) * (2 * c ^ 2) ^ 2 +
              -(C - 2 * χ * k + m * wStar) * (0 : ℝ) ^ 2 := by simp only [b, c]; rw [ha0]; ring
        have hc0 : c = 0 := sq_eq_zero_iff.mp (le_antisymm
          (by nlinarith [sq_nonneg (c ^ 2), show (c ^ 2) ^ 2 = c ^ 4 by ring,
            show c ^ 4 ≤ 0 by linarith]) (sq_nonneg c))
        have ha0' : a = 0 := by dsimp [a]; linarith
        rw [hc0, ha0']; norm_num
    rw [← hsq_c, show (C + m * wStar) * (C - 2 * χ * k + m * wStar) = a * b by
      simp only [a, b]; ring]
    exact hcab
  · rintro ⟨ha_le, hminor⟩
    rcases lt_or_eq_of_le ha_le with h1 | h0
    · exact svLMIMatrix_negSemidef_of_minor hg hH hk hχ h1 hminor
    · have hminor' : m ^ 2 * (g * HStar) ≤ 0 := by
        calc m ^ 2 * (g * HStar) ≤ (C + m * wStar) * (C - 2 * χ * k + m * wStar) := hminor
          _ = 0 := by rw [h0, zero_mul]
      have hc0 : m * Real.sqrt (g * HStar) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
      simp only [star_trivial, neg_svLMIMatrix_quadForm]
      rw [h0, hc0, show -(C - 2 * χ * k + m * wStar) = 2 * χ * k by linarith]
      nlinarith [show 0 < 2 * χ * k by positivity, sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Under condition (i) $C + m w^* < 0$, $\mathbf{A}(m) \le 0$ is equivalent to
$\chi \ge \frac{(C + m w^*)^2 - m^2 g H^*}{2 k (C + m w^*)}$ (line 549, repaired denominator). -/
theorem svLMIMatrix_negSemidef_iff_chi_ge {wStar g HStar k C χ m : ℝ}
    (hg : 0 ≤ g) (hH : 0 ≤ HStar) (hk : 0 < k) (hχ : 0 < χ) (h1 : C + m * wStar < 0) :
    (-(svLMIMatrix wStar g HStar k C χ m)).PosSemidef ↔
      ((C + m * wStar) ^ 2 - m ^ 2 * (g * HStar)) / (2 * k * (C + m * wStar)) ≤ χ := by
  rw [svLMIMatrix_negSemidef_iff hg hH hk hχ,
    div_le_iff_of_neg (mul_neg_of_pos_of_neg (by positivity) h1)]
  exact ⟨fun ⟨_, hminor⟩ ↦ by linarith, fun hle ↦ ⟨le_of_lt h1, by linarith⟩⟩

/-- **Erratum counterexample (Section 5.1, lines 552–558, `\eqref{constr_decay_rate}`):**
At $(w^*, g, H^*, k, L, C) = (1, 1, 4, 1, 1, 1/2)$, all standing assumptions and the printed
bound $C \le w^* + 4Lk - \sqrt{16L^2k^2 + gH^*}$ hold, yet for $m = -1, \chi = 2L$ the matrix
$\mathbf{A}(-1)$ is not negative semidefinite (witnessed by $(-4, 1, 0)^T$). -/
theorem erratum_sv_decay_rate_counterexample :
    let wStar : ℝ := 1; let g : ℝ := 1; let HStar : ℝ := 4
    let k : ℝ := 1; let L : ℝ := 1; let C : ℝ := 1 / 2
    0 < g ∧ 0 < HStar ∧ 0 < wStar ∧ wStar < Real.sqrt (g * HStar) ∧
    0 < k ∧ 0 < L ∧ 0 < C ∧
    C ≤ wStar + 4 * L * k - Real.sqrt (16 * L ^ 2 * k ^ 2 + g * HStar) ∧
    ¬ (-(svLMIMatrix wStar g HStar k C (2 * L) (-1))).PosSemidef := by
  dsimp only
  have hsqrt4 : Real.sqrt (1 * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt20 : Real.sqrt (16 * 1 ^ 2 * 1 ^ 2 + 1 * 4) ≤ 9 / 2 := by
    rw [show (16 : ℝ) * 1 ^ 2 * 1 ^ 2 + 1 * 4 = 20 by norm_num,
      show (9 / 2 : ℝ) = Real.sqrt ((9 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
    by norm_num, by linarith, fun hpsd ↦ ?_⟩
  have hq := hpsd.dotProduct_mulVec_nonneg ![-4, 1, 0]
  simp only [star_trivial, neg_svLMIMatrix_quadForm, hsqrt4] at hq
  have hv : (![-4, 1, 0] : Fin 3 → ℝ) 0 = -4 ∧
      (![-4, 1, 0] : Fin 3 → ℝ) 1 = 1 ∧ (![-4, 1, 0] : Fin 3 → ℝ) 2 = 0 := ⟨rfl, rfl, rfl⟩
  rw [hv.1, hv.2.1, hv.2.2] at hq; norm_num at hq

/-- Repaired strict inequality chain for `\eqref{constr_decay_rate}` at $m = -1, \chi = 2L$. -/
theorem sv_decay_rate_chain {wStar g HStar k L : ℝ}
    (hg : 0 < g) (hH : 0 < HStar) (hk : 0 < k) (hL : 0 < L) :
    wStar + 4 * L * k > wStar ∧
      wStar > wStar + 2 * L * k - Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar) := by
  have hroot_gt : 2 * L * k < Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar) := by
    rw [show 2 * L * k = Real.sqrt ((2 * L * k) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hg hH])
  exact ⟨by linarith [show 0 < 4 * L * k by positivity], by linarith⟩

/-- **Sharp repair of `\eqref{constr_decay_rate}`:**
At $m = -1$ and $\chi = 2L$, $\mathbf{A}(-1) \le 0$ holds whenever
$C \le w^* + 2Lk - \sqrt{4L^2k^2 + gH^*}$. -/
theorem svLMIMatrix_chi_two_L_negSemidef {wStar g HStar k L C : ℝ}
    (hg : 0 < g) (hH : 0 < HStar) (hk : 0 < k) (hL : 0 < L)
    (hC_le : C ≤ wStar + 2 * L * k - Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar)) :
    (-(svLMIMatrix wStar g HStar k C (2 * L) (-1))).PosSemidef := by
  have h1 : C + (-1) * wStar < 0 := by
    linarith [(sv_decay_rate_chain (wStar := wStar) hg hH hk hL).2]
  have hsq_le : 4 * L ^ 2 * k ^ 2 + g * HStar ≤ (2 * L * k - (C - wStar)) ^ 2 := by
    calc 4 * L ^ 2 * k ^ 2 + g * HStar
        = (Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
      _ ≤ (2 * L * k - (C - wStar)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  refine svLMIMatrix_negSemidef_of_minor (le_of_lt hg) (le_of_lt hH) hk (by positivity) h1 ?_
  nlinarith

/-- Positivity of the repaired upper bound $w^* + 2Lk - \sqrt{4L^2k^2 + gH^*}$ when
$gH^* - (w^*)^2 < 4Lkw^*$. -/
theorem sv_decay_rate_pos_of_large_L {wStar g HStar k L : ℝ}
    (hg : 0 ≤ g) (hH : 0 ≤ HStar) (hw : 0 < wStar) (hk : 0 < k) (hL : 0 < L)
    (hL_large : g * HStar - wStar ^ 2 < 4 * L * k * wStar) :
    0 < wStar + 2 * L * k - Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar) := by
  have hlt : Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar) < wStar + 2 * L * k := by
    rw [← Real.sqrt_sq (show 0 ≤ wStar + 2 * L * k by positivity)]
    exact Real.sqrt_lt_sqrt (add_nonneg (by positivity) (mul_nonneg hg hH)) (by nlinarith)
  linarith

/-- Connection to `IsModifiedLMIFeasible` (lines 513–518) with unscaled decay rate
$\tilde{C} = C / (2L)$ and potential gradient $\tilde{\mathbf{m}} = (-1/(2L), 0)$. -/
theorem sv_modifiedLMI_feasible {wStar g HStar k l L C : ℝ}
    (hg : 0 < g) (hH : 0 < HStar) (hk : 0 < k) (hL : 0 < L) (hC_pos : 0 < C)
    (hC_le : C ≤ wStar + 2 * L * k - Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar))
    (Ω : Set (Fin 2 → ℝ)) :
    IsModifiedLMIFeasible
      (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar])
      (fun _ ↦ lmiRemainder (fun _ : Fin 2 ↦ 0) (svB k l))
      (fun _ ↦ ![-1 / (2 * L), 0]) Ω (C / (2 * L)) := by
  have h2L : 0 < 2 * L := by positivity
  have h2L_ne : 2 * L ≠ 0 := ne_of_gt h2L
  rw [isModifiedLMIFeasible_def]; refine ⟨div_pos hC_pos h2L, fun x _ ↦ ?_⟩
  have hmat :
      -((C / (2 * L)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          lmiRemainder (fun _ : Fin 2 ↦ 0) (svB k l) +
          ∑ j : Fin 2, (![-1 / (2 * L), 0] j) • (![svA1 wStar g HStar, svA2 g HStar] j)) =
        (1 / (2 * L)) • (-(svLMIMatrix wStar g HStar k C (2 * L) (-1))) := by
    rw [lmiRemainder_zero_dA]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> field_simp [h2L_ne] <;> ring
  rw [hmat]
  exact (svLMIMatrix_chi_two_L_negSemidef hg hH hk hL hC_le).smul (by positivity)

/-- Specialization to $m = -1$ and $\chi = 4L$ ($2\chi = 8L$). -/
theorem svLMIMatrix_spec_negSemidef {wStar g HStar k L C : ℝ}
    (hg : 0 < g) (hH : 0 < HStar) (hk : 0 < k) (hL : 0 < L)
    (hC_le : C ≤ wStar + 4 * L * k - Real.sqrt (16 * L ^ 2 * k ^ 2 + g * HStar)) :
    (-(svLMIMatrix wStar g HStar k C (4 * L) (-1))).PosSemidef := by
  have hbound : C ≤ wStar + 2 * (2 * L) * k -
      Real.sqrt (4 * (2 * L) ^ 2 * k ^ 2 + g * HStar) := by
    rw [show 2 * (2 * L) * k = 4 * L * k by ring,
      show 4 * (2 * L) ^ 2 * k ^ 2 + g * HStar = 16 * L ^ 2 * k ^ 2 + g * HStar by ring]
    exact hC_le
  have h := svLMIMatrix_chi_two_L_negSemidef (L := 2 * L) hg hH hk (by positivity) hbound
  rwa [show 2 * (2 * L) = 4 * L by ring] at h

end ScaledLMIAndErratum

section Eigenstructure

/-- Boundary pencil matrix $\mathbf{A}^*(\nu) = \nu_1 \mathbf{A}^{(1)} + \nu_2 \mathbf{A}^{(2)}$
(`\eqref{sv_sys_mat}`). -/
noncomputable def svPencil (wStar g HStar ν₁ ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ν₁ • svA1 wStar g HStar + ν₂ • svA2 g HStar

theorem svPencil_def (wStar g HStar ν₁ ν₂ : ℝ) :
    svPencil wStar g HStar ν₁ ν₂ = ν₁ • svA1 wStar g HStar + ν₂ • svA2 g HStar := by rw [svPencil]

@[simp]
theorem svPencil_apply (wStar g HStar ν₁ ν₂ : ℝ) (i j : Fin 3) :
    svPencil wStar g HStar ν₁ ν₂ i j =
      ν₁ * svA1 wStar g HStar i j + ν₂ * svA2 g HStar i j := by rw [svPencil_def]; simp

theorem svPencil_eq_boundaryPencil (wStar g HStar ν₁ ν₂ : ℝ) :
    svPencil wStar g HStar ν₁ ν₂ =
      boundaryPencil ![svA1 wStar g HStar, svA2 g HStar] ![ν₁, ν₂] := by
  rw [svPencil_def, boundaryPencil_def, Fin.sum_univ_two]; rfl

theorem svPencil_isSymm (wStar g HStar ν₁ ν₂ : ℝ) :
    (svPencil wStar g HStar ν₁ ν₂).IsSymm := by
  rw [svPencil_eq_boundaryPencil]; refine isSymm_boundaryPencil (fun k ↦ ?_) _
  fin_cases k; exacts [svA1_isSymm wStar g HStar, svA2_isSymm g HStar]

/-- Eigenvalues $\lambda_1(\nu), \lambda_2(\nu), \lambda_3(\nu)$ of $\mathbf{A}^*(\nu)$
(`\eqref{eigvals_sv_sys}`). -/
noncomputable def svEigenvalues (wStar g HStar ν₁ : ℝ) : Fin 3 → ℝ
  | 0 => ν₁ * wStar - Real.sqrt (g * HStar)
  | 1 => ν₁ * wStar
  | 2 => ν₁ * wStar + Real.sqrt (g * HStar)

@[simp] theorem svEigenvalues_zero (wStar g HStar ν₁ : ℝ) :
    svEigenvalues wStar g HStar ν₁ 0 = ν₁ * wStar - Real.sqrt (g * HStar) := by rw [svEigenvalues]

@[simp] theorem svEigenvalues_one (wStar g HStar ν₁ : ℝ) :
    svEigenvalues wStar g HStar ν₁ 1 = ν₁ * wStar := by rw [svEigenvalues]

@[simp] theorem svEigenvalues_two (wStar g HStar ν₁ : ℝ) :
    svEigenvalues wStar g HStar ν₁ 2 = ν₁ * wStar + Real.sqrt (g * HStar) := by rw [svEigenvalues]

theorem svEigenvalues_strictMono {wStar g HStar : ℝ} (hg : 0 < g) (hH : 0 < HStar) (ν₁ : ℝ) :
    svEigenvalues wStar g HStar ν₁ 0 < svEigenvalues wStar g HStar ν₁ 1 ∧
      svEigenvalues wStar g HStar ν₁ 1 < svEigenvalues wStar g HStar ν₁ 2 := by
  have hs : 0 < Real.sqrt (g * HStar) := Real.sqrt_pos.mpr (mul_pos hg hH)
  simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two]
  exact ⟨by linarith, by linarith⟩

/-- Right eigenvectors $\mathbf{R}_1(\nu), \mathbf{R}_2(\nu), \mathbf{R}_3(\nu)$
(`\eqref{eigvecs_sv_sys}`). -/
noncomputable def svRightEigenvector (ν₁ ν₂ : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => (Real.sqrt 2)⁻¹ • ![1, -ν₁, -ν₂]
  | 1 => ![0, -ν₂, ν₁]
  | 2 => (Real.sqrt 2)⁻¹ • ![1, ν₁, ν₂]

@[simp] theorem svRightEigenvector_zero (ν₁ ν₂ : ℝ) :
    svRightEigenvector ν₁ ν₂ 0 = (Real.sqrt 2)⁻¹ • ![1, -ν₁, -ν₂] := by rw [svRightEigenvector]
@[simp] theorem svRightEigenvector_one (ν₁ ν₂ : ℝ) :
    svRightEigenvector ν₁ ν₂ 1 = ![0, -ν₂, ν₁] := by rw [svRightEigenvector]
@[simp] theorem svRightEigenvector_two (ν₁ ν₂ : ℝ) :
    svRightEigenvector ν₁ ν₂ 2 = (Real.sqrt 2)⁻¹ • ![1, ν₁, ν₂] := by rw [svRightEigenvector]

/-- Orthogonal eigenvector matrix $\mathbf{T}(\nu)$ diagonalizing $\mathbf{A}^*(\nu)$. -/
noncomputable def svEigenvectorMatrix (ν₁ ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((Real.sqrt 2)⁻¹) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 | 0, 2 => 1 | 0, 1 => 0
    | 1, 0 => -ν₁ | 1, 1 => -(Real.sqrt 2 * ν₂) | 1, 2 => ν₁
    | 2, 0 => -ν₂ | 2, 1 => Real.sqrt 2 * ν₁ | 2, 2 => ν₂

theorem svEigenvectorMatrix_def (ν₁ ν₂ : ℝ) :
    svEigenvectorMatrix ν₁ ν₂ =
      ((Real.sqrt 2)⁻¹) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 | 0, 2 => 1 | 0, 1 => 0
        | 1, 0 => -ν₁ | 1, 1 => -(Real.sqrt 2 * ν₂) | 1, 2 => ν₁
        | 2, 0 => -ν₂ | 2, 1 => Real.sqrt 2 * ν₁ | 2, 2 => ν₂ := by
  rw [svEigenvectorMatrix.eq_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem svEigenvectorMatrix_apply (ν₁ ν₂ : ℝ) (i j : Fin 3) :
    svEigenvectorMatrix ν₁ ν₂ i j =
      ((Real.sqrt 2)⁻¹) * match (i : Fin 3), (j : Fin 3) with
        | 0, 0 | 0, 2 => 1 | 0, 1 => 0
        | 1, 0 => -ν₁ | 1, 1 => -(Real.sqrt 2 * ν₂) | 1, 2 => ν₁
        | 2, 0 => -ν₂ | 2, 1 => Real.sqrt 2 * ν₁ | 2, 2 => ν₂ := by
  rw [svEigenvectorMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- The columns of $\mathbf{T}(\nu)$ are the right eigenvectors $\mathbf{R}_i(\nu)$. -/
theorem svEigenvectorMatrix_col (ν₁ ν₂ : ℝ) (i : Fin 3) :
    (fun j ↦ svEigenvectorMatrix ν₁ ν₂ j i) = svRightEigenvector ν₁ ν₂ i := by
  ext j; fin_cases i <;> fin_cases j <;> simp

/-- Orthogonality $\mathbf{T}(\nu)^T \mathbf{T}(\nu) = \mathbf{Id}$ for unit $(\nu_1, \nu_2)$. -/
theorem svEigenvectorMatrix_transpose_mul {ν₁ ν₂ : ℝ} (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    (svEigenvectorMatrix ν₁ ν₂)ᵀ * svEigenvectorMatrix ν₁ ν₂ = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, hs2]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hinv2, hs2, hunit]

/-- Orthogonality $\mathbf{T}(\nu) \mathbf{T}(\nu)^T = \mathbf{Id}$ for unit $(\nu_1, \nu_2)$. -/
theorem svEigenvectorMatrix_mul_transpose {ν₁ ν₂ : ℝ} (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    svEigenvectorMatrix ν₁ ν₂ * (svEigenvectorMatrix ν₁ ν₂)ᵀ = 1 :=
  mul_eq_one_comm.mp (svEigenvectorMatrix_transpose_mul hunit)

/-- Diagonalization $\mathbf{T}(\nu)^T \mathbf{A}^*(\nu) \mathbf{T}(\nu) =
\mathrm{diag}(\lambda_1(\nu), \lambda_2(\nu), \lambda_3(\nu))$ for unit normals. -/
theorem svEigenvectorMatrix_diagonalizes {wStar g HStar ν₁ ν₂ : ℝ}
    (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    (svEigenvectorMatrix ν₁ ν₂)ᵀ * svPencil wStar g HStar ν₁ ν₂ * svEigenvectorMatrix ν₁ ν₂ =
      Matrix.diagonal (svEigenvalues wStar g HStar ν₁) := by
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ring_nf; rw [hinv2]
    linear_combination ((1 / 2 : ℝ) * (ν₁ * wStar) - Real.sqrt (g * HStar)) * hunit
  · ring
  · ring_nf; rw [hinv2]; linear_combination (-((1 / 2 : ℝ) * (ν₁ * wStar))) * hunit
  · ring
  · linear_combination (ν₁ * wStar) * hunit
  · ring
  · ring_nf; rw [hinv2]; linear_combination (-((1 / 2 : ℝ) * (ν₁ * wStar))) * hunit
  · ring
  · ring_nf; rw [hinv2]
    linear_combination ((1 / 2 : ℝ) * (ν₁ * wStar) + Real.sqrt (g * HStar)) * hunit

private lemma svPencil_mul_eigenvectorMatrix {wStar g HStar ν₁ ν₂ : ℝ}
    (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    svPencil wStar g HStar ν₁ ν₂ * svEigenvectorMatrix ν₁ ν₂ =
      svEigenvectorMatrix ν₁ ν₂ * Matrix.diagonal (svEigenvalues wStar g HStar ν₁) := by
  let T := svEigenvectorMatrix ν₁ ν₂
  calc svPencil wStar g HStar ν₁ ν₂ * T
      = (T * Tᵀ) * (svPencil wStar g HStar ν₁ ν₂ * T) := by
          rw [svEigenvectorMatrix_mul_transpose hunit, Matrix.one_mul]
    _ = T * (Tᵀ * svPencil wStar g HStar ν₁ ν₂ * T) := by simp [Matrix.mul_assoc]
    _ = T * Matrix.diagonal (svEigenvalues wStar g HStar ν₁) := by
          rw [svEigenvectorMatrix_diagonalizes hunit]

/-- Right eigenvector equation $\mathbf{A}^*(\nu)\mathbf{R}_i(\nu) =
\lambda_i(\nu)\mathbf{R}_i(\nu)$ for unit $(\nu_1, \nu_2)$. -/
theorem svPencil_mulVec_rightEigenvector (wStar g HStar : ℝ) {ν₁ ν₂ : ℝ}
    (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) (i : Fin 3) :
    svPencil wStar g HStar ν₁ ν₂ *ᵥ svRightEigenvector ν₁ ν₂ i =
      svEigenvalues wStar g HStar ν₁ i • svRightEigenvector ν₁ ν₂ i := by
  let T := svEigenvectorMatrix ν₁ ν₂
  have hcol : svRightEigenvector ν₁ ν₂ i = T *ᵥ Pi.single i 1 := by
    rw [← svEigenvectorMatrix_col]; ext j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdiag_single : Matrix.diagonal (svEigenvalues wStar g HStar ν₁) *ᵥ Pi.single i 1 =
      svEigenvalues wStar g HStar ν₁ i • Pi.single i 1 := by
    ext j; fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec_diagonal]
  rw [hcol, mulVec_mulVec, svPencil_mul_eigenvectorMatrix hunit, ← mulVec_mulVec,
    hdiag_single, mulVec_smul]

/-- Characteristic polynomial $\chi(\lambda) = (\lambda - \nu_1 w^*)((\lambda - \nu_1 w^*)^2 -
g H^*)$ of $\mathbf{A}^*(\nu)$ for unit $(\nu_1, \nu_2)$. -/
theorem svCharpoly_eq {wStar g HStar ν₁ ν₂ : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ HStar)
    (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    (svPencil wStar g HStar ν₁ ν₂).charpoly =
      (X - C (ν₁ * wStar)) * ((X - C (ν₁ * wStar)) ^ 2 - C (g * HStar)) := by
  have hdetT : (svEigenvectorMatrix ν₁ ν₂).det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congrArg Matrix.det (svEigenvectorMatrix_transpose_mul hunit)
    rwa [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdetT (svPencil_mul_eigenvectorMatrix hunit),
    Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two, map_sub, map_add]
  have hsq : C (Real.sqrt (g * HStar)) ^ 2 = C (g * HStar) := by
    rw [← map_pow, Real.sq_sqrt (mul_nonneg hg hH)]
  calc (X - (C (ν₁ * wStar) - C (Real.sqrt (g * HStar)))) * (X - C (ν₁ * wStar)) *
        (X - (C (ν₁ * wStar) + C (Real.sqrt (g * HStar))))
      = (X - C (ν₁ * wStar)) *
          ((X - C (ν₁ * wStar)) ^ 2 - C (Real.sqrt (g * HStar)) ^ 2) := by ring
    _ = (X - C (ν₁ * wStar)) * ((X - C (ν₁ * wStar)) ^ 2 - C (g * HStar)) := by rw [hsq]

/-- Transformation $\mathbf{v} = \mathbf{T}(\nu)^T \mathbf{w}$ from primitive to characteristic
variables (`\eqref{sv_vec_trafo}`, line 999). -/
noncomputable def svCharToPrim (ν₁ ν₂ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (svEigenvectorMatrix ν₁ ν₂)ᵀ *ᵥ w

theorem svCharToPrim_def (ν₁ ν₂ : ℝ) (w : Fin 3 → ℝ) :
    svCharToPrim ν₁ ν₂ w = (svEigenvectorMatrix ν₁ ν₂)ᵀ *ᵥ w := by rw [svCharToPrim]

/-- Inverse transformation $\mathbf{w} = \mathbf{T}(\nu) \mathbf{v}$ from characteristic to
primitive variables (`\eqref{sv_vec_trafo}`, line 1001). -/
noncomputable def svPrimToChar (ν₁ ν₂ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  svEigenvectorMatrix ν₁ ν₂ *ᵥ v

theorem svPrimToChar_def (ν₁ ν₂ : ℝ) (v : Fin 3 → ℝ) :
    svPrimToChar ν₁ ν₂ v = svEigenvectorMatrix ν₁ ν₂ *ᵥ v := by rw [svPrimToChar]

theorem svCharToPrim_apply (ν₁ ν₂ : ℝ) (w : Fin 3 → ℝ) :
    svCharToPrim ν₁ ν₂ w =
      ![(Real.sqrt 2)⁻¹ * (w 0 - (ν₁ * w 1 + ν₂ * w 2)),
        -(ν₂ * w 1 - ν₁ * w 2),
        (Real.sqrt 2)⁻¹ * (w 0 + ν₁ * w 1 + ν₂ * w 2)] := by
  ext i; fin_cases i <;>
    simp [svCharToPrim_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem svPrimToChar_apply (ν₁ ν₂ : ℝ) (v : Fin 3 → ℝ) :
    svPrimToChar ν₁ ν₂ v =
      ![(Real.sqrt 2)⁻¹ * (v 0 + v 2),
        (Real.sqrt 2)⁻¹ * (-ν₁ * (v 0 - v 2) - Real.sqrt 2 * ν₂ * v 1),
        (Real.sqrt 2)⁻¹ * (-ν₂ * (v 0 - v 2) + Real.sqrt 2 * ν₁ * v 1)] := by
  have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  ext i; fin_cases i <;>
    simp [svPrimToChar_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination (ν₂ * v 1) * hs2
  · linear_combination -(ν₁ * v 1) * hs2

theorem svPrimToChar_charToPrim {ν₁ ν₂ : ℝ} (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) (w : Fin 3 → ℝ) :
    svPrimToChar ν₁ ν₂ (svCharToPrim ν₁ ν₂ w) = w := by
  simp only [svPrimToChar_def, svCharToPrim_def, mulVec_mulVec,
    svEigenvectorMatrix_mul_transpose hunit, one_mulVec]

theorem svCharToPrim_primToChar {ν₁ ν₂ : ℝ} (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) (v : Fin 3 → ℝ) :
    svCharToPrim ν₁ ν₂ (svPrimToChar ν₁ ν₂ v) = v := by
  simp only [svCharToPrim_def, svPrimToChar_def, mulVec_mulVec,
    svEigenvectorMatrix_transpose_mul hunit, one_mulVec]

/-- Boundary quadratic form identity in characteristic variables (lines 569–572):
$\mathbf{w}^T \mathbf{A}^*(\nu) \mathbf{w} = \sum_{i=1}^3 \lambda_i(\nu) v_i^2$. -/
theorem svPencil_quadForm_char {wStar g HStar ν₁ ν₂ : ℝ}
    (hunit : ν₁ ^ 2 + ν₂ ^ 2 = 1) (w : Fin 3 → ℝ) :
    w ⬝ᵥ (svPencil wStar g HStar ν₁ ν₂ *ᵥ w) =
      ∑ i : Fin 3, svEigenvalues wStar g HStar ν₁ i * (svCharToPrim ν₁ ν₂ w i) ^ 2 := by
  let T := svEigenvectorMatrix ν₁ ν₂
  let H := svPencil wStar g HStar ν₁ ν₂
  let v := svCharToPrim ν₁ ν₂ w
  have hv : v = Tᵀ *ᵥ w := svCharToPrim_def ν₁ ν₂ w
  calc w ⬝ᵥ (H *ᵥ w)
      = ((T * Tᵀ) *ᵥ w) ⬝ᵥ (H *ᵥ ((T * Tᵀ) *ᵥ w)) := by
          rw [svEigenvectorMatrix_mul_transpose hunit]; simp
    _ = (T *ᵥ v) ⬝ᵥ (H *ᵥ (T *ᵥ v)) := by rw [hv, ← mulVec_mulVec]
    _ = (T *ᵥ v) ᵥ* H ⬝ᵥ (T *ᵥ v) := dotProduct_mulVec _ _ _
    _ = (v ᵥ* Tᵀ ᵥ* H) ⬝ᵥ (T *ᵥ v) := by rw [← vecMul_transpose]
    _ = (v ᵥ* (Tᵀ * H)) ⬝ᵥ (T *ᵥ v) := by rw [vecMul_vecMul]
    _ = v ⬝ᵥ ((Tᵀ * H) *ᵥ (T *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ ((Tᵀ * H * T) *ᵥ v) := by rw [mulVec_mulVec]
    _ = v ⬝ᵥ (Matrix.diagonal (svEigenvalues wStar g HStar ν₁) *ᵥ v) := by
          rw [svEigenvectorMatrix_diagonalizes hunit]
    _ = ∑ i : Fin 3, svEigenvalues wStar g HStar ν₁ i * (v i) ^ 2 := by
          simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

end Eigenstructure

end Papers.arxiv_2401_14137
