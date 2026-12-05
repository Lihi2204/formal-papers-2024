module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.RobustControl.H2Norm
public import Papers.arxiv_2403_01333.ActuatorBounds

/-!
# Theorem 2: $\mathcal{H}_2$ Performance and Maximum Actuator Degradation

Formalizes Theorem 2 of Section III (`technical_results.tex`, lines 110–152) of `arXiv:2403.01333v1`
under standard Lean axioms: LMI definitions and Schur-complement equivalences, feasibility and
convexity of the $\ell_p$ degradation objective, non-strict and strict $\mathcal{H}_2$ performance
guarantees (`h2_performance_guarantee`, `h2_strict_performance_guarantee`), the sharp norm-level
repair (`h2_norm_performance_guarantee`), and the $1 \times 1$ counterexample at $\gamma = 1/2$
(`h2_printed_norm_bound_counterexample`) showing that $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma$
guarantees $\|\boldsymbol{G}\|_2^2 \le \gamma$ ($41/136 \le 1/2$) rather than
$\|\boldsymbol{G}\|_2 \le \gamma$ ($1/4 < 41/136$).
-/

public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder ENNReal

section H2Theorem

variable {n_x n_u n_d n_z : Type*}

/-! ### 1. Core $\mathcal{H}_2$ LMI Definitions and Schur-Complement Equivalences -/

/-- The first LMI matrix of Theorem 2 (`technical_results.tex`, lines 116–119 and 141–143). -/
@[expose] noncomputable def h2LyapunovLMIMat
    [Fintype n_x] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) :
    Matrix ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ℝ :=
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let F22 := -fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  fromBlocks (P + Pᵀ) F12 F12ᵀ F22

/-- Definitional expansion of `h2LyapunovLMIMat`. -/
theorem h2LyapunovLMIMat_def
    [Fintype n_x] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) :
    h2LyapunovLMIMat sys Y ω_c V W_d κ_a =
      let P := linearizedLyapunovProd sys Y ω_c V
      let F12 := linearizedInputBlock sys Y
      let F22 := -fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
      fromBlocks (P + Pᵀ) F12 F12ᵀ F22 := rfl

/-- The second LMI matrix of Theorem 2 (`technical_results.tex`, lines 120–124 and 145–149). -/
@[expose] def h2OutputLMIMat [DecidableEq n_u] (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (Q₁ : Matrix n_z n_z ℝ) :
    Matrix (n_z ⊕ (n_x ⊕ n_u)) (n_z ⊕ (n_x ⊕ n_u)) ℝ :=
  fromBlocks Q₁ (closedLoopC sys) (closedLoopC sys)ᵀ (structuredLyapunov Y)

/-- Definitional expansion of `h2OutputLMIMat`. -/
theorem h2OutputLMIMat_def [DecidableEq n_u] (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (Q₁ : Matrix n_z n_z ℝ) :
    h2OutputLMIMat sys Y Q₁ =
      fromBlocks Q₁ (closedLoopC sys) (closedLoopC sys)ᵀ (structuredLyapunov Y) := rfl

/-- The $(n_x \oplus n_u) \times (n_x \oplus n_u)$ Schur complement of `-h2LyapunovLMIMat`. -/
@[expose] noncomputable def h2SchurComplement
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) :
    Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ :=
  (-(linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ)) -
    linearizedInputBlock sys Y * fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
      (linearizedInputBlock sys Y)ᵀ

/-- Definitional expansion of `h2SchurComplement`. -/
theorem h2SchurComplement_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) :
    h2SchurComplement sys Y ω_c V W_d κ_a =
      (-(linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ)) -
        linearizedInputBlock sys Y * fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
          (linearizedInputBlock sys Y)ᵀ := rfl

/-- **Non-Strict Schur Complement Characterization of the Theorem 2 Lyapunov LMI**. -/
theorem posSemidef_neg_h2LyapunovLMIMat_iff_schur
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) {W_d : Matrix n_d n_d ℝ} (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosSemidef ↔
      (h2SchurComplement sys Y ω_c V W_d κ_a).PosSemidef := by
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let D22 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ := fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  have hD22_pos : D22.PosDef := posDef_fromBlocks_inv_sq_diagonal hWd2 hκ
  let _ : Invertible D22 := hD22_pos.isUnit.invertible
  have hneg :
      -h2LyapunovLMIMat sys Y ω_c V W_d κ_a = fromBlocks (-(P + Pᵀ)) (-F12) (-F12)ᴴ D22 := by
    simp [h2LyapunovLMIMat, P, F12, D22, fromBlocks_neg, neg_neg,
      conjTranspose_eq_transpose_of_trivial]
  rw [hneg, hD22_pos.fromBlocks₂₂, inv_fromBlocks_inv_sq_diagonal hWd2 hκ]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, h2SchurComplement, P, F12]

/-- **Strict Schur Complement Characterization of the Theorem 2 Lyapunov LMI**. -/
theorem posDef_neg_h2LyapunovLMIMat_iff_schur
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) {W_d : Matrix n_d n_d ℝ} (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosDef ↔
      (h2SchurComplement sys Y ω_c V W_d κ_a).PosDef := by
  classical
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let D22 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ := fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  have hD22_pos : D22.PosDef := posDef_fromBlocks_inv_sq_diagonal hWd2 hκ
  rw [show h2LyapunovLMIMat sys Y ω_c V W_d κ_a = fromBlocks (P + Pᵀ) F12 F12ᵀ (-D22) from rfl,
    Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (P + Pᵀ) F12 hD22_pos,
    inv_fromBlocks_inv_sq_diagonal hWd2 hκ]
  have hschur : -(P + Pᵀ + F12 * fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ * F12ᵀ) =
      h2SchurComplement sys Y ω_c V W_d κ_a := by
    simp only [h2SchurComplement, P, F12]; abel
  rw [hschur]

private lemma h2SchurComplement_eq
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    let X := structuredLyapunov (n_u := n_u) Y
    let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c (recoverGainMatrix ω_c V))
    let M12 := weightedClosedLoopB sys W_d (actuatorNoiseWeight κ_a)
    h2SchurComplement sys Y ω_c V W_d κ_a = -(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X) := by
  intro X M11 M12
  let W_a := actuatorNoiseWeight κ_a
  have hP : X * M11 + M11ᵀ * X =
      linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ := by
    dsimp only [X, M11]
    rw [auxGainMatrix_recoverGainMatrix hω V, add_comm (X * closedLoopA sys ω_c V),
      closedLoopA_transpose_mul_structuredLyapunov_add sys hY]
  have hW_symm : (fromBlocks W_d 0 0 W_a)ᵀ = fromBlocks W_d 0 0 W_a := by
    rw [fromBlocks_transpose, hWd_symm.eq, (isSymm_actuatorNoiseWeight κ_a).eq,
      transpose_zero, transpose_zero]
  have h1 : X * M12 = linearizedInputBlock sys Y * fromBlocks W_d 0 0 W_a :=
    structuredLyapunov_mul_weightedClosedLoopB sys Y W_d W_a
  have hX_symm : Xᵀ = X := isSymm_structuredLyapunov hY
  have h2 : M12ᵀ * X = fromBlocks W_d 0 0 W_a * (linearizedInputBlock sys Y)ᵀ := by
    calc M12ᵀ * X = M12ᵀ * Xᵀ := by rw [hX_symm]
      _ = (X * M12)ᵀ := by rw [transpose_mul]
      _ = fromBlocks W_d 0 0 W_a * (linearizedInputBlock sys Y)ᵀ := by
        rw [h1, transpose_mul, hW_symm]
  have h3 : fromBlocks W_d 0 0 W_a * fromBlocks W_d 0 0 W_a =
      fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← sq, actuatorNoiseWeight_sq_eq_inv_diagonal hκ]
  have hM12 : X * M12 * M12ᵀ * X =
      linearizedInputBlock sys Y * fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
        (linearizedInputBlock sys Y)ᵀ := by
    rw [Matrix.mul_assoc (X * M12), h1, h2, ← Matrix.mul_assoc (linearizedInputBlock sys Y * _),
      Matrix.mul_assoc (linearizedInputBlock sys Y), h3]
  rw [h2SchurComplement, ← hP, ← hM12, neg_add]; abel

/-- **Non-Strict Equivalence between `h2LyapunovLMIMat ≤ 0` and the $\mathcal{H}_2$ Lyapunov
Inequality (`technical_results.tex`, line 139)**. -/
theorem posSemidef_neg_h2LyapunovLMIMat_iff
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    let X := structuredLyapunov (n_u := n_u) Y
    let K := recoverGainMatrix ω_c V
    let W_a := actuatorNoiseWeight κ_a
    let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
    let M12 := weightedClosedLoopB sys W_d W_a
    (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosSemidef ↔
      (-(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X)).PosSemidef := by
  intro X K W_a M11 M12
  rw [posSemidef_neg_h2LyapunovLMIMat_iff_schur sys Y ω_c V hWd2 hκ,
    h2SchurComplement_eq sys hY hω V hWd_symm hκ]

/-- **Strict Equivalence between `(-h2LyapunovLMIMat ...).PosDef` and the Strict $\mathcal{H}_2$
Lyapunov Inequality**. -/
theorem posDef_neg_h2LyapunovLMIMat_iff
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    let X := structuredLyapunov (n_u := n_u) Y
    let K := recoverGainMatrix ω_c V
    let W_a := actuatorNoiseWeight κ_a
    let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
    let M12 := weightedClosedLoopB sys W_d W_a
    (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosDef ↔
      (-(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X)).PosDef := by
  intro X K W_a M11 M12
  rw [posDef_neg_h2LyapunovLMIMat_iff_schur sys Y ω_c V hWd2 hκ,
    h2SchurComplement_eq sys hY hω V hWd_symm hκ]

/-- **Schur Complement Characterization of the Theorem 2 Output Covariance LMI with respect to
$\boldsymbol{Y} > 0$ (`technical_results.tex`, lines 139–149)**. -/
theorem posSemidef_h2OutputLMIMat_iff_of_posDef_Y
    [Fintype n_x] [Fintype n_u] [Finite n_z] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.PosDef) (Q₁ : Matrix n_z n_z ℝ) :
    (h2OutputLMIMat sys Y Q₁).PosSemidef ↔
      sys.C_z * Y⁻¹ * sys.C_zᵀ ≤ Q₁ ∧
        closedLoopC sys * (structuredLyapunov (n_u := n_u) Y)⁻¹ * (closedLoopC sys)ᵀ =
          sys.C_z * Y⁻¹ * sys.C_zᵀ := by
  cases nonempty_fintype n_z
  have hX : (structuredLyapunov (n_u := n_u) Y).PosDef := posDef_structuredLyapunov_iff.mpr hY
  let _ : Invertible (structuredLyapunov (n_u := n_u) Y) := hX.isUnit.invertible
  have hXinv :
      closedLoopC sys * (structuredLyapunov (n_u := n_u) Y)⁻¹ * (closedLoopC sys)ᵀ =
        sys.C_z * Y⁻¹ * sys.C_zᵀ := by
    rw [inv_structuredLyapunov_of_isUnit hY.isUnit]
    ext a b; simp [closedLoopC_def, fromCols, Matrix.mul_apply, Function.swap]
  have hschur := hX.fromBlocks₂₂ Q₁ (closedLoopC sys)
  simp only [h2OutputLMIMat, conjTranspose_eq_transpose_of_trivial] at hschur ⊢
  rw [hschur, hXinv, Matrix.le_iff]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- **Dual Schur Complement Characterization of `h2OutputLMIMat` with respect to
$\boldsymbol{Q}_1 > 0$**. -/
theorem posSemidef_h2OutputLMIMat_iff_of_posDef_Q
    [Finite n_x] [Finite n_u] [Fintype n_z] [DecidableEq n_u] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) {Q₁ : Matrix n_z n_z ℝ} (hQ₁ : Q₁.PosDef) :
    (h2OutputLMIMat sys Y Q₁).PosSemidef ↔ (Y - sys.C_zᵀ * Q₁⁻¹ * sys.C_z).PosSemidef := by
  cases nonempty_fintype n_x; cases nonempty_fintype n_u
  let _ : Invertible Q₁ := hQ₁.isUnit.invertible
  have hschur := hQ₁.fromBlocks₁₁ (closedLoopC sys) (structuredLyapunov Y)
  simp only [h2OutputLMIMat, conjTranspose_eq_transpose_of_trivial] at hschur ⊢
  have hblk :
      structuredLyapunov (n_u := n_u) Y - (closedLoopC sys)ᵀ * Q₁⁻¹ * closedLoopC sys =
        structuredLyapunov (Y - sys.C_zᵀ * Q₁⁻¹ * sys.C_z) := by
    ext (i | i) (j | j) <;>
      simp [structuredLyapunov_def, closedLoopC_def, fromCols, Matrix.mul_apply, Function.swap]
  rw [hschur, hblk, posSemidef_structuredLyapunov_iff]

/-- The $n_x \times n_x$ plant Schur complement block for Theorem 2 under
$\boldsymbol{V} = -\boldsymbol{B}_u^{\mathrm{T}}\boldsymbol{Y}$. -/
@[expose] noncomputable def h2PlantSchurBlock
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) : Matrix n_x n_x ℝ :=
  (-(Y * sys.A + sys.Aᵀ * Y)) -
    (Y * sys.B_d * (W_d ^ 2) * (Y * sys.B_d)ᵀ +
      Y * sys.B_u * (diagonal κ_a)⁻¹ * (Y * sys.B_u)ᵀ)

/-- Definitional expansion of `h2PlantSchurBlock`. -/
theorem h2PlantSchurBlock_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) :
    h2PlantSchurBlock sys Y W_d κ_a =
      (-(Y * sys.A + sys.Aᵀ * Y)) -
        (Y * sys.B_d * (W_d ^ 2) * (Y * sys.B_d)ᵀ +
          Y * sys.B_u * (diagonal κ_a)⁻¹ * (Y * sys.B_u)ᵀ) := rfl

/-- Under `V = passiveFeedbackV sys Y` with symmetric `Y`, `h2SchurComplement` decomposes into
$\mathrm{fromBlocks}\;(S_2(\boldsymbol{Y}))\;0\;0\;(2\,\mathrm{diag}(\boldsymbol{\omega}_c))$. -/
theorem h2SchurComplement_passiveFeedbackV
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    (ω_c : n_u → ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) :
    h2SchurComplement sys Y ω_c (passiveFeedbackV sys Y) W_d κ_a =
      fromBlocks (h2PlantSchurBlock sys Y W_d κ_a) 0 0 ((2 : ℝ) • diagonal ω_c) := by
  have hF12 :
      linearizedInputBlock sys Y * fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
          (linearizedInputBlock sys Y)ᵀ =
        fromBlocks
          (Y * sys.B_d * (W_d ^ 2) * (Y * sys.B_d)ᵀ +
            Y * sys.B_u * (diagonal κ_a)⁻¹ * (Y * sys.B_u)ᵀ) 0 0 0 := by
    simp [linearizedInputBlock_def, fromBlocks_transpose, fromBlocks_multiply]
  rw [h2SchurComplement, linearizedLyapunovProd_add_transpose_passiveFeedbackV sys hY,
    hF12, fromBlocks_neg, neg_neg]
  ext (i | i) (j | j) <;> simp [h2PlantSchurBlock]

/-! ### 2. Feasibility, Convexity, and $\mathcal{H}_2$ Performance Guarantees -/

/-- Feasibility predicate for a decision tuple
$(\boldsymbol{\kappa}_a, \boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F}, \boldsymbol{V},
\boldsymbol{Y}, \boldsymbol{Q}_1, \boldsymbol{Q}_2)$ in Theorem 2
(`technical_results.tex`, lines 113–135). -/
structure IsH2Feasible
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (W_d : Matrix n_d n_d ℝ) (γ : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) (V : Matrix n_u n_x ℝ)
    (Y : Matrix n_x n_x ℝ) (Q₁ : Matrix n_z n_z ℝ) (Q₂ : Matrix n_x n_x ℝ) : Prop where
  /-- The $\mathcal{H}_2$ Lyapunov LMI `h2LyapunovLMIMat ≤ 0` holds. -/
  lyapunov_lmi_negSemidef : (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosSemidef
  /-- The $\mathcal{H}_2$ output covariance LMI `h2OutputLMIMat ≥ 0` holds. -/
  output_lmi_posSemidef : (h2OutputLMIMat sys Y Q₁).PosSemidef
  /-- The actuator gain LMI `(actuatorGainLMIMat Q₂ V).PosSemidef` holds. -/
  gain_lmi_posSemidef : (actuatorGainLMIMat Q₂ V).PosSemidef
  /-- Output trace bound $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma$. -/
  trace_Q₁_le : Q₁.trace ≤ γ
  /-- Actuator gain trace bound $\mathrm{tr}[\boldsymbol{Q}_2] \le \gamma_{\boldsymbol{x}_F}$. -/
  trace_Q₂_le : Q₂.trace ≤ γ_xF
  /-- Entrywise nonnegativity $\boldsymbol{\kappa}_a \in \mathbb{R}_+^{n_u}$. -/
  κ_a_nonneg : ∀ i, 0 ≤ κ_a i
  /-- Entrywise nonnegativity $\boldsymbol{\omega}_c \in \mathbb{R}_+^{n_u}$. -/
  ω_c_nonneg : ∀ i, 0 ≤ ω_c i
  /-- Nonnegativity $\gamma_{\boldsymbol{x}_F} \in \mathbb{R}_+$. -/
  γ_xF_nonneg : 0 ≤ γ_xF
  /-- Positive semidefiniteness $\boldsymbol{Y} \in \mathbb{S}_+^{n_x}$. -/
  Y_posSemidef : Y.PosSemidef
  /-- Positive semidefiniteness $\boldsymbol{Q}_1 \in \mathbb{S}_+^{n_z}$. -/
  Q₁_posSemidef : Q₁.PosSemidef
  /-- Positive semidefiniteness $\boldsymbol{Q}_2 \in \mathbb{S}_+^{n_x}$. -/
  Q₂_posSemidef : Q₂.PosSemidef

private lemma smul_add_smul_eq_self {α : Type*} [AddCommMonoid α] [Module ℝ α]
    {a b : ℝ} (hab : a + b = 1) (x : α) : a • x + b • x = x := by
  rw [← add_smul, hab, one_smul]

private lemma diagonal_smul_add {n : Type*} [DecidableEq n] (a b : ℝ) (f g : n → ℝ) :
    diagonal (a • f + b • g) = a • diagonal f + b • diagonal g := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- **Convexity of the Theorem 2 Feasible Set**:
For fixed `sys`, `W_d`, and `γ`, the set of decision tuples satisfying `IsH2Feasible` is convex. -/
theorem convex_isH2Feasible
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (W_d : Matrix n_d n_d ℝ) (γ : ℝ) :
    Convex ℝ {z : (n_u → ℝ) × (n_u → ℝ) × ℝ × Matrix n_u n_x ℝ ×
        Matrix n_x n_x ℝ × Matrix n_z n_z ℝ × Matrix n_x n_x ℝ |
      IsH2Feasible sys W_d γ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
        z.2.2.2.2.2.1 z.2.2.2.2.2.2} := by
  rintro ⟨κ₁, ω₁, γ₁, V₁, Y₁, Q₁₁, Q₂₁⟩ h₁ ⟨κ₂, ω₂, γ₂, V₂, Y₂, Q₁₂, Q₂₂⟩ h₂ a b ha hb hab
  have hP_aff :
      linearizedLyapunovProd sys (a • Y₁ + b • Y₂) (a • ω₁ + b • ω₂) (a • V₁ + b • V₂) =
        a • linearizedLyapunovProd sys Y₁ ω₁ V₁ +
          b • linearizedLyapunovProd sys Y₂ ω₂ V₂ := by
    simp only [linearizedLyapunovProd_def, Matrix.add_mul, Matrix.smul_mul, diagonal_smul_add,
      neg_add, smul_neg, fromBlocks_smul, fromBlocks_add]
  have hF_aff :
      linearizedInputBlock sys (a • Y₁ + b • Y₂) =
        a • linearizedInputBlock sys Y₁ + b • linearizedInputBlock sys Y₂ := by
    simp only [linearizedInputBlock_def, Matrix.add_mul, Matrix.smul_mul, fromBlocks_smul,
      fromBlocks_add, smul_zero, add_zero]
  have hLMI_aff :
      -h2LyapunovLMIMat sys (a • Y₁ + b • Y₂) (a • ω₁ + b • ω₂) (a • V₁ + b • V₂) W_d
          (a • κ₁ + b • κ₂) =
        a • (-h2LyapunovLMIMat sys Y₁ ω₁ V₁ W_d κ₁) +
          b • (-h2LyapunovLMIMat sys Y₂ ω₂ V₂ W_d κ₂) := by
    simp only [h2LyapunovLMIMat_def, fromBlocks_neg, neg_neg, hP_aff, hF_aff, diagonal_smul_add,
      transpose_add, transpose_smul, smul_add, smul_neg, fromBlocks_smul, fromBlocks_add,
      smul_zero, add_zero, smul_add_smul_eq_self hab]
    congr 1 <;> abel
  have hOut_aff :
      h2OutputLMIMat sys (a • Y₁ + b • Y₂) (a • Q₁₁ + b • Q₁₂) =
        a • h2OutputLMIMat sys Y₁ Q₁₁ + b • h2OutputLMIMat sys Y₂ Q₁₂ := by
    simp only [h2OutputLMIMat_def, structuredLyapunov_def, fromBlocks_smul, fromBlocks_add,
      smul_zero, add_zero, smul_add_smul_eq_self hab]
  refine
    { lyapunov_lmi_negSemidef := by
        simp only [Prod.smul_mk, Prod.mk_add_mk]; rw [hLMI_aff]
        exact (h₁.lyapunov_lmi_negSemidef.smul ha).add (h₂.lyapunov_lmi_negSemidef.smul hb)
      output_lmi_posSemidef := by
        simp only [Prod.smul_mk, Prod.mk_add_mk]; rw [hOut_aff]
        exact (h₁.output_lmi_posSemidef.smul ha).add (h₂.output_lmi_posSemidef.smul hb)
      gain_lmi_posSemidef := by
        simp only [Prod.smul_mk, Prod.mk_add_mk]
        rw [actuatorGainLMIMat_convex_comb Q₂₁ Q₂₂ V₁ V₂ hab]
        exact (h₁.gain_lmi_posSemidef.smul ha).add (h₂.gain_lmi_posSemidef.smul hb)
      trace_Q₁_le := by
        simp only [trace_add, trace_smul, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
        exact (add_le_add (mul_le_mul_of_nonneg_left h₁.trace_Q₁_le ha)
          (mul_le_mul_of_nonneg_left h₂.trace_Q₁_le hb)).trans_eq
          (by rw [← add_mul, hab, one_mul])
      trace_Q₂_le := by
        simp only [trace_add, trace_smul, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁.trace_Q₂_le ha)
          (mul_le_mul_of_nonneg_left h₂.trace_Q₂_le hb)
      κ_a_nonneg := fun i ↦
        add_nonneg (mul_nonneg ha (h₁.κ_a_nonneg i)) (mul_nonneg hb (h₂.κ_a_nonneg i))
      ω_c_nonneg := fun i ↦
        add_nonneg (mul_nonneg ha (h₁.ω_c_nonneg i)) (mul_nonneg hb (h₂.ω_c_nonneg i))
      γ_xF_nonneg := add_nonneg (mul_nonneg ha h₁.γ_xF_nonneg) (mul_nonneg hb h₂.γ_xF_nonneg)
      Y_posSemidef := (h₁.Y_posSemidef.smul ha).add (h₂.Y_posSemidef.smul hb)
      Q₁_posSemidef := (h₁.Q₁_posSemidef.smul ha).add (h₂.Q₁_posSemidef.smul hb)
      Q₂_posSemidef := (h₁.Q₂_posSemidef.smul ha).add (h₂.Q₂_posSemidef.smul hb) }

/-- **Convexity of the $\ell_p$ Actuator-Degradation Objective on the Theorem 2 Feasible Set**. -/
theorem convexOn_degradationObjectiveLp_on_isH2Feasible
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (W_d : Matrix n_d n_d ℝ) (γ : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam_a lam_ω : ℝ} (hlam_a : 0 ≤ lam_a) (hlam_ω : 0 ≤ lam_ω)
    (lam_F : ℝ) :
    ConvexOn ℝ
      {z : (n_u → ℝ) × (n_u → ℝ) × ℝ × Matrix n_u n_x ℝ ×
          Matrix n_x n_x ℝ × Matrix n_z n_z ℝ × Matrix n_x n_x ℝ |
        IsH2Feasible sys W_d γ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
          z.2.2.2.2.2.1 z.2.2.2.2.2.2}
      (fun z ↦ degradationObjectiveLp p lam_a lam_ω lam_F z.1 z.2.1 z.2.2.1) := by
  let proj :
      ((n_u → ℝ) × (n_u → ℝ) × ℝ × Matrix n_u n_x ℝ ×
        Matrix n_x n_x ℝ × Matrix n_z n_z ℝ × Matrix n_x n_x ℝ) →ₗ[ℝ]
        ((n_u → ℝ) × (n_u → ℝ) × ℝ) :=
    { toFun := fun z ↦ (z.1, z.2.1, z.2.2.1), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  exact ((convexOn_degradationObjectiveLp hlam_a hlam_ω lam_F).comp_linearMap proj).subset
    (Set.subset_univ _) (convex_isH2Feasible sys W_d γ)

private lemma inv_conjTranspose_mul_lyapunov_mul_inv
    {q r : Type*} [Fintype q] [DecidableEq q] [Fintype r]
    {X : Matrix q q ℝ} (hX : X.PosDef) (M11 : Matrix q q ℝ) (M12 : Matrix q r ℝ) :
    (X⁻¹)ᴴ * (-(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X)) * X⁻¹ =
      -(M11 * X⁻¹ + X⁻¹ * M11ᵀ + M12 * M12ᵀ) := by
  have hXdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  have hXinv_symm : (X⁻¹)ᴴ = X⁻¹ := hX.inv.isHermitian
  rw [hXinv_symm, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hXdet, Matrix.one_mul]
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ hXdet, Matrix.mul_one]

/-- **Main Non-Strict $\mathcal{H}_2$ Guarantee of Theorem 2 (`technical_results.tex`,
lines 110–152)**. -/
theorem h2_performance_guarantee
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd2 : (W_d ^ 2).PosDef) {γ : ℝ}
    {κ_a ω_c : n_u → ℝ} {γ_xF : ℝ} {V : Matrix n_u n_x ℝ}
    {Y : Matrix n_x n_x ℝ} {Q₁ : Matrix n_z n_z ℝ} {Q₂ : Matrix n_x n_x ℝ}
    (hfeas : IsH2Feasible sys W_d γ κ_a ω_c γ_xF V Y Q₁ Q₂)
    (hY_pos : Y.PosDef) (hω_pos : ∀ i, 0 < ω_c i) (hκ_pos : ∀ i, 0 < κ_a i) :
    let K := recoverGainMatrix ω_c V
    let X := structuredLyapunov (n_u := n_u) Y
    let W_a := actuatorNoiseWeight κ_a
    let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
    let M12 := weightedClosedLoopB sys W_d W_a
    let M21 := closedLoopC sys
    X.PosDef ∧
      (-(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X)).PosSemidef ∧
      (-(M11 * X⁻¹ + X⁻¹ * M11ᵀ + M12 * M12ᵀ)).PosSemidef ∧
      M21 * X⁻¹ * M21ᵀ ≤ Q₁ ∧ (M21 * X⁻¹ * M21ᵀ).trace ≤ γ ∧
      (-(Y * sys.A + sys.Aᵀ * Y)).PosSemidef ∧ (Vᵀ * V).trace ≤ γ_xF := by
  intro K X W_a M11 M12 M21
  have hY_symm : Y.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hY_pos.isHermitian.eq]
  have hX : X.PosDef := posDef_structuredLyapunov_iff.mpr hY_pos
  have hLyap : (-(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X)).PosSemidef :=
    (posSemidef_neg_h2LyapunovLMIMat_iff sys hY_symm
      (fun i ↦ (hω_pos i).ne') V hWd_symm hWd2 hκ_pos).mp hfeas.lyapunov_lmi_negSemidef
  have hGram : (-(M11 * X⁻¹ + X⁻¹ * M11ᵀ + M12 * M12ᵀ)).PosSemidef := by
    have hconj := hLyap.conjTranspose_mul_mul_same X⁻¹
    rwa [inv_conjTranspose_mul_lyapunov_mul_inv hX M11 M12] at hconj
  obtain ⟨hOut_le, hOut_eq⟩ :=
    (posSemidef_h2OutputLMIMat_iff_of_posDef_Y sys hY_pos Q₁).mp hfeas.output_lmi_posSemidef
  have hM21_le : M21 * X⁻¹ * M21ᵀ ≤ Q₁ := by
    change closedLoopC sys * X⁻¹ * (closedLoopC sys)ᵀ ≤ Q₁; rwa [hOut_eq]
  have hP : (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosSemidef :=
    hfeas.lyapunov_lmi_negSemidef.submatrix (Sum.inl : n_x ⊕ n_u → _)
  exact ⟨hX, hLyap, hGram, hM21_le, (trace_le_trace_of_le hM21_le).trans hfeas.trace_Q₁_le,
    (openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd sys hY_symm ω_c V hP).1,
    (trace_transpose_mul_self_le_of_actuatorGainLMIMat
      hfeas.gain_lmi_posSemidef hfeas.trace_Q₂_le).2⟩

/-- **Strict $\mathcal{H}_2$ Performance Guarantee of Theorem 2**:
Strict positive definiteness $\boldsymbol{Y} > 0$ and `-h2LyapunovLMIMat > 0` yield closed-loop
and open-loop Hurwitz stability, `Matrix.h2NormSq ... ≤ γ`, and
`Real.sqrt (Matrix.h2NormSq ...) ≤ Real.sqrt γ`. -/
theorem h2_strict_performance_guarantee
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd2 : (W_d ^ 2).PosDef) {γ : ℝ}
    {κ_a ω_c : n_u → ℝ} {γ_xF : ℝ} {V : Matrix n_u n_x ℝ}
    {Y : Matrix n_x n_x ℝ} {Q₁ : Matrix n_z n_z ℝ} {Q₂ : Matrix n_x n_x ℝ}
    (hfeas : IsH2Feasible sys W_d γ κ_a ω_c γ_xF V Y Q₁ Q₂) (hY_pos : Y.PosDef)
    (hLMI_pos : (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosDef)
    (hω_pos : ∀ i, 0 < ω_c i) (hκ_pos : ∀ i, 0 < κ_a i) :
    let K := recoverGainMatrix ω_c V
    let X := structuredLyapunov (n_u := n_u) Y
    let W_a := actuatorNoiseWeight κ_a
    X.PosDef ∧
      (closedLoopA sys ω_c (auxGainMatrix ω_c K)).IsHurwitzStable ∧
      sys.A.IsHurwitzStable ∧
      Matrix.h2NormSq (closedLoopA sys ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB sys W_d W_a) (closedLoopC sys) ≤ γ ∧
      Real.sqrt (Matrix.h2NormSq (closedLoopA sys ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB sys W_d W_a) (closedLoopC sys)) ≤ Real.sqrt γ ∧
      (Vᵀ * V).trace ≤ γ_xF := by
  intro K X W_a
  let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
  let M12 := weightedClosedLoopB sys W_d W_a
  let M21 := closedLoopC sys
  have hY_symm : Y.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hY_pos.isHermitian.eq]
  have hX : X.PosDef := posDef_structuredLyapunov_iff.mpr hY_pos
  have hLyap_pos : (-(X * M11 + M11ᵀ * X + X * M12 * M12ᵀ * X)).PosDef :=
    (posDef_neg_h2LyapunovLMIMat_iff sys hY_symm
      (fun i ↦ (hω_pos i).ne') V hWd_symm hWd2 hκ_pos).mp hLMI_pos
  have hGram_pos : (-(M11 * X⁻¹ + X⁻¹ * M11ᵀ + M12 * M12ᵀ)).PosDef := by
    have hconj := hLyap_pos.conjTranspose_mul_mul_same hX.inv.mulVec_injective
    rwa [inv_conjTranspose_mul_lyapunov_mul_inv hX M11 M12] at hconj
  have hP : (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosDef :=
    hLMI_pos.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : n_x ⊕ n_u → _))
  have hGuar := h2_performance_guarantee sys hWd_symm hWd2 hfeas hY_pos hω_pos hκ_pos
  have hNormSq_le : Matrix.h2NormSq M11 M12 M21 ≤ γ :=
    (Matrix.h2NormSq_le_trace_of_posDef_of_neg_lyapunov_posDef M21 hX.inv hGram_pos).trans
      hGuar.2.2.2.2.1
  exact ⟨hX,
    Matrix.isHurwitzStable_of_posDef_of_neg_lyapunov_add_mul_transpose_posDef hX.inv hGram_pos,
    (openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd sys hY_pos ω_c V hP).2.2,
    hNormSq_le, Real.sqrt_le_sqrt hNormSq_le, hGuar.2.2.2.2.2.2⟩

/-- **Sharp Norm-Level Repair of Theorem 2 (`‖G‖_2 ≤ γ`)**:
Replacing `trace_Q₁_le : Q₁.trace ≤ γ` with `Q₁.trace ≤ γ ^ 2` (`0 ≤ γ`) yields
`Matrix.h2NormSq ... ≤ γ ^ 2 ∧ Real.sqrt (Matrix.h2NormSq ...) ≤ γ`. -/
theorem h2_norm_performance_guarantee
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd2 : (W_d ^ 2).PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) {κ_a ω_c : n_u → ℝ} {γ_xF : ℝ} {V : Matrix n_u n_x ℝ}
    {Y : Matrix n_x n_x ℝ} {Q₁ : Matrix n_z n_z ℝ} {Q₂ : Matrix n_x n_x ℝ}
    (hfeas : IsH2Feasible sys W_d (γ ^ 2) κ_a ω_c γ_xF V Y Q₁ Q₂) (hY_pos : Y.PosDef)
    (hLMI_pos : (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosDef)
    (hω_pos : ∀ i, 0 < ω_c i) (hκ_pos : ∀ i, 0 < κ_a i) :
    let K := recoverGainMatrix ω_c V
    let X := structuredLyapunov (n_u := n_u) Y
    let W_a := actuatorNoiseWeight κ_a
    X.PosDef ∧
      (closedLoopA sys ω_c (auxGainMatrix ω_c K)).IsHurwitzStable ∧
      sys.A.IsHurwitzStable ∧
      Matrix.h2NormSq (closedLoopA sys ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB sys W_d W_a) (closedLoopC sys) ≤ γ ^ 2 ∧
      Real.sqrt (Matrix.h2NormSq (closedLoopA sys ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB sys W_d W_a) (closedLoopC sys)) ≤ γ ∧
      (Vᵀ * V).trace ≤ γ_xF := by
  intro K X W_a
  obtain ⟨hX, hClpHurw, hOpenHurw, hNormSq_le, hSqrt_le, htr⟩ :=
    h2_strict_performance_guarantee sys hWd_symm hWd2 hfeas hY_pos hLMI_pos hω_pos hκ_pos
  rw [Real.sqrt_sq hγ] at hSqrt_le
  exact ⟨hX, hClpHurw, hOpenHurw, hNormSq_le, hSqrt_le, htr⟩

/-! ### 3. Counterexample to the Printed Norm Bound in Theorem 2 -/

private lemma posDef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 < M 0 0) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by rw [isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl)
    fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  have hval : star x ⬝ᵥ M *ᵥ x = M 0 0 * (x 0) ^ 2 := by simp [dotProduct, mulVec]; ring
  rw [hval]
  exact mul_pos h0 (sq_pos_of_ne_zero hx0)

/-- **Counterexample to the Printed $\mathcal{H}_2$ Norm Bound in Theorem 2
(`technical_results.tex`, lines 111 and 127)**:
At $\gamma = 1/2$, there exist an open-loop Hurwitz-stable $1 \times 1$ plant `sys` and a strictly
feasible decision tuple with $\boldsymbol{Y}, \boldsymbol{Q}_1, \boldsymbol{Q}_2 > 0$,
`(-h2LyapunovLMIMat ...).PosDef`, and $\boldsymbol{K} \neq \boldsymbol{0}$ such that
$\|\boldsymbol{G}\|_2^2 = 41/136 \le 1/2 = \gamma$ while $\gamma^2 = 1/4 < 41/136$ and
$\gamma < \sqrt{41/136} = \|\boldsymbol{G}\|_2$. -/
theorem h2_printed_norm_bound_counterexample :
    let γ : ℝ := 1 / 2
    ∃ (sys : OpenLoopLTISystem (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (W_d : Matrix (Fin 1) (Fin 1) ℝ) (κ_a ω_c : Fin 1 → ℝ) (γ_xF : ℝ)
      (V : Matrix (Fin 1) (Fin 1) ℝ) (Y Q₁ Q₂ : Matrix (Fin 1) (Fin 1) ℝ),
      let K := recoverGainMatrix ω_c V
      let W_a := actuatorNoiseWeight κ_a
      let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
      let M12 := weightedClosedLoopB sys W_d W_a
      let M21 := closedLoopC sys
      sys.A.IsHurwitzStable ∧
        IsH2Feasible sys W_d γ κ_a ω_c γ_xF V Y Q₁ Q₂ ∧
        (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosDef ∧
        Y.PosDef ∧ Q₁.PosDef ∧ Q₂.PosDef ∧ K ≠ 0 ∧
        Matrix.h2NormSq M11 M12 M21 = 41 / 136 ∧
        Matrix.h2NormSq M11 M12 M21 ≤ γ ∧
        γ ^ 2 < Matrix.h2NormSq M11 M12 M21 ∧
        γ < Real.sqrt (Matrix.h2NormSq M11 M12 M21) ∧
        ¬ (Real.sqrt (Matrix.h2NormSq M11 M12 M21) ≤ γ) := by
  intro γ
  let sys : OpenLoopLTISystem (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    ⟨!![(-3 / 2 : ℝ)], !![(1 / 2 : ℝ)], !![(1 : ℝ)], !![(1 : ℝ)]⟩
  let W_d : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
  let κ_a : Fin 1 → ℝ := fun _ ↦ (10 : ℝ)
  let ω_c : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  let γ_xF : ℝ := 2
  let Y : Matrix (Fin 1) (Fin 1) ℝ := !![(5 / 2 : ℝ)]
  let V : Matrix (Fin 1) (Fin 1) ℝ := passiveFeedbackV sys Y
  let Q₁ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  let Q₂ : Matrix (Fin 1) (Fin 1) ℝ := Vᵀ * V
  have hY_symm : Y.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hWd_symm : W_d.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hY_pos : Y.PosDef := posDef_fin_one (by norm_num [Y])
  have hQ₁_pos : Q₁.PosDef := posDef_fin_one (by norm_num [Q₁])
  have hQ₂_pos : Q₂.PosDef :=
    posDef_fin_one (by norm_num [Q₂, V, passiveFeedbackV_def, sys, Y, Matrix.mul_apply])
  have hWd2_pos : (W_d ^ 2).PosDef := posDef_fin_one (by norm_num [W_d, sq, Matrix.mul_apply])
  have hκ_pos : ∀ i, 0 < κ_a i := fun _ ↦ by norm_num [κ_a]
  have hω_pos : ∀ i, 0 < ω_c i := fun _ ↦ by norm_num [ω_c]
  have hkap_inv : (diagonal κ_a)⁻¹ 0 0 = (1 / 10 : ℝ) := by
    rw [inv_diagonal_of_ne_zero (fun i ↦ (hκ_pos i).ne')]; norm_num [κ_a]
  have hPlant_pos : (h2PlantSchurBlock sys Y W_d κ_a).PosDef := by
    refine posDef_fin_one ?_
    simp only [h2PlantSchurBlock_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, hkap_inv, sq]
    norm_num [sys, Y, W_d]
  have hLMI_pos : (-h2LyapunovLMIMat sys Y ω_c V W_d κ_a).PosDef := by
    rw [posDef_neg_h2LyapunovLMIMat_iff_schur sys Y ω_c V hWd2_pos hκ_pos]
    dsimp [V]; rw [h2SchurComplement_passiveFeedbackV sys hY_symm ω_c W_d κ_a]
    exact posDef_fromBlocks_smul_diagonal hPlant_pos (by norm_num) hω_pos
  have hOut_psd : (h2OutputLMIMat sys Y Q₁).PosSemidef := by
    rw [posSemidef_h2OutputLMIMat_iff_of_posDef_Q sys Y hQ₁_pos]
    refine (posDef_fin_one ?_).posSemidef
    have hQ₁_inv : Q₁⁻¹ 0 0 = 2 := by
      have h1 : Q₁ * !![(2 : ℝ)] = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q₁]
      rw [inv_eq_right_inv h1]; norm_num
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      hQ₁_inv]
    norm_num [sys, Y]
  have hGain_psd : (actuatorGainLMIMat Q₂ V).PosSemidef :=
    (posSemidef_actuatorGainLMIMat_iff V).mpr le_rfl
  have hfeas : IsH2Feasible sys W_d γ κ_a ω_c γ_xF V Y Q₁ Q₂ :=
    ⟨hLMI_pos.posSemidef, hOut_psd, hGain_psd, by norm_num [Q₁, γ, Matrix.trace],
      by norm_num [Q₂, V, passiveFeedbackV_def, sys, Y, γ_xF, Matrix.trace, Matrix.mul_apply],
      fun i ↦ (hκ_pos i).le, fun i ↦ (hω_pos i).le, by norm_num [γ_xF],
      hY_pos.posSemidef, hQ₁_pos.posSemidef, hQ₂_pos.posSemidef⟩
  have hStrict :=
    h2_strict_performance_guarantee sys hWd_symm hWd2_pos hfeas hY_pos hLMI_pos hω_pos hκ_pos
  let K := recoverGainMatrix ω_c V
  let W_a := actuatorNoiseWeight κ_a
  let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
  let M12 := weightedClosedLoopB sys W_d W_a
  let M21 := closedLoopC sys
  have hK_ne : K ≠ 0 := by
    intro hK
    have h00 : K 0 0 = 0 := by rw [hK]; rfl
    dsimp [K] at h00; rw [recoverGainMatrix_apply (fun i ↦ (hω_pos i).ne')] at h00
    revert h00; norm_num [ω_c, V, passiveFeedbackV_def, sys, Y, Matrix.mul_apply]
  let P_mat : Matrix (Fin 2) (Fin 2) ℝ := !![(41 / 136 : ℝ), -41 / 340; -41 / 340, 41 / 272]
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fromBlocks !![(P_mat 0 0)] !![(P_mat 0 1)] !![(P_mat 1 0)] !![(P_mat 1 1)]
  have hWa_sq : W_a * W_aᵀ = (diagonal κ_a)⁻¹ := by
    rw [(isSymm_actuatorNoiseWeight κ_a).eq]; exact actuatorNoiseWeight_sq_eq_inv_diagonal hκ_pos
  have hM12_sq : M12 * M12ᵀ =
      fromBlocks
        (sys.B_d * (W_d * W_dᵀ) * sys.B_dᵀ + sys.B_u * (diagonal κ_a)⁻¹ * sys.B_uᵀ) 0 0 0 := by
    simp only [M12, weightedClosedLoopB_def, fromBlocks_transpose, fromBlocks_multiply,
      transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_mul]
    rw [← Matrix.mul_assoc (sys.B_d * W_d), ← Matrix.mul_assoc (sys.B_u * W_a),
      Matrix.mul_assoc sys.B_u W_a, hWa_sq, Matrix.mul_assoc sys.B_d W_d]
  have hLyap_eq : M11 * P + P * M11ᵀ = -(M12 * M12ᵀ) := by
    rw [hM12_sq]; dsimp [M11]
    rw [auxGainMatrix_recoverGainMatrix (fun i ↦ (hω_pos i).ne') V,
      closedLoopA_def, fromBlocks_transpose, transpose_neg, diagonal_transpose]
    simp only [P, fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, neg_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one] <;>
      norm_num [P_mat, V, passiveFeedbackV_def, sys, W_d, Y, ω_c, hkap_inv,
        Matrix.mul_apply, Fin.sum_univ_one]
  have hGram_eq : P = Matrix.infiniteControllabilityGramian M11 M12 :=
    hStrict.2.1.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hLyap_eq
  have hNormSq_eq : Matrix.h2NormSq M11 M12 M21 = 41 / 136 := by
    rw [hStrict.2.1.h2NormSq_eq_trace_infiniteControllabilityGramian, ← hGram_eq]
    have hM21_eq : M21 * P * M21ᵀ = sys.C_z * !![(P_mat 0 0)] * sys.C_zᵀ := by
      simp only [M21, closedLoopC_def, P, fromCols_mul_fromBlocks, transpose_fromCols,
        transpose_zero, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [hM21_eq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one]
    norm_num [sys, P_mat]
  have hSqrtGt : γ < Real.sqrt (Matrix.h2NormSq M11 M12 M21) := by
    rw [hNormSq_eq, ← Real.sqrt_sq (by norm_num [γ] : (0 : ℝ) ≤ γ)]
    exact Real.sqrt_lt_sqrt (by norm_num [γ]) (by norm_num [γ])
  exact ⟨sys, W_d, κ_a, ω_c, γ_xF, V, Y, Q₁, Q₂, hStrict.2.2.1, hfeas, hLMI_pos, hY_pos,
    hQ₁_pos, hQ₂_pos, hK_ne, hNormSq_eq, by rw [hNormSq_eq]; norm_num [γ],
    by rw [hNormSq_eq]; norm_num [γ], hSqrtGt, not_le.mpr hSqrtGt⟩

end H2Theorem

end Papers.arxiv_2403_01333
