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
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2403_01333.Preliminaries

/-!
# Actuator Degradation Bounds, Noise Scaling, and Convex Objective

This module formalizes the shared actuator degradation structures and convex optimization building
blocks used in both Theorem 1 ($\mathcal{H}_\infty$) and Theorem 2 ($\mathcal{H}_2$) of Section III
(`technical_results.tex`) of `arXiv:2403.01333v1`:

1. **Actuator magnitude / DC-gain LMI (`actuatorGainLMIMat`)**: Schur-complement equivalences
   $\begin{bmatrix}\boldsymbol{Q} & \boldsymbol{V}^{\mathrm{T}} \\ \boldsymbol{V} &
   \boldsymbol{I}\end{bmatrix} \ge 0 \iff \boldsymbol{V}^{\mathrm{T}}\boldsymbol{V} \le
   \boldsymbol{Q}$ (`posSemidef_actuatorGainLMIMat_iff`) and
   $\begin{bmatrix}\boldsymbol{Q} & \boldsymbol{V}^{\mathrm{T}} \\ \boldsymbol{V} &
   \boldsymbol{I}\end{bmatrix} > 0 \iff \boldsymbol{Q} - \boldsymbol{V}^{\mathrm{T}}\boldsymbol{V}
   > 0$ (`posDef_actuatorGainLMIMat_iff`), Loewner monotonicity of matrix trace
   (`trace_le_trace_of_le`), trace dominance
   (`trace_transpose_mul_self_le_of_actuatorGainLMIMat`), and slack-variable elimination
   (`exists_actuatorGainLMIMat_iff`).
2. **Actuator noise scaling (Remark 3) and convex degradation objective (`actuatorNoiseWeight`,
   `degradationObjective`, `degradationObjectiveLp`)**:
   $\boldsymbol{W}_a = \mathrm{diag}(1 / \sqrt{\boldsymbol{\kappa}_a})$ satisfying
   $\boldsymbol{W}_a\,\mathrm{diag}(\boldsymbol{\kappa}_a)\,\boldsymbol{W}_a = \boldsymbol{I}$ and
   $\boldsymbol{W}_a^2 = \mathrm{diag}(\boldsymbol{\kappa}_a)^{-1}$, antitonicity and strict
   antitonicity of $\kappa \mapsto 1 / \sqrt{\kappa}$ on $(0, \infty)$
   (`antitoneOn_actuatorNoiseScale`, `strictAntiOn_actuatorNoiseScale`), and joint convexity of
   $\lambda_a \|\boldsymbol{\kappa}_a\|_2 + \lambda_{\boldsymbol{\omega}_c}
   \|\boldsymbol{\omega}_c\|_p + \lambda_{\boldsymbol{x}_F}\gamma_{\boldsymbol{x}_F}$ for all
   $1 \le p \le \infty$ (`convexOn_degradationObjectiveLp`, `convexOn_degradationObjective`).
3. **Shared linearized input block and passive feedback decoupling**:
   - `linearizedInputBlock` ($\tilde{\boldsymbol{B}}(\boldsymbol{Y}) = \boldsymbol{X}
     \boldsymbol{B}_{\mathrm{clp}}$) appearing in both Theorem 1 and Theorem 2 LMIs.
   - `passiveFeedbackV` ($\boldsymbol{V} = -\boldsymbol{B}_u^{\mathrm{T}}\boldsymbol{Y}$)
     decoupling $\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}$ into a block-diagonal matrix,
     together with block-diagonal positive (semi)definiteness lemmas
     (`posSemidef_fromBlocks_smul_diagonal`, `posDef_fromBlocks_smul_diagonal`) and
     `posDef_fromBlocks_inv_sq_diagonal`.
4. **Actuator channel frequency response and DC gain (`actuatorChannelFreqResponse`)**:
   closed-form $\ell_2$ operator norm
   $\|\boldsymbol{G}_{\boldsymbol{x} \to x_{F_i}}(i\omega)\|_2 =
   (\omega^2 + \omega_{c,i}^2)^{-1/2} \|\boldsymbol{V}_{i,\cdot}\|_2$
   (`norm_actuatorChannelFreqResponse`), zero-frequency DC gain
   $\|\boldsymbol{G}_{\boldsymbol{x} \to x_{F_i}}(0)\|_2 = \|\boldsymbol{K}_{i,\cdot}\|_2$
   (`norm_actuatorChannelFreqResponse_zero`), and $\mathcal{H}_\infty$ norm equality
   $\|\boldsymbol{G}_{\boldsymbol{x} \to x_{F_i}}\|_{\mathcal{H}_\infty} =
   \|\boldsymbol{K}_{i,\cdot}\|_2$ (`actuatorChannelFreqResponse_hInftyNorm_eq_dcGain`).

## Main declarations

- `Papers.«arxiv-2403.01333».actuatorGainLMIMat`, `posSemidef_actuatorGainLMIMat_iff`,
  `posDef_actuatorGainLMIMat_iff`, `trace_le_trace_of_le`,
  `trace_transpose_mul_self_le_of_actuatorGainLMIMat`, `exists_actuatorGainLMIMat_iff`
- `Papers.«arxiv-2403.01333».actuatorNoiseWeight`, `actuatorNoiseWeight_mul_diagonal_mul`,
  `actuatorNoiseWeight_sq_eq_inv_diagonal`, `isUnit_actuatorNoiseWeight`,
  `antitoneOn_actuatorNoiseScale`, `strictAntiOn_actuatorNoiseScale`
- `Papers.«arxiv-2403.01333».degradationObjective`, `degradationObjectiveLp`,
  `convexOn_degradationObjective`, `convexOn_degradationObjectiveLp`
- `Papers.«arxiv-2403.01333».linearizedInputBlock`, `structuredLyapunov_mul_closedLoopB`
- `Papers.«arxiv-2403.01333».passiveFeedbackV`,
  `linearizedLyapunovProd_add_transpose_passiveFeedbackV`,
  `posSemidef_fromBlocks_smul_diagonal`, `posDef_fromBlocks_smul_diagonal`,
  `posDef_fromBlocks_inv_sq_diagonal`
- `Papers.«arxiv-2403.01333».actuatorChannelFreqResponse`, `norm_actuatorChannelFreqResponse`,
  `norm_actuatorChannelFreqResponse_zero`, `actuatorChannelFreqResponse_hInftyNorm_eq_dcGain`

## Source correspondence

- `technical_results.tex`, Theorem 1 (lines 20–24, 78–80, 95–106), Theorem 2 (lines 114,
  124–129, 151), and Remark 3 (lines 154–158).
-/

@[expose] public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder ENNReal

/-! ### 1. Actuator Magnitude / DC-Gain LMI and Schur Complement -/

section ActuatorGainLMI

variable {n_x n_u : Type*}

/-- The $2 \times 2$ block LMI matrix
$\begin{bmatrix} \boldsymbol{Q} & \boldsymbol{V}^{\mathrm{T}} \\
\boldsymbol{V} & \boldsymbol{I} \end{bmatrix}
\in \mathbb{R}^{(n_x \oplus n_u) \times (n_x \oplus n_u)}$
bounding the actuator feedback gain product $\boldsymbol{V}^{\mathrm{T}}\boldsymbol{V}$. -/
def actuatorGainLMIMat [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (V : Matrix n_u n_x ℝ) :
    Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ :=
  fromBlocks Q Vᵀ V 1

/-- Definitional expansion of `actuatorGainLMIMat`. -/
theorem actuatorGainLMIMat_def [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (V : Matrix n_u n_x ℝ) :
    actuatorGainLMIMat Q V = fromBlocks Q Vᵀ V 1 :=
  rfl

/-- By the Schur complement with respect to $\boldsymbol{I}_{n_u}$,
`actuatorGainLMIMat Q V` is positive semidefinite iff $\boldsymbol{V}^{\mathrm{T}}\boldsymbol{V}
\le \boldsymbol{Q}$ in the Loewner order. -/
theorem posSemidef_actuatorGainLMIMat_iff [Finite n_x] [Fintype n_u] [DecidableEq n_u]
    {Q : Matrix n_x n_x ℝ} (V : Matrix n_u n_x ℝ) :
    (actuatorGainLMIMat Q V).PosSemidef ↔ Vᵀ * V ≤ Q := by
  let _ : Invertible (1 : Matrix n_u n_u ℝ) := invertibleOne
  have h1 : (1 : Matrix n_u n_u ℝ).PosDef := PosDef.one
  have hschur := h1.fromBlocks₂₂ Q Vᵀ
  simp only [actuatorGainLMIMat, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
    inv_one, Matrix.mul_one] at hschur ⊢
  rw [hschur, Matrix.le_iff]

/-- By the Schur complement with respect to $\boldsymbol{I}_{n_u}$,
`actuatorGainLMIMat Q V` is positive definite iff
$\boldsymbol{Q} - \boldsymbol{V}^{\mathrm{T}}\boldsymbol{V} > 0$. -/
theorem posDef_actuatorGainLMIMat_iff [Finite n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (V : Matrix n_u n_x ℝ) :
    (actuatorGainLMIMat Q V).PosDef ↔ (Q - Vᵀ * V).PosDef := by
  cases nonempty_fintype n_x
  have hneg : actuatorGainLMIMat Q V = -fromBlocks (-Q) (-Vᵀ) (-Vᵀ)ᵀ (-1) := by
    ext (i | i) (j | j) <;> simp [actuatorGainLMIMat]
  rw [hneg, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-Q) (-Vᵀ) PosDef.one]
  simp [sub_eq_add_neg, add_comm]

/-- If `actuatorGainLMIMat Q V` is positive semidefinite, then `Q` is positive semidefinite. -/
theorem posSemidef_of_actuatorGainLMIMat [Finite n_x] [Finite n_u] [DecidableEq n_u]
    {Q : Matrix n_x n_x ℝ} {V : Matrix n_u n_x ℝ}
    (h : (actuatorGainLMIMat Q V).PosSemidef) :
    Q.PosSemidef := by
  cases nonempty_fintype n_x
  cases nonempty_fintype n_u
  have hle : Vᵀ * V ≤ Q := (posSemidef_actuatorGainLMIMat_iff V).mp h
  have hVV : (Vᵀ * V).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  have hQ : Q = (Q - Vᵀ * V) + Vᵀ * V := (sub_add_cancel Q (Vᵀ * V)).symm
  rw [hQ]
  exact hle.add hVV

/-- Monotonicity of matrix trace with respect to the Loewner order $A \le B$. -/
theorem trace_le_trace_of_le [Fintype n_x] {A B : Matrix n_x n_x ℝ} (h : A ≤ B) :
    A.trace ≤ B.trace := by
  have htr : 0 ≤ (B - A).trace := h.trace_nonneg
  rw [trace_sub] at htr
  linarith

/-- If `(actuatorGainLMIMat Q V).PosSemidef` and $\mathrm{tr}[\boldsymbol{Q}] \le
\gamma_{\boldsymbol{x}_F}$, then $\mathrm{tr}[\boldsymbol{V}^{\mathrm{T}}\boldsymbol{V}] \le
\mathrm{tr}[\boldsymbol{Q}] \le \gamma_{\boldsymbol{x}_F}$. -/
theorem trace_transpose_mul_self_le_of_actuatorGainLMIMat
    [Fintype n_x] [Fintype n_u] [DecidableEq n_u]
    {Q : Matrix n_x n_x ℝ} {V : Matrix n_u n_x ℝ} {γ_xF : ℝ}
    (hLMI : (actuatorGainLMIMat Q V).PosSemidef) (htr : Q.trace ≤ γ_xF) :
    (Vᵀ * V).trace ≤ Q.trace ∧ (Vᵀ * V).trace ≤ γ_xF := by
  have hle : (Vᵀ * V).trace ≤ Q.trace :=
    trace_le_trace_of_le ((posSemidef_actuatorGainLMIMat_iff V).mp hLMI)
  exact ⟨hle, hle.trans htr⟩

/-- Exact equivalence between the slack-matrix LMI formulation and the direct trace constraint
$\mathrm{tr}[\boldsymbol{V}^{\mathrm{T}}\boldsymbol{V}] \le \gamma_{\boldsymbol{x}_F}$. -/
theorem exists_actuatorGainLMIMat_iff [Fintype n_x] [Fintype n_u] [DecidableEq n_u]
    (V : Matrix n_u n_x ℝ) (γ_xF : ℝ) :
    (∃ Q : Matrix n_x n_x ℝ,
      Q.PosSemidef ∧ (actuatorGainLMIMat Q V).PosSemidef ∧ Q.trace ≤ γ_xF) ↔
      (Vᵀ * V).trace ≤ γ_xF := by
  constructor
  · rintro ⟨Q, _, hLMI, htr⟩
    exact (trace_transpose_mul_self_le_of_actuatorGainLMIMat hLMI htr).2
  · intro htr
    have hVV : (Vᵀ * V).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
    refine ⟨Vᵀ * V, hVV, ?_, htr⟩
    rw [posSemidef_actuatorGainLMIMat_iff]

/-- Affine combination identity for `actuatorGainLMIMat`: when $a + b = 1$,
`actuatorGainLMIMat (a • Q₁ + b • Q₂) (a • V₁ + b • V₂)` is the convex combination of
`actuatorGainLMIMat Q₁ V₁` and `actuatorGainLMIMat Q₂ V₂`. -/
theorem actuatorGainLMIMat_convex_comb [DecidableEq n_u]
    (Q₁ Q₂ : Matrix n_x n_x ℝ) (V₁ V₂ : Matrix n_u n_x ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    actuatorGainLMIMat (a • Q₁ + b • Q₂) (a • V₁ + b • V₂) =
      a • actuatorGainLMIMat Q₁ V₁ + b • actuatorGainLMIMat Q₂ V₂ := by
  ext (i | i) (j | j)
  · simp [actuatorGainLMIMat]
  · simp [actuatorGainLMIMat]
  · simp [actuatorGainLMIMat]
  · simp only [actuatorGainLMIMat, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [← add_mul, hab, one_mul]

end ActuatorGainLMI

/-! ### 2. Actuator Noise Scaling (Remark 3) and Convex Degradation Objective -/

section NoiseAndObjective

variable {n_u : Type*}

/-- The diagonal actuator noise scaling matrix
$\boldsymbol{W}_a := \mathrm{diag}(1 / \sqrt{\boldsymbol{\kappa}_a})$ defined in the proof of
Theorem 1 ($\boldsymbol{W}_a^2 := \mathrm{diag}(\boldsymbol{\kappa}_a)^{-1}$) and Remark 3. -/
noncomputable def actuatorNoiseWeight [DecidableEq n_u] (κ_a : n_u → ℝ) : Matrix n_u n_u ℝ :=
  diagonal (fun i ↦ (Real.sqrt (κ_a i))⁻¹)

/-- Definitional expansion of `actuatorNoiseWeight`. -/
theorem actuatorNoiseWeight_def [DecidableEq n_u] (κ_a : n_u → ℝ) :
    actuatorNoiseWeight κ_a = diagonal (fun i ↦ (Real.sqrt (κ_a i))⁻¹) :=
  rfl

/-- The actuator noise weight matrix `actuatorNoiseWeight κ_a` is symmetric. -/
theorem isSymm_actuatorNoiseWeight [DecidableEq n_u] (κ_a : n_u → ℝ) :
    (actuatorNoiseWeight κ_a).IsSymm :=
  isSymm_diagonal _

/-- When $\forall i, 0 < \kappa_{a,i}$, the actuator noise weight matrix satisfies
$\boldsymbol{W}_a \, \mathrm{diag}(\boldsymbol{\kappa}_a) \, \boldsymbol{W}_a = \boldsymbol{I}$. -/
theorem actuatorNoiseWeight_mul_diagonal_mul [Fintype n_u] [DecidableEq n_u]
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    actuatorNoiseWeight κ_a * diagonal κ_a * actuatorNoiseWeight κ_a = 1 := by
  rw [actuatorNoiseWeight, diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsqrt : Real.sqrt (κ_a i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hκ i)
    have hval : (Real.sqrt (κ_a i))⁻¹ * κ_a i * (Real.sqrt (κ_a i))⁻¹ = 1 := by
      calc (Real.sqrt (κ_a i))⁻¹ * κ_a i * (Real.sqrt (κ_a i))⁻¹
        _ = (Real.sqrt (κ_a i))⁻¹ * (Real.sqrt (κ_a i) * Real.sqrt (κ_a i)) *
              (Real.sqrt (κ_a i))⁻¹ := by
          rw [Real.mul_self_sqrt (hκ i).le]
        _ = ((Real.sqrt (κ_a i))⁻¹ * Real.sqrt (κ_a i)) *
              (Real.sqrt (κ_a i) * (Real.sqrt (κ_a i))⁻¹) := by
          ring
        _ = 1 := by
          rw [inv_mul_cancel₀ hsqrt, mul_inv_cancel₀ hsqrt, mul_one]
    simp [hval]
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

/-- When $\forall i, 0 < \kappa_{a,i}$, squaring `actuatorNoiseWeight κ_a` yields
$\mathrm{diag}(\boldsymbol{\kappa}_a)^{-1} = \mathrm{diag}(\kappa_{a,i}^{-1})$. -/
theorem actuatorNoiseWeight_sq_eq_inv_diagonal [Fintype n_u] [DecidableEq n_u]
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    actuatorNoiseWeight κ_a * actuatorNoiseWeight κ_a = (diagonal κ_a)⁻¹ := by
  rw [actuatorNoiseWeight, diagonal_mul_diagonal,
    inv_diagonal_of_ne_zero (fun i ↦ (hκ i).ne')]
  congr 1
  ext i
  rw [← mul_inv, Real.mul_self_sqrt (hκ i).le]

/-- When $\forall i, 0 < \kappa_{a,i}$, `actuatorNoiseWeight κ_a` is invertible (`IsUnit`). -/
theorem isUnit_actuatorNoiseWeight [Fintype n_u] [DecidableEq n_u]
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    IsUnit (actuatorNoiseWeight κ_a) := by
  rw [isUnit_iff_isUnit_det, actuatorNoiseWeight, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (hκ i))

/-- Antitonicity of the scalar actuator noise scaling $\kappa \mapsto 1 / \sqrt{\kappa}$ on
$(0, \infty)$ (Remark 3). -/
theorem antitoneOn_actuatorNoiseScale :
    AntitoneOn (fun κ : ℝ ↦ (Real.sqrt κ)⁻¹) (Set.Ioi 0) := by
  intro a ha b hb hab
  exact inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hab)

/-- Strict antitonicity of the scalar actuator noise scaling $\kappa \mapsto 1 / \sqrt{\kappa}$
on $(0, \infty)$ (Remark 3). -/
theorem strictAntiOn_actuatorNoiseScale :
    StrictAntiOn (fun κ : ℝ ↦ (Real.sqrt κ)⁻¹) (Set.Ioi 0) := by
  intro a ha b hb hab
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_lt_sqrt ha.le hab)

/-- Squared Euclidean norm of the weighted actuator noise $\boldsymbol{w}_a =
\boldsymbol{W}_a \bar{\boldsymbol{w}}_a$ when $\forall i, 0 < \kappa_{a,i}$. -/
theorem norm_sq_actuatorNoiseWeight_mulVec [Fintype n_u] [DecidableEq n_u]
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) (w_bar : n_u → ℝ) :
    ‖WithLp.toLp 2 (actuatorNoiseWeight κ_a *ᵥ w_bar)‖ ^ 2 =
      ∑ i : n_u, (κ_a i)⁻¹ * (w_bar i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [actuatorNoiseWeight_def, mulVec_diagonal, Real.norm_eq_abs,
    sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hκ i).le]

/-- Euclidean norm bound on $\boldsymbol{w}_a = \boldsymbol{W}_a \bar{\boldsymbol{w}}_a$ when
$\|\bar{\boldsymbol{w}}_a\|_2 \le 1$ and $\forall i, \kappa_{\min} \le \kappa_{a,i}$ with
$0 < \kappa_{\min}$ (Section II, line 3 and Section III, line 37). -/
theorem norm_actuatorNoiseWeight_mulVec_le [Fintype n_u] [DecidableEq n_u]
    {κ_a : n_u → ℝ} {κ_min : ℝ} (hκ_min : 0 < κ_min) (hκ : ∀ i, κ_min ≤ κ_a i)
    {w_bar : n_u → ℝ} (hw : ‖WithLp.toLp 2 w_bar‖ ≤ 1) :
    ‖WithLp.toLp 2 (actuatorNoiseWeight κ_a *ᵥ w_bar)‖ ≤ (Real.sqrt κ_min)⁻¹ := by
  have hκ_pos : ∀ i, 0 < κ_a i := fun i ↦ lt_of_lt_of_le hκ_min (hκ i)
  have hw_sq : ∑ i : n_u, (w_bar i) ^ 2 ≤ 1 := by
    have h1 : ‖WithLp.toLp 2 w_bar‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hsum : ∑ i : n_u, (κ_a i)⁻¹ * (w_bar i) ^ 2 ≤ κ_min⁻¹ := by
    calc ∑ i : n_u, (κ_a i)⁻¹ * (w_bar i) ^ 2
      _ ≤ ∑ i : n_u, κ_min⁻¹ * (w_bar i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hκ_pos i) hκ_min).mpr (hκ i))
          (sq_nonneg _)
      _ = κ_min⁻¹ * ∑ i : n_u, (w_bar i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ κ_min⁻¹ * 1 := mul_le_mul_of_nonneg_left hw_sq (inv_nonneg.mpr hκ_min.le)
      _ = κ_min⁻¹ := mul_one _
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_actuatorNoiseWeight_mulVec hκ_pos]
  calc Real.sqrt (∑ i : n_u, (κ_a i)⁻¹ * (w_bar i) ^ 2)
    _ ≤ Real.sqrt (κ_min⁻¹) := Real.sqrt_le_sqrt hsum
    _ = (Real.sqrt κ_min)⁻¹ := Real.sqrt_inv κ_min

variable [Fintype n_u]

/-- The weighted actuator degradation objective function
$J(\boldsymbol{\kappa}_a, \boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F}) :=
\lambda_a \|\boldsymbol{\kappa}_a\|_2 + \lambda_{\boldsymbol{\omega}_c} \|\boldsymbol{\omega}_c\|_2
+ \lambda_{\boldsymbol{x}_F} \gamma_{\boldsymbol{x}_F}$
from Theorem 1 and the proof of Theorem 2. -/
noncomputable def degradationObjective (lam_a lam_ω lam_F : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) : ℝ :=
  lam_a * ‖WithLp.toLp 2 κ_a‖ + lam_ω * ‖WithLp.toLp 2 ω_c‖ + lam_F * γ_xF

/-- Definitional expansion of `degradationObjective`. -/
theorem degradationObjective_def (lam_a lam_ω lam_F : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) :
    degradationObjective lam_a lam_ω lam_F κ_a ω_c γ_xF =
      lam_a * ‖WithLp.toLp 2 κ_a‖ + lam_ω * ‖WithLp.toLp 2 ω_c‖ + lam_F * γ_xF :=
  rfl

/-- The general $\ell_p$-norm degradation objective function
$J_p(\boldsymbol{\kappa}_a, \boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F}) :=
\lambda_a \|\boldsymbol{\kappa}_a\|_2 + \lambda_{\boldsymbol{\omega}_c} \|\boldsymbol{\omega}_c\|_p
+ \lambda_{\boldsymbol{x}_F} \gamma_{\boldsymbol{x}_F}$
appearing in the statement of Theorem 2 (`technical_results.tex`, line 114). -/
noncomputable def degradationObjectiveLp (p : ℝ≥0∞) (lam_a lam_ω lam_F : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) : ℝ :=
  lam_a * ‖WithLp.toLp 2 κ_a‖ + lam_ω * ‖WithLp.toLp p ω_c‖ + lam_F * γ_xF

/-- Definitional expansion of `degradationObjectiveLp`. -/
theorem degradationObjectiveLp_def (p : ℝ≥0∞) (lam_a lam_ω lam_F : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) :
    degradationObjectiveLp p lam_a lam_ω lam_F κ_a ω_c γ_xF =
      lam_a * ‖WithLp.toLp 2 κ_a‖ + lam_ω * ‖WithLp.toLp p ω_c‖ + lam_F * γ_xF :=
  rfl

/-- At $p = 2$, `degradationObjectiveLp 2` coincides with `degradationObjective`. -/
@[simp, grind =]
theorem degradationObjectiveLp_two (lam_a lam_ω lam_F : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) :
    degradationObjectiveLp 2 lam_a lam_ω lam_F κ_a ω_c γ_xF =
      degradationObjective lam_a lam_ω lam_F κ_a ω_c γ_xF :=
  rfl

/-- For nonnegative norm weights $\lambda_a \ge 0$ and $\lambda_{\boldsymbol{\omega}_c} \ge 0$, any
$\lambda_{\boldsymbol{x}_F} \in \mathbb{R}$, and any $1 \le p$, `degradationObjectiveLp` is jointly
convex on $\mathbb{R}^{n_u} \times \mathbb{R}^{n_u} \times \mathbb{R}$. -/
theorem convexOn_degradationObjectiveLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {lam_a lam_ω : ℝ} (hlam_a : 0 ≤ lam_a) (hlam_ω : 0 ≤ lam_ω) (lam_F : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : (n_u → ℝ) × (n_u → ℝ) × ℝ ↦
        degradationObjectiveLp p lam_a lam_ω lam_F x.1 x.2.1 x.2.2) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨κ₁, ω₁, γ₁⟩ - ⟨κ₂, ω₂, γ₂⟩ - a b ha hb _
  simp only [degradationObjectiveLp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hκ : ‖WithLp.toLp 2 (a • κ₁ + b • κ₂)‖ ≤
      a * ‖WithLp.toLp 2 κ₁‖ + b * ‖WithLp.toLp 2 κ₂‖ := by
    calc ‖WithLp.toLp 2 (a • κ₁ + b • κ₂)‖
      _ = ‖a • WithLp.toLp 2 κ₁ + b • WithLp.toLp 2 κ₂‖ := rfl
      _ ≤ ‖a • WithLp.toLp 2 κ₁‖ + ‖b • WithLp.toLp 2 κ₂‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp 2 κ₁‖ + b * ‖WithLp.toLp 2 κ₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hω : ‖WithLp.toLp p (a • ω₁ + b • ω₂)‖ ≤
      a * ‖WithLp.toLp p ω₁‖ + b * ‖WithLp.toLp p ω₂‖ := by
    calc ‖WithLp.toLp p (a • ω₁ + b • ω₂)‖
      _ = ‖a • WithLp.toLp p ω₁ + b • WithLp.toLp p ω₂‖ := rfl
      _ ≤ ‖a • WithLp.toLp p ω₁‖ + ‖b • WithLp.toLp p ω₂‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp p ω₁‖ + b * ‖WithLp.toLp p ω₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := mul_le_mul_of_nonneg_left hκ hlam_a
  have h2 := mul_le_mul_of_nonneg_left hω hlam_ω
  linarith

/-- For nonnegative norm weights $\lambda_a \ge 0$ and $\lambda_{\boldsymbol{\omega}_c} \ge 0$ and
any $\lambda_{\boldsymbol{x}_F} \in \mathbb{R}$, `degradationObjective` is jointly convex on
$\mathbb{R}^{n_u} \times \mathbb{R}^{n_u} \times \mathbb{R}$. -/
theorem convexOn_degradationObjective
    {lam_a lam_ω : ℝ} (hlam_a : 0 ≤ lam_a) (hlam_ω : 0 ≤ lam_ω) (lam_F : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : (n_u → ℝ) × (n_u → ℝ) × ℝ ↦
        degradationObjective lam_a lam_ω lam_F x.1 x.2.1 x.2.2) :=
  convexOn_degradationObjectiveLp (p := 2) hlam_a hlam_ω lam_F

end NoiseAndObjective

/-! ### 3. Shared Linearized Input Block and Passive Feedback Decoupling -/

section SharedBlocks

variable {n_x n_u n_d n_z : Type*}

/-- The $(1,2)$ off-diagonal block
$$\tilde{\boldsymbol{B}}(\boldsymbol{Y}) :=
\begin{bmatrix} \boldsymbol{Y}\boldsymbol{B}_d & \boldsymbol{Y}\boldsymbol{B}_u \\
\boldsymbol{0} & \boldsymbol{0} \end{bmatrix}
\in \mathbb{R}^{(n_x \oplus n_u) \times (n_d \oplus n_u)}$$
appearing in both the $\mathcal{H}_\infty$ LMI of Theorem 1 and the $\mathcal{H}_2$ LMI of
Theorem 2. -/
def linearizedInputBlock [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) :
    Matrix (n_x ⊕ n_u) (n_d ⊕ n_u) ℝ :=
  fromBlocks (Y * sys.B_d) (Y * sys.B_u) 0 0

/-- Definitional expansion of `linearizedInputBlock`. -/
theorem linearizedInputBlock_def [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) :
    linearizedInputBlock sys Y = fromBlocks (Y * sys.B_d) (Y * sys.B_u) 0 0 :=
  rfl

/-- `linearizedInputBlock sys Y` equals `structuredLyapunov Y * closedLoopB sys`. -/
@[simp, grind =]
theorem structuredLyapunov_mul_closedLoopB [Fintype n_x] [Fintype n_u] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) :
    structuredLyapunov Y * closedLoopB sys = linearizedInputBlock sys Y := by
  simp [structuredLyapunov_def, closedLoopB_def, linearizedInputBlock, fromBlocks_multiply]

/-- The passive state-feedback auxiliary gain matrix
$\boldsymbol{V}_{\mathrm{pass}}(\boldsymbol{Y}) := -\boldsymbol{B}_u^{\mathrm{T}}\boldsymbol{Y}
\in \mathbb{R}^{n_u \times n_x}$. -/
def passiveFeedbackV [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) : Matrix n_u n_x ℝ :=
  -(sys.B_uᵀ * Y)

/-- Definitional expansion of `passiveFeedbackV`. -/
theorem passiveFeedbackV_def [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) :
    passiveFeedbackV sys Y = -(sys.B_uᵀ * Y) :=
  rfl

/-- Under `V = passiveFeedbackV sys Y` with symmetric `Y`,
$\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}$ is block-diagonal. -/
theorem linearizedLyapunovProd_add_transpose_passiveFeedbackV
    [Fintype n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm) (ω_c : n_u → ℝ) :
    linearizedLyapunovProd sys Y ω_c (passiveFeedbackV sys Y) +
        (linearizedLyapunovProd sys Y ω_c (passiveFeedbackV sys Y))ᵀ =
      fromBlocks (Y * sys.A + sys.Aᵀ * Y) 0 0 (-((2 : ℝ) • diagonal ω_c)) := by
  rw [linearizedLyapunovProd_add_transpose sys hY, passiveFeedbackV, transpose_neg,
    transpose_mul, hY.eq, transpose_transpose, add_neg_cancel, add_neg_cancel]

private theorem sumElim_dotProduct_sumElim {m n α : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring α] (u₁ v₁ : m → α) (u₂ v₂ : n → α) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct]

/-- A block-diagonal matrix `fromBlocks A 0 0 D` with `D = c • diagonal ω_c` ($c \ge 0$,
$\forall i, 0 \le \omega_{c,i}$) is positive semidefinite whenever `A` is positive semidefinite. -/
theorem posSemidef_fromBlocks_smul_diagonal
    [Finite n_x] [Finite n_u] [DecidableEq n_u]
    {A : Matrix n_x n_x ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) {ω_c : n_u → ℝ} (hω : ∀ i, 0 ≤ ω_c i) :
    (fromBlocks A 0 0 (c • diagonal ω_c)).PosSemidef := by
  cases nonempty_fintype n_x
  cases nonempty_fintype n_u
  have hA_symm : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, hA_symm,
      transpose_smul, diagonal_transpose, transpose_zero, transpose_zero]
  · have hsplit :
        star x ⬝ᵥ (fromBlocks A 0 0 (c • diagonal ω_c) *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ ((c • diagonal ω_c) *ᵥ (x ∘ Sum.inr)) := by
      rw [star_trivial, star_trivial, star_trivial, ← Sum.elim_comp_inl_inr x,
        fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp
    rw [hsplit]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _)
      (((PosSemidef.diagonal hω).smul hc).dotProduct_mulVec_nonneg _)

/-- A block-diagonal matrix `fromBlocks A 0 0 (c • diagonal ω_c)` with $c > 0$ and
$\forall i, 0 < \omega_{c,i}$ is positive definite whenever `A` is positive definite. -/
theorem posDef_fromBlocks_smul_diagonal
    [Finite n_x] [Finite n_u] [DecidableEq n_u]
    {A : Matrix n_x n_x ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) {ω_c : n_u → ℝ} (hω : ∀ i, 0 < ω_c i) :
    (fromBlocks A 0 0 (c • diagonal ω_c)).PosDef := by
  cases nonempty_fintype n_x
  cases nonempty_fintype n_u
  have hA_symm : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  refine PosDef.of_dotProduct_mulVec_pos
    (by
      rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, hA_symm,
        transpose_smul, diagonal_transpose, transpose_zero, transpose_zero])
    fun x hx ↦ ?_
  have hD : (c • diagonal ω_c).PosDef := (PosDef.diagonal hω).smul hc
  have hsplit :
      star x ⬝ᵥ (fromBlocks A 0 0 (c • diagonal ω_c) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ ((c • diagonal ω_c) *ᵥ (x ∘ Sum.inr)) := by
    rw [star_trivial, star_trivial, star_trivial, ← Sum.elim_comp_inl_inr x,
      fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp
  rw [hsplit]
  by_cases hx1 : x ∘ Sum.inl = 0
  · have hx2 : x ∘ Sum.inr ≠ 0 := by
      intro hx2
      apply hx
      ext (i | j)
      · exact congrFun hx1 i
      · exact congrFun hx2 j
    exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hx2)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- Block-diagonal positive definiteness of
$\mathrm{blkdiag}((\boldsymbol{W}_d^2)^{-1}, \mathrm{diag}(\boldsymbol{\kappa}_a))$ when
$\boldsymbol{W}_d^2 > 0$ and $\forall i, 0 < \kappa_{a,i}$. -/
theorem posDef_fromBlocks_inv_sq_diagonal
    [Fintype n_d] [Finite n_u] [DecidableEq n_d] [DecidableEq n_u]
    {W_d : Matrix n_d n_d ℝ} (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    (fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)).PosDef := by
  cases nonempty_fintype n_u
  have hWd2_symm : ((W_d ^ 2)⁻¹)ᵀ = (W_d ^ 2)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial, hWd2.inv.isHermitian.eq]
  refine PosDef.of_dotProduct_mulVec_pos
    (by
      rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, hWd2_symm,
        diagonal_transpose, transpose_zero, transpose_zero])
    fun x hx ↦ ?_
  have hsplit :
      star x ⬝ᵥ (fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ ((W_d ^ 2)⁻¹ *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (diagonal κ_a *ᵥ (x ∘ Sum.inr)) := by
    rw [star_trivial, star_trivial, star_trivial, ← Sum.elim_comp_inl_inr x,
      fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp
  rw [hsplit]
  by_cases hx1 : x ∘ Sum.inl = 0
  · have hx2 : x ∘ Sum.inr ≠ 0 := by
      intro hx2
      apply hx
      ext (i | j)
      · exact congrFun hx1 i
      · exact congrFun hx2 j
    exact add_pos_of_nonneg_of_pos (hWd2.inv.posSemidef.dotProduct_mulVec_nonneg _)
      ((PosDef.diagonal hκ).dotProduct_mulVec_pos hx2)
  · exact add_pos_of_pos_of_nonneg (hWd2.inv.dotProduct_mulVec_pos hx1)
      ((PosDef.diagonal hκ).posSemidef.dotProduct_mulVec_nonneg _)

/-- Exact inverse of $\mathrm{blkdiag}((\boldsymbol{W}_d^2)^{-1},
\mathrm{diag}(\boldsymbol{\kappa}_a))$ when $\boldsymbol{W}_d^2 > 0$ and
$\forall i, 0 < \kappa_{a,i}$. -/
theorem inv_fromBlocks_inv_sq_diagonal
    [Fintype n_d] [Fintype n_u] [DecidableEq n_d] [DecidableEq n_u]
    {W_d : Matrix n_d n_d ℝ} (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) :
    (fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a))⁻¹ =
      fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ := by
  refine inv_eq_left_inv ?_
  have hWd2_det : IsUnit (W_d ^ 2).det := (isUnit_iff_isUnit_det _).mp hWd2.isUnit
  have hκ_det : IsUnit (diagonal κ_a).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hκ i).ne'
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv _ hWd2_det, nonsing_inv_mul _ hκ_det, fromBlocks_one]

end SharedBlocks

/-! ### 4. Actuator Channel Frequency Response and DC Gain -/

section ActuatorChannelGain

open scoped Matrix.Norms.L2Operator

variable {n_x n_u : Type*}

/-- The actuator channel frequency response matrix
$\boldsymbol{G}_{\boldsymbol{x} \to x_{F_i}}(i\omega) :=
\boldsymbol{e}_i^{\mathrm{T}} (i\omega \boldsymbol{I} + \mathrm{diag}(\boldsymbol{\omega}_c))^{-1}
\boldsymbol{V} \in \mathbb{C}^{1 \times n_x}$
mapping the plant state $\boldsymbol{x}$ to the $i$-th actuator filter state $x_{F_i}$. -/
noncomputable def actuatorChannelFreqResponse [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) (i : n_u) (ω : ℝ) :
    Matrix (Fin 1) n_x ℂ :=
  Matrix.freqResponseMatrix (-diagonal ω_c) V
    (Matrix.of fun (_ : Fin 1) j ↦ if j = i then 1 else 0) 0 ω

/-- Definitional expansion of `actuatorChannelFreqResponse`. -/
theorem actuatorChannelFreqResponse_def [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) (i : n_u) (ω : ℝ) :
    actuatorChannelFreqResponse ω_c V i ω =
      Matrix.freqResponseMatrix (-diagonal ω_c) V
        (Matrix.of fun (_ : Fin 1) j ↦ if j = i then 1 else 0) 0 ω :=
  rfl

/-- Entrywise evaluation of `actuatorChannelFreqResponse` when $\forall j, 0 < \omega_{c,j}$:
$(\boldsymbol{G}_{\boldsymbol{x} \to x_{F_i}}(i\omega))_{0,j} =
(i\omega + \omega_{c,i})^{-1} V_{i,j}$. -/
@[simp, grind =]
theorem actuatorChannelFreqResponse_apply [Fintype n_u] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ j, 0 < ω_c j) (V : Matrix n_u n_x ℝ) (i : n_u) (ω : ℝ)
    (r : Fin 1) (j : n_x) :
    actuatorChannelFreqResponse ω_c V i ω r j =
      (Complex.I * (ω : ℂ) + (ω_c i : ℂ))⁻¹ * (V i j : ℂ) := by
  have hs : ∀ k : n_u, Complex.I * (ω : ℂ) + (ω_c k : ℂ) ≠ 0 := by
    intro k h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [hω k]
  have hres :
      (Complex.I * (ω : ℂ)) • (1 : Matrix n_u n_u ℂ) -
          (-diagonal ω_c).map (algebraMap ℝ ℂ) =
        diagonal (fun k ↦ Complex.I * (ω : ℂ) + (ω_c k : ℂ)) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hinv :
      (diagonal (fun k ↦ Complex.I * (ω : ℂ) + (ω_c k : ℂ)))⁻¹ =
        diagonal (fun k ↦ (Complex.I * (ω : ℂ) + (ω_c k : ℂ))⁻¹) := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (hs a)]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
  rw [actuatorChannelFreqResponse_def, Matrix.freqResponseMatrix_def,
    Matrix.transferMatrix_def, hres, hinv]
  simp [Matrix.mul_apply, diagonal_apply, apply_ite]

/-- Closed-form $\ell_2$ operator norm of the actuator channel frequency response:
$\|\boldsymbol{G}_{\boldsymbol{x} \to x_{F_i}}(i\omega)\|_2 =
(\omega^2 + \omega_{c,i}^2)^{-1/2} \|\boldsymbol{V}_{i,\cdot}\|_2$. -/
theorem norm_actuatorChannelFreqResponse
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ j, 0 < ω_c j) (V : Matrix n_u n_x ℝ) (i : n_u) (ω : ℝ) :
    ‖actuatorChannelFreqResponse ω_c V i ω‖ =
      (Real.sqrt (ω ^ 2 + (ω_c i) ^ 2))⁻¹ * ‖WithLp.toLp 2 (fun j ↦ V i j)‖ := by
  let M : Matrix (Fin 1) n_x ℂ := actuatorChannelFreqResponse ω_c V i ω
  let c : ℂ := (Complex.I * (ω : ℂ) + (ω_c i : ℂ))⁻¹
  let v : EuclideanSpace ℝ n_x := WithLp.toLp 2 (fun j ↦ V i j)
  have hc_norm : ‖c‖ = (Real.sqrt (ω ^ 2 + (ω_c i) ^ 2))⁻¹ := by
    rw [norm_inv, Complex.norm_eq_sqrt_sq_add_sq]
    congr 2
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, zero_add, Complex.add_im,
      Complex.mul_im, one_mul, add_zero]
    ring
  have hv_norm : ‖v‖ = Real.sqrt (∑ j : n_x, (V i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [v]
  have hlin_norm : ∀ x : EuclideanSpace ℂ n_x,
      ‖M.toEuclideanLin x‖ = ‖c‖ * ‖∑ j : n_x, (V i j : ℂ) * x.ofLp j‖ := by
    intro x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    have h0 : (M.toEuclideanLin x).ofLp 0 = c * ∑ j : n_x, (V i j : ℂ) * x.ofLp j := by
      simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, M,
        actuatorChannelFreqResponse_apply hω, c, Finset.mul_sum, mul_assoc]
    rw [h0, norm_mul]
  suffices hM : ‖M‖ = ‖c‖ * ‖v‖ by
    simpa [M, hc_norm, v] using hM
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖M.toEuclideanLin x‖ ≤ (‖c‖ * ‖v‖) * ‖x‖
    rw [hlin_norm x, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    calc ‖∑ j : n_x, (V i j : ℂ) * x.ofLp j‖
      _ ≤ ∑ j : n_x, ‖(V i j : ℂ) * x.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : n_x, |V i j| * ‖x.ofLp j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ j : n_x, |V i j| ^ 2) * Real.sqrt (∑ j : n_x, ‖x.ofLp j‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖v‖ * ‖x‖ := by
        rw [hv_norm, EuclideanSpace.norm_eq]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ sq_abs _
  · let x₀ : EuclideanSpace ℂ n_x := WithLp.toLp 2 (fun j ↦ (V i j : ℂ))
    have hx₀_norm : ‖x₀‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, hv_norm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x₀]
    have hx₀_app : ‖M.toEuclideanLin x₀‖ = (‖c‖ * ‖v‖) * ‖x₀‖ := by
      rw [hlin_norm x₀, hx₀_norm]
      have hsum : ∑ j : n_x, (V i j : ℂ) * x₀.ofLp j = ((∑ j : n_x, (V i j) ^ 2 : ℝ) : ℂ) := by
        simp [x₀, sq]
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
        ← Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), ← hv_norm, sq]
      ring
    by_cases hv0 : ‖v‖ = 0
    · simp [hv0, norm_nonneg M]
    · have hx₀_pos : 0 < ‖x₀‖ := by
        rw [hx₀_norm]
        exact lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hle :=
        ContinuousLinearMap.le_opNorm ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x₀
      rw [← Matrix.l2_opNorm_def] at hle
      change ‖M.toEuclideanLin x₀‖ ≤ ‖M‖ * ‖x₀‖ at hle
      rw [hx₀_app] at hle
      exact le_of_mul_le_mul_right hle hx₀_pos

/-- At zero frequency $\omega = 0$, the $\ell_2$ operator norm of the actuator channel frequency
response equals the Euclidean norm of the $i$-th row of the recovered feedback gain matrix
$\boldsymbol{K} = \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$. -/
theorem norm_actuatorChannelFreqResponse_zero
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ j, 0 < ω_c j) (V : Matrix n_u n_x ℝ) (i : n_u) :
    ‖actuatorChannelFreqResponse ω_c V i 0‖ =
      ‖WithLp.toLp 2 (fun j ↦ recoverGainMatrix ω_c V i j)‖ := by
  rw [norm_actuatorChannelFreqResponse hω V i 0]
  have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + (ω_c i) ^ 2) = ω_c i := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (hω i).le]
  have hrow : WithLp.toLp 2 (fun j ↦ recoverGainMatrix ω_c V i j) =
      (ω_c i)⁻¹ • WithLp.toLp 2 (fun j ↦ V i j) := by
    ext j
    simp [recoverGainMatrix_apply (fun k ↦ (hω k).ne')]
  rw [hsqrt, hrow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hω i).le)]

/-- The $\mathcal{H}_\infty$ norm of the actuator channel frequency response from $\boldsymbol{x}$
to $x_{F_i}$ equals its DC gain $\|\boldsymbol{K}_{i,\cdot}\|_2$. -/
theorem actuatorChannelFreqResponse_hInftyNorm_eq_dcGain
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ j, 0 < ω_c j) (V : Matrix n_u n_x ℝ) (i : n_u) :
    RobustControl.hInftyNorm (actuatorChannelFreqResponse ω_c V i) =
      ‖WithLp.toLp 2 (fun j ↦ recoverGainMatrix ω_c V i j)‖ := by
  let γ : ℝ := ‖WithLp.toLp 2 (fun j ↦ recoverGainMatrix ω_c V i j)‖
  have hbound : ∀ ω : ℝ, ‖actuatorChannelFreqResponse ω_c V i ω‖ ≤ γ := by
    intro ω
    change ‖actuatorChannelFreqResponse ω_c V i ω‖ ≤
      ‖WithLp.toLp 2 (fun j ↦ recoverGainMatrix ω_c V i j)‖
    rw [← norm_actuatorChannelFreqResponse_zero hω V i,
      norm_actuatorChannelFreqResponse hω V i ω, norm_actuatorChannelFreqResponse hω V i 0]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsqrt0 : Real.sqrt ((0 : ℝ) ^ 2 + (ω_c i) ^ 2) = ω_c i := by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (hω i).le]
    rw [hsqrt0]
    refine inv_anti₀ (hω i) ?_
    calc ω_c i = Real.sqrt ((ω_c i) ^ 2) := (Real.sqrt_sq (hω i).le).symm
      _ ≤ Real.sqrt (ω ^ 2 + (ω_c i) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ω])
  have hbd : BddAbove (Set.range fun ω ↦ ‖actuatorChannelFreqResponse ω_c V i ω‖) :=
    ⟨γ, Set.forall_mem_range.mpr hbound⟩
  apply le_antisymm
  · exact (RobustControl.hInftyNorm_le_iff hbd (norm_nonneg _)).mpr hbound
  · change ‖WithLp.toLp 2 (fun j ↦ recoverGainMatrix ω_c V i j)‖ ≤
      RobustControl.hInftyNorm (actuatorChannelFreqResponse ω_c V i)
    rw [← norm_actuatorChannelFreqResponse_zero hω V i]
    exact RobustControl.norm_le_hInftyNorm hbd 0

end ActuatorChannelGain

end Papers.arxiv_2403_01333
