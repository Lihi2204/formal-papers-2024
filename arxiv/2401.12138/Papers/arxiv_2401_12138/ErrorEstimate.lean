/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.ErrorDecomposition

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A Priori Error Estimation for Gradient-Preserving Operator Inference

Formalization of the integrated Grönwall a priori error estimates in Section 4 (`\label{sec:err}`,
lines 775–792 and 864–926) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang,
*Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with
Gradient Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).
Euclidean Lipschitz bridges, error definitions, and pointwise differential bounds live in
`Papers.«arxiv-2401.12138».ErrorDecomposition`; Section 4 counterexamples and witnesses live in
`Papers.«arxiv-2401.12138».ErrorEstimateWitnesses`.

## Main declarations

- **A priori error bounds**:
  `Papers.«arxiv-2401.12138».qNorm_one_reducedErrorTheta_le`,
  `Papers.«arxiv-2401.12138».qNormSq_one_reducedErrorTheta_le`,
  `Papers.«arxiv-2401.12138».integral_qNormSq_one_romApproxError_le_refined`,
  `Papers.«arxiv-2401.12138».integral_qNormSq_one_romApproxError_le`,
  `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le_refined`,
  `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le`,
  `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le_of_one_le`,
  `Papers.«arxiv-2401.12138».integral_qNormSq_one_romApproxError_le_proj_refined`,
  `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le_proj`,
  `Papers.«arxiv-2401.12138».gpOpInf_integral_qNormSq_one_romApproxError_le`,
  `Papers.«arxiv-2401.12138».gpOpInf_integral_qNormSq_one_romApproxError_le_proj`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:err}` (lines 775–926),
  strictly before `\end{document}`:
  - Main bound `\label{thm:1}`, `\eqref{eq:error_bound}` (L775–792, L864–903):
    `Papers.«arxiv-2401.12138».qNorm_one_reducedErrorTheta_le`,
    `Papers.«arxiv-2401.12138».qNormSq_one_reducedErrorTheta_le`,
    `Papers.«arxiv-2401.12138».integral_qNormSq_one_romApproxError_le_refined`,
    `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le`,
    `Papers.«arxiv-2401.12138».gpOpInf_integral_qNormSq_one_romApproxError_le`,
    `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le_of_one_le`.
  - Projected-snapshot remark `\eqref{eq:F2}` (L918–925):
    `Papers.«arxiv-2401.12138».integral_qNormSq_one_romApproxError_le_proj_refined`,
    `Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le_proj`,
    `Papers.«arxiv-2401.12138».gpOpInf_integral_qNormSq_one_romApproxError_le_proj`.

## Formalization notes

- **Leading coefficient in Theorem `\label{thm:1}` (`manuscript_R1.tex`, L788)**:
  L788 writes $C(T) = \max\{1 + C_2^2, 2\} T \alpha(T)$, whereas L899 derives
  $(1 + C_2^2 T \alpha(T))$ and $2 T \alpha(T)$. For $T \alpha(T) < 1$,
  $\max\{1 + C_2^2, 2\} T \alpha(T) < 1 + C_2^2 T \alpha(T)$ (and can be $< 1$), violating
  `\eqref{eq:error_bound}` (`Papers.«arxiv-2401.12138».thm1_literal_coeff_counterexample_fin_two`
  at $T = 1/4$). Using `Papers.«arxiv-2401.12138».errorBoundCoeff C₁ C₂ T`
  $= \max\{1 + C_2^2 T \alpha(T), 2 T \alpha(T)\}$ holds for all $T \ge 0$
  (`Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le`), and the literal
  expression holds when $1 \le T \alpha(T)$
  (`Papers.«arxiv-2401.12138».fom_integral_qNormSq_one_romApproxError_le_of_one_le`).
- **Projected-snapshot remark `\eqref{eq:F2}` (L924)**: Evaluating $\nabla_{\mathbf{y}} H$ at
  $\mathbf{\Phi}\mathbf{\Phi}^{\mathsf{T}}\mathbf{y}$ eliminates `\eqref{eq:err_proju}`, yielding
  coefficients $1$ and $T \alpha(T)$
  (`Papers.«arxiv-2401.12138».integral_qNormSq_one_romApproxError_le_proj_refined`).
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Integrated A Priori Error Bounds -/

section ErrorHelpers

private lemma continuousOn_mulVec {m₁ m₂ : Type*} [Fintype m₂]
    (M : Matrix m₁ m₂ ℝ) {f : ℝ → m₂ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ M *ᵥ f t) s := by
  simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
    (Dynamics.mulVecCLM M).continuous.comp_continuousOn hf

private lemma continuousOn_qNorm_one {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → m → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Matrix.qNorm (1 : Matrix m m ℝ) (f t)) s := by
  simpa only [Matrix.qNorm_def, Matrix.qNormSq_one] using
    (Dynamics.continuousOn_dotProduct hf hf).sqrt

private lemma continuousOn_qNormSq_one {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → m → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Matrix.qNormSq (1 : Matrix m m ℝ) (f t)) s := by
  simpa only [Matrix.qNormSq_one] using Dynamics.continuousOn_dotProduct hf hf

private lemma continuousOn_projErrorRho {n r : Type*} [Fintype n] [Fintype r]
    {Phi : Matrix n r ℝ} {y : ℝ → n → ℝ} {s : Set ℝ} (hy : ContinuousOn y s) :
    ContinuousOn (fun t ↦ projErrorRho Phi (y t)) s := by
  have heq : (fun t ↦ projErrorRho Phi (y t)) = y - fun t ↦ (Phi * Phiᵀ) *ᵥ y t :=
    funext fun t ↦ projErrorRho_def Phi (y t)
  rw [heq]; exact hy.sub (continuousOn_mulVec (Phi * Phiᵀ) hy)

private lemma continuousOn_dataErrorZeta {n : Type*} {y' Dt_y : ℝ → n → ℝ} {s : Set ℝ}
    (hy' : ContinuousOn y' s) (hDt : ContinuousOn Dt_y s) :
    ContinuousOn (fun t ↦ dataErrorZeta (y' t) (Dt_y t)) s := by
  have heq : (fun t ↦ dataErrorZeta (y' t) (Dt_y t)) = y' - Dt_y :=
    funext fun t ↦ dataErrorZeta_def (y' t) (Dt_y t)
  rw [heq]; exact hy'.sub hDt

private lemma continuousOn_optErrorEta {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {Dt_y y : ℝ → n → ℝ} {s : Set ℝ} (hDt : ContinuousOn Dt_y s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t ↦ optErrorEta Phi Dr gradH (Dt_y t) (y t)) s := by
  have heq : (fun t ↦ optErrorEta Phi Dr gradH (Dt_y t) (y t)) =
      (fun t ↦ Phiᵀ *ᵥ Dt_y t) - fun t ↦ (Dr * Phiᵀ) *ᵥ gradH (y t) := by
    ext t i; simp [optErrorEta_apply, mulVec_mulVec]
  rw [heq]
  exact (continuousOn_mulVec Phiᵀ hDt).sub
    (continuousOn_mulVec (Dr * Phiᵀ) ((continuous_of_isQLipschitz_one hgrad).comp_continuousOn hy))

private lemma continuousOn_optErrorEtaProj {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {Dt_y y : ℝ → n → ℝ} {s : Set ℝ} (hDt : ContinuousOn Dt_y s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t ↦ optErrorEtaProj Phi Dr gradH (Dt_y t) (y t)) s := by
  simpa only [optErrorEtaProj_eq_optErrorEta] using
    continuousOn_optErrorEta Phi Dr hgrad hDt (continuousOn_mulVec (Phi * Phiᵀ) hy)

private lemma continuousOn_reducedErrorTheta {n r : Type*} [Fintype n] [Fintype r]
    {Phi : Matrix n r ℝ} {y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {s : Set ℝ}
    (hy : ContinuousOn y s) (hyr : ContinuousOn yr s) :
    ContinuousOn (fun t ↦ reducedErrorTheta Phi (y t) (yr t)) s := by
  have heq : (fun t ↦ reducedErrorTheta Phi (y t) (yr t)) =
      (fun t ↦ (Phi * Phiᵀ) *ᵥ y t) - fun t ↦ Phi *ᵥ yr t :=
    funext fun t ↦ reducedErrorTheta_def Phi (y t) (yr t)
  rw [heq]; exact (continuousOn_mulVec (Phi * Phiᵀ) hy).sub (continuousOn_mulVec Phi hyr)

private lemma continuousOn_fomRhs {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH) {y : ℝ → n → ℝ} {s : Set ℝ}
    (hy : ContinuousOn y s) : ContinuousOn (fun τ ↦ fomRhs D gradH (y τ)) s := by
  have heq : (fun τ ↦ fomRhs D gradH (y τ)) = fun τ ↦ D *ᵥ gradH (y τ) :=
    funext fun τ ↦ fomRhs_def D gradH (y τ)
  rw [heq]
  exact continuousOn_mulVec D ((continuous_of_isQLipschitz_one hgrad).comp_continuousOn hy)

private lemma integral_qNormSq_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (f : ℝ → m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix m m ℝ) (f t) :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _

private lemma integral_Icc_mono_of_nonneg {f : ℝ → ℝ} {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf_int : IntervalIntegrable f volume 0 T) (hf_nn : ∀ τ, 0 ≤ f τ) :
    ∫ τ in (0 : ℝ)..t, f τ ≤ ∫ τ in (0 : ℝ)..T, f τ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc ⟨ht0, htT⟩)))
    (hf_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨ht0, htT⟩) Set.right_mem_uIcc))
  have htail : 0 ≤ ∫ τ in t..T, f τ := intervalIntegral.integral_nonneg htT fun τ _ ↦ hf_nn τ
  linarith

private lemma qNormSq_reducedErrorTheta_bound {n : Type*} [Fintype n] [DecidableEq n]
    {e e' : ℝ → n → ℝ} {b : ℝ → ℝ} {α t T R : ℝ} (ht : t ∈ Set.Icc 0 T) (he0 : e 0 = 0)
    (he : ∀ τ ∈ Set.Icc 0 t, HasDerivAt e (e' τ) τ) (hb : ContinuousOn b (Set.Icc 0 t))
    (hb_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ b τ)
    (hdiff : ∀ τ ∈ Set.Icc 0 t, dotProduct (e τ) (e' τ) ≤
      α * Matrix.qNormSq (1 : Matrix n n ℝ) (e τ) + Matrix.qNorm (1 : Matrix n n ℝ) (e τ) * b τ)
    (hR : 0 ≤ R) (hb2 : ∫ τ in (0 : ℝ)..t, b τ ^ 2 ≤ 2 * R) :
    Matrix.qNormSq (1 : Matrix n n ℝ) (e t) ≤ errorBoundAlpha α T * R := by
  have hgron := Matrix.qNorm_one_le_gronwall_of_dotProduct_deriv_le ht.1 he hb hb_nn hdiff
  rw [he0, Matrix.qNorm_zero, mul_zero, zero_add] at hgron
  have hexp_c : ContinuousOn (fun τ ↦ Real.exp (α * (t - τ))) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hcs := Matrix.intervalIntegral_mul_le_sqrt_mul_sqrt ht.1 hexp_c hb
  have hsq : Matrix.qNormSq (1 : Matrix n n ℝ) (e t) ≤
      Matrix.gronwallCAlpha α t * ∫ τ in (0 : ℝ)..t, b τ ^ 2 := by
    have h1 := (sq_le_sq₀ (Matrix.qNorm_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (hgron.trans hcs)
    rw [Matrix.qNorm_sq Matrix.PosDef.one.posSemidef, mul_pow,
      Real.sq_sqrt (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _),
      ← Matrix.gronwallCAlpha_eq_integral_sq] at h1
    exact h1
  have hα : 2 * Matrix.gronwallCAlpha α t ≤ errorBoundAlpha α T := by
    rw [← errorBoundAlpha_def]; exact errorBoundAlpha_mono α ht.2
  calc Matrix.qNormSq (1 : Matrix n n ℝ) (e t)
      ≤ Matrix.gronwallCAlpha α t * ∫ τ in (0 : ℝ)..t, b τ ^ 2 := hsq
    _ ≤ Matrix.gronwallCAlpha α t * (2 * R) :=
        mul_le_mul_of_nonneg_left hb2 (Matrix.gronwallCAlpha_nonneg α ht.1)
    _ = (2 * Matrix.gronwallCAlpha α t) * R := by ring
    _ ≤ errorBoundAlpha α T * R := mul_le_mul_of_nonneg_right hα hR

private lemma integral_add_sq_le_two_mul {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {f : ℝ → m₁ → ℝ} {g : ℝ → m₂ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∫ τ in (0 : ℝ)..T,
        (Matrix.qNorm (1 : Matrix m₁ m₁ ℝ) (f τ) + Matrix.qNorm (1 : Matrix m₂ m₂ ℝ) (g τ)) ^ 2 ≤
      2 * ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix m₁ m₁ ℝ) (f t)) +
        ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix m₂ m₂ ℝ) (g t)) := by
  have hf2 := continuousOn_qNormSq_one hf
  have hg2 := continuousOn_qNormSq_one hg
  have hfg : ContinuousOn (fun t ↦
      (Matrix.qNorm (1 : Matrix m₁ m₁ ℝ) (f t) + Matrix.qNorm (1 : Matrix m₂ m₂ ℝ) (g t)) ^ 2)
      (Set.Icc 0 T) := ((continuousOn_qNorm_one hf).add (continuousOn_qNorm_one hg)).pow 2
  have hpt : ∀ τ ∈ Set.Icc 0 T,
      (Matrix.qNorm (1 : Matrix m₁ m₁ ℝ) (f τ) + Matrix.qNorm (1 : Matrix m₂ m₂ ℝ) (g τ)) ^ 2 ≤
        2 * Matrix.qNormSq (1 : Matrix m₁ m₁ ℝ) (f τ) +
          2 * Matrix.qNormSq (1 : Matrix m₂ m₂ ℝ) (g τ) := fun τ _ ↦ by
    rw [← Matrix.qNorm_sq Matrix.PosDef.one.posSemidef (f τ),
      ← Matrix.qNorm_sq Matrix.PosDef.one.posSemidef (g τ)]
    nlinarith [sq_nonneg (Matrix.qNorm (1 : Matrix m₁ m₁ ℝ) (f τ) -
      Matrix.qNorm (1 : Matrix m₂ m₂ ℝ) (g τ))]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hT
    (hfg.intervalIntegrable_of_Icc hT)
    (((hf2.const_mul 2).intervalIntegrable_of_Icc hT).add
      ((hg2.const_mul 2).intervalIntegrable_of_Icc hT)) hpt
  rw [intervalIntegral.integral_add ((hf2.const_mul 2).intervalIntegrable_of_Icc hT)
      ((hg2.const_mul 2).intervalIntegrable_of_Icc hT),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  linarith

private lemma integral_romApproxError_eq_add {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {y : ℝ → n → ℝ} {yr : ℝ → r → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hy : ContinuousOn y (Set.Icc 0 T)) (hyr : ContinuousOn yr (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) =
      (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
        ∫ t in (0 : ℝ)..T,
          Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)) := by
  have hρ_c : ContinuousOn (fun t ↦ Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t)))
      (Set.Icc 0 T) := continuousOn_qNormSq_one (continuousOn_projErrorRho hy)
  have hθ_c : ContinuousOn
      (fun t ↦ Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)))
      (Set.Icc 0 T) := continuousOn_qNormSq_one (continuousOn_reducedErrorTheta hy hyr)
  have hadd := intervalIntegral.integral_add (μ := volume)
    (hρ_c.intervalIntegrable_of_Icc hT) (hθ_c.intervalIntegrable_of_Icc hT)
  rw [← hadd]
  exact intervalIntegral.integral_congr fun t _ ↦ qNormSq_one_romApproxError hPhi (y t) (yr t)

private lemma integral_reducedErrorTheta_le_of_pointwise {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] {Phi : Matrix n r ℝ} {y : ℝ → n → ℝ} {yr : ℝ → r → ℝ}
    {T R : ℝ} (hT : 0 ≤ T) (hy : ContinuousOn y (Set.Icc 0 T)) (hyr : ContinuousOn yr (Set.Icc 0 T))
    (hpt : ∀ t ∈ Set.Icc 0 T,
      Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)) ≤ R) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)) ≤
      T * R := by
  have hθ_c : ContinuousOn
      (fun t ↦ Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)))
      (Set.Icc 0 T) := continuousOn_qNormSq_one (continuousOn_reducedErrorTheta hy hyr)
  have hint := intervalIntegral.integral_mono_on (μ := volume) hT
    (hθ_c.intervalIntegrable_of_Icc hT) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  exact hint

end ErrorHelpers

section ErrorBounds

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- Pointwise Gronwall bound on `‖θ(t)‖₂` over `[0, t]` when `y_r(0) = Φᵀ y(0)`. -/
theorem qNorm_one_reducedErrorTheta_le {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y y' Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ τ ∈ Set.Icc 0 t, HasDerivAt y (y' τ) τ) (hy' : ContinuousOn y' (Set.Icc 0 t))
    (hyr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 t))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 t)) :
    Matrix.qNorm (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)) ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (errorConstC1 Phi Dr gradH * (t - τ)) *
        (errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi (y τ)) +
          Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
          Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))) := by
  have hy_c : ContinuousOn y (Set.Icc 0 t) := fun τ hτ ↦ (hy τ hτ).continuousAt.continuousWithinAt
  let b : ℝ → ℝ := fun τ ↦
    errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi (y τ)) +
      Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
      Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))
  have hb_c : ContinuousOn b (Set.Icc 0 t) :=
    ((continuousOn_const.mul (continuousOn_qNorm_one (continuousOn_projErrorRho hy_c))).add
      (continuousOn_qNorm_one (continuousOn_dataErrorZeta hy' hDt))).add
      (continuousOn_qNorm_one (continuousOn_optErrorEta Phi Dr hgrad hDt hy_c))
  have hb_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ b τ := fun τ _ ↦
    add_nonneg (add_nonneg (mul_nonneg (errorConstC2_nonneg _ _ _) (Matrix.qNorm_nonneg _ _))
      (Matrix.qNorm_nonneg _ _)) (Matrix.qNorm_nonneg _ _)
  have hθ0 : reducedErrorTheta Phi (y 0) (yr 0) = 0 := by rw [hy0, reducedErrorTheta_proj_initial]
  have hgron := Matrix.qNorm_one_le_gronwall_of_dotProduct_deriv_le ht
    (fun τ hτ ↦ hasDerivAt_reducedErrorTheta Phi Dr gradH (hy τ hτ)
      ((isGradientFOMTrajectoryOn_iff).mp hyr τ hτ))
    hb_c hb_nn (fun τ _ ↦ dotProduct_reducedErrorTheta_deriv_le hPhi Dr hgrad
      (y' τ) (Dt_y τ) (y τ) (yr τ))
  simpa only [hθ0, Matrix.qNorm_zero, mul_zero, zero_add] using hgron

/-- Pointwise squared-norm bound on `‖θ(t)‖₂²` for `t ∈ [0, T]`. -/
theorem qNormSq_one_reducedErrorTheta_le {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y y' Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {t T : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y (y' τ) τ) (hy' : ContinuousOn y' (Set.Icc 0 T))
    (hyr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)) ≤
      errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
        (errorConstC2 Phi Dr gradH ^ 2 *
            (∫ τ in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y τ))) +
          ∫ τ in (0 : ℝ)..T,
            (Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
              Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))) ^ 2) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hy_c : ContinuousOn y (Set.Icc 0 T) := fun τ hτ ↦ (hy τ hτ).continuousAt.continuousWithinAt
  have hρ_c : ContinuousOn (fun τ ↦ Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y τ)))
      (Set.Icc 0 T) := continuousOn_qNormSq_one (continuousOn_projErrorRho hy_c)
  have hζη_c := (continuousOn_qNorm_one (continuousOn_dataErrorZeta hy' hDt)).add
    (continuousOn_qNorm_one (continuousOn_optErrorEta Phi Dr hgrad hDt hy_c))
  let b : ℝ → ℝ := fun τ ↦
    errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi (y τ)) +
      Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
      Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))
  have hb_c : ContinuousOn b (Set.Icc 0 T) :=
    ((continuousOn_const.mul (continuousOn_qNorm_one (continuousOn_projErrorRho hy_c))).add
      (continuousOn_qNorm_one (continuousOn_dataErrorZeta hy' hDt))).add
      (continuousOn_qNorm_one (continuousOn_optErrorEta Phi Dr hgrad hDt hy_c))
  have hb_nn : ∀ τ ∈ Set.Icc 0 T, 0 ≤ b τ := fun τ _ ↦
    add_nonneg (add_nonneg (mul_nonneg (errorConstC2_nonneg _ _ _) (Matrix.qNorm_nonneg _ _))
      (Matrix.qNorm_nonneg _ _)) (Matrix.qNorm_nonneg _ _)
  have hb2_le : ∫ τ in (0 : ℝ)..t, b τ ^ 2 ≤
      2 * (errorConstC2 Phi Dr gradH ^ 2 *
          (∫ τ in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y τ))) +
        ∫ τ in (0 : ℝ)..T,
          (Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
            Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))) ^ 2) := by
    have hpt : ∀ τ ∈ Set.Icc 0 T, b τ ^ 2 ≤
        2 * (errorConstC2 Phi Dr gradH ^ 2 *
          Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y τ))) +
          2 * (Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
            Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))) ^ 2 := by
      intro τ _
      set A := errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi (y τ))
      set B := Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
        Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))
      have hb_eq : b τ = A + B := by dsimp only [b, A, B]; ring
      have hA2 : A ^ 2 = errorConstC2 Phi Dr gradH ^ 2 *
          Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y τ)) := by
        dsimp only [A]; rw [mul_pow, Matrix.qNorm_sq Matrix.PosDef.one.posSemidef]
      rw [hb_eq, ← hA2]; nlinarith [sq_nonneg (A - B)]
    have hb2_int : IntervalIntegrable (fun τ ↦ b τ ^ 2) volume 0 T :=
      (hb_c.pow 2).intervalIntegrable_of_Icc hT
    have hmono1 := integral_Icc_mono_of_nonneg ht.1 ht.2 hb2_int (fun _ ↦ sq_nonneg _)
    have hr1 : IntervalIntegrable (fun τ ↦
        2 * (errorConstC2 Phi Dr gradH ^ 2 *
          Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y τ)))) volume 0 T :=
      ((hρ_c.const_mul (errorConstC2 Phi Dr gradH ^ 2)).const_mul 2).intervalIntegrable_of_Icc hT
    have hr2 : IntervalIntegrable (fun τ ↦
        2 * (Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
          Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y τ) (y τ))) ^ 2)
        volume 0 T :=
      ((hζη_c.pow 2).const_mul 2).intervalIntegrable_of_Icc hT
    have hmono2 := intervalIntegral.integral_mono_on (μ := volume) hT hb2_int (hr1.add hr2) hpt
    rw [intervalIntegral.integral_add hr1 hr2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono2
    linarith
  exact qNormSq_reducedErrorTheta_bound ht (by rw [hy0, reducedErrorTheta_proj_initial])
    (fun τ hτ ↦ hasDerivAt_reducedErrorTheta Phi Dr gradH (hy τ (hsub hτ))
      ((isGradientFOMTrajectoryOn_iff).mp hyr τ (hsub hτ)))
    (hb_c.mono hsub) (fun τ hτ ↦ hb_nn τ (hsub hτ))
    (fun τ _ ↦ dotProduct_reducedErrorTheta_deriv_le hPhi Dr hgrad (y' τ) (Dt_y τ) (y τ) (yr τ))
    (add_nonneg (mul_nonneg (sq_nonneg _) (integral_qNormSq_nonneg _ hT))
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
    hb2_le

/-- Refined two-coefficient integrated error bound on `[0, T]`:
`∫₀ᵀ ‖e‖₂² ≤ (1 + C₂² T α(T)) ∫₀ᵀ ‖ρ‖₂² + 2 T α(T) (∫₀ᵀ ‖ζ‖₂² + ∫₀ᵀ ‖η‖₂²)`. -/
theorem integral_qNormSq_one_romApproxError_le_refined {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y y' Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y (y' τ) τ) (hy' : ContinuousOn y' (Set.Icc 0 T))
    (hyr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      (1 + errorConstC2 Phi Dr gradH ^ 2 * T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) *
          (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
        2 * T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (y' t) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEta Phi Dr gradH (Dt_y t) (y t))) := by
  have hy_c : ContinuousOn y (Set.Icc 0 T) := fun τ hτ ↦ (hy τ hτ).continuousAt.continuousWithinAt
  have hθ_int := integral_reducedErrorTheta_le_of_pointwise hT hy_c hyr.continuousOn
    (fun t ht ↦ qNormSq_one_reducedErrorTheta_le hPhi hgrad ht hy hy' hyr hy0 hDt)
  have hζη_int := integral_add_sq_le_two_mul hT (continuousOn_dataErrorZeta hy' hDt)
    (continuousOn_optErrorEta Phi Dr hgrad hDt hy_c)
  have he_eq := integral_romApproxError_eq_add hPhi hT hy_c hyr.continuousOn
  have hmul := mul_le_mul_of_nonneg_left hζη_int
    (mul_nonneg hT (errorBoundAlpha_nonneg (errorConstC1 Phi Dr gradH) hT))
  linarith

/-- General a priori error bound for differentiable curves `y` and GP-OpInf ROM trajectories
`yr` with `yr 0 = Φᵀ y 0`. -/
theorem integral_qNormSq_one_romApproxError_le {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y y' Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y (y' τ) τ) (hy' : ContinuousOn y' (Set.Icc 0 T))
    (hyr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
        ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (y' t) (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr gradH (Dt_y t) (y t))) := by
  have href := integral_qNormSq_one_romApproxError_le_refined hPhi hgrad hT hy hy' hyr hy0 hDt
  have hIρ := integral_qNormSq_nonneg (fun t ↦ projErrorRho Phi (y t)) hT
  have hIζ := integral_qNormSq_nonneg (fun t ↦ dataErrorZeta (y' t) (Dt_y t)) hT
  have hIη := integral_qNormSq_nonneg (fun t ↦ optErrorEta Phi Dr gradH (Dt_y t) (y t)) hT
  have hc1 := mul_le_mul_of_nonneg_right
    (one_add_le_errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T) hIρ
  have hc2 := mul_le_mul_of_nonneg_right
    (two_mul_le_errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T)
    (add_nonneg hIζ hIη)
  linarith

/-- Refined two-coefficient a priori error bound for a gradient-structured FOM trajectory `y`
and GP-OpInf ROM trajectory `yr` on `[0, T]`. -/
theorem fom_integral_qNormSq_one_romApproxError_le_refined {D : Matrix n n ℝ}
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T))
    (htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      (1 + errorConstC2 Phi Dr gradH ^ 2 * T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) *
          (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
        2 * T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEta Phi Dr gradH (Dt_y t) (y t))) :=
  integral_qNormSq_one_romApproxError_le_refined hPhi hgrad hT
    (fun τ hτ ↦ by simpa only [fomRhs_def] using (isGradientFOMTrajectoryOn_iff).mp htrajY τ hτ)
    (continuousOn_fomRhs D hgrad htrajY.continuousOn) htrajYr hy0 hDt

/-- A priori error bound for a gradient-structured FOM trajectory `y` and GP-OpInf ROM
trajectory `yr` on `[0, T]` with `yr 0 = Φᵀ y 0`. -/
theorem fom_integral_qNormSq_one_romApproxError_le {D : Matrix n n ℝ}
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T))
    (htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
        ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr gradH (Dt_y t) (y t))) :=
  integral_qNormSq_one_romApproxError_le hPhi hgrad hT
    (fun τ hτ ↦ by simpa only [fomRhs_def] using (isGradientFOMTrajectoryOn_iff).mp htrajY τ hτ)
    (continuousOn_fomRhs D hgrad htrajY.continuousOn) htrajYr hy0 hDt

/-- Conditional bound showing the pooled coefficient `max (1 + C₂²) 2 * T * α(T)` holds
whenever `1 ≤ T * α(T)`. -/
theorem fom_integral_qNormSq_one_romApproxError_le_of_one_le {D : Matrix n n ℝ}
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hTA : 1 ≤ T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T)
    (htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T))
    (htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      max (1 + errorConstC2 Phi Dr gradH ^ 2) 2 * T *
          errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
        ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr gradH (Dt_y t) (y t))) := by
  have hmain := fom_integral_qNormSq_one_romApproxError_le hPhi hgrad hT htrajY htrajYr hy0 hDt
  have hlit := errorBoundCoeff_le_paper_literal (errorConstC1 Phi Dr gradH)
    (errorConstC2 Phi Dr gradH) hT hTA
  exact hmain.trans (mul_le_mul_of_nonneg_right hlit (add_nonneg
    (add_nonneg (integral_qNormSq_nonneg (fun t ↦ projErrorRho Phi (y t)) hT)
      (integral_qNormSq_nonneg (fun t ↦ dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t)) hT))
    (integral_qNormSq_nonneg (fun t ↦ optErrorEta Phi Dr gradH (Dt_y t) (y t)) hT)))

/-- Refined a priori error bound for projected-snapshot gradient data:
`∫₀ᵀ ‖e‖₂² ≤ ∫₀ᵀ ‖ρ‖₂² + T α(T) (∫₀ᵀ ‖ζ‖₂² + ∫₀ᵀ ‖η_proj‖₂²)`. -/
theorem integral_qNormSq_one_romApproxError_le_proj_refined {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y y' Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y (y' τ) τ) (hy' : ContinuousOn y' (Set.Icc 0 T))
    (hyr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
        T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (y' t) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) := by
  have hy_c : ContinuousOn y (Set.Icc 0 T) := fun τ hτ ↦ (hy τ hτ).continuousAt.continuousWithinAt
  let b : ℝ → ℝ := fun τ ↦
    Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ)) +
      Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEtaProj Phi Dr gradH (Dt_y τ) (y τ))
  have hb_c : ContinuousOn b (Set.Icc 0 T) :=
    (continuousOn_qNorm_one (continuousOn_dataErrorZeta hy' hDt)).add
      (continuousOn_qNorm_one (continuousOn_optErrorEtaProj Phi Dr hgrad hDt hy_c))
  have hb_nn : ∀ τ ∈ Set.Icc 0 T, 0 ≤ b τ := fun τ _ ↦
    add_nonneg (Matrix.qNorm_nonneg _ _) (Matrix.qNorm_nonneg _ _)
  have hζη_int := integral_add_sq_le_two_mul hT (continuousOn_dataErrorZeta hy' hDt)
    (continuousOn_optErrorEtaProj Phi Dr hgrad hDt hy_c)
  have hpt : ∀ t ∈ Set.Icc 0 T,
      Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y t) (yr t)) ≤
        errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
          ((∫ τ in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (y' τ) (Dt_y τ))) +
            ∫ τ in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y τ) (y τ))) := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hmono := integral_Icc_mono_of_nonneg ht.1 ht.2
      ((hb_c.pow 2).intervalIntegrable_of_Icc hT) (fun _ ↦ sq_nonneg _)
    exact qNormSq_reducedErrorTheta_bound ht (by rw [hy0, reducedErrorTheta_proj_initial])
      (fun τ hτ ↦ hasDerivAt_reducedErrorTheta Phi Dr gradH (hy τ (hsub hτ))
        ((isGradientFOMTrajectoryOn_iff).mp hyr τ (hsub hτ)))
      (hb_c.mono hsub) (fun τ hτ ↦ hb_nn τ (hsub hτ))
      (fun τ _ ↦ dotProduct_reducedErrorTheta_deriv_le_proj hPhi Dr hgrad
        (y' τ) (Dt_y τ) (y τ) (yr τ))
      (add_nonneg (integral_qNormSq_nonneg (fun τ ↦ dataErrorZeta (y' τ) (Dt_y τ)) hT)
        (integral_qNormSq_nonneg (fun τ ↦ optErrorEtaProj Phi Dr gradH (Dt_y τ) (y τ)) hT))
      (hmono.trans hζη_int)
  have hθ_int := integral_reducedErrorTheta_le_of_pointwise hT hy_c hyr.continuousOn hpt
  have he_eq := integral_romApproxError_eq_add hPhi hT hy_c hyr.continuousOn
  linarith

/-- FOM specialization for projected-snapshot gradient data: both the sharp bound
`max 1 (T α(T))` and the unified `errorBoundCoeff` bound hold. -/
theorem fom_integral_qNormSq_one_romApproxError_le_proj {D : Matrix n n ℝ}
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T))
    (htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
        max 1 (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) *
          ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) ∧
      ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
        errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) := by
  have href := integral_qNormSq_one_romApproxError_le_proj_refined hPhi hgrad hT
    (fun τ hτ ↦ by simpa only [fomRhs_def] using (isGradientFOMTrajectoryOn_iff).mp htrajY τ hτ)
    (continuousOn_fomRhs D hgrad htrajY.continuousOn) htrajYr hy0 hDt
  have hIρ := integral_qNormSq_nonneg (fun t ↦ projErrorRho Phi (y t)) hT
  have hIζ := integral_qNormSq_nonneg (fun t ↦ dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t)) hT
  have hIη := integral_qNormSq_nonneg (fun t ↦ optErrorEtaProj Phi Dr gradH (Dt_y t) (y t)) hT
  have ha := mul_le_mul_of_nonneg_right
    (le_max_left (1 : ℝ) (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T)) hIρ
  have hb := mul_le_mul_of_nonneg_right
    (le_max_right (1 : ℝ) (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T))
    (add_nonneg hIζ hIη)
  have hb1 : ∫ t in (0 : ℝ)..T,
      Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      max 1 (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) *
        ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) := by linarith
  have hmax_le : max 1 (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) ≤
      errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T := by
    refine max_le (one_le_errorBoundCoeff _ _ hT) ?_
    have hTα : 0 ≤ T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T :=
      mul_nonneg hT (errorBoundAlpha_nonneg _ hT)
    exact (by linarith : T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T ≤
      2 * T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T).trans
      (two_mul_le_errorBoundCoeff _ _ _)
  exact ⟨hb1, hb1.trans (mul_le_mul_of_nonneg_right hmax_le (add_nonneg (add_nonneg hIρ hIζ) hIη))⟩

/-- A priori error bound directly for a gradient-structured FOM trajectory `y` and a
*GP-OpInf* ROM trajectory `IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc 0 T)` with
`yr 0 = Φᵀ y 0`. -/
theorem gpOpInf_integral_qNormSq_one_romApproxError_le {D : Matrix n n ℝ}
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T))
    (htrajYr : IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
        ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr gradH (Dt_y t) (y t))) :=
  fom_integral_qNormSq_one_romApproxError_le hPhi hgrad hT htrajY
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htrajYr) hy0 hDt

/-- Projected-snapshot a priori error bound directly for a *GP-OpInf* ROM trajectory
`IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc 0 T)`. -/
theorem gpOpInf_integral_qNormSq_one_romApproxError_le_proj {D : Matrix n n ℝ}
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    {y Dt_y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T))
    (htrajYr : IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
        max 1 (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) *
          ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) ∧
      ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y t) (yr t)) ≤
        errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix n n ℝ) (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) :=
  fom_integral_qNormSq_one_romApproxError_le_proj hPhi hgrad hT htrajY
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htrajYr) hy0 hDt

end ErrorBounds

end Papers.arxiv_2401_12138
