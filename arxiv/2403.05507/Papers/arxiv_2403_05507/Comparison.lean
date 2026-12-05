/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "The Michaelis--Menten reaction at low
substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation",
arXiv:2403.05507 (2024-03-08), https://arxiv.org/abs/2403.05507. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2403_05507.Equations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kamke Comparison Bounds and Prototype Linear Solution

Formalization of Section 2 (Proposition 1), Section 2.1 (Lemma `\ref{estlem}`, Remark 1, and
`\eqref{star}` convergence), and Section 2.2 up to Lemma `\ref{snore}` (`\eqref{placeholder}`):

1. **Proposition 1 (repaired Kamke comparison principle)**: `prop1_kamke_upper` and
   `prop1_kamke_lower`, adding the required invariance condition that the comparison trajectory
   also remains in the domain `D` throughout `[0, T]`.
2. **Lemma 1 and `\eqref{star}` convergence**: cooperativity of `mmField` on
   `mmDomain` (`lemma1a_isCooperativeOn_mmField`), lower/upper linear comparison bounds
   (`lemma1b_lower_estimate`, `lemma1c_upper_estimate`) on `[0, ∞)`, and matrix convergence of
   `G` and `H` to `Df(0)` as `s₀ → 0`.
3. **Prototype `2 × 2` linear system (`\eqref{placeholder}`) & Lemma 2**:
   `placeholderMatrix`, trace, determinant, discriminant, eigenvalues, eigenvectors, explicit
   closed-form solution `placeholderSol` (matching the second display in Lemma `\ref{snore}` and
   the sign-repaired first display `placeholderSolFirstDisplay`), and exact identification with
   `matrixMulVecSol`.
4. **Remark 1 (spectral sign of `H`)**: positivity of the dominant eigenvalue and divergence out
   of `mmDomain` when `s₀ > K`, contrasted with strict negativity of both eigenvalues and global
   `mmDomain` invariance when `s₀ < K`.

## Main declarations

- `Papers.arxiv_2403_05507.prop1_kamke_upper`, `Papers.arxiv_2403_05507.prop1_kamke_lower`
- `Papers.arxiv_2403_05507.lemma1a_isCooperativeOn_mmField`,
  `Papers.arxiv_2403_05507.lemma1b_lower_estimate`,
  `Papers.arxiv_2403_05507.lemma1c_upper_estimate`
- `Papers.arxiv_2403_05507.tendsto_mmLowerMatrix_nhds_zero`,
  `Papers.arxiv_2403_05507.tendsto_mmUpperMatrix_nhds_zero`
- `Papers.arxiv_2403_05507.placeholderMatrix`, `Papers.arxiv_2403_05507.placeholderSol`,
  `Papers.arxiv_2403_05507.placeholderSolFirstDisplay`,
  `Papers.arxiv_2403_05507.lemma2_placeholderSol_eq_matrixMulVecSol`
- `Papers.arxiv_2403_05507.remark1_upper_pos_eigval`,
  `Papers.arxiv_2403_05507.remark1_upper_neg_eigvals`

## Source correspondence

- Source: `sm_5.tex` (`arXiv:2403.05507`, 2024-03-08).
- Section 2 (Proposition 1), Section 2.1 (`\label{estlem}`, Remark 1, `\eqref{star}`), and
  Section 2.2 (`\eqref{placeholder}`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2403_05507

open ODE

/-! ### 1. Proposition 1: Repaired Kamke Comparison Theorem -/

section Proposition1

/-- **Proposition 1 (upper comparison, repaired)**: if `D ⊆ U` is convex and positively invariant
for the `C¹` cooperative field `f` on open `U`, `f z ≤ g z` on `D`, `y₀ ∈ D`, `y₀ ≤ z₀`, `F`
solves `ẋ = f(x)` from `y₀` on `[0, T]`, and `G` solves `ẋ = g(x)` from `z₀` on `[0, T]` while
remaining inside `D`, then `F t ≤ G t` for all `t ∈ [0, T]`. -/
theorem prop1_kamke_upper {ι : Type*} [Fintype ι] {U D : Set (ι → ℝ)}
    {f g : (ι → ℝ) → (ι → ℝ)} {y₀ z₀ : ι → ℝ} {T : ℝ} {F G : ℝ → (ι → ℝ)}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hD_inv : ∀ w₀ ∈ D, ∀ w : ℝ → (ι → ℝ),
      IsLocalForwardODESol f U w₀ T w → ∀ t ∈ Icc 0 T, w t ∈ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hfg : ∀ z ∈ D, f z ≤ g z) (hy₀ : y₀ ∈ D) (hyz : y₀ ≤ z₀)
    (hF : IsLocalForwardODESol f U y₀ T F) (hG : IsLocalForwardODESol g U z₀ T G)
    (hG_mem : ∀ t ∈ Icc 0 T, G t ∈ D) :
    ∀ t ∈ Icc 0 T, F t ≤ G t :=
  kamke_le_of_le_rhs hU hDU hD_conv hf_c1 hf_coop hfg hF.continuousOn hG.continuousOn
    (hD_inv y₀ hy₀ F hF) hG_mem (fun _ ht ↦ hF.hasDerivAt ht) (fun _ ht ↦ hG.hasDerivAt ht)
    (by rw [hF.apply_zero, hG.apply_zero]; exact hyz)

/-- **Proposition 1 (lower comparison, repaired)**: if `D ⊆ U` is convex and positively invariant
for the `C¹` cooperative field `f` on open `U`, `g z ≤ f z` on `D`, `y₀ ∈ D`, `z₀ ≤ y₀`, `F`
solves `ẋ = f(x)` from `y₀` on `[0, T]`, and `G` solves `ẋ = g(x)` from `z₀` on `[0, T]` while
remaining inside `D`, then `G t ≤ F t` for all `t ∈ [0, T]`. -/
theorem prop1_kamke_lower {ι : Type*} [Fintype ι] {U D : Set (ι → ℝ)}
    {f g : (ι → ℝ) → (ι → ℝ)} {y₀ z₀ : ι → ℝ} {T : ℝ} {F G : ℝ → (ι → ℝ)}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hD_inv : ∀ w₀ ∈ D, ∀ w : ℝ → (ι → ℝ),
      IsLocalForwardODESol f U w₀ T w → ∀ t ∈ Icc 0 T, w t ∈ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hgf : ∀ z ∈ D, g z ≤ f z) (hy₀ : y₀ ∈ D) (hzy : z₀ ≤ y₀)
    (hF : IsLocalForwardODESol f U y₀ T F) (hG : IsLocalForwardODESol g U z₀ T G)
    (hG_mem : ∀ t ∈ Icc 0 T, G t ∈ D) :
    ∀ t ∈ Icc 0 T, G t ≤ F t :=
  kamke_le_of_rhs_le hU hDU hD_conv hf_c1 hf_coop hgf hG.continuousOn hF.continuousOn
    hG_mem (hD_inv y₀ hy₀ F hF) (fun _ ht ↦ hG.hasDerivAt ht) (fun _ ht ↦ hF.hasDerivAt ht)
    (by rw [hG.apply_zero, hF.apply_zero]; exact hzy)

end Proposition1

/-! ### 2. Lemma 1 and `\eqref{star}` Matrix Convergence -/

section Lemma1

/-- Off-diagonal entries of `mmJac` are nonnegative on `mmDomain e₀ s₀` whenever `k₁, km₁ ≥ 0`
(Lemma `\ref{estlem}`(a)). -/
theorem mmJac_offDiag_nonneg {k₁ km₁ k₂ e₀ s₀ : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁)
    {x : Fin 2 → ℝ} (hx : x ∈ mmDomain e₀ s₀) :
    ∀ i j : Fin 2, i ≠ j → 0 ≤ mmJac k₁ km₁ k₂ e₀ x i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change 0 ≤ k₁ * x 0 + km₁
    exact add_nonneg (mul_nonneg hk₁ hx.1) hkm₁
  · change 0 ≤ k₁ * (e₀ - x 1)
    exact mul_nonneg hk₁ (sub_nonneg.mpr hx.2.2.1)
  · exact absurd rfl hij

/-- **Lemma 1(a)**: `mmField` is cooperative on the convex, positively invariant domain
`mmDomain e₀ s₀` when `k₁, km₁ ≥ 0`. -/
theorem lemma1a_isCooperativeOn_mmField {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) :
    IsCooperativeOn (mmField k₁ km₁ k₂ e₀) (mmDomain e₀ s₀) :=
  isCooperativeOn_of_hasFDerivAt_matrix (fun x _ ↦ hasFDerivAt_mmField k₁ km₁ k₂ e₀ x)
    fun _ hx i j hij ↦ mmJac_offDiag_nonneg hk₁ hkm₁ hx i j hij

/-- **Lemma 1(b) vector-field inequality**: on `mmDomain e₀ s₀`, `G *ᵥ x ≤ mmField x` when
`k₁ ≥ 0`. -/
theorem mmLowerMatrix_mulVec_le_mmField {k₁ km₁ k₂ e₀ s₀ : ℝ} (hk₁ : 0 ≤ k₁)
    {x : Fin 2 → ℝ} (hx : x ∈ mmDomain e₀ s₀) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ *ᵥ x ≤ mmField k₁ km₁ k₂ e₀ x := by
  have hxs₀ : x 0 ≤ s₀ := by linarith [hx.2.1, hx.2.2.2]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLowerMatrix_apply_zero_zero, mmLowerMatrix_apply_zero_one, mmField_apply_zero]
    have h : 0 ≤ k₁ * x 0 * x 1 := mul_nonneg (mul_nonneg hk₁ hx.1) hx.2.1
    linarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLowerMatrix_apply_one_zero, mmLowerMatrix_apply_one_one, mmField_apply_one]
    have h : 0 ≤ k₁ * (s₀ - x 0) * x 1 :=
      mul_nonneg (mul_nonneg hk₁ (sub_nonneg.mpr hxs₀)) hx.2.1
    linarith

/-- Factored `(1, 1)` entry `-k₁ * K_M * (1 + s₀ / K_M)` of `mmLowerMatrix` (`G`). -/
theorem mmLowerMatrix_entry_one_one_factored {k₁ km₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0)
    (hkm : km₁ + k₂ ≠ 0) (e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ 1 1 =
      -k₁ * michaelisConst k₁ km₁ k₂ * (1 + s₀ / michaelisConst k₁ km₁ k₂) := by
  have hKM : michaelisConst k₁ km₁ k₂ ≠ 0 := div_ne_zero hkm hk₁
  rw [mmLowerMatrix_apply_one_one, michaelisConst_def]
  field_simp [hk₁, hKM]
  ring

/-- **Lemma 1(b)**: for any `x₀ ∈ mmDomain e₀ s₀` and `t ≥ 0`, the linear system with matrix `G`
gives componentwise lower estimates for `mmIrrevSol`. -/
theorem lemma1b_lower_estimate {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmLowerMatrix k₁ km₁ k₂ e₀ s₀) x₀ t ≤
      mmIrrevSol k₁ km₁ k₂ e₀ s₀ hk₁ hkm₁ hk₂ he₀ x₀ hx₀ t :=
  kamke_le_linear_mulVec_of_le_Ici (isMetzlerMatrix_mmLowerMatrix hk₁ hkm₁ he₀)
    (fun _ hz ↦ mmLowerMatrix_mulVec_le_mmField hk₁ hz)
    (continuousOn_matrixMulVecSol _ _)
    (isGlobalForwardODESol_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).continuousOn
    (fun _ hs ↦ mmIrrevSol_mem_mmDomain hk₁ hkm₁ hk₂ he₀ hx₀ hs)
    (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r)
    (fun r hr ↦ (isGlobalForwardODESol_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).hasDerivAt hr)
    (by rw [matrixMulVecSol_zero, (isGlobalForwardODESol_mmIrrevSol _ _ _ _ hx₀).apply_zero])
    t ht

/-- **Lemma 1(c) vector-field inequality**: on `mmDomain e₀ s₀`, `mmField x ≤ H *ᵥ x` when
`k₁ ≥ 0`. -/
theorem mmField_le_mmUpperMatrix_mulVec {k₁ km₁ k₂ e₀ s₀ : ℝ} (hk₁ : 0 ≤ k₁)
    {x : Fin 2 → ℝ} (hx : x ∈ mmDomain e₀ s₀) :
    mmField k₁ km₁ k₂ e₀ x ≤ mmUpperMatrix k₁ km₁ k₂ e₀ s₀ *ᵥ x := by
  have hxs₀ : x 0 ≤ s₀ := by linarith [hx.2.1, hx.2.2.2]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmUpperMatrix_apply_zero_zero, mmUpperMatrix_apply_zero_one, mmField_apply_zero]
    have h : 0 ≤ k₁ * (s₀ - x 0) * x 1 :=
      mul_nonneg (mul_nonneg hk₁ (sub_nonneg.mpr hxs₀)) hx.2.1
    linarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmUpperMatrix_apply_one_zero, mmUpperMatrix_apply_one_one, mmField_apply_one]
    have h : 0 ≤ k₁ * x 0 * x 1 := mul_nonneg (mul_nonneg hk₁ hx.1) hx.2.1
    linarith

/-- Factored `(0, 1)` entry `k₁ * K_S * (1 + s₀ / K_S)` of `mmUpperMatrix` (`H`). -/
theorem mmUpperMatrix_entry_zero_one_factored {k₁ km₁ : ℝ} (hk₁ : k₁ ≠ 0) (hkm₁ : km₁ ≠ 0)
    (k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ 0 1 =
      k₁ * (dissociationConst k₁ km₁ * (1 + s₀ / dissociationConst k₁ km₁)) := by
  have hKS : dissociationConst k₁ km₁ ≠ 0 := div_ne_zero hkm₁ hk₁
  rw [mmUpperMatrix_apply_zero_one, dissociationConst_def]
  field_simp [hk₁, hKS]
  ring

/-- **Lemma 1(c)**: for any `x₀ ∈ mmDomain e₀ s₀` and `t ≥ 0`, the linear system with matrix `H`
gives componentwise upper estimates for `mmIrrevSol`. Note that this holds for all `s₀ ≥ 0`, even
without `s₀ < K`. -/
theorem lemma1c_upper_estimate {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {t : ℝ} (ht : 0 ≤ t) :
    mmIrrevSol k₁ km₁ k₂ e₀ s₀ hk₁ hkm₁ hk₂ he₀ x₀ hx₀ t ≤
      matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) x₀ t :=
  kamke_le_of_le_linear_mulVec_Ici (isMetzlerMatrix_mmUpperMatrix hk₁ hkm₁ he₀ hs₀)
    (fun _ hz ↦ mmField_le_mmUpperMatrix_mulVec hk₁ hz)
    (isGlobalForwardODESol_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).continuousOn
    (continuousOn_matrixMulVecSol _ _)
    (fun _ hs ↦ mmIrrevSol_mem_mmDomain hk₁ hkm₁ hk₂ he₀ hx₀ hs)
    (fun r hr ↦ (isGlobalForwardODESol_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).hasDerivAt hr)
    (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r)
    (by rw [(isGlobalForwardODESol_mmIrrevSol _ _ _ _ hx₀).apply_zero, matrixMulVecSol_zero])
    t ht

/-- Convergence `G → Df(0)` as `s₀ → 0` (`\eqref{star}`). -/
theorem tendsto_mmLowerMatrix_nhds_zero (k₁ km₁ k₂ e₀ : ℝ) :
    Tendsto (fun s₀ : ℝ ↦ mmLowerMatrix k₁ km₁ k₂ e₀ s₀) (𝓝 0)
      (𝓝 (mmLinMatrix k₁ km₁ k₂ e₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simpa only [mmLowerMatrix_apply_zero_zero, mmLinMatrix_apply_zero_zero] using
      (tendsto_const_nhds (x := -k₁ * e₀))
  · simpa only [mmLowerMatrix_apply_zero_one, mmLinMatrix_apply_zero_one] using
      (tendsto_const_nhds (x := km₁))
  · simpa only [mmLowerMatrix_apply_one_zero, mmLinMatrix_apply_one_zero] using
      (tendsto_const_nhds (x := k₁ * e₀))
  · change Tendsto (fun s₀ : ℝ ↦ -(k₁ * s₀ + km₁ + k₂)) (𝓝 0) (𝓝 (-(km₁ + k₂)))
    have hcont : Continuous fun s₀ : ℝ ↦ -(k₁ * s₀ + km₁ + k₂) := by fun_prop
    simpa using hcont.tendsto 0

/-- Convergence `H → Df(0)` as `s₀ → 0` (`\eqref{star}`). -/
theorem tendsto_mmUpperMatrix_nhds_zero (k₁ km₁ k₂ e₀ : ℝ) :
    Tendsto (fun s₀ : ℝ ↦ mmUpperMatrix k₁ km₁ k₂ e₀ s₀) (𝓝 0)
      (𝓝 (mmLinMatrix k₁ km₁ k₂ e₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simpa only [mmUpperMatrix_apply_zero_zero, mmLinMatrix_apply_zero_zero] using
      (tendsto_const_nhds (x := -k₁ * e₀))
  · change Tendsto (fun s₀ : ℝ ↦ k₁ * s₀ + km₁) (𝓝 0) (𝓝 km₁)
    have hcont : Continuous fun s₀ : ℝ ↦ k₁ * s₀ + km₁ := by fun_prop
    simpa using hcont.tendsto 0
  · simpa only [mmUpperMatrix_apply_one_zero, mmLinMatrix_apply_one_zero] using
      (tendsto_const_nhds (x := k₁ * e₀))
  · simpa only [mmUpperMatrix_apply_one_one, mmLinMatrix_apply_one_one] using
      (tendsto_const_nhds (x := -(km₁ + k₂)))

end Lemma1

/-! ### 3. Prototype Linear System (`\eqref{placeholder}`) and Lemma 2 -/

section PrototypeAndLemma2

/-- Prototype `2 × 2` matrix `!![-α, β; α, -γ]` from `\eqref{placeholder}`. -/
def placeholderMatrix (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -α
    | 0, 1 => β
    | 1, 0 => α
    | 1, 1 => -γ

/-- Defining equality for `Papers.arxiv_2403_05507.placeholderMatrix`. -/
theorem placeholderMatrix_def (α β γ : ℝ) :
    placeholderMatrix α β γ = Matrix.of (fun i j : Fin 2 ↦
      match i, j with | 0, 0 => -α | 0, 1 => β | 1, 0 => α | 1, 1 => -γ) := rfl

@[simp, grind =]
theorem placeholderMatrix_apply_zero_zero (α β γ : ℝ) :
    placeholderMatrix α β γ 0 0 = -α := rfl

@[simp, grind =]
theorem placeholderMatrix_apply_zero_one (α β γ : ℝ) :
    placeholderMatrix α β γ 0 1 = β := rfl

@[simp, grind =]
theorem placeholderMatrix_apply_one_zero (α β γ : ℝ) :
    placeholderMatrix α β γ 1 0 = α := rfl

@[simp, grind =]
theorem placeholderMatrix_apply_one_one (α β γ : ℝ) :
    placeholderMatrix α β γ 1 1 = -γ := rfl

theorem mmLinMatrix_eq_placeholderMatrix (k₁ km₁ k₂ e₀ : ℝ) :
    mmLinMatrix k₁ km₁ k₂ e₀ = placeholderMatrix (k₁ * e₀) km₁ (km₁ + k₂) := by
  ext i j; revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [mmLinMatrix_apply_zero_zero, placeholderMatrix_apply_zero_zero]; ring
  · simp only [mmLinMatrix_apply_zero_one, placeholderMatrix_apply_zero_one]
  · simp only [mmLinMatrix_apply_one_zero, placeholderMatrix_apply_one_zero]
  · simp only [mmLinMatrix_apply_one_one, placeholderMatrix_apply_one_one]

theorem mmLowerMatrix_eq_placeholderMatrix (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ = placeholderMatrix (k₁ * e₀) km₁ (k₁ * s₀ + km₁ + k₂) := by
  ext i j; revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [mmLowerMatrix_apply_zero_zero, placeholderMatrix_apply_zero_zero]; ring
  · simp only [mmLowerMatrix_apply_zero_one, placeholderMatrix_apply_zero_one]
  · simp only [mmLowerMatrix_apply_one_zero, placeholderMatrix_apply_one_zero]
  · simp only [mmLowerMatrix_apply_one_one, placeholderMatrix_apply_one_one]

theorem mmUpperMatrix_eq_placeholderMatrix (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ = placeholderMatrix (k₁ * e₀) (k₁ * s₀ + km₁) (km₁ + k₂) := by
  ext i j; revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [mmUpperMatrix_apply_zero_zero, placeholderMatrix_apply_zero_zero]; ring
  · simp only [mmUpperMatrix_apply_zero_one, placeholderMatrix_apply_zero_one]
  · simp only [mmUpperMatrix_apply_one_zero, placeholderMatrix_apply_one_zero]
  · simp only [mmUpperMatrix_apply_one_one, placeholderMatrix_apply_one_one]

/-- Trace `-(α + γ)` of `placeholderMatrix`. -/
def placeholderTrace (α γ : ℝ) : ℝ := -(α + γ)

/-- Determinant `α * (γ - β)` of `placeholderMatrix`. -/
def placeholderDet (α β γ : ℝ) : ℝ := α * (γ - β)

/-- Discriminant `(α - γ)^2 + 4 * α * β` of `placeholderMatrix`. -/
def placeholderDisc (α β γ : ℝ) : ℝ := (α - γ) ^ 2 + 4 * α * β

theorem placeholderMatrix_trace (α β γ : ℝ) :
    Matrix.trace (placeholderMatrix α β γ) = placeholderTrace α γ := by
  rw [Matrix.trace_fin_two]
  simp only [placeholderMatrix_apply_zero_zero, placeholderMatrix_apply_one_one, placeholderTrace]
  ring

theorem placeholderMatrix_det (α β γ : ℝ) :
    Matrix.det (placeholderMatrix α β γ) = placeholderDet α β γ := by
  rw [Matrix.det_fin_two]
  simp only [placeholderMatrix_apply_zero_zero, placeholderMatrix_apply_one_one,
    placeholderMatrix_apply_zero_one, placeholderMatrix_apply_one_zero, placeholderDet]
  ring

theorem placeholderDisc_eq_trace_sq_sub_four_det (α β γ : ℝ) :
    placeholderDisc α β γ =
      placeholderTrace α γ ^ 2 - 4 * placeholderDet α β γ := by
  dsimp only [placeholderDisc, placeholderTrace, placeholderDet]; ring

theorem placeholderDisc_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    0 < placeholderDisc α β γ := by
  dsimp only [placeholderDisc]; positivity

/-- Larger eigenvalue `λ₁ = (-(α + γ) + √Δ) / 2` of `placeholderMatrix`. -/
def placeholderEigvalPlus (α β γ : ℝ) : ℝ :=
  (-(α + γ) + Real.sqrt (placeholderDisc α β γ)) / 2

/-- Smaller eigenvalue `λ₂ = (-(α + γ) - √Δ) / 2` of `placeholderMatrix`. -/
def placeholderEigvalMinus (α β γ : ℝ) : ℝ :=
  (-(α + γ) - Real.sqrt (placeholderDisc α β γ)) / 2

/-- Eigenvector `v₁ = ![β, (α - γ + √Δ) / 2]` associated to `λ₁`. -/
def placeholderEigvecPlus (α β γ : ℝ) : Fin 2 → ℝ :=
  ![β, (α - γ + Real.sqrt (placeholderDisc α β γ)) / 2]

/-- Eigenvector `v₂ = ![β, (α - γ - √Δ) / 2]` associated to `λ₂`. -/
def placeholderEigvecMinus (α β γ : ℝ) : Fin 2 → ℝ :=
  ![β, (α - γ - Real.sqrt (placeholderDisc α β γ)) / 2]

theorem placeholderDisc_def (α β γ : ℝ) :
    placeholderDisc α β γ = (α - γ) ^ 2 + 4 * α * β := rfl

theorem placeholderEigvalPlus_def (α β γ : ℝ) :
    placeholderEigvalPlus α β γ = (-(α + γ) + Real.sqrt (placeholderDisc α β γ)) / 2 := rfl

theorem placeholderEigvalMinus_def (α β γ : ℝ) :
    placeholderEigvalMinus α β γ = (-(α + γ) - Real.sqrt (placeholderDisc α β γ)) / 2 := rfl

theorem placeholderEigvecPlus_def (α β γ : ℝ) :
    placeholderEigvecPlus α β γ = ![β, (α - γ + Real.sqrt (placeholderDisc α β γ)) / 2] := rfl

theorem placeholderEigvecMinus_def (α β γ : ℝ) :
    placeholderEigvecMinus α β γ = ![β, (α - γ - Real.sqrt (placeholderDisc α β γ)) / 2] := rfl

theorem placeholderMatrix_mulVec_eigvecPlus {α β γ : ℝ} (hΔ : 0 ≤ placeholderDisc α β γ) :
    placeholderMatrix α β γ *ᵥ placeholderEigvecPlus α β γ =
      placeholderEigvalPlus α β γ • placeholderEigvecPlus α β γ := by
  have hsq : Real.sqrt (placeholderDisc α β γ) ^ 2 = (α - γ) ^ 2 + 4 * α * β := Real.sq_sqrt hΔ
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      placeholderMatrix_apply_zero_zero, placeholderMatrix_apply_zero_one, placeholderEigvecPlus,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      placeholderEigvalPlus_def]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      placeholderMatrix_apply_one_zero, placeholderMatrix_apply_one_one, placeholderEigvecPlus,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      placeholderEigvalPlus_def]
    linear_combination -(1 / 4) * hsq

theorem placeholderMatrix_mulVec_eigvecMinus {α β γ : ℝ} (hΔ : 0 ≤ placeholderDisc α β γ) :
    placeholderMatrix α β γ *ᵥ placeholderEigvecMinus α β γ =
      placeholderEigvalMinus α β γ • placeholderEigvecMinus α β γ := by
  have hsq : Real.sqrt (placeholderDisc α β γ) ^ 2 = (α - γ) ^ 2 + 4 * α * β := Real.sq_sqrt hΔ
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      placeholderMatrix_apply_zero_zero, placeholderMatrix_apply_zero_one, placeholderEigvecMinus,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      placeholderEigvalMinus_def]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      placeholderMatrix_apply_one_zero, placeholderMatrix_apply_one_one, placeholderEigvecMinus,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      placeholderEigvalMinus_def]
    linear_combination -(1 / 4) * hsq

/-- Closed-form solution of `y' = placeholderMatrix α β γ *ᵥ y` with `y(0) = ![s₀, 0]` (second
displayed expression of Lemma `\ref{snore}`). -/
def placeholderSol (α β γ s₀ t : ℝ) : Fin 2 → ℝ :=
  let d := Real.sqrt (placeholderDisc α β γ)
  let e₁ := Real.exp (placeholderEigvalPlus α β γ * t)
  let e₂ := Real.exp (placeholderEigvalMinus α β γ * t)
  ![s₀ / (2 * d) * ((-α + γ + d) * e₁ + (α - γ + d) * e₂),
    s₀ / (2 * d) * (2 * α * e₁ - 2 * α * e₂)]

/-- Sign-repaired first displayed expression of Lemma `\ref{snore}` (negating the prefactor so that
the value at `t = 0` equals `![s₀, 0]`). -/
def placeholderSolFirstDisplay (α β γ s₀ t : ℝ) : Fin 2 → ℝ :=
  let d := Real.sqrt (placeholderDisc α β γ)
  let e₁ := Real.exp (placeholderEigvalPlus α β γ * t)
  let e₂ := Real.exp (placeholderEigvalMinus α β γ * t)
  (-s₀ / (2 * β * d)) •
    ((α - γ - d) • (e₁ • placeholderEigvecPlus α β γ) +
     (-α + γ - d) • (e₂ • placeholderEigvecMinus α β γ))

theorem placeholderSol_def (α β γ s₀ t : ℝ) :
    placeholderSol α β γ s₀ t =
      let d := Real.sqrt (placeholderDisc α β γ)
      let e₁ := Real.exp (placeholderEigvalPlus α β γ * t)
      let e₂ := Real.exp (placeholderEigvalMinus α β γ * t)
      ![s₀ / (2 * d) * ((-α + γ + d) * e₁ + (α - γ + d) * e₂),
        s₀ / (2 * d) * (2 * α * e₁ - 2 * α * e₂)] := rfl

/-- Exact algebraic equivalence between the sign-repaired first display and the second display
of Lemma `\ref{snore}` whenever `β ≠ 0` and `0 < placeholderDisc α β γ`. -/
theorem placeholderSolFirstDisplay_eq_placeholderSol {α β γ : ℝ} (hβ : β ≠ 0)
    (hΔ : 0 < placeholderDisc α β γ) (s₀ t : ℝ) :
    placeholderSolFirstDisplay α β γ s₀ t = placeholderSol α β γ s₀ t := by
  have hd : Real.sqrt (placeholderDisc α β γ) ≠ 0 := Real.sqrt_ne_zero'.mpr hΔ
  have hsq : Real.sqrt (placeholderDisc α β γ) ^ 2 = (α - γ) ^ 2 + 4 * α * β := Real.sq_sqrt hΔ.le
  let d := Real.sqrt (placeholderDisc α β γ)
  let e₁ := Real.exp (placeholderEigvalPlus α β γ * t)
  let e₂ := Real.exp (placeholderEigvalMinus α β γ * t)
  have hc1 : (α - γ - d) * ((α - γ + d) / 2) = -2 * α * β := by
    dsimp only [d]; linear_combination -(1 / 2) * hsq
  have hc2 : (-α + γ - d) * ((α - γ - d) / 2) = 2 * α * β := by
    dsimp only [d]; linear_combination (1 / 2) * hsq
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [placeholderSolFirstDisplay, placeholderSol, placeholderEigvecPlus,
      placeholderEigvecMinus, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hβ, hd]
    ring
  · simp only [placeholderSolFirstDisplay, placeholderSol, placeholderEigvecPlus,
      placeholderEigvecMinus, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul]
    change (-s₀ / (2 * β * d)) * ((α - γ - d) * (e₁ * ((α - γ + d) / 2)) +
        (-α + γ - d) * (e₂ * ((α - γ - d) / 2))) =
      s₀ / (2 * d) * (2 * α * e₁ - 2 * α * e₂)
    calc (-s₀ / (2 * β * d)) * ((α - γ - d) * (e₁ * ((α - γ + d) / 2)) +
          (-α + γ - d) * (e₂ * ((α - γ - d) / 2)))
      _ = (-s₀ / (2 * β * d)) * (e₁ * ((α - γ - d) * ((α - γ + d) / 2)) +
            e₂ * ((-α + γ - d) * ((α - γ - d) / 2))) := by ring
      _ = (-s₀ / (2 * β * d)) * (e₁ * (-2 * α * β) + e₂ * (2 * α * β)) := by rw [hc1, hc2]
      _ = s₀ / (2 * d) * (2 * α * e₁ - 2 * α * e₂) := by field_simp [hβ, hd]; ring

@[simp]
theorem placeholderSol_zero {α β γ : ℝ} (hΔ : 0 < placeholderDisc α β γ) (s₀ : ℝ) :
    placeholderSol α β γ s₀ 0 = ![s₀, 0] := by
  have hd : Real.sqrt (placeholderDisc α β γ) ≠ 0 := Real.sqrt_ne_zero'.mpr hΔ
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [placeholderSol, mul_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero]
    field_simp [hd]; ring
  · simp only [placeholderSol, mul_zero, Real.exp_zero, mul_one, sub_self, mul_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]

/-- `placeholderSol` satisfies the prototype linear ODE `y' = placeholderMatrix α β γ *ᵥ y` on
all of `ℝ` whenever `0 ≤ placeholderDisc α β γ`. -/
theorem hasDerivAt_placeholderSol {α β γ : ℝ} (hΔ : 0 ≤ placeholderDisc α β γ)
    (s₀ t : ℝ) :
    HasDerivAt (placeholderSol α β γ s₀)
      (placeholderMatrix α β γ *ᵥ placeholderSol α β γ s₀ t) t := by
  have hsq : Real.sqrt (placeholderDisc α β γ) ^ 2 = (α - γ) ^ 2 + 4 * α * β := Real.sq_sqrt hΔ
  let d := Real.sqrt (placeholderDisc α β γ)
  let l₁ := placeholderEigvalPlus α β γ
  let l₂ := placeholderEigvalMinus α β γ
  have he₁ : HasDerivAt (fun s : ℝ ↦ Real.exp (l₁ * s)) (l₁ * Real.exp (l₁ * t)) t := by
    have h := ((hasDerivAt_id' t).const_mul l₁).exp
    simpa only [id_eq] using h.congr_deriv (by ring)
  have he₂ : HasDerivAt (fun s : ℝ ↦ Real.exp (l₂ * s)) (l₂ * Real.exp (l₂ * t)) t := by
    have h := ((hasDerivAt_id' t).const_mul l₂).exp
    simpa only [id_eq] using h.congr_deriv (by ring)
  rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change HasDerivAt
        (fun s : ℝ ↦ s₀ / (2 * d) * ((-α + γ + d) * Real.exp (l₁ * s) +
          (α - γ + d) * Real.exp (l₂ * s)))
        ((placeholderMatrix α β γ *ᵥ placeholderSol α β γ s₀ t) 0) t
    have hd0 := ((he₁.const_mul (-α + γ + d)).add (he₂.const_mul (α - γ + d))).const_mul
      (s₀ / (2 * d))
    refine hd0.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      placeholderMatrix_apply_zero_zero, placeholderMatrix_apply_zero_one, placeholderSol,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [d, l₁, l₂]
    generalize Real.exp (placeholderEigvalPlus α β γ * t) = E₁
    generalize Real.exp (placeholderEigvalMinus α β γ * t) = E₂
    rcases eq_or_ne (Real.sqrt (placeholderDisc α β γ)) 0 with hd_zero | hd_ne
    · simp [hd_zero]
    · field_simp [hd_ne]
      have h1 : (-α + γ + Real.sqrt (placeholderDisc α β γ)) * placeholderEigvalPlus α β γ =
          -α * (-α + γ + Real.sqrt (placeholderDisc α β γ)) + β * (2 * α) := by
        dsimp only [placeholderEigvalPlus]
        linear_combination (1 / 2) * hsq
      have h2 : (α - γ + Real.sqrt (placeholderDisc α β γ)) * placeholderEigvalMinus α β γ =
          -α * (α - γ + Real.sqrt (placeholderDisc α β γ)) + β * (-2 * α) := by
        dsimp only [placeholderEigvalMinus]
        linear_combination -(1 / 2) * hsq
      linear_combination s₀ * E₁ * h1 + s₀ * E₂ * h2
  · change HasDerivAt
        (fun s : ℝ ↦ s₀ / (2 * d) * (2 * α * Real.exp (l₁ * s) - 2 * α * Real.exp (l₂ * s)))
        ((placeholderMatrix α β γ *ᵥ placeholderSol α β γ s₀ t) 1) t
    have hd1 := ((he₁.const_mul (2 * α)).sub (he₂.const_mul (2 * α))).const_mul (s₀ / (2 * d))
    refine hd1.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      placeholderMatrix_apply_one_zero, placeholderMatrix_apply_one_one, placeholderSol,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [d, l₁, l₂]
    rcases eq_or_ne (Real.sqrt (placeholderDisc α β γ)) 0 with hd_zero | hd_ne
    · simp [hd_zero]
    · field_simp [hd_ne]
      dsimp only [placeholderEigvalPlus, placeholderEigvalMinus]
      ring

/-- **Lemma 2**: for `0 < placeholderDisc α β γ` (in particular whenever
`0 < α, 0 < β`), `placeholderSol α β γ s₀` equals the unique canonical solution
`matrixMulVecSol (placeholderMatrix α β γ) ![s₀, 0]` on `[0, ∞)`, and agrees with the
sign-repaired first display when `β ≠ 0`. -/
theorem lemma2_placeholderSol_eq_matrixMulVecSol {α β γ : ℝ}
    (hΔ : 0 < placeholderDisc α β γ) (s₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (placeholderMatrix α β γ) ![s₀, 0] t = placeholderSol α β γ s₀ t := by
  have hcont : ContinuousOn (placeholderSol α β γ s₀) (Ici 0) :=
    fun r _ ↦ (hasDerivAt_placeholderSol hΔ.le s₀ r).continuousAt.continuousWithinAt
  exact (eqOn_matrixMulVecSol hcont (placeholderSol_zero hΔ s₀)
    fun r _ ↦ hasDerivAt_placeholderSol hΔ.le s₀ r) ht |>.symm

theorem lemma2_firstDisplay_eq_matrixMulVecSol {α β γ : ℝ} (hβ : β ≠ 0)
    (hΔ : 0 < placeholderDisc α β γ) (s₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (placeholderMatrix α β γ) ![s₀, 0] t =
      placeholderSolFirstDisplay α β γ s₀ t :=
  (lemma2_placeholderSol_eq_matrixMulVecSol hΔ s₀ ht).trans
    (placeholderSolFirstDisplay_eq_placeholderSol hβ hΔ s₀ t).symm

end PrototypeAndLemma2

/-! ### 4. Remark 1: Spectral Sign of `H` for `s₀ > K` vs `s₀ < K` -/

section Remark1

/-- **Remark 1 (supercritical failure `s₀ > K`)**: when `k₁, e₀ > 0`, `km₁, k₂ ≥ 0`, and
`k₁ * s₀ > k₂` (equivalently `s₀ > K`), the dominant eigenvalue of `mmUpperMatrix` (`H`) is
strictly positive; moreover for `s₀ > 0` the upper-comparison trajectory from `![s₀, 0]` diverges to
`+∞` in substrate coordinate and exits `mmDomain e₀ s₀`. -/
theorem remark1_upper_pos_eigval {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (hgt : vanSlykeCullenConst k₁ k₂ < s₀) :
    let α := k₁ * e₀
    let β := k₁ * s₀ + km₁
    let γ := km₁ + k₂
    0 < placeholderEigvalPlus α β γ ∧
      Tendsto (fun t ↦ matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t 0)
        atTop atTop ∧
      ∃ t ≥ (0 : ℝ), matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t ∉
        mmDomain e₀ s₀ := by
  intro α β γ
  have hk₁s₀ : k₂ < k₁ * s₀ := by
    rw [vanSlykeCullenConst_def, div_lt_iff₀ hk₁] at hgt; linarith
  have hα : 0 < α := mul_pos hk₁ he₀
  have hβ : 0 < β := by positivity
  have hγ : 0 ≤ γ := add_nonneg hkm₁ hk₂
  have hΔ : 0 < placeholderDisc α β γ := placeholderDisc_pos hα hβ γ
  have hdet : placeholderDet α β γ < 0 := by
    dsimp only [placeholderDet, β, γ]
    exact mul_neg_of_pos_of_neg hα (by linarith)
  have hsq_gt : (α + γ) ^ 2 < placeholderDisc α β γ := by
    rw [placeholderDisc_eq_trace_sq_sub_four_det]
    dsimp only [placeholderTrace]
    linarith
  have hsqrt_gt : α + γ < Real.sqrt (placeholderDisc α β γ) := by
    calc α + γ ≤ |α + γ| := le_abs_self _
      _ = Real.sqrt ((α + γ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt (placeholderDisc α β γ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
  have hlam1_pos : 0 < placeholderEigvalPlus α β γ := by
    dsimp only [placeholderEigvalPlus]; linarith
  have hlam2_neg : placeholderEigvalMinus α β γ < 0 := by
    dsimp only [placeholderEigvalMinus]
    have hsqrt_pos : 0 < Real.sqrt (placeholderDisc α β γ) := Real.sqrt_pos.mpr hΔ
    linarith
  have hHeq : mmUpperMatrix k₁ km₁ k₂ e₀ s₀ = placeholderMatrix α β γ :=
    mmUpperMatrix_eq_placeholderMatrix k₁ km₁ k₂ e₀ s₀
  let d := Real.sqrt (placeholderDisc α β γ)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ
  have hdiff_gt : |α - γ| < d := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    dsimp only [placeholderDisc]
    linarith [mul_pos hα hβ]
  have hc₁_pos : 0 < s₀ / (2 * d) * (-α + γ + d) := by
    have hnum : 0 < -α + γ + d := by linarith [neg_le_abs (α - γ), hdiff_gt]
    positivity
  have h_exp1 : Tendsto (fun t ↦ Real.exp (placeholderEigvalPlus α β γ * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam1_pos)
  have h_exp2 : Tendsto (fun t ↦ Real.exp (placeholderEigvalMinus α β γ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam2_neg)
  have h_sol0_tendsto :
      Tendsto (fun t ↦ placeholderSol α β γ s₀ t 0) atTop atTop := by
    have h_eq : (fun t ↦ placeholderSol α β γ s₀ t 0) =
        fun t ↦ (s₀ / (2 * d) * (-α + γ + d)) * Real.exp (placeholderEigvalPlus α β γ * t) +
          (s₀ / (2 * d) * (α - γ + d)) * Real.exp (placeholderEigvalMinus α β γ * t) := by
      ext t; simp only [placeholderSol, Matrix.cons_val_zero]; ring
    rw [h_eq]
    have h1 := h_exp1.const_mul_atTop hc₁_pos
    have h2 : Tendsto (fun t ↦ (s₀ / (2 * d) * (α - γ + d)) *
        Real.exp (placeholderEigvalMinus α β γ * t)) atTop (𝓝 0) := by
      simpa using h_exp2.const_mul (s₀ / (2 * d) * (α - γ + d))
    exact h1.atTop_add h2
  have h_ev : (fun t ↦ matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t 0)
      =ᶠ[atTop] (fun t ↦ placeholderSol α β γ s₀ t 0) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hHeq, lemma2_placeholderSol_eq_matrixMulVecSol hΔ s₀ ht]
  have h_tendsto_sol :
      Tendsto (fun t ↦ matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t 0)
        atTop atTop := h_sol0_tendsto.congr' h_ev.symm
  have h_exit : ∃ t ≥ (0 : ℝ),
      matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t ∉ mmDomain e₀ s₀ := by
    obtain ⟨t, ht⟩ :=
      ((h_tendsto_sol.eventually_gt_atTop s₀).and (eventually_ge_atTop (0 : ℝ))).exists
    refine ⟨t, ht.2, fun hmem ↦ ?_⟩
    linarith [hmem.2.1, hmem.2.2.2, ht.1]
  exact ⟨hlam1_pos, h_tendsto_sol, h_exit⟩

/-- **Remark 1 (subcritical stability `s₀ < K`)**: when `k₁, k₂, e₀ > 0`, `km₁, s₀ ≥ 0`, and
`s₀ < K`, both eigenvalues of `mmUpperMatrix` (`H`) are strictly negative and `H` preserves
`mmDomain e₀ s₀` for all `t ≥ 0`. -/
theorem remark1_upper_neg_eigvals {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 ≤ s₀)
    (hlt : s₀ < vanSlykeCullenConst k₁ k₂) :
    let α := k₁ * e₀
    let β := k₁ * s₀ + km₁
    let γ := km₁ + k₂
    placeholderEigvalMinus α β γ < 0 ∧ placeholderEigvalPlus α β γ < 0 ∧
      ∀ {x₀ : Fin 2 → ℝ}, x₀ ∈ mmDomain e₀ s₀ → ∀ {t : ℝ}, 0 ≤ t →
        matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) x₀ t ∈ mmDomain e₀ s₀ := by
  intro α β γ
  have hk₁s₀ : k₁ * s₀ < k₂ := by
    rw [vanSlykeCullenConst_def, lt_div_iff₀ hk₁] at hlt; linarith
  have hα : 0 < α := mul_pos hk₁ he₀
  have hγ : 0 < γ := add_pos_of_nonneg_of_pos hkm₁ hk₂
  have hdet : 0 < placeholderDet α β γ := by
    dsimp only [placeholderDet, β, γ]
    exact mul_pos hα (by linarith)
  have hΔ_nn : 0 ≤ placeholderDisc α β γ := by
    rw [placeholderDisc_eq_trace_sq_sub_four_det]
    dsimp only [placeholderDisc, placeholderTrace, placeholderDet]
    nlinarith [sq_nonneg (α - γ), mul_nonneg hα.le (by positivity : 0 ≤ β)]
  have hsq_lt : placeholderDisc α β γ < (α + γ) ^ 2 := by
    rw [placeholderDisc_eq_trace_sq_sub_four_det]
    dsimp only [placeholderTrace]
    linarith
  have hsqrt_lt : Real.sqrt (placeholderDisc α β γ) < α + γ := by
    calc Real.sqrt (placeholderDisc α β γ)
      _ < Real.sqrt ((α + γ) ^ 2) := Real.sqrt_lt_sqrt hΔ_nn hsq_lt
      _ = α + γ := Real.sqrt_sq (by linarith)
  have hlam1_neg : placeholderEigvalPlus α β γ < 0 := by
    dsimp only [placeholderEigvalPlus]; linarith
  have hlam2_neg : placeholderEigvalMinus α β γ < 0 := by
    dsimp only [placeholderEigvalMinus]
    linarith [Real.sqrt_nonneg (placeholderDisc α β γ)]
  exact ⟨hlam2_neg, hlam1_neg, fun {x₀} hx₀ {t} ht ↦
    mmUpper_mem_mmDomain hk₁ hkm₁ he₀.le hs₀ hlt.le hx₀ ht⟩

end Remark1

end Papers.arxiv_2403_05507

end
