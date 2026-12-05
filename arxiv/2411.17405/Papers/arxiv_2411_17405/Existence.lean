/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hieu Giang, "Existence and uniqueness
   results for a nonlinear Budiansky-Sanders shell model", arXiv:2411.17405,
   https://arxiv.org/abs/2411.17405. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17405.FirstVariation
public import Papers.arxiv_2411_17405.SpecialForces

/-!
# Existence of Minimizers for the Nonlinear Budiansky--Sanders Shell Model

Formalizes Section 4 and the main existence theorems (`\ref{s4-t1}` and
`\ref{s1-t1}`) of Trung Hieu Giang, *Existence and uniqueness results for a nonlinear
Budiansky-Sanders shell model* (`arXiv:2411.17405v1`):

## Main declarations

* `Papers.arxiv_2411_17405.covariantKorn_H10`: the Riemannian/covariant Korn inequality on
  $(W^{1,2}_0(\Omega))^2$ (Lemma `\ref{s4-l1}` of `main.tex`).
* `Papers.arxiv_2411_17405.exists_admissibleNorm_le_strainBending`: equivalence of the linear
  membrane--bending seminorm with $\|\cdot\|_{\mathbb{X}_0}$ (`\eqref{s5-e5}`).
* `Papers.arxiv_2411_17405.exists_normalRot_L4_sq_le_bending` and
  `Papers.arxiv_2411_17405.exists_admissibleNorm_le_modifiedStrainBending`: $L^4(\Omega)$ control
  of the normal rotation $\varphi(\boldsymbol{\eta})$ and nonlinear strain--bending bound
  (`\eqref{s5-e6}`).
* `Papers.arxiv_2411_17405.totalEnergy_ge_step1`: sharp Step 1 coercive lower bound on
  $J_{BS}(\boldsymbol{\eta})$ near a special force $\overline{\boldsymbol{f}} \in \mathcal{A}$
  (`\eqref{s5-e1}`--`\eqref{s5-e2}`), retaining the area-derivative remainder
  $\partial_1\sqrt{a} + \partial_2\sqrt{a}$.
* `Papers.arxiv_2411_17405.exists_minimizer_near_specialForce`,
  `Papers.arxiv_2411_17405.exists_minimizer_near_specialForce_of_areaDeriv_zero`, and
  `Papers.arxiv_2411_17405.exists_minimizer_small_force`: existence of global minimizers in
  $\mathbb{X}_0$ via Tonelli's direct method (Theorems `\ref{s4-t1}` and `\ref{s1-t1}`).
* `Papers.arxiv_2411_17405.cylinderShell` and
  `Papers.arxiv_2411_17405.partialDerivAreaSum_cylinderShell`: concrete cylindrical shell
  witness with constant area element ($\partial_1\sqrt{a} + \partial_2\sqrt{a} = 0$).

## Source correspondence

* Section 4, Lemma `\ref{s4-l1}`: `Papers.arxiv_2411_17405.covariantKorn_H10`.
* Section 4, Proof of Theorem `\ref{s4-t1}`, Step 1 (`\eqref{s5-e1}`--`\eqref{s5-e6}`):
  `Papers.arxiv_2411_17405.exists_admissibleNorm_le_strainBending`,
  `Papers.arxiv_2411_17405.exists_normalRot_L4_sq_le_bending`,
  `Papers.arxiv_2411_17405.exists_admissibleNorm_le_modifiedStrainBending`,
  `Papers.arxiv_2411_17405.totalEnergy_ge_step1`.
* Section 4, Theorem `\ref{s4-t1}` and Section 1, Theorem `\ref{s1-t1}`:
  `Papers.arxiv_2411_17405.exists_minimizer_near_specialForce`,
  `Papers.arxiv_2411_17405.exists_minimizer_near_specialForce_of_areaDeriv_zero`,
  `Papers.arxiv_2411_17405.exists_minimizer_small_force`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric ParametricSurface Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_17405

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Covariant Korn inequality and nonlinear strain--bending coercivity -/

/-- Covariant Korn inequality on `(W^{1,2}_0(Ω))^2` (Lemma `\ref{s4-l1}` of `main.tex`):
there exists `C_S > 0` such that
`∑_α ‖v_α‖_{1,2} ≤ C_S * ∑_{α,β} ‖v_{α|β} + v_{β|α}‖_2` for all `v ∈ (W^{1,2}_0(Ω))^2`. -/
theorem covariantKorn_H10 (G : ShellGeometry) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ v : SobolevH10Vec G.Ω,
        ∑ α : Fin 2, ‖(v α : W1p volume G.Ω 2)‖ ≤
          C_S * ∑ α : Fin 2, ∑ β : Fin 2,
            ‖covariantDeriv2D G.hb G.θ G.hΓ v α β +
              covariantDeriv2D G.hb G.θ G.hΓ v β α‖ :=
  ParametricSurface.riemannianKorn_H10 G.hb G.hV G.hclV G.hθ G.hnc G.hΓ

/-- Linear strain--bending coercivity on `AdmissibleSpace G` (first inequality of `\eqref{s5-e5}`
in `main.tex`): `‖η‖_{𝕏₀} ≤ C' * ∑_{α,β} (‖γ_{αβ}(η)‖_2 + ‖ρ^{BS}_{αβ}(η)‖_2)`. -/
theorem exists_admissibleNorm_le_strainBending (G : ShellGeometry) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ η : AdmissibleSpace G,
        admissibleNorm G η ≤
          C' * ∑ α : Fin 2, ∑ β : Fin 2,
            (‖linearMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖) := by
  obtain ⟨C, hC, hcoerc⟩ :=
    ParametricSurface.shellStrainBendingNorm_coercive G.hb G.hV G.hclV G.hθ G.hnc
  refine ⟨C, hC, fun η ↦ ?_⟩
  rw [admissibleNorm_def]
  simp_rw [linearMembraneStrain_def, modifiedBendingStrain_def]
  exact hcoerc η.1 η.2

private lemma sum_fin2_sq_le_sq_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

private lemma sq_sum_fin2_fin2_le (f : Fin 2 → Fin 2 → ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2, f α β) ^ 2 ≤
      4 * ∑ α : Fin 2, ∑ β : Fin 2, (f α β) ^ 2 := by
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (f 0 0 - f 0 1), sq_nonneg (f 0 0 - f 1 0),
    sq_nonneg (f 0 0 - f 1 1), sq_nonneg (f 0 1 - f 1 0),
    sq_nonneg (f 0 1 - f 1 1), sq_nonneg (f 1 0 - f 1 1)]

private lemma norm_covariantDeriv2D_symm_eq_two_mul_bending (G : ShellGeometry)
    (η : AdmissibleSpace G) (α β : Fin 2) :
    ‖covariantDeriv2D G.hb G.θ G.hΓ (normalRot G η) α β +
      covariantDeriv2D G.hb G.θ G.hΓ (normalRot G η) β α‖ =
      2 * ‖modifiedBendingStrain G η α β‖ := by
  rw [modifiedBendingStrain_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- Quadratic `L^4(Ω)` control of the linearized normal-rotation covector `φ(η)` by the
modified bending strain `ρ^{BS}(η)` (used in `\eqref{s5-e6}` of `main.tex`). -/
theorem exists_normalRot_L4_sq_le_bending (G : ShellGeometry) :
    ∃ C_rot : ℝ, 0 < C_rot ∧
      ∀ η : AdmissibleSpace G,
        ∑ α : Fin 2,
          (eLpNorm (W1p.value (normalRot G η α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
            (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2 ≤
          C_rot * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2 := by
  obtain ⟨C₄, hC₄, hL4⟩ := exists_w1p0_L4_bound G
  obtain ⟨C_S, hC_S, hkorn⟩ := covariantKorn_H10 G
  refine ⟨16 * C₄ ^ 2 * C_S ^ 2, by positivity, fun η ↦ ?_⟩
  let B : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖
  let B_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBsq_nn : 0 ≤ B_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hk_step : ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ ≤ 2 * C_S * B := by
    have hk := hkorn (normalRot G η)
    simp_rw [norm_covariantDeriv2D_symm_eq_two_mul_bending G η, ← Finset.mul_sum] at hk
    exact hk.trans_eq (by dsimp only [B]; ring)
  have hsq_w1p :
      ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ ^ 2 ≤ 16 * C_S ^ 2 * B_sq := by
    have hsum_sq :
        ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ ^ 2 ≤
          (∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖) ^ 2 := by
      simp only [Fin.sum_univ_two]
      exact sum_fin2_sq_le_sq_sum (norm_nonneg _) (norm_nonneg _)
    have hsq1 :
        (∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖) ^ 2 ≤ (2 * C_S * B) ^ 2 := by
      have hnn : 0 ≤ ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [hk_step]
    have hsq2 : B ^ 2 ≤ 4 * B_sq := sq_sum_fin2_fin2_le _
    calc ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ ^ 2
        ≤ (∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖) ^ 2 := hsum_sq
      _ ≤ (2 * C_S * B) ^ 2 := hsq1
      _ = 4 * C_S ^ 2 * B ^ 2 := by ring
      _ ≤ 4 * C_S ^ 2 * (4 * B_sq) := by nlinarith [sq_nonneg C_S]
      _ = 16 * C_S ^ 2 * B_sq := by ring
  have hsq_L4 :
      ∑ α : Fin 2,
        (eLpNorm (W1p.value (normalRot G η α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
          (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2 ≤
        C₄ ^ 2 * ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hα := hL4 (normalRot G η α)
    have hnn : 0 ≤ (eLpNorm (W1p.value (normalRot G η α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal := ENNReal.toReal_nonneg
    nlinarith [norm_nonneg (normalRot G η α : W1p volume G.Ω 2)]
  calc ∑ α : Fin 2,
        (eLpNorm (W1p.value (normalRot G η α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
          (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2
      ≤ C₄ ^ 2 * ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ ^ 2 := hsq_L4
    _ ≤ C₄ ^ 2 * (16 * C_S ^ 2 * B_sq) := by nlinarith [sq_nonneg C₄]
    _ = (16 * C₄ ^ 2 * C_S ^ 2) * B_sq := by ring

/-- Nonlinear strain--bending coercivity bound (`\eqref{s5-e6}` of `main.tex`):
`‖η‖_{𝕏₀} ≤ C' * (∑_{α,β} (‖G^{BS}_{αβ}(η)‖_2 + ‖ρ^{BS}_{αβ}(η)‖_2) + ∑_{α,β} ‖ρ^{BS}_{αβ}(η)‖_2²)`.
-/
theorem exists_admissibleNorm_le_modifiedStrainBending (G : ShellGeometry) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ η : AdmissibleSpace G,
        admissibleNorm G η ≤
          C' * ((∑ α : Fin 2, ∑ β : Fin 2,
              (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
            ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hlin⟩ := exists_admissibleNorm_le_strainBending G
  obtain ⟨C_rot, hC_rot, hrot⟩ := exists_normalRot_L4_sq_le_bending G
  refine ⟨C₀ * max 1 C_rot, by positivity, fun η ↦ ?_⟩
  let n₄ : Fin 2 → ℝ := fun α ↦
    (eLpNorm (W1p.value (normalRot G η α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
      (volume.restrict (G.Ω : Set ℝ²))).toReal
  have hγ_le (α β : Fin 2) :
      ‖linearMembraneStrain G η α β‖ ≤
        ‖modifiedMembraneStrain G η α β‖ + (1 / 4 : ℝ) * (n₄ α ^ 2 + n₄ β ^ 2) := by
    have hsub : linearMembraneStrain G η α β =
        modifiedMembraneStrain G η α β -
          (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G η α) (normalRot G η β) := by
      rw [modifiedMembraneStrain_def, add_sub_cancel_right]
    have hsmul :
        ‖(1 / 2 : ℝ) • w1p0MulL2 G (normalRot G η α) (normalRot G η β)‖ ≤
          (1 / 2 : ℝ) * (n₄ α * n₄ β) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_w1p0MulL2_le G (normalRot G η α) (normalRot G η β)) (by positivity)
    have hamgm : (1 / 2 : ℝ) * (n₄ α * n₄ β) ≤ (1 / 4 : ℝ) * (n₄ α ^ 2 + n₄ β ^ 2) := by
      nlinarith [sq_nonneg (n₄ α - n₄ β)]
    calc ‖linearMembraneStrain G η α β‖
        ≤ ‖modifiedMembraneStrain G η α β‖ +
            ‖(1 / 2 : ℝ) • w1p0MulL2 G (normalRot G η α) (normalRot G η β)‖ := by
          rw [hsub]; exact norm_sub_le _ _
      _ ≤ ‖modifiedMembraneStrain G η α β‖ + (1 / 4 : ℝ) * (n₄ α ^ 2 + n₄ β ^ 2) := by
          linarith
  have hsum_quad :
      (∑ α : Fin 2, ∑ β : Fin 2, (1 / 4 : ℝ) * (n₄ α ^ 2 + n₄ β ^ 2)) =
        ∑ α : Fin 2, n₄ α ^ 2 := by
    simp only [Fin.sum_univ_two]
    ring
  have hsum_le :
      (∑ α : Fin 2, ∑ β : Fin 2,
          (‖linearMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) ≤
        (∑ α : Fin 2, ∑ β : Fin 2,
          (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
          C_rot * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2 := by
    have h1 :
        (∑ α : Fin 2, ∑ β : Fin 2,
            (‖linearMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) ≤
          ∑ α : Fin 2, ∑ β : Fin 2,
            ((‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖) +
              (1 / 4 : ℝ) * (n₄ α ^ 2 + n₄ β ^ 2)) :=
      Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ by
        linarith [hγ_le α β]
    simp_rw [Finset.sum_add_distrib, hsum_quad] at h1
    simp only [Finset.sum_add_distrib]
    linarith [h1, hrot η]
  have hBsq_nn : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_nn :
      0 ≤ ∑ α : Fin 2, ∑ β : Fin 2,
        (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfactor :
      (∑ α : Fin 2, ∑ β : Fin 2,
          (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
        C_rot * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2 ≤
      max 1 C_rot *
        ((∑ α : Fin 2, ∑ β : Fin 2,
            (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
          ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) := by
    have h1 : 1 ≤ max 1 C_rot := le_max_left 1 C_rot
    have h2 : C_rot ≤ max 1 C_rot := le_max_right 1 C_rot
    nlinarith
  calc admissibleNorm G η
      ≤ C₀ * ∑ α : Fin 2, ∑ β : Fin 2,
          (‖linearMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖) := hlin η
    _ ≤ C₀ * ((∑ α : Fin 2, ∑ β : Fin 2,
            (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
          C_rot * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hC₀.le
    _ ≤ C₀ * (max 1 C_rot *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
            ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hfactor hC₀.le
    _ = (C₀ * max 1 C_rot) *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
            ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) := by ring

/-! ### Sharp Step 1 lower bound on `J_{BS}` near a special applied force -/

private lemma norm_continuousOnClosureMulL_le_of_bound (G : ShellGeometry) {ψ : ℝ² → ℝ}
    (hψ : ContinuousOn ψ (closure (G.Ω : Set ℝ²))) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ (G.Ω : Set ℝ²), |ψ y| ≤ M)
    (u : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    ‖continuousOnClosureMulL G.hb hψ u‖ ≤ M * ‖u‖ := by
  have hae : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      ‖continuousOnClosureMulL G.hb hψ u y‖ ≤
        ‖(M • u : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) y‖ := by
    filter_upwards [continuousOnClosureMulL_apply_ae G.hb hψ u,
      Lp.coeFn_smul M u, ae_restrict_mem G.Ω.isOpen.measurableSet] with y h1 h2 hyΩ
    simp only [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM y hyΩ) (abs_nonneg _)
  have heLp := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable _) hae
  have hfin : eLpNorm (M • u) 2 (volume.restrict (G.Ω : Set ℝ²)) ≠ ⊤ := Lp.eLpNorm_ne_top _
  have hto := ENNReal.toReal_mono hfin heLp
  rw [← Lp.norm_def, ← Lp.norm_def, norm_smul, Real.norm_of_nonneg hM0] at hto
  exact hto

private lemma sum_dispComp_norm_le_admissibleNorm (G : ShellGeometry) (η : AdmissibleSpace G) :
    ∑ i : Fin 3, ‖dispComp G η i‖ ≤ admissibleNorm G η := by
  rw [Fin.sum_univ_three, dispComp_zero, dispComp_one, dispComp_two, admissibleNorm_def,
    Fin.sum_univ_two]
  have h0 : ‖W1p.value (η.1 0 : W1p volume G.Ω 2)‖ ≤ ‖(η.1 0 : W1p volume G.Ω 2)‖ :=
    W1p.norm_value_le _
  have h1 : ‖W1p.value (η.1 1 : W1p volume G.Ω 2)‖ ≤ ‖(η.1 1 : W1p volume G.Ω 2)‖ :=
    W1p.norm_value_le _
  have h2 : ‖Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2)‖ ≤ ‖(η.2 : Wkp volume G.Ω 2 2)‖ :=
    Wkp.norm_value_le 2 _
  linarith

private lemma force_integral_eq_sum_inner (G : ShellGeometry) (k : ForceField G)
    (η : AdmissibleSpace G) :
    (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, k i y * dispComp G η i y) * areaElement G.θ y) =
      ∑ i : Fin 3, ⟪continuousOnClosureMulL G.hb G.harea_cont (k i), dispComp G η i⟫_ℝ := by
  have hterm (i : Fin 3) :
      ⟪continuousOnClosureMulL G.hb G.harea_cont (k i), dispComp G η i⟫_ℝ =
        ∫ y in (G.Ω : Set ℝ²),
          continuousOnClosureMulL G.hb G.harea_cont (k i) y * dispComp G η i y := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1; ext y; exact mul_comm _ _
  have hint (i : Fin 3) :
      Integrable (fun y ↦ continuousOnClosureMulL G.hb G.harea_cont (k i) y * dispComp G η i y)
        (volume.restrict (G.Ω : Set ℝ²)) :=
    lp2_integrable_mul (continuousOnClosureMulL G.hb G.harea_cont (k i)) (dispComp G η i)
  have hsum_int :
      (∫ y in (G.Ω : Set ℝ²),
          continuousOnClosureMulL G.hb G.harea_cont (k 0) y * dispComp G η 0 y) +
        (∫ y in (G.Ω : Set ℝ²),
          continuousOnClosureMulL G.hb G.harea_cont (k 1) y * dispComp G η 1 y) +
        (∫ y in (G.Ω : Set ℝ²),
          continuousOnClosureMulL G.hb G.harea_cont (k 2) y * dispComp G η 2 y) =
      ∫ y in (G.Ω : Set ℝ²),
        (continuousOnClosureMulL G.hb G.harea_cont (k 0) y * dispComp G η 0 y +
          continuousOnClosureMulL G.hb G.harea_cont (k 1) y * dispComp G η 1 y +
          continuousOnClosureMulL G.hb G.harea_cont (k 2) y * dispComp G η 2 y) :=
    (congrArg (· + ∫ y in (G.Ω : Set ℝ²),
        continuousOnClosureMulL G.hb G.harea_cont (k 2) y * dispComp G η 2 y)
      (integral_add (hint 0) (hint 1)).symm).trans
      (integral_add ((hint 0).add (hint 1)) (hint 2)).symm
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2, hsum_int]
  have ha0 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont (k 0)
  have ha1 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont (k 1)
  have ha2 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont (k 2)
  have hall := (ha0.and ha1).and ha2
  apply integral_congr_ae
  filter_upwards [hall] with y ⟨⟨h0, h1⟩, h2⟩
  simp only [Fin.sum_univ_three, h0, h1, h2]
  ring

private lemma abs_perturbation_pairing_le (G : ShellGeometry) {aMax : ℝ} (haMax0 : 0 ≤ aMax)
    (haMax : ∀ y ∈ (G.Ω : Set ℝ²), areaElement G.θ y ≤ aMax)
    (h : ForceField G) (η : AdmissibleSpace G) :
    |∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, h i y * dispComp G η i y) * areaElement G.θ y| ≤
      aMax * max ‖h 0‖ (max ‖h 1‖ ‖h 2‖) * admissibleNorm G η := by
  let l : ℝ := max ‖h 0‖ (max ‖h 1‖ ‖h 2‖)
  have hl_nn : 0 ≤ l := le_trans (norm_nonneg (h 0)) (le_max_left _ _)
  have ha_abs (y : ℝ²) (hy : y ∈ (G.Ω : Set ℝ²)) : |areaElement G.θ y| ≤ aMax := by
    rw [abs_of_nonneg (G.harea_pos (subset_closure hy)).le]
    exact haMax y hy
  have hi (i : Fin 3) :
      |⟪continuousOnClosureMulL G.hb G.harea_cont (h i), dispComp G η i⟫_ℝ| ≤
        aMax * l * ‖dispComp G η i‖ := by
    have hhi : ‖h i‖ ≤ l := by
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    calc |⟪continuousOnClosureMulL G.hb G.harea_cont (h i), dispComp G η i⟫_ℝ|
        ≤ ‖continuousOnClosureMulL G.hb G.harea_cont (h i)‖ * ‖dispComp G η i‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (aMax * ‖h i‖) * ‖dispComp G η i‖ :=
          mul_le_mul_of_nonneg_right
            (norm_continuousOnClosureMulL_le_of_bound G G.harea_cont haMax0 ha_abs (h i))
            (norm_nonneg _)
      _ ≤ (aMax * l) * ‖dispComp G η i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi haMax0) (norm_nonneg _)
  rw [force_integral_eq_sum_inner]
  calc |∑ i : Fin 3, ⟪continuousOnClosureMulL G.hb G.harea_cont (h i), dispComp G η i⟫_ℝ|
      ≤ ∑ i : Fin 3, |⟪continuousOnClosureMulL G.hb G.harea_cont (h i), dispComp G η i⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, (aMax * l * ‖dispComp G η i‖) :=
        Finset.sum_le_sum fun i _ ↦ hi i
    _ = aMax * l * ∑ i : Fin 3, ‖dispComp G η i‖ := by rw [← Finset.mul_sum]
    _ ≤ aMax * l * admissibleNorm G η :=
        mul_le_mul_of_nonneg_left (sum_dispComp_norm_le_admissibleNorm G η)
          (mul_nonneg haMax0 hl_nn)

private lemma abs_specialForce_pairing_le (G : ShellGeometry) {aMax C_S : ℝ}
    (haMax0 : 0 ≤ aMax) (haMax : ∀ y ∈ (G.Ω : Set ℝ²), areaElement G.θ y ≤ aMax)
    (hkorn : ∀ v : SobolevH10Vec G.Ω,
      ∑ α : Fin 2, ‖(v α : W1p volume G.Ω 2)‖ ≤
        C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D G.hb G.θ G.hΓ v α β +
            covariantDeriv2D G.hb G.θ G.hΓ v β α‖)
    {fbar : ForceField G} {g : W1p volume G.Ω 2} (hfbar : IsSpecialForceWitness G fbar g)
    {M_a : ℝ} (hMa0 : 0 ≤ M_a) (hMa : ∀ y ∈ (G.Ω : Set ℝ²), |partialDerivAreaSum G y| ≤ M_a)
    (η : AdmissibleSpace G) :
    |∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, fbar i y * dispComp G η i y) * areaElement G.θ y| ≤
      (2 * aMax * C_S) * ‖(g : W1p volume G.Ω 2)‖ *
        (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖) +
      M_a * ‖(g : W1p volume G.Ω 2)‖ * admissibleNorm G η := by
  have ha_abs (y : ℝ²) (hy : y ∈ (G.Ω : Set ℝ²)) : |areaElement G.θ y| ≤ aMax := by
    rw [abs_of_nonneg (G.harea_pos (subset_closure hy)).le]
    exact haMax y hy
  let φ_sum : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    W1p.value (normalRot G η 0 : W1p volume G.Ω 2) +
      W1p.value (normalRot G η 1 : W1p volume G.Ω 2)
  have hI1 :
      (∫ y in (G.Ω : Set ℝ²),
          W1p.value g y *
            (W1p.value (normalRot G η 0 : W1p volume G.Ω 2) y +
              W1p.value (normalRot G η 1 : W1p volume G.Ω 2) y) * areaElement G.θ y) =
        ⟪W1p.value g, continuousOnClosureMulL G.hb G.harea_cont φ_sum⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    have ha1 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont φ_sum
    have ha2 := Lp.coeFn_add (W1p.value (normalRot G η 0 : W1p volume G.Ω 2))
      (W1p.value (normalRot G η 1 : W1p volume G.Ω 2))
    filter_upwards [ha1.and ha2] with y ⟨h1, h2⟩
    dsimp only [φ_sum] at h1
    rw [h1, h2, Pi.add_apply]
    ring
  have hI2 :
      (∫ y in (G.Ω : Set ℝ²),
          W1p.value g y * Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2) y * partialDerivAreaSum G y) =
        ⟪W1p.value g,
          continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
            (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    filter_upwards [continuousOnClosureMulL_apply_ae G.hb (continuousOn_partialDerivAreaSum G)
      (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))] with y h1
    rw [h1]
    ring
  have hφ_norm :
      ‖φ_sum‖ ≤ 2 * C_S * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ := by
    have hk := hkorn (normalRot G η)
    simp_rw [norm_covariantDeriv2D_symm_eq_two_mul_bending G η, ← Finset.mul_sum] at hk
    have htri : ‖φ_sum‖ ≤ ∑ α : Fin 2, ‖(normalRot G η α : W1p volume G.Ω 2)‖ := by
      rw [Fin.sum_univ_two]
      exact (norm_add_le _ _).trans
        (add_le_add (W1p.norm_value_le _) (W1p.norm_value_le _))
    exact htri.trans (hk.trans_eq (by ring))
  have hb1 :
      |⟪W1p.value g, continuousOnClosureMulL G.hb G.harea_cont φ_sum⟫_ℝ| ≤
        (2 * aMax * C_S) * ‖(g : W1p volume G.Ω 2)‖ *
          (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖) := by
    calc |⟪W1p.value g, continuousOnClosureMulL G.hb G.harea_cont φ_sum⟫_ℝ|
        ≤ ‖W1p.value g‖ * ‖continuousOnClosureMulL G.hb G.harea_cont φ_sum‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖(g : W1p volume G.Ω 2)‖ * (aMax * ‖φ_sum‖) :=
          mul_le_mul (W1p.norm_value_le g)
            (norm_continuousOnClosureMulL_le_of_bound G G.harea_cont haMax0 ha_abs φ_sum)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖(g : W1p volume G.Ω 2)‖ *
            (aMax * (2 * C_S * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_norm haMax0) (norm_nonneg _)
      _ = (2 * aMax * C_S) * ‖(g : W1p volume G.Ω 2)‖ *
            (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖) := by ring
  have hb2 :
      |⟪W1p.value g,
          continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
            (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))⟫_ℝ| ≤
        M_a * ‖(g : W1p volume G.Ω 2)‖ * admissibleNorm G η := by
    have hη2_le : ‖Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2)‖ ≤ admissibleNorm G η :=
      (Wkp.norm_value_le 2 _).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    calc |⟪W1p.value g,
            continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
              (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))⟫_ℝ|
        ≤ ‖W1p.value g‖ *
            ‖continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
              (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖(g : W1p volume G.Ω 2)‖ * (M_a * ‖Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2)‖) :=
          mul_le_mul (W1p.norm_value_le g)
            (norm_continuousOnClosureMulL_le_of_bound G
              (continuousOn_partialDerivAreaSum G) hMa0 hMa _)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖(g : W1p volume G.Ω 2)‖ * (M_a * admissibleNorm G η) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη2_le hMa0) (norm_nonneg _)
      _ = M_a * ‖(g : W1p volume G.Ω 2)‖ * admissibleNorm G η := by ring
  rw [specialForce_pairing_eq G hfbar η, hI1, hI2]
  calc |-⟪W1p.value g, continuousOnClosureMulL G.hb G.harea_cont φ_sum⟫_ℝ -
          ⟪W1p.value g,
            continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
              (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))⟫_ℝ|
      ≤ |-⟪W1p.value g, continuousOnClosureMulL G.hb G.harea_cont φ_sum⟫_ℝ| +
          |⟪W1p.value g,
            continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
              (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))⟫_ℝ| := abs_sub _ _
    _ = |⟪W1p.value g, continuousOnClosureMulL G.hb G.harea_cont φ_sum⟫_ℝ| +
          |⟪W1p.value g,
            continuousOnClosureMulL G.hb (continuousOn_partialDerivAreaSum G)
              (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2))⟫_ℝ| := by rw [abs_neg]
    _ ≤ (2 * aMax * C_S) * ‖(g : W1p volume G.Ω 2)‖ *
          (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖) +
        M_a * ‖(g : W1p volume G.Ω 2)‖ * admissibleNorm G η := add_le_add hb1 hb2

/-- Sharp Step 1 coercive lower bound on `J_{BS}(η)` near a special force `fbar ∈ specialForceSet G`
generated by `g ∈ W^{1,2}(Ω)` (`\eqref{s5-e1}`--`\eqref{s5-e2}` of `main.tex`), explicitly
retaining the area-derivative remainder `M_a * ‖g‖_{1,2} * ‖η‖_{𝕏₀}` where `M_a` bounds
`|∂_0 √a + ∂_1 √a|` on `Ω`. -/
theorem totalEnergy_ge_step1 (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ c_W C₁ C₂ : ℝ, 0 < c_W ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (fbar f h : ForceField G) (g : W1p volume G.Ω 2),
        IsSpecialForceWitness G fbar g →
        (∀ i : Fin 3, f i = fbar i + h i) →
        ∀ {M_a : ℝ}, 0 ≤ M_a →
          (∀ y ∈ (G.Ω : Set ℝ²), |partialDerivAreaSum G y| ≤ M_a) →
          ∀ η : AdmissibleSpace G,
            let l : ℝ := max ‖h 0‖ (max ‖h 1‖ ‖h 2‖)
            c_W * (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η α β‖ ^ 2 +
                ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) -
              C₁ * ‖(g : W1p volume G.Ω 2)‖ *
                (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖) -
              C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * admissibleNorm G η ≤
                totalEnergy G ε lam mu f η := by
  obtain ⟨c_W, hc_W, hstored⟩ := storedEnergy_lower_bound G hε0 hε1 hlam hmu
  obtain ⟨C_S, hC_S, hkorn⟩ := covariantKorn_H10 G
  obtain ⟨aMin, aMax, haMin_pos, ha_le, haBounds⟩ := G.areaBounds
  have haMax_pos : 0 < aMax := lt_of_lt_of_le haMin_pos ha_le
  refine ⟨c_W, 2 * aMax * C_S, max aMax 1, hc_W, by positivity, by positivity, ?_⟩
  intro fbar f h g hfbar hsplit M_a hMa0 hMa η l
  have hforce_split :
      (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y) =
        (∫ y in (G.Ω : Set ℝ²),
            (∑ i : Fin 3, fbar i y * dispComp G η i y) * areaElement G.θ y) +
          (∫ y in (G.Ω : Set ℝ²),
            (∑ i : Fin 3, h i y * dispComp G η i y) * areaElement G.θ y) := by
    rw [force_integral_eq_sum_inner G f η, force_integral_eq_sum_inner G fbar η,
      force_integral_eq_sum_inner G h η, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit i, map_add, inner_add_left]
  have hfbar_abs := abs_specialForce_pairing_le G haMax_pos.le (fun y hy ↦ (haBounds y hy).2)
    hkorn hfbar hMa0 hMa η
  have hh_abs := abs_perturbation_pairing_le G haMax_pos.le (fun y hy ↦ (haBounds y hy).2) h η
  have hC₂_part :
      aMax * l * admissibleNorm G η + M_a * ‖(g : W1p volume G.Ω 2)‖ * admissibleNorm G η ≤
        max aMax 1 * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * admissibleNorm G η := by
    have ha1 : aMax ≤ max aMax 1 := le_max_left aMax 1
    have ha2 : (1 : ℝ) ≤ max aMax 1 := le_max_right aMax 1
    have hnn1 : 0 ≤ l * admissibleNorm G η :=
      mul_nonneg (le_trans (norm_nonneg (h 0)) (le_max_left _ _)) (admissibleNorm_nonneg G η)
    have hnn2 : 0 ≤ M_a * ‖(g : W1p volume G.Ω 2)‖ * admissibleNorm G η :=
      mul_nonneg (mul_nonneg hMa0 (norm_nonneg _)) (admissibleNorm_nonneg G η)
    nlinarith
  rw [totalEnergy_def, hforce_split]
  linarith [hstored η, le_abs_self
      (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, fbar i y * dispComp G η i y) * areaElement G.θ y),
    le_abs_self
      (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, h i y * dispComp G η i y) * areaElement G.θ y)]

/-! ### Existence of minimizers (Theorems `\ref{s4-t1}` & `\ref{s1-t1}`) -/

private lemma exists_ball_pos_of_step1_bound (G : ShellGeometry) {ε lam mu : ℝ}
    (f : ForceField G) (g : W1p volume G.Ω 2) {c_W C₁ C₂ C' M_a l : ℝ}
    (hc_W : 0 < c_W) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC' : 0 < C')
    (hMa0 : 0 ≤ M_a) (hl0 : 0 ≤ l)
    (hsmall : C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * C' ≤ c_W / 4)
    (hadm : ∀ η : AdmissibleSpace G,
      admissibleNorm G η ≤
        C' * ((∑ α : Fin 2, ∑ β : Fin 2,
            (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) +
          ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2))
    (hstep1 : ∀ η : AdmissibleSpace G,
      c_W * (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η α β‖ ^ 2 +
          ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) -
        C₁ * ‖(g : W1p volume G.Ω 2)‖ *
          (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖) -
        C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * admissibleNorm G η ≤
          totalEnergy G ε lam mu f η) :
    ∃ R : ℝ, 0 < R ∧
      ∀ η : AdmissibleSpace G, R < ‖η‖ → 0 < totalEnergy G ε lam mu f η := by
  let K_B : ℝ := C₁ * ‖(g : W1p volume G.Ω 2)‖ + c_W / 4
  have hKB_pos : 0 < K_B := by positivity
  let M₀ : ℝ := (c_W / 8 + 4 * K_B ^ 2 / c_W) / (c_W / 2)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  refine ⟨C' * (4 * Real.sqrt M₀ + M₀) + 1, by positivity, fun η hηR ↦ ?_⟩
  by_contra hle
  push Not at hle
  let M_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η α β‖ ^ 2
  let B_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2
  let M_sum : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η α β‖
  let B_sum : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖
  have hM_nn : 0 ≤ M_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB_nn : 0 ≤ B_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMsq_nn : 0 ≤ M_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBsq_nn : 0 ≤ B_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoeff_nn : 0 ≤ C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) := by positivity
  have hS_split :
      (∑ α : Fin 2, ∑ β : Fin 2,
          (‖modifiedMembraneStrain G η α β‖ + ‖modifiedBendingStrain G η α β‖)) =
        M_sum + B_sum := by
    simp only [Finset.sum_add_distrib]; rfl
  have hadm' : admissibleNorm G η ≤ C' * (M_sum + B_sum + B_sq) := by
    have h := hadm η
    rwa [hS_split] at h
  have hlin_term :
      C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * admissibleNorm G η ≤
        (c_W / 4) * (M_sum + B_sum + B_sq) := by
    calc C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * admissibleNorm G η
        ≤ C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * (C' * (M_sum + B_sum + B_sq)) :=
          mul_le_mul_of_nonneg_left hadm' hcoeff_nn
      _ = (C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * C') * (M_sum + B_sum + B_sq) := by ring
      _ ≤ (c_W / 4) * (M_sum + B_sum + B_sq) :=
          mul_le_mul_of_nonneg_right hsmall (by linarith)
  have hM_quad : -(c_W / 8) ≤ (c_W / 2) * M_sq - (c_W / 4) * M_sum := by
    have h1 : M_sum ^ 2 ≤ 4 * M_sq := sq_sum_fin2_fin2_le _
    have h2 : 0 ≤ (c_W / 8) * (M_sum - 1) ^ 2 := by positivity
    nlinarith
  have hB_quad : -(4 * K_B ^ 2 / c_W) ≤ (c_W / 4) * B_sq - K_B * B_sum := by
    have h1 : B_sum ^ 2 ≤ 4 * B_sq := sq_sum_fin2_fin2_le _
    have h2 : 0 ≤ (c_W / 16) * (B_sum - 8 * K_B / c_W) ^ 2 := by positivity
    have hsq_id :
        (c_W / 16) * (B_sum - 8 * K_B / c_W) ^ 2 =
          (c_W / 16) * B_sum ^ 2 - K_B * B_sum + 4 * K_B ^ 2 / c_W := by
      field_simp; ring
    nlinarith
  have hcoerc_sum : (c_W / 2) * (M_sq + B_sq) ≤ c_W / 8 + 4 * K_B ^ 2 / c_W := by
    have hs1 :
        c_W * (M_sq + B_sq) - C₁ * ‖(g : W1p volume G.Ω 2)‖ * B_sum -
          C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * admissibleNorm G η ≤ 0 :=
      (hstep1 η).trans hle
    dsimp only [K_B] at hB_quad
    linarith
  have hsum_le_M₀ : M_sq + B_sq ≤ M₀ := by
    rw [le_div_iff₀ (half_pos hc_W), mul_comm]
    exact hcoerc_sum
  have hM_sqrt : M_sum ≤ 2 * Real.sqrt M₀ := by
    have h1 : M_sum ^ 2 ≤ (2 * Real.sqrt M₀) ^ 2 := by
      calc M_sum ^ 2 ≤ 4 * M_sq := sq_sum_fin2_fin2_le _
        _ ≤ 4 * M₀ := by linarith
        _ = 4 * Real.sqrt M₀ ^ 2 := by rw [Real.sq_sqrt hM₀_nn]
        _ = (2 * Real.sqrt M₀) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg M₀]
  have hB_sqrt : B_sum ≤ 2 * Real.sqrt M₀ := by
    have h1 : B_sum ^ 2 ≤ (2 * Real.sqrt M₀) ^ 2 := by
      calc B_sum ^ 2 ≤ 4 * B_sq := sq_sum_fin2_fin2_le _
        _ ≤ 4 * M₀ := by linarith
        _ = 4 * Real.sqrt M₀ ^ 2 := by rw [Real.sq_sqrt hM₀_nn]
        _ = (2 * Real.sqrt M₀) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg M₀]
  have hnorm_le : ‖η‖ ≤ C' * (4 * Real.sqrt M₀ + M₀) := by
    calc ‖η‖ ≤ admissibleNorm G η := norm_le_admissibleNorm G η
      _ ≤ C' * (M_sum + B_sum + B_sq) := hadm'
      _ ≤ C' * (4 * Real.sqrt M₀ + M₀) := by nlinarith
  linarith

/-- Existence of a global minimizer for `J_{BS}` in `𝕏₀` near a special applied force
`fbar ∈ specialForceSet G` (Theorem `\ref{s4-t1}` of `main.tex`), under the smallness condition
`M_a * ‖g‖_{1,2} < δ₀` on the area-derivative remainder `M_a ≥ sup_Ω |∂_0 √a + ∂_1 √a|`. -/
theorem exists_minimizer_near_specialForce (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (fbar : ForceField G) (g : W1p volume G.Ω 2),
        IsSpecialForceWitness G fbar g →
        ∀ {M_a : ℝ}, 0 ≤ M_a →
          (∀ y ∈ (G.Ω : Set ℝ²), |partialDerivAreaSum G y| ≤ M_a) →
          M_a * ‖(g : W1p volume G.Ω 2)‖ < δ₀ →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ h : ForceField G,
              max ‖h 0‖ (max ‖h 1‖ ‖h 2‖) < δ →
              ∃ η₀ : AdmissibleSpace G,
                IsMinOn (totalEnergy G ε lam mu (fun i ↦ fbar i + h i)) Set.univ η₀ := by
  obtain ⟨c_W, C₁, C₂, hc_W, hC₁, hC₂, hstep1⟩ := totalEnergy_ge_step1 G hε0 hε1 hlam hmu
  obtain ⟨C', hC', hadm⟩ := exists_admissibleNorm_le_modifiedStrainBending G
  refine ⟨c_W / (4 * C₂ * C'), by positivity, fun fbar g hfbar M_a hMa0 hMa hg_small ↦ ?_⟩
  refine ⟨c_W / (4 * C₂ * C') - M_a * ‖(g : W1p volume G.Ω 2)‖, sub_pos.mpr hg_small,
    fun h hh_small ↦ ?_⟩
  let l : ℝ := max ‖h 0‖ (max ‖h 1‖ ‖h 2‖)
  have hl0 : 0 ≤ l := le_trans (norm_nonneg (h 0)) (le_max_left _ _)
  have hsmall : C₂ * (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * C' ≤ c_W / 4 := by
    have hsum : l + M_a * ‖(g : W1p volume G.Ω 2)‖ ≤ c_W / (4 * C₂ * C') := by linarith
    have hmul : (l + M_a * ‖(g : W1p volume G.Ω 2)‖) * (4 * C₂ * C') ≤ c_W :=
      (le_div_iff₀ (by positivity)).mp hsum
    linarith
  let f : ForceField G := fun i ↦ fbar i + h i
  obtain ⟨R, hR, houtside⟩ := exists_ball_pos_of_step1_bound G f g hc_W hC₁ hC₂ hC'
    hMa0 hl0 hsmall hadm (fun η ↦ hstep1 fbar f h g hfbar (fun _ ↦ rfl) hMa0 hMa η)
  obtain ⟨η₀, hη₀_mem, hη₀_min, _⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      (surjective_inclusionInDoubleDual_admissibleSpace G)
      ⟨0, Metric.mem_closedBall_self hR.le⟩
      (Metric.isClosed_closedBall.isWeakSeqClosed_of_convex (convex_closedBall 0 R))
      ((totalEnergy_isWeakSeqLowerSemicontinuous G hε0 hlam hmu f).isWeakSeqLowerSemicontinuousOn
        (Metric.closedBall 0 R))
      (Or.inl Metric.isBounded_closedBall)
  refine ⟨η₀, isMinOn_iff.mpr fun η _ ↦ ?_⟩
  by_cases hη : η ∈ Metric.closedBall (0 : AdmissibleSpace G) R
  · exact EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hη₀_min η hη)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hη
    have h0_le : totalEnergy G ε lam mu f η₀ ≤ totalEnergy G ε lam mu f 0 :=
      EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hη₀_min 0 (Metric.mem_closedBall_self hR.le))
    rw [totalEnergy_zero] at h0_le
    exact h0_le.trans (houtside η hη).le

/-- Unrestricted-magnitude special force existence corollary of Theorem `\ref{s4-t1}`:
whenever `∂_0 √a + ∂_1 √a = 0` on `Ω` (e.g. cylindrical shells and flat plates), for every special
force `fbar ∈ specialForceSet G` of arbitrary magnitude there exists `δ > 0` such that `J_{BS}`
admits a global minimizer in `𝕏₀` for every perturbation `f = fbar + h` with `max_i ‖h^i‖_2 < δ`. -/
theorem exists_minimizer_near_specialForce_of_areaDeriv_zero (G : ShellGeometry)
    (harea_zero : ∀ y ∈ (G.Ω : Set ℝ²), partialDerivAreaSum G y = 0)
    {ε lam mu : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu)
    {fbar : ForceField G} (hfbar : fbar ∈ specialForceSet G) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ForceField G,
        max ‖h 0‖ (max ‖h 1‖ ‖h 2‖) < δ →
        ∃ η₀ : AdmissibleSpace G,
          IsMinOn (totalEnergy G ε lam mu (fun i ↦ fbar i + h i)) Set.univ η₀ := by
  obtain ⟨δ₀, hδ₀, hmain⟩ := exists_minimizer_near_specialForce G hε0 hε1 hlam hmu
  obtain ⟨g, hg⟩ := hfbar
  exact hmain fbar g hg (M_a := 0) le_rfl
    (fun y hy ↦ by simp [harea_zero y hy]) (by simpa using hδ₀)

/-- Existence of a global minimizer in `𝕏₀` for arbitrary smooth shell geometries under
sufficiently small applied forces `f ∈ (L²(Ω))³` (Theorem `\ref{s1-t1}` of `main.tex`, obtained at
`fbar = 0` without requiring smallness of the Christoffel symbols). -/
theorem exists_minimizer_small_force (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ForceField G,
        max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ →
        ∃ η₀ : AdmissibleSpace G,
          IsMinOn (totalEnergy G ε lam mu f) Set.univ η₀ := by
  obtain ⟨M_a, hMa0, hMa⟩ :
      ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ y ∈ (G.Ω : Set ℝ²), |partialDerivAreaSum G y| ≤ M_a := by
    rcases (G.Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun y hy ↦ by rw [hemp] at hy; exact False.elim hy⟩
    · obtain ⟨y₀, _, hmax⟩ := G.hb.isCompact_closure.exists_isMaxOn hne.closure
        (continuousOn_partialDerivAreaSum G).norm
      refine ⟨‖partialDerivAreaSum G y₀‖, norm_nonneg _, fun y hy ↦ ?_⟩
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hmax (subset_closure hy)
  have h0_wit : IsSpecialForceWitness G 0 0 := by
    have hval0 :
        (W1p.value (0 : W1p volume G.Ω 2) : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) = 0 := by
      rw [← W1p.valueL_apply]; exact map_zero _
    refine ⟨?_, ?_, ?_⟩ <;> simp [hval0]
  obtain ⟨δ₀, hδ₀, hmain⟩ := exists_minimizer_near_specialForce G hε0 hε1 hlam hmu
  obtain ⟨δ, hδ, hex⟩ := hmain 0 0 h0_wit hMa0 hMa (by simpa using hδ₀)
  refine ⟨δ, hδ, fun f hf ↦ ?_⟩
  obtain ⟨η₀, hmin⟩ := hex f hf
  have hfeq : (fun i : Fin 3 ↦ (0 : ForceField G) i + f i) = f := by
    ext i; simp
  refine ⟨η₀, ?_⟩
  rwa [hfeq] at hmin

/-! ### Concrete cylindrical shell witness with `∂_0 √a + ∂_1 √a = 0` -/

private def cylinderDomain : Set ℝ² :=
  {p : ℝ² | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1}

private def toR3CylCLE : (Fin 3 → ℝ) ≃L[ℝ] ℝ³ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

/-- Circular cylindrical middle-surface chart `θ(y₀, y₁) = (cos y₀, sin y₀, y₁)`. -/
def cylinderMap (p : ℝ²) : ℝ³ :=
  toR3CylCLE ![Real.cos (p 0), Real.sin (p 0), p 1]

private lemma hasFDerivAt_cylinderMap (p : ℝ²) :
    HasFDerivAt cylinderMap
      (toR3CylCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
          | 0 => (-Real.sin (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0
          | 1 => (Real.cos (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0
          | 2 => EuclideanSpace.proj (𝕜 := ℝ) 1)) p := by
  have h0 : HasFDerivAt (fun q : ℝ² ↦ q 0) (EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ² ↦ q 1) (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hcos : HasFDerivAt (fun q : ℝ² ↦ Real.cos (q 0))
      ((-Real.sin (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) p := by
    have hc : HasFDerivAt (Real.cos ∘ fun q : ℝ² ↦ q 0)
        ((-Real.sin (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
      ((Real.hasDerivAt_cos (p 0)).hasFDerivAt.comp p h0).congr_fderiv (by ext v; simp [mul_comm])
    exact hc
  have hsin : HasFDerivAt (fun q : ℝ² ↦ Real.sin (q 0))
      ((Real.cos (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) p := by
    have hs : HasFDerivAt (Real.sin ∘ fun q : ℝ² ↦ q 0)
        ((Real.cos (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
      ((Real.hasDerivAt_sin (p 0)).hasFDerivAt.comp p h0).congr_fderiv (by ext v; simp [mul_comm])
    exact hs
  have hpi : HasFDerivAt (fun q : ℝ² ↦ ![Real.cos (q 0), Real.sin (q 0), q 1])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => (-Real.sin (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0
        | 1 => (Real.cos (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> assumption
  exact toR3CylCLE.hasFDerivAt.comp p hpi

private lemma normalCross_cylinderMap (p : ℝ²) :
    normalCross cylinderMap p = WithLp.toLp 2 ![Real.cos (p 0), Real.sin (p 0), 0] := by
  have ht0 : paramTangent cylinderMap p 0 =
      WithLp.toLp 2 ![-Real.sin (p 0), Real.cos (p 0), 0] := by
    rw [paramTangent_def, (hasFDerivAt_cylinderMap p).fderiv]
    ext i; fin_cases i <;> simp [toR3CylCLE]
  have ht1 : paramTangent cylinderMap p 1 = WithLp.toLp 2 ![0, 0, 1] := by
    rw [paramTangent_def, (hasFDerivAt_cylinderMap p).fderiv]
    ext i; fin_cases i <;> simp [toR3CylCLE]
  rw [normalCross_def, ht0, ht1]
  ext i; fin_cases i <;> simp [crossProduct]

/-- Constant unit area element `√a(y) = 1` for the circular cylinder parametrization
`θ(y₀, y₁) = (cos y₀, sin y₀, y₁)`. -/
lemma areaElement_cylinderMap (p : ℝ²) : areaElement cylinderMap p = 1 := by
  rw [areaElement_eq_norm_normalCross, normalCross_cylinderMap]
  have hsq : ‖(WithLp.toLp 2 ![Real.cos (p 0), Real.sin (p 0), 0] : ℝ³)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (p 0), Real.sin (p 0), 0] : ℝ³)]

/-- Concrete circular cylindrical shell `θ(y₀, y₁) = (cos y₀, sin y₀, y₁)` over the bounded open
parameter square `Ω = (0, 1) × (0, 1) ⊂ ℝ²`. -/
def cylinderShell : ShellGeometry where
  Ω := ⟨cylinderDomain,
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩
  hb := by
    refine Metric.isBounded_ball (x := (0 : ℝ²)) (r := 2).subset fun p hp ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have h0 : |p 0| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have h1 : |p 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have h0' := abs_le.mp h0
    have h1' := abs_le.mp h1
    have hsq : ‖p‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    nlinarith [norm_nonneg p]
  V := Set.univ
  hV := isOpen_univ
  hclV := subset_univ _
  θ := cylinderMap
  hθ := by
    rw [contDiffOn_univ]
    refine (toR3CylCLE.toContinuousLinearMap.contDiff (n := (3 : ℕ∞))).comp ?_
    rw [contDiff_pi]
    intro i
    have h0 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ² ↦ q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (3 : ℕ∞))
    have h1 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ² ↦ q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (3 : ℕ∞))
    fin_cases i
    · exact Real.contDiff_cos.comp h0
    · exact Real.contDiff_sin.comp h0
    · exact h1
  hnc p _ hzero := by
    have h1 : areaElement cylinderMap p = 0 := by
      rw [areaElement_eq_norm_normalCross, hzero, norm_zero]
    linarith [h1, areaElement_cylinderMap p]

/-- The circular cylindrical shell `cylinderShell` has nonempty parameter domain
`(0, 1) × (0, 1)`. -/
lemma nonempty_cylinderShell : (cylinderShell.Ω : Set ℝ²).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_⟩
  change (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
  constructor <;> constructor <;> norm_num

/-- The cylindrical shell `cylinderShell` satisfies `∂_0 √a + ∂_1 √a = 0` everywhere on `Ω`,
so `exists_minimizer_near_specialForce_of_areaDeriv_zero` applies to special forces of
unrestricted magnitude on `cylinderShell`. -/
theorem partialDerivAreaSum_cylinderShell :
    ∀ y ∈ (cylinderShell.Ω : Set ℝ²), partialDerivAreaSum cylinderShell y = 0 := by
  intro y _
  have ha : areaElement cylinderShell.θ = Function.const ℝ² (1 : ℝ) :=
    funext areaElement_cylinderMap
  rw [partialDerivAreaSum_def, ha, fderiv_const]
  simp

end Papers.arxiv_2411_17405

end
