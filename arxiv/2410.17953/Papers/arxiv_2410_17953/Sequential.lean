/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduardo D. Sontag, "A concept of antifragility for dynamical systems", arXiv:2410.17953 (v2),
https://arxiv.org/abs/2410.17953v2. Original paper copyright (c) 2024 Eduardo D. Sontag, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2410_17953.PositiveLinear

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Sequential Alternation of Inputs for Positive Linear Systems

This module formalizes Section 3 of Eduardo D. Sontag,
*A concept of antifragility for dynamical systems* (`arXiv:2410.17953v2`), comparing sequential
applications of two inputs `(u₁, u₂)` against uniform constant inputs:

1. **Sequential trajectories (`Section 3`, lines 631–646)**:
   * `seqState A u₁ u₂ α x₀ t` applying `u₁` for duration `α * t` followed by `u₂` for duration
     `(1 - α) * t`, and `seqOutput A c u₁ u₂ α x₀ t`.
   * Exact composition identity `seqState_eq_comp` and strict positivity `seqState_pos` /
     `seqOutput_pos` for `α ∈ (0, 1)` and `t ≥ 0`.
2. **Product asymptotic expansion (lines 657–701)**:
   * `seqResidual` (`W(t) → 0`), `seqAmplitude` (`κ = c ⬝ᵥ ((P₂ * P₁) *ᵥ x₀) > 0`), and
     `seqOutputResidual` (`μ(t) → 0`).
   * Exact decomposition `seqState_eq_exp_mul` and `seqOutput_eq_exp_mul`.
3. **Theorem 2 (`th:alternation`, lines 704–706) & superiority equivalence (lines 708–715)**:
   * `seqOutput_logRate_eq`: for `0 < α < 1`, irreducible Metzler `A u₁`, `A u₂`, and strictly
     positive `x₀, c`, `logRate (seqOutput A c u₁ u₂ α x₀)` equals the convex combination
     `((α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig : ℝ) : EReal)`.
   * `isAntifragileReward_frobeniusEig_iff_le_seqRate` and
     `isAntifragileCost_frobeniusEig_iff_seqRate_le`: characterizing when sequential application
     achieves at least (or at most) the uniform logarithmic rate across convex domains `U`.
   * Asymptotic output comparison `tendsto_seqOutput_div_uniform_atTop` and
     `eventually_uniform_lt_seqOutput` showing `y_uniform(t) < y_seq(t)` for all sufficiently
     large `t` whenever `λ_F(u) < α λ_F(u₁) + (1 - α) λ_F(u₂)`.

## Main declarations

* `seqState`, `seqState_def`, `seqOutput`, `seqOutput_def`, `seqState_eq_comp`, `seqState_pos`,
  `seqOutput_pos`.
* `seqResidual`, `seqResidual_def`, `seqAmplitude`, `seqAmplitude_def`, `seqOutputResidual`,
  `seqOutputResidual_def`, `tendsto_seqResidual`, `seqAmplitude_pos`,
  `tendsto_seqOutputResidual`, `seqState_eq_exp_mul`, `seqOutput_eq_exp_mul`.
* `seqOutput_logRate_eq`, `isAntifragileReward_frobeniusEig_iff_le_seqRate`,
  `isAntifragileCost_frobeniusEig_iff_seqRate_le`,
  `isAntifragileReward_iff_posLinear_logRate_le_seqOutput`,
  `isAntifragileCost_iff_seqOutput_logRate_le_posLinear`,
  `tendsto_seqOutput_div_uniform_atTop`, `eventually_uniform_lt_seqOutput`,
  `erratum_seqResidual_factor_order_ne`.

## Source correspondence

Corresponds to `2024_11_arxiv_v2_fragility_sontag.tex`
(`arXiv:2410.17953v2`), Section 3 (lines 629–716):
* Lines 631–646: `seqState`, `seqOutput`, `seqState_eq_comp`, `seqState_pos`, `seqOutput_pos`.
* Lines 657–701: `seqResidual`, `tendsto_seqResidual`, `seqAmplitude`, `seqAmplitude_pos`,
  `seqOutputResidual`, `tendsto_seqOutputResidual`, `seqState_eq_exp_mul`, `seqOutput_eq_exp_mul`,
  `erratum_seqResidual_factor_order_ne`.
* `th:alternation` (lines 704–706): `seqOutput_logRate_eq`.
* Lines 708–715: `isAntifragileReward_frobeniusEig_iff_le_seqRate`,
  `isAntifragileCost_frobeniusEig_iff_seqRate_le`,
  `isAntifragileReward_iff_posLinear_logRate_le_seqOutput`,
  `isAntifragileCost_iff_seqOutput_logRate_le_posLinear`,
  `tendsto_seqOutput_div_uniform_atTop`, `eventually_uniform_lt_seqOutput`.

## Formalization Notes

* Line 683 writes `W(t) = P(u₂)W₁(t) + W₂(t)P(u₁) + W₁(t)W₂(t)` with reversed order `W₁(t)W₂(t)`
  instead of `W₂(t)W₁(t)`; formalized via `erratum_seqResidual_factor_order_ne`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2410_17953

section SequentialDefs

variable {n U : Type*} [Fintype n] [DecidableEq n]

/-- State trajectory under sequential inputs: input `u₁` applied for time duration `α * t`
followed by input `u₂` applied for time duration `(1 - α) * t`. -/
noncomputable def seqState (A : U → Matrix n n ℝ) (u₁ u₂ : U) (α : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    n → ℝ :=
  posLinearState A u₂ (posLinearState A u₁ x₀ (α * t)) ((1 - α) * t)

theorem seqState_def (A : U → Matrix n n ℝ) (u₁ u₂ : U) (α : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    seqState A u₁ u₂ α x₀ t =
      posLinearState A u₂ (posLinearState A u₁ x₀ (α * t)) ((1 - α) * t) := rfl

/-- Scalar linear output `y(t, u₁, u₂, x₀) = c ⬝ᵥ x(t, u₁, u₂, x₀)`. -/
noncomputable def seqOutput (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U) (α : ℝ)
    (x₀ : n → ℝ) (t : ℝ) : ℝ :=
  c ⬝ᵥ seqState A u₁ u₂ α x₀ t

theorem seqOutput_def (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U) (α : ℝ)
    (x₀ : n → ℝ) (t : ℝ) :
    seqOutput A c u₁ u₂ α x₀ t = c ⬝ᵥ seqState A u₁ u₂ α x₀ t := rfl

/-- Matrix-exponential composition identity for `seqState`:
`x(t, u₁, u₂, x₀) = exp (((1 - α) * t) • A u₂) * exp ((α * t) • A u₁) *ᵥ x₀`. -/
theorem seqState_eq_comp (A : U → Matrix n n ℝ) (u₁ u₂ : U) (α : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    seqState A u₁ u₂ α x₀ t =
      (NormedSpace.exp (((1 - α) * t) • A u₂) * NormedSpace.exp ((α * t) • A u₁)) *ᵥ x₀ := by
  rw [seqState_def, posLinearState_def, posLinearState_def, Matrix.mulVec_mulVec]

/-- Positivity of `seqState` for `0 ≤ α ≤ 1`, `0 ≤ t`, Metzler `A u₁, A u₂`, and `x₀ > 0`. -/
theorem seqState_pos {A : U → Matrix n n ℝ} {u₁ u₂ : U} (h₁ : (A u₁).IsMetzler)
    (h₂ : (A u₂).IsMetzler) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    0 < seqState A u₁ u₂ α x₀ t i := by
  rw [seqState_def]
  have hαt : 0 ≤ α * t := mul_nonneg hα₀ ht
  have hβt : 0 ≤ (1 - α) * t := mul_nonneg (sub_nonneg.mpr hα₁) ht
  exact posLinearState_pos h₂ (fun j ↦ posLinearState_pos h₁ hx₀ hαt j) hβt i

/-- Positivity of `seqOutput` for `0 ≤ α ≤ 1`, `0 ≤ t`, Metzler `A u₁, A u₂`, and `x₀, c > 0`. -/
theorem seqOutput_pos [Nonempty n] {A : U → Matrix n n ℝ} {c : n → ℝ} {u₁ u₂ : U}
    (h₁ : (A u₁).IsMetzler) (h₂ : (A u₂).IsMetzler) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 ≤ t) :
    0 < seqOutput A c u₁ u₂ α x₀ t := by
  rw [seqOutput_def, dotProduct]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (seqState_pos h₁ h₂ hα₀ hα₁ hx₀ ht i))
    Finset.univ_nonempty

end SequentialDefs

section SequentialAsymptotics

variable {n U : Type*} [Fintype n] [Nonempty n] [DecidableEq n]

/-- Combined matrix residual
`W(t) := P(u₂) W₁(α t) + W₂((1 - α) t) P(u₁) + W₂((1 - α) t) W₁(α t)`. -/
noncomputable def seqResidual (A : U → Matrix n n ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler) (α t : ℝ) :
    Matrix n n ℝ :=
  let W₁ := posLinearResidual A u₁ h₁ (α * t)
  let W₂ := posLinearResidual A u₂ h₂ ((1 - α) * t)
  h₂.perronProjection * W₁ + W₂ * h₁.perronProjection + W₂ * W₁

theorem seqResidual_def (A : U → Matrix n n ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler) (α t : ℝ) :
    seqResidual A u₁ u₂ h₁ h₂ α t =
      h₂.perronProjection * posLinearResidual A u₁ h₁ (α * t) +
        posLinearResidual A u₂ h₂ ((1 - α) * t) * h₁.perronProjection +
        posLinearResidual A u₂ h₂ ((1 - α) * t) * posLinearResidual A u₁ h₁ (α * t) := rfl

/-- Asymptotic sequential amplitude `κ := c ⬝ᵥ ((P(u₂) * P(u₁)) *ᵥ x₀)`. -/
noncomputable def seqAmplitude (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler) (x₀ : n → ℝ) : ℝ :=
  c ⬝ᵥ ((h₂.perronProjection * h₁.perronProjection) *ᵥ x₀)

theorem seqAmplitude_def (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler) (x₀ : n → ℝ) :
    seqAmplitude A c u₁ u₂ h₁ h₂ x₀ =
      c ⬝ᵥ ((h₂.perronProjection * h₁.perronProjection) *ᵥ x₀) := rfl

/-- Scalar sequential residual `μ(t) := c ⬝ᵥ (W(t) *ᵥ x₀)`. -/
noncomputable def seqOutputResidual (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler) (α : ℝ)
    (x₀ : n → ℝ) (t : ℝ) : ℝ :=
  c ⬝ᵥ (seqResidual A u₁ u₂ h₁ h₂ α t *ᵥ x₀)

theorem seqOutputResidual_def (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler) (α : ℝ)
    (x₀ : n → ℝ) (t : ℝ) :
    seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t =
      c ⬝ᵥ (seqResidual A u₁ u₂ h₁ h₂ α t *ᵥ x₀) := rfl

/-- For `0 < α < 1`, the sequential matrix residual `seqResidual` vanishes as `t → +∞`. -/
theorem tendsto_seqResidual (A : U → Matrix n n ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (seqResidual A u₁ u₂ h₁ h₂ α) atTop (𝓝 0) := by
  have ht₁ : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hα₀ tendsto_id
  have ht₂ : Tendsto (fun t : ℝ ↦ (1 - α) * t) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (sub_pos.mpr hα₁) tendsto_id
  have hW₁ : Tendsto (fun t : ℝ ↦ posLinearResidual A u₁ h₁ (α * t)) atTop (𝓝 0) :=
    (tendsto_posLinearResidual A u₁ h₁).comp ht₁
  have hW₂ : Tendsto (fun t : ℝ ↦ posLinearResidual A u₂ h₂ ((1 - α) * t)) atTop (𝓝 0) :=
    (tendsto_posLinearResidual A u₂ h₂).comp ht₂
  have hmul_left : ∀ M : Matrix n n ℝ, Continuous (fun X : Matrix n n ℝ ↦ M * X) := by
    intro M
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply_apply k j)
  have hmul_right : ∀ M : Matrix n n ℝ, Continuous (fun X : Matrix n n ℝ ↦ X * M) := by
    intro M
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ ↦ (continuous_apply_apply i k).mul continuous_const
  have ht_a : Tendsto (fun t : ℝ ↦ h₂.perronProjection * posLinearResidual A u₁ h₁ (α * t))
      atTop (𝓝 0) := by
    have h := ((hmul_left h₂.perronProjection).tendsto 0).comp hW₁
    simpa [Function.comp_def] using h
  have ht_b : Tendsto (fun t : ℝ ↦ posLinearResidual A u₂ h₂ ((1 - α) * t) * h₁.perronProjection)
      atTop (𝓝 0) := by
    have h := ((hmul_right h₁.perronProjection).tendsto 0).comp hW₂
    simpa [Function.comp_def] using h
  have ht_c : Tendsto (fun t : ℝ ↦
      posLinearResidual A u₂ h₂ ((1 - α) * t) * posLinearResidual A u₁ h₁ (α * t))
      atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have h0 : (0 : Matrix n n ℝ) i j = ∑ _k : n, (0 : ℝ) * 0 := by simp
    simp only [Matrix.mul_apply]
    rw [h0]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    exact (((continuous_apply_apply i k).tendsto 0).comp hW₂).mul
      (((continuous_apply_apply k j).tendsto 0).comp hW₁)
  have hsum := (ht_a.add ht_b).add ht_c
  rw [add_zero, add_zero] at hsum
  exact hsum.congr fun t ↦ (seqResidual_def A u₁ u₂ h₁ h₂ α t).symm

/-- For strictly positive `x₀` and `c`, the sequential Perron amplitude
`κ = c ⬝ᵥ ((P(u₂) * P(u₁)) *ᵥ x₀)` is strictly positive. -/
theorem seqAmplitude_pos (A : U → Matrix n n ℝ) {c : n → ℝ} (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    0 < seqAmplitude A c u₁ u₂ h₁ h₂ x₀ := by
  have hP₁ : ∀ j, 0 < (h₁.perronProjection *ᵥ x₀) j := by
    intro j
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (h₁.perronProjection_pos j k) (hx₀ k))
      Finset.univ_nonempty
  have hP₂ : ∀ i, 0 < ((h₂.perronProjection * h₁.perronProjection) *ᵥ x₀) i := by
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (h₂.perronProjection_pos i j) (hP₁ j))
      Finset.univ_nonempty
  rw [seqAmplitude_def, dotProduct]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (hP₂ i)) Finset.univ_nonempty

/-- For `0 < α < 1`, the scalar sequential residual `seqOutputResidual` vanishes as `t → +∞`. -/
theorem tendsto_seqOutputResidual (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x₀ : n → ℝ) :
    Tendsto (seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀) atTop (𝓝 0) := by
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ c ⬝ᵥ (M *ᵥ x₀)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (continuous_apply_apply i j).mul continuous_const)
  have hlim := (hcont.tendsto 0).comp (tendsto_seqResidual A u₁ u₂ h₁ h₂ hα₀ hα₁)
  simpa [Function.comp_def, Matrix.zero_mulVec, dotProduct_zero] using
    hlim.congr fun t ↦ (seqOutputResidual_def A c u₁ u₂ h₁ h₂ α x₀ t).symm

/-- Sequential state decomposition:
`x(t) = exp ((α * λ₁ + (1 - α) * λ₂) * t) • ((P₂ * P₁ + W(t)) *ᵥ x₀)`. -/
theorem seqState_eq_exp_mul (A : U → Matrix n n ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler)
    (α : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    seqState A u₁ u₂ α x₀ t =
      Real.exp ((α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig) * t) •
        ((h₂.perronProjection * h₁.perronProjection +
          seqResidual A u₁ u₂ h₁ h₂ α t) *ᵥ x₀) := by
  let lam₁ := (A u₁).frobeniusEig
  let lam₂ := (A u₂).frobeniusEig
  let P₁ := h₁.perronProjection
  let P₂ := h₂.perronProjection
  let W₁ := posLinearResidual A u₁ h₁ (α * t)
  let W₂ := posLinearResidual A u₂ h₂ ((1 - α) * t)
  have hexp₁ : NormedSpace.exp ((α * t) • A u₁) = Real.exp (lam₁ * (α * t)) • (P₁ + W₁) := by
    rw [show P₁ + W₁ = Real.exp (-(lam₁ * (α * t))) • NormedSpace.exp ((α * t) • A u₁) by
      simp [P₁, W₁, posLinearResidual_def, lam₁]]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hexp₂ :
      NormedSpace.exp (((1 - α) * t) • A u₂) = Real.exp (lam₂ * ((1 - α) * t)) • (P₂ + W₂) := by
    rw [show P₂ + W₂ =
        Real.exp (-(lam₂ * ((1 - α) * t))) • NormedSpace.exp (((1 - α) * t) • A u₂) by
      simp [P₂, W₂, posLinearResidual_def, lam₂]]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [seqState_eq_comp, hexp₁, hexp₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Real.exp_add, Matrix.smul_mulVec]
  congr 1
  · congr 1
    ring
  · congr 1
    simp only [seqResidual_def, P₁, P₂, W₁, W₂]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel

/-- Sequential output decomposition:
`y(t) = exp ((α * λ₁ + (1 - α) * λ₂) * t) * (κ + μ(t))`. -/
theorem seqOutput_eq_exp_mul (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler)
    (α : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    seqOutput A c u₁ u₂ α x₀ t =
      Real.exp ((α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig) * t) *
        (seqAmplitude A c u₁ u₂ h₁ h₂ x₀ + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t) := by
  rw [seqOutput_def, seqState_eq_exp_mul, dotProduct_smul, smul_eq_mul,
    Matrix.add_mulVec, dotProduct_add, seqAmplitude_def, seqOutputResidual_def]

/-- For `0 < α < 1`, irreducible Metzler matrices `A u₁, A u₂`, strictly positive initial state
`x₀`, and strictly positive output weight `c`, the sequential output `seqOutput A c u₁ u₂ α x₀`
stays strictly positive for `t ≥ 0`, has limit
`t⁻¹ * Real.log (seqOutput t) → α * λ_F(u₁) + (1 - α) * λ_F(u₂)`, and satisfies
`logRate (seqOutput A c u₁ u₂ α x₀) = ((α * λ_F(u₁) + (1 - α) * λ_F(u₂) : ℝ) : EReal)`. -/
theorem seqOutput_logRate_eq (A : U → Matrix n n ℝ) (c : n → ℝ) (u₁ u₂ : U)
    (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i)
    (hc : ∀ i, 0 < c i) :
    (∀ t ≥ (0 : ℝ), 0 < seqOutput A c u₁ u₂ α x₀ t) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (seqOutput A c u₁ u₂ α x₀ t))
        atTop (𝓝 (α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig)) ∧
      logRate (seqOutput A c u₁ u₂ α x₀) =
        ((α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig : ℝ) : EReal) := by
  have hκ : 0 < seqAmplitude A c u₁ u₂ h₁ h₂ x₀ := seqAmplitude_pos A u₁ u₂ h₁ h₂ hx₀ hc
  have hy_eq := seqOutput_eq_exp_mul A c u₁ u₂ h₁ h₂ α x₀
  have hg_lim : Tendsto
      (fun t : ℝ ↦ seqAmplitude A c u₁ u₂ h₁ h₂ x₀ + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t)
      atTop (𝓝 (seqAmplitude A c u₁ u₂ h₁ h₂ x₀)) := by
    simpa using tendsto_const_nhds.add (tendsto_seqOutputResidual A c u₁ u₂ h₁ h₂ hα₀ hα₁ x₀)
  have hmain := logRate_eq_coe_of_exp_mul hκ hy_eq hg_lim
  exact ⟨fun t ht ↦ seqOutput_pos h₁.isMetzler h₂.isMetzler hα₀.le hα₁.le hx₀ hc ht,
    hmain.2.1, hmain.2.2⟩

/-- Large-time output superiority: whenever the sequential growth rate
`λ_seq = α λ_F(u₁) + (1 - α) λ_F(u₂)` strictly exceeds the uniform growth rate `λ_u = λ_F(u)`,
the ratio `seqOutput / posLinearOutput` diverges to `+∞` and hence `y_uniform(t) < y_seq(t)` for
all sufficiently large `t`. -/
theorem tendsto_seqOutput_div_uniform_atTop
    (A : U → Matrix n n ℝ) (c : n → ℝ) (u u₁ u₂ : U)
    (hu : (A u).IsIrreducibleMetzler) (h₁ : (A u₁).IsIrreducibleMetzler)
    (h₂ : (A u₂).IsIrreducibleMetzler) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i)
    (hlt : (A u).frobeniusEig < α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig) :
  Tendsto (fun t ↦ seqOutput A c u₁ u₂ α x₀ t / posLinearOutput A c u x₀ t) atTop atTop := by
  let lamU := (A u).frobeniusEig
  let lamSeq := α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig
  let κu := posLinearAmplitude A c u hu x₀
  let κs := seqAmplitude A c u₁ u₂ h₁ h₂ x₀
  have hκu : 0 < κu := posLinearAmplitude_pos A u hu hx₀ hc
  have hκs : 0 < κs := seqAmplitude_pos A u₁ u₂ h₁ h₂ hx₀ hc
  have hg_u : Tendsto (fun t : ℝ ↦ κu + posLinearOutputResidual A c u hu x₀ t)
      atTop (𝓝 κu) := by
    simpa [κu] using tendsto_const_nhds.add (tendsto_posLinearOutputResidual A c u hu x₀)
  have hg_s : Tendsto
      (fun t : ℝ ↦ κs + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t)
      atTop (𝓝 κs) := by
    simpa [κs] using
      tendsto_const_nhds.add (tendsto_seqOutputResidual A c u₁ u₂ h₁ h₂ hα₀ hα₁ x₀)
  have hratio_g : Tendsto
      (fun t : ℝ ↦ (κs + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t) /
        (κu + posLinearOutputResidual A c u hu x₀ t))
      atTop (𝓝 (κs / κu)) := hg_s.div hg_u hκu.ne'
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp ((lamSeq - lamU) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_const_nhds.pos_mul_atTop (sub_pos.mpr hlt) tendsto_id)
  have hprod : Tendsto
      (fun t : ℝ ↦ Real.exp ((lamSeq - lamU) * t) *
        ((κs + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t) /
          (κu + posLinearOutputResidual A c u hu x₀ t)))
      atTop atTop :=
    hexp_lim.atTop_mul_pos (div_pos hκs hκu) hratio_g
  refine hprod.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [seqOutput_eq_exp_mul A c u₁ u₂ h₁ h₂ α x₀ t, posLinearOutput_eq_output A c u hu x₀ t]
  change Real.exp ((lamSeq - lamU) * t) *
      ((κs + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t) /
        (κu + posLinearOutputResidual A c u hu x₀ t)) =
    Real.exp (lamSeq * t) * (κs + seqOutputResidual A c u₁ u₂ h₁ h₂ α x₀ t) /
      (Real.exp (lamU * t) * (κu + posLinearOutputResidual A c u hu x₀ t))
  rw [sub_mul, Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp (lamSeq * t))]
  field_simp [(Real.exp_pos (lamU * t)).ne']

/-- Eventually for large `t`, `posLinearOutput A c u x₀ t < seqOutput A c u₁ u₂ α x₀ t` whenever
`(A u).frobeniusEig < α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig`. -/
theorem eventually_uniform_lt_seqOutput
    (A : U → Matrix n n ℝ) (c : n → ℝ) (u u₁ u₂ : U)
    (hu : (A u).IsIrreducibleMetzler) (h₁ : (A u₁).IsIrreducibleMetzler)
    (h₂ : (A u₂).IsIrreducibleMetzler) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i)
    (hlt : (A u).frobeniusEig < α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig) :
    ∀ᶠ t : ℝ in atTop, posLinearOutput A c u x₀ t < seqOutput A c u₁ u₂ α x₀ t := by
  have hgt : ∀ᶠ t : ℝ in atTop, 1 < seqOutput A c u₁ u₂ α x₀ t / posLinearOutput A c u x₀ t :=
    (tendsto_seqOutput_div_uniform_atTop A c u u₁ u₂ hu h₁ h₂ hα₀ hα₁ hx₀ hc hlt).eventually
      (eventually_gt_atTop (1 : ℝ))
  filter_upwards [hgt, eventually_ge_atTop (0 : ℝ)] with t ht h0
  exact (one_lt_div (posLinearOutput_pos hu.isMetzler hx₀ hc h0)).mp ht

end SequentialAsymptotics

section ConvexityEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On any convex set `U ⊆ E`, `u ↦ (A u).frobeniusEig` is reward-antifragile
(`IsAntifragileReward`) if and only if for all `u₁, u₂ ∈ U` and `0 ≤ α ≤ 1`,
`(A (α • u₁ + (1 - α) • u₂)).frobeniusEig ≤`
`α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig`. -/
theorem isAntifragileReward_frobeniusEig_iff_le_seqRate
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : E → Matrix n n ℝ) {U : Set E} (hU : Convex ℝ U) :
    IsAntifragileReward U (fun u ↦ (A u).frobeniusEig) ↔
      ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ 1 →
        (A (α • u₁ + (1 - α) • u₂)).frobeniusEig ≤
          α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig := by
  rw [isAntifragileReward_iff]
  constructor
  · intro ⟨_, hconv⟩ u₁ hu₁ u₂ hu₂ α hα₀ hα₁
    exact hconv hu₁ hu₂ hα₀ (sub_nonneg.mpr hα₁) (add_sub_cancel α 1)
  · intro hseq
    refine ⟨hU, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ ?_⟩
    have hα₁ : α₁ ≤ 1 := by linarith
    have hα₂ : α₂ = 1 - α₁ := by linarith
    subst hα₂
    exact hseq hu₁ hu₂ h1 hα₁

/-- Reverse characterization for cost minimization (`ConcaveOn`): `u ↦ (A u).frobeniusEig` is
concave on convex `U` if and only if sequential rates never exceed the uniform combination rate. -/
theorem isAntifragileCost_frobeniusEig_iff_seqRate_le
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : E → Matrix n n ℝ) {U : Set E} (hU : Convex ℝ U) :
    IsAntifragileCost U (fun u ↦ (A u).frobeniusEig) ↔
      ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ 1 →
        α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig ≤
          (A (α • u₁ + (1 - α) • u₂)).frobeniusEig := by
  rw [isAntifragileCost_iff]
  constructor
  · intro ⟨_, hconc⟩ u₁ hu₁ u₂ hu₂ α hα₀ hα₁
    exact hconc hu₁ hu₂ hα₀ (sub_nonneg.mpr hα₁) (add_sub_cancel α 1)
  · intro hseq
    refine ⟨hU, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ ?_⟩
    have hα₁ : α₁ ≤ 1 := by linarith
    have hα₂ : α₂ = 1 - α₁ := by linarith
    subst hα₂
    exact hseq hu₁ hu₂ h1 hα₁

/-- Operational `logRate` comparison: when `A u` is irreducible Metzler on a convex domain `U`
and `x₀, c` are strictly positive, `IsAntifragileReward` holds on `U` if and only if the uniform
output `logRate` never exceeds the sequential `logRate` for `0 < α < 1`. -/
theorem isAntifragileReward_iff_posLinear_logRate_le_seqOutput [Nonempty n]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : E → Matrix n n ℝ) (c x₀ : n → ℝ) {U : Set E} (hU : Convex ℝ U)
    (hIrr : ∀ u ∈ U, (A u).IsIrreducibleMetzler)
    (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    IsAntifragileReward U (fun u ↦ (A u).frobeniusEig) ↔
      ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        logRate (posLinearOutput A c (α • u₁ + (1 - α) • u₂) x₀) ≤
          logRate (seqOutput A c u₁ u₂ α x₀) := by
  rw [isAntifragileReward_frobeniusEig_iff_le_seqRate A hU]
  constructor
  · intro h u₁ hu₁ u₂ hu₂ α hα₀ hα₁
    have hmix : α • u₁ + (1 - α) • u₂ ∈ U :=
      hU hu₁ hu₂ hα₀.le (sub_nonneg.mpr hα₁.le) (add_sub_cancel α 1)
    rw [(positiveLinear_logRate_eq_frobeniusEig A c (α • u₁ + (1 - α) • u₂)
        (hIrr _ hmix) hx₀ hc).2.2,
      (seqOutput_logRate_eq A c u₁ u₂ (hIrr u₁ hu₁) (hIrr u₂ hu₂) hα₀ hα₁ hx₀ hc).2.2]
    exact EReal.coe_le_coe_iff.mpr (h hu₁ hu₂ hα₀.le hα₁.le)
  · intro h u₁ hu₁ u₂ hu₂ α hα₀ hα₁
    rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
    · simp
    · rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
      · simp
      · have hmix : α • u₁ + (1 - α) • u₂ ∈ U :=
          hU hu₁ hu₂ hα₀ (sub_nonneg.mpr hα₁) (add_sub_cancel α 1)
        have hle := h hu₁ hu₂ hα_pos hα_lt
        rw [(positiveLinear_logRate_eq_frobeniusEig A c (α • u₁ + (1 - α) • u₂)
            (hIrr _ hmix) hx₀ hc).2.2,
          (seqOutput_logRate_eq A c u₁ u₂ (hIrr u₁ hu₁) (hIrr u₂ hu₂) hα_pos hα_lt hx₀ hc).2.2]
          at hle
        exact EReal.coe_le_coe_iff.mp hle

/-- Reverse operational `logRate` comparison for cost minimization on irreducible positive linear
systems: `IsAntifragileCost` holds on `U` iff the sequential `logRate` never exceeds the uniform
combination `logRate` for `0 < α < 1`. -/
theorem isAntifragileCost_iff_seqOutput_logRate_le_posLinear [Nonempty n]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : E → Matrix n n ℝ) (c x₀ : n → ℝ) {U : Set E} (hU : Convex ℝ U)
    (hIrr : ∀ u ∈ U, (A u).IsIrreducibleMetzler)
    (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    IsAntifragileCost U (fun u ↦ (A u).frobeniusEig) ↔
      ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        logRate (seqOutput A c u₁ u₂ α x₀) ≤
          logRate (posLinearOutput A c (α • u₁ + (1 - α) • u₂) x₀) := by
  rw [isAntifragileCost_frobeniusEig_iff_seqRate_le A hU]
  constructor
  · intro h u₁ hu₁ u₂ hu₂ α hα₀ hα₁
    have hmix : α • u₁ + (1 - α) • u₂ ∈ U :=
      hU hu₁ hu₂ hα₀.le (sub_nonneg.mpr hα₁.le) (add_sub_cancel α 1)
    rw [(positiveLinear_logRate_eq_frobeniusEig A c (α • u₁ + (1 - α) • u₂)
        (hIrr _ hmix) hx₀ hc).2.2,
      (seqOutput_logRate_eq A c u₁ u₂ (hIrr u₁ hu₁) (hIrr u₂ hu₂) hα₀ hα₁ hx₀ hc).2.2]
    exact EReal.coe_le_coe_iff.mpr (h hu₁ hu₂ hα₀.le hα₁.le)
  · intro h u₁ hu₁ u₂ hu₂ α hα₀ hα₁
    rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
    · simp
    · rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
      · simp
      · have hmix : α • u₁ + (1 - α) • u₂ ∈ U :=
          hU hu₁ hu₂ hα₀ (sub_nonneg.mpr hα₁) (add_sub_cancel α 1)
        have hle := h hu₁ hu₂ hα_pos hα_lt
        rw [(positiveLinear_logRate_eq_frobeniusEig A c (α • u₁ + (1 - α) • u₂)
            (hIrr _ hmix) hx₀ hc).2.2,
          (seqOutput_logRate_eq A c u₁ u₂ (hIrr u₁ hu₁) (hIrr u₂ hu₂) hα_pos hα_lt hx₀ hc).2.2]
          at hle
        exact EReal.coe_le_coe_iff.mp hle

end ConvexityEquivalence

section SectionThreeErratum

private def seqOrderMat1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 2], ![1, -2]]

private def seqOrderMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-2 : ℝ), 1], ![2, -1]]

private noncomputable def seqOrderFamily (u : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if u then seqOrderMat1 else seqOrderMat2

private lemma seqOrderFamily_irr (u : Bool) : (seqOrderFamily u).IsIrreducibleMetzler := by
  refine Matrix.isIrreducibleMetzler_of_pos_offDiag fun i j hij ↦ ?_
  cases u <;> fin_cases i <;> fin_cases j <;>
    simp_all [seqOrderFamily, seqOrderMat1, seqOrderMat2]

/-- Factor-order separation for the sequential matrix residual: expanding
`(P(u₂) + W₂(t)) * (P(u₁) + W₁(t))` yields residual `P(u₂) * W₁ + W₂ * P(u₁) + W₂ * W₁`
rather than `W₁ * W₂`, which differs on noncommuting `2 × 2` irreducible Metzler matrices even at
`t = 0`. -/
theorem erratum_seqResidual_factor_order_ne :
    ∃ (A : Bool → Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : Bool)
      (h₁ : (A u₁).IsIrreducibleMetzler) (h₂ : (A u₂).IsIrreducibleMetzler),
      h₂.perronProjection * posLinearResidual A u₁ h₁ 0 +
          posLinearResidual A u₂ h₂ 0 * h₁.perronProjection +
          posLinearResidual A u₁ h₁ 0 * posLinearResidual A u₂ h₂ 0 ≠
        seqResidual A u₁ u₂ h₁ h₂ (1 / 2) 0 := by
  let h₁ := seqOrderFamily_irr true
  let h₂ := seqOrderFamily_irr false
  refine ⟨seqOrderFamily, true, false, h₁, h₂, ?_⟩
  let W₁ := posLinearResidual seqOrderFamily true h₁ 0
  let W₂ := posLinearResidual seqOrderFamily false h₂ 0
  have hP₁ : h₁.perronProjection = Matrix.of ![![(2 / 3 : ℝ), 2 / 3], ![1 / 3, 1 / 3]] := by
    let v : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let w : Fin 2 → ℝ := ![1, 1]
    have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
    have hAv : seqOrderFamily true *ᵥ v = (0 : ℝ) • v := by
      ext i
      fin_cases i <;> norm_num [seqOrderFamily, seqOrderMat1, v, Matrix.mulVec, dotProduct]
    have hAw : (seqOrderFamily true)ᵀ *ᵥ w = (0 : ℝ) • w := by
      ext i
      fin_cases i <;> norm_num [seqOrderFamily, seqOrderMat1, w, Matrix.mulVec, dotProduct]
    have hwv : w ⬝ᵥ v = 1 := by norm_num [v, w, dotProduct]
    rw [← h₁.vecMulVec_eq_perronProjection hv hw hAv hAw hwv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec, v, w]
  have hP₂ : h₂.perronProjection = Matrix.of ![![(1 / 3 : ℝ), 1 / 3], ![2 / 3, 2 / 3]] := by
    let v : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let w : Fin 2 → ℝ := ![1, 1]
    have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
    have hAv : seqOrderFamily false *ᵥ v = (0 : ℝ) • v := by
      ext i
      fin_cases i <;> norm_num [seqOrderFamily, seqOrderMat2, v, Matrix.mulVec, dotProduct]
    have hAw : (seqOrderFamily false)ᵀ *ᵥ w = (0 : ℝ) • w := by
      ext i
      fin_cases i <;> norm_num [seqOrderFamily, seqOrderMat2, w, Matrix.mulVec, dotProduct]
    have hwv : w ⬝ᵥ v = 1 := by norm_num [v, w, dotProduct]
    rw [← h₂.vecMulVec_eq_perronProjection hv hw hAv hAw hwv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec, v, w]
  have hW₁ : W₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) - h₁.perronProjection := by
    simp [W₁, posLinearResidual_def, zero_smul, Real.exp_zero, NormedSpace.exp_zero]
  have hW₂ : W₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) - h₂.perronProjection := by
    simp [W₂, posLinearResidual_def, zero_smul, Real.exp_zero, NormedSpace.exp_zero]
  intro heq
  simp only [seqResidual_def, mul_zero] at heq
  have hW : W₁ * W₂ = W₂ * W₁ := add_left_cancel heq
  have h01 := congrFun (congrFun hW 0) 1
  rw [hW₁, hW₂, hP₁, hP₂] at h01
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end SectionThreeErratum

end Papers.arxiv_2410_17953
