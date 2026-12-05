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

public import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
public import Papers.arxiv_2410_17953.Basic

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Positive Linear Systems and the Frobenius Logarithmic Rate

This module formalizes Section 2 of Eduardo D. Sontag,
*A concept of antifragility for dynamical systems* (`arXiv:2410.17953v2`), establishing the
asymptotic expansion and Theorem 1 (`theo:linear-positive`) for irreducible positive linear
systems `\dot x = A(u) x, x(0) = x₀, y = c ⬝ᵥ x`:

1. **Positive linear state and output trajectories (`eq:positive`)**:
   * `posLinearState` (`NormedSpace.exp (t • A u) *ᵥ x₀`) and `posLinearOutput`
     (`c ⬝ᵥ posLinearState A u x₀ t`).
   * Forward solution and uniqueness in the strictly positive orthant `{x | ∀ i, 0 < x i}`
     (`posLinearState_isParamODESolution`, `posLinearState_unique_of_isParamODESolution`,
     `posLinearState_pos`, `posLinearOutput_pos`).
   * Sufficient off-diagonal strict positivity criterion for irreducibility
     (`posLinear_isIrreducibleMetzler_of_pos_offDiag`).
2. **Perron–Frobenius semigroup decomposition (`eq:gensolpos`, `eq:output`)**:
   * Matrix residual `posLinearResidual` (`W(t) → 0`), output amplitude `posLinearAmplitude`
     (`κ = c ⬝ᵥ (P *ᵥ x₀) > 0`), and output residual `posLinearOutputResidual`
     (`μ(t) = c ⬝ᵥ (W(t) *ᵥ x₀) → 0`).
   * Exact identities `posLinearState_eq_gensolpos` and `posLinearOutput_eq_output`.
3. **Theorem 1 (`theo:linear-positive`)**:
   * `positiveLinear_logRate_eq_frobeniusEig`: for any irreducible Metzler matrix `A u`,
     strictly positive initial state `x₀`, and strictly positive output weight `c`, the output
     trajectory stays strictly positive for `t ≥ 0`, `t⁻¹ * Real.log (y t)` converges to
     `(A u).frobeniusEig`, and `logRate y = ((A u).frobeniusEig : EReal)`, independently of `x₀`
     and `c` (`positiveLinear_logRate_independent`).

## Main declarations

* `posLinearState`, `posLinearState_def`, `posLinearOutput`, `posLinearOutput_def`,
  `posLinearResidual`, `posLinearResidual_def`, `posLinearAmplitude`, `posLinearAmplitude_def`,
  `posLinearOutputResidual`, `posLinearOutputResidual_def`.
* `posLinearState_pos`, `posLinearOutput_pos`, `posLinearState_isParamODESolution`,
  `posLinearState_unique_of_isParamODESolution`, `posLinear_isIrreducibleMetzler_of_pos_offDiag`.
* `tendsto_posLinearResidual`, `posLinearState_eq_gensolpos`, `posLinearAmplitude_pos`,
  `tendsto_posLinearOutputResidual`, `posLinearOutput_eq_output`,
  `positiveLinear_logRate_eq_frobeniusEig`, `positiveLinear_logRate_independent`.

## Source correspondence

Corresponds to `2024_11_arxiv_v2_fragility_sontag.tex`
(`arXiv:2410.17953v2`), Section 2 (lines 514–627):
* `eq:positive` (lines 526–542): `posLinearState`, `posLinearOutput`,
  `posLinearState_isParamODESolution`, `posLinearState_unique_of_isParamODESolution`,
  `posLinearState_pos`, `posLinearOutput_pos`,
  `posLinear_isIrreducibleMetzler_of_pos_offDiag`.
* `eq:gensolpos` (lines 581–596): `posLinearResidual`, `tendsto_posLinearResidual`,
  `posLinearState_eq_gensolpos`.
* `eq:output` and `theo:linear-positive` (lines 599–624): `posLinearAmplitude`,
  `posLinearAmplitude_pos`, `posLinearOutputResidual`, `tendsto_posLinearOutputResidual`,
  `posLinearOutput_eq_output`, `positiveLinear_logRate_eq_frobeniusEig`,
  `positiveLinear_logRate_independent`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2410_17953

section PositiveLinearDefs

variable {n U : Type*} [Fintype n] [DecidableEq n]

/-- State trajectory `x(t) = exp (t • A u) *ᵥ x₀` of the linear system `\dot x = A(u) x`,
`x(0) = x₀`. -/
noncomputable def posLinearState (A : U → Matrix n n ℝ) (u : U) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • A u) *ᵥ x₀

theorem posLinearState_def (A : U → Matrix n n ℝ) (u : U) (x₀ : n → ℝ) (t : ℝ) :
    posLinearState A u x₀ t = NormedSpace.exp (t • A u) *ᵥ x₀ := rfl

/-- Scalar linear output trajectory `y(t) = c ⬝ᵥ x(t)`. -/
noncomputable def posLinearOutput (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U) (x₀ : n → ℝ)
    (t : ℝ) : ℝ :=
  c ⬝ᵥ posLinearState A u x₀ t

theorem posLinearOutput_def (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U) (x₀ : n → ℝ) (t : ℝ) :
    posLinearOutput A c u x₀ t = c ⬝ᵥ posLinearState A u x₀ t := rfl

/-- For a Metzler matrix `A u`, strictly positive initial state `x₀`, and `t ≥ 0`, the state
trajectory `posLinearState A u x₀ t` remains strictly positive entrywise. -/
theorem posLinearState_pos {A : U → Matrix n n ℝ} {u : U} (hA : (A u).IsMetzler)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    0 < posLinearState A u x₀ t i := by
  rw [posLinearState_def]
  exact hA.exp_smul_mulVec_pos ht hx₀ i

/-- For a Metzler matrix `A u` on a nonempty finite state dimension, strictly positive `x₀`,
strictly positive readout `c`, and `t ≥ 0`, the output `posLinearOutput A c u x₀ t` is strictly
positive. -/
theorem posLinearOutput_pos [Nonempty n] {A : U → Matrix n n ℝ} {c : n → ℝ} {u : U}
    (hA : (A u).IsMetzler) {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < posLinearOutput A c u x₀ t := by
  rw [posLinearOutput_def, dotProduct]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (posLinearState_pos hA hx₀ ht i))
    Finset.univ_nonempty

/-- The matrix-exponential trajectory `posLinearState A u x₀` solves the parameterized linear ODE
`\dot x = A(u) x`, `x(0) = x₀` in the open positive orthant `{x | ∀ i, 0 < x i}` whenever `A u`
is Metzler and `x₀` is strictly positive. -/
theorem posLinearState_isParamODESolution {A : U → Matrix n n ℝ} {u : U} (hA : (A u).IsMetzler)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    IsParamODESolution (fun x u ↦ A u *ᵥ x) {x : n → ℝ | ∀ i, 0 < x i} u x₀
      (posLinearState A u x₀) := by
  rw [isParamODESolution_def]
  refine ⟨?_, fun t ht i ↦ posLinearState_pos hA hx₀ ht i, fun t _ ↦ ?_⟩
  · simp [posLinearState_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  · exact (Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec (A u) x₀ t).hasDerivWithinAt

/-- Any forward solution `x` on `[0, ∞)` of `\dot x = A(u) x`, `x(0) = x₀` agrees with
`posLinearState A u x₀` on `[0, ∞)`. -/
theorem posLinearState_unique_of_isParamODESolution {A : U → Matrix n n ℝ} {X : Set (n → ℝ)}
    {u : U} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    (hx : IsParamODESolution (fun x u ↦ A u *ᵥ x) X u x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = posLinearState A u x₀ t := by
  rw [isParamODESolution_def] at hx
  rw [posLinearState_def]
  exact Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivWithinAt hx.1 hx.2.2 ht

/-- Sufficient irreducibility criterion: if all off-diagonal entries of `A u` are strictly
positive, then `A u` is irreducible Metzler. -/
theorem posLinear_isIrreducibleMetzler_of_pos_offDiag {A : U → Matrix n n ℝ} {u : U}
    (hpos : ∀ i j, i ≠ j → 0 < A u i j) : (A u).IsIrreducibleMetzler :=
  Matrix.isIrreducibleMetzler_of_pos_offDiag hpos

end PositiveLinearDefs

section PositiveLinearAsymptotics

variable {n U : Type*} [Fintype n] [Nonempty n] [DecidableEq n]

/-- Rescaled matrix exponential remainder `W(t) := e^{-λ_F t} exp(t A(u)) - P`. -/
noncomputable def posLinearResidual (A : U → Matrix n n ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (t : ℝ) : Matrix n n ℝ :=
  Real.exp (-((A u).frobeniusEig * t)) • NormedSpace.exp (t • A u) - hA.perronProjection

open NormedSpace in
theorem posLinearResidual_def (A : U → Matrix n n ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (t : ℝ) :
    posLinearResidual A u hA t =
      Real.exp (-((A u).frobeniusEig * t)) • exp (t • A u) - hA.perronProjection :=
  rfl

/-- Asymptotic Perron amplitude `κ := c ⬝ᵥ (P *ᵥ x₀)`. -/
noncomputable def posLinearAmplitude (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) : ℝ :=
  c ⬝ᵥ (hA.perronProjection *ᵥ x₀)

theorem posLinearAmplitude_def (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) :
    posLinearAmplitude A c u hA x₀ = c ⬝ᵥ (hA.perronProjection *ᵥ x₀) := rfl

/-- Scalar output residual `μ(t) := c ⬝ᵥ (W(t) *ᵥ x₀)`. -/
noncomputable def posLinearOutputResidual (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) (t : ℝ) : ℝ :=
  c ⬝ᵥ (posLinearResidual A u hA t *ᵥ x₀)

theorem posLinearOutputResidual_def (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) (t : ℝ) :
    posLinearOutputResidual A c u hA x₀ t = c ⬝ᵥ (posLinearResidual A u hA t *ᵥ x₀) := rfl

/-- The matrix residual `posLinearResidual A u hA t` vanishes as `t → +∞`. -/
theorem tendsto_posLinearResidual (A : U → Matrix n n ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) :
    Tendsto (posLinearResidual A u hA) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦
      Real.exp (-((A u).frobeniusEig * t)) • NormedSpace.exp (t • A u) - hA.perronProjection)
      atTop (𝓝 (hA.perronProjection - hA.perronProjection)) :=
    hA.tendsto_exp_neg_smul_exp.sub tendsto_const_nhds
  rw [sub_self] at hlim
  exact hlim.congr fun t ↦ (posLinearResidual_def A u hA t).symm

/-- Asymptotic Perron decomposition of the state trajectory:
`x(t) = e^{λ_F t} (P + W(t)) x₀`. -/
theorem posLinearState_eq_gensolpos (A : U → Matrix n n ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) (t : ℝ) :
    posLinearState A u x₀ t =
      Real.exp ((A u).frobeniusEig * t) •
        ((hA.perronProjection + posLinearResidual A u hA t) *ᵥ x₀) := by
  rw [posLinearState_def, posLinearResidual_def, add_sub_cancel, Matrix.smul_mulVec,
    smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- For strictly positive `x₀` and `c`, the Perron output amplitude `κ = c ⬝ᵥ (P *ᵥ x₀)` is
strictly positive. -/
theorem posLinearAmplitude_pos (A : U → Matrix n n ℝ) {c : n → ℝ} (u : U)
    (hA : (A u).IsIrreducibleMetzler) {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    0 < posLinearAmplitude A c u hA x₀ := by
  rw [posLinearAmplitude_def, dotProduct]
  refine Finset.sum_pos (fun i _ ↦ mul_pos (hc i) ?_) Finset.univ_nonempty
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hA.perronProjection_pos i j) (hx₀ j))
    Finset.univ_nonempty

/-- The scalar residual `μ(t) = c ⬝ᵥ (W(t) *ᵥ x₀)` vanishes as `t → +∞`. -/
theorem tendsto_posLinearOutputResidual (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) :
    Tendsto (posLinearOutputResidual A c u hA x₀) atTop (𝓝 0) := by
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ c ⬝ᵥ (M *ᵥ x₀)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (continuous_apply_apply i j).mul continuous_const)
  have hlim := (hcont.tendsto 0).comp (tendsto_posLinearResidual A u hA)
  simpa [Function.comp_def, Matrix.zero_mulVec, dotProduct_zero] using
    hlim.congr fun t ↦ (posLinearOutputResidual_def A c u hA x₀ t).symm

/-- Asymptotic decomposition of the scalar output: `y(t) = e^{λ_F t} (κ + μ(t))`. -/
theorem posLinearOutput_eq_output (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) (x₀ : n → ℝ) (t : ℝ) :
    posLinearOutput A c u x₀ t =
      Real.exp ((A u).frobeniusEig * t) *
        (posLinearAmplitude A c u hA x₀ + posLinearOutputResidual A c u hA x₀ t) := by
  rw [posLinearOutput_def, posLinearState_eq_gensolpos, dotProduct_smul, smul_eq_mul,
    Matrix.add_mulVec, dotProduct_add, posLinearAmplitude_def, posLinearOutputResidual_def]

/-- For an irreducible Metzler matrix `A u`, strictly positive initial state `x₀`, and strictly
positive output weight `c`:
1. `posLinearOutput A c u x₀ t > 0` for every `t ≥ 0`;
2. `t⁻¹ * Real.log (posLinearOutput A c u x₀ t) → (A u).frobeniusEig` as `t → +∞`;
3. `logRate (posLinearOutput A c u x₀) = ((A u).frobeniusEig : EReal)`. -/
theorem positiveLinear_logRate_eq_frobeniusEig (A : U → Matrix n n ℝ) (c : n → ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    (∀ t ≥ (0 : ℝ), 0 < posLinearOutput A c u x₀ t) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (posLinearOutput A c u x₀ t))
        atTop (𝓝 (A u).frobeniusEig) ∧
      logRate (posLinearOutput A c u x₀) = ((A u).frobeniusEig : EReal) := by
  have hκ : 0 < posLinearAmplitude A c u hA x₀ := posLinearAmplitude_pos A u hA hx₀ hc
  have hy_eq : ∀ t : ℝ, posLinearOutput A c u x₀ t =
      Real.exp ((A u).frobeniusEig * t) *
        (posLinearAmplitude A c u hA x₀ + posLinearOutputResidual A c u hA x₀ t) :=
    posLinearOutput_eq_output A c u hA x₀
  have hg_lim : Tendsto
      (fun t : ℝ ↦ posLinearAmplitude A c u hA x₀ + posLinearOutputResidual A c u hA x₀ t)
      atTop (𝓝 (posLinearAmplitude A c u hA x₀)) := by
    simpa using tendsto_const_nhds.add (tendsto_posLinearOutputResidual A c u hA x₀)
  have hmain := logRate_eq_coe_of_exp_mul hκ hy_eq hg_lim
  exact ⟨fun t ht ↦ posLinearOutput_pos hA.isMetzler hx₀ hc ht, hmain.2.1, hmain.2.2⟩

/-- Independence of the logarithmic rate of an irreducible positive linear system from the choice
of positive initial condition `x₀, x₀'` and positive output readout `c, c'`. -/
theorem positiveLinear_logRate_independent (A : U → Matrix n n ℝ) (u : U)
    (hA : (A u).IsIrreducibleMetzler) {c c' x₀ x₀' : n → ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) (hx₀' : ∀ i, 0 < x₀' i)
    (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i) :
    logRate (posLinearOutput A c u x₀) = logRate (posLinearOutput A c' u x₀') := by
  rw [(positiveLinear_logRate_eq_frobeniusEig A c u hA hx₀ hc).2.2,
    (positiveLinear_logRate_eq_frobeniusEig A c' u hA hx₀' hc').2.2]

end PositiveLinearAsymptotics

end Papers.arxiv_2410_17953
