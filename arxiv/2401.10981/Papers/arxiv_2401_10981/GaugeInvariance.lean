module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2401_10981.Defs
public import Papers.arxiv_2401_10981.IrreducibleLoopIntegrals

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2401_10981.SmoothedAsymptotics
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gauge-Invariant Eta Regularisation and Wu's Consistency Conditions

This module formalizes Section 3.2 of Padilla and Smith
(`arXiv:2401.10981v1`), analyzing Wu's gauge-invariance consistency conditions `\eqref{cond1}`
and `\eqref{cond2}` for $\eta$-regularized one-fold irreducible loop integrals (ILIs) under
standard Lean axioms.

## Main declarations

- `WuCond1`, `WuCond2`: Wu's consistency conditions `\eqref{cond1}` and `\eqref{cond2}`.
- `tildeTheta`, `tildeKappa`: auxiliary regulators `\eqref{regs}`, regulator closure,
  $\alpha = -1$ simplified forms, and linear `mellinMoment` / `gammaFinitePart` identities.
- `wuCond1_iff_scalarILI`, `wuCond2_iff_scalarILI`, `wuCond1_zero_iff_scalarILI`,
  `wuCond2_zero_iff_scalarILI`: reductions to `\eqref{Jcond1}`, `\eqref{Jcond2}`,
  `\eqref{Jcond1_}`, and `\eqref{Jcond2_}`.
- `wuCond1_of_one_le`, `wuCond2_of_one_le`: automatic satisfaction for convergent ILIs
  ($\alpha \ge 1$).
- `wuCond1_zero_iff`, `wuCond2_zero_iff`: exact finite-part characterizations `\eqref{gamma0}` at
  $\alpha = 0$.
- `wuCond1_neg_one_isLittleO`, `wuCond2_neg_one_isLittleO`, `wuCond1_neg_one_iff`,
  `wuCond2_neg_one_iff`: expansions `\eqref{J2cond1}`–`\eqref{J2cond2}` and exact equivalence at
  $\alpha = -1$ with order-1 enhancement `\eqref{C1eqn}` and finite-part constraints
  `\eqref{gamma2}`.
- `rescaledRegulator`, `wuCond_rescaledSolution`, `exists_wuCond_solution`: general rescaled
  enhanced-regulator solution (Eq. 161) for all $\alpha \ge -1$, plus a non-vacuity witness.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 3.2 (`\label{VacuumPolarisation}`, lines 453–520).

## Formalization Notes

None in Section 3.2.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology

/-! ### 1. Metrics Nonvanishing and Wu's Consistency Conditions -/

section WuConditions

/-- The $(0, 0)$ component of the inverse Minkowski metric is `-1`. -/
theorem minkowskiMetricInv_zero_zero : minkowskiMetricInv 0 0 = -1 := by
  simp [minkowskiMetricInv_apply]

/-- The $(0, 0)$ component of the inverse Minkowski metric is nonzero. -/
theorem minkowskiMetricInv_zero_zero_ne_zero : minkowskiMetricInv 0 0 ≠ 0 := by
  rw [minkowskiMetricInv_zero_zero]; norm_num

/-- The $(0, 0, 0, 0)$ component of the symmetric rank-4 Minkowski tensor is `3`. -/
theorem symTensor4_zero_zero_zero_zero : symTensor4 0 0 0 0 = 3 := by
  simp only [symTensor4_apply, minkowskiMetricInv_zero_zero]; norm_num

/-- The $(0, 0, 0, 0)$ component of the symmetric rank-4 Minkowski tensor is nonzero. -/
theorem symTensor4_zero_zero_zero_zero_ne_zero : symTensor4 0 0 0 0 ≠ 0 := by
  rw [symTensor4_zero_zero_zero_zero]; norm_num

/-- Wu's first consistency condition `\eqref{cond1}` for rank-2 tensor ILIs:
$J_{-2\alpha}^{\mu\nu}[\theta](M^2) - \frac{1}{2(\alpha+2)} g^{\mu\nu} J_{-2\alpha}[\eta](M^2)
\to 0$ as $\Lambda \to \infty$ for all $M \ne 0$ and $\mu, \nu \in \mathrm{Fin}\,4$. -/
def WuCond1 (α : ℤ) (η θ : ℝ → ℝ) : Prop :=
  ∀ (M : ℝ), M ≠ 0 → ∀ (μ ν : Fin 4),
    Tendsto (fun Λ : ℝ ↦ tensorILI2 α θ Λ (M ^ 2) μ ν -
      (1 / (2 * ((α : ℝ) + 2))) * minkowskiMetricInv μ ν * scalarILI α η Λ (M ^ 2))
      atTop (𝓝 0)

/-- Unapplied definitional unfolding of `WuCond1`. -/
theorem wuCond1_def :
    WuCond1 = fun (α : ℤ) (η θ : ℝ → ℝ) ↦
      ∀ (M : ℝ), M ≠ 0 → ∀ (μ ν : Fin 4),
        Tendsto (fun Λ : ℝ ↦ tensorILI2 α θ Λ (M ^ 2) μ ν -
          (1 / (2 * ((α : ℝ) + 2))) * minkowskiMetricInv μ ν * scalarILI α η Λ (M ^ 2))
          atTop (𝓝 0) := by rfl

/-- Characterization of `WuCond1 α η θ`. -/
@[simp] theorem wuCond1_iff (α : ℤ) (η θ : ℝ → ℝ) :
    WuCond1 α η θ ↔ ∀ (M : ℝ), M ≠ 0 → ∀ (μ ν : Fin 4),
      Tendsto (fun Λ : ℝ ↦ tensorILI2 α θ Λ (M ^ 2) μ ν -
        (1 / (2 * ((α : ℝ) + 2))) * minkowskiMetricInv μ ν * scalarILI α η Λ (M ^ 2))
        atTop (𝓝 0) := by rfl

/-- Wu's second consistency condition `\eqref{cond2}` for rank-4 tensor ILIs:
$J_{-2\alpha}^{\mu\nu\rho\sigma}[\kappa](M^2) -
\frac{1}{4(\alpha+2)(\alpha+3)} S^{\mu\nu\rho\sigma} J_{-2\alpha}[\eta](M^2) \to 0$
as $\Lambda \to \infty$ for all $M \ne 0$ and $\mu, \nu, \rho, \sigma \in \mathrm{Fin}\,4$. -/
def WuCond2 (α : ℤ) (η κ : ℝ → ℝ) : Prop :=
  ∀ (M : ℝ), M ≠ 0 → ∀ (μ ν ρ σ : Fin 4),
    Tendsto (fun Λ : ℝ ↦ tensorILI4 α κ Λ (M ^ 2) μ ν ρ σ -
      (1 / (4 * ((α : ℝ) + 2) * ((α : ℝ) + 3))) * symTensor4 μ ν ρ σ *
        scalarILI α η Λ (M ^ 2))
      atTop (𝓝 0)

/-- Unapplied definitional unfolding of `WuCond2`. -/
theorem wuCond2_def :
    WuCond2 = fun (α : ℤ) (η κ : ℝ → ℝ) ↦
      ∀ (M : ℝ), M ≠ 0 → ∀ (μ ν ρ σ : Fin 4),
        Tendsto (fun Λ : ℝ ↦ tensorILI4 α κ Λ (M ^ 2) μ ν ρ σ -
          (1 / (4 * ((α : ℝ) + 2) * ((α : ℝ) + 3))) * symTensor4 μ ν ρ σ *
            scalarILI α η Λ (M ^ 2))
          atTop (𝓝 0) := by rfl

/-- Characterization of `WuCond2 α η κ`. -/
@[simp] theorem wuCond2_iff (α : ℤ) (η κ : ℝ → ℝ) :
    WuCond2 α η κ ↔ ∀ (M : ℝ), M ≠ 0 → ∀ (μ ν ρ σ : Fin 4),
      Tendsto (fun Λ : ℝ ↦ tensorILI4 α κ Λ (M ^ 2) μ ν ρ σ -
        (1 / (4 * ((α : ℝ) + 2) * ((α : ℝ) + 3))) * symTensor4 μ ν ρ σ *
          scalarILI α η Λ (M ^ 2))
        atTop (𝓝 0) := by rfl

end WuConditions

/-! ### 2. Auxiliary Regulators and Linear Functional Identities -/

section AuxiliaryRegulators

/-- Auxiliary rank-2 regulator `\eqref{regs}`:
$\tilde{\theta}_{-2\alpha}(x) = \frac{(\alpha + 2)\theta(x) - 2\eta(x)}{\alpha}$. -/
noncomputable def tildeTheta (α : ℤ) (η θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (((α : ℝ) + 2) * θ x - 2 * η x) / (α : ℝ)

/-- Unapplied definitional unfolding of `tildeTheta`. -/
theorem tildeTheta_def :
    tildeTheta = fun (α : ℤ) (η θ : ℝ → ℝ) (x : ℝ) ↦
      (((α : ℝ) + 2) * θ x - 2 * η x) / (α : ℝ) := by rfl

/-- Pointwise evaluation formula for `tildeTheta`. -/
@[simp] theorem tildeTheta_apply (α : ℤ) (η θ : ℝ → ℝ) (x : ℝ) :
    tildeTheta α η θ x = (((α : ℝ) + 2) * θ x - 2 * η x) / (α : ℝ) := by rfl

/-- Auxiliary rank-4 regulator `\eqref{regs}`:
$\tilde{\kappa}_{-2\alpha}(x) =
\frac{(\alpha + 2)(\alpha + 3)\kappa(x) - 6\eta(x)}{\alpha(\alpha + 5)}$. -/
noncomputable def tildeKappa (α : ℤ) (η κ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (((α : ℝ) + 2) * ((α : ℝ) + 3) * κ x - 6 * η x) / ((α : ℝ) * ((α : ℝ) + 5))

/-- Unapplied definitional unfolding of `tildeKappa`. -/
theorem tildeKappa_def :
    tildeKappa = fun (α : ℤ) (η κ : ℝ → ℝ) (x : ℝ) ↦
      (((α : ℝ) + 2) * ((α : ℝ) + 3) * κ x - 6 * η x) / ((α : ℝ) * ((α : ℝ) + 5)) := by rfl

/-- Pointwise evaluation formula for `tildeKappa`. -/
@[simp] theorem tildeKappa_apply (α : ℤ) (η κ : ℝ → ℝ) (x : ℝ) :
    tildeKappa α η κ x =
      (((α : ℝ) + 2) * ((α : ℝ) + 3) * κ x - 6 * η x) / ((α : ℝ) * ((α : ℝ) + 5)) := by rfl

private lemma tildeTheta_eq_sub (α : ℤ) (η θ : ℝ → ℝ) :
    tildeTheta α η θ =
      (fun x ↦ (((α : ℝ) + 2) / (α : ℝ)) * θ x) - (fun x ↦ (2 / (α : ℝ)) * η x) := by
  ext x; simp only [tildeTheta_apply, Pi.sub_apply, sub_div]; ring

private lemma tildeKappa_eq_sub (α : ℤ) (η κ : ℝ → ℝ) :
    tildeKappa α η κ =
      (fun x ↦ (((α : ℝ) + 2) * ((α : ℝ) + 3) / ((α : ℝ) * ((α : ℝ) + 5))) * κ x) -
        (fun x ↦ (6 / ((α : ℝ) * ((α : ℝ) + 5))) * η x) := by
  ext x; simp only [tildeKappa_apply, Pi.sub_apply, sub_div]; ring

/-- Simplified formula for `tildeTheta` at $\alpha = -1$:
$\tilde{\theta}_2 = 2\eta - \theta$. -/
theorem tildeTheta_neg_one (η θ : ℝ → ℝ) : tildeTheta (-1) η θ = 2 * η - θ := by
  ext x; simp only [tildeTheta_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply]; norm_num; ring

/-- Pointwise evaluation of `tildeTheta (-1) η θ`. -/
theorem tildeTheta_neg_one_apply (η θ : ℝ → ℝ) (x : ℝ) :
    tildeTheta (-1) η θ x = 2 * η x - θ x := by rw [tildeTheta_neg_one]; simp

/-- Simplified formula for `tildeKappa` at $\alpha = -1$:
$\tilde{\kappa}_2 = \frac{3}{2}\eta - \frac{1}{2}\kappa$. -/
theorem tildeKappa_neg_one (η κ : ℝ → ℝ) :
    tildeKappa (-1) η κ = (3 / 2 : ℝ) • η - (1 / 2 : ℝ) • κ := by
  ext x; simp only [tildeKappa_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring

/-- Pointwise evaluation of `tildeKappa (-1) η κ`. -/
theorem tildeKappa_neg_one_apply (η κ : ℝ → ℝ) (x : ℝ) :
    tildeKappa (-1) η κ x = (3 / 2) * η x - (1 / 2) * κ x := by rw [tildeKappa_neg_one]; simp

/-- `tildeTheta α η θ` inherits `IsHalfLineSchwartz` from `η` and `θ`. -/
theorem isHalfLineSchwartz_tildeTheta (α : ℤ) {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ) :
    IsHalfLineSchwartz (tildeTheta α η θ) := by
  rw [tildeTheta_eq_sub]
  exact (hθ.smul (((α : ℝ) + 2) / (α : ℝ))).sub (hη.smul (2 / (α : ℝ)))

/-- `tildeTheta α η θ` is a regulator whenever `α ≠ 0` and `η`, `θ` are regulators. -/
theorem isRegulator_tildeTheta {α : ℤ} (hα : α ≠ 0) {η θ : ℝ → ℝ}
    (hη : IsRegulator η) (hθ : IsRegulator θ) : IsRegulator (tildeTheta α η θ) := by
  refine (isRegulator_iff _).mpr
    ⟨isHalfLineSchwartz_tildeTheta α hη.isHalfLineSchwartz hθ.isHalfLineSchwartz, ?_⟩
  have hαr : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα
  simp only [tildeTheta_apply, hη.eval_zero, hθ.eval_zero]; field_simp [hαr]; ring

/-- `tildeKappa α η κ` inherits `IsHalfLineSchwartz` from `η` and `κ`. -/
theorem isHalfLineSchwartz_tildeKappa (α : ℤ) {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ) :
    IsHalfLineSchwartz (tildeKappa α η κ) := by
  rw [tildeKappa_eq_sub]
  exact (hκ.smul (((α : ℝ) + 2) * ((α : ℝ) + 3) / ((α : ℝ) * ((α : ℝ) + 5)))).sub
    (hη.smul (6 / ((α : ℝ) * ((α : ℝ) + 5))))

/-- `tildeKappa α η κ` is a regulator whenever `α ≠ 0`, `α ≠ -5`, and `η`, `κ` are regulators. -/
theorem isRegulator_tildeKappa {α : ℤ} (hα0 : α ≠ 0) (hα5 : α ≠ -5) {η κ : ℝ → ℝ}
    (hη : IsRegulator η) (hκ : IsRegulator κ) : IsRegulator (tildeKappa α η κ) := by
  refine (isRegulator_iff _).mpr
    ⟨isHalfLineSchwartz_tildeKappa α hη.isHalfLineSchwartz hκ.isHalfLineSchwartz, ?_⟩
  have hαr : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα0
  have hα5r : (α : ℝ) + 5 ≠ 0 := by exact_mod_cast show α + 5 ≠ 0 by omega
  simp only [tildeKappa_apply, hη.eval_zero, hκ.eval_zero]; field_simp [hαr, hα5r]; ring

/-- Mellin moments of `tildeTheta α η θ`. -/
theorem mellinMoment_tildeTheta (z : ℕ) (α : ℤ) {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ) :
    mellinMoment z (tildeTheta α η θ) =
      (((α : ℝ) + 2) * mellinMoment z θ - 2 * mellinMoment z η) / (α : ℝ) := by
  rw [tildeTheta_eq_sub, mellinMoment_sub z (hθ.smul _) (hη.smul _),
    mellinMoment_const_mul, mellinMoment_const_mul]; ring

/-- Mellin moments of `tildeKappa α η κ`. -/
theorem mellinMoment_tildeKappa (z : ℕ) (α : ℤ) {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ) :
    mellinMoment z (tildeKappa α η κ) =
      (((α : ℝ) + 2) * ((α : ℝ) + 3) * mellinMoment z κ - 6 * mellinMoment z η) /
        ((α : ℝ) * ((α : ℝ) + 5)) := by
  rw [tildeKappa_eq_sub, mellinMoment_sub z (hκ.smul _) (hη.smul _),
    mellinMoment_const_mul, mellinMoment_const_mul]; ring

/-- Simplified Mellin moment of `tildeTheta (-1) η θ`. -/
theorem mellinMoment_tildeTheta_neg_one (z : ℕ) {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ) :
    mellinMoment z (tildeTheta (-1) η θ) = 2 * mellinMoment z η - mellinMoment z θ := by
  rw [mellinMoment_tildeTheta z (-1) hη hθ]; norm_num; ring

/-- Simplified Mellin moment of `tildeKappa (-1) η κ`. -/
theorem mellinMoment_tildeKappa_neg_one (z : ℕ) {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ) :
    mellinMoment z (tildeKappa (-1) η κ) =
      (3 / 2) * mellinMoment z η - (1 / 2) * mellinMoment z κ := by
  rw [mellinMoment_tildeKappa z (-1) hη hκ]; norm_num; ring

/-- Logarithmic finite-part functional `gammaFinitePart` on `tildeTheta α η θ`. -/
theorem gammaFinitePart_tildeTheta (α : ℤ) {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ) :
    gammaFinitePart (tildeTheta α η θ) =
      (((α : ℝ) + 2) * gammaFinitePart θ - 2 * gammaFinitePart η) / (α : ℝ) := by
  rw [tildeTheta_eq_sub, gammaFinitePart_sub (hθ.smul _) (hη.smul _),
    gammaFinitePart_const_mul hθ, gammaFinitePart_const_mul hη]; ring

/-- Logarithmic finite-part functional `gammaFinitePart` on `tildeKappa α η κ`. -/
theorem gammaFinitePart_tildeKappa (α : ℤ) {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ) :
    gammaFinitePart (tildeKappa α η κ) =
      (((α : ℝ) + 2) * ((α : ℝ) + 3) * gammaFinitePart κ - 6 * gammaFinitePart η) /
        ((α : ℝ) * ((α : ℝ) + 5)) := by
  rw [tildeKappa_eq_sub, gammaFinitePart_sub (hκ.smul _) (hη.smul _),
    gammaFinitePart_const_mul hκ, gammaFinitePart_const_mul hη]; ring

/-- Simplified `gammaFinitePart` on `tildeTheta (-1) η θ`. -/
theorem gammaFinitePart_tildeTheta_neg_one {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ) :
    gammaFinitePart (tildeTheta (-1) η θ) = 2 * gammaFinitePart η - gammaFinitePart θ := by
  rw [gammaFinitePart_tildeTheta (-1) hη hθ]; norm_num; ring

/-- Simplified `gammaFinitePart` on `tildeKappa (-1) η κ`. -/
theorem gammaFinitePart_tildeKappa_neg_one {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ) :
    gammaFinitePart (tildeKappa (-1) η κ) =
      (3 / 2) * gammaFinitePart η - (1 / 2) * gammaFinitePart κ := by
  rw [gammaFinitePart_tildeKappa (-1) hη hκ]; norm_num; ring

/-- Linearity of `scalarILI` on `tildeTheta α η θ`. -/
theorem scalarILI_tildeTheta (α : ℤ) {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    scalarILI α (tildeTheta α η θ) Λ Msq =
      (((α : ℝ) + 2) * scalarILI α θ Λ Msq - 2 * scalarILI α η Λ Msq) / (α : ℝ) := by
  rw [tildeTheta_eq_sub, scalarILI_sub α (hθ.smul _) (hη.smul _) hΛ hM,
    scalarILI_const_mul, scalarILI_const_mul]; ring

/-- Linearity of `scalarILI` on `tildeKappa α η κ`. -/
theorem scalarILI_tildeKappa (α : ℤ) {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    scalarILI α (tildeKappa α η κ) Λ Msq =
      (((α : ℝ) + 2) * ((α : ℝ) + 3) * scalarILI α κ Λ Msq - 6 * scalarILI α η Λ Msq) /
        ((α : ℝ) * ((α : ℝ) + 5)) := by
  rw [tildeKappa_eq_sub, scalarILI_sub α (hκ.smul _) (hη.smul _) hΛ hM,
    scalarILI_const_mul, scalarILI_const_mul]; ring

end AuxiliaryRegulators

/-! ### 3. Reduction of Wu's Conditions to Scalar ILIs -/

section ScalarReductions

private lemma tendsto_const_mul_iff_zero {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} :
    Tendsto (fun x ↦ c * f x) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using h.const_mul c⟩
  have h1 := h.const_mul c⁻¹
  simp only [mul_zero] at h1
  exact h1.congr fun x ↦ by field_simp [hc]

private lemma tendsto_fin4_pair_iff {c : Fin 4 → Fin 4 → ℝ} (hc00 : c 0 0 ≠ 0)
    {g : Fin 4 → Fin 4 → ℝ → ℝ} {f : ℝ → ℝ}
    (heq : ∀ μ ν, (fun Λ ↦ g μ ν Λ) =ᶠ[atTop] (fun Λ ↦ c μ ν * f Λ)) :
    (∀ μ ν, Tendsto (g μ ν) atTop (𝓝 0)) ↔ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun h ↦ (tendsto_const_mul_iff_zero hc00).mp ((h 0 0).congr' (heq 0 0)),
    fun h μ ν ↦ ?_⟩
  simpa only [mul_zero] using (h.const_mul (c μ ν)).congr' (heq μ ν).symm

private lemma tendsto_fin4_quad_iff {c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hc0000 : c 0 0 0 0 ≠ 0) {g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ} {f : ℝ → ℝ}
    (heq : ∀ μ ν ρ σ, (fun Λ ↦ g μ ν ρ σ Λ) =ᶠ[atTop] (fun Λ ↦ c μ ν ρ σ * f Λ)) :
    (∀ μ ν ρ σ, Tendsto (g μ ν ρ σ) atTop (𝓝 0)) ↔ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun h ↦ (tendsto_const_mul_iff_zero hc0000).mp ((h 0 0 0 0).congr' (heq 0 0 0 0)),
    fun h μ ν ρ σ ↦ ?_⟩
  simpa only [mul_zero] using (h.const_mul (c μ ν ρ σ)).congr' (heq μ ν ρ σ).symm

/-- Scalar reduction `\eqref{Jcond1}` of `WuCond1` for $\alpha \ge -1$, $\alpha \ne 0$:
`WuCond1 α η θ` holds iff
$\frac{\alpha}{\alpha+2} J_{-2\alpha}[\tilde\theta_{-2\alpha}](M^2) -
M^2 J_{-2(\alpha+1)}[\theta](M^2) \to 0$ as $\Lambda \to \infty$ for all $M \ne 0$. -/
theorem wuCond1_iff_scalarILI {α : ℤ} (hα : -1 ≤ α) (hα0 : α ≠ 0) {η θ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hθ : IsHalfLineSchwartz θ) :
    WuCond1 α η θ ↔
      ∀ (M : ℝ), M ≠ 0 →
        Tendsto (fun Λ : ℝ ↦
          ((α : ℝ) / ((α : ℝ) + 2)) * scalarILI α (tildeTheta α η θ) Λ (M ^ 2) -
            M ^ 2 * scalarILI (α + 1) θ Λ (M ^ 2))
          atTop (𝓝 0) := by
  have hαr : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα0
  have hα2 : (α : ℝ) + 2 ≠ 0 := by exact_mod_cast show α + 2 ≠ 0 by omega
  rw [wuCond1_iff]
  refine forall₂_congr fun M hM ↦ tendsto_fin4_pair_iff
    (c := fun μ ν ↦ minkowskiMetricInv μ ν / 4)
    (div_ne_zero minkowskiMetricInv_zero_zero_ne_zero (by norm_num)) fun μ ν ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  rw [tensorILI2_eq_scalarILI α hθ hΛ hM2 μ ν, scalarILI_tildeTheta α hη hθ hΛ hM2]
  field_simp [hαr, hα2]; ring

/-- Scalar reduction `\eqref{Jcond2}` of `WuCond2` for $\alpha \ge -1$, $\alpha \ne 0$:
`WuCond2 α η κ` holds iff
$\frac{\alpha(\alpha+5)}{(\alpha+2)(\alpha+3)} J_{-2\alpha}[\tilde\kappa_{-2\alpha}](M^2) -
(2M^2 J_{-2(\alpha+1)}[\kappa](M^2) - M^4 J_{-2(\alpha+2)}[\kappa](M^2)) \to 0$
as $\Lambda \to \infty$ for all $M \ne 0$. -/
theorem wuCond2_iff_scalarILI {α : ℤ} (hα : -1 ≤ α) (hα0 : α ≠ 0) {η κ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) (hκ : IsHalfLineSchwartz κ) :
    WuCond2 α η κ ↔
      ∀ (M : ℝ), M ≠ 0 →
        Tendsto (fun Λ : ℝ ↦
          ((α : ℝ) * ((α : ℝ) + 5) / (((α : ℝ) + 2) * ((α : ℝ) + 3))) *
            scalarILI α (tildeKappa α η κ) Λ (M ^ 2) -
            (2 * M ^ 2 * scalarILI (α + 1) κ Λ (M ^ 2) -
              M ^ 4 * scalarILI (α + 2) κ Λ (M ^ 2)))
          atTop (𝓝 0) := by
  have hαr : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα0
  have hα2 : (α : ℝ) + 2 ≠ 0 := by exact_mod_cast show α + 2 ≠ 0 by omega
  have hα3 : (α : ℝ) + 3 ≠ 0 := by exact_mod_cast show α + 3 ≠ 0 by omega
  have hα5 : (α : ℝ) + 5 ≠ 0 := by exact_mod_cast show α + 5 ≠ 0 by omega
  rw [wuCond2_iff]
  refine forall₂_congr fun M hM ↦ tendsto_fin4_quad_iff
    (c := fun μ ν ρ σ ↦ symTensor4 μ ν ρ σ / 24)
    (div_ne_zero symTensor4_zero_zero_zero_zero_ne_zero (by norm_num)) fun μ ν ρ σ ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  rw [tensorILI4_eq_scalarILI α hκ hΛ hM2 μ ν ρ σ, scalarILI_tildeKappa α hη hκ hΛ hM2]
  field_simp [hαr, hα2, hα3, hα5]; ring

/-- Scalar reduction `\eqref{Jcond1_}` of `WuCond1 0 η θ`:
`WuCond1 0 η θ` holds iff $J_0[\theta](M^2) - J_0[\eta](M^2) - M^2 J_{-2}[\theta](M^2) \to 0$
as $\Lambda \to \infty$ for all $M \ne 0$. -/
theorem wuCond1_zero_iff_scalarILI {η θ : ℝ → ℝ} (hθ : IsHalfLineSchwartz θ) :
    WuCond1 0 η θ ↔
      ∀ (M : ℝ), M ≠ 0 →
        Tendsto (fun Λ : ℝ ↦
          (scalarILI 0 θ Λ (M ^ 2) - scalarILI 0 η Λ (M ^ 2)) -
            M ^ 2 * scalarILI 1 θ Λ (M ^ 2))
          atTop (𝓝 0) := by
  rw [wuCond1_iff]
  refine forall₂_congr fun M hM ↦ tendsto_fin4_pair_iff
    (c := fun μ ν ↦ minkowskiMetricInv μ ν / 4)
    (div_ne_zero minkowskiMetricInv_zero_zero_ne_zero (by norm_num)) fun μ ν ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  rw [tensorILI2_eq_scalarILI 0 hθ hΛ (sq_pos_of_ne_zero hM) μ ν]
  rw [show ((0 : ℤ) + 1 : ℤ) = 1 by norm_num, show ((0 : ℤ) : ℝ) = 0 by norm_num]
  ring

/-- Scalar reduction `\eqref{Jcond2_}` of `WuCond2 0 η κ`:
`WuCond2 0 η κ` holds iff
$(J_0[\kappa](M^2) - J_0[\eta](M^2)) - (2 M^2 J_{-2}[\kappa](M^2) - M^4 J_{-4}[\kappa](M^2)) \to 0$
as $\Lambda \to \infty$ for all $M \ne 0$. -/
theorem wuCond2_zero_iff_scalarILI {η κ : ℝ → ℝ} (hκ : IsHalfLineSchwartz κ) :
    WuCond2 0 η κ ↔
      ∀ (M : ℝ), M ≠ 0 →
        Tendsto (fun Λ : ℝ ↦
          (scalarILI 0 κ Λ (M ^ 2) - scalarILI 0 η Λ (M ^ 2)) -
            (2 * M ^ 2 * scalarILI 1 κ Λ (M ^ 2) - M ^ 4 * scalarILI 2 κ Λ (M ^ 2)))
          atTop (𝓝 0) := by
  rw [wuCond2_iff]
  refine forall₂_congr fun M hM ↦ tendsto_fin4_quad_iff
    (c := fun μ ν ρ σ ↦ symTensor4 μ ν ρ σ / 24)
    (div_ne_zero symTensor4_zero_zero_zero_zero_ne_zero (by norm_num)) fun μ ν ρ σ ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  rw [tensorILI4_eq_scalarILI 0 hκ hΛ (sq_pos_of_ne_zero hM) μ ν ρ σ]
  rw [show ((0 : ℤ) + 1 : ℤ) = 1 by norm_num,
    show ((0 : ℤ) + 2 : ℤ) = 2 by norm_num, show ((0 : ℤ) : ℝ) = 0 by norm_num]
  ring

end ScalarReductions

/-! ### 4. Automatic Satisfaction for Convergent ILIs (`1 ≤ α`) -/

section ConvergentILIs

/-- Automatic satisfaction of `WuCond1` for all convergent ILIs (`1 ≤ α`) and arbitrary regulators
`η`, `θ`. -/
theorem wuCond1_of_one_le {α : ℤ} (hα : 1 ≤ α) {η θ : ℝ → ℝ}
    (hη : IsRegulator η) (hθ : IsRegulator θ) :
    WuCond1 α η θ := by
  have hα0 : α ≠ 0 := by omega
  rw [wuCond1_iff_scalarILI (by omega) hα0 hη.isHalfLineSchwartz hθ.isHalfLineSchwartz]
  intro M hM
  have htilde := isRegulator_tildeTheta hα0 hη hθ
  have h1 := (scalarILI_tendsto_of_pos hα htilde hM).const_mul ((α : ℝ) / ((α : ℝ) + 2))
  have h2 := (scalarILI_tendsto_of_pos (by omega : 1 ≤ α + 1) hθ hM).const_mul (M ^ 2)
  refine (h1.sub h2).trans_eq ?_
  congr 1
  have hαr : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα0
  have hα1 : (1 + (α : ℝ)) ≠ 0 := by exact_mod_cast show 1 + α ≠ 0 by omega
  have hα2 : (α : ℝ) + 2 ≠ 0 := by exact_mod_cast show α + 2 ≠ 0 by omega
  have hM2a : M ^ (2 * α) ≠ 0 := zpow_ne_zero _ hM
  have hpow1 : M ^ (2 * (α + 1)) = M ^ (2 * α) * M ^ 2 := by
    rw [show 2 * (α + 1) = 2 * α + ((2 : ℕ) : ℤ) by ring, zpow_add₀ hM, zpow_natCast]
  push_cast
  rw [hpow1]
  field_simp [hαr, hα1, hα2, hM2a, hM, Real.pi_ne_zero]
  ring

/-- Automatic satisfaction of `WuCond2` for all convergent ILIs (`1 ≤ α`) and arbitrary regulators
`η`, `κ`. -/
theorem wuCond2_of_one_le {α : ℤ} (hα : 1 ≤ α) {η κ : ℝ → ℝ}
    (hη : IsRegulator η) (hκ : IsRegulator κ) :
    WuCond2 α η κ := by
  have hα0 : α ≠ 0 := by omega
  have hα5 : α ≠ -5 := by omega
  rw [wuCond2_iff_scalarILI (by omega) hα0 hη.isHalfLineSchwartz hκ.isHalfLineSchwartz]
  intro M hM
  have htilde := isRegulator_tildeKappa hα0 hα5 hη hκ
  have h1 := (scalarILI_tendsto_of_pos hα htilde hM).const_mul
    ((α : ℝ) * ((α : ℝ) + 5) / (((α : ℝ) + 2) * ((α : ℝ) + 3)))
  have h2 := (scalarILI_tendsto_of_pos (by omega : 1 ≤ α + 1) hκ hM).const_mul (2 * M ^ 2)
  have h3 := (scalarILI_tendsto_of_pos (by omega : 1 ≤ α + 2) hκ hM).const_mul (M ^ 4)
  refine (h1.sub (h2.sub h3)).trans_eq ?_
  congr 1
  have hαr : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα0
  have hα1 : (1 + (α : ℝ)) ≠ 0 := by exact_mod_cast show 1 + α ≠ 0 by omega
  have hα2 : (α : ℝ) + 2 ≠ 0 := by exact_mod_cast show α + 2 ≠ 0 by omega
  have hα3 : (α : ℝ) + 3 ≠ 0 := by exact_mod_cast show α + 3 ≠ 0 by omega
  have hM2a : M ^ (2 * α) ≠ 0 := zpow_ne_zero _ hM
  have hpow1 : M ^ (2 * (α + 1)) = M ^ (2 * α) * M ^ 2 := by
    rw [show 2 * (α + 1) = 2 * α + ((2 : ℕ) : ℤ) by ring, zpow_add₀ hM, zpow_natCast]
  have hpow2 : M ^ (2 * (α + 2)) = M ^ (2 * α) * M ^ 4 := by
    rw [show 2 * (α + 2) = 2 * α + ((4 : ℕ) : ℤ) by ring, zpow_add₀ hM, zpow_natCast]
  push_cast
  rw [hpow1, hpow2]
  field_simp [hαr, hα1, hα2, hα3, hM2a, hM, Real.pi_ne_zero]
  ring

end ConvergentILIs

/-! ### 5. Exact Equivalence for Logarithmically Divergent ILIs (`α = 0`, `\eqref{gamma0}`) -/

section LogDivergent

private lemma scalarILI_zero_sub_tendsto {η₀ η₁ : ℝ → ℝ}
    (h₀ : IsRegulator η₀) (h₁ : IsRegulator η₁) {M : ℝ} (hM : M ≠ 0) :
    Tendsto (fun Λ : ℝ ↦ scalarILI 0 η₁ Λ (M ^ 2) - scalarILI 0 η₀ Λ (M ^ 2))
      atTop (𝓝 ((1 / (8 * π ^ 2)) * (gammaFinitePart η₁ - gammaFinitePart η₀))) := by
  have h0 := (Asymptotics.isLittleO_one_iff ℝ).mp (scalarILI_zero_isLittleO h₀ hM)
  have h1 := (Asymptotics.isLittleO_one_iff ℝ).mp (scalarILI_zero_isLittleO h₁ hM)
  have hdiff := (h1.sub h0).add_const
    ((1 / (8 * π ^ 2)) * (gammaFinitePart η₁ - gammaFinitePart η₀))
  rw [sub_self, zero_add] at hdiff
  exact hdiff.congr fun Λ ↦ by ring

private lemma tendsto_logDiv_iff {f : ℝ → ℝ → ℝ} {c₀ : ℝ}
    (hlim : ∀ {M : ℝ}, M ≠ 0 → Tendsto (f M) atTop (𝓝 ((1 / (8 * π ^ 2)) * c₀))) :
    (∀ M : ℝ, M ≠ 0 → Tendsto (f M) atTop (𝓝 0)) ↔ c₀ = 0 := by
  refine ⟨fun h ↦ ?_, fun hc0 M hM ↦ ?_⟩
  · have heq := tendsto_nhds_unique (hlim one_ne_zero) (h 1 one_ne_zero)
    exact (mul_eq_zero.mp heq).resolve_left (by positivity)
  · rw [hc0, mul_zero] at hlim
    exact hlim hM

/-- Exact equivalence `\eqref{gamma0}` at $\alpha = 0$ for rank-2 ILIs:
`WuCond1 0 η₀ θ₀` holds iff $\gamma[\theta_0] - \gamma[\eta_0] = 1/4$. -/
theorem wuCond1_zero_iff {η₀ θ₀ : ℝ → ℝ} (hη : IsRegulator η₀) (hθ : IsRegulator θ₀) :
    WuCond1 0 η₀ θ₀ ↔ gammaFinitePart θ₀ - gammaFinitePart η₀ = 1 / 4 := by
  rw [wuCond1_zero_iff_scalarILI hθ.isHalfLineSchwartz, ← sub_eq_zero]
  refine tendsto_logDiv_iff fun {M} hM ↦ ?_
  have hA := scalarILI_zero_sub_tendsto hη hθ hM
  have hB := (scalarILI_tendsto_of_pos (by decide : (1 : ℤ) ≤ 1) hθ hM).const_mul (M ^ 2)
  refine (hA.sub hB).trans_eq ?_
  congr 1; push_cast; field_simp [hM, Real.pi_ne_zero]; ring

/-- Exact equivalence `\eqref{gamma0}` at $\alpha = 0$ for rank-4 ILIs:
`WuCond2 0 η₀ κ₀` holds iff $\gamma[\kappa_0] - \gamma[\eta_0] = 5/12$. -/
theorem wuCond2_zero_iff {η₀ κ₀ : ℝ → ℝ} (hη : IsRegulator η₀) (hκ : IsRegulator κ₀) :
    WuCond2 0 η₀ κ₀ ↔ gammaFinitePart κ₀ - gammaFinitePart η₀ = 5 / 12 := by
  rw [wuCond2_zero_iff_scalarILI hκ.isHalfLineSchwartz, ← sub_eq_zero]
  refine tendsto_logDiv_iff fun {M} hM ↦ ?_
  have hA := scalarILI_zero_sub_tendsto hη hκ hM
  have hB := (scalarILI_tendsto_of_pos (by decide : (1 : ℤ) ≤ 1) hκ hM).const_mul (2 * M ^ 2)
  have hC := (scalarILI_tendsto_of_pos (by decide : (1 : ℤ) ≤ 2) hκ hM).const_mul (M ^ 4)
  refine (hA.sub (hB.sub hC)).trans_eq ?_
  congr 1; push_cast; field_simp [hM, Real.pi_ne_zero]; ring

end LogDivergent

/-! ### 6. Quadratic Divergences (`α = -1`, `\eqref{J2cond1}`–`\eqref{gamma2}`) -/

section QuadDivergent

/-- If $\Lambda^2 c_1 + c_0 \to 0$ as $\Lambda \to \infty$, then $c_1 = 0$ and $c_0 = 0$. -/
theorem eq_zero_of_tendsto_sq_mul_add {c₁ c₀ : ℝ}
    (h : Tendsto (fun Λ : ℝ ↦ Λ ^ 2 * c₁ + c₀) atTop (𝓝 0)) :
    c₁ = 0 ∧ c₀ = 0 := by
  have hinv : Tendsto (fun Λ : ℝ ↦ Λ⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hprod : Tendsto (fun Λ : ℝ ↦ Λ⁻¹ ^ 2 * (Λ ^ 2 * c₁ + c₀)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.mul h
  have hlim : Tendsto (fun Λ : ℝ ↦ Λ⁻¹ ^ 2 * (Λ ^ 2 * c₁ + c₀)) atTop (𝓝 c₁) := by
    have hadd := (tendsto_const_nhds (x := c₁)).add (hinv.const_mul c₀)
    simp only [mul_zero, add_zero] at hadd
    refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun Λ hΛ ↦ ?_)
    field_simp [hΛ.ne']
  have hc₁ : c₁ = 0 := tendsto_nhds_unique hlim hprod
  subst hc₁
  simp only [mul_zero, zero_add] at h
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds h⟩

/-- Asymptotic expansion `\eqref{J2cond1}` at $\alpha = -1$:
$J_2[\tilde\theta_2](M^2) + M^2 J_0[\theta_2](M^2) =
\frac{1}{8\pi^2}\left(\Lambda^2 C_1[\tilde\theta_2] +
2 M^2(\gamma[\theta_2] - \gamma[\eta_2] - 1/4)\right) + o(1)$. -/
theorem wuCond1_neg_one_isLittleO {η₂ θ₂ : ℝ → ℝ} (hη : IsRegulator η₂) (hθ : IsRegulator θ₂)
    {M : ℝ} (hM : M ≠ 0) :
    (fun Λ : ℝ ↦
      (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (M ^ 2) + M ^ 2 * scalarILI 0 θ₂ Λ (M ^ 2)) -
        (1 / (8 * π ^ 2)) *
          (Λ ^ 2 * mellinMoment 1 (tildeTheta (-1) η₂ θ₂) +
            2 * M ^ 2 * (gammaFinitePart θ₂ - gammaFinitePart η₂ - 1 / 4)))
      =o[atTop] (fun _ ↦ (1 : ℝ)) := by
  have htilde := isRegulator_tildeTheta (by decide : (-1 : ℤ) ≠ 0) hη hθ
  have hA := (Asymptotics.isLittleO_one_iff ℝ).mp (scalarILI_neg_one_isLittleO htilde hM)
  have hB := ((Asymptotics.isLittleO_one_iff ℝ).mp
    (scalarILI_zero_isLittleO hθ hM)).const_mul (M ^ 2)
  rw [mul_zero] at hB
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine (Asymptotics.isLittleO_one_iff ℝ).mpr (hsum.congr fun Λ ↦ ?_)
  rw [gammaFinitePart_tildeTheta_neg_one hη.isHalfLineSchwartz hθ.isHalfLineSchwartz]; ring

/-- Asymptotic expansion `\eqref{J2cond2}` at $\alpha = -1$:
$J_2[\tilde\kappa_2](M^2) + M^2 J_0[\kappa_2](M^2) - \frac{1}{2} M^4 J_{-2}[\kappa_2](M^2) =
\frac{1}{8\pi^2}\left(\Lambda^2 C_1[\tilde\kappa_2] +
\frac{3}{2} M^2(\gamma[\kappa_2] - \gamma[\eta_2] - 5/12)\right) + o(1)$. -/
theorem wuCond2_neg_one_isLittleO {η₂ κ₂ : ℝ → ℝ} (hη : IsRegulator η₂) (hκ : IsRegulator κ₂)
    {M : ℝ} (hM : M ≠ 0) :
    (fun Λ : ℝ ↦
      (scalarILI (-1) (tildeKappa (-1) η₂ κ₂) Λ (M ^ 2) +
        M ^ 2 * scalarILI 0 κ₂ Λ (M ^ 2) - (1 / 2) * M ^ 4 * scalarILI 1 κ₂ Λ (M ^ 2)) -
        (1 / (8 * π ^ 2)) *
          (Λ ^ 2 * mellinMoment 1 (tildeKappa (-1) η₂ κ₂) +
            (3 / 2) * M ^ 2 * (gammaFinitePart κ₂ - gammaFinitePart η₂ - 5 / 12)))
      =o[atTop] (fun _ ↦ (1 : ℝ)) := by
  have htilde := isRegulator_tildeKappa (by decide : (-1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ -5) hη hκ
  have hA := (Asymptotics.isLittleO_one_iff ℝ).mp (scalarILI_neg_one_isLittleO htilde hM)
  have hB := ((Asymptotics.isLittleO_one_iff ℝ).mp
    (scalarILI_zero_isLittleO hκ hM)).const_mul (M ^ 2)
  have hC := (scalarILI_tendsto_of_pos (by decide : (1 : ℤ) ≤ 1) hκ hM).const_mul ((1 / 2) * M ^ 4)
  have hC0 : Tendsto
      (fun Λ : ℝ ↦ (1 / 2) * M ^ 4 * scalarILI 1 κ₂ Λ (M ^ 2) - M ^ 2 / (64 * π ^ 2))
      atTop (𝓝 0) := by
    refine (hC.sub_const (M ^ 2 / (64 * π ^ 2))).trans_eq ?_
    congr 1; push_cast; field_simp [hM, Real.pi_ne_zero]; ring
  rw [mul_zero] at hB
  have hsum := (hA.add hB).sub hC0
  rw [add_zero, sub_zero] at hsum
  refine (Asymptotics.isLittleO_one_iff ℝ).mpr (hsum.congr fun Λ ↦ ?_)
  rw [gammaFinitePart_tildeKappa_neg_one hη.isHalfLineSchwartz hκ.isHalfLineSchwartz]; ring

private lemma tendsto_quadDiv_iff {f : ℝ → ℝ → ℝ} {k d c₁ c₀ : ℝ}
    (hk : k ≠ 0) (hd : d ≠ 0)
    (herr : ∀ {M : ℝ}, M ≠ 0 →
      (fun Λ : ℝ ↦ f M Λ - (1 / (8 * π ^ 2)) * (Λ ^ 2 * c₁ + d * M ^ 2 * c₀)) =o[atTop]
        (fun _ ↦ (1 : ℝ))) :
    (∀ (M : ℝ), M ≠ 0 → Tendsto (fun Λ : ℝ ↦ k * f M Λ) atTop (𝓝 0)) ↔ c₁ = 0 ∧ c₀ = 0 := by
  constructor
  · intro h
    have h1 := (tendsto_const_mul_iff_zero hk).mp (h 1 one_ne_zero)
    have he1 := (Asymptotics.isLittleO_one_iff ℝ).mp (herr one_ne_zero)
    have hdiff := h1.sub he1
    rw [sub_zero] at hdiff
    have hlead : Tendsto (fun Λ : ℝ ↦ Λ ^ 2 * c₁ + d * c₀) atTop (𝓝 0) :=
      (tendsto_const_mul_iff_zero (by positivity : (1 / (8 * π ^ 2) : ℝ) ≠ 0)).mp
        (hdiff.congr fun Λ ↦ by ring)
    obtain ⟨hc1, hc0⟩ := eq_zero_of_tendsto_sq_mul_add hlead
    exact ⟨hc1, (mul_eq_zero.mp hc0).resolve_left hd⟩
  · rintro ⟨hc1, hc0⟩ M hM
    refine (tendsto_const_mul_iff_zero hk).mpr ?_
    exact ((Asymptotics.isLittleO_one_iff ℝ).mp (herr hM)).congr fun Λ ↦ by
      rw [hc1, hc0]; ring

/-- Exact equivalence `\eqref{C1eqn}` and `\eqref{gamma2}` at $\alpha = -1$ for rank-2 ILIs:
`WuCond1 (-1) η₂ θ₂` holds iff `tildeTheta (-1) η₂ θ₂` is an enhanced regulator of order `1`
and $\gamma[\theta_2] - \gamma[\eta_2] = 1/4$. -/
theorem wuCond1_neg_one_iff {η₂ θ₂ : ℝ → ℝ} (hη : IsRegulator η₂) (hθ : IsRegulator θ₂) :
    WuCond1 (-1) η₂ θ₂ ↔
      IsEnhancedOrder 1 (tildeTheta (-1) η₂ θ₂) ∧
        gammaFinitePart θ₂ - gammaFinitePart η₂ = 1 / 4 := by
  rw [wuCond1_iff_scalarILI (by decide) (by decide) hη.isHalfLineSchwartz hθ.isHalfLineSchwartz,
    isEnhancedOrder_iff, and_iff_right (isRegulator_tildeTheta (by decide) hη hθ),
    ← sub_eq_zero (b := (1 / 4 : ℝ))]
  refine (forall₂_congr fun M hM ↦ ?_).trans
    (tendsto_quadDiv_iff (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
      fun {M} hM ↦ wuCond1_neg_one_isLittleO hη hθ hM)
  rw [show (fun Λ : ℝ ↦ (((-1 : ℤ) : ℝ) / (((-1 : ℤ) : ℝ) + 2)) *
      scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (M ^ 2) -
      M ^ 2 * scalarILI ((-1) + 1) θ₂ Λ (M ^ 2)) =
    fun Λ : ℝ ↦ (-1 : ℝ) * (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (M ^ 2) +
      M ^ 2 * scalarILI 0 θ₂ Λ (M ^ 2)) from funext fun Λ ↦ by
    rw [show ((-1 : ℤ) + 1 : ℤ) = 0 by norm_num, show ((-1 : ℤ) : ℝ) = -1 by norm_num]; ring]

/-- Explicit Mellin-moment form of `wuCond1_neg_one_iff`:
`WuCond1 (-1) η₂ θ₂` holds iff $C_1[2\eta_2 - \theta_2] = 0$ and
$\gamma[\theta_2] - \gamma[\eta_2] = 1/4$. -/
theorem wuCond1_neg_one_iff_mellinMoment {η₂ θ₂ : ℝ → ℝ}
    (hη : IsRegulator η₂) (hθ : IsRegulator θ₂) :
    WuCond1 (-1) η₂ θ₂ ↔
      mellinMoment 1 (2 * η₂ - θ₂) = 0 ∧ gammaFinitePart θ₂ - gammaFinitePart η₂ = 1 / 4 := by
  rw [wuCond1_neg_one_iff hη hθ, isEnhancedOrder_iff, tildeTheta_neg_one]
  exact and_congr_left fun _ ↦
    and_iff_right (tildeTheta_neg_one η₂ θ₂ ▸ isRegulator_tildeTheta (by decide) hη hθ)

/-- Exact equivalence `\eqref{C1eqn}` and `\eqref{gamma2}` at $\alpha = -1$ for rank-4 ILIs:
`WuCond2 (-1) η₂ κ₂` holds iff `tildeKappa (-1) η₂ κ₂` is an enhanced regulator of order `1`
and $\gamma[\kappa_2] - \gamma[\eta_2] = 5/12$. -/
theorem wuCond2_neg_one_iff {η₂ κ₂ : ℝ → ℝ} (hη : IsRegulator η₂) (hκ : IsRegulator κ₂) :
    WuCond2 (-1) η₂ κ₂ ↔
      IsEnhancedOrder 1 (tildeKappa (-1) η₂ κ₂) ∧
        gammaFinitePart κ₂ - gammaFinitePart η₂ = 5 / 12 := by
  rw [wuCond2_iff_scalarILI (by decide) (by decide) hη.isHalfLineSchwartz hκ.isHalfLineSchwartz,
    isEnhancedOrder_iff,
    and_iff_right (isRegulator_tildeKappa (by decide) (by decide) hη hκ),
    ← sub_eq_zero (b := (5 / 12 : ℝ))]
  refine (forall₂_congr fun M hM ↦ ?_).trans
    (tendsto_quadDiv_iff (by norm_num : (-2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)
      fun {M} hM ↦ wuCond2_neg_one_isLittleO hη hκ hM)
  rw [show (fun Λ : ℝ ↦ (((-1 : ℤ) : ℝ) * (((-1 : ℤ) : ℝ) + 5) /
      ((((-1 : ℤ) : ℝ) + 2) * (((-1 : ℤ) : ℝ) + 3))) *
      scalarILI (-1) (tildeKappa (-1) η₂ κ₂) Λ (M ^ 2) -
      (2 * M ^ 2 * scalarILI ((-1) + 1) κ₂ Λ (M ^ 2) -
        M ^ 4 * scalarILI ((-1) + 2) κ₂ Λ (M ^ 2))) =
    fun Λ : ℝ ↦ (-2 : ℝ) * (scalarILI (-1) (tildeKappa (-1) η₂ κ₂) Λ (M ^ 2) +
      M ^ 2 * scalarILI 0 κ₂ Λ (M ^ 2) - (1 / 2) * M ^ 4 * scalarILI 1 κ₂ Λ (M ^ 2)) from
    funext fun Λ ↦ by
      rw [show ((-1 : ℤ) + 1 : ℤ) = 0 by norm_num,
        show ((-1 : ℤ) + 2 : ℤ) = 1 by norm_num, show ((-1 : ℤ) : ℝ) = -1 by norm_num]; ring]

/-- Explicit Mellin-moment form of `wuCond2_neg_one_iff`:
`WuCond2 (-1) η₂ κ₂` holds iff $C_1[\frac{3}{2}\eta_2 - \frac{1}{2}\kappa_2] = 0$ and
$\gamma[\kappa_2] - \gamma[\eta_2] = 5/12$. -/
theorem wuCond2_neg_one_iff_mellinMoment {η₂ κ₂ : ℝ → ℝ}
    (hη : IsRegulator η₂) (hκ : IsRegulator κ₂) :
    WuCond2 (-1) η₂ κ₂ ↔
      mellinMoment 1 ((3 / 2 : ℝ) • η₂ - (1 / 2 : ℝ) • κ₂) = 0 ∧
        gammaFinitePart κ₂ - gammaFinitePart η₂ = 5 / 12 := by
  rw [wuCond2_neg_one_iff hη hκ, isEnhancedOrder_iff, tildeKappa_neg_one]
  exact and_congr_left fun _ ↦
    and_iff_right (tildeKappa_neg_one η₂ κ₂ ▸
      isRegulator_tildeKappa (by decide) (by decide) hη hκ)

end QuadDivergent

/-! ### 7. General Rescaled Enhanced-Regulator Solution (Eq. 161) and Non-Vacuity -/

section RescaledSolution

/-- Rescaled regulator $\eta_c(x) = \eta(c x)$ for a positive scale factor $c$. -/
def rescaledRegulator (η : ℝ → ℝ) (c x : ℝ) : ℝ := η (c * x)

/-- Unapplied definitional unfolding of `rescaledRegulator`. -/
theorem rescaledRegulator_def :
    rescaledRegulator = fun (η : ℝ → ℝ) (c x : ℝ) ↦ η (c * x) := by rfl

/-- Pointwise evaluation formula for `rescaledRegulator`. -/
@[simp] theorem rescaledRegulator_apply (η : ℝ → ℝ) (c x : ℝ) :
    rescaledRegulator η c x = η (c * x) := by rfl

/-- Rescaling by `c > 0` preserves `IsHalfLineSchwartz`. -/
theorem isHalfLineSchwartz_rescaledRegulator {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {c : ℝ} (hc : 0 < c) : IsHalfLineSchwartz (rescaledRegulator η c) := by
  simpa [rescaledRegulator_def] using hη.scale hc

/-- Rescaling by `c > 0` preserves `IsRegulator`. -/
theorem isRegulator_rescaledRegulator {η : ℝ → ℝ} (hη : IsRegulator η) {c : ℝ} (hc : 0 < c) :
    IsRegulator (rescaledRegulator η c) := by
  simpa [rescaledRegulator_def] using hη.scale hc

/-- Mellin-moment scaling identity for `rescaledRegulator`. -/
theorem mellinMoment_rescaledRegulator (z : ℕ) (η : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    mellinMoment z (rescaledRegulator η c) = c ^ (-(z + 1 : ℤ)) * mellinMoment z η := by
  simpa [rescaledRegulator_def] using mellinMoment_scale z η hc

/-- Logarithmic finite-part scaling identity for `rescaledRegulator`:
$\gamma[\eta_c] = \gamma[\eta] - \ln c$. -/
theorem gammaFinitePart_rescaledRegulator {η : ℝ → ℝ} (hη : IsRegulator η) {c : ℝ} (hc : 0 < c) :
    gammaFinitePart (rescaledRegulator η c) = gammaFinitePart η - Real.log c := by
  simpa [rescaledRegulator_def] using gammaFinitePart_scale hη hc

/-- Rescaling by `c > 0` preserves `IsEnhancedOrder z`. -/
theorem isEnhancedOrder_rescaledRegulator {z : ℕ} {η : ℝ → ℝ} (hη : IsEnhancedOrder z η)
    {c : ℝ} (hc : 0 < c) : IsEnhancedOrder z (rescaledRegulator η c) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedOrder_iff z η).mp hη
  refine (isEnhancedOrder_iff z _).mpr ⟨isRegulator_rescaledRegulator hreg hc, ?_⟩
  rw [mellinMoment_rescaledRegulator z η hc, hm, mul_zero]

/-- General rescaled enhanced-regulator solution to `WuCond1` for all $\alpha \ge -1$ (Eq. 161):
for any order-1 enhanced regulator $\eta_1$, setting $\eta = \eta_1$ and
$\theta(x) = \eta_1(e^{-1/4} x)$ satisfies `WuCond1 α η θ` for every $\alpha \ge -1$. -/
theorem wuCond1_rescaledSolution {η₁ : ℝ → ℝ} (hη₁ : IsEnhancedOrder 1 η₁) :
    ∀ α : ℤ, -1 ≤ α → WuCond1 α η₁ (rescaledRegulator η₁ (Real.exp (-1 / 4))) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedOrder_iff 1 η₁).mp hη₁
  have hc : 0 < Real.exp (-1 / 4) := Real.exp_pos _
  let θ := rescaledRegulator η₁ (Real.exp (-1 / 4))
  have hθ : IsRegulator θ := isRegulator_rescaledRegulator hreg hc
  have hmθ : mellinMoment 1 θ = 0 := by
    dsimp [θ]; rw [mellinMoment_rescaledRegulator 1 η₁ hc, hm, mul_zero]
  have hgamma : gammaFinitePart θ - gammaFinitePart η₁ = 1 / 4 := by
    dsimp [θ]; rw [gammaFinitePart_rescaledRegulator hreg hc, Real.log_exp]; ring
  intro α hα
  rcases (by omega : α = -1 ∨ α = 0 ∨ 1 ≤ α) with rfl | rfl | h1
  · refine (wuCond1_neg_one_iff hreg hθ).mpr ⟨?_, hgamma⟩
    refine (isEnhancedOrder_iff 1 _).mpr ⟨isRegulator_tildeTheta (by decide) hreg hθ, ?_⟩
    rw [mellinMoment_tildeTheta_neg_one 1 hreg.isHalfLineSchwartz hθ.isHalfLineSchwartz, hm, hmθ]
    ring
  · exact (wuCond1_zero_iff hreg hθ).mpr hgamma
  · exact wuCond1_of_one_le h1 hreg hθ

/-- General rescaled enhanced-regulator solution to `WuCond2` for all $\alpha \ge -1$ (Eq. 161):
for any order-1 enhanced regulator $\eta_1$, setting $\eta = \eta_1$ and
$\kappa(x) = \eta_1(e^{-5/12} x)$ satisfies `WuCond2 α η κ` for every $\alpha \ge -1$. -/
theorem wuCond2_rescaledSolution {η₁ : ℝ → ℝ} (hη₁ : IsEnhancedOrder 1 η₁) :
    ∀ α : ℤ, -1 ≤ α → WuCond2 α η₁ (rescaledRegulator η₁ (Real.exp (-5 / 12))) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedOrder_iff 1 η₁).mp hη₁
  have hc : 0 < Real.exp (-5 / 12) := Real.exp_pos _
  let κ := rescaledRegulator η₁ (Real.exp (-5 / 12))
  have hκ : IsRegulator κ := isRegulator_rescaledRegulator hreg hc
  have hmκ : mellinMoment 1 κ = 0 := by
    dsimp [κ]; rw [mellinMoment_rescaledRegulator 1 η₁ hc, hm, mul_zero]
  have hgamma : gammaFinitePart κ - gammaFinitePart η₁ = 5 / 12 := by
    dsimp [κ]; rw [gammaFinitePart_rescaledRegulator hreg hc, Real.log_exp]; ring
  intro α hα
  rcases (by omega : α = -1 ∨ α = 0 ∨ 1 ≤ α) with rfl | rfl | h1
  · refine (wuCond2_neg_one_iff hreg hκ).mpr ⟨?_, hgamma⟩
    refine (isEnhancedOrder_iff 1 _).mpr
      ⟨isRegulator_tildeKappa (by decide) (by decide) hreg hκ, ?_⟩
    rw [mellinMoment_tildeKappa_neg_one 1 hreg.isHalfLineSchwartz hκ.isHalfLineSchwartz, hm, hmκ]
    ring
  · exact (wuCond2_zero_iff hreg hκ).mpr hgamma
  · exact wuCond2_of_one_le h1 hreg hκ

/-- Complete rescaled enhanced-regulator solution (Eq. 161) simultaneously satisfying `WuCond1`
and `WuCond2` for every $\alpha \ge -1$. -/
theorem wuCond_rescaledSolution {η₁ : ℝ → ℝ} (hη₁ : IsEnhancedOrder 1 η₁) :
    IsRegulator η₁ ∧
      IsRegulator (rescaledRegulator η₁ (Real.exp (-1 / 4))) ∧
      IsRegulator (rescaledRegulator η₁ (Real.exp (-5 / 12))) ∧
      ∀ α : ℤ, -1 ≤ α →
        WuCond1 α η₁ (rescaledRegulator η₁ (Real.exp (-1 / 4))) ∧
        WuCond2 α η₁ (rescaledRegulator η₁ (Real.exp (-5 / 12))) := by
  obtain ⟨hreg, _⟩ := (isEnhancedOrder_iff 1 η₁).mp hη₁
  exact ⟨hreg, isRegulator_rescaledRegulator hreg (Real.exp_pos _),
    isRegulator_rescaledRegulator hreg (Real.exp_pos _),
    fun α hα ↦ ⟨wuCond1_rescaledSolution hη₁ α hα, wuCond2_rescaledSolution hη₁ α hα⟩⟩

/-- Existence of an explicit order-1 enhanced regulator, given by
$\eta_1(x) = e^{-x}(1 - \frac{1}{2}x)$. -/
theorem exists_isEnhancedOrder_one : ∃ η₁ : ℝ → ℝ, IsEnhancedOrder 1 η₁ := by
  let η₀ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let η₁ : ℝ → ℝ := η₀ - (fun x ↦ (1 / 2 : ℝ) * (x ^ 1 * η₀ x))
  have h₀ : IsHalfLineSchwartz η₀ := isHalfLineSchwartz_exp_neg
  have h₁ : IsHalfLineSchwartz η₁ := h₀.sub ((h₀.mul_pow 1).smul (1 / 2))
  have h0_eval : η₁ 0 = 1 := by simp [η₁, η₀]
  have hreg : IsRegulator η₁ := (isRegulator_iff _).mpr ⟨h₁, h0_eval⟩
  have hm0 : mellinMoment 1 η₀ = 1 := by
    rw [mellinMoment_def]
    simpa [η₀, pow_one, one_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos
  have hm1 : mellinMoment 1 (fun x ↦ x ^ 1 * η₀ x) = 2 := by
    rw [mellinMoment_def]
    have heq : (fun x : ℝ ↦ x ^ 1 * (x ^ 1 * η₀ x)) = fun x ↦ x ^ 2 * Real.exp (-(1 * x)) := by
      ext x; simp only [η₀, one_mul]; ring
    rw [heq]
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 one_pos
  have hm : mellinMoment 1 η₁ = 0 := by
    dsimp [η₁]
    rw [mellinMoment_sub 1 h₀ ((h₀.mul_pow 1).smul _), mellinMoment_const_mul, hm0, hm1]
    norm_num
  exact ⟨η₁, (isEnhancedOrder_iff 1 _).mpr ⟨hreg, hm⟩⟩

/-- Non-vacuity witness: there exist regulators `η`, `θ`, `κ` satisfying both `WuCond1 α η θ`
and `WuCond2 α η κ` for all $\alpha \ge -1$. -/
theorem exists_wuCond_solution :
    ∃ η θ κ : ℝ → ℝ, IsRegulator η ∧ IsRegulator θ ∧ IsRegulator κ ∧
      ∀ α : ℤ, -1 ≤ α → WuCond1 α η θ ∧ WuCond2 α η κ := by
  obtain ⟨η₁, hη₁⟩ := exists_isEnhancedOrder_one
  exact ⟨η₁, rescaledRegulator η₁ (Real.exp (-1 / 4)),
    rescaledRegulator η₁ (Real.exp (-5 / 12)), wuCond_rescaledSolution hη₁⟩

end RescaledSolution

end Papers.arxiv_2401_10981
