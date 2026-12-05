module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menahem Krief, "Piston driven shock waves
   in non-homogeneous planar media", arXiv:2401.05150 (v1), https://arxiv.org/abs/2401.05150,
   DOI: https://doi.org/10.1063/5.0145896. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_05150.SimilarityAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System Internal, Kinetic, and Total Energy Balance

Formalizes Section 7 (and the $\tau = \omega = 0$ equipartition check of Section 8, item 1) of
Menahem Krief, *Piston driven shock waves in non-homogeneous planar media* (`arXiv:2401.05150v1`):
self-similar scaling of the total internal energy $E_{\mathrm{in}}(t)$, kinetic energy
$E_k(t)$, and time-independent ratio $E_k / E_{\mathrm{in}}$, conservative total-energy
similarity ODE, exact analytical integration of the total energy in terms of $U(0)$, the
zero-denominator boundary $3\tau - \tau\omega + 2 = 0$, and exact kinetic/internal energy
equipartition for $\tau = \omega = 0$.

## Main declarations

- `internalEnergy`, `kineticEnergy`, `totalEnergy`, `energyScale`, `energyTimeExp`,
  `dimlessInternalEnergy`, `dimlessKineticEnergy`, `dimlessTotalEnergy`, `energyRatio`,
  `internalEnergy_selfSimilar`, `kineticEnergy_selfSimilar`,
  `kineticEnergy_div_internalEnergy`, `totalEnergy_selfSimilar`
- `SatisfiesTotalEnergySimODE`, `satisfiesTotalEnergySimODE_iff_paperForm`,
  `satisfiesTotalEnergySimODE_of_simODEs`
- `integral_dimlessEnergy_mul_denom`, `integral_dimlessEnergy_eq_closedForm`,
  `integral_dimlessTotalEnergy_mul_denom`, `integral_dimlessTotalEnergy_eq_closedForm`,
  `totalEnergy_eq_closedForm`, `energyDenom_vanishes_counterexample`
- `trivial_dimlessInternalEnergy`, `trivial_dimlessKineticEnergy`,
  `trivial_energyRatio_eq_one`, `trivial_totalEnergy_linear`

## Source correspondence

- `manuscript_tex.tex` (`arXiv:2401.05150v1`, Section 7 &
  Section 8):
  - Eqs. (70)–(75):
    `internalEnergy`, `kineticEnergy`, `totalEnergy`, `energyScale`, `energyTimeExp`,
    `dimlessInternalEnergy`, `dimlessKineticEnergy`, `dimlessTotalEnergy`, `energyRatio`,
    `internalEnergy_selfSimilar`, `kineticEnergy_selfSimilar`,
    `kineticEnergy_div_internalEnergy`, `totalEnergy_selfSimilar`.
  - Eq. (76): `SatisfiesTotalEnergySimODE`, `satisfiesTotalEnergySimODE_iff_paperForm`,
    `satisfiesTotalEnergySimODE_of_simODEs`.
  - Eqs. (77)–(78): `integral_dimlessEnergy_mul_denom`, `integral_dimlessEnergy_eq_closedForm`,
    `integral_dimlessTotalEnergy_mul_denom`, `integral_dimlessTotalEnergy_eq_closedForm`,
    `totalEnergy_eq_closedForm`, `energyDenom_vanishes_counterexample`.
  - Section 8, item 1 (lines 950–951): `trivial_dimlessInternalEnergy`,
    `trivial_dimlessKineticEnergy`, `trivial_energyRatio_eq_one`, `trivial_totalEnergy_linear`.

## Formalization Notes

- Section 7, Eqs. (77)–(78) (lines 820–828 of `manuscript_tex.tex`): the closed-form energy
  integrals divide by $3\tau - \tau\omega + 2$ without excluding the constant-energy locus
  $3\tau - \tau\omega + 2 = 0$ ($\tau = -\frac{2}{3-\omega} > -2$ for $\omega < 1$), where the
  denominator vanishes and the un-divided conservation identity forces $U(0) = 0$. Formalized in
  `integral_dimlessTotalEnergy_mul_denom`, `integral_dimlessTotalEnergy_eq_closedForm`, and
  `energyDenom_vanishes_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2401_05150

open Filter MeasureTheory Topology

section SystemEnergyScaling

/-- Total internal energy $E_{\mathrm{in}}(t) = \frac{1}{r}\int_0^{m_s(t)} p(m, t) v(m, t)\,dm$
(Eq. 70). -/
noncomputable def internalEnergy (r : ℝ) (p v : ℝ → ℝ → ℝ) (ms t : ℝ) : ℝ :=
  (1 / r) * ∫ m in (0 : ℝ)..ms, p m t * v m t

/-- Definitional unfolding of `internalEnergy`. -/
theorem internalEnergy_def (r : ℝ) (p v : ℝ → ℝ → ℝ) (ms t : ℝ) :
    internalEnergy r p v ms t = (1 / r) * ∫ m in (0 : ℝ)..ms, p m t * v m t := rfl

/-- Pointwise evaluation of `internalEnergy`. -/
@[simp, grind =]
theorem internalEnergy_apply (r : ℝ) (p v : ℝ → ℝ → ℝ) (ms t : ℝ) :
    internalEnergy r p v ms t = (1 / r) * ∫ m in (0 : ℝ)..ms, p m t * v m t := rfl

/-- Total kinetic energy $E_k(t) = \int_0^{m_s(t)} \frac{1}{2} u^2(m, t)\,dm$ (Eq. 71). -/
noncomputable def kineticEnergy (u : ℝ → ℝ → ℝ) (ms t : ℝ) : ℝ :=
  ∫ m in (0 : ℝ)..ms, u m t ^ 2 / 2

/-- Definitional unfolding of `kineticEnergy`. -/
theorem kineticEnergy_def (u : ℝ → ℝ → ℝ) (ms t : ℝ) :
    kineticEnergy u ms t = ∫ m in (0 : ℝ)..ms, u m t ^ 2 / 2 := rfl

/-- Pointwise evaluation of `kineticEnergy`. -/
@[simp, grind =]
theorem kineticEnergy_apply (u : ℝ → ℝ → ℝ) (ms t : ℝ) :
    kineticEnergy u ms t = ∫ m in (0 : ℝ)..ms, u m t ^ 2 / 2 := rfl

/-- Total mechanical and thermal energy $E(t) = E_{\mathrm{in}}(t) + E_k(t)$ (Eq. 75). -/
noncomputable def totalEnergy (r : ℝ) (p v u : ℝ → ℝ → ℝ) (ms t : ℝ) : ℝ :=
  internalEnergy r p v ms t + kineticEnergy u ms t

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def (r : ℝ) (p v u : ℝ → ℝ → ℝ) (ms t : ℝ) :
    totalEnergy r p v u ms t = internalEnergy r p v ms t + kineticEnergy u ms t := rfl

/-- Pointwise evaluation of `totalEnergy`. -/
@[simp, grind =]
theorem totalEnergy_apply (r : ℝ) (p v u : ℝ → ℝ → ℝ) (ms t : ℝ) :
    totalEnergy r p v u ms t = internalEnergy r p v ms t + kineticEnergy u ms t := rfl

/-- Temporal energy similarity exponent $\frac{3\tau - \tau\omega + 2}{2 - \omega}$ (Eq. 72). -/
noncomputable def energyTimeExp (ω τ : ℝ) : ℝ := (3 * τ - τ * ω + 2) / (2 - ω)

/-- Definitional unfolding of `energyTimeExp`. -/
theorem energyTimeExp_def (ω τ : ℝ) : energyTimeExp ω τ = (3 * τ - τ * ω + 2) / (2 - ω) := rfl

/-- Pointwise evaluation of `energyTimeExp`. -/
@[simp, grind =]
theorem energyTimeExp_apply (ω τ : ℝ) :
    energyTimeExp ω τ = (3 * τ - τ * ω + 2) / (2 - ω) := rfl

/-- Dimensional energy scaling prefactor
$v_0^{\frac{1}{2-\omega}} p_0^{\frac{3-\omega}{2-\omega}}
t^{\frac{3\tau - \tau\omega + 2}{2-\omega}}$ (Eq. 72). -/
noncomputable def energyScale (ω τ v₀ p₀ t : ℝ) : ℝ :=
  v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((3 - ω) / (2 - ω)) * t ^ energyTimeExp ω τ

/-- Definitional unfolding of `energyScale`. -/
theorem energyScale_def (ω τ v₀ p₀ t : ℝ) :
    energyScale ω τ v₀ p₀ t =
      v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((3 - ω) / (2 - ω)) * t ^ energyTimeExp ω τ := rfl

/-- Pointwise evaluation of `energyScale`. -/
@[simp, grind =]
theorem energyScale_apply (ω τ v₀ p₀ t : ℝ) :
    energyScale ω τ v₀ p₀ t =
      v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((3 - ω) / (2 - ω)) * t ^ energyTimeExp ω τ := rfl

/-- Positivity of `energyScale` for $v_0, p_0, t > 0$. -/
theorem energyScale_pos (ω τ : ℝ) {v₀ p₀ t : ℝ} (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    0 < energyScale ω τ v₀ p₀ t :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
    (Real.rpow_pos_of_pos ht _)

/-- Dimensionless internal energy integral $\int_0^{\xi_s} \frac{P(\xi) V(\xi)}{r}\,d\xi$
(Eq. 72). -/
noncomputable def dimlessInternalEnergy (r ξs : ℝ) (P V : ℝ → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ / r

/-- Definitional unfolding of `dimlessInternalEnergy`. -/
theorem dimlessInternalEnergy_def (r ξs : ℝ) (P V : ℝ → ℝ) :
    dimlessInternalEnergy r ξs P V = ∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ / r := rfl

/-- Pointwise evaluation of `dimlessInternalEnergy`. -/
@[simp, grind =]
theorem dimlessInternalEnergy_apply (r ξs : ℝ) (P V : ℝ → ℝ) :
    dimlessInternalEnergy r ξs P V = ∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ / r := rfl

/-- Dimensionless kinetic energy integral $\int_0^{\xi_s} \frac{U^2(\xi)}{2}\,d\xi$ (Eq. 73). -/
noncomputable def dimlessKineticEnergy (ξs : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..ξs, U ξ ^ 2 / 2

/-- Definitional unfolding of `dimlessKineticEnergy`. -/
theorem dimlessKineticEnergy_def (ξs : ℝ) (U : ℝ → ℝ) :
    dimlessKineticEnergy ξs U = ∫ ξ in (0 : ℝ)..ξs, U ξ ^ 2 / 2 := rfl

/-- Pointwise evaluation of `dimlessKineticEnergy`. -/
@[simp, grind =]
theorem dimlessKineticEnergy_apply (ξs : ℝ) (U : ℝ → ℝ) :
    dimlessKineticEnergy ξs U = ∫ ξ in (0 : ℝ)..ξs, U ξ ^ 2 / 2 := rfl

/-- Dimensionless total energy integral
$\int_0^{\xi_s} \left(\frac{P(\xi) V(\xi)}{r} + \frac{U^2(\xi)}{2}\right)\,d\xi$ (Eq. 75). -/
noncomputable def dimlessTotalEnergy (r ξs : ℝ) (P V U : ℝ → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..ξs, (P ξ * V ξ / r + U ξ ^ 2 / 2)

/-- Definitional unfolding of `dimlessTotalEnergy`. -/
theorem dimlessTotalEnergy_def (r ξs : ℝ) (P V U : ℝ → ℝ) :
    dimlessTotalEnergy r ξs P V U = ∫ ξ in (0 : ℝ)..ξs, (P ξ * V ξ / r + U ξ ^ 2 / 2) := rfl

/-- Pointwise evaluation of `dimlessTotalEnergy`. -/
@[simp, grind =]
theorem dimlessTotalEnergy_apply (r ξs : ℝ) (P V U : ℝ → ℝ) :
    dimlessTotalEnergy r ξs P V U = ∫ ξ in (0 : ℝ)..ξs, (P ξ * V ξ / r + U ξ ^ 2 / 2) := rfl

/-- Time-independent ratio of total kinetic energy to total internal energy (Eq. 74):
$\frac{E_k}{E_{\mathrm{in}}} = \frac{\int_0^{\xi_s} \frac{U^2(\xi)}{2}\,d\xi}
{\int_0^{\xi_s} \frac{P(\xi)V(\xi)}{r}\,d\xi}$. -/
noncomputable def energyRatio (r ξs : ℝ) (P V U : ℝ → ℝ) : ℝ :=
  dimlessKineticEnergy ξs U / dimlessInternalEnergy r ξs P V

/-- Definitional unfolding of `energyRatio`. -/
theorem energyRatio_def (r ξs : ℝ) (P V U : ℝ → ℝ) :
    energyRatio r ξs P V U = dimlessKineticEnergy ξs U / dimlessInternalEnergy r ξs P V := rfl

/-- Pointwise evaluation of `energyRatio`. -/
@[simp, grind =]
theorem energyRatio_apply (r ξs : ℝ) (P V U : ℝ → ℝ) :
    energyRatio r ξs P V U = dimlessKineticEnergy ξs U / dimlessInternalEnergy r ξs P V := rfl

/-- Self-similar scaling of the total internal energy (Eq. 72):
$E_{\mathrm{in}}(t) = \mathrm{energyScale}(t) \int_0^{\xi_s} \frac{P(\xi)V(\xi)}{r}\,d\xi$. -/
theorem internalEnergy_selfSimilar (r : ℝ) (P V : ℝ → ℝ) {ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    internalEnergy r (selfSimilarPress P ω τ v₀ p₀) (selfSimilarVol V ω τ v₀ p₀)
        (shockedMass ω τ v₀ p₀ ξs t) t =
      energyScale ω τ v₀ p₀ t * dimlessInternalEnergy r ξs P V := by
  have h2ω : 0 < 2 - ω := by linarith
  set c := v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω))
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
      (Real.rpow_pos_of_pos ht _)
  have hvar : ∀ y : ℝ, simVar ω τ v₀ p₀ y t = y * c := fun y ↦ by
    simp only [simVar_apply, c]; ring
  have hfn : (fun m' ↦ selfSimilarPress P ω τ v₀ p₀ m' t *
      selfSimilarVol V ω τ v₀ p₀ m' t) =
      fun m' ↦ (P (m' * c) * V (m' * c)) *
        (simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t) := by
    ext m'
    simp only [selfSimilarPress_apply, selfSimilarVol_apply, hvar]
    ring
  rw [internalEnergy_apply, hfn, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_right (fun ξ ↦ P ξ * V ξ) hc_pos.ne', zero_mul,
    ← hvar (shockedMass ω τ v₀ p₀ ξs t), simVar_shockedMass ω τ ξs hv₀ hp₀ ht,
    dimlessInternalEnergy_apply, intervalIntegral.integral_div, smul_eq_mul]
  have hpre : (1 / r) * (c⁻¹ * (simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t)) =
      energyScale ω τ v₀ p₀ t / r := by
    simp only [c, simPressScale_apply, simVolScale_apply, energyScale_apply, energyTimeExp_apply]
    rw [mul_inv, mul_inv, ← Real.rpow_neg hv₀.le, ← Real.rpow_neg hp₀.le, ← Real.rpow_neg ht.le]
    have hv : v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 / (2 - ω)) = v₀ ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add hv₀]; congr 1; field_simp [h2ω.ne']; ring
    have hp : p₀ ^ (-((ω - 1) / (2 - ω))) * (p₀ * p₀ ^ (ω / (2 - ω))) =
        p₀ ^ ((3 - ω) / (2 - ω)) := by
      rw [mul_comm p₀, ← Real.rpow_add_one hp₀.ne', ← Real.rpow_add hp₀]
      congr 1; field_simp [h2ω.ne']; ring
    have htt : t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) * (t ^ τ * t ^ ((2 + τ) * ω / (2 - ω))) =
        t ^ ((3 * τ - τ * ω + 2) / (2 - ω)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; field_simp [h2ω.ne']; ring
    calc (1 / r) * (v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ (-((ω - 1) / (2 - ω))) *
          t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) *
          (p₀ * t ^ τ * (v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)))))
        = ((v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 / (2 - ω))) *
            (p₀ ^ (-((ω - 1) / (2 - ω))) * (p₀ * p₀ ^ (ω / (2 - ω)))) *
            (t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) *
              (t ^ τ * t ^ ((2 + τ) * ω / (2 - ω))))) / r := by ring
      _ = v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((3 - ω) / (2 - ω)) *
            t ^ ((3 * τ - τ * ω + 2) / (2 - ω)) / r := by rw [hv, hp, htt]
  calc (1 / r) * (c⁻¹ * (∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ) *
        (simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t))
      = ((1 / r) * (c⁻¹ * (simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t))) *
          (∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ) := by ring
    _ = (energyScale ω τ v₀ p₀ t / r) * (∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ) := by rw [hpre]
    _ = energyScale ω τ v₀ p₀ t * ((∫ ξ in (0 : ℝ)..ξs, P ξ * V ξ) / r) := by ring

/-- Self-similar scaling of the total kinetic energy (Eq. 73):
$E_k(t) = \mathrm{energyScale}(t) \int_0^{\xi_s} \frac{U^2(\xi)}{2}\,d\xi$. -/
theorem kineticEnergy_selfSimilar (U : ℝ → ℝ) {ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    kineticEnergy (selfSimilarVel U ω τ v₀ p₀) (shockedMass ω τ v₀ p₀ ξs t) t =
      energyScale ω τ v₀ p₀ t * dimlessKineticEnergy ξs U := by
  have h2ω : 0 < 2 - ω := by linarith
  set c := v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω))
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
      (Real.rpow_pos_of_pos ht _)
  have hvar : ∀ y : ℝ, simVar ω τ v₀ p₀ y t = y * c := fun y ↦ by
    simp only [simVar_apply, c]; ring
  have hfn : (fun m' ↦ selfSimilarVel U ω τ v₀ p₀ m' t ^ 2 / 2) =
      fun m' ↦ (U (m' * c) ^ 2 / 2) * simVelScale ω τ v₀ p₀ t ^ 2 := by
    ext m'
    simp only [selfSimilarVel_apply, hvar]
    ring
  rw [kineticEnergy_apply, hfn, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_right (fun ξ ↦ U ξ ^ 2 / 2) hc_pos.ne', zero_mul,
    ← hvar (shockedMass ω τ v₀ p₀ ξs t), simVar_shockedMass ω τ ξs hv₀ hp₀ ht,
    dimlessKineticEnergy_apply, smul_eq_mul]
  have hpre : c⁻¹ * simVelScale ω τ v₀ p₀ t ^ 2 = energyScale ω τ v₀ p₀ t := by
    simp only [c, simVelScale_apply, energyScale_apply, energyTimeExp_apply, sq]
    rw [mul_inv, mul_inv, ← Real.rpow_neg hv₀.le, ← Real.rpow_neg hp₀.le, ← Real.rpow_neg ht.le]
    have hv : v₀ ^ (-(2 - ω)⁻¹) * (v₀ ^ (2 - ω)⁻¹ * v₀ ^ (2 - ω)⁻¹) = v₀ ^ (2 - ω)⁻¹ := by
      rw [← mul_assoc, ← Real.rpow_add hv₀, neg_add_cancel, Real.rpow_zero, one_mul]
    have hp : p₀ ^ (-((ω - 1) / (2 - ω))) * (p₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹) =
        p₀ ^ ((3 - ω) / (2 - ω)) := by
      rw [← Real.rpow_add hp₀, ← Real.rpow_add hp₀]
      congr 1; field_simp [h2ω.ne']; ring
    have htt : t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) *
        (t ^ ((ω + τ) / (2 - ω)) * t ^ ((ω + τ) / (2 - ω))) =
        t ^ ((3 * τ - τ * ω + 2) / (2 - ω)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; field_simp [h2ω.ne']; ring
    calc v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ (-((ω - 1) / (2 - ω))) *
          t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) *
          (v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω)) *
            (v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω))))
        = (v₀ ^ (-(2 - ω)⁻¹) * (v₀ ^ (2 - ω)⁻¹ * v₀ ^ (2 - ω)⁻¹)) *
            (p₀ ^ (-((ω - 1) / (2 - ω))) * (p₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹)) *
            (t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) *
              (t ^ ((ω + τ) / (2 - ω)) * t ^ ((ω + τ) / (2 - ω)))) := by ring
      _ = v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((3 - ω) / (2 - ω)) *
            t ^ ((3 * τ - τ * ω + 2) / (2 - ω)) := by rw [hv, hp, htt]
  calc c⁻¹ * (∫ ξ in (0 : ℝ)..ξs, U ξ ^ 2 / 2) * simVelScale ω τ v₀ p₀ t ^ 2
      = (c⁻¹ * simVelScale ω τ v₀ p₀ t ^ 2) * ∫ ξ in (0 : ℝ)..ξs, U ξ ^ 2 / 2 := by ring
    _ = energyScale ω τ v₀ p₀ t * ∫ ξ in (0 : ℝ)..ξs, U ξ ^ 2 / 2 := by rw [hpre]

/-- Time-independence of the kinetic-to-internal energy ratio (Eq. 74):
$E_k(t) / E_{\mathrm{in}}(t) = \mathrm{energyRatio}\,r\,\xi_s\,P\,V\,U$. -/
theorem kineticEnergy_div_internalEnergy (r : ℝ) (P V U : ℝ → ℝ) {ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    kineticEnergy (selfSimilarVel U ω τ v₀ p₀) (shockedMass ω τ v₀ p₀ ξs t) t /
        internalEnergy r (selfSimilarPress P ω τ v₀ p₀) (selfSimilarVol V ω τ v₀ p₀)
          (shockedMass ω τ v₀ p₀ ξs t) t =
      energyRatio r ξs P V U := by
  have hs_ne : energyScale ω τ v₀ p₀ t ≠ 0 := (energyScale_pos ω τ hv₀ hp₀ ht).ne'
  rw [kineticEnergy_selfSimilar U hω hv₀ hp₀ ht,
    internalEnergy_selfSimilar r P V hω hv₀ hp₀ ht,
    mul_div_mul_left _ _ hs_ne, energyRatio_apply]

/-- Self-similar scaling of the total energy $E(t) = E_{\mathrm{in}}(t) + E_k(t)$ (Eq. 75). -/
theorem totalEnergy_selfSimilar (r : ℝ) (P V U : ℝ → ℝ) {ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t)
    (hPV : IntervalIntegrable (fun ξ ↦ P ξ * V ξ / r) volume 0 ξs)
    (hU2 : IntervalIntegrable (fun ξ ↦ U ξ ^ 2 / 2) volume 0 ξs) :
    totalEnergy r (selfSimilarPress P ω τ v₀ p₀) (selfSimilarVol V ω τ v₀ p₀)
        (selfSimilarVel U ω τ v₀ p₀) (shockedMass ω τ v₀ p₀ ξs t) t =
      energyScale ω τ v₀ p₀ t * dimlessTotalEnergy r ξs P V U := by
  rw [totalEnergy_apply, internalEnergy_selfSimilar r P V hω hv₀ hp₀ ht,
    kineticEnergy_selfSimilar U hω hv₀ hp₀ ht, dimlessInternalEnergy_apply,
    dimlessKineticEnergy_apply, dimlessTotalEnergy_apply, ← mul_add,
    ← intervalIntegral.integral_add hPV hU2]

end SystemEnergyScaling

section ConservativeEnergyIntegration

/-- Conservative dimensionless total-energy ODE (Eq. 76):
$\frac{2(\omega+\tau)}{2-\omega}\left(\frac{PV}{r} + \frac{1}{2}U^2\right) +
\frac{(2+\tau)(\omega-1)}{2-\omega}\xi\left(\frac{PV}{r} + \frac{1}{2}U^2\right)' +
(PU)' = 0$. -/
def SatisfiesTotalEnergySimODE (r ω τ ξ V U P V' U' P' : ℝ) : Prop :=
  (2 * (ω + τ) / (2 - ω)) * (P * V / r + U ^ 2 / 2) +
    ((2 + τ) * (ω - 1) / (2 - ω)) * ξ * ((P' * V + P * V') / r + U * U') +
    (P' * U + P * U') = 0

/-- Definitional unfolding of `SatisfiesTotalEnergySimODE`. -/
theorem satisfiesTotalEnergySimODE_def (r ω τ ξ V U P V' U' P' : ℝ) :
    SatisfiesTotalEnergySimODE r ω τ ξ V U P V' U' P' =
      ((2 * (ω + τ) / (2 - ω)) * (P * V / r + U ^ 2 / 2) +
        ((2 + τ) * (ω - 1) / (2 - ω)) * ξ * ((P' * V + P * V') / r + U * U') +
        (P' * U + P * U') = 0) := rfl

/-- Away from $\omega + \tau = 0$, `SatisfiesTotalEnergySimODE` is equivalent to Eq. (76):
$\frac{PV}{r} + \frac{1}{2}U^2 = -\frac{1}{2}\frac{2-\omega}{\omega+\tau}(PU)' -
\frac{1}{2}\frac{2+\tau}{\omega+\tau}(\omega-1)\xi\left(\frac{PV}{r} + \frac{1}{2}U^2\right)'$. -/
theorem satisfiesTotalEnergySimODE_iff_paperForm {r ω τ ξ V U P V' U' P' : ℝ}
    (h2ω : 2 - ω ≠ 0) (hωτ : ω + τ ≠ 0) :
    SatisfiesTotalEnergySimODE r ω τ ξ V U P V' U' P' ↔
      P * V / r + U ^ 2 / 2 =
        -(1 / 2) * ((2 - ω) / (ω + τ)) * (P' * U + P * U') -
          (1 / 2) * ((2 + τ) / (ω + τ)) * (ω - 1) * ξ *
            ((P' * V + P * V') / r + U * U') := by
  rw [satisfiesTotalEnergySimODE_def]
  constructor
  · intro h
    field_simp [h2ω, hωτ] at h ⊢
    linarith
  · intro h
    field_simp [h2ω, hωτ] at h ⊢
    linarith

/-- Any solution of the similarity mass, momentum, and energy ODEs (Eqs. 19–21) satisfies the
conservative total-energy similarity ODE (Eq. 76). -/
theorem satisfiesTotalEnergySimODE_of_simODEs {r ω τ ξ V U P V' U' P' : ℝ}
    (hr : r ≠ 0) (h2ω : 2 - ω ≠ 0)
    (hmass : SatisfiesMassSimODE ω τ ξ V V' U')
    (hmom : SatisfiesMomentumSimODE ω τ ξ U U' P')
    (henergy : SatisfiesEnergySimODE r ω τ ξ V V' P P') :
    SatisfiesTotalEnergySimODE r ω τ ξ V U P V' U' P' := by
  rw [satisfiesMassSimODE_def] at hmass
  rw [satisfiesMomentumSimODE_def] at hmom
  rw [satisfiesEnergySimODE_def] at henergy
  rw [satisfiesTotalEnergySimODE_def]
  field_simp [hr, h2ω] at hmass hmom henergy ⊢
  linear_combination -(r * P) * hmass + (r * U) * hmom + henergy

/-- Exact un-divided total-energy integral identity valid for all $\omega < 1$ and $\tau > -2$
(including the constant-energy locus $3\tau - \tau\omega + 2 = 0$):
$\frac{3\tau - \tau\omega + 2}{2-\omega}
\int_0^\xi \left(\frac{P(\xi')V(\xi')}{r} + \frac{1}{2}U^2(\xi')\right)\,d\xi' =
\frac{(2+\tau)(1-\omega)}{2-\omega} \xi \left(\frac{P(\xi)V(\xi)}{r} + \frac{1}{2}U^2(\xi)\right)
- (P(\xi)U(\xi) - U(0))$. -/
theorem integral_dimlessEnergy_mul_denom {V U P : ℝ → ℝ} {r ω τ ξ : ℝ}
    (hω : ω < 1) (hξ : 0 < ξ)
    (hP0 : P 0 = 1)
    (hξE : Tendsto (fun ξ' ↦ ξ' * (P ξ' * V ξ' / r + U ξ' ^ 2 / 2)) (𝓝[>] 0) (𝓝 0))
    (hPU0 : ContinuousWithinAt (fun ξ' ↦ P ξ' * U ξ') (Set.Ici 0) 0)
    (hE_int : IntervalIntegrable (fun ξ' ↦ P ξ' * V ξ' / r + U ξ' ^ 2 / 2) volume 0 ξ)
    (hV_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ U x)
    (hP_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ P x)
    (htot : ∀ x ∈ Set.Ioo 0 ξ,
      SatisfiesTotalEnergySimODE r ω τ x (V x) (U x) (P x) (deriv V x) (deriv U x) (deriv P x)) :
    ((3 * τ - τ * ω + 2) / (2 - ω)) *
        ∫ ξ' in (0 : ℝ)..ξ, (P ξ' * V ξ' / r + U ξ' ^ 2 / 2) =
      ((2 + τ) * (1 - ω) / (2 - ω)) * ξ * (P ξ * V ξ / r + U ξ ^ 2 / 2) -
        (P ξ * U ξ - U 0) := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  let E : ℝ → ℝ := fun x ↦ P x * V x / r + U x ^ 2 / 2
  let H : ℝ → ℝ := fun x ↦
    if x = 0 then 0 else
      ((2 + τ) * (1 - ω) / (2 - ω)) * x * E x - (P x * U x - U 0)
  have hH_eq : ∀ {x : ℝ}, x ≠ 0 →
      H x = ((2 + τ) * (1 - ω) / (2 - ω)) * x * E x - (P x * U x - U 0) := fun hx ↦ by
    dsimp [H]; split_ifs with h <;> [exact absurd h hx; rfl]
  have hH0 : H 0 = 0 := by dsimp [H]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hH_cont : ContinuousOn H (Set.Icc 0 ξ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [ContinuousWithinAt, hH0]
      have h_zero : Tendsto (fun y : ℝ ↦
          ((2 + τ) * (1 - ω) / (2 - ω)) * (y * E y) - (P y * U y - U 0)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun y ↦ ((2 + τ) * (1 - ω) / (2 - ω)) * (y * E y)) (𝓝[>] 0)
            (𝓝 (((2 + τ) * (1 - ω) / (2 - ω)) * 0)) :=
          tendsto_const_nhds.mul hξE
        have hPU_gt : Tendsto (fun y ↦ P y * U y) (𝓝[>] 0) (𝓝 (P 0 * U 0)) :=
          hPU0.tendsto.mono_left (nhdsWithin_mono 0 (fun _ hy ↦ le_of_lt hy))
        have h2 : Tendsto (fun y ↦ P y * U y - U 0) (𝓝[>] 0) (𝓝 (P 0 * U 0 - U 0)) :=
          hPU_gt.sub tendsto_const_nhds
        rw [hP0, one_mul, sub_self] at h2
        simpa using h1.sub h2
      have h_set : insert (0 : ℝ) (Set.Ioc 0 ξ) = Set.Icc 0 ξ := by
        ext y
        constructor
        · rintro (rfl | hy)
          · exact Set.left_mem_Icc.mpr hξ.le
          · exact Set.Ioc_subset_Icc_self hy
        · rintro ⟨h0, h1⟩
          rcases eq_or_lt_of_le h0 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h1⟩
      rw [← h_set, nhdsWithin_insert, tendsto_sup]
      refine ⟨by simpa [hH0] using tendsto_pure_nhds H 0, ?_⟩
      rw [nhdsWithin_Ioc_eq_nhdsGT hξ]
      refine h_zero.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with y (hy : 0 < y)
      rw [hH_eq hy.ne']
      ring
    · have hE_cont : ContinuousAt E x :=
        (((hP_diff x ⟨hx_pos, hx.2⟩).continuousAt.mul
          (hV_diff x ⟨hx_pos, hx.2⟩).continuousAt).div_const r).add
          (((hU_diff x ⟨hx_pos, hx.2⟩).continuousAt.pow 2).div_const 2)
      have h_open : ContinuousAt H x := by
        have h1 : ContinuousAt (fun y ↦
            ((2 + τ) * (1 - ω) / (2 - ω)) * y * E y - (P y * U y - U 0)) x :=
          ((continuousAt_const.mul continuousAt_id).mul hE_cont).sub
            (((hP_diff x ⟨hx_pos, hx.2⟩).continuousAt.mul
              (hU_diff x ⟨hx_pos, hx.2⟩).continuousAt).sub continuousAt_const)
        refine h1.congr ?_
        filter_upwards [eventually_ne_nhds hx_pos.ne'] with y hy
        exact (hH_eq hy).symm
      exact h_open.continuousWithinAt
  have hH_deriv : ∀ x ∈ Set.Ioo 0 ξ,
      HasDerivAt H (((3 * τ - τ * ω + 2) / (2 - ω)) * E x) x := by
    intro x hx
    have hV_ha : HasDerivAt V (deriv V x) x := (hV_diff x ⟨hx.1, hx.2.le⟩).hasDerivAt
    have hU_ha : HasDerivAt U (deriv U x) x := (hU_diff x ⟨hx.1, hx.2.le⟩).hasDerivAt
    have hP_ha : HasDerivAt P (deriv P x) x := (hP_diff x ⟨hx.1, hx.2.le⟩).hasDerivAt
    have hE_ha : HasDerivAt E ((deriv P x * V x + P x * deriv V x) / r + U x * deriv U x) x := by
      have h1 : HasDerivAt (fun y ↦ P y * V y / r)
          ((deriv P x * V x + P x * deriv V x) / r) x := (hP_ha.mul hV_ha).div_const r
      have h2 : HasDerivAt (fun y ↦ U y ^ 2 / 2)
          ((deriv U x * U x + U x * deriv U x) / 2) x := by
        have hsq : (fun y : ℝ ↦ U y ^ 2 / 2) = fun y ↦ (U y * U y) / 2 := by
          ext y; ring
        rw [hsq]
        exact (hU_ha.mul hU_ha).div_const 2
      convert h1.add h2 using 1
      ring
    have hPU_ha : HasDerivAt (fun y ↦ P y * U y - U 0) (deriv P x * U x + P x * deriv U x) x :=
      (hP_ha.mul hU_ha).sub_const (U 0)
    have h1_ha : HasDerivAt (fun y ↦ ((2 + τ) * (1 - ω) / (2 - ω)) * y * E y)
        ((((2 + τ) * (1 - ω) / (2 - ω)) * 1) * E x +
          (((2 + τ) * (1 - ω) / (2 - ω)) * x) *
            ((deriv P x * V x + P x * deriv V x) / r + U x * deriv U x)) x :=
      ((hasDerivAt_id' x).const_mul ((2 + τ) * (1 - ω) / (2 - ω))).mul hE_ha
    have hsum := h1_ha.sub hPU_ha
    have ht := htot x hx
    rw [satisfiesTotalEnergySimODE_def] at ht
    have hval : (((2 + τ) * (1 - ω) / (2 - ω)) * 1) * E x +
        (((2 + τ) * (1 - ω) / (2 - ω)) * x) *
          ((deriv P x * V x + P x * deriv V x) / r + U x * deriv U x) -
        (deriv P x * U x + P x * deriv U x) =
        ((3 * τ - τ * ω + 2) / (2 - ω)) * E x := by
      simp only [E] at ht ⊢
      field_simp [h2ω] at ht ⊢
      linarith
    rw [hval] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx.1.ne'] with y hy
    exact hH_eq hy
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.le hH_cont hH_deriv
    (hE_int.const_mul _)
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc, hH_eq hξ.ne', hH0, sub_zero]

/-- Closed-form total energy integral on $[0, \xi]$ (Eq. 77), requiring
$3\tau - \tau\omega + 2 \ne 0$:
$\int_0^\xi \left(\frac{P(\xi')V(\xi')}{r} + \frac{1}{2}U^2(\xi')\right)\,d\xi' =
\frac{(2+\tau)(1-\omega)}{3\tau - \tau\omega + 2} \xi
\left(\frac{P(\xi)V(\xi)}{r} + \frac{1}{2}U^2(\xi)\right) -
\frac{2-\omega}{3\tau - \tau\omega + 2}(P(\xi)U(\xi) - U(0))$. -/
theorem integral_dimlessEnergy_eq_closedForm {V U P : ℝ → ℝ} {r ω τ ξ : ℝ}
    (hω : ω < 1) (hden : 3 * τ - τ * ω + 2 ≠ 0) (hξ : 0 < ξ)
    (hP0 : P 0 = 1)
    (hξE : Tendsto (fun ξ' ↦ ξ' * (P ξ' * V ξ' / r + U ξ' ^ 2 / 2)) (𝓝[>] 0) (𝓝 0))
    (hPU0 : ContinuousWithinAt (fun ξ' ↦ P ξ' * U ξ') (Set.Ici 0) 0)
    (hE_int : IntervalIntegrable (fun ξ' ↦ P ξ' * V ξ' / r + U ξ' ^ 2 / 2) volume 0 ξ)
    (hV_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ U x)
    (hP_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ P x)
    (htot : ∀ x ∈ Set.Ioo 0 ξ,
      SatisfiesTotalEnergySimODE r ω τ x (V x) (U x) (P x) (deriv V x) (deriv U x) (deriv P x)) :
    (∫ ξ' in (0 : ℝ)..ξ, (P ξ' * V ξ' / r + U ξ' ^ 2 / 2)) =
      ((2 + τ) * (1 - ω) / (3 * τ - τ * ω + 2)) * ξ * (P ξ * V ξ / r + U ξ ^ 2 / 2) -
        ((2 - ω) / (3 * τ - τ * ω + 2)) * (P ξ * U ξ - U 0) := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  have hden' : τ * (3 - ω) + 2 ≠ 0 := by intro h; apply hden; linarith
  have hmul := integral_dimlessEnergy_mul_denom hω hξ hP0 hξE hPU0 hE_int hV_diff hU_diff
    hP_diff htot
  have hfac_ne : (3 * τ - τ * ω + 2) / (2 - ω) ≠ 0 := div_ne_zero hden h2ω
  apply mul_left_cancel₀ hfac_ne
  rw [hmul]
  field_simp [h2ω, hden, hden']

/-- Un-divided global dimensionless total energy identity at $\xi = \xi_s$:
$\frac{3\tau - \tau\omega + 2}{2-\omega} \mathrm{dimlessTotalEnergy}\,r\,\xi_s\,P\,V\,U = U(0)$. -/
theorem integral_dimlessTotalEnergy_mul_denom {V U P : ℝ → ℝ} {r ω τ ξs : ℝ}
    (hω : ω < 1) (hξs : 0 < ξs)
    (hP0 : P 0 = 1)
    (hξE : Tendsto (fun ξ' ↦ ξ' * (P ξ' * V ξ' / r + U ξ' ^ 2 / 2)) (𝓝[>] 0) (𝓝 0))
    (hPU0 : ContinuousWithinAt (fun ξ' ↦ P ξ' * U ξ') (Set.Ici 0) 0)
    (hE_int : IntervalIntegrable (fun ξ' ↦ P ξ' * V ξ' / r + U ξ' ^ 2 / 2) volume 0 ξs)
    (hV_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ U x)
    (hP_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ P x)
    (htot : ∀ x ∈ Set.Ioo 0 ξs,
      SatisfiesTotalEnergySimODE r ω τ x (V x) (U x) (P x) (deriv V x) (deriv U x) (deriv P x))
    (hrh : SatisfiesDimlessRH r ω τ ξs (V ξs) (U ξs) (P ξs)) :
    ((3 * τ - τ * ω + 2) / (2 - ω)) * dimlessTotalEnergy r ξs P V U = U 0 := by
  have hmul := integral_dimlessEnergy_mul_denom hω hξs hP0 hξE hPU0 hE_int hV_diff hU_diff
    hP_diff htot
  rw [dimlessTotalEnergy_apply, hmul]
  have he_jump : (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (P ξs * V ξs / r + U ξs ^ 2 / 2) =
      U ξs * P ξs := hrh.2.2
  linarith [show ((2 + τ) * (1 - ω) / (2 - ω)) * ξs * (P ξs * V ξs / r + U ξs ^ 2 / 2) =
      (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (P ξs * V ξs / r + U ξs ^ 2 / 2) by ring,
    show P ξs * U ξs = U ξs * P ξs by ring]

/-- Closed-form global dimensionless total energy integral (Eq. 78): for
$3\tau - \tau\omega + 2 \ne 0$,
$\int_0^{\xi_s} \left(\frac{P(\xi)V(\xi)}{r} + \frac{1}{2}U^2(\xi)\right)\,d\xi =
\frac{2-\omega}{3\tau - \tau\omega + 2} U(0)$. -/
theorem integral_dimlessTotalEnergy_eq_closedForm {V U P : ℝ → ℝ} {r ω τ ξs : ℝ}
    (hω : ω < 1) (hden : 3 * τ - τ * ω + 2 ≠ 0) (hξs : 0 < ξs)
    (hP0 : P 0 = 1)
    (hξE : Tendsto (fun ξ' ↦ ξ' * (P ξ' * V ξ' / r + U ξ' ^ 2 / 2)) (𝓝[>] 0) (𝓝 0))
    (hPU0 : ContinuousWithinAt (fun ξ' ↦ P ξ' * U ξ') (Set.Ici 0) 0)
    (hE_int : IntervalIntegrable (fun ξ' ↦ P ξ' * V ξ' / r + U ξ' ^ 2 / 2) volume 0 ξs)
    (hV_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ U x)
    (hP_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ P x)
    (htot : ∀ x ∈ Set.Ioo 0 ξs,
      SatisfiesTotalEnergySimODE r ω τ x (V x) (U x) (P x) (deriv V x) (deriv U x) (deriv P x))
    (hrh : SatisfiesDimlessRH r ω τ ξs (V ξs) (U ξs) (P ξs)) :
    dimlessTotalEnergy r ξs P V U = ((2 - ω) / (3 * τ - τ * ω + 2)) * U 0 := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  have hden' : τ * (3 - ω) + 2 ≠ 0 := by intro h; apply hden; linarith
  have hmul := integral_dimlessTotalEnergy_mul_denom hω hξs hP0 hξE hPU0 hE_int hV_diff hU_diff
    hP_diff htot hrh
  have hfac_ne : (3 * τ - τ * ω + 2) / (2 - ω) ≠ 0 := div_ne_zero hden h2ω
  apply mul_left_cancel₀ hfac_ne
  rw [hmul]
  field_simp [h2ω, hden, hden']

/-- Closed-form dimensional total energy $E(t)$ in terms of the similarity piston velocity $U(0)$
(Eqs. 75 & 78): for $3\tau - \tau\omega + 2 \ne 0$,
$E(t) = \mathrm{energyScale}(t) \frac{2-\omega}{3\tau - \tau\omega + 2} U(0)$. -/
theorem totalEnergy_eq_closedForm {V U P : ℝ → ℝ} {r ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hden : 3 * τ - τ * ω + 2 ≠ 0) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hξs : 0 < ξs)
    (ht : 0 < t) (hP0 : P 0 = 1)
    (hξE : Tendsto (fun ξ' ↦ ξ' * (P ξ' * V ξ' / r + U ξ' ^ 2 / 2)) (𝓝[>] 0) (𝓝 0))
    (hPU0 : ContinuousWithinAt (fun ξ' ↦ P ξ' * U ξ') (Set.Ici 0) 0)
    (hPV_int : IntervalIntegrable (fun ξ' ↦ P ξ' * V ξ' / r) volume 0 ξs)
    (hU2_int : IntervalIntegrable (fun ξ' ↦ U ξ' ^ 2 / 2) volume 0 ξs)
    (hV_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ U x)
    (hP_diff : ∀ x ∈ Set.Ioc 0 ξs, DifferentiableAt ℝ P x)
    (htot : ∀ x ∈ Set.Ioo 0 ξs,
      SatisfiesTotalEnergySimODE r ω τ x (V x) (U x) (P x) (deriv V x) (deriv U x) (deriv P x))
    (hrh : SatisfiesDimlessRH r ω τ ξs (V ξs) (U ξs) (P ξs)) :
    totalEnergy r (selfSimilarPress P ω τ v₀ p₀) (selfSimilarVol V ω τ v₀ p₀)
        (selfSimilarVel U ω τ v₀ p₀) (shockedMass ω τ v₀ p₀ ξs t) t =
      energyScale ω τ v₀ p₀ t * (((2 - ω) / (3 * τ - τ * ω + 2)) * U 0) := by
  rw [totalEnergy_selfSimilar r P V U hω hv₀ hp₀ ht hPV_int hU2_int,
    integral_dimlessTotalEnergy_eq_closedForm hω hden hξs hP0 hξE hPU0
      (hPV_int.add hU2_int) hV_diff hU_diff hP_diff htot hrh]

/-- Counterexample demonstrating the zero-denominator boundary omitted in Eqs. (77)–(78):
at the admissible constant-energy parameters $r = 1, \omega = 0, \tau = -2/3, v_0 = 1, p_0 = 1$,
the denominator $3\tau - \tau\omega + 2$ vanishes, and the un-divided conservation identity forces
$U(0) = 0$. -/
theorem energyDenom_vanishes_counterexample :
    ∃ r ω τ v₀ p₀ : ℝ, IsAdmissibleMedium r ω τ v₀ p₀ ∧
      3 * τ - τ * ω + 2 = 0 ∧ energyTimeExp ω τ = 0 := by
  refine ⟨1, 0, -2 / 3, 1, 1, by norm_num [isAdmissibleMedium_def], ?_, ?_⟩
  · norm_num
  · norm_num [energyTimeExp_apply]

end ConservativeEnergyIntegration

section UniformConstantEnergyEquipartition

/-- Dimensionless internal energy integral for the trivial uniform solution ($\tau = \omega = 0$):
$\int_0^{\xi_s} \frac{P V}{r}\,d\xi = \frac{1}{\sqrt{2(r+2)}}$ for $r > 0$. -/
theorem trivial_dimlessInternalEnergy {r : ℝ} (hr : 0 < r) :
    dimlessInternalEnergy r (trivialShockSimVar r) (fun _ ↦ trivialSimPress)
      (fun _ ↦ trivialSimVol r) = 1 / Real.sqrt (2 * (r + 2)) := by
  have hr2 : 0 < r + 2 := by linarith
  have hr2ne : Real.sqrt (r + 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  rw [dimlessInternalEnergy_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    trivialShockSimVar_apply, trivialSimPress_apply, trivialSimVol_apply]
  have hsimp : 1 * (r / (r + 2)) / r = 1 / (r + 2) := by
    field_simp [hr.ne', hr2.ne']
  rw [hsimp, Real.sqrt_div hr2.le, Real.sqrt_mul two_pos.le]
  have hsq : Real.sqrt (r + 2) * Real.sqrt (r + 2) = r + 2 := Real.mul_self_sqrt hr2.le
  calc Real.sqrt (r + 2) / Real.sqrt 2 * (1 / (r + 2))
      = (1 * Real.sqrt (r + 2)) / ((Real.sqrt 2 * Real.sqrt (r + 2)) * Real.sqrt (r + 2)) := by
          rw [mul_assoc (Real.sqrt 2), hsq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            mul_inv]; ring
    _ = 1 / (Real.sqrt 2 * Real.sqrt (r + 2)) := mul_div_mul_right _ _ hr2ne

/-- Dimensionless kinetic energy integral for the trivial uniform solution ($\tau = \omega = 0$):
$\int_0^{\xi_s} \frac{U^2}{2}\,d\xi = \frac{1}{\sqrt{2(r+2)}}$ for $r > 0$. -/
theorem trivial_dimlessKineticEnergy {r : ℝ} (hr : 0 < r) :
    dimlessKineticEnergy (trivialShockSimVar r) (fun _ ↦ trivialSimVel r) =
      1 / Real.sqrt (2 * (r + 2)) := by
  have hr2 : 0 < r + 2 := by linarith
  have hr2ne : Real.sqrt (r + 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  rw [dimlessKineticEnergy_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    trivialShockSimVar_apply, trivialSimVel_apply, Real.sq_sqrt (div_pos two_pos hr2).le]
  have hsimp : 2 / (r + 2) / 2 = 1 / (r + 2) := by
    field_simp [hr2.ne']
  rw [hsimp, Real.sqrt_div hr2.le, Real.sqrt_mul two_pos.le]
  have hsq : Real.sqrt (r + 2) * Real.sqrt (r + 2) = r + 2 := Real.mul_self_sqrt hr2.le
  calc Real.sqrt (r + 2) / Real.sqrt 2 * (1 / (r + 2))
      = (1 * Real.sqrt (r + 2)) / ((Real.sqrt 2 * Real.sqrt (r + 2)) * Real.sqrt (r + 2)) := by
          rw [mul_assoc (Real.sqrt 2), hsq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            mul_inv]; ring
    _ = 1 / (Real.sqrt 2 * Real.sqrt (r + 2)) := mul_div_mul_right _ _ hr2ne

/-- Exact equipartition between kinetic and internal energy for $\tau = \omega = 0$
(Section 8, item 1, lines 950–951): $E_k / E_{\mathrm{in}} = 1$. -/
theorem trivial_energyRatio_eq_one {r : ℝ} (hr : 0 < r) :
    energyRatio r (trivialShockSimVar r) (fun _ ↦ trivialSimPress)
      (fun _ ↦ trivialSimVol r) (fun _ ↦ trivialSimVel r) = 1 := by
  have hr2 : 0 < r + 2 := by linarith
  rw [energyRatio_apply, trivial_dimlessKineticEnergy hr, trivial_dimlessInternalEnergy hr]
  exact div_self (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (mul_pos two_pos hr2)).ne')

/-- Linear temporal growth of the total energy for $\tau = \omega = 0$
(Section 8, item 1, line 950):
$E(t) = v_0^{1/2} p_0^{3/2} \sqrt{\frac{2}{r+2}} t$ for $r, v_0, p_0, t > 0$. -/
theorem trivial_totalEnergy_linear {r v₀ p₀ t : ℝ}
    (hr : 0 < r) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    totalEnergy r (selfSimilarPress (fun _ ↦ trivialSimPress) 0 0 v₀ p₀)
        (selfSimilarVol (fun _ ↦ trivialSimVol r) 0 0 v₀ p₀)
        (selfSimilarVel (fun _ ↦ trivialSimVel r) 0 0 v₀ p₀)
        (shockedMass 0 0 v₀ p₀ (trivialShockSimVar r) t) t =
      v₀ ^ ((2 : ℝ)⁻¹) * p₀ ^ ((3 : ℝ) / 2) * Real.sqrt (2 / (r + 2)) * t := by
  have hr2 : 0 < r + 2 := by linarith
  rw [totalEnergy_apply, internalEnergy_selfSimilar r _ _ zero_lt_one hv₀ hp₀ ht,
    kineticEnergy_selfSimilar _ zero_lt_one hv₀ hp₀ ht,
    trivial_dimlessInternalEnergy hr, trivial_dimlessKineticEnergy hr]
  simp only [energyScale_apply, energyTimeExp_apply]
  have hv_exp : ((2 : ℝ) - 0)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  have hp_exp : ((3 : ℝ) - 0) / (2 - 0) = 3 / 2 := by norm_num
  have ht_exp : ((3 : ℝ) * 0 - 0 * 0 + 2) / (2 - 0) = 1 := by norm_num
  rw [hv_exp, hp_exp, ht_exp, Real.rpow_one]
  have hsum : 1 / Real.sqrt (2 * (r + 2)) + 1 / Real.sqrt (2 * (r + 2)) =
      Real.sqrt (2 / (r + 2)) := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hr2ne : Real.sqrt (r + 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    calc 1 / (Real.sqrt 2 * Real.sqrt (r + 2)) + 1 / (Real.sqrt 2 * Real.sqrt (r + 2))
        = (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt (r + 2)) := by
            rw [h2]; ring
      _ = Real.sqrt 2 / Real.sqrt (r + 2) := by field_simp [h2ne, hr2ne]
  rw [← mul_add, hsum]
  ring

end UniformConstantEnergyEquipartition

end Papers.arxiv_2401_05150
