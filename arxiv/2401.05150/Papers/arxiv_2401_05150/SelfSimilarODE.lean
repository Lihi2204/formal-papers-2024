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

public import Papers.arxiv_2401_05150.ProblemSetup

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Similar Representation and Cramer Canonical ODE System

Formalizes the dimensionless similarity variable $\xi$, scaling prefactors, self-similar ansatz
for specific volume, fluid velocity, and pressure, the exact reduction of the planar Lagrangian
hydrodynamics PDEs to the nonlinear similarity ODE system (Section 3), and Cramer's rule
reduction to the canonical explicit ODE system $\boldsymbol{y}' = \boldsymbol{f}(\boldsymbol{y})$
(Section 5) of Menahem Krief, *Piston driven shock waves in non-homogeneous planar media*
(`arXiv:2401.05150v1`).

## Main declarations

- `simVar`, `simVolScale`, `simVelScale`, `simPressScale`, `selfSimilarVol`, `selfSimilarVel`,
  `selfSimilarPress`, `simVar_pos`, `simVar_zero_mass`, `selfSimilarPress_piston_iff`
- `hasDerivAt_simVar_mass`, `hasDerivAt_simVar_time`
- `SatisfiesMassSimODE`, `SatisfiesMomentumSimODE`, `SatisfiesEnergySimODE`,
  `selfSimilar_satisfiesMassPDE_iff`, `selfSimilar_satisfiesMomentumPDE_iff`,
  `selfSimilar_satisfiesInternalEnergyPDE_iff`
- `odeCoeffA`, `odeCoeffB`, `odeCoeffC1`, `odeCoeffC2`, `odeCoeffC3`,
  `odeDet`, `odeDet1`, `odeDet2`, `odeDet3`, `SatisfiesCanonicalSimODE`,
  `satisfiesSimODE_iff_satisfiesCanonicalSimODE`

## Source correspondence

- `manuscript_tex.tex` (`arXiv:2401.05150v1`, Section 3 and
  Section 5):
  - Eqs. (14)–(18): `simVar`, `simVolScale`, `simVelScale`,
    `simPressScale`, `selfSimilarVol`, `selfSimilarVel`, `selfSimilarPress`,
    `selfSimilarPress_piston_iff`.
  - Eqs. (19)–(21):
    `SatisfiesMassSimODE`, `SatisfiesMomentumSimODE`, `SatisfiesEnergySimODE`,
    `selfSimilar_satisfiesMassPDE_iff`, `selfSimilar_satisfiesMomentumPDE_iff`,
    `selfSimilar_satisfiesInternalEnergyPDE_iff`.
  - Eqs. (47)–(54):
    `odeCoeffA`, `odeCoeffB`, `odeCoeffC1`, `odeCoeffC2`, `odeCoeffC3`, `odeDet`, `odeDet1`,
    `odeDet2`, `odeDet3`, `SatisfiesCanonicalSimODE`,
    `satisfiesSimODE_iff_satisfiesCanonicalSimODE`.

## Formalization Notes

None in Section 3 or Eqs. (47)–(54); see `README.md#formalization-notes` for discrepancies in
Sections 5, 6, and 8.
-/

@[expose] public section

namespace Papers.arxiv_2401_05150

section SelfSimilarAnsatz

/-- Dimensionless similarity variable
$\xi(m, t) = m v_0^{\frac{1}{2-\omega}} p_0^{\frac{\omega-1}{2-\omega}}
t^{\frac{(2+\tau)(\omega-1)}{2-\omega}}$. -/
noncomputable def simVar (ω τ v₀ p₀ m t : ℝ) : ℝ :=
  m * v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω))

/-- Definitional unfolding of `simVar`. -/
theorem simVar_def (ω τ v₀ p₀ m t : ℝ) :
    simVar ω τ v₀ p₀ m t =
      m * v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) := rfl

/-- Pointwise evaluation of `simVar`. -/
@[simp, grind =]
theorem simVar_apply (ω τ v₀ p₀ m t : ℝ) :
    simVar ω τ v₀ p₀ m t =
      m * v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) := rfl

/-- Specific volume scaling prefactor
$v_0^{\frac{2}{2-\omega}} p_0^{\frac{\omega}{2-\omega}} t^{\frac{(2+\tau)\omega}{2-\omega}}$. -/
noncomputable def simVolScale (ω τ v₀ p₀ t : ℝ) : ℝ :=
  v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω))

/-- Definitional unfolding of `simVolScale`. -/
theorem simVolScale_def (ω τ v₀ p₀ t : ℝ) :
    simVolScale ω τ v₀ p₀ t =
      v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)) := rfl

/-- Pointwise evaluation of `simVolScale`. -/
@[simp, grind =]
theorem simVolScale_apply (ω τ v₀ p₀ t : ℝ) :
    simVolScale ω τ v₀ p₀ t =
      v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)) := rfl

/-- Fluid velocity scaling prefactor
$v_0^{\frac{1}{2-\omega}} p_0^{\frac{1}{2-\omega}} t^{\frac{\omega+\tau}{2-\omega}}$. -/
noncomputable def simVelScale (ω τ v₀ p₀ t : ℝ) : ℝ :=
  v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω))

/-- Definitional unfolding of `simVelScale`. -/
theorem simVelScale_def (ω τ v₀ p₀ t : ℝ) :
    simVelScale ω τ v₀ p₀ t =
      v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω)) := rfl

/-- Pointwise evaluation of `simVelScale`. -/
@[simp, grind =]
theorem simVelScale_apply (ω τ v₀ p₀ t : ℝ) :
    simVelScale ω τ v₀ p₀ t =
      v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω)) := rfl

/-- Pressure scaling prefactor $p_0 t^\tau$. -/
noncomputable def simPressScale (p₀ τ t : ℝ) : ℝ := p₀ * t ^ τ

/-- Definitional unfolding of `simPressScale`. -/
theorem simPressScale_def (p₀ τ t : ℝ) : simPressScale p₀ τ t = p₀ * t ^ τ := rfl

/-- Pointwise evaluation of `simPressScale`. -/
@[simp, grind =]
theorem simPressScale_apply (p₀ τ t : ℝ) : simPressScale p₀ τ t = p₀ * t ^ τ := rfl

/-- Self-similar specific volume field $v(m, t) = V(\xi) \, \mathrm{simVolScale}(t)$. -/
noncomputable def selfSimilarVol (V : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) : ℝ :=
  V (simVar ω τ v₀ p₀ m t) * simVolScale ω τ v₀ p₀ t

/-- Definitional unfolding of `selfSimilarVol`. -/
theorem selfSimilarVol_def (V : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    selfSimilarVol V ω τ v₀ p₀ m t = V (simVar ω τ v₀ p₀ m t) * simVolScale ω τ v₀ p₀ t := rfl

/-- Pointwise evaluation of `selfSimilarVol`. -/
@[simp, grind =]
theorem selfSimilarVol_apply (V : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    selfSimilarVol V ω τ v₀ p₀ m t = V (simVar ω τ v₀ p₀ m t) * simVolScale ω τ v₀ p₀ t := rfl

/-- Self-similar fluid velocity field $u(m, t) = U(\xi) \, \mathrm{simVelScale}(t)$. -/
noncomputable def selfSimilarVel (U : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) : ℝ :=
  U (simVar ω τ v₀ p₀ m t) * simVelScale ω τ v₀ p₀ t

/-- Definitional unfolding of `selfSimilarVel`. -/
theorem selfSimilarVel_def (U : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    selfSimilarVel U ω τ v₀ p₀ m t = U (simVar ω τ v₀ p₀ m t) * simVelScale ω τ v₀ p₀ t := rfl

/-- Pointwise evaluation of `selfSimilarVel`. -/
@[simp, grind =]
theorem selfSimilarVel_apply (U : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    selfSimilarVel U ω τ v₀ p₀ m t = U (simVar ω τ v₀ p₀ m t) * simVelScale ω τ v₀ p₀ t := rfl

/-- Self-similar pressure field $p(m, t) = P(\xi) \, p_0 t^\tau$. -/
noncomputable def selfSimilarPress (P : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) : ℝ :=
  P (simVar ω τ v₀ p₀ m t) * simPressScale p₀ τ t

/-- Definitional unfolding of `selfSimilarPress`. -/
theorem selfSimilarPress_def (P : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    selfSimilarPress P ω τ v₀ p₀ m t = P (simVar ω τ v₀ p₀ m t) * simPressScale p₀ τ t := rfl

/-- Pointwise evaluation of `selfSimilarPress`. -/
@[simp, grind =]
theorem selfSimilarPress_apply (P : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    selfSimilarPress P ω τ v₀ p₀ m t = P (simVar ω τ v₀ p₀ m t) * simPressScale p₀ τ t := rfl

/-- Positivity of the similarity variable $\xi(m, t) > 0$ for $v_0, p_0, m, t > 0$. -/
theorem simVar_pos (ω τ : ℝ) {v₀ p₀ m t : ℝ} (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hm : 0 < m)
    (ht : 0 < t) : 0 < simVar ω τ v₀ p₀ m t := by
  rw [simVar_apply]
  exact mul_pos (mul_pos (mul_pos hm (Real.rpow_pos_of_pos hv₀ _)) (Real.rpow_pos_of_pos hp₀ _))
    (Real.rpow_pos_of_pos ht _)

/-- Strict positivity of the volume scaling prefactor for $v_0, p_0, t > 0$. -/
theorem simVolScale_pos (ω τ : ℝ) {v₀ p₀ t : ℝ} (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    0 < simVolScale ω τ v₀ p₀ t := by
  rw [simVolScale_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
    (Real.rpow_pos_of_pos ht _)

/-- Strict positivity of the velocity scaling prefactor for $v_0, p_0, t > 0$. -/
theorem simVelScale_pos (ω τ : ℝ) {v₀ p₀ t : ℝ} (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    0 < simVelScale ω τ v₀ p₀ t := by
  rw [simVelScale_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
    (Real.rpow_pos_of_pos ht _)

/-- Strict positivity of the pressure scaling prefactor for $p_0, t > 0$. -/
theorem simPressScale_pos (τ : ℝ) {p₀ t : ℝ} (hp₀ : 0 < p₀) (ht : 0 < t) :
    0 < simPressScale p₀ τ t :=
  mul_pos hp₀ (Real.rpow_pos_of_pos ht _)

/-- At the piston surface $m = 0$, the similarity variable vanishes: $\xi(0, t) = 0$. -/
theorem simVar_zero_mass (ω τ v₀ p₀ t : ℝ) : simVar ω τ v₀ p₀ 0 t = 0 := by
  simp [simVar_apply]

/-- Equivalence between the piston pressure boundary condition $p(m=0, t) = p_0 t^\tau$ and
$P(0) = 1$ for $p_0 > 0$ and $t > 0$. -/
theorem selfSimilarPress_piston_iff (P : ℝ → ℝ) (ω τ v₀ : ℝ) {p₀ t : ℝ} (hp₀ : 0 < p₀)
    (ht : 0 < t) :
    selfSimilarPress P ω τ v₀ p₀ 0 t = pistonPressure p₀ τ t ↔ P 0 = 1 := by
  rw [selfSimilarPress_apply, simVar_zero_mass, simPressScale_apply, pistonPressure_apply]
  have hne : p₀ * t ^ τ ≠ 0 := (mul_pos hp₀ (Real.rpow_pos_of_pos ht _)).ne'
  exact ⟨fun h ↦ mul_right_cancel₀ hne (by simpa using h), fun h ↦ by simp [h]⟩

/-- Spatial derivative relation $\frac{\partial \xi}{\partial m} = \frac{\xi}{m}$ for $m \ne 0$. -/
theorem hasDerivAt_simVar_mass (ω τ v₀ p₀ t : ℝ) {m : ℝ} (hm : m ≠ 0) :
    HasDerivAt (fun y ↦ simVar ω τ v₀ p₀ y t) (simVar ω τ v₀ p₀ m t / m) m := by
  have hlin : HasDerivAt (fun y ↦ y * (v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) *
      t ^ ((2 + τ) * (ω - 1) / (2 - ω))))
      (1 * (v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) *
        t ^ ((2 + τ) * (ω - 1) / (2 - ω)))) m :=
    (hasDerivAt_id m).mul_const _
  have hfn : (fun y ↦ simVar ω τ v₀ p₀ y t) =
      fun y ↦ y * (v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) *
        t ^ ((2 + τ) * (ω - 1) / (2 - ω))) := by
    ext y; simp [simVar_apply, mul_assoc]
  rw [hfn]
  convert hlin using 1
  simp only [simVar_apply]
  field_simp [hm]

/-- Temporal derivative relation
$\frac{\partial \xi}{\partial t} = \frac{(2+\tau)(\omega-1)}{2-\omega} \frac{\xi}{t}$
for $t > 0$. -/
theorem hasDerivAt_simVar_time (ω τ v₀ p₀ m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ simVar ω τ v₀ p₀ m s)
      (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t)) t := by
  set α := (2 + τ) * (ω - 1) / (2 - ω)
  set C := m * v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω))
  have hrp : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hmul : HasDerivAt (fun s ↦ C * s ^ α) (C * (α * t ^ (α - 1))) t :=
    hrp.const_mul C
  have hfn : (fun s ↦ simVar ω τ v₀ p₀ m s) = fun s ↦ C * s ^ α := by
    ext s; simp [simVar_apply, C, α]
  rw [hfn]
  convert hmul using 1
  have htpow : t ^ (α - 1) = t ^ α / t := Real.rpow_sub_one ht.ne' α
  simp only [simVar_apply, C, α, htpow]
  ring

end SelfSimilarAnsatz

section SimilarityODE

/-- Dimensionless mass conservation ODE
$\left(\frac{2+\tau}{2-\omega}\right)\left((\omega-1)\xi V' + \omega V\right) - U' = 0$. -/
def SatisfiesMassSimODE (ω τ ξ V V' U' : ℝ) : Prop :=
  ((2 + τ) / (2 - ω)) * ((ω - 1) * ξ * V' + ω * V) - U' = 0

/-- Definitional unfolding of `SatisfiesMassSimODE`. -/
theorem satisfiesMassSimODE_def (ω τ ξ V V' U' : ℝ) :
    SatisfiesMassSimODE ω τ ξ V V' U' =
      (((2 + τ) / (2 - ω)) * ((ω - 1) * ξ * V' + ω * V) - U' = 0) := rfl

/-- Dimensionless momentum conservation ODE
$\frac{(2+\tau)(\omega-1)}{2-\omega} \xi U' + \frac{\omega+\tau}{2-\omega} U + P' = 0$. -/
def SatisfiesMomentumSimODE (ω τ ξ U U' P' : ℝ) : Prop :=
  ((2 + τ) * (ω - 1) / (2 - ω)) * ξ * U' + ((ω + τ) / (2 - ω)) * U + P' = 0

/-- Definitional unfolding of `SatisfiesMomentumSimODE`. -/
theorem satisfiesMomentumSimODE_def (ω τ ξ U U' P' : ℝ) :
    SatisfiesMomentumSimODE ω τ ξ U U' P' =
      (((2 + τ) * (ω - 1) / (2 - ω)) * ξ * U' + ((ω + τ) / (2 - ω)) * U + P' = 0) := rfl

/-- Dimensionless energy balance ODE
$\frac{(2+\tau)(\omega-1)}{2-\omega} \frac{\xi}{r} V P' + \frac{\tau}{r} P V +
\left(1 + \frac{1}{r}\right)\left(\frac{2+\tau}{2-\omega}\right) P \left((\omega-1)\xi V' +
\omega V\right) = 0$. -/
def SatisfiesEnergySimODE (r ω τ ξ V V' P P' : ℝ) : Prop :=
  ((2 + τ) * (ω - 1) / (2 - ω)) * (ξ / r) * V * P' + (τ / r) * P * V +
    (1 + 1 / r) * ((2 + τ) / (2 - ω)) * P * ((ω - 1) * ξ * V' + ω * V) = 0

/-- Definitional unfolding of `SatisfiesEnergySimODE`. -/
theorem satisfiesEnergySimODE_def (r ω τ ξ V V' P P' : ℝ) :
    SatisfiesEnergySimODE r ω τ ξ V V' P P' =
      (((2 + τ) * (ω - 1) / (2 - ω)) * (ξ / r) * V * P' + (τ / r) * P * V +
        (1 + 1 / r) * ((2 + τ) / (2 - ω)) * P * ((ω - 1) * ξ * V' + ω * V) = 0) := rfl

private lemma deriv_selfSimilarVol_time {V : ℝ → ℝ} {ω τ v₀ p₀ m t : ℝ} (ht : 0 < t)
    (hV : DifferentiableAt ℝ V (simVar ω τ v₀ p₀ m t)) :
    deriv (fun s ↦ selfSimilarVol V ω τ v₀ p₀ m s) t =
      (simVolScale ω τ v₀ p₀ t / t) *
        (((2 + τ) * ω / (2 - ω)) * V (simVar ω τ v₀ p₀ m t) +
          ((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
            deriv V (simVar ω τ v₀ p₀ m t)) := by
  set α := (2 + τ) * ω / (2 - ω)
  set C := v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω))
  have h1 : HasDerivAt (fun s ↦ V (simVar ω τ v₀ p₀ m s))
      (deriv V (simVar ω τ v₀ p₀ m t) *
        (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t))) t :=
    hV.hasDerivAt.comp t (hasDerivAt_simVar_time ω τ v₀ p₀ m ht)
  have h2 : HasDerivAt (fun s ↦ simVolScale ω τ v₀ p₀ s) (C * (α * t ^ (α - 1))) t := by
    have hrp : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hfn : (fun s ↦ simVolScale ω τ v₀ p₀ s) = fun s ↦ C * s ^ α := by
      ext s; simp [simVolScale_apply, C, α]
    rw [hfn]; exact hrp.const_mul C
  have hprod : HasDerivAt (fun s ↦ V (simVar ω τ v₀ p₀ m s) * simVolScale ω τ v₀ p₀ s)
      (deriv V (simVar ω τ v₀ p₀ m t) *
        (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t)) *
        simVolScale ω τ v₀ p₀ t +
        V (simVar ω τ v₀ p₀ m t) * (C * (α * t ^ (α - 1)))) t :=
    h1.mul h2
  have hfn : (fun s ↦ selfSimilarVol V ω τ v₀ p₀ m s) =
      fun s ↦ V (simVar ω τ v₀ p₀ m s) * simVolScale ω τ v₀ p₀ s := by
    ext s; rfl
  rw [hfn, hprod.deriv]
  have htpow : t ^ (α - 1) = t ^ α / t := Real.rpow_sub_one ht.ne' α
  simp only [simVolScale_apply, C, α, htpow]
  ring

private lemma deriv_selfSimilarVel_mass {U : ℝ → ℝ} {ω τ v₀ p₀ m t : ℝ} (hm : m ≠ 0)
    (hU : DifferentiableAt ℝ U (simVar ω τ v₀ p₀ m t)) :
    deriv (fun y ↦ selfSimilarVel U ω τ v₀ p₀ y t) m =
      deriv U (simVar ω τ v₀ p₀ m t) * (simVar ω τ v₀ p₀ m t / m) *
        simVelScale ω τ v₀ p₀ t := by
  have h1 : HasDerivAt (fun y ↦ U (simVar ω τ v₀ p₀ y t) * simVelScale ω τ v₀ p₀ t)
      (deriv U (simVar ω τ v₀ p₀ m t) * (simVar ω τ v₀ p₀ m t / m) *
        simVelScale ω τ v₀ p₀ t) m :=
    (hU.hasDerivAt.comp m (hasDerivAt_simVar_mass ω τ v₀ p₀ t hm)).mul_const
      (simVelScale ω τ v₀ p₀ t)
  have hfn : (fun y ↦ selfSimilarVel U ω τ v₀ p₀ y t) =
      fun y ↦ U (simVar ω τ v₀ p₀ y t) * simVelScale ω τ v₀ p₀ t := by
    ext y; rfl
  rw [hfn, h1.deriv]

/-- Reduction of the planar Lagrangian mass PDE $\partial_t v - \partial_m u = 0$ to the
similarity mass ODE (Eq. 19) for $C^1$ similarity profiles at $(m, t)$ with $m, t, v_0, p_0 > 0$
and $\omega < 1$. -/
theorem selfSimilar_satisfiesMassPDE_iff {V U : ℝ → ℝ} {ω τ v₀ p₀ m t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hm : 0 < m) (ht : 0 < t)
    (hV : DifferentiableAt ℝ V (simVar ω τ v₀ p₀ m t))
    (hU : DifferentiableAt ℝ U (simVar ω τ v₀ p₀ m t)) :
    SatisfiesMassPDE (selfSimilarVol V ω τ v₀ p₀) (selfSimilarVel U ω τ v₀ p₀) m t ↔
      SatisfiesMassSimODE ω τ (simVar ω τ v₀ p₀ m t) (V (simVar ω τ v₀ p₀ m t))
        (deriv V (simVar ω τ v₀ p₀ m t)) (deriv U (simVar ω τ v₀ p₀ m t)) := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  have hscale : (simVar ω τ v₀ p₀ m t / m) * simVelScale ω τ v₀ p₀ t =
      simVolScale ω τ v₀ p₀ t / t := by
    simp only [simVar_apply, simVelScale_apply, simVolScale_apply]
    have hm_cancel : m * v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) *
        t ^ ((2 + τ) * (ω - 1) / (2 - ω)) / m =
        v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) := by
      field_simp [hm.ne']
    rw [hm_cancel]
    have hv : v₀ ^ (2 - ω)⁻¹ * v₀ ^ (2 - ω)⁻¹ = v₀ ^ (2 / (2 - ω)) := by
      rw [← Real.rpow_add hv₀]
      congr 1; field_simp [h2ω]; ring
    have hp : p₀ ^ ((ω - 1) / (2 - ω)) * p₀ ^ (2 - ω)⁻¹ = p₀ ^ (ω / (2 - ω)) := by
      rw [← Real.rpow_add hp₀]
      congr 1; field_simp [h2ω]; ring
    have htt : t ^ ((2 + τ) * (ω - 1) / (2 - ω)) * t ^ ((ω + τ) / (2 - ω)) =
        t ^ ((2 + τ) * ω / (2 - ω) - 1) := by
      rw [← Real.rpow_add ht]
      congr 1; field_simp [h2ω]; ring
    calc v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) *
          (v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω)))
        = (v₀ ^ (2 - ω)⁻¹ * v₀ ^ (2 - ω)⁻¹) * (p₀ ^ ((ω - 1) / (2 - ω)) * p₀ ^ (2 - ω)⁻¹) *
            (t ^ ((2 + τ) * (ω - 1) / (2 - ω)) * t ^ ((ω + τ) / (2 - ω))) := by ring
      _ = v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω) - 1) := by
          rw [hv, hp, htt]
      _ = v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * (t ^ ((2 + τ) * ω / (2 - ω)) / t) := by
          rw [Real.rpow_sub_one ht.ne']
      _ = v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)) / t := by ring
  rw [satisfiesMassPDE_def, deriv_selfSimilarVol_time ht hV, deriv_selfSimilarVel_mass hm.ne' hU,
    mul_assoc (deriv U _), hscale]
  have hfac : deriv (fun s ↦ selfSimilarVol V ω τ v₀ p₀ m s) t -
      deriv U (simVar ω τ v₀ p₀ m t) * (simVolScale ω τ v₀ p₀ t / t) =
      (simVolScale ω τ v₀ p₀ t / t) *
        (((2 + τ) / (2 - ω)) * ((ω - 1) * simVar ω τ v₀ p₀ m t *
          deriv V (simVar ω τ v₀ p₀ m t) + ω * V (simVar ω τ v₀ p₀ m t)) -
          deriv U (simVar ω τ v₀ p₀ m t)) := by
    rw [deriv_selfSimilarVol_time ht hV]
    ring
  rw [deriv_selfSimilarVol_time ht hV] at hfac
  rw [hfac, mul_eq_zero, satisfiesMassSimODE_def]
  have hpos : simVolScale ω τ v₀ p₀ t / t ≠ 0 :=
    (div_pos (simVolScale_pos ω τ hv₀ hp₀ ht) ht).ne'
  exact or_iff_right hpos

/-- Reduction of the planar Lagrangian momentum PDE $\partial_t u + \partial_m p = 0$ to the
similarity momentum ODE (Eq. 20) for $C^1$ similarity profiles at $(m, t)$ with
$m, t, v_0, p_0 > 0$ and $\omega < 1$. -/
theorem selfSimilar_satisfiesMomentumPDE_iff {U P : ℝ → ℝ} {ω τ v₀ p₀ m t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hm : 0 < m) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (simVar ω τ v₀ p₀ m t))
    (hP : DifferentiableAt ℝ P (simVar ω τ v₀ p₀ m t)) :
    SatisfiesMomentumPDE (selfSimilarVel U ω τ v₀ p₀) (selfSimilarPress P ω τ v₀ p₀) m t ↔
      SatisfiesMomentumSimODE ω τ (simVar ω τ v₀ p₀ m t) (U (simVar ω τ v₀ p₀ m t))
        (deriv U (simVar ω τ v₀ p₀ m t)) (deriv P (simVar ω τ v₀ p₀ m t)) := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  set β := (ω + τ) / (2 - ω)
  set Cu := v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹
  have hu_t : deriv (fun s ↦ selfSimilarVel U ω τ v₀ p₀ m s) t =
      (simVelScale ω τ v₀ p₀ t / t) *
        (((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
          deriv U (simVar ω τ v₀ p₀ m t) + ((ω + τ) / (2 - ω)) * U (simVar ω τ v₀ p₀ m t)) := by
    have h1 : HasDerivAt (fun s ↦ U (simVar ω τ v₀ p₀ m s))
        (deriv U (simVar ω τ v₀ p₀ m t) *
          (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t))) t :=
      hU.hasDerivAt.comp t (hasDerivAt_simVar_time ω τ v₀ p₀ m ht)
    have h2 : HasDerivAt (fun s ↦ simVelScale ω τ v₀ p₀ s) (Cu * (β * t ^ (β - 1))) t := by
      have hrp : HasDerivAt (fun s : ℝ ↦ s ^ β) (β * t ^ (β - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.ne')
      have hfn : (fun s ↦ simVelScale ω τ v₀ p₀ s) = fun s ↦ Cu * s ^ β := by
        ext s; simp [simVelScale_apply, Cu, β]
      rw [hfn]; exact hrp.const_mul Cu
    have hprod : HasDerivAt (fun s ↦ U (simVar ω τ v₀ p₀ m s) * simVelScale ω τ v₀ p₀ s)
        (deriv U (simVar ω τ v₀ p₀ m t) *
          (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t)) *
          simVelScale ω τ v₀ p₀ t +
          U (simVar ω τ v₀ p₀ m t) * (Cu * (β * t ^ (β - 1)))) t :=
      h1.mul h2
    have hfn : (fun s ↦ selfSimilarVel U ω τ v₀ p₀ m s) =
        fun s ↦ U (simVar ω τ v₀ p₀ m s) * simVelScale ω τ v₀ p₀ s := by ext s; rfl
    rw [hfn, hprod.deriv]
    have htpow : t ^ (β - 1) = t ^ β / t := Real.rpow_sub_one ht.ne' β
    simp only [simVelScale_apply, Cu, β, htpow]
    ring
  have hp_m : deriv (fun y ↦ selfSimilarPress P ω τ v₀ p₀ y t) m =
      deriv P (simVar ω τ v₀ p₀ m t) * (simVar ω τ v₀ p₀ m t / m) *
        simPressScale p₀ τ t := by
    have h1 : HasDerivAt (fun y ↦ P (simVar ω τ v₀ p₀ y t) * simPressScale p₀ τ t)
        (deriv P (simVar ω τ v₀ p₀ m t) * (simVar ω τ v₀ p₀ m t / m) *
          simPressScale p₀ τ t) m :=
      (hP.hasDerivAt.comp m (hasDerivAt_simVar_mass ω τ v₀ p₀ t hm.ne')).mul_const
        (simPressScale p₀ τ t)
    have hfn : (fun y ↦ selfSimilarPress P ω τ v₀ p₀ y t) =
        fun y ↦ P (simVar ω τ v₀ p₀ y t) * simPressScale p₀ τ t := by ext y; rfl
    rw [hfn, h1.deriv]
  have hscale : (simVar ω τ v₀ p₀ m t / m) * simPressScale p₀ τ t =
      simVelScale ω τ v₀ p₀ t / t := by
    simp only [simVar_apply, simPressScale_apply, simVelScale_apply]
    have hm_cancel : m * v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) *
        t ^ ((2 + τ) * (ω - 1) / (2 - ω)) / m =
        v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) := by
      field_simp [hm.ne']
    rw [hm_cancel]
    have hp : p₀ ^ ((ω - 1) / (2 - ω)) * p₀ = p₀ ^ (2 - ω)⁻¹ := by
      rw [mul_comm, ← Real.rpow_one_add' hp₀.le (by
        have hs : 1 + (ω - 1) / (2 - ω) = (2 - ω)⁻¹ := by field_simp [h2ω]; ring
        rw [hs]; exact inv_ne_zero h2ω)]
      congr 1; field_simp [h2ω]; ring
    have htt : t ^ ((2 + τ) * (ω - 1) / (2 - ω)) * t ^ τ =
        t ^ ((ω + τ) / (2 - ω) - 1) := by
      rw [← Real.rpow_add ht]
      congr 1; field_simp [h2ω]; ring
    calc v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) *
          (p₀ * t ^ τ)
        = v₀ ^ (2 - ω)⁻¹ * (p₀ ^ ((ω - 1) / (2 - ω)) * p₀) *
            (t ^ ((2 + τ) * (ω - 1) / (2 - ω)) * t ^ τ) := by ring
      _ = v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω) - 1) := by rw [hp, htt]
      _ = v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * (t ^ ((ω + τ) / (2 - ω)) / t) := by
          rw [Real.rpow_sub_one ht.ne']
      _ = v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω)) / t := by ring
  rw [satisfiesMomentumPDE_def, hu_t, hp_m, mul_assoc (deriv P _), hscale]
  have hfac : (simVelScale ω τ v₀ p₀ t / t) *
        (((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
          deriv U (simVar ω τ v₀ p₀ m t) + ((ω + τ) / (2 - ω)) * U (simVar ω τ v₀ p₀ m t)) +
      deriv P (simVar ω τ v₀ p₀ m t) * (simVelScale ω τ v₀ p₀ t / t) =
      (simVelScale ω τ v₀ p₀ t / t) *
        (((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
          deriv U (simVar ω τ v₀ p₀ m t) + ((ω + τ) / (2 - ω)) * U (simVar ω τ v₀ p₀ m t) +
          deriv P (simVar ω τ v₀ p₀ m t)) := by ring
  rw [hfac, mul_eq_zero, satisfiesMomentumSimODE_def]
  have hpos : simVelScale ω τ v₀ p₀ t / t ≠ 0 :=
    (div_pos (simVelScale_pos ω τ hv₀ hp₀ ht) ht).ne'
  exact or_iff_right hpos

/-- Reduction of the planar Lagrangian internal energy PDE $\partial_t e + p \partial_t v = 0$
to the similarity energy ODE (Eq. 21) for $C^1$ similarity profiles at $(m, t)$ with
$r, t, v_0, p_0 > 0$. -/
theorem selfSimilar_satisfiesInternalEnergyPDE_iff {V P : ℝ → ℝ} {r ω τ v₀ p₀ m t : ℝ}
    (hr : 0 < r) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t)
    (hV : DifferentiableAt ℝ V (simVar ω τ v₀ p₀ m t))
    (hP : DifferentiableAt ℝ P (simVar ω τ v₀ p₀ m t)) :
    SatisfiesInternalEnergyPDE r (selfSimilarVol V ω τ v₀ p₀) (selfSimilarPress P ω τ v₀ p₀)
      m t ↔
      SatisfiesEnergySimODE r ω τ (simVar ω τ v₀ p₀ m t) (V (simVar ω τ v₀ p₀ m t))
        (deriv V (simVar ω τ v₀ p₀ m t)) (P (simVar ω τ v₀ p₀ m t))
        (deriv P (simVar ω τ v₀ p₀ m t)) := by
  have hp_t : deriv (fun s ↦ selfSimilarPress P ω τ v₀ p₀ m s) t =
      (simPressScale p₀ τ t / t) *
        (τ * P (simVar ω τ v₀ p₀ m t) +
          ((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
            deriv P (simVar ω τ v₀ p₀ m t)) := by
    have h1 : HasDerivAt (fun s ↦ P (simVar ω τ v₀ p₀ m s))
        (deriv P (simVar ω τ v₀ p₀ m t) *
          (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t))) t :=
      hP.hasDerivAt.comp t (hasDerivAt_simVar_time ω τ v₀ p₀ m ht)
    have h2 : HasDerivAt (fun s ↦ simPressScale p₀ τ s) (p₀ * (τ * t ^ (τ - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p₀
    have hprod : HasDerivAt (fun s ↦ P (simVar ω τ v₀ p₀ m s) * simPressScale p₀ τ s)
        (deriv P (simVar ω τ v₀ p₀ m t) *
          (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / t)) *
          simPressScale p₀ τ t +
          P (simVar ω τ v₀ p₀ m t) * (p₀ * (τ * t ^ (τ - 1)))) t :=
      h1.mul h2
    have hfn : (fun s ↦ selfSimilarPress P ω τ v₀ p₀ m s) =
        fun s ↦ P (simVar ω τ v₀ p₀ m s) * simPressScale p₀ τ s := by ext s; rfl
    rw [hfn, hprod.deriv]
    have htpow : t ^ (τ - 1) = t ^ τ / t := Real.rpow_sub_one ht.ne' τ
    simp only [simPressScale_apply, htpow]
    ring
  have hp_diff : DifferentiableAt ℝ (fun s ↦ selfSimilarPress P ω τ v₀ p₀ m s) t := by
    have h1 : DifferentiableAt ℝ (fun s ↦ P (simVar ω τ v₀ p₀ m s)) t :=
      hP.comp t (hasDerivAt_simVar_time ω τ v₀ p₀ m ht).differentiableAt
    have h2 : DifferentiableAt ℝ (fun s ↦ simPressScale p₀ τ s) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p₀).differentiableAt
    exact h1.mul h2
  have hv_diff : DifferentiableAt ℝ (fun s ↦ selfSimilarVol V ω τ v₀ p₀ m s) t := by
    set α := (2 + τ) * ω / (2 - ω)
    set C := v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω))
    have h1 : DifferentiableAt ℝ (fun s ↦ V (simVar ω τ v₀ p₀ m s)) t :=
      hV.comp t (hasDerivAt_simVar_time ω τ v₀ p₀ m ht).differentiableAt
    have h2 : DifferentiableAt ℝ (fun s ↦ simVolScale ω τ v₀ p₀ s) t := by
      have hfn : (fun s ↦ simVolScale ω τ v₀ p₀ s) = fun s ↦ C * s ^ α := by
        ext s; simp [simVolScale_apply, C, α]
      rw [hfn]
      exact ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul C).differentiableAt
    exact h1.mul h2
  have he_t : deriv (fun s ↦ polytropicInternalEnergy r (selfSimilarPress P ω τ v₀ p₀ m s)
      (selfSimilarVol V ω τ v₀ p₀ m s)) t =
      (deriv (fun s ↦ selfSimilarPress P ω τ v₀ p₀ m s) t * selfSimilarVol V ω τ v₀ p₀ m t +
        selfSimilarPress P ω τ v₀ p₀ m t *
          deriv (fun s ↦ selfSimilarVol V ω τ v₀ p₀ m s) t) / r := by
    have h1 : HasDerivAt (fun s ↦ selfSimilarPress P ω τ v₀ p₀ m s *
        selfSimilarVol V ω τ v₀ p₀ m s / r)
        ((deriv (fun s ↦ selfSimilarPress P ω τ v₀ p₀ m s) t * selfSimilarVol V ω τ v₀ p₀ m t +
          selfSimilarPress P ω τ v₀ p₀ m t * deriv (fun s ↦ selfSimilarVol V ω τ v₀ p₀ m s) t) /
          r) t :=
      (hp_diff.hasDerivAt.mul hv_diff.hasDerivAt).div_const r
    have hfn : (fun s ↦ polytropicInternalEnergy r (selfSimilarPress P ω τ v₀ p₀ m s)
        (selfSimilarVol V ω τ v₀ p₀ m s)) =
        fun s ↦ (selfSimilarPress P ω τ v₀ p₀ m s * selfSimilarVol V ω τ v₀ p₀ m s) / r := rfl
    rw [hfn, h1.deriv]
  rw [satisfiesInternalEnergyPDE_def, he_t, hp_t, deriv_selfSimilarVol_time ht hV,
    selfSimilarPress_apply, selfSimilarVol_apply]
  have hfac : ((simPressScale p₀ τ t / t) *
        (τ * P (simVar ω τ v₀ p₀ m t) +
          ((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
            deriv P (simVar ω τ v₀ p₀ m t)) *
        (V (simVar ω τ v₀ p₀ m t) * simVolScale ω τ v₀ p₀ t) +
      P (simVar ω τ v₀ p₀ m t) * simPressScale p₀ τ t *
        ((simVolScale ω τ v₀ p₀ t / t) *
          (((2 + τ) * ω / (2 - ω)) * V (simVar ω τ v₀ p₀ m t) +
            ((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
              deriv V (simVar ω τ v₀ p₀ m t)))) / r +
      P (simVar ω τ v₀ p₀ m t) * simPressScale p₀ τ t *
        ((simVolScale ω τ v₀ p₀ t / t) *
          (((2 + τ) * ω / (2 - ω)) * V (simVar ω τ v₀ p₀ m t) +
            ((2 + τ) * (ω - 1) / (2 - ω)) * simVar ω τ v₀ p₀ m t *
              deriv V (simVar ω τ v₀ p₀ m t))) =
      ((simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t) / t) *
        (((2 + τ) * (ω - 1) / (2 - ω)) * (simVar ω τ v₀ p₀ m t / r) *
          V (simVar ω τ v₀ p₀ m t) * deriv P (simVar ω τ v₀ p₀ m t) +
          (τ / r) * P (simVar ω τ v₀ p₀ m t) * V (simVar ω τ v₀ p₀ m t) +
          (1 + 1 / r) * ((2 + τ) / (2 - ω)) * P (simVar ω τ v₀ p₀ m t) *
            ((ω - 1) * simVar ω τ v₀ p₀ m t * deriv V (simVar ω τ v₀ p₀ m t) +
              ω * V (simVar ω τ v₀ p₀ m t))) := by
    field_simp [hr.ne', ht.ne']
    ring
  rw [hfac, mul_eq_zero, satisfiesEnergySimODE_def]
  have hpos : (simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t) / t ≠ 0 :=
    (div_pos (mul_pos (simPressScale_pos τ hp₀ ht) (simVolScale_pos ω τ hv₀ hp₀ ht)) ht).ne'
  exact or_iff_right hpos

/-- Specialization of `SatisfiesMassSimODE` to a spatially uniform medium $\omega = 0$. -/
theorem satisfiesMassSimODE_zero_omega (τ ξ V V' U' : ℝ) :
    SatisfiesMassSimODE 0 τ ξ V V' U' ↔ ((2 + τ) / 2) * (-ξ * V') - U' = 0 := by
  rw [satisfiesMassSimODE_def]
  ring_nf

/-- Specialization of `SatisfiesMomentumSimODE` to a spatially uniform medium $\omega = 0$. -/
theorem satisfiesMomentumSimODE_zero_omega (τ ξ U U' P' : ℝ) :
    SatisfiesMomentumSimODE 0 τ ξ U U' P' ↔ -((2 + τ) / 2) * ξ * U' + (τ / 2) * U + P' = 0 := by
  rw [satisfiesMomentumSimODE_def]
  ring_nf

end SimilarityODE

section CramerCanonicalForm

/-- Similarity ODE coefficient $a = \frac{(2 + \tau)(1 - \omega)}{2 - \omega}$. -/
noncomputable def odeCoeffA (ω τ : ℝ) : ℝ := (2 + τ) * (1 - ω) / (2 - ω)

/-- Definitional unfolding of `odeCoeffA`. -/
theorem odeCoeffA_def (ω τ : ℝ) : odeCoeffA ω τ = (2 + τ) * (1 - ω) / (2 - ω) := rfl

/-- Pointwise evaluation of `odeCoeffA`. -/
@[simp, grind =]
theorem odeCoeffA_apply (ω τ : ℝ) : odeCoeffA ω τ = (2 + τ) * (1 - ω) / (2 - ω) := rfl

/-- Similarity ODE coefficient $b = (1 + r) a$. -/
noncomputable def odeCoeffB (r ω τ : ℝ) : ℝ := (1 + r) * odeCoeffA ω τ

/-- Definitional unfolding of `odeCoeffB`. -/
theorem odeCoeffB_def (r ω τ : ℝ) : odeCoeffB r ω τ = (1 + r) * odeCoeffA ω τ := rfl

/-- Pointwise evaluation of `odeCoeffB`. -/
@[simp, grind =]
theorem odeCoeffB_apply (r ω τ : ℝ) : odeCoeffB r ω τ = (1 + r) * odeCoeffA ω τ := rfl

/-- Similarity ODE coefficient $c_1 = -\frac{\omega(2 + \tau)}{2 - \omega}$. -/
noncomputable def odeCoeffC1 (ω τ : ℝ) : ℝ := -(ω * (2 + τ) / (2 - ω))

/-- Definitional unfolding of `odeCoeffC1`. -/
theorem odeCoeffC1_def (ω τ : ℝ) : odeCoeffC1 ω τ = -(ω * (2 + τ) / (2 - ω)) := rfl

/-- Pointwise evaluation of `odeCoeffC1`. -/
@[simp, grind =]
theorem odeCoeffC1_apply (ω τ : ℝ) : odeCoeffC1 ω τ = -(ω * (2 + τ) / (2 - ω)) := rfl

/-- Similarity ODE coefficient $c_2 = \frac{\omega + \tau}{2 - \omega}$. -/
noncomputable def odeCoeffC2 (ω τ : ℝ) : ℝ := (ω + τ) / (2 - ω)

/-- Definitional unfolding of `odeCoeffC2`. -/
theorem odeCoeffC2_def (ω τ : ℝ) : odeCoeffC2 ω τ = (ω + τ) / (2 - ω) := rfl

/-- Pointwise evaluation of `odeCoeffC2`. -/
@[simp, grind =]
theorem odeCoeffC2_apply (ω τ : ℝ) : odeCoeffC2 ω τ = (ω + τ) / (2 - ω) := rfl

/-- Similarity ODE coefficient $c_3 = \tau + (1 + r)\frac{(2 + \tau)\omega}{2 - \omega}$. -/
noncomputable def odeCoeffC3 (r ω τ : ℝ) : ℝ := τ + (1 + r) * ((2 + τ) * ω / (2 - ω))

/-- Definitional unfolding of `odeCoeffC3`. -/
theorem odeCoeffC3_def (r ω τ : ℝ) :
    odeCoeffC3 r ω τ = τ + (1 + r) * ((2 + τ) * ω / (2 - ω)) := rfl

/-- Pointwise evaluation of `odeCoeffC3`. -/
@[simp, grind =]
theorem odeCoeffC3_apply (r ω τ : ℝ) :
    odeCoeffC3 r ω τ = τ + (1 + r) * ((2 + τ) * ω / (2 - ω)) := rfl

/-- Positivity $a > 0$ for $\omega < 1$ and $\tau > -2$. -/
theorem odeCoeffA_pos {ω τ : ℝ} (hω : ω < 1) (hτ : -2 < τ) : 0 < odeCoeffA ω τ := by
  rw [odeCoeffA_apply]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- Positivity $b > 0$ for $r > 0$, $\omega < 1$, and $\tau > -2$. -/
theorem odeCoeffB_pos {r ω τ : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) :
    0 < odeCoeffB r ω τ := by
  rw [odeCoeffB_apply]
  exact mul_pos (by linarith) (odeCoeffA_pos hω hτ)

/-- Cramer denominator determinant $\Delta(V, P) = a^3 \xi^2 V - b P$. -/
noncomputable def odeDet (r ω τ ξ V P : ℝ) : ℝ :=
  odeCoeffA ω τ ^ 3 * ξ ^ 2 * V - odeCoeffB r ω τ * P

/-- Definitional unfolding of `odeDet`. -/
theorem odeDet_def (r ω τ ξ V P : ℝ) :
    odeDet r ω τ ξ V P = odeCoeffA ω τ ^ 3 * ξ ^ 2 * V - odeCoeffB r ω τ * P := rfl

/-- Pointwise evaluation of `odeDet`. -/
@[simp, grind =]
theorem odeDet_apply (r ω τ ξ V P : ℝ) :
    odeDet r ω τ ξ V P = odeCoeffA ω τ ^ 3 * ξ ^ 2 * V - odeCoeffB r ω τ * P := rfl

/-- Cramer numerator $\Delta_1(V, U, P) = -V\left(c_1 a^2 \xi V + c_2 a U +
\frac{c_3}{\xi} P\right)$. -/
noncomputable def odeDet1 (r ω τ ξ V U P : ℝ) : ℝ :=
  -V * (odeCoeffC1 ω τ * odeCoeffA ω τ ^ 2 * ξ * V + odeCoeffC2 ω τ * odeCoeffA ω τ * U +
    (odeCoeffC3 r ω τ / ξ) * P)

/-- Definitional unfolding of `odeDet1`. -/
theorem odeDet1_def (r ω τ ξ V U P : ℝ) :
    odeDet1 r ω τ ξ V U P =
      -V * (odeCoeffC1 ω τ * odeCoeffA ω τ ^ 2 * ξ * V + odeCoeffC2 ω τ * odeCoeffA ω τ * U +
        (odeCoeffC3 r ω τ / ξ) * P) := rfl

/-- Pointwise evaluation of `odeDet1`. -/
@[simp, grind =]
theorem odeDet1_apply (r ω τ ξ V U P : ℝ) :
    odeDet1 r ω τ ξ V U P =
      -V * (odeCoeffC1 ω τ * odeCoeffA ω τ ^ 2 * ξ * V + odeCoeffC2 ω τ * odeCoeffA ω τ * U +
        (odeCoeffC3 r ω τ / ξ) * P) := rfl

/-- Cramer numerator $\Delta_2(V, U, P) = V\left(c_1 b P + c_2 a^2 \xi U + c_3 a P\right)$. -/
noncomputable def odeDet2 (r ω τ ξ V U P : ℝ) : ℝ :=
  V * (odeCoeffC1 ω τ * odeCoeffB r ω τ * P + odeCoeffC2 ω τ * odeCoeffA ω τ ^ 2 * ξ * U +
    odeCoeffC3 r ω τ * odeCoeffA ω τ * P)

/-- Definitional unfolding of `odeDet2`. -/
theorem odeDet2_def (r ω τ ξ V U P : ℝ) :
    odeDet2 r ω τ ξ V U P =
      V * (odeCoeffC1 ω τ * odeCoeffB r ω τ * P + odeCoeffC2 ω τ * odeCoeffA ω τ ^ 2 * ξ * U +
        odeCoeffC3 r ω τ * odeCoeffA ω τ * P) := rfl

/-- Pointwise evaluation of `odeDet2`. -/
@[simp, grind =]
theorem odeDet2_apply (r ω τ ξ V U P : ℝ) :
    odeDet2 r ω τ ξ V U P =
      V * (odeCoeffC1 ω τ * odeCoeffB r ω τ * P + odeCoeffC2 ω τ * odeCoeffA ω τ ^ 2 * ξ * U +
        odeCoeffC3 r ω τ * odeCoeffA ω τ * P) := rfl

/-- Cramer numerator $\Delta_3(V, U, P) = P\left(c_1 a b \xi V + c_2 b U +
c_3 a^2 \xi V\right)$. -/
noncomputable def odeDet3 (r ω τ ξ V U P : ℝ) : ℝ :=
  P * (odeCoeffC1 ω τ * odeCoeffA ω τ * odeCoeffB r ω τ * ξ * V +
    odeCoeffC2 ω τ * odeCoeffB r ω τ * U + odeCoeffC3 r ω τ * odeCoeffA ω τ ^ 2 * ξ * V)

/-- Definitional unfolding of `odeDet3`. -/
theorem odeDet3_def (r ω τ ξ V U P : ℝ) :
    odeDet3 r ω τ ξ V U P =
      P * (odeCoeffC1 ω τ * odeCoeffA ω τ * odeCoeffB r ω τ * ξ * V +
        odeCoeffC2 ω τ * odeCoeffB r ω τ * U + odeCoeffC3 r ω τ * odeCoeffA ω τ ^ 2 * ξ * V) := rfl

/-- Pointwise evaluation of `odeDet3`. -/
@[simp, grind =]
theorem odeDet3_apply (r ω τ ξ V U P : ℝ) :
    odeDet3 r ω τ ξ V U P =
      P * (odeCoeffC1 ω τ * odeCoeffA ω τ * odeCoeffB r ω τ * ξ * V +
        odeCoeffC2 ω τ * odeCoeffB r ω τ * U + odeCoeffC3 r ω τ * odeCoeffA ω τ ^ 2 * ξ * V) := rfl

/-- Explicit Cramer's rule system $V' = \Delta_1/\Delta$, $U' = \Delta_2/\Delta$,
$P' = \Delta_3/\Delta$ (Eq. 47). -/
noncomputable def SatisfiesCanonicalSimODE (r ω τ ξ V U P V' U' P' : ℝ) : Prop :=
  V' = odeDet1 r ω τ ξ V U P / odeDet r ω τ ξ V P ∧
    U' = odeDet2 r ω τ ξ V U P / odeDet r ω τ ξ V P ∧
    P' = odeDet3 r ω τ ξ V U P / odeDet r ω τ ξ V P

/-- Definitional unfolding of `SatisfiesCanonicalSimODE`. -/
theorem satisfiesCanonicalSimODE_def (r ω τ ξ V U P V' U' P' : ℝ) :
    SatisfiesCanonicalSimODE r ω τ ξ V U P V' U' P' =
      (V' = odeDet1 r ω τ ξ V U P / odeDet r ω τ ξ V P ∧
        U' = odeDet2 r ω τ ξ V U P / odeDet r ω τ ξ V P ∧
        P' = odeDet3 r ω τ ξ V U P / odeDet r ω τ ξ V P) := rfl

private lemma satisfiesMassSimODE_iff_coeff {ω τ ξ V V' U' : ℝ} (h2ω : 2 - ω ≠ 0) :
    SatisfiesMassSimODE ω τ ξ V V' U' ↔
      odeCoeffA ω τ * ξ * V' + U' + odeCoeffC1 ω τ * V = 0 := by
  rw [satisfiesMassSimODE_def, odeCoeffA_apply, odeCoeffC1_apply]
  constructor <;> intro h <;> (field_simp [h2ω] at h ⊢; linarith)

private lemma satisfiesMomentumSimODE_iff_coeff {ω τ ξ U U' P' : ℝ} (h2ω : 2 - ω ≠ 0) :
    SatisfiesMomentumSimODE ω τ ξ U U' P' ↔
      -odeCoeffA ω τ * ξ * U' + P' + odeCoeffC2 ω τ * U = 0 := by
  rw [satisfiesMomentumSimODE_def, odeCoeffA_apply, odeCoeffC2_apply]
  constructor <;> intro h <;> (field_simp [h2ω] at h ⊢; linarith)

private lemma satisfiesEnergySimODE_iff_coeff {r ω τ ξ V V' P P' : ℝ}
    (hr : r ≠ 0) (h2ω : 2 - ω ≠ 0) :
    SatisfiesEnergySimODE r ω τ ξ V V' P P' ↔
      -odeCoeffB r ω τ * P * ξ * V' - odeCoeffA ω τ * V * ξ * P' +
        odeCoeffC3 r ω τ * P * V = 0 := by
  rw [satisfiesEnergySimODE_def, odeCoeffB_apply, odeCoeffA_apply, odeCoeffC3_apply]
  constructor <;> intro h
  · field_simp [hr, h2ω] at h ⊢; ring_nf at h ⊢; linarith
  · field_simp [hr, h2ω] at h ⊢; ring_nf at h ⊢; linarith

/-- Exact Cramer equivalence: away from the piston ($\xi \ne 0$) and sonic locus
($\Delta(V, P) \ne 0$), with $r \ne 0$ and $\omega \ne 2$, the coupled similarity ODE system
(Eqs. 19–21) is equivalent to the explicit system (Eq. 47). -/
theorem satisfiesSimODE_iff_satisfiesCanonicalSimODE {r ω τ ξ V U P V' U' P' : ℝ}
    (hr : r ≠ 0) (h2ω : 2 - ω ≠ 0) (hξ : ξ ≠ 0) (hΔ : odeDet r ω τ ξ V P ≠ 0) :
    (SatisfiesMassSimODE ω τ ξ V V' U' ∧ SatisfiesMomentumSimODE ω τ ξ U U' P' ∧
      SatisfiesEnergySimODE r ω τ ξ V V' P P') ↔
      SatisfiesCanonicalSimODE r ω τ ξ V U P V' U' P' := by
  rw [satisfiesMassSimODE_iff_coeff h2ω, satisfiesMomentumSimODE_iff_coeff h2ω,
    satisfiesEnergySimODE_iff_coeff hr h2ω, satisfiesCanonicalSimODE_def]
  set a := odeCoeffA ω τ
  set b := odeCoeffB r ω τ
  set c1 := odeCoeffC1 ω τ
  set c2 := odeCoeffC2 ω τ
  set c3 := odeCoeffC3 r ω τ
  set Δ := odeDet r ω τ ξ V P
  have hΔ_eq : Δ = a ^ 3 * ξ ^ 2 * V - b * P := rfl
  have h1_eq : odeDet1 r ω τ ξ V U P = -V * (c1 * a ^ 2 * ξ * V + c2 * a * U + (c3 / ξ) * P) := rfl
  have h2_eq : odeDet2 r ω τ ξ V U P = V * (c1 * b * P + c2 * a ^ 2 * ξ * U + c3 * a * P) := rfl
  have h3_eq : odeDet3 r ω τ ξ V U P =
      P * (c1 * a * b * ξ * V + c2 * b * U + c3 * a ^ 2 * ξ * V) := rfl
  constructor
  · rintro ⟨hm, hmom, he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_div_iff hΔ, hΔ_eq, h1_eq]
      field_simp [hξ]
      linear_combination a ^ 2 * ξ ^ 2 * V * hm + a * ξ * V * hmom + he
    · rw [eq_div_iff hΔ, hΔ_eq, h2_eq]
      linear_combination -(b * P * hm) - a ^ 2 * ξ * V * hmom - a * he
    · rw [eq_div_iff hΔ, hΔ_eq, h3_eq]
      linear_combination -(a * b * ξ * P * hm) - b * P * hmom - a ^ 2 * ξ * he
  · rintro ⟨hV', hU', hP'⟩
    rw [eq_div_iff hΔ] at hV' hU' hP'
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hΔ
      rw [mul_zero]
      calc Δ * (a * ξ * V' + U' + c1 * V)
          = a * ξ * (V' * Δ) + (U' * Δ) + Δ * (c1 * V) := by ring
        _ = a * ξ * odeDet1 r ω τ ξ V U P + odeDet2 r ω τ ξ V U P + Δ * (c1 * V) := by
            rw [hV', hU']
        _ = 0 := by rw [hΔ_eq, h1_eq, h2_eq]; field_simp [hξ]; ring
    · apply mul_left_cancel₀ hΔ
      rw [mul_zero]
      calc Δ * (-a * ξ * U' + P' + c2 * U)
          = -a * ξ * (U' * Δ) + (P' * Δ) + Δ * (c2 * U) := by ring
        _ = -a * ξ * odeDet2 r ω τ ξ V U P + odeDet3 r ω τ ξ V U P + Δ * (c2 * U) := by
            rw [hU', hP']
        _ = 0 := by rw [hΔ_eq, h2_eq, h3_eq]; ring
    · apply mul_left_cancel₀ hΔ
      rw [mul_zero]
      calc Δ * (-b * P * ξ * V' - a * V * ξ * P' + c3 * P * V)
          = -b * P * ξ * (V' * Δ) - a * V * ξ * (P' * Δ) + Δ * (c3 * P * V) := by ring
        _ = -b * P * ξ * odeDet1 r ω τ ξ V U P - a * V * ξ * odeDet3 r ω τ ξ V U P +
            Δ * (c3 * P * V) := by rw [hV', hP']
        _ = 0 := by rw [hΔ_eq, h1_eq, h3_eq]; field_simp [hξ]; ring

end CramerCanonicalForm

end Papers.arxiv_2401_05150
