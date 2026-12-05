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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Piston-Driven Shock Problem Setup and Governing Equations

Formalizes the governing planar Lagrangian hydrodynamics PDEs, polytropic ideal gas equation of
state, conservative total-energy balance, piston pressure boundary condition, initial power-law
density profile, and exact Eulerian-to-Lagrangian mass coordinate transformation from Section 2
and Section 4 of Menahem Krief, *Piston driven shock waves in non-homogeneous planar media*
(`arXiv:2401.05150v1`).

## Main declarations

- `IsAdmissibleMedium`, `exists_admissibleMedium`
- `adiabaticIndex`, `polytropicInternalEnergy`, `polytropic_eos_iff`
- `SatisfiesMassPDE`, `SatisfiesMomentumPDE`, `SatisfiesInternalEnergyPDE`,
  `SatisfiesTotalEnergyPDE`, `satisfiesTotalEnergyPDE_iff_satisfiesInternalEnergyPDE`
- `pistonPressure`, `initDensity`, `initSpecificVolume`, `lagrangianMass`,
  `integral_initDensity_eq_lagrangianMass`, `initEulerianPos`, `initLagrangianVol`,
  `lagrangianMass_initEulerianPos`, `initEulerianPos_lagrangianMass`,
  `initSpecificVolume_initEulerianPos_eq`

## Source correspondence

- `manuscript_tex.tex` (`arXiv:2401.05150v1`, Section 2 and Section 4):
  - Eqs. (2)–(5): `adiabaticIndex`, `polytropicInternalEnergy`, `SatisfiesMassPDE`,
    `SatisfiesMomentumPDE`, `SatisfiesInternalEnergyPDE`.
  - Eq. (22): `SatisfiesTotalEnergyPDE`,
    `satisfiesTotalEnergyPDE_iff_satisfiesInternalEnergyPDE`.
  - Eqs. (6)–(13): `pistonPressure`, `initDensity`, `initSpecificVolume`, `lagrangianMass`,
    `integral_initDensity_eq_lagrangianMass`, `initEulerianPos`, `initLagrangianVol`,
    `lagrangianMass_initEulerianPos`, `initEulerianPos_lagrangianMass`,
    `initSpecificVolume_initEulerianPos_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2401_05150

section Parameters

/-- Standing physical parameter admissibility for the planar piston-driven strong shock problem:
reduced adiabatic index $r = \gamma - 1 > 0$, initial density spatial exponent $\omega < 1$
(finite cumulative mass), piston pressure temporal exponent $\tau > -2$ (forward shock
propagation), initial reference specific volume $v_0 > 0$, and piston pressure scale $p_0 > 0$. -/
def IsAdmissibleMedium (r ω τ v₀ p₀ : ℝ) : Prop :=
  0 < r ∧ ω < 1 ∧ -2 < τ ∧ 0 < v₀ ∧ 0 < p₀

/-- Definitional unfolding of `IsAdmissibleMedium`. -/
theorem isAdmissibleMedium_def (r ω τ v₀ p₀ : ℝ) :
    IsAdmissibleMedium r ω τ v₀ p₀ = (0 < r ∧ ω < 1 ∧ -2 < τ ∧ 0 < v₀ ∧ 0 < p₀) := rfl

/-- Characterization of `IsAdmissibleMedium` as a conjunction of inequalities. -/
@[simp, grind =]
theorem isAdmissibleMedium_iff (r ω τ v₀ p₀ : ℝ) :
    IsAdmissibleMedium r ω τ v₀ p₀ ↔ 0 < r ∧ ω < 1 ∧ -2 < τ ∧ 0 < v₀ ∧ 0 < p₀ := Iff.rfl

theorem IsAdmissibleMedium.r_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < r := h.1

theorem IsAdmissibleMedium.omega_lt_one {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : ω < 1 := h.2.1

theorem IsAdmissibleMedium.neg_two_lt_tau {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : -2 < τ := h.2.2.1

theorem IsAdmissibleMedium.v₀_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < v₀ := h.2.2.2.1

theorem IsAdmissibleMedium.p₀_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < p₀ := h.2.2.2.2

theorem IsAdmissibleMedium.two_sub_omega_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < 2 - ω := by
  have := h.omega_lt_one; linarith

theorem IsAdmissibleMedium.two_add_tau_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < 2 + τ := by
  have := h.neg_two_lt_tau; linarith

theorem IsAdmissibleMedium.one_sub_omega_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < 1 - ω := by
  have := h.omega_lt_one; linarith

theorem IsAdmissibleMedium.r_add_one_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < r + 1 := by
  have := h.r_pos; linarith

theorem IsAdmissibleMedium.r_add_two_pos {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 0 < r + 2 := by
  have := h.r_pos; linarith

theorem IsAdmissibleMedium.r_ne_zero {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : r ≠ 0 := h.r_pos.ne'

theorem IsAdmissibleMedium.two_sub_omega_ne_zero {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 2 - ω ≠ 0 := h.two_sub_omega_pos.ne'

theorem IsAdmissibleMedium.two_add_tau_ne_zero {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 2 + τ ≠ 0 := h.two_add_tau_pos.ne'

theorem IsAdmissibleMedium.one_sub_omega_ne_zero {r ω τ v₀ p₀ : ℝ}
    (h : IsAdmissibleMedium r ω τ v₀ p₀) : 1 - ω ≠ 0 := h.one_sub_omega_pos.ne'

/-- Non-degenerate intended-domain witness matching $\gamma = 5/4$ ($r = 1/4$), $\omega = 1/2$,
$\tau = -9/20$, $v_0 = 1$, $p_0 = 1$. -/
theorem exists_admissibleMedium :
    ∃ r ω τ v₀ p₀ : ℝ, IsAdmissibleMedium r ω τ v₀ p₀ :=
  ⟨1 / 4, 1 / 2, -9 / 20, 1, 1, by norm_num [IsAdmissibleMedium]⟩

end Parameters

section HydrodynamicEquations

/-- Polytropic ideal gas adiabatic index $\gamma = r + 1$. -/
def adiabaticIndex (r : ℝ) : ℝ := r + 1

/-- Definitional unfolding of `adiabaticIndex`. -/
theorem adiabaticIndex_def (r : ℝ) : adiabaticIndex r = r + 1 := rfl

/-- Pointwise evaluation of `adiabaticIndex`. -/
@[simp, grind =]
theorem adiabaticIndex_apply (r : ℝ) : adiabaticIndex r = r + 1 := rfl

/-- Specific internal energy $e = \frac{pv}{r}$ of a polytropic ideal gas with $pv = re$. -/
noncomputable def polytropicInternalEnergy (r p v : ℝ) : ℝ := p * v / r

/-- Definitional unfolding of `polytropicInternalEnergy`. -/
theorem polytropicInternalEnergy_def (r p v : ℝ) :
    polytropicInternalEnergy r p v = p * v / r := rfl

/-- Pointwise evaluation of `polytropicInternalEnergy`. -/
@[simp, grind =]
theorem polytropicInternalEnergy_apply (r p v : ℝ) :
    polytropicInternalEnergy r p v = p * v / r := rfl

/-- Polytropic ideal gas equation of state $pv = re$ in terms of `polytropicInternalEnergy`. -/
theorem polytropic_eos_iff {r : ℝ} (hr : r ≠ 0) (p v e : ℝ) :
    p * v = r * e ↔ e = polytropicInternalEnergy r p v := by
  rw [polytropicInternalEnergy_apply, eq_div_iff hr, mul_comm e r]
  exact eq_comm

/-- Planar Lagrangian conservation of mass $\frac{\partial v}{\partial t} -
\frac{\partial u}{\partial m} = 0$ at $(m, t)$. -/
noncomputable def SatisfiesMassPDE (v u : ℝ → ℝ → ℝ) (m t : ℝ) : Prop :=
  deriv (fun s ↦ v m s) t - deriv (fun y ↦ u y t) m = 0

/-- Definitional unfolding of `SatisfiesMassPDE`. -/
theorem satisfiesMassPDE_def (v u : ℝ → ℝ → ℝ) (m t : ℝ) :
    SatisfiesMassPDE v u m t = (deriv (fun s ↦ v m s) t - deriv (fun y ↦ u y t) m = 0) := rfl

/-- Planar Lagrangian conservation of momentum $\frac{\partial u}{\partial t} +
\frac{\partial p}{\partial m} = 0$ at $(m, t)$. -/
noncomputable def SatisfiesMomentumPDE (u p : ℝ → ℝ → ℝ) (m t : ℝ) : Prop :=
  deriv (fun s ↦ u m s) t + deriv (fun y ↦ p y t) m = 0

/-- Definitional unfolding of `SatisfiesMomentumPDE`. -/
theorem satisfiesMomentumPDE_def (u p : ℝ → ℝ → ℝ) (m t : ℝ) :
    SatisfiesMomentumPDE u p m t = (deriv (fun s ↦ u m s) t + deriv (fun y ↦ p y t) m = 0) := rfl

/-- Planar Lagrangian internal energy balance $\frac{\partial e}{\partial t} +
p \frac{\partial v}{\partial t} = 0$ with $e = pv/r$ at $(m, t)$. -/
noncomputable def SatisfiesInternalEnergyPDE (r : ℝ) (v p : ℝ → ℝ → ℝ) (m t : ℝ) : Prop :=
  deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s)) t +
    p m t * deriv (fun s ↦ v m s) t = 0

/-- Definitional unfolding of `SatisfiesInternalEnergyPDE`. -/
theorem satisfiesInternalEnergyPDE_def (r : ℝ) (v p : ℝ → ℝ → ℝ) (m t : ℝ) :
    SatisfiesInternalEnergyPDE r v p m t =
      (deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s)) t +
        p m t * deriv (fun s ↦ v m s) t = 0) := rfl

/-- Planar Lagrangian conservative total-energy equation
$\frac{\partial}{\partial t}\left(\frac{pv}{r} + \frac{1}{2}u^2\right) +
\frac{\partial (pu)}{\partial m} = 0$ at $(m, t)$. -/
noncomputable def SatisfiesTotalEnergyPDE (r : ℝ) (v u p : ℝ → ℝ → ℝ) (m t : ℝ) : Prop :=
  deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s) + u m s ^ 2 / 2) t +
    deriv (fun y ↦ p y t * u y t) m = 0

/-- Definitional unfolding of `SatisfiesTotalEnergyPDE`. -/
theorem satisfiesTotalEnergyPDE_def (r : ℝ) (v u p : ℝ → ℝ → ℝ) (m t : ℝ) :
    SatisfiesTotalEnergyPDE r v u p m t =
      (deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s) + u m s ^ 2 / 2) t +
        deriv (fun y ↦ p y t * u y t) m = 0) := rfl

/-- For differentiable fields obeying the planar Lagrangian mass and momentum equations, the
conservative total-energy equation is equivalent to the internal-energy balance equation. -/
theorem satisfiesTotalEnergyPDE_iff_satisfiesInternalEnergyPDE {r m t : ℝ}
    {v u p : ℝ → ℝ → ℝ}
    (hv_t : DifferentiableAt ℝ (fun s ↦ v m s) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u m s) t)
    (hp_t : DifferentiableAt ℝ (fun s ↦ p m s) t)
    (hu_m : DifferentiableAt ℝ (fun y ↦ u y t) m)
    (hp_m : DifferentiableAt ℝ (fun y ↦ p y t) m)
    (hmass : SatisfiesMassPDE v u m t)
    (hmom : SatisfiesMomentumPDE u p m t) :
    SatisfiesTotalEnergyPDE r v u p m t ↔ SatisfiesInternalEnergyPDE r v p m t := by
  have he_t : DifferentiableAt ℝ (fun s ↦ polytropicInternalEnergy r (p m s) (v m s)) t := by
    unfold polytropicInternalEnergy
    exact (hp_t.mul hv_t).div_const r
  have hdt : deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s) + u m s ^ 2 / 2) t =
      deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s)) t +
        u m t * deriv (fun s ↦ u m s) t := by
    have h1 : HasDerivAt (fun s ↦ u m s ^ 2 / 2) ((2 * u m t ^ 1 * deriv (fun s ↦ u m s) t) / 2)
        t := (hu_t.hasDerivAt.pow 2).div_const 2
    have hsum : HasDerivAt (fun s ↦ polytropicInternalEnergy r (p m s) (v m s) + u m s ^ 2 / 2)
        (deriv (fun s ↦ polytropicInternalEnergy r (p m s) (v m s)) t +
          (2 * u m t ^ 1 * deriv (fun s ↦ u m s) t) / 2) t := he_t.hasDerivAt.add h1
    rw [hsum.deriv]
    ring
  have hdm : deriv (fun y ↦ p y t * u y t) m =
      deriv (fun y ↦ p y t) m * u m t + p m t * deriv (fun y ↦ u y t) m :=
    (hp_m.hasDerivAt.mul hu_m.hasDerivAt).deriv
  have hmass_eq : deriv (fun y ↦ u y t) m = deriv (fun s ↦ v m s) t :=
    (sub_eq_zero.mp hmass).symm
  have hmom_eq : deriv (fun y ↦ p y t) m = -deriv (fun s ↦ u m s) t :=
    eq_neg_of_add_eq_zero_right hmom
  rw [satisfiesTotalEnergyPDE_def, satisfiesInternalEnergyPDE_def, hdt, hdm, hmass_eq, hmom_eq]
  constructor <;> intro h <;> linarith

end HydrodynamicEquations

section InitialAndBoundaryConditions

/-- Time-dependent piston pressure boundary load $p(m = 0, t) = p_0 t^\tau$. -/
noncomputable def pistonPressure (p₀ τ t : ℝ) : ℝ := p₀ * t ^ τ

/-- Definitional unfolding of `pistonPressure`. -/
theorem pistonPressure_def (p₀ τ t : ℝ) : pistonPressure p₀ τ t = p₀ * t ^ τ := rfl

/-- Pointwise evaluation of `pistonPressure`. -/
@[simp, grind =]
theorem pistonPressure_apply (p₀ τ t : ℝ) : pistonPressure p₀ τ t = p₀ * t ^ τ := rfl

/-- Initial spatial power-law density profile $\rho(x, t=0) = \rho_0 x^{-\omega}$. -/
noncomputable def initDensity (ρ₀ ω x : ℝ) : ℝ := ρ₀ * x ^ (-ω)

/-- Definitional unfolding of `initDensity`. -/
theorem initDensity_def (ρ₀ ω x : ℝ) : initDensity ρ₀ ω x = ρ₀ * x ^ (-ω) := rfl

/-- Pointwise evaluation of `initDensity`. -/
@[simp, grind =]
theorem initDensity_apply (ρ₀ ω x : ℝ) : initDensity ρ₀ ω x = ρ₀ * x ^ (-ω) := rfl

/-- Initial spatial specific volume profile $v(x, t=0) = v_0 x^\omega$. -/
noncomputable def initSpecificVolume (v₀ ω x : ℝ) : ℝ := v₀ * x ^ ω

/-- Definitional unfolding of `initSpecificVolume`. -/
theorem initSpecificVolume_def (v₀ ω x : ℝ) :
    initSpecificVolume v₀ ω x = v₀ * x ^ ω := rfl

/-- Pointwise evaluation of `initSpecificVolume`. -/
@[simp, grind =]
theorem initSpecificVolume_apply (v₀ ω x : ℝ) :
    initSpecificVolume v₀ ω x = v₀ * x ^ ω := rfl

/-- Reciprocal relation $v(x, 0) = 1 / \rho(x, 0)$ with $v_0 = 1 / \rho_0$ for $x \ge 0$. -/
theorem initSpecificVolume_eq_inv_initDensity {x : ℝ} (v₀ ω : ℝ) (hx : 0 ≤ x) :
    initSpecificVolume v₀ ω x = (initDensity v₀⁻¹ ω x)⁻¹ := by
  rw [initSpecificVolume_apply, initDensity_apply, mul_inv, inv_inv, Real.rpow_neg hx, inv_inv]

/-- Initial Lagrangian mass coordinate $m(x, t=0) = \frac{1}{v_0} \frac{x^{1-\omega}}{1-\omega}$
for $\omega < 1$. -/
noncomputable def lagrangianMass (v₀ ω x : ℝ) : ℝ :=
  (v₀ * (1 - ω))⁻¹ * x ^ (1 - ω)

/-- Definitional unfolding of `lagrangianMass`. -/
theorem lagrangianMass_def (v₀ ω x : ℝ) :
    lagrangianMass v₀ ω x = (v₀ * (1 - ω))⁻¹ * x ^ (1 - ω) := rfl

/-- Pointwise evaluation of `lagrangianMass`. -/
@[simp, grind =]
theorem lagrangianMass_apply (v₀ ω x : ℝ) :
    lagrangianMass v₀ ω x = (v₀ * (1 - ω))⁻¹ * x ^ (1 - ω) := rfl

/-- Exact cumulative mass integral $m(x, 0) = \int_0^x v_0^{-1} (x')^{-\omega}\, dx' =
\frac{1}{v_0}\frac{x^{1-\omega}}{1-\omega}$ for $\omega < 1$. -/
theorem integral_initDensity_eq_lagrangianMass {ω : ℝ} (v₀ x : ℝ) (hω : ω < 1) :
    (∫ x' in (0 : ℝ)..x, initDensity v₀⁻¹ ω x') = lagrangianMass v₀ ω x := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hsub : -ω + 1 = 1 - ω := by ring
  have h_eq : (fun x' ↦ initDensity v₀⁻¹ ω x') = fun x' ↦ v₀⁻¹ * x' ^ (-ω) := rfl
  rw [h_eq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < -ω)), hsub, Real.zero_rpow h1ω.ne', sub_zero,
    lagrangianMass_apply, mul_inv]
  ring

/-- Initial Eulerian position $x(m, t=0) = [v_0 (1 - \omega) m]^{\frac{1}{1-\omega}}$ as a
function of the Lagrangian mass coordinate $m \ge 0$. -/
noncomputable def initEulerianPos (v₀ ω m : ℝ) : ℝ :=
  (v₀ * (1 - ω) * m) ^ (1 - ω)⁻¹

/-- Definitional unfolding of `initEulerianPos`. -/
theorem initEulerianPos_def (v₀ ω m : ℝ) :
    initEulerianPos v₀ ω m = (v₀ * (1 - ω) * m) ^ (1 - ω)⁻¹ := rfl

/-- Pointwise evaluation of `initEulerianPos`. -/
@[simp, grind =]
theorem initEulerianPos_apply (v₀ ω m : ℝ) :
    initEulerianPos v₀ ω m = (v₀ * (1 - ω) * m) ^ (1 - ω)⁻¹ := rfl

/-- Left inverse identity $m(x(m, 0), 0) = m$ for $v_0 > 0$, $\omega < 1$, and $m \ge 0$. -/
theorem lagrangianMass_initEulerianPos {v₀ ω m : ℝ} (hv₀ : 0 < v₀) (hω : ω < 1) (hm : 0 ≤ m) :
    lagrangianMass v₀ ω (initEulerianPos v₀ ω m) = m := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hbase : 0 ≤ v₀ * (1 - ω) * m := mul_nonneg (mul_nonneg hv₀.le h1ω.le) hm
  rw [lagrangianMass_apply, initEulerianPos_apply, ← Real.rpow_mul hbase,
    inv_mul_cancel₀ h1ω.ne', Real.rpow_one, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hv₀.ne' h1ω.ne'), one_mul]

/-- Right inverse identity $x(m(x, 0), 0) = x$ for $v_0 > 0$, $\omega < 1$, and $x \ge 0$. -/
theorem initEulerianPos_lagrangianMass {v₀ ω x : ℝ} (hv₀ : 0 < v₀) (hω : ω < 1) (hx : 0 ≤ x) :
    initEulerianPos v₀ ω (lagrangianMass v₀ ω x) = x := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hprod : v₀ * (1 - ω) ≠ 0 := mul_ne_zero hv₀.ne' h1ω.ne'
  rw [initEulerianPos_apply, lagrangianMass_apply, ← mul_assoc, mul_inv_cancel₀ hprod, one_mul,
    ← Real.rpow_mul hx, mul_inv_cancel₀ h1ω.ne', Real.rpow_one]

/-- Initial specific volume in Lagrangian mass coordinates
$v(m, t=0) = v_0^{\frac{1}{1-\omega}} [(1 - \omega) m]^{\frac{\omega}{1-\omega}}$. -/
noncomputable def initLagrangianVol (v₀ ω m : ℝ) : ℝ :=
  v₀ ^ (1 - ω)⁻¹ * ((1 - ω) * m) ^ (ω / (1 - ω))

/-- Definitional unfolding of `initLagrangianVol`. -/
theorem initLagrangianVol_def (v₀ ω m : ℝ) :
    initLagrangianVol v₀ ω m = v₀ ^ (1 - ω)⁻¹ * ((1 - ω) * m) ^ (ω / (1 - ω)) := rfl

/-- Pointwise evaluation of `initLagrangianVol`. -/
@[simp, grind =]
theorem initLagrangianVol_apply (v₀ ω m : ℝ) :
    initLagrangianVol v₀ ω m = v₀ ^ (1 - ω)⁻¹ * ((1 - ω) * m) ^ (ω / (1 - ω)) := rfl

/-- Agreement of the initial Eulerian and Lagrangian specific volume profiles:
$v_{\mathrm{init}}(x(m, 0)) = v_{\mathrm{init,Lag}}(m)$ for $v_0 > 0$, $\omega < 1$,
and $m \ge 0$. -/
theorem initSpecificVolume_initEulerianPos_eq {v₀ ω m : ℝ} (hv₀ : 0 < v₀) (hω : ω < 1)
    (hm : 0 ≤ m) :
    initSpecificVolume v₀ ω (initEulerianPos v₀ ω m) = initLagrangianVol v₀ ω m := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hm1 : 0 ≤ (1 - ω) * m := mul_nonneg h1ω.le hm
  rw [initSpecificVolume_apply, initEulerianPos_apply, initLagrangianVol_apply,
    mul_assoc v₀ (1 - ω) m, Real.mul_rpow hv₀.le hm1, Real.mul_rpow (Real.rpow_nonneg hv₀.le _)
      (Real.rpow_nonneg hm1 _), ← Real.rpow_mul hv₀.le, ← Real.rpow_mul hm1, ← mul_assoc,
    ← Real.rpow_one_add' hv₀.le (by
      have hsum : 1 + (1 - ω)⁻¹ * ω = (1 - ω)⁻¹ := by
        field_simp [h1ω.ne']; ring
      rw [hsum]
      exact inv_ne_zero h1ω.ne')]
  have he1 : 1 + (1 - ω)⁻¹ * ω = (1 - ω)⁻¹ := by
    field_simp [h1ω.ne']; ring
  have he2 : (1 - ω)⁻¹ * ω = ω / (1 - ω) := by ring
  rw [he1, he2]

end InitialAndBoundaryConditions

end Papers.arxiv_2401_05150
