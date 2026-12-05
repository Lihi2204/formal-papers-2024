module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pardeep Kumar, Benjamin Sanderse, Patricio
   I. Rosen Esquivel, R. A. W. M. Henkes, "A new temperature evolution equation that enforces
   thermodynamic vapour-liquid equilibrium in multiphase flows -- application to CO2 modeling",
   arXiv:2408.09164 (v1), https://arxiv.org/abs/2408.09164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09164.ReducedVLE
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Coupled Tank and Pipeline ODE Systems

Formalization of Section 3.4 (`paper/sections/reduced_vle.tex`, lines 180–229) of Kumar,
Sanderse, Rosen Esquivel, and Henkes (`arXiv:2408.09164v1`):

1. **Tank coupled ODE system**:
   substitution of $\frac{\mathrm{d}\rho}{\mathrm{d}t} = -\dot{m}/v$ and
   $\frac{\mathrm{d}(\rho e)}{\mathrm{d}t} = (\dot{Q} - \dot{m} h)/v$ (explicitly evaluated at
   `tankHeatTransfer` and `tankMassFlowRate` derived from a Helmholtz potential or EOS) into the
   temperature evolution equation, proving that `tankTemperatureRhs` equals
   $\frac{1}{v} (\dot{Q} - \dot{m} h + (\partial\psi/\partial\rho)_T \dot{m}) /
   (\partial\psi/\partial T)_\rho$, together with a trajectory theorem
   `hasDerivAt_tankTemperature_of_reducedVLE` on differentiable tank solutions.
2. **Pipeline kinetic and internal energy evolution**
(`\label{pipe:density}`–`\label{pipe:energy}`):
   exact chain-rule identity $\frac{\mathrm{d}}{\mathrm{d}t}\!\left(\frac{(\rho u)^2}{2\rho}\right)
   = u \frac{\mathrm{d}(\rho u)}{\mathrm{d}t} - \frac{1}{2} u^2 \frac{\mathrm{d}\rho}{\mathrm{d}t}$
   for non-zero density $\rho(t) \ne 0$, internal energy balance
   $\frac{\mathrm{d}(\rho e)}{\mathrm{d}t} = f_3 - u f_2 + \frac{1}{2} u^2 f_1$, and the
   resulting pipeline cell temperature evolution equation `pipeTemperatureRhs`.
3. **Time-continuous equivalence between conservative energy and postprocessed VLE energy**
   (`\label{pipe:total_energy_postprocessed}`, lines 220–228): proof that on an open time
   interval where $\rho(t) \ne 0$, $(\partial\psi/\partial T)_\rho \ne 0$, and the mass and
   momentum ODEs hold, the conservative total-energy equation
   $\frac{\mathrm{d}(\rho E)}{\mathrm{d}t} = f_3$ together with the algebraic closure
   $\rho E = \psi(\rho, T) + \frac{1}{2}\rho u^2$ is equivalent to solving the temperature
   evolution equation `pipeTemperatureRhs` alongside the same algebraic closure.

## Main declarations

- `Papers.arxiv_2408_09164.tankTemperatureRhs`,
  `Papers.arxiv_2408_09164.tankTemperatureRhs_eq_temperatureEvolutionRhs`,
  `Papers.arxiv_2408_09164.tankReducedOdeRhs`,
  `Papers.arxiv_2408_09164.tankSystemReducedOdeRhs`,
  `Papers.arxiv_2408_09164.hasDerivAt_tankTemperature_of_reducedVLE`: tank coupled ODE system
  wired to `tankHeatTransfer` and `tankMassFlowRate` and trajectory derivation.
- `Papers.arxiv_2408_09164.hasDerivAt_kineticEnergy`,
  `Papers.arxiv_2408_09164.hasDerivAt_internalEnergy_of_total_kinetic`,
  `Papers.arxiv_2408_09164.pipeInternalEnergyRhs`,
  `Papers.arxiv_2408_09164.pipeTemperatureRhs`,
  `Papers.arxiv_2408_09164.pipeReducedOdeRhs`,
  `Papers.arxiv_2408_09164.pipePostprocessedTotalEnergy`: pipeline kinetic-energy
  differentiation and temperature evolution right-hand side.
- `Papers.arxiv_2408_09164.pipe_energy_eq_rhs_of_temperature_ode`,
  `Papers.arxiv_2408_09164.pipe_continuous_equivalence`: time-continuous equivalence between
  the conservative total-energy formulation and the postprocessed temperature-ODE formulation.

## Source correspondence

Source file: `paper/sections/reduced_vle.tex` (`arXiv:2408.09164v1`):

- Tank ODE: `tankTemperatureRhs`,
  `tankTemperatureRhs_eq_temperatureEvolutionRhs`, `tankReducedOdeRhs`,
  `tankSystemReducedOdeRhs`, `hasDerivAt_tankTemperature_of_reducedVLE`.
- Kinetic and internal energy (`\label{pipe:kinetic-energy}`, lines 201–208):
  `hasDerivAt_kineticEnergy`, `hasDerivAt_internalEnergy_of_total_kinetic`, `pipeInternalEnergyRhs`.
- Pipe temperature ODE:
  `pipeTemperatureRhs`, `pipeTemperatureRhs_eq_temperatureEvolutionRhs`, `pipeReducedOdeRhs`.
- Postprocessed total energy and continuous equivalence (`\label{pipe:total_energy_postprocessed}`,
  lines 222–228): `pipePostprocessedTotalEnergy`, `pipe_energy_eq_rhs_of_temperature_ode`,
  `pipe_continuous_equivalence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09164

/-! ### Coupled Tank Temperature Evolution System -/

section TankCoupledODE

/-- Right-hand side of the tank temperature evolution ODE:
$\frac{\mathrm{d}T}{\mathrm{d}t} = \frac{1}{v}\left(\dot{Q}(T) - \dot{m}(\rho, T) h(\rho, T) +
\left(\frac{\partial \psi}{\partial \rho}\right)_T \dot{m}(\rho, T)\right) \Big/
\left(\frac{\partial \psi}{\partial T}\right)_\rho$. -/
noncomputable def tankTemperatureRhs (v Qdot mdot h dψdρ dψdT : ℝ) : ℝ :=
  (1 / v) * (Qdot - mdot * h + dψdρ * mdot) / dψdT

/-- Unfolding formula for `tankTemperatureRhs`. -/
lemma tankTemperatureRhs_def (v Qdot mdot h dψdρ dψdT : ℝ) :
    tankTemperatureRhs v Qdot mdot h dψdρ dψdT =
      (1 / v) * (Qdot - mdot * h + dψdρ * mdot) / dψdT :=
  rfl

/-- Substitution of the tank density and energy balances into the general
temperature evolution equation `temperatureEvolutionRhs` yields
`tankTemperatureRhs`. -/
theorem tankTemperatureRhs_eq_temperatureEvolutionRhs (v Qdot mdot h dψdρ dψdT : ℝ) :
    temperatureEvolutionRhs (tankEnergyRhs v Qdot mdot h) (-mdot / v) dψdρ dψdT =
      tankTemperatureRhs v Qdot mdot h dψdρ dψdT := by
  rw [temperatureEvolutionRhs_def, tankEnergyRhs_def, tankTemperatureRhs_def]
  ring

/-- Combined two-component tank ODE right-hand side for $U = [\rho, T]^{\mathsf{T}}$
(`\label{sec:ode_approach}`, lines 69–73). -/
noncomputable def tankReducedOdeRhs (v Qdot mdot h dψdρ dψdT : ℝ) : Fin 2 → ℝ :=
  (1 / v) • ![-mdot, (Qdot - mdot * h + dψdρ * mdot) / dψdT]

/-- Unfolding formula for `tankReducedOdeRhs`. -/
lemma tankReducedOdeRhs_def (v Qdot mdot h dψdρ dψdT : ℝ) :
    tankReducedOdeRhs v Qdot mdot h dψdρ dψdT =
      (1 / v) • ![-mdot, (Qdot - mdot * h + dψdρ * mdot) / dψdT] :=
  rfl

/-- Component evaluations of `tankReducedOdeRhs`. -/
@[simp, grind =]
lemma tankReducedOdeRhs_zero (v Qdot mdot h dψdρ dψdT : ℝ) :
    tankReducedOdeRhs v Qdot mdot h dψdρ dψdT 0 = -mdot / v := by
  simp [tankReducedOdeRhs_def, Pi.smul_apply, smul_eq_mul]
  ring

@[simp, grind =]
lemma tankReducedOdeRhs_one (v Qdot mdot h dψdρ dψdT : ℝ) :
    tankReducedOdeRhs v Qdot mdot h dψdρ dψdT 1 =
      tankTemperatureRhs v Qdot mdot h dψdρ dψdT := by
  simp [tankReducedOdeRhs_def, tankTemperatureRhs_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Coupled tank reduced ODE right-hand side evaluated directly from tank physical parameters
$(v, \eta, A, T_{\mathrm{amb}}, K_v, p_{\mathrm{amb}})$ and EOS functions $(p, h)$ via
`tankHeatTransfer` and `tankMassFlowRate`. -/
noncomputable def tankSystemReducedOdeRhs (v η A Tamb Kv pamb : ℝ)
    (p h : ℝ → ℝ → ℝ) (ρ T dψdρ dψdT : ℝ) : Fin 2 → ℝ :=
  let Qdot := tankHeatTransfer η A Tamb T
  let mdot := tankMassFlowRate Kv ρ (p ρ T) pamb
  tankReducedOdeRhs v Qdot mdot (h ρ T) dψdρ dψdT

/-- Unfolding formula for `tankSystemReducedOdeRhs`. -/
lemma tankSystemReducedOdeRhs_def (v η A Tamb Kv pamb : ℝ)
    (p h : ℝ → ℝ → ℝ) (ρ T dψdρ dψdT : ℝ) :
    tankSystemReducedOdeRhs v η A Tamb Kv pamb p h ρ T dψdρ dψdT =
      tankReducedOdeRhs v (tankHeatTransfer η A Tamb T)
        (tankMassFlowRate Kv ρ (p ρ T) pamb) (h ρ T) dψdρ dψdT :=
  rfl

/-- **Tank Temperature ODE Derivation**:
if a differentiable tank trajectory $(\rho(t), (\rho e)(t), T(t))$ satisfies the tank mass and
energy equations with constitutive rates `tankHeatTransfer` and
`tankMassFlowRate` as well as the reduced VLE constraint $\psi(\rho(s), T(s)) = (\rho e)(s)$
near $t$, and $(\partial\psi/\partial T)_\rho \ne 0$, then $T'(t)$ satisfies
`tankTemperatureRhs` (`\label{tank:temperature}`, `tankSystemReducedOdeRhs ... 1`). -/
theorem hasDerivAt_tankTemperature_of_reducedVLE {ψ : ℝ × ℝ → ℝ} {p h : ℝ → ℝ → ℝ}
    {ρ ρe T : ℝ → ℝ} {v η A Tamb Kv pamb t dTdt dψdρ dψdT : ℝ} (hψT : dψdT ≠ 0)
    (hψ : HasFDerivAt ψ
      (dψdρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t, T t))
    (hρ : HasDerivAt ρ (-tankMassFlowRate Kv (ρ t) (p (ρ t) (T t)) pamb / v) t)
    (hρe : HasDerivAt ρe
      (tankEnergyRhs v (tankHeatTransfer η A Tamb (T t))
        (tankMassFlowRate Kv (ρ t) (p (ρ t) (T t)) pamb) (h (ρ t) (T t))) t)
    (hT : HasDerivAt T dTdt t)
    (heq : ∀ᶠ s in nhds t, ψ (ρ s, T s) = ρe s) :
    dTdt = tankSystemReducedOdeRhs v η A Tamb Kv pamb p h (ρ t) (T t) dψdρ dψdT 1 := by
  have hode := hasDerivAt_temperatureEvolution_of_reducedVLE hψT hψ hρ hρe hT heq
  rw [tankSystemReducedOdeRhs_def, tankReducedOdeRhs_one,
    ← tankTemperatureRhs_eq_temperatureEvolutionRhs]
  exact hode

end TankCoupledODE

/-! ### Coupled Pipeline Temperature Evolution System -/

section PipeCoupledODE

/-- **Kinetic Energy Evolution Identity**:
for any differentiable density $\rho$ with $\rho(t) \ne 0$ and momentum $m = \rho u$, the
specific kinetic energy density $\frac{(\rho u)^2}{2\rho}$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}\!\left(\frac{(\rho u)^2}{2\rho}\right) =
u \frac{\mathrm{d}(\rho u)}{\mathrm{d}t} - \frac{1}{2} u^2 \frac{\mathrm{d}\rho}{\mathrm{d}t}$,
where $u = m(t) / \rho(t)$. -/
theorem hasDerivAt_kineticEnergy {ρ m : ℝ → ℝ} {t dρdt dmdt : ℝ} (hρ_ne : ρ t ≠ 0)
    (hρ : HasDerivAt ρ dρdt t) (hm : HasDerivAt m dmdt t) :
    let u := m t / ρ t
    HasDerivAt (fun s ↦ m s ^ 2 / (2 * ρ s)) (u * dmdt - (1 / 2) * u ^ 2 * dρdt) t := by
  dsimp only
  have hnum : HasDerivAt (fun s ↦ m s ^ 2) (2 * m t * dmdt) t := by
    have hmul := hm.mul hm
    have hfun : m * m = fun s ↦ m s ^ 2 := by
      ext s
      simp [pow_two]
    have hval : dmdt * m t + m t * dmdt = 2 * m t * dmdt := by ring
    rwa [hfun, hval] at hmul
  have hden : HasDerivAt (fun s ↦ 2 * ρ s) (2 * dρdt) t := hρ.const_mul 2
  have hden_ne : 2 * ρ t ≠ 0 := mul_ne_zero two_ne_zero hρ_ne
  have hdiv : HasDerivAt (fun s ↦ m s ^ 2 / (2 * ρ s))
      ((2 * m t * dmdt * (2 * ρ t) - m t ^ 2 * (2 * dρdt)) / (2 * ρ t) ^ 2) t :=
    HasDerivAt.div hnum hden hden_ne
  have hval : (2 * m t * dmdt * (2 * ρ t) - m t ^ 2 * (2 * dρdt)) / (2 * ρ t) ^ 2 =
      (m t / ρ t) * dmdt - (1 / 2) * (m t / ρ t) ^ 2 * dρdt := by
    field_simp [hρ_ne]
  rwa [hval] at hdiv

/-- **Internal Energy Evolution Identity** (`\label{reduced_vle}` / `reduced_vle.tex` lines
205–208): subtracting kinetic energy evolution from total energy evolution yields
$\frac{\mathrm{d}(\rho e)}{\mathrm{d}t} = \frac{\mathrm{d}(\rho E)}{\mathrm{d}t} -
u \frac{\mathrm{d}(\rho u)}{\mathrm{d}t} + \frac{1}{2} u^2 \frac{\mathrm{d}\rho}{\mathrm{d}t}$
where $\rho e = \rho E - (\rho u)^2 / (2\rho)$. -/
theorem hasDerivAt_internalEnergy_of_total_kinetic {ρ m ρE : ℝ → ℝ}
    {t dρdt dmdt dρEdt : ℝ} (hρ_ne : ρ t ≠ 0)
    (hρ : HasDerivAt ρ dρdt t) (hm : HasDerivAt m dmdt t) (hρE : HasDerivAt ρE dρEdt t) :
    let u := m t / ρ t
    HasDerivAt (fun s ↦ ρE s - m s ^ 2 / (2 * ρ s))
      (dρEdt - u * dmdt + (1 / 2) * u ^ 2 * dρdt) t := by
  dsimp only
  have hkin := hasDerivAt_kineticEnergy hρ_ne hρ hm
  have hsub := hρE.sub hkin
  have hval : dρEdt - ((m t / ρ t) * dmdt - 1 / 2 * (m t / ρ t) ^ 2 * dρdt) =
      dρEdt - (m t / ρ t) * dmdt + (1 / 2) * (m t / ρ t) ^ 2 * dρdt := by
    ring
  rwa [hval] at hsub

/-- Internal energy time-derivative implied by pipeline mass, momentum, and total-energy
rates $(f_1, f_2, f_3)$ at velocity $u$: $f_3 - u f_2 + \frac{1}{2} u^2 f_1$. -/
noncomputable def pipeInternalEnergyRhs (u f1 f2 f3 : ℝ) : ℝ :=
  f3 - u * f2 + (1 / 2) * u ^ 2 * f1

/-- Unfolding formula for `pipeInternalEnergyRhs`. -/
lemma pipeInternalEnergyRhs_def (u f1 f2 f3 : ℝ) :
    pipeInternalEnergyRhs u f1 f2 f3 = f3 - u * f2 + (1 / 2) * u ^ 2 * f1 :=
  rfl

/-- Pipeline cell temperature evolution right-hand side:
$\frac{\mathrm{d}T}{\mathrm{d}t} = \left(f_3 - u f_2 + \frac{1}{2} u^2 f_1 -
\left(\frac{\partial \psi}{\partial \rho}\right)_T f_1\right) \Big/
\left(\frac{\partial \psi}{\partial T}\right)_\rho$. -/
noncomputable def pipeTemperatureRhs (u f1 f2 f3 dψdρ dψdT : ℝ) : ℝ :=
  (f3 - u * f2 + (1 / 2) * u ^ 2 * f1 - dψdρ * f1) / dψdT

/-- Unfolding formula for `pipeTemperatureRhs`. -/
lemma pipeTemperatureRhs_def (u f1 f2 f3 dψdρ dψdT : ℝ) :
    pipeTemperatureRhs u f1 f2 f3 dψdρ dψdT =
      (f3 - u * f2 + (1 / 2) * u ^ 2 * f1 - dψdρ * f1) / dψdT :=
  rfl

/-- Agreement between `pipeTemperatureRhs` and `temperatureEvolutionRhs` evaluated at
`pipeInternalEnergyRhs`. -/
theorem pipeTemperatureRhs_eq_temperatureEvolutionRhs (u f1 f2 f3 dψdρ dψdT : ℝ) :
    temperatureEvolutionRhs (pipeInternalEnergyRhs u f1 f2 f3) f1 dψdρ dψdT =
      pipeTemperatureRhs u f1 f2 f3 dψdρ dψdT := by
  rw [temperatureEvolutionRhs_def, pipeInternalEnergyRhs_def, pipeTemperatureRhs_def]

/-- Three-component pipeline cell ODE right-hand side for $U_i = [\rho_i, (\rho u)_i, T_i]$
(`\label{sec:ode_approach}`, lines 61–65). -/
noncomputable def pipeReducedOdeRhs (u f1 f2 f3 dψdρ dψdT : ℝ) : Fin 3 → ℝ :=
  ![f1, f2, pipeTemperatureRhs u f1 f2 f3 dψdρ dψdT]

/-- Unfolding formula for `pipeReducedOdeRhs`. -/
lemma pipeReducedOdeRhs_def (u f1 f2 f3 dψdρ dψdT : ℝ) :
    pipeReducedOdeRhs u f1 f2 f3 dψdρ dψdT =
      ![f1, f2, pipeTemperatureRhs u f1 f2 f3 dψdρ dψdT] :=
  rfl

/-- Postprocessed total energy per unit volume:
$\rho E = \psi(\rho, T) + \frac{1}{2} \rho u^2 = \psi(\rho, T) +
\frac{(\rho u)^2}{2\rho}$. -/
noncomputable def pipePostprocessedTotalEnergy (ψval ρ m : ℝ) : ℝ :=
  ψval + m ^ 2 / (2 * ρ)

/-- Unfolding formula for `pipePostprocessedTotalEnergy`. -/
lemma pipePostprocessedTotalEnergy_def (ψval ρ m : ℝ) :
    pipePostprocessedTotalEnergy ψval ρ m = ψval + m ^ 2 / (2 * ρ) :=
  rfl

/-- Equivalence of `pipePostprocessedTotalEnergy` with $\psi(\rho, T) + \frac{1}{2}\rho u^2$
for `m = ρ * u` and nonzero `ρ ≠ 0`. -/
theorem pipePostprocessedTotalEnergy_eq (ψval : ℝ) {ρ : ℝ} (u : ℝ) (hρ : ρ ≠ 0) :
    pipePostprocessedTotalEnergy ψval ρ (ρ * u) = ψval + (1 / 2) * ρ * u ^ 2 := by
  rw [pipePostprocessedTotalEnergy_def]
  have hmul : (ρ * u) ^ 2 / (2 * ρ) = (1 / 2) * ρ * u ^ 2 := by
    field_simp [hρ]
  rw [hmul]

/-- **Forward Reconstruction of Conservative Energy Balance**: along any differentiable trajectory
$(\rho, \rho u, T)$ with $\rho(t) \ne 0$, $(\partial\psi/\partial T)_\rho \ne 0$,
$\rho' = f_1$, $(\rho u)' = f_2$, and $T'$ solving the pipeline temperature evolution equation
`pipeTemperatureRhs`, the postprocessed total energy $\rho E = \psi(\rho, T) +
(\rho u)^2 / (2\rho)$ has derivative $f_3$, i.e. satisfies the conservative energy balance. -/
theorem pipe_energy_eq_rhs_of_temperature_ode {ψ : ℝ × ℝ → ℝ} {ρ m T : ℝ → ℝ}
    {t f1 f2 f3 dTdt dψdρ dψdT : ℝ} (hρ_ne : ρ t ≠ 0) (hψT : dψdT ≠ 0)
    (hψ : HasFDerivAt ψ
      (dψdρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t, T t))
    (hρ : HasDerivAt ρ f1 t) (hm : HasDerivAt m f2 t) (hT : HasDerivAt T dTdt t)
    (hode : dTdt = pipeTemperatureRhs (m t / ρ t) f1 f2 f3 dψdρ dψdT) :
    HasDerivAt (fun s ↦ pipePostprocessedTotalEnergy (ψ (ρ s, T s)) (ρ s) (m s)) f3 t := by
  have hψt := hasDerivAt_comp_reducedVLE hψ hρ hT
  have hkin := hasDerivAt_kineticEnergy hρ_ne hρ hm
  have hsum := hψt.add hkin
  have hfun : ((fun s ↦ ψ (ρ s, T s)) + fun s ↦ m s ^ 2 / (2 * ρ s)) =
      fun s ↦ pipePostprocessedTotalEnergy (ψ (ρ s, T s)) (ρ s) (m s) := rfl
  have hval : (dψdρ * f1 + dψdT * dTdt) +
      ((m t / ρ t) * f2 - (1 / 2) * (m t / ρ t) ^ 2 * f1) = f3 := by
    have hmul : dψdT * dTdt =
        f3 - (m t / ρ t) * f2 + (1 / 2) * (m t / ρ t) ^ 2 * f1 - dψdρ * f1 := by
      rw [hode, pipeTemperatureRhs_def, mul_div_cancel₀ _ hψT]
    linarith
  rwa [hfun, hval] at hsum

/-- **Time-Continuous Equivalence Theorem** (`reduced_vle.tex`, lines 222–228):
on an open time interval $(a, b)$ where $\rho(t) \ne 0$, $(\partial\psi/\partial T)_\rho \ne 0$,
$\rho' = f_1$, and $(\rho u)' = f_2$, solving the conservative energy equation
$(\rho E)' = f_3$ together with the algebraic closure
$\rho E = \psi(\rho, T) + (\rho u)^2 / (2\rho)$ is equivalent to solving the temperature
evolution ODE `pipeTemperatureRhs` together with the same algebraic closure. -/
theorem pipe_continuous_equivalence {ψ : ℝ × ℝ → ℝ} {ρ m ρE T f1 f2 f3 dψdρ dψdT : ℝ → ℝ}
    {a b : ℝ}
    (hρ_ne : ∀ t ∈ Set.Ioo a b, ρ t ≠ 0)
    (hψT : ∀ t ∈ Set.Ioo a b, dψdT t ≠ 0)
    (hψ : ∀ t ∈ Set.Ioo a b, HasFDerivAt ψ
      (dψdρ t • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT t • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t, T t))
    (hρ : ∀ t ∈ Set.Ioo a b, HasDerivAt ρ (f1 t) t)
    (hm : ∀ t ∈ Set.Ioo a b, HasDerivAt m (f2 t) t)
    (hρE_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ρE t)
    (hT_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ T t) :
    ((∀ t ∈ Set.Ioo a b, HasDerivAt ρE (f3 t) t) ∧
      (∀ t ∈ Set.Ioo a b, ρE t = pipePostprocessedTotalEnergy (ψ (ρ t, T t)) (ρ t) (m t))) ↔
      ((∀ t ∈ Set.Ioo a b, HasDerivAt T
        (pipeTemperatureRhs (m t / ρ t) (f1 t) (f2 t) (f3 t) (dψdρ t) (dψdT t)) t) ∧
       (∀ t ∈ Set.Ioo a b, ρE t = pipePostprocessedTotalEnergy (ψ (ρ t, T t)) (ρ t) (m t))) := by
  constructor
  · rintro ⟨hρE_ode, hclosure⟩
    refine ⟨fun t ht ↦ ?_, hclosure⟩
    let ρe : ℝ → ℝ := fun s ↦ ρE s - m s ^ 2 / (2 * ρ s)
    have hρe_deriv : ∀ s ∈ Set.Ioo a b,
        HasDerivAt ρe (pipeInternalEnergyRhs (m s / ρ s) (f1 s) (f2 s) (f3 s)) s := by
      intro s hs
      simpa [ρe, pipeInternalEnergyRhs_def] using
        hasDerivAt_internalEnergy_of_total_kinetic (hρ_ne s hs) (hρ s hs) (hm s hs) (hρE_ode s hs)
    have hT_deriv : HasDerivAt T (deriv T t) t := (hT_diff t ht).hasDerivAt
    have heq_on : Set.EqOn (fun s ↦ ψ (ρ s, T s)) ρe (Set.Ioo a b) := by
      intro s hs
      have hsE := hclosure s hs
      rw [pipePostprocessedTotalEnergy_def] at hsE
      dsimp only [ρe]
      linarith
    have hcomp_at : HasDerivAt (fun s ↦ ψ (ρ s, T s)) (dψdρ t * f1 t + dψdT t * deriv T t) t :=
      hasDerivAt_comp_reducedVLE (hψ t ht) (hρ t ht) hT_deriv
    have hρe_on : HasDerivWithinAt ρe
        (pipeInternalEnergyRhs (m t / ρ t) (f1 t) (f2 t) (f3 t)) (Set.Ioo a b) t :=
      (hρe_deriv t ht).hasDerivWithinAt
    have hcongr : HasDerivWithinAt (fun s ↦ ψ (ρ s, T s))
        (pipeInternalEnergyRhs (m t / ρ t) (f1 t) (f2 t) (f3 t)) (Set.Ioo a b) t :=
      hρe_on.congr heq_on (heq_on ht)
    have hcongr_at : HasDerivAt (fun s ↦ ψ (ρ s, T s))
        (pipeInternalEnergyRhs (m t / ρ t) (f1 t) (f2 t) (f3 t)) t :=
      hcongr.hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hderivEq : dψdρ t * f1 t + dψdT t * deriv T t =
        pipeInternalEnergyRhs (m t / ρ t) (f1 t) (f2 t) (f3 t) :=
      hcomp_at.unique hcongr_at
    have hdt : deriv T t =
        pipeTemperatureRhs (m t / ρ t) (f1 t) (f2 t) (f3 t) (dψdρ t) (dψdT t) := by
      rw [pipeTemperatureRhs_def, ← pipeInternalEnergyRhs_def, eq_div_iff (hψT t ht)]
      linarith
    rwa [hdt] at hT_deriv
  · rintro ⟨hT_ode, hclosure⟩
    refine ⟨fun t ht ↦ ?_, hclosure⟩
    have hpost : HasDerivAt
        (fun s ↦ pipePostprocessedTotalEnergy (ψ (ρ s, T s)) (ρ s) (m s)) (f3 t) t :=
      pipe_energy_eq_rhs_of_temperature_ode (hρ_ne t ht) (hψT t ht) (hψ t ht)
        (hρ t ht) (hm t ht) (hT_ode t ht) rfl
    have heq_on : Set.EqOn ρE
        (fun s ↦ pipePostprocessedTotalEnergy (ψ (ρ s, T s)) (ρ s) (m s)) (Set.Ioo a b) :=
      fun s hs ↦ hclosure s hs
    have hpost_on : HasDerivWithinAt
        (fun s ↦ pipePostprocessedTotalEnergy (ψ (ρ s, T s)) (ρ s) (m s))
        (f3 t) (Set.Ioo a b) t := hpost.hasDerivWithinAt
    have hρE_on : HasDerivWithinAt ρE (f3 t) (Set.Ioo a b) t :=
      hpost_on.congr (fun s hs ↦ heq_on hs) (heq_on ht)
    have hρE_at : HasDerivAt ρE (f3 t) t := hρE_on.hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hρE_deriv : HasDerivAt ρE (deriv ρE t) t := (hρE_diff t ht).hasDerivAt
    have hderiv_eq : deriv ρE t = f3 t := hρE_deriv.unique hρE_at
    rwa [hderiv_eq] at hρE_deriv

end PipeCoupledODE

end Papers.arxiv_2408_09164
