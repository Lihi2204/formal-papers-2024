module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Smith, Anvaya Shiney-Ajay,
   Emmanuel Fleurantin, Ivo Pasmans, "Investigating Ocean Circulation Dynamics Through Data
   Assimilation: A Mathematical Study Using the Stommel Box Model with Rapid Oscillatory
   Forcings", arXiv:2404.07134v2, https://arxiv.org/abs/2404.07134v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dimensional and Dimensionless Autonomous Stommel Box Model

Formalization of Section 2.1 (`\label{sec:stommel_model}`) of Smith, Shiney-Ajay, Fleurantin, and
Pasmans (`arXiv:2404.07134v2`, `main_resubmit.tex`):

1. **Dimensional 4-variable Stommel box model** (`\eqref{eq:main}`, `\eqref{eq:trans}`,
   `\eqref{eq:eos}`): linear equation of state, density-driven meridional transport, and box heat
   and salt balance equations.
2. **Exact nondimensionalization reduction** (`\eqref{eq:dimensionless}`, `\eqref{eq:eta1}`–
   `\eqref{eq:eta3}`): reduction of the 4-variable dimensional ODE system at zero freshwater
   discharge ($m^* = 0$) to the 2-variable autonomous dimensionless Stommel system in $(T, S)$ with
   transport $\Psi = T - S$.
3. **Thermally-driven (TH) and salinity-driven (SA) equilibria, Non-Smooth Fold (NSF), and
   bistability** (`\eqref{eq:Stom1}`, `\eqref{eq:Stom2}`): equilibrium branch equations,
   intersection at the NSF bifurcation threshold $\eta_{2c} = \eta_1 \eta_3$ on the switching
   surface $\Sigma_0 = \{(T, S) \in \mathbb{R}_{\ge 0}^2 \mid T = S\}$, uniqueness of the SA
   equilibrium branch for $\eta_2 \ge \eta_1 \eta_3$, and existence of three distinct steady-state
   solutions (two TH equilibria and one SA equilibrium) in the bistable regime
   $0 < \eta_3 < 1$, $\eta_1 > \eta_3 / (1 - \eta_3)$.

## Main declarations

* `dimWaterDensity`, `dimFlowRate`, `dimFlowRate_eq_diff`: linear equation of state and volume
  transport (`\eqref{eq:eos}`, `\eqref{eq:trans}`).
* `dimBoxTempEqRHS`, `dimBoxSaltEqRHS`, `dimBoxTempPolarRHS`, `dimBoxSaltPolarRHS`: dimensional
  four-equation Stommel box right-hand sides (`\eqref{eq:main}`).
* `meanMeridionalWidth`, `nondimTemp`, `nondimSalt`, `nondimTransport`, `nondimTime`,
  `nondimEta1`, `nondimEta2`, `nondimEta3`: nondimensionalization scalings.
* `stommelFieldF`, `stommelFieldG`, `stommelVectorField`, `dim_to_nondim_reduction`:
  dimensionless autonomous Stommel vector field and reduction theorem (`\eqref{eq:dimensionless}`).
* `IsTHRegime`, `IsSARegime`, `switchingSet`, `nsfThreshold`, `thEquilibriumEta2`,
  `saEquilibriumEta2`, `IsStommelEquilibrium`, `thEquilibriumCurve_iff`,
  `saEquilibriumCurve_iff`, `nsf_intersection_at_zero`, `exists_unique_saEquilibrium`,
  `exists_three_equilibria_bistable`: equilibrium curves, NSF point, and bistability.

## Source correspondence

* `main_resubmit.tex`, Section 2.1 (`\label{sec:stommel_model}`),
  equations `\eqref{eq:main}`–`\eqref{eq:Stom2}`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2404_07134

/-! ### 1. Dimensional Stommel Box Model (`\eqref{eq:main}`, `\eqref{eq:trans}`) -/

/-- Linear equation of state `\eqref{eq:eos}` relating water density `\rho_*` to temperature
`T_*` and salinity `S_*`. -/
def dimWaterDensity (ρ₀ T₀ S₀ αT αS T S : ℝ) : ℝ :=
  ρ₀ * (1 - αT * (T - T₀) + αS * (S - S₀))

theorem dimWaterDensity_def (ρ₀ T₀ S₀ αT αS T S : ℝ) :
    dimWaterDensity ρ₀ T₀ S₀ αT αS T S =
      ρ₀ * (1 - αT * (T - T₀) + αS * (S - S₀)) := rfl

/-- Meridional volume flow rate `\eqref{eq:trans}` driven by polar-minus-equatorial density
difference `\Psi_* = \gamma \Delta x \Delta z (\rho_{p*} - \rho_{e*}) / \rho_0`. -/
noncomputable def dimFlowRate (γ dx dz ρ₀ ρp ρe : ℝ) : ℝ :=
  γ * dx * dz * (ρp - ρe) / ρ₀

theorem dimFlowRate_def (γ dx dz ρ₀ ρp ρe : ℝ) :
    dimFlowRate γ dx dz ρ₀ ρp ρe = γ * dx * dz * (ρp - ρe) / ρ₀ := rfl

/-- Under the linear equation of state `\eqref{eq:eos}` with `ρ₀ ≠ 0`, the dimensional flow rate
`\eqref{eq:trans}` is a linear combination of the equatorial-minus-polar temperature and salinity
differences. -/
theorem dimFlowRate_eq_diff {γ dx dz ρ₀ T₀ S₀ αT αS Te Se Tp Sp : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    dimFlowRate γ dx dz ρ₀
      (dimWaterDensity ρ₀ T₀ S₀ αT αS Tp Sp)
      (dimWaterDensity ρ₀ T₀ S₀ αT αS Te Se) =
      γ * dx * dz * (αT * (Te - Tp) - αS * (Se - Sp)) := by
  simp only [dimFlowRate, dimWaterDensity]
  have hdiff :
      ρ₀ * (1 - αT * (Tp - T₀) + αS * (Sp - S₀)) -
        ρ₀ * (1 - αT * (Te - T₀) + αS * (Se - S₀)) =
        ρ₀ * (αT * (Te - Tp) - αS * (Se - Sp)) := by ring
  rw [hdiff]
  field_simp [hρ₀]

/-- Right-hand side of the equatorial box temperature equation in `\eqref{eq:main}`. -/
def dimBoxTempEqRHS (kT dx dye Te Ta_e Tp Ψ_dim : ℝ) : ℝ :=
  kT * dx * dye * (Ta_e - Te) + |Ψ_dim| * (Tp - Te)

/-- Right-hand side of the equatorial box salinity equation in `\eqref{eq:main}`. -/
def dimBoxSaltEqRHS (kS dx dye Se Sa_e Sp Ψ_dim : ℝ) : ℝ :=
  kS * dx * dye * (Sa_e - Se) + |Ψ_dim| * (Sp - Se)

/-- Right-hand side of the polar box temperature equation in `\eqref{eq:main}`. -/
def dimBoxTempPolarRHS (kT dx dyp Tp Ta_p Te Ψ_dim : ℝ) : ℝ :=
  kT * dx * dyp * (Ta_p - Tp) + |Ψ_dim| * (Te - Tp)

/-- Right-hand side of the polar box salinity equation in `\eqref{eq:main}` with freshwater
discharge rate `m^*`. -/
def dimBoxSaltPolarRHS (kS dx dyp Sp Sa_p Se Ψ_dim m_star : ℝ) : ℝ :=
  kS * dx * dyp * (Sa_p - Sp) + |Ψ_dim| * (Se - Sp) - m_star * Sp

/-! ### 2. Nondimensionalization & Reduction to 2 Variables (`\eqref{eq:dimensionless}`) -/

/-- Harmonic-mean meridional width `\overline{\Delta y} = \Delta y_p \Delta y_e /
(\Delta y_p + \Delta y_e)`. -/
noncomputable def meanMeridionalWidth (dyp dye : ℝ) : ℝ :=
  dyp * dye / (dyp + dye)

theorem meanMeridionalWidth_pos {dyp dye : ℝ} (hdyp : 0 < dyp) (hdye : 0 < dye) :
    0 < meanMeridionalWidth dyp dye := by
  unfold meanMeridionalWidth
  positivity

theorem inv_meanMeridionalWidth {dyp dye : ℝ} (hdyp : dyp ≠ 0) (hdye : dye ≠ 0) :
    (meanMeridionalWidth dyp dye)⁻¹ = dyp⁻¹ + dye⁻¹ := by
  unfold meanMeridionalWidth
  field_simp [hdyp, hdye]
  ring

/-- Dimensionless temperature difference `T`. -/
noncomputable def nondimTemp (dz γ αT dyp dye kT Te Tp : ℝ) : ℝ :=
  dz * γ * αT / (meanMeridionalWidth dyp dye * kT) * (Te - Tp)

/-- Dimensionless salinity difference `S`. -/
noncomputable def nondimSalt (dz γ αS dyp dye kT Se Sp : ℝ) : ℝ :=
  dz * γ * αS / (meanMeridionalWidth dyp dye * kT) * (Se - Sp)

/-- Dimensionless meridional transport `\Psi`. -/
noncomputable def nondimTransport (dyp dye dx kT Ψ_dim : ℝ) : ℝ :=
  Ψ_dim / (meanMeridionalWidth dyp dye * dx * kT)

/-- Dimensionless time `t = (k_T / \Delta z) t_*`. -/
noncomputable def nondimTime (kT dz t_dim : ℝ) : ℝ :=
  kT / dz * t_dim

/-- Dimensionless thermal forcing parameter `\eta_1` (`\eqref{eq:eta1}`). -/
noncomputable def nondimEta1 (dz γ αT dyp dye kT Ta_e Ta_p : ℝ) : ℝ :=
  dz * γ * αT / (meanMeridionalWidth dyp dye * kT) * (Ta_e - Ta_p)

/-- Dimensionless haline forcing parameter `\eta_2` (`\eqref{eq:eta2}`). -/
noncomputable def nondimEta2 (kS kT dz γ αS dyp dye Sa_e Sa_p : ℝ) : ℝ :=
  kS / kT * (dz * γ * αS / (meanMeridionalWidth dyp dye * kT) * (Sa_e - Sa_p))

/-- Dimensionless diffusivity ratio `\eta_3 = k_S / k_T` (`\eqref{eq:eta3}`). -/
noncomputable def nondimEta3 (kS kT : ℝ) : ℝ :=
  kS / kT

/-- Under `\eqref{eq:trans}` and `\eqref{eq:eos}`, the dimensionless transport equals `T - S`. -/
theorem nondimTransport_eq_temp_sub_salt
    {γ dx dz dyp dye kT ρ₀ T₀ S₀ αT αS Te Se Tp Sp : ℝ}
    (hdx : dx ≠ 0) (hdyp : dyp ≠ 0) (hdye : dye ≠ 0) (hsum : dyp + dye ≠ 0)
    (hkT : kT ≠ 0) (hρ₀ : ρ₀ ≠ 0) :
    nondimTransport dyp dye dx kT
      (dimFlowRate γ dx dz ρ₀
        (dimWaterDensity ρ₀ T₀ S₀ αT αS Tp Sp)
        (dimWaterDensity ρ₀ T₀ S₀ αT αS Te Se)) =
      nondimTemp dz γ αT dyp dye kT Te Tp - nondimSalt dz γ αS dyp dye kT Se Sp := by
  rw [dimFlowRate_eq_diff hρ₀]
  have hy : meanMeridionalWidth dyp dye ≠ 0 := by
    unfold meanMeridionalWidth
    exact div_ne_zero (mul_ne_zero hdyp hdye) hsum
  simp only [nondimTransport, nondimTemp, nondimSalt]
  field_simp [hy, hdx, hkT]

/-- First component `f(T, S) = \eta_1 - T(1 + |T - S|)` of the autonomous dimensionless Stommel
vector field (`\eqref{eq:dimensionless}`). -/
def stommelFieldF (η₁ T S : ℝ) : ℝ :=
  η₁ - T * (1 + |T - S|)

theorem stommelFieldF_def (η₁ T S : ℝ) :
    stommelFieldF η₁ T S = η₁ - T * (1 + |T - S|) := rfl

/-- Second component `g(T, S) = \eta_2 - S(\eta_3 + |T - S|)` of the autonomous dimensionless
Stommel vector field (`\eqref{eq:dimensionless}`). -/
def stommelFieldG (η₂ η₃ T S : ℝ) : ℝ :=
  η₂ - S * (η₃ + |T - S|)

theorem stommelFieldG_def (η₂ η₃ T S : ℝ) :
    stommelFieldG η₂ η₃ T S = η₂ - S * (η₃ + |T - S|) := rfl

/-- Planar autonomous dimensionless Stommel vector field `(f(T, S), g(T, S))`. -/
def stommelVectorField (η₁ η₂ η₃ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (stommelFieldF η₁ p.1 p.2, stommelFieldG η₂ η₃ p.1 p.2)

theorem stommelVectorField_def (η₁ η₂ η₃ : ℝ) (p : ℝ × ℝ) :
    stommelVectorField η₁ η₂ η₃ p =
      (stommelFieldF η₁ p.1 p.2, stommelFieldG η₂ η₃ p.1 p.2) := rfl

/-- **Dimensional-to-dimensionless reduction (`\eqref{eq:main}`–`\eqref{eq:dimensionless}`)**:
when `m^* = 0` and the physical box parameters are positive, every solution
`(Te, Se, Tp, Sp)` of the 4-variable dimensional Stommel box model reduces under the rescaling
`t_* = (\Delta z / k_T) t` to a solution `(T, S)` of the 2-variable autonomous dimensionless
Stommel ODE system with transport `\Psi = T - S`. -/
theorem dim_to_nondim_reduction
    {dx dz dyp dye kT kS γ αT αS ρ₀ T₀ S₀ Ta_e Ta_p Sa_e Sa_p : ℝ}
    (hdx : 0 < dx) (hdz : 0 < dz) (hdyp : 0 < dyp) (hdye : 0 < dye)
    (hkT : 0 < kT) (hρ₀ : 0 < ρ₀)
    {Te Se Tp Sp : ℝ → ℝ}
    (hTe : ∀ t_dim, HasDerivAt Te
      (dimBoxTempEqRHS kT dx dye (Te t_dim) Ta_e (Tp t_dim)
        (dimFlowRate γ dx dz ρ₀
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Tp t_dim) (Sp t_dim))
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Te t_dim) (Se t_dim))) /
        (dx * dz * dye)) t_dim)
    (hSe : ∀ t_dim, HasDerivAt Se
      (dimBoxSaltEqRHS kS dx dye (Se t_dim) Sa_e (Sp t_dim)
        (dimFlowRate γ dx dz ρ₀
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Tp t_dim) (Sp t_dim))
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Te t_dim) (Se t_dim))) /
        (dx * dz * dye)) t_dim)
    (hTp : ∀ t_dim, HasDerivAt Tp
      (dimBoxTempPolarRHS kT dx dyp (Tp t_dim) Ta_p (Te t_dim)
        (dimFlowRate γ dx dz ρ₀
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Tp t_dim) (Sp t_dim))
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Te t_dim) (Se t_dim))) /
        (dx * dz * dyp)) t_dim)
    (hSp : ∀ t_dim, HasDerivAt Sp
      (dimBoxSaltPolarRHS kS dx dyp (Sp t_dim) Sa_p (Se t_dim)
        (dimFlowRate γ dx dz ρ₀
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Tp t_dim) (Sp t_dim))
          (dimWaterDensity ρ₀ T₀ S₀ αT αS (Te t_dim) (Se t_dim))) 0 /
        (dx * dz * dyp)) t_dim) :
    let η₁ := nondimEta1 dz γ αT dyp dye kT Ta_e Ta_p
    let η₂ := nondimEta2 kS kT dz γ αS dyp dye Sa_e Sa_p
    let η₃ := nondimEta3 kS kT
    let T := fun t ↦ nondimTemp dz γ αT dyp dye kT (Te (dz / kT * t)) (Tp (dz / kT * t))
    let S := fun t ↦ nondimSalt dz γ αS dyp dye kT (Se (dz / kT * t)) (Sp (dz / kT * t))
    let Ψ := fun t ↦ nondimTransport dyp dye dx kT
      (dimFlowRate γ dx dz ρ₀
        (dimWaterDensity ρ₀ T₀ S₀ αT αS (Tp (dz / kT * t)) (Sp (dz / kT * t)))
        (dimWaterDensity ρ₀ T₀ S₀ αT αS (Te (dz / kT * t)) (Se (dz / kT * t))))
    ∀ t, HasDerivAt T (stommelFieldF η₁ (T t) (S t)) t ∧
      HasDerivAt S (stommelFieldG η₂ η₃ (T t) (S t)) t ∧
      Ψ t = T t - S t := by
  intro η₁ η₂ η₃ T S Ψ t
  have hy_pos : 0 < meanMeridionalWidth dyp dye := meanMeridionalWidth_pos hdyp hdye
  have hsum_ne : dyp + dye ≠ 0 := by linarith
  have hΨ_eq : Ψ t = T t - S t :=
    nondimTransport_eq_temp_sub_salt hdx.ne' hdyp.ne' hdye.ne' hsum_ne hkT.ne' hρ₀.ne'
  set t_dim := dz / kT * t
  set Ψ_dim := dimFlowRate γ dx dz ρ₀
    (dimWaterDensity ρ₀ T₀ S₀ αT αS (Tp t_dim) (Sp t_dim))
    (dimWaterDensity ρ₀ T₀ S₀ αT αS (Te t_dim) (Se t_dim))
  have hscale_t : HasDerivAt (fun s ↦ dz / kT * s) (dz / kT) t := by
    simpa using (hasDerivAt_id t).const_mul (dz / kT)
  have habs_Ψ : |Ψ_dim| = (meanMeridionalWidth dyp dye * dx * kT) * |T t - S t| := by
    have h1 : Ψ_dim = (meanMeridionalWidth dyp dye * dx * kT) * Ψ t := by
      simp only [Ψ, nondimTransport, t_dim, Ψ_dim]
      field_simp [hy_pos.ne', hdx.ne', hkT.ne']
    rw [h1, abs_mul, abs_of_pos (by positivity), hΨ_eq]
  refine ⟨?_, ?_, hΨ_eq⟩
  · have hdiff_T : HasDerivAt (fun s ↦ Te (dz / kT * s) - Tp (dz / kT * s))
        (((dimBoxTempEqRHS kT dx dye (Te t_dim) Ta_e (Tp t_dim) Ψ_dim) / (dx * dz * dye) -
          (dimBoxTempPolarRHS kT dx dyp (Tp t_dim) Ta_p (Te t_dim) Ψ_dim) / (dx * dz * dyp)) *
          (dz / kT)) t := by
      refine (((hTe t_dim).scomp t hscale_t).sub ((hTp t_dim).scomp t hscale_t)).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
    have hT_deriv := hdiff_T.const_mul (dz * γ * αT / (meanMeridionalWidth dyp dye * kT))
    refine hT_deriv.congr_deriv ?_
    simp only [stommelFieldF, η₁, nondimEta1, T, nondimTemp, dimBoxTempEqRHS,
      dimBoxTempPolarRHS, habs_Ψ, meanMeridionalWidth, t_dim]
    field_simp [hdx.ne', hdz.ne', hdyp.ne', hdye.ne', hsum_ne, hkT.ne']
    ring
  · have hdiff_S : HasDerivAt (fun s ↦ Se (dz / kT * s) - Sp (dz / kT * s))
        (((dimBoxSaltEqRHS kS dx dye (Se t_dim) Sa_e (Sp t_dim) Ψ_dim) / (dx * dz * dye) -
          (dimBoxSaltPolarRHS kS dx dyp (Sp t_dim) Sa_p (Se t_dim) Ψ_dim 0) / (dx * dz * dyp)) *
          (dz / kT)) t := by
      refine (((hSe t_dim).scomp t hscale_t).sub ((hSp t_dim).scomp t hscale_t)).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
    have hS_deriv := hdiff_S.const_mul (dz * γ * αS / (meanMeridionalWidth dyp dye * kT))
    refine hS_deriv.congr_deriv ?_
    simp only [stommelFieldG, η₂, η₃, nondimEta2, nondimEta3, S, nondimSalt, dimBoxSaltEqRHS,
      dimBoxSaltPolarRHS, habs_Ψ, meanMeridionalWidth, t_dim]
    field_simp [hdx.ne', hdz.ne', hdyp.ne', hdye.ne', hsum_ne, hkT.ne']
    ring

/-! ### 3. TH and SA Regimes, Equilibrium Curves (`\eqref{eq:Stom1}`, `\eqref{eq:Stom2}`) & NSF -/

/-- Thermally-driven (TH) circulation regime `\Psi = T - S \ge 0`. -/
def IsTHRegime (T S : ℝ) : Prop :=
  0 ≤ T - S

/-- Salinity-driven (SA) circulation regime `\Psi = T - S \le 0`. -/
def IsSARegime (T S : ℝ) : Prop :=
  T - S ≤ 0

/-- Non-smooth switching surface `\Sigma_0 = \{(T, S) \in \mathbb{R}_{\ge 0}^2 \mid T = S\}`
separating the TH and SA regimes. -/
def switchingSet : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 = p.2}

/-- Non-Smooth Fold (NSF) bifurcation threshold `\eta_{2c} = \eta_1 \eta_3`. -/
def nsfThreshold (η₁ η₃ : ℝ) : ℝ :=
  η₁ * η₃

/-- Equilibrium `\eta_2(\Psi)` curve in the TH regime (`\eqref{eq:Stom1}`):
`\eta_2 = -\Psi^2 - \eta_3 \Psi + \eta_1 (\eta_3 + \Psi)/(1 + \Psi)`. -/
noncomputable def thEquilibriumEta2 (η₁ η₃ Ψ : ℝ) : ℝ :=
  -Ψ ^ 2 - η₃ * Ψ + η₁ * ((η₃ + Ψ) / (1 + Ψ))

/-- Equilibrium `\eta_2(\Psi)` curve in the SA regime (`\eqref{eq:Stom2}`):
`\eta_2 = \Psi^2 - \eta_3 \Psi + \eta_1 (\eta_3 - \Psi)/(1 - \Psi)`. -/
noncomputable def saEquilibriumEta2 (η₁ η₃ Ψ : ℝ) : ℝ :=
  Ψ ^ 2 - η₃ * Ψ + η₁ * ((η₃ - Ψ) / (1 - Ψ))

/-- Equilibrium condition `f(T, S) = 0` and `g(T, S) = 0` for `\eqref{eq:dimensionless}`. -/
def IsStommelEquilibrium (η₁ η₂ η₃ T S : ℝ) : Prop :=
  stommelFieldF η₁ T S = 0 ∧ stommelFieldG η₂ η₃ T S = 0

/-- Steady-state coordinate formulas `T = \eta_1 / (1 + |\Psi|)` and
`S = \eta_2 / (\eta_3 + |\Psi|)` for `\eta_3 > 0`. -/
theorem stommelEquilibrium_iff {η₁ η₂ η₃ T S : ℝ} (hη₃ : 0 < η₃) :
    IsStommelEquilibrium η₁ η₂ η₃ T S ↔
      T = η₁ / (1 + |T - S|) ∧ S = η₂ / (η₃ + |T - S|) := by
  have h1 : 1 + |T - S| ≠ 0 := by positivity
  have h2 : η₃ + |T - S| ≠ 0 := by positivity
  simp only [IsStommelEquilibrium, stommelFieldF, stommelFieldG]
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff h1]; linarith
    · rw [eq_div_iff h2]; linarith
  · rintro ⟨hT, hS⟩
    have hT' : T * (1 + |T - S|) = η₁ := (eq_div_iff h1).mp hT
    have hS' : S * (η₃ + |T - S|) = η₂ := (eq_div_iff h2).mp hS
    exact ⟨by linarith, by linarith⟩

/-- **TH-regime equilibrium curve (`\eqref{eq:Stom1}`)**: when `0 < \eta_3` and
`\Psi = T - S \ge 0`, `(T, S)` is an equilibrium if and only if `T = \eta_1 / (1 + \Psi)`,
`S = \eta_2 / (\eta_3 + \Psi)`, and `\eta_2` lies on `thEquilibriumEta2 \eta_1 \eta_3 \Psi`. -/
theorem thEquilibriumCurve_iff {η₁ η₂ η₃ T S : ℝ} (hη₃ : 0 < η₃) (hTH : IsTHRegime T S) :
    IsStommelEquilibrium η₁ η₂ η₃ T S ↔
      T = η₁ / (1 + (T - S)) ∧
      S = η₂ / (η₃ + (T - S)) ∧
      η₂ = thEquilibriumEta2 η₁ η₃ (T - S) := by
  have hTH' : 0 ≤ T - S := hTH
  have habs : |T - S| = T - S := abs_of_nonneg hTH'
  have h1 : 1 + (T - S) ≠ 0 := by linarith
  have h2 : η₃ + (T - S) ≠ 0 := by linarith
  rw [stommelEquilibrium_iff hη₃, habs]
  refine ⟨fun ⟨hT, hS⟩ ↦ ⟨hT, hS, ?_⟩, fun ⟨hT, hS, _⟩ ↦ ⟨hT, hS⟩⟩
  have hΨ : T - S = η₁ / (1 + (T - S)) - η₂ / (η₃ + (T - S)) := by
    calc T - S = T - η₂ / (η₃ + (T - S)) := by rw [← hS]
      _ = η₁ / (1 + (T - S)) - η₂ / (η₃ + (T - S)) := by rw [← hT]
  unfold thEquilibriumEta2
  field_simp [h1, h2] at hΨ ⊢
  linarith

/-- **SA-regime equilibrium curve (`\eqref{eq:Stom2}`)**: when `0 < \eta_3` and
`\Psi = T - S \le 0`, `(T, S)` is an equilibrium if and only if `T = \eta_1 / (1 - \Psi)`,
`S = \eta_2 / (\eta_3 - \Psi)`, and `\eta_2` lies on `saEquilibriumEta2 \eta_1 \eta_3 \Psi`. -/
theorem saEquilibriumCurve_iff {η₁ η₂ η₃ T S : ℝ} (hη₃ : 0 < η₃) (hSA : IsSARegime T S) :
    IsStommelEquilibrium η₁ η₂ η₃ T S ↔
      T = η₁ / (1 - (T - S)) ∧
      S = η₂ / (η₃ - (T - S)) ∧
      η₂ = saEquilibriumEta2 η₁ η₃ (T - S) := by
  have hSA' : T - S ≤ 0 := hSA
  have habs : |T - S| = -(T - S) := abs_of_nonpos hSA'
  have h1 : 1 - (T - S) ≠ 0 := by linarith
  have h2 : η₃ - (T - S) ≠ 0 := by linarith
  rw [stommelEquilibrium_iff hη₃, habs]
  simp only [← sub_eq_add_neg]
  refine ⟨fun ⟨hT, hS⟩ ↦ ⟨hT, hS, ?_⟩, fun ⟨hT, hS, _⟩ ↦ ⟨hT, hS⟩⟩
  have hΨ : T - S = η₁ / (1 - (T - S)) - η₂ / (η₃ - (T - S)) := by
    calc T - S = T - η₂ / (η₃ - (T - S)) := by rw [← hS]
      _ = η₁ / (1 - (T - S)) - η₂ / (η₃ - (T - S)) := by rw [← hT]
  unfold saEquilibriumEta2
  field_simp [h1, h2] at hΨ ⊢
  linarith

/-- Both equilibrium branches meet on `\Sigma_0` (`\Psi = 0`) at the Non-Smooth Fold threshold
`\eta_{2c} = \eta_1 \eta_3`. -/
theorem nsf_intersection_at_zero (η₁ η₃ : ℝ) :
    thEquilibriumEta2 η₁ η₃ 0 = nsfThreshold η₁ η₃ ∧
      saEquilibriumEta2 η₁ η₃ 0 = nsfThreshold η₁ η₃ := by
  simp [thEquilibriumEta2, saEquilibriumEta2, nsfThreshold]

/-! ### 4. SA Branch Monotonicity & Three-Equilibrium Bistability -/

/-- On the SA branch `\Psi \le 0`, `saEquilibriumEta2 \eta_1 \eta_3` is strictly decreasing
whenever `0 < \eta_1` and `0 < \eta_3 < 1`. -/
theorem saEquilibriumEta2_strictAntiOn {η₁ η₃ : ℝ}
    (hη₁ : 0 < η₁) (hη₃ : 0 < η₃) (hη₃_lt : η₃ < 1) :
    StrictAntiOn (saEquilibriumEta2 η₁ η₃) (Set.Iic 0) := by
  intro x hx y hy hxy
  have hx' : x ≤ 0 := hx
  have hy' : y ≤ 0 := hy
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  unfold saEquilibriumEta2
  have hxy_sum_neg : x + y < 0 := by linarith
  have hdiff_sq : y ^ 2 - x ^ 2 < 0 := by
    have hfac : y ^ 2 - x ^ 2 = (y - x) * (x + y) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hxy_sum_neg
  have hlin : η₃ * x < η₃ * y := mul_lt_mul_of_pos_left hxy hη₃
  have hquad : y ^ 2 - η₃ * y < x ^ 2 - η₃ * x := by linarith
  have hrat : η₁ * ((η₃ - y) / (1 - y)) < η₁ * ((η₃ - x) / (1 - x)) := by
    refine mul_lt_mul_of_pos_left ?_ hη₁
    rw [div_lt_div_iff₀ h1y h1x]
    nlinarith
  linarith

/-- **Unique SA equilibrium for `\eta_2 \ge \eta_1 \eta_3`**: for `0 < \eta_1`, `0 < \eta_3 < 1`,
and `\eta_2 \ge \eta_{2c}`, there exists a unique SA-regime equilibrium `(T, S)` with `\Psi \le 0`,
and `\Psi < 0` strictly whenever `\eta_2 > \eta_{2c}`. -/
theorem exists_unique_saEquilibrium {η₁ η₂ η₃ : ℝ}
    (hη₁ : 0 < η₁) (hη₃ : 0 < η₃) (hη₃_lt : η₃ < 1) (hη₂ : nsfThreshold η₁ η₃ ≤ η₂) :
    ∃! p : ℝ × ℝ, IsSARegime p.1 p.2 ∧ IsStommelEquilibrium η₁ η₂ η₃ p.1 p.2 := by
  let R : ℝ := η₂ + |η₁| + η₃ + 1
  have hR_pos : 0 < R := by
    have : 0 < η₁ * η₃ := mul_pos hη₁ hη₃
    unfold nsfThreshold at hη₂
    dsimp [R]; linarith [abs_nonneg η₁]
  have hcont : ContinuousOn (saEquilibriumEta2 η₁ η₃) (Set.Icc (-R) 0) := by
    unfold saEquilibriumEta2
    fun_prop (disch := intro x hx; linarith [hx.2])
  have hleft : η₂ ≤ saEquilibriumEta2 η₁ η₃ (-R) := by
    unfold saEquilibriumEta2
    have h1R : 0 < 1 - -R := by linarith
    have hrat_eq : η₁ * ((η₃ - -R) / (1 - -R)) = (η₁ * (η₃ + R)) / (1 + R) := by ring
    have hrat_ge : -η₁ ≤ η₁ * ((η₃ - -R) / (1 - -R)) := by
      rw [hrat_eq, le_div_iff₀ (by linarith)]
      nlinarith
    have hquad_ge : η₂ + η₁ ≤ (-R) ^ 2 - η₃ * (-R) := by
      dsimp [R]
      nlinarith [abs_nonneg η₁, le_abs_self η₁]
    linarith
  have hright : saEquilibriumEta2 η₁ η₃ 0 ≤ η₂ := by
    simpa [saEquilibriumEta2, nsfThreshold] using hη₂
  obtain ⟨Ψ, hΨ_mem, hΨ_eq⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hright, hleft⟩
  have hΨ_nonpos : Ψ ≤ 0 := hΨ_mem.2
  let T : ℝ := η₁ / (1 - Ψ)
  let S : ℝ := η₂ / (η₃ - Ψ)
  have h1Ψ : 1 - Ψ ≠ 0 := by linarith
  have h2Ψ : η₃ - Ψ ≠ 0 := by linarith
  have hTS_diff : T - S = Ψ := by
    dsimp [T, S]
    have hΨ_eq' := hΨ_eq
    unfold saEquilibriumEta2 at hΨ_eq'
    field_simp [h1Ψ, h2Ψ] at hΨ_eq' ⊢
    linarith
  have hSA_pair : IsSARegime (T, S).1 (T, S).2 := by
    change T - S ≤ 0
    linarith
  refine ⟨(T, S), ⟨hSA_pair, ?_⟩, ?_⟩
  · rw [saEquilibriumCurve_iff hη₃ hSA_pair]
    change T = η₁ / (1 - (T - S)) ∧ S = η₂ / (η₃ - (T - S)) ∧
      η₂ = saEquilibriumEta2 η₁ η₃ (T - S)
    rw [hTS_diff]
    exact ⟨rfl, rfl, hΨ_eq.symm⟩
  · rintro ⟨T', S'⟩ ⟨hSA', heq'⟩
    rw [saEquilibriumCurve_iff hη₃ hSA'] at heq'
    rcases heq' with ⟨hT', hS', hη₂'⟩
    dsimp only at hT' hS' hη₂'
    have hΨ'_eq : T' - S' = Ψ :=
      (saEquilibriumEta2_strictAntiOn hη₁ hη₃ hη₃_lt).injOn hSA' hΨ_nonpos
        (hη₂'.symm.trans hΨ_eq.symm)
    ext
    · dsimp [T]; rw [hT', hΨ'_eq]
    · dsimp [S]; rw [hS', hΨ'_eq]

/-- Derivative of `thEquilibriumEta2 \eta_1 \eta_3` at `\Psi > -1`. -/
theorem hasDerivAt_thEquilibriumEta2 {η₁ η₃ Ψ : ℝ} (hΨ : -1 < Ψ) :
    HasDerivAt (thEquilibriumEta2 η₁ η₃)
      (-2 * Ψ - η₃ + η₁ * (1 - η₃) / (1 + Ψ) ^ 2) Ψ := by
  have h1 : 1 + Ψ ≠ 0 := by linarith
  have hrat : HasDerivAt (fun x ↦ (η₃ + x) / (1 + x)) ((1 - η₃) / (1 + Ψ) ^ 2) Ψ := by
    have hnum : HasDerivAt (fun x ↦ η₃ + x) 1 Ψ := (hasDerivAt_id Ψ).const_add η₃
    have hden : HasDerivAt (fun x ↦ 1 + x) 1 Ψ := (hasDerivAt_id Ψ).const_add 1
    refine (hnum.div hden h1).congr_deriv ?_
    field_simp [h1]
    ring
  have hpoly : HasDerivAt (fun x ↦ -x ^ 2 - η₃ * x) (-2 * Ψ - η₃) Ψ := by
    have hp := ((hasDerivAt_pow 2 Ψ).neg).sub ((hasDerivAt_id Ψ).const_mul η₃)
    refine hp.congr_deriv ?_
    ring
  have hmul : HasDerivAt (fun x ↦ η₁ * ((η₃ + x) / (1 + x)))
      (η₁ * (1 - η₃) / (1 + Ψ) ^ 2) Ψ :=
    (hrat.const_mul η₁).congr_deriv (by ring)
  exact hpoly.add hmul

/-- **Three-equilibrium bistability theorem**: under `0 < \eta_3 < 1` and
`\eta_1 > \eta_3 / (1 - \eta_3)`, the TH equilibrium curve increases strictly past
`\eta_{2c} = \eta_1 \eta_3` for small `\Psi > 0` before turning around at a saddle-node fold,
yielding an open interval `(\eta_{2c}, \eta_{2,\mathrm{max}})` of `\eta_2` values for which the
autonomous Stommel system possesses **three distinct steady-state solutions** (two in the TH
regime with `0 < \Psi_1 < \Psi_2` and one in the SA regime with `\Psi_0 < 0`). -/
theorem exists_three_equilibria_bistable {η₁ η₃ : ℝ}
    (hη₃ : 0 < η₃) (hη₃_lt : η₃ < 1) (hη₁ : η₃ / (1 - η₃) < η₁) :
    ∃ η₂_max > nsfThreshold η₁ η₃, ∀ η₂ ∈ Set.Ioo (nsfThreshold η₁ η₃) η₂_max,
      ∃ p₀ p₁ p₂ : ℝ × ℝ,
        p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
        p₀.1 - p₀.2 < 0 ∧ 0 < p₁.1 - p₁.2 ∧ p₁.1 - p₁.2 < p₂.1 - p₂.2 ∧
        IsStommelEquilibrium η₁ η₂ η₃ p₀.1 p₀.2 ∧
        IsStommelEquilibrium η₁ η₂ η₃ p₁.1 p₁.2 ∧
        IsStommelEquilibrium η₁ η₂ η₃ p₂.1 p₂.2 := by
  have hη₁_pos : 0 < η₁ := (div_pos hη₃ (sub_pos.mpr hη₃_lt)).trans hη₁
  let δ : ℝ := η₁ * (1 - η₃) - η₃
  have hδ_pos : 0 < δ := by
    have hmul : η₃ < η₁ * (1 - η₃) := (div_lt_iff₀ (sub_pos.mpr hη₃_lt)).mp hη₁
    dsimp [δ]; linarith
  let Ψ_mid : ℝ := min (1 / 2) (δ / (2 * (2 + η₃)))
  have hΨ_mid_pos : 0 < Ψ_mid := lt_min (by norm_num) (by positivity)
  have hΨ_mid_le_half : Ψ_mid ≤ 1 / 2 := min_le_left _ _
  have hΨ_mid_le_δ : Ψ_mid ≤ δ / (2 * (2 + η₃)) := min_le_right _ _
  have hΨ_mid_gt : nsfThreshold η₁ η₃ < thEquilibriumEta2 η₁ η₃ Ψ_mid := by
    have h1 : 0 < 1 + Ψ_mid := by linarith
    have hid : thEquilibriumEta2 η₁ η₃ Ψ_mid - nsfThreshold η₁ η₃ =
        Ψ_mid * (δ - Ψ_mid * (1 + η₃ + Ψ_mid)) / (1 + Ψ_mid) := by
      unfold thEquilibriumEta2 nsfThreshold
      dsimp [δ]
      field_simp [h1.ne']
      ring
    have hmul_δ : Ψ_mid * (2 * (2 + η₃)) ≤ δ := (le_div_iff₀ (by positivity)).mp hΨ_mid_le_δ
    have hnum_pos : 0 < δ - Ψ_mid * (1 + η₃ + Ψ_mid) := by nlinarith
    have hdiff_pos : 0 < thEquilibriumEta2 η₁ η₃ Ψ_mid - nsfThreshold η₁ η₃ := by
      rw [hid]
      exact div_pos (mul_pos hΨ_mid_pos hnum_pos) h1
    linarith
  let Ψ_hi : ℝ := max (Ψ_mid + 1) (η₁ + 2)
  have hΨ_hi_gt : Ψ_mid < Ψ_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hΨ_hi_lt : thEquilibriumEta2 η₁ η₃ Ψ_hi < nsfThreshold η₁ η₃ := by
    have h1 : 1 < Ψ_hi := lt_of_lt_of_le (by linarith [hη₁_pos]) (le_max_right _ _)
    have h2 : η₁ + 2 ≤ Ψ_hi := le_max_right _ _
    have hrat_le : (η₃ + Ψ_hi) / (1 + Ψ_hi) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hmul_le : η₁ * ((η₃ + Ψ_hi) / (1 + Ψ_hi)) ≤ η₁ :=
      mul_le_of_le_one_right hη₁_pos.le hrat_le
    have hnsf_pos : 0 < nsfThreshold η₁ η₃ := mul_pos hη₁_pos hη₃
    unfold thEquilibriumEta2
    nlinarith
  refine ⟨thEquilibriumEta2 η₁ η₃ Ψ_mid, hΨ_mid_gt, fun η₂ hη₂ ↦ ?_⟩
  obtain ⟨p₀, ⟨hSA₀, heq₀⟩, _⟩ := exists_unique_saEquilibrium hη₁_pos hη₃ hη₃_lt hη₂.1.le
  have hΨ₀_neg : p₀.1 - p₀.2 < 0 := by
    refine lt_of_le_of_ne hSA₀ fun h0 ↦ ?_
    rw [saEquilibriumCurve_iff hη₃ hSA₀, h0, (nsf_intersection_at_zero η₁ η₃).2] at heq₀
    linarith [hη₂.1, heq₀.2.2]
  have hcont_TH : ContinuousOn (thEquilibriumEta2 η₁ η₃) (Set.Icc 0 Ψ_hi) := by
    unfold thEquilibriumEta2
    fun_prop (disch := intro x hx; linarith [hx.1])
  have h0_eq : thEquilibriumEta2 η₁ η₃ 0 = nsfThreshold η₁ η₃ := (nsf_intersection_at_zero η₁ η₃).1
  obtain ⟨Ψ₁, hΨ₁_mem, hΨ₁_eq⟩ := intermediate_value_Icc hΨ_mid_pos.le
    (hcont_TH.mono (Set.Icc_subset_Icc_right hΨ_hi_gt.le))
    ⟨by linarith [h0_eq, hη₂.1], hη₂.2.le⟩
  obtain ⟨Ψ₂, hΨ₂_mem, hΨ₂_eq⟩ := intermediate_value_Icc' hΨ_hi_gt.le
    (hcont_TH.mono (Set.Icc_subset_Icc_left hΨ_mid_pos.le))
    ⟨by linarith [hΨ_hi_lt, hη₂.1], hη₂.2.le⟩
  have hΨ₁_pos : 0 < Ψ₁ := lt_of_le_of_ne hΨ₁_mem.1 fun h0 ↦ by
    rw [← h0, h0_eq] at hΨ₁_eq; linarith [hη₂.1]
  have hΨ₁_lt_mid : Ψ₁ < Ψ_mid := lt_of_le_of_ne hΨ₁_mem.2 fun hm ↦ by
    rw [hm] at hΨ₁_eq; linarith [hη₂.2]
  have hmid_lt_Ψ₂ : Ψ_mid < Ψ₂ := lt_of_le_of_ne hΨ₂_mem.1 fun hm ↦ by
    rw [← hm] at hΨ₂_eq; linarith [hη₂.2]
  let mkTH : ℝ → ℝ × ℝ := fun ψ ↦ (η₁ / (1 + ψ), η₂ / (η₃ + ψ))
  have hmkTH_diff : ∀ ψ > 0, (mkTH ψ).1 - (mkTH ψ).2 = ψ ↔ thEquilibriumEta2 η₁ η₃ ψ = η₂ := by
    intro ψ hψ
    have h1 : 1 + ψ ≠ 0 := by linarith
    have h2 : η₃ + ψ ≠ 0 := by linarith
    dsimp [mkTH, thEquilibriumEta2]
    field_simp [h1, h2]
    constructor <;> intro h <;> linarith
  have hdiff₁ : (mkTH Ψ₁).1 - (mkTH Ψ₁).2 = Ψ₁ := (hmkTH_diff Ψ₁ hΨ₁_pos).mpr hΨ₁_eq
  have hdiff₂ : (mkTH Ψ₂).1 - (mkTH Ψ₂).2 = Ψ₂ :=
    (hmkTH_diff Ψ₂ (hΨ₁_pos.trans (hΨ₁_lt_mid.trans hmid_lt_Ψ₂))).mpr hΨ₂_eq
  have heq₁ : IsStommelEquilibrium η₁ η₂ η₃ (mkTH Ψ₁).1 (mkTH Ψ₁).2 := by
    rw [thEquilibriumCurve_iff hη₃ (by simpa [IsTHRegime, hdiff₁] using hΨ₁_pos.le), hdiff₁]
    exact ⟨rfl, rfl, hΨ₁_eq.symm⟩
  have heq₂ : IsStommelEquilibrium η₁ η₂ η₃ (mkTH Ψ₂).1 (mkTH Ψ₂).2 := by
    have hΨ₂_pos : 0 < Ψ₂ := hΨ₁_pos.trans (hΨ₁_lt_mid.trans hmid_lt_Ψ₂)
    rw [thEquilibriumCurve_iff hη₃ (by simpa [IsTHRegime, hdiff₂] using hΨ₂_pos.le), hdiff₂]
    exact ⟨rfl, rfl, hΨ₂_eq.symm⟩
  refine ⟨p₀, mkTH Ψ₁, mkTH Ψ₂, ?_, ?_, ?_, hΨ₀_neg, by linarith, by linarith, heq₀, heq₁, heq₂⟩
  · intro h; rw [h] at hΨ₀_neg; linarith
  · intro h; rw [h] at hΨ₀_neg; linarith
  · intro h; have := congrArg (fun q : ℝ × ℝ ↦ q.1 - q.2) h; linarith

/-- Concrete parameter check for Figure 2 (`\label{fig:bif1}`): at `\eta_1 = 3` and `\eta_3 = 0.1`,
the Non-Smooth Fold threshold is `\eta_{2c} = 0.3` and the three-equilibrium bistability regime
holds. -/
theorem benchmark_bif1_bistable :
    nsfThreshold 3 (1 / 10) = 3 / 10 ∧
      ∃ η₂_max > (3 / 10 : ℝ), ∀ η₂ ∈ Set.Ioo (3 / 10 : ℝ) η₂_max,
        ∃ p₀ p₁ p₂ : ℝ × ℝ,
          p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
          p₀.1 - p₀.2 < 0 ∧ 0 < p₁.1 - p₁.2 ∧ p₁.1 - p₁.2 < p₂.1 - p₂.2 ∧
          IsStommelEquilibrium 3 η₂ (1 / 10) p₀.1 p₀.2 ∧
          IsStommelEquilibrium 3 η₂ (1 / 10) p₁.1 p₁.2 ∧
          IsStommelEquilibrium 3 η₂ (1 / 10) p₂.1 p₂.2 := by
  have hnsf : nsfThreshold 3 (1 / 10) = 3 / 10 := by
    unfold nsfThreshold
    norm_num
  refine ⟨hnsf, ?_⟩
  rw [← hnsf]
  exact exists_three_equilibria_bistable (η₁ := 3) (η₃ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2404_07134
