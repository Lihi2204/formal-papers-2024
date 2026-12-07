module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Solar Background Model `S-AtmoI`

Formalizes Section 2.1 of Ha Pham, Florian Faucher, Damien Fournier, Hélène Barucq, and Laurent
Gizon, *Assembling algorithm for Green's tensors and absorbing boundary conditions for Galbrun's
equation in radial symmetry* (`arXiv:2401.17080v2`): inverse scale heights, the radial Poisson
gravitational potential, hydrostatic equilibrium deviation, and the spherically symmetric
stratified background model `S-AtmoI` with an isothermal exponential atmosphere.

## Main declarations

- `Papers.arxiv_2401_17080.invScaleHeight`: Inverse scale height
  $\alpha_{\mathfrak{g}}(r) = -\mathfrak{g}'(r) / \mathfrak{g}(r)$.
- `Papers.arxiv_2401_17080.gravPotentialDeriv`: Radial derivative $\phi_0'(r)$ of the
  Poisson gravitational potential, with `poisson_radial_eq` and `deriv_gravPotentialDeriv`.
- `Papers.arxiv_2401_17080.hydrostaticDeviation`: Dimensionless hydrostatic equilibrium
  deviation $E_{\mathrm{he}}$ and its equivalence with $p_0' = -\rho_0 \phi_0'$.
- `Papers.arxiv_2401_17080.SolarBackground`: Spherically symmetric stratified background
  medium satisfying adiabaticity, radial Poisson gravity, interior hydrostatic equilibrium,
  and isothermal exponential atmospheric structure for $r \ge r_{\mathrm{a}}$.

## Source correspondence

- `sections/2.notations_v3.tex`: Equations `scale_heights::def`, `assump:g1`, `gravpot::r`,
  `eq:hydrostatic`, and `specialfeaturesatmo`.

## Formalization Notes

None in the definitions and identities of this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_17080

open scoped Real

/-! ### Inverse scale height -/

/-- Inverse scale height $\alpha_{\mathfrak{g}}(r) := -\mathfrak{g}'(r) / \mathfrak{g}(r)$ of a
real-valued radial function. -/
noncomputable def invScaleHeight (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(deriv g r) / g r

theorem invScaleHeight_def (g : ℝ → ℝ) (r : ℝ) :
    invScaleHeight g r = -(deriv g r) / g r :=
  rfl

@[simp]
theorem invScaleHeight_const (c r : ℝ) :
    invScaleHeight (fun _ ↦ c) r = 0 := by
  simp [invScaleHeight]

theorem invScaleHeight_congr_nhds {g₁ g₂ : ℝ → ℝ} {r : ℝ} (h : g₁ =ᶠ[nhds r] g₂) :
    invScaleHeight g₁ r = invScaleHeight g₂ r := by
  rw [invScaleHeight, invScaleHeight, h.deriv_eq, h.eq_of_nhds]

theorem invScaleHeight_mul {g₁ g₂ : ℝ → ℝ} {r : ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ r) (hg₂ : DifferentiableAt ℝ g₂ r)
    (h₁ : g₁ r ≠ 0) (h₂ : g₂ r ≠ 0) :
    invScaleHeight (fun t ↦ g₁ t * g₂ t) r =
      invScaleHeight g₁ r + invScaleHeight g₂ r := by
  rw [invScaleHeight, invScaleHeight, invScaleHeight, deriv_fun_mul hg₁ hg₂]
  field_simp [h₁, h₂]
  ring

theorem invScaleHeight_sq {g : ℝ → ℝ} {r : ℝ}
    (hg : DifferentiableAt ℝ g r) (h0 : g r ≠ 0) :
    invScaleHeight (fun t ↦ g t ^ 2) r = 2 * invScaleHeight g r := by
  have hsq : (fun t ↦ g t ^ 2) = (fun t ↦ g t * g t) := by
    ext t; ring
  rw [hsq, invScaleHeight_mul hg hg h0 h0]
  ring

theorem invScaleHeight_const_mul {g : ℝ → ℝ} {c r : ℝ} (hc : c ≠ 0) :
    invScaleHeight (fun t ↦ c * g t) r = invScaleHeight g r := by
  rw [invScaleHeight, invScaleHeight, deriv_const_mul_field]
  field_simp [hc]

theorem invScaleHeight_exp_linear (c a r₀ r : ℝ) (hc : c ≠ 0) :
    invScaleHeight (fun t ↦ c * Real.exp (-a * (t - r₀))) r = a := by
  rw [invScaleHeight]
  have hd : HasDerivAt (fun t ↦ c * Real.exp (-a * (t - r₀)))
      (c * (Real.exp (-a * (r - r₀)) * (-a))) r := by
    have h1 : HasDerivAt (fun t ↦ -a * (t - r₀)) (-a) r := by
      simpa using ((hasDerivAt_id r).sub_const r₀).const_mul (-a)
    simpa [mul_assoc] using (h1.exp).const_mul c
  rw [hd.deriv]
  have hexp : Real.exp (-a * (r - r₀)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hc, hexp]

/-! ### Radial Poisson gravitational potential -/

/-- Radial derivative $\phi_0'(r) = \frac{4\pi G R_{\mathrm{S}}^2}{r^2} \int_0^r \rho_0(s) s^2\,
\mathrm{d}s$ of the gravitational potential solving the radial Poisson equation. -/
noncomputable def gravPotentialDeriv (G Rsun : ℝ) (ρ₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (4 * Real.pi * G * Rsun ^ 2 / r ^ 2) * ∫ s in (0 : ℝ)..r, ρ₀ s * s ^ 2

theorem gravPotentialDeriv_def (G Rsun : ℝ) (ρ₀ : ℝ → ℝ) (r : ℝ) :
    gravPotentialDeriv G Rsun ρ₀ r =
      (4 * Real.pi * G * Rsun ^ 2 / r ^ 2) * ∫ s in (0 : ℝ)..r, ρ₀ s * s ^ 2 :=
  rfl

theorem mul_sq_gravPotentialDeriv {G Rsun : ℝ} {ρ₀ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * gravPotentialDeriv G Rsun ρ₀ r =
      4 * Real.pi * G * Rsun ^ 2 * ∫ s in (0 : ℝ)..r, ρ₀ s * s ^ 2 := by
  rw [gravPotentialDeriv]
  field_simp [hr]

theorem hasDerivAt_mul_sq_gravPotentialDeriv {G Rsun : ℝ} {ρ₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : ContinuousOn ρ₀ (Set.Ici 0)) :
    HasDerivAt (fun t ↦ t ^ 2 * gravPotentialDeriv G Rsun ρ₀ t)
      (4 * Real.pi * G * Rsun ^ 2 * (ρ₀ r * r ^ 2)) r := by
  have heq : (fun t ↦ t ^ 2 * gravPotentialDeriv G Rsun ρ₀ t) =ᶠ[nhds r]
      (fun t ↦ 4 * Real.pi * G * Rsun ^ 2 * ∫ s in (0 : ℝ)..t, ρ₀ s * s ^ 2) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact mul_sq_gravPotentialDeriv (ne_of_gt ht)
  have hint : IntervalIntegrable (fun s ↦ ρ₀ s * s ^ 2) MeasureTheory.volume 0 r := by
    have hcont : ContinuousOn (fun s ↦ ρ₀ s * s ^ 2) (Set.uIcc 0 r) := by
      have hsub : Set.uIcc 0 r ⊆ Set.Ici 0 := by
        rw [Set.uIcc_of_le (le_of_lt hr)]
        exact fun x hx ↦ hx.1
      exact (hρ.mono hsub).mul (continuousOn_pow 2)
    exact hcont.intervalIntegrable
  have hcontAt : ContinuousAt (fun s ↦ ρ₀ s * s ^ 2) r :=
    (hρ.continuousAt (Ici_mem_nhds hr)).mul (continuous_pow 2).continuousAt
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ ρ₀ s * s ^ 2) (nhds r) MeasureTheory.volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (((hρ.mono Set.Ioi_subset_Ici_self).mul (continuousOn_pow 2)).aestronglyMeasurable
        measurableSet_Ioi) (Ioi_mem_nhds hr)
  have hftc : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, ρ₀ s * s ^ 2) (ρ₀ r * r ^ 2) r :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  exact (hftc.const_mul (4 * Real.pi * G * Rsun ^ 2)).congr_of_eventuallyEq heq

/-- Radial Poisson equation $\frac{1}{r^2}(r^2 \phi_0')' = 4\pi G R_{\mathrm{S}}^2 \rho_0$. -/
theorem poisson_radial_eq {G Rsun : ℝ} {ρ₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : ContinuousOn ρ₀ (Set.Ici 0)) :
    deriv (fun t ↦ t ^ 2 * gravPotentialDeriv G Rsun ρ₀ t) r / r ^ 2 =
      4 * Real.pi * G * Rsun ^ 2 * ρ₀ r := by
  rw [(hasDerivAt_mul_sq_gravPotentialDeriv hr hρ).deriv]
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hr0]

theorem hasDerivAt_gravPotentialDeriv {G Rsun : ℝ} {ρ₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : ContinuousOn ρ₀ (Set.Ici 0)) :
    HasDerivAt (gravPotentialDeriv G Rsun ρ₀)
      (4 * Real.pi * G * Rsun ^ 2 * ρ₀ r - 2 / r * gravPotentialDeriv G Rsun ρ₀ r) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h1 := hasDerivAt_mul_sq_gravPotentialDeriv (G := G) (Rsun := Rsun) hr hρ
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
    hpow.inv (pow_ne_zero 2 hr0)
  have hprod := h1.mul h2
  have heq : gravPotentialDeriv G Rsun ρ₀ =ᶠ[nhds r]
      (fun t ↦ (t ^ 2 * gravPotentialDeriv G Rsun ρ₀ t) * (t ^ 2)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    field_simp [ht0]
  have hval :
      4 * Real.pi * G * Rsun ^ 2 * (ρ₀ r * r ^ 2) * (r ^ 2)⁻¹ +
        r ^ 2 * gravPotentialDeriv G Rsun ρ₀ r * (-(2 * r) / (r ^ 2) ^ 2) =
      4 * Real.pi * G * Rsun ^ 2 * ρ₀ r - 2 / r * gravPotentialDeriv G Rsun ρ₀ r := by
    field_simp [hr0]
    ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq heq

/-- Explicit radial second derivative of the gravitational potential:
$\phi_0''(r) = 4\pi G R_{\mathrm{S}}^2 \rho_0(r) - \frac{2}{r}\phi_0'(r)$. -/
theorem deriv_gravPotentialDeriv {G Rsun : ℝ} {ρ₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : ContinuousOn ρ₀ (Set.Ici 0)) :
    deriv (gravPotentialDeriv G Rsun ρ₀) r =
      4 * Real.pi * G * Rsun ^ 2 * ρ₀ r - 2 / r * gravPotentialDeriv G Rsun ρ₀ r :=
  (hasDerivAt_gravPotentialDeriv hr hρ).deriv

theorem gravPotentialDeriv_nonneg {G Rsun : ℝ} {ρ₀ : ℝ → ℝ} {r : ℝ}
    (hG : 0 ≤ G) (hr : 0 ≤ r) (hρ : ∀ s ∈ Set.Icc 0 r, 0 ≤ ρ₀ s) :
    0 ≤ gravPotentialDeriv G Rsun ρ₀ r := by
  rw [gravPotentialDeriv]
  apply mul_nonneg
  · positivity
  · apply intervalIntegral.integral_nonneg hr
    intro s hs
    exact mul_nonneg (hρ s hs) (sq_nonneg s)

/-! ### Hydrostatic equilibrium deviation -/

/-- Dimensionless hydrostatic equilibrium deviation
$E_{\mathrm{he}}(r) := \phi_0'(r) / c_0^2(r) - \alpha_{p_0}(r) / \gamma(r)$. -/
noncomputable def hydrostaticDeviation
    (G Rsun : ℝ) (ρ₀ γ p₀ c₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  gravPotentialDeriv G Rsun ρ₀ r / c₀ r ^ 2 - invScaleHeight p₀ r / γ r

theorem hydrostaticDeviation_def
    (G Rsun : ℝ) (ρ₀ γ p₀ c₀ : ℝ → ℝ) (r : ℝ) :
    hydrostaticDeviation G Rsun ρ₀ γ p₀ c₀ r =
      gravPotentialDeriv G Rsun ρ₀ r / c₀ r ^ 2 - invScaleHeight p₀ r / γ r :=
  rfl

/-- Under adiabaticity $c_0^2 \rho_0 = \gamma p_0$, vanishing hydrostatic deviation
$E_{\mathrm{he}}(r) = 0$ is equivalent to hydrostatic equilibrium
$p_0'(r) = -\rho_0(r) \phi_0'(r)$. -/
theorem hydrostaticDeviation_eq_zero_iff {G Rsun : ℝ} {ρ₀ γ p₀ c₀ : ℝ → ℝ} {r : ℝ}
    (hγ : γ r ≠ 0) (hp : p₀ r ≠ 0) (hc : c₀ r ≠ 0)
    (hadiab : c₀ r ^ 2 * ρ₀ r = γ r * p₀ r) :
    hydrostaticDeviation G Rsun ρ₀ γ p₀ c₀ r = 0 ↔
      deriv p₀ r = -ρ₀ r * gravPotentialDeriv G Rsun ρ₀ r := by
  rw [hydrostaticDeviation, invScaleHeight, sub_eq_zero]
  have h2 : c₀ r ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro h
    have hmul : gravPotentialDeriv G Rsun ρ₀ r * (γ r * p₀ r) = -(deriv p₀ r) * c₀ r ^ 2 := by
      have h' := congrArg (fun x ↦ x * (c₀ r ^ 2 * (γ r * p₀ r))) h
      field_simp [h2, hγ, hp] at h'
      linarith
    rw [← hadiab] at hmul
    have h3 : c₀ r ^ 2 * (deriv p₀ r + ρ₀ r * gravPotentialDeriv G Rsun ρ₀ r) = 0 := by
      linarith
    rcases mul_eq_zero.mp h3 with hc0 | hsum
    · exact absurd hc0 h2
    · linarith
  · intro h
    rw [h]
    field_simp [h2, hγ, hp]
    linear_combination -gravPotentialDeriv G Rsun ρ₀ r * hadiab

/-! ### Spherically symmetric stratified solar background model -/

/-- Spherically symmetric stratified background medium (model `S-AtmoI`) satisfying adiabaticity,
radial Poisson gravity, interior hydrostatic equilibrium on $[0, r_{\mathrm{s}}]$, non-positive
decreasing hydrostatic deviation on $[0, \infty)$, and an isothermal exponential atmosphere for
$r \ge r_{\mathrm{a}}$. -/
structure SolarBackground where
  /-- Solar radius $R_{\mathrm{S}} > 0$. -/
  Rsun : ℝ
  /-- Gravitational constant $G \ge 0$. -/
  G : ℝ
  /-- Outer radius $r_{\mathrm{s}}$ of the hydrostatic interior. -/
  rs : ℝ
  /-- Inner radius $r_{\mathrm{a}} > r_{\mathrm{s}}$ of the isothermal atmosphere. -/
  ra : ℝ
  /-- Radial background density $\rho_0$. -/
  rho0 : ℝ → ℝ
  /-- Radial adiabatic index $\gamma$. -/
  gamma : ℝ → ℝ
  /-- Radial background pressure $p_0$. -/
  p0 : ℝ → ℝ
  /-- Radial sound speed $c_0$. -/
  c0 : ℝ → ℝ
  /-- Frequency- and radius-dependent attenuation $\Gamma(\omega, r)$. -/
  Gamma : ℝ → ℝ → ℝ
  /-- Constant atmospheric attenuation $\Gamma_{\mathrm{a}}(\omega)$ for $r \ge r_{\mathrm{a}}$. -/
  Gamma_a : ℝ → ℝ
  /-- Constant atmospheric adiabatic index $\gamma_{\mathrm{a}}$ for $r \ge r_{\mathrm{a}}$. -/
  gamma_a : ℝ
  /-- Constant atmospheric sound speed $c_{\mathrm{a}}$ for $r \ge r_{\mathrm{a}}$. -/
  c_a : ℝ
  /-- Constant atmospheric inverse scale height $\alpha_{\mathrm{a}} > 0$. -/
  alpha_a : ℝ
  Rsun_pos : 0 < Rsun
  G_nonneg : 0 ≤ G
  rs_pos : 0 < rs
  rs_lt_ra : rs < ra
  alpha_a_pos : 0 < alpha_a
  contDiff_rho0 : ContDiffOn ℝ 2 rho0 (Set.Ici 0)
  contDiff_gamma : ContDiffOn ℝ 2 gamma (Set.Ici 0)
  contDiff_Gamma : ∀ ω, ContDiffOn ℝ 2 (Gamma ω) (Set.Ici 0)
  contDiff_p0 : ContDiffOn ℝ 3 p0 (Set.Ici 0)
  Gamma_nonneg : ∀ ω r, 0 ≤ r → 0 ≤ Gamma ω r
  one_lt_gamma : ∀ r, 0 ≤ r → 1 < gamma r
  gamma_lt_two : ∀ r, 0 ≤ r → gamma r < 2
  rho0_pos : ∀ r, 0 ≤ r → 0 < rho0 r
  p0_pos : ∀ r, 0 ≤ r → 0 < p0 r
  c0_pos : ∀ r, 0 ≤ r → 0 < c0 r
  adiabatic : ∀ r, 0 ≤ r → c0 r ^ 2 * rho0 r = gamma r * p0 r
  strictMono_div_c0 : StrictMonoOn (fun r ↦ r / c0 r) (Set.Ici 0)
  hydrostatic_interior :
    ∀ r ∈ Set.Icc 0 rs, hydrostaticDeviation G Rsun rho0 gamma p0 c0 r = 0
  hydrostatic_nonpos :
    ∀ r, 0 ≤ r → hydrostaticDeviation G Rsun rho0 gamma p0 c0 r ≤ 0
  hydrostatic_antitone :
    AntitoneOn (hydrostaticDeviation G Rsun rho0 gamma p0 c0) (Set.Ici 0)
  Gamma_atmo : ∀ ω r, ra ≤ r → Gamma ω r = Gamma_a ω
  gamma_atmo : ∀ r, ra ≤ r → gamma r = gamma_a
  c0_atmo : ∀ r, ra ≤ r → c0 r = c_a
  rho0_atmo : ∀ r, ra ≤ r → rho0 r = rho0 ra * Real.exp (-alpha_a * (r - ra))

namespace SolarBackground

variable (B : SolarBackground)

/-- Radial derivative $\phi_0'(r)$ of the background gravitational potential. -/
noncomputable def phi0Deriv (r : ℝ) : ℝ :=
  gravPotentialDeriv B.G B.Rsun B.rho0 r

theorem phi0Deriv_def (r : ℝ) :
    B.phi0Deriv r = gravPotentialDeriv B.G B.Rsun B.rho0 r :=
  rfl

/-- Hydrostatic equilibrium deviation $E_{\mathrm{he}}(r)$ of the background model. -/
noncomputable def Ehe (r : ℝ) : ℝ :=
  hydrostaticDeviation B.G B.Rsun B.rho0 B.gamma B.p0 B.c0 r

theorem Ehe_def (r : ℝ) :
    B.Ehe r = hydrostaticDeviation B.G B.Rsun B.rho0 B.gamma B.p0 B.c0 r :=
  rfl

theorem ra_pos : 0 < B.ra := lt_trans B.rs_pos B.rs_lt_ra

theorem one_lt_gamma_a : 1 < B.gamma_a := by
  rw [← B.gamma_atmo B.ra le_rfl]
  exact B.one_lt_gamma B.ra (le_of_lt B.ra_pos)

theorem gamma_a_lt_two : B.gamma_a < 2 := by
  rw [← B.gamma_atmo B.ra le_rfl]
  exact B.gamma_lt_two B.ra (le_of_lt B.ra_pos)

theorem gamma_a_pos : 0 < B.gamma_a := lt_trans zero_lt_one B.one_lt_gamma_a

theorem c_a_pos : 0 < B.c_a := by
  rw [← B.c0_atmo B.ra le_rfl]
  exact B.c0_pos B.ra (le_of_lt B.ra_pos)

theorem Gamma_a_nonneg (ω : ℝ) : 0 ≤ B.Gamma_a ω := by
  rw [← B.Gamma_atmo ω B.ra le_rfl]
  exact B.Gamma_nonneg ω B.ra (le_of_lt B.ra_pos)

theorem gamma_pos {r : ℝ} (hr : 0 ≤ r) : 0 < B.gamma r :=
  lt_trans zero_lt_one (B.one_lt_gamma r hr)

theorem c0_sq_eq {r : ℝ} (hr : 0 ≤ r) :
    B.c0 r ^ 2 = B.gamma r * B.p0 r / B.rho0 r := by
  have hρ : B.rho0 r ≠ 0 := ne_of_gt (B.rho0_pos r hr)
  rw [eq_div_iff hρ]
  exact B.adiabatic r hr

theorem c0_eq_sqrt {r : ℝ} (hr : 0 ≤ r) :
    B.c0 r = Real.sqrt (B.gamma r * B.p0 r / B.rho0 r) := by
  rw [← B.c0_sq_eq hr, Real.sqrt_sq (le_of_lt (B.c0_pos r hr))]

theorem contDiffOn_c0_sq : ContDiffOn ℝ 2 (fun r ↦ B.c0 r ^ 2) (Set.Ici 0) := by
  have h : Set.EqOn (fun r ↦ B.c0 r ^ 2) (fun r ↦ B.gamma r * B.p0 r / B.rho0 r) (Set.Ici 0) :=
    fun r hr ↦ B.c0_sq_eq hr
  have hp2 : ContDiffOn ℝ 2 B.p0 (Set.Ici 0) := B.contDiff_p0.of_le (by norm_num)
  exact ((B.contDiff_gamma.mul hp2).div B.contDiff_rho0
    (fun r hr ↦ ne_of_gt (B.rho0_pos r hr))).congr h

theorem contDiffOn_c0 : ContDiffOn ℝ 2 B.c0 (Set.Ici 0) := by
  have h : Set.EqOn B.c0 (fun r ↦ Real.sqrt (B.c0 r ^ 2)) (Set.Ici 0) :=
    fun r hr ↦ (Real.sqrt_sq (le_of_lt (B.c0_pos r hr))).symm
  refine ContDiffOn.congr ?_ h
  intro r hr
  have hpos : B.c0 r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr))
  exact (Real.contDiffAt_sqrt hpos).contDiffWithinAt.comp r (B.contDiffOn_c0_sq r hr)
    (Set.mapsTo_univ _ _)

theorem differentiableAt_rho0 {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ B.rho0 r :=
  (B.contDiff_rho0.contDiffAt (Ici_mem_nhds hr)).differentiableAt (by norm_num)

theorem differentiableAt_gamma {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ B.gamma r :=
  (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr)).differentiableAt (by norm_num)

theorem differentiableAt_p0 {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ B.p0 r :=
  (B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)).differentiableAt (by norm_num)

theorem differentiableAt_c0 {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ B.c0 r :=
  (B.contDiffOn_c0.contDiffAt (Ici_mem_nhds hr)).differentiableAt (by norm_num)

theorem differentiableAt_c0_sq {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun t ↦ B.c0 t ^ 2) r :=
  (B.contDiffOn_c0_sq.contDiffAt (Ici_mem_nhds hr)).differentiableAt (by norm_num)

theorem differentiableAt_Gamma (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (B.Gamma ω) r :=
  ((B.contDiff_Gamma ω).contDiffAt (Ici_mem_nhds hr)).differentiableAt (by norm_num)

theorem differentiableAt_phi0Deriv {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ B.phi0Deriv r :=
  (hasDerivAt_gravPotentialDeriv hr B.contDiff_rho0.continuousOn).differentiableAt

theorem deriv_phi0Deriv {r : ℝ} (hr : 0 < r) :
    deriv B.phi0Deriv r = 4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 r - 2 / r * B.phi0Deriv r :=
  deriv_gravPotentialDeriv hr B.contDiff_rho0.continuousOn

theorem differentiableAt_invScaleHeight_p0 {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (invScaleHeight B.p0) r := by
  have h1 : ContDiffAt ℝ 3 B.p0 r := B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)
  have h2 : ContDiffAt ℝ 2 (deriv B.p0) r := h1.derivWithin (by norm_num)
  have hd : DifferentiableAt ℝ (deriv B.p0) r := h2.differentiableAt (by norm_num)
  exact hd.neg.div (B.differentiableAt_p0 hr) (ne_of_gt (B.p0_pos r (le_of_lt hr)))

theorem differentiableAt_Ehe {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ B.Ehe r := by
  have h1 : DifferentiableAt ℝ (fun t ↦ B.phi0Deriv t / B.c0 t ^ 2) r :=
    (B.differentiableAt_phi0Deriv hr).div (B.differentiableAt_c0_sq hr)
      (pow_ne_zero 2 (ne_of_gt (B.c0_pos r (le_of_lt hr))))
  have h2 : DifferentiableAt ℝ (fun t ↦ invScaleHeight B.p0 t / B.gamma t) r :=
    (B.differentiableAt_invScaleHeight_p0 hr).div (B.differentiableAt_gamma hr)
      (ne_of_gt (B.gamma_pos (le_of_lt hr)))
  exact h1.sub h2

/-- Adiabatic scale-height relation $\alpha_{c_0^2} + \alpha_{\rho_0} = \alpha_{\gamma p_0}$. -/
theorem invScaleHeight_c0_sq_add_rho0 {r : ℝ} (hr : 0 < r) :
    invScaleHeight (fun t ↦ B.c0 t ^ 2) r + invScaleHeight B.rho0 r =
      invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r := by
  have hr0 : 0 ≤ r := le_of_lt hr
  rw [← invScaleHeight_mul (B.differentiableAt_c0_sq hr) (B.differentiableAt_rho0 hr)
    (pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr0))) (ne_of_gt (B.rho0_pos r hr0))]
  apply invScaleHeight_congr_nhds
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact B.adiabatic t (le_of_lt ht)

/-- Atmospheric pressure identity $p_0(r) = \frac{c_{\mathrm{a}}^2}{\gamma_{\mathrm{a}}} \rho_0(r)$
for $r \ge r_{\mathrm{a}}$. -/
theorem p0_atmo {r : ℝ} (hr : B.ra ≤ r) :
    B.p0 r = (B.c_a ^ 2 / B.gamma_a) * B.rho0 r := by
  have hr0 : 0 ≤ r := le_trans (le_of_lt B.ra_pos) hr
  have had := B.adiabatic r hr0
  rw [B.c0_atmo r hr, B.gamma_atmo r hr] at had
  have hγ : B.gamma_a ≠ 0 := ne_of_gt B.gamma_a_pos
  field_simp [hγ]
  linarith

theorem invScaleHeight_rho0_atmo {r : ℝ} (hr : B.ra < r) :
    invScaleHeight B.rho0 r = B.alpha_a := by
  have heq : B.rho0 =ᶠ[nhds r] (fun t ↦ B.rho0 B.ra * Real.exp (-B.alpha_a * (t - B.ra))) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact B.rho0_atmo t (le_of_lt ht)
  rw [invScaleHeight_congr_nhds heq]
  exact invScaleHeight_exp_linear _ _ _ _ (ne_of_gt (B.rho0_pos B.ra (le_of_lt B.ra_pos)))

theorem invScaleHeight_p0_atmo {r : ℝ} (hr : B.ra < r) :
    invScaleHeight B.p0 r = B.alpha_a := by
  have heq : B.p0 =ᶠ[nhds r] (fun t ↦ (B.c_a ^ 2 / B.gamma_a) * B.rho0 t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact B.p0_atmo (le_of_lt ht)
  rw [invScaleHeight_congr_nhds heq]
  have hc : B.c_a ^ 2 / B.gamma_a ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (ne_of_gt B.c_a_pos)) (ne_of_gt B.gamma_a_pos)
  rw [invScaleHeight_const_mul hc, B.invScaleHeight_rho0_atmo hr]

theorem invScaleHeight_gamma_p0_atmo {r : ℝ} (hr : B.ra < r) :
    invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r = B.alpha_a := by
  have heq : (fun t ↦ B.gamma t * B.p0 t) =ᶠ[nhds r] (fun t ↦ B.c_a ^ 2 * B.rho0 t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 : 0 ≤ t := le_of_lt (lt_trans B.ra_pos ht)
    rw [← B.adiabatic t ht0, B.c0_atmo t (le_of_lt ht)]
  rw [invScaleHeight_congr_nhds heq]
  rw [invScaleHeight_const_mul (pow_ne_zero 2 (ne_of_gt B.c_a_pos)),
    B.invScaleHeight_rho0_atmo hr]

theorem deriv_invScaleHeight_gamma_p0_atmo {r : ℝ} (hr : B.ra < r) :
    deriv (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r = 0 := by
  have heq : invScaleHeight (fun t ↦ B.gamma t * B.p0 t) =ᶠ[nhds r] (fun _ ↦ B.alpha_a) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact B.invScaleHeight_gamma_p0_atmo ht
  rw [heq.deriv_eq, deriv_const]

end SolarBackground

end Papers.arxiv_2401_17080
