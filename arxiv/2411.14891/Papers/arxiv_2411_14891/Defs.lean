module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Non-Equilibrium Marshak Waves in Non-Homogeneous Media

Canonical carriers, derived similarity parameters, physical profiles, and exact differential /
integral solution predicates for the non-equilibrium gray diffusion and radiative transfer
Marshak wave model in inhomogeneous planar media (`arXiv:2411.14891v1`).

## Main declarations

- `MaterialModel`, `MaterialModel.IsPhysical`: physical constants (`c`, `a`, `G`, `G'`, `Fmat`,
  `rho0`, `T0`) and power-law exponents (`alpha`, `alpha'`, `lam`, `lam'`, `beta`, `mu`) defining
  the opacity and material energy density laws, together with physical positivity/sign conditions.
- `MaterialModel.tau`, `MaterialModel.omega`, `MaterialModel.delta`, `MaterialModel.betaC`,
  `MaterialModel.betaCPrime`: similarity exponents `(tau, omega, delta)` and critical material
  exponents `(betaC, betaCPrime)`.
- `MaterialModel.diffCoeffK`, `MaterialModel.absCoeffM`, `MaterialModel.matCoeffP`,
  `MaterialModel.dimA`, `MaterialModel.dimB`, `MaterialModel.simScale`: dimensional PDE
  coefficients `(K, M, P)`, dimensionless similarity parameters `(A, B)`, and similarity scale.
- `SatisfiesPhysicalPDEAt`, `SatisfiesClosedPDEAt`, `SatisfiesLiteralEqUformAt`,
  `SatisfiesSimODEAt`, `SatisfiesMarshakBCAt`, `SatisfiesGrayTransportAt`: pointwise differential
  and integral predicates using `HasDerivAt` and `intervalIntegral`.
- `samplePhysicalModel`, `samplePhysicalModel_isPhysical`: non-degenerate intended-domain witness.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2411.14891v1`):
- Section 2, Eqs. `(1)`–`(16)` (`\label{eq:main_eq}`–`PDEF`).
- Section 3, Eqs. `(17)`–`(30)` (`tau_ss`–`xheat`).
- Section 3.1, Eqs. `(34)`–`(35)` (`\label{eq:betac}`–`\label{eq:betac_p}`).
- Section 3.4, Eqs. `(44)`–`(50)`.
- Section 4.1, Eqs. `(51)`–`(55)`.

## Formalization Notes

- In Eq. `(13)` (`\label{eq:Uform}`, `manuscript.tex:299`) and Eq. `(43)` (`\label{eq:ueq}`,
  `manuscript.tex:760`), the exponent of `U` is printed as `-alpha'/4` instead of
  `1 - (alpha' + beta)/4`. `SatisfiesClosedPDEAt` formalizes the consistent exponent
  `1 - (alpha' + beta)/4` (matching Eqs. `(2)`, `(11)`, `(28)`, and Appendix A), while
  `SatisfiesLiteralEqUformAt` records the literal printed form for the disproof in
  `ClosedFormPDE.lean`.
-/

namespace Papers.arxiv_2411_14891

/-! ### 1. Material Model and Physical Admissibility -/

/-- Physical constants and power-law material/opacity exponents for the planar non-equilibrium
Marshak wave problem (`manuscript.tex`, Section 2, Eqs. `(1)`–`(11)`). -/
@[ext]
public structure MaterialModel where
  /-- Speed of light `c`. -/
  c : ℝ
  /-- Radiation constant `a`. -/
  a : ℝ
  /-- Total opacity prefactor `\mathcal{G}`. -/
  G : ℝ
  /-- Absorption opacity prefactor `\mathcal{G}'`. -/
  G' : ℝ
  /-- Material energy density prefactor `\mathcal{F}`. -/
  Fmat : ℝ
  /-- Reference spatial mass density `\rho_0`. -/
  rho0 : ℝ
  /-- Reference surface temperature `T_0`. -/
  T0 : ℝ
  /-- Total opacity temperature exponent `\alpha`. -/
  alpha : ℝ
  /-- Absorption opacity temperature exponent `\alpha'`. -/
  alpha' : ℝ
  /-- Total opacity density exponent `\lambda`. -/
  lam : ℝ
  /-- Absorption opacity density exponent `\lambda'`. -/
  lam' : ℝ
  /-- Material energy density temperature exponent `\beta`. -/
  beta : ℝ
  /-- Material energy density density exponent offset `\mu`. -/
  mu : ℝ

/-- Physical admissibility predicate for `MaterialModel`: positive dimensional constants and
non-negative exponents with `mu ≤ 1` (`manuscript.tex:268-271`). -/
@[ext]
public structure MaterialModel.IsPhysical (m : MaterialModel) : Prop where
  /-- Speed of light is positive. -/
  c_pos : 0 < m.c
  /-- Radiation constant is positive. -/
  a_pos : 0 < m.a
  /-- Total opacity constant is positive. -/
  G_pos : 0 < m.G
  /-- Absorption opacity constant is positive. -/
  G'_pos : 0 < m.G'
  /-- Material energy density constant is positive. -/
  Fmat_pos : 0 < m.Fmat
  /-- Reference density is positive. -/
  rho0_pos : 0 < m.rho0
  /-- Reference surface temperature is positive. -/
  T0_pos : 0 < m.T0
  /-- Total opacity temperature exponent is non-negative. -/
  alpha_nonneg : 0 ≤ m.alpha
  /-- Absorption opacity temperature exponent is non-negative. -/
  alpha'_nonneg : 0 ≤ m.alpha'
  /-- Total opacity density exponent is non-negative. -/
  lam_nonneg : 0 ≤ m.lam
  /-- Absorption opacity density exponent is non-negative. -/
  lam'_nonneg : 0 ≤ m.lam'
  /-- Material energy temperature exponent is non-negative. -/
  beta_nonneg : 0 ≤ m.beta
  /-- Material density exponent offset is non-negative. -/
  mu_nonneg : 0 ≤ m.mu
  /-- Material density exponent offset satisfies `mu ≤ 1`. -/
  mu_le_one : m.mu ≤ 1

/-- Triple of self-similar scaling exponents `(tau, omega, delta)`. -/
@[ext]
public structure SimilarityExponents where
  /-- Temporal drive temperature exponent `\tau`. -/
  tau : ℝ
  /-- Spatial density power-law exponent `\omega`. -/
  omega : ℝ
  /-- Similarity coordinate propagation exponent `\delta`. -/
  delta : ℝ

public section

namespace MaterialModel

/-- Boundary radiation energy density prefactor `E_0 = a * T_0^4` (Eq. `(8)`). -/
noncomputable def E0 (m : MaterialModel) : ℝ := m.a * m.T0 ^ (4 : ℕ)

/-- Definitional formula for `MaterialModel.E0`. -/
theorem E0_def (m : MaterialModel) : m.E0 = m.a * m.T0 ^ (4 : ℕ) := by rfl

/-- Positivity of `E0` for a physical `MaterialModel`. -/
theorem E0_pos {m : MaterialModel} (hm : m.IsPhysical) : 0 < m.E0 := by
  rw [E0_def]
  exact mul_pos hm.a_pos (pow_pos hm.T0_pos 4)

/-- Average opacity temperature exponent `\overline{\alpha} = (\alpha + \alpha') / 2`. -/
noncomputable def alphaBar (m : MaterialModel) : ℝ := (m.alpha + m.alpha') / 2

/-- Definitional formula for `MaterialModel.alphaBar`. -/
theorem alphaBar_def (m : MaterialModel) : m.alphaBar = (m.alpha + m.alpha') / 2 := by rfl

/-- Average opacity density exponent `\overline{\lambda} = (\lambda + \lambda') / 2`. -/
noncomputable def lamBar (m : MaterialModel) : ℝ := (m.lam + m.lam') / 2

/-- Definitional formula for `MaterialModel.lamBar`. -/
theorem lamBar_def (m : MaterialModel) : m.lamBar = (m.lam + m.lam') / 2 := by rfl

/-- Denominator `(\beta - 4)(1 + \lambda') + \alpha'(1 - \mu)` of `\tau` (Eq. `(17)`). -/
noncomputable def tauDenom (m : MaterialModel) : ℝ :=
  (m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu)

/-- Definitional formula for `MaterialModel.tauDenom`. -/
theorem tauDenom_def (m : MaterialModel) :
    m.tauDenom = (m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu) := by rfl

/-- Denominator `(\beta - 4)(2 + \lambda + \lambda') + (\alpha + \alpha')(1 - \mu)` of `\omega`
(Eq. `(18)`). -/
noncomputable def omegaDenom (m : MaterialModel) : ℝ :=
  (m.beta - 4) * (2 + m.lam + m.lam') + (m.alpha + m.alpha') * (1 - m.mu)

/-- Definitional formula for `MaterialModel.omegaDenom`. -/
theorem omegaDenom_def (m : MaterialModel) :
    m.omegaDenom = (m.beta - 4) * (2 + m.lam + m.lam') + (m.alpha + m.alpha') * (1 - m.mu) := by
  rfl

/-- Self-similar surface temperature exponent `\tau` (Eq. `(17)`). -/
noncomputable def tau (m : MaterialModel) : ℝ := (1 - m.mu) / m.tauDenom

/-- Definitional formula for `MaterialModel.tau`. -/
theorem tau_def (m : MaterialModel) : m.tau = (1 - m.mu) / m.tauDenom := by rfl

/-- Self-similar spatial density exponent `\omega` (Eq. `(18)`). -/
noncomputable def omega (m : MaterialModel) : ℝ := 2 * (m.beta - 4) / m.omegaDenom

/-- Definitional formula for `MaterialModel.omega`. -/
theorem omega_def (m : MaterialModel) : m.omega = 2 * (m.beta - 4) / m.omegaDenom := by rfl

/-- Similarity propagation exponent `\delta = (1 + \alpha \tau) / (2 - \omega(\lambda + 1))`
(Eq. `(24)`, first expression). -/
noncomputable def delta (m : MaterialModel) : ℝ :=
  (1 + m.alpha * m.tau) / (2 - m.omega * (m.lam + 1))

/-- Definitional formula for `MaterialModel.delta`. -/
theorem delta_def (m : MaterialModel) :
    m.delta = (1 + m.alpha * m.tau) / (2 - m.omega * (m.lam + 1)) := by rfl

/-- Explicit rational form of `\delta` in terms of material exponents (Eq. `(24)`, second
expression). -/
noncomputable def deltaAlt (m : MaterialModel) : ℝ :=
  (1 / 2 : ℝ) *
    (1 + (m.alpha * (1 - m.mu) + (m.beta - 4) * (1 + m.lam)) /
      (m.alpha' * (1 - m.mu) + (m.beta - 4) * (1 + m.lam')))

/-- Definitional formula for `MaterialModel.deltaAlt`. -/
theorem deltaAlt_def (m : MaterialModel) :
    m.deltaAlt = (1 / 2 : ℝ) *
      (1 + (m.alpha * (1 - m.mu) + (m.beta - 4) * (1 + m.lam)) /
        (m.alpha' * (1 - m.mu) + (m.beta - 4) * (1 + m.lam'))) := by rfl

/-- First critical exponent `\beta_c = 4 - \alpha'(1 - \mu)/(1 + \lambda')` (Eq. `(34)`). -/
noncomputable def betaC (m : MaterialModel) : ℝ :=
  4 - m.alpha' * (1 - m.mu) / (1 + m.lam')

/-- Definitional formula for `MaterialModel.betaC`. -/
theorem betaC_def (m : MaterialModel) :
    m.betaC = 4 - m.alpha' * (1 - m.mu) / (1 + m.lam') := by rfl

/-- Second critical exponent `\beta_c' = 4 - \overline{\alpha}(1 - \mu)/(1 + \overline{\lambda})`
(Eq. `(35)`). -/
noncomputable def betaCPrime (m : MaterialModel) : ℝ :=
  4 - m.alphaBar * (1 - m.mu) / (1 + m.lamBar)

/-- Definitional formula for `MaterialModel.betaCPrime`. -/
theorem betaCPrime_def (m : MaterialModel) :
    m.betaCPrime = 4 - m.alphaBar * (1 - m.mu) / (1 + m.lamBar) := by rfl

/-- Dimensional diffusion coefficient `K` (Eq. `(14)`). -/
noncomputable def diffCoeffK (m : MaterialModel) : ℝ :=
  m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.a ^ (-(m.alpha / 4))

/-- Definitional formula for `MaterialModel.diffCoeffK`. -/
theorem diffCoeffK_def (m : MaterialModel) :
    m.diffCoeffK = m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.a ^ (-(m.alpha / 4)) := by rfl

/-- Positivity of `diffCoeffK` for a physical `MaterialModel`. -/
theorem diffCoeffK_pos {m : MaterialModel} (hm : m.IsPhysical) : 0 < m.diffCoeffK := by
  rw [diffCoeffK_def]
  exact mul_pos
    (mul_pos (div_pos (mul_pos hm.c_pos hm.G_pos) (by norm_num))
      (Real.rpow_pos_of_pos hm.rho0_pos _))
    (Real.rpow_pos_of_pos hm.a_pos _)

/-- Dimensional absorption coupling coefficient `M` (Eq. `(15)`). -/
noncomputable def absCoeffM (m : MaterialModel) : ℝ :=
  m.c / m.G' * m.rho0 ^ (1 + m.lam') * m.a ^ (m.alpha' / 4)

/-- Definitional formula for `MaterialModel.absCoeffM`. -/
theorem absCoeffM_def (m : MaterialModel) :
    m.absCoeffM = m.c / m.G' * m.rho0 ^ (1 + m.lam') * m.a ^ (m.alpha' / 4) := by rfl

/-- Positivity of `absCoeffM` for a physical `MaterialModel`. -/
theorem absCoeffM_pos {m : MaterialModel} (hm : m.IsPhysical) : 0 < m.absCoeffM := by
  rw [absCoeffM_def]
  exact mul_pos
    (mul_pos (div_pos hm.c_pos hm.G'_pos) (Real.rpow_pos_of_pos hm.rho0_pos _))
    (Real.rpow_pos_of_pos hm.a_pos _)

/-- Dimensional material-heating coefficient `P` (Eq. `(16)`). -/
noncomputable def matCoeffP (m : MaterialModel) : ℝ :=
  4 * m.c * m.a ^ ((m.alpha' + m.beta) / 4) * m.rho0 ^ (m.lam' + m.mu) /
    (m.beta * m.G' * m.Fmat)

/-- Definitional formula for `MaterialModel.matCoeffP`. -/
theorem matCoeffP_def (m : MaterialModel) :
    m.matCoeffP =
      4 * m.c * m.a ^ ((m.alpha' + m.beta) / 4) * m.rho0 ^ (m.lam' + m.mu) /
        (m.beta * m.G' * m.Fmat) := by rfl

/-- Positivity of `matCoeffP` for a physical `MaterialModel` with `0 < m.beta`. -/
theorem matCoeffP_pos {m : MaterialModel} (hm : m.IsPhysical) (hbeta : 0 < m.beta) :
    0 < m.matCoeffP := by
  rw [matCoeffP_def]
  exact div_pos
    (mul_pos
      (mul_pos (mul_pos (by norm_num) hm.c_pos) (Real.rpow_pos_of_pos hm.a_pos _))
      (Real.rpow_pos_of_pos hm.rho0_pos _))
    (mul_pos (mul_pos hbeta hm.G'_pos) hm.Fmat_pos)

/-- Dimensionless radiation-coupling constant `\mathcal{A}` (Eq. `(19)`). -/
noncomputable def dimA (m : MaterialModel) : ℝ :=
  m.E0 ^ (-(m.alpha + m.alpha') / (4 * (m.alpha * m.tau + 1))) *
    m.diffCoeffK ^ ((m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1)) * m.absCoeffM

/-- Definitional formula for `MaterialModel.dimA`. -/
theorem dimA_def (m : MaterialModel) :
    m.dimA =
      m.E0 ^ (-(m.alpha + m.alpha') / (4 * (m.alpha * m.tau + 1))) *
        m.diffCoeffK ^ ((m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1)) * m.absCoeffM := by
  rfl

/-- Positivity of `dimA` for a physical `MaterialModel`. -/
theorem dimA_pos {m : MaterialModel} (hm : m.IsPhysical) : 0 < m.dimA := by
  rw [dimA_def]
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos (E0_pos hm) _) (Real.rpow_pos_of_pos (diffCoeffK_pos hm) _))
    (absCoeffM_pos hm)

/-- Dimensionless material-coupling constant `\mathcal{B}` (Eq. `(20)`). -/
noncomputable def dimB (m : MaterialModel) : ℝ :=
  m.E0 ^ ((4 - m.beta - m.alpha - m.alpha') / (4 * (m.alpha * m.tau + 1))) *
    m.diffCoeffK ^ (((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1)) * m.matCoeffP

/-- Definitional formula for `MaterialModel.dimB`. -/
theorem dimB_def (m : MaterialModel) :
    m.dimB =
      m.E0 ^ ((4 - m.beta - m.alpha - m.alpha') / (4 * (m.alpha * m.tau + 1))) *
        m.diffCoeffK ^ (((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1)) *
        m.matCoeffP := by rfl

/-- Positivity of `dimB` for a physical `MaterialModel` with `0 < m.beta`. -/
theorem dimB_pos {m : MaterialModel} (hm : m.IsPhysical) (hbeta : 0 < m.beta) : 0 < m.dimB := by
  rw [dimB_def]
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos (E0_pos hm) _) (Real.rpow_pos_of_pos (diffCoeffK_pos hm) _))
    (matCoeffP_pos hm hbeta)

/-- Characteristic spatial scale `(K E_0^{\alpha/4})^{1 / (2 - \omega(1 + \lambda))}` appearing
in the similarity coordinate `\xi` (Eq. `(23)`). -/
noncomputable def simScale (m : MaterialModel) (omega : ℝ) : ℝ :=
  (m.diffCoeffK * m.E0 ^ (m.alpha / 4)) ^ (1 / (2 - omega * (1 + m.lam)))

/-- Definitional formula for `MaterialModel.simScale`. -/
theorem simScale_def (m : MaterialModel) (omega : ℝ) :
    m.simScale omega = (m.diffCoeffK * m.E0 ^ (m.alpha / 4)) ^ (1 / (2 - omega * (1 + m.lam))) :=
  by rfl

/-- Positivity of `simScale` for a physical `MaterialModel`. -/
theorem simScale_pos {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ) :
    0 < m.simScale omega := by
  rw [simScale_def]
  exact Real.rpow_pos_of_pos (mul_pos (diffCoeffK_pos hm) (Real.rpow_pos_of_pos (E0_pos hm) _)) _

/-- Dimensionless similarity coordinate `\xi(x,t) = x / (t^\delta \cdot \mathrm{simScale})`
(Eq. `(23)`). -/
noncomputable def simCoord (m : MaterialModel) (omega delta x t : ℝ) : ℝ :=
  x / (t ^ delta * m.simScale omega)

/-- Definitional formula for `MaterialModel.simCoord`. -/
theorem simCoord_def (m : MaterialModel) (omega delta x t : ℝ) :
    m.simCoord omega delta x t = x / (t ^ delta * m.simScale omega) := by rfl

/-- Spatial mass density profile `\rho(x) = \rho_0 x^{-\omega}` (Eq. `(6)`). -/
noncomputable def densityProfile (m : MaterialModel) (omega x : ℝ) : ℝ := m.rho0 * x ^ (-omega)

/-- Definitional formula for `MaterialModel.densityProfile`. -/
theorem densityProfile_def (m : MaterialModel) (omega x : ℝ) :
    m.densityProfile omega x = m.rho0 * x ^ (-omega) := by rfl

/-- Boundary surface radiation temperature drive `T_s(t) = T_0 t^\tau` (Eq. `(7)`). -/
noncomputable def surfaceTemp (m : MaterialModel) (tau t : ℝ) : ℝ := m.T0 * t ^ tau

/-- Definitional formula for `MaterialModel.surfaceTemp`. -/
theorem surfaceTemp_def (m : MaterialModel) (tau t : ℝ) :
    m.surfaceTemp tau t = m.T0 * t ^ tau := by rfl

/-- Boundary radiation energy density `E(0, t) = E_0 t^{4\tau}` (Eq. `(8)`). -/
noncomputable def boundaryEnergy (m : MaterialModel) (tau t : ℝ) : ℝ := m.E0 * t ^ (4 * tau)

/-- Definitional formula for `MaterialModel.boundaryEnergy`. -/
theorem boundaryEnergy_def (m : MaterialModel) (tau t : ℝ) :
    m.boundaryEnergy tau t = m.E0 * t ^ (4 * tau) := by rfl

/-- Total macroscopic opacity `k_t(T, \rho) = \mathcal{G}^{-1} T^{-\alpha} \rho^{1+\lambda}`
(Eq. `(9)`). -/
noncomputable def totalOpacity (m : MaterialModel) (T rho : ℝ) : ℝ :=
  (1 / m.G) * T ^ (-m.alpha) * rho ^ (1 + m.lam)

/-- Definitional formula for `MaterialModel.totalOpacity`. -/
theorem totalOpacity_def (m : MaterialModel) (T rho : ℝ) :
    m.totalOpacity T rho = (1 / m.G) * T ^ (-m.alpha) * rho ^ (1 + m.lam) := by rfl

/-- Absorption macroscopic opacity `k_a(T, \rho) = (\mathcal{G}')^{-1} T^{-\alpha'}
\rho^{1+\lambda'}` (Eq. `(10)`). -/
noncomputable def absOpacity (m : MaterialModel) (T rho : ℝ) : ℝ :=
  (1 / m.G') * T ^ (-m.alpha') * rho ^ (1 + m.lam')

/-- Definitional formula for `MaterialModel.absOpacity`. -/
theorem absOpacity_def (m : MaterialModel) (T rho : ℝ) :
    m.absOpacity T rho = (1 / m.G') * T ^ (-m.alpha') * rho ^ (1 + m.lam') := by rfl

/-- Effective elastic scattering opacity `k_s(T, \rho) = k_t(T, \rho) - k_a(T, \rho)`
(Eq. `(54)`). -/
noncomputable def scatteringOpacity (m : MaterialModel) (T rho : ℝ) : ℝ :=
  m.totalOpacity T rho - m.absOpacity T rho

/-- Definitional formula for `MaterialModel.scatteringOpacity`. -/
theorem scatteringOpacity_def (m : MaterialModel) (T rho : ℝ) :
    m.scatteringOpacity T rho = m.totalOpacity T rho - m.absOpacity T rho := by rfl

/-- Radiation diffusion coefficient `D = c / (3 k_t)` (Eq. `(4)`). -/
noncomputable def diffusionCoeff (m : MaterialModel) (T rho : ℝ) : ℝ :=
  m.c / (3 * m.totalOpacity T rho)

/-- Definitional formula for `MaterialModel.diffusionCoeff`. -/
theorem diffusionCoeff_def (m : MaterialModel) (T rho : ℝ) :
    m.diffusionCoeff T rho = m.c / (3 * m.totalOpacity T rho) := by rfl

/-- Material energy density `u(T, \rho) = \mathcal{F} T^\beta \rho^{1-\mu}` (Eq. `(11)`). -/
noncomputable def materialEnergy (m : MaterialModel) (T rho : ℝ) : ℝ :=
  m.Fmat * T ^ m.beta * rho ^ (1 - m.mu)

/-- Definitional formula for `MaterialModel.materialEnergy`. -/
theorem materialEnergy_def (m : MaterialModel) (T rho : ℝ) :
    m.materialEnergy T rho = m.Fmat * T ^ m.beta * rho ^ (1 - m.mu) := by rfl

/-- Material temperature `T = (U / a)^{1/4}` recovered from `U = a T^4`. -/
noncomputable def tempOfEnergy (m : MaterialModel) (U : ℝ) : ℝ := (U / m.a) ^ ((1 : ℝ) / 4)

/-- Definitional formula for `MaterialModel.tempOfEnergy`. -/
theorem tempOfEnergy_def (m : MaterialModel) (U : ℝ) :
    m.tempOfEnergy U = (U / m.a) ^ ((1 : ℝ) / 4) := by rfl

/-- Self-similar radiation energy density ansatz `E(x,t) = E_0 t^{4\tau} f(\xi(x,t))`
(Eq. `(21)`). -/
noncomputable def radSimAnsatz (m : MaterialModel) (tau omega delta : ℝ) (f : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  m.E0 * t ^ (4 * tau) * f (m.simCoord omega delta x t)

/-- Definitional formula for `MaterialModel.radSimAnsatz`. -/
theorem radSimAnsatz_def (m : MaterialModel) (tau omega delta : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    m.radSimAnsatz tau omega delta f x t = m.E0 * t ^ (4 * tau) * f (m.simCoord omega delta x t) :=
  by rfl

/-- Self-similar material energy proxy ansatz `U(x,t) = E_0 t^{4\tau} g(\xi(x,t))`
(Eq. `(22)`). -/
noncomputable def matSimAnsatz (m : MaterialModel) (tau omega delta : ℝ) (g : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  m.E0 * t ^ (4 * tau) * g (m.simCoord omega delta x t)

/-- Definitional formula for `MaterialModel.matSimAnsatz`. -/
theorem matSimAnsatz_def (m : MaterialModel) (tau omega delta : ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    m.matSimAnsatz tau omega delta g x t = m.E0 * t ^ (4 * tau) * g (m.simCoord omega delta x t) :=
  by rfl

/-- Heat front position `x_F(t) = \xi_0 t^\delta \cdot \mathrm{simScale}` (Eq. `(30)`). -/
noncomputable def heatFrontPos (m : MaterialModel) (omega delta xi0 t : ℝ) : ℝ :=
  xi0 * t ^ delta * m.simScale omega

/-- Definitional formula for `MaterialModel.heatFrontPos`. -/
theorem heatFrontPos_def (m : MaterialModel) (omega delta xi0 t : ℝ) :
    m.heatFrontPos omega delta xi0 t = xi0 * t ^ delta * m.simScale omega := by rfl

/-- Dimensionless similarity flux profile `\mathcal{S}(\xi) = -\xi^{\omega(1+\lambda)}
g^{\alpha/4}(\xi) f'(\xi)` (Eq. `(47)`). -/
noncomputable def simFlux (m : MaterialModel) (omega g f' xi : ℝ) : ℝ :=
  -(xi ^ (omega * (1 + m.lam)) * g ^ (m.alpha / 4) * f')

/-- Definitional formula for `MaterialModel.simFlux`. -/
theorem simFlux_def (m : MaterialModel) (omega g f' xi : ℝ) :
    m.simFlux omega g f' xi = -(xi ^ (omega * (1 + m.lam)) * g ^ (m.alpha / 4) * f') := by rfl

/-- Marshak bath coefficient `B` (Eq. `(49)`). -/
noncomputable def bathCoeffB (m : MaterialModel) (omega S0 : ℝ) : ℝ :=
  (2 / m.c) *
    (m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.T0 ^ m.alpha) ^ (1 / (2 - omega * (1 + m.lam))) *
    S0

/-- Definitional formula for `MaterialModel.bathCoeffB`. -/
theorem bathCoeffB_def (m : MaterialModel) (omega S0 : ℝ) :
    m.bathCoeffB omega S0 =
      (2 / m.c) *
        (m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.T0 ^ m.alpha) ^
          (1 / (2 - omega * (1 + m.lam))) * S0 := by rfl

/-- Equivalent Marshak bath temperature drive `T_{\mathrm{bath}}(t) =
(1 + B t^{\delta - 1})^{1/4} T_0 t^\tau` (Eq. `(48)`). -/
noncomputable def bathTemp (m : MaterialModel) (tau delta B t : ℝ) : ℝ :=
  (1 + B * t ^ (delta - 1)) ^ ((1 : ℝ) / 4) * m.T0 * t ^ tau

/-- Definitional formula for `MaterialModel.bathTemp`. -/
theorem bathTemp_def (m : MaterialModel) (tau delta B t : ℝ) :
    m.bathTemp tau delta B t = (1 + B * t ^ (delta - 1)) ^ ((1 : ℝ) / 4) * m.T0 * t ^ tau := by
  rfl

end MaterialModel

/-! ### 2. Differential and Integral Solution Predicates -/

/-- Pointwise physical two-temperature radiative gray diffusion PDE system (Eqs. `(1)`–`(4)` with
`u(T, \rho)`, `U = a T^4`, and `\rho(x) = \rho_0 x^{-\omega}`) at `(x, t)`, with every time and
space derivative explicitly witnessed via `HasDerivAt`. -/
def SatisfiesPhysicalPDEAt (m : MaterialModel) (omega : ℝ) (E U Ex : ℝ → ℝ → ℝ)
    (Et Fx ut x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ E x s) Et t ∧
    HasDerivAt (fun z ↦ E z t) (Ex x t) x ∧
    HasDerivAt
      (fun y ↦ -(m.diffusionCoeff (m.tempOfEnergy (U y t)) (m.densityProfile omega y) * Ex y t))
      Fx x ∧
    HasDerivAt (fun s ↦ m.materialEnergy (m.tempOfEnergy (U x s)) (m.densityProfile omega x))
      ut t ∧
    Et + Fx =
      m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) * (U x t - E x t) ∧
    ut =
      m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) * (E x t - U x t)

/-- Definitional equivalence for `SatisfiesPhysicalPDEAt`. -/
lemma satisfiesPhysicalPDEAt_iff (m : MaterialModel) (omega : ℝ) (E U Ex : ℝ → ℝ → ℝ)
    (Et Fx ut x t : ℝ) :
    SatisfiesPhysicalPDEAt m omega E U Ex Et Fx ut x t ↔
      HasDerivAt (fun s ↦ E x s) Et t ∧
        HasDerivAt (fun z ↦ E z t) (Ex x t) x ∧
        HasDerivAt
          (fun y ↦ -(m.diffusionCoeff (m.tempOfEnergy (U y t)) (m.densityProfile omega y) *
            Ex y t))
          Fx x ∧
        HasDerivAt
          (fun s ↦ m.materialEnergy (m.tempOfEnergy (U x s)) (m.densityProfile omega x))
          ut t ∧
        Et + Fx =
          m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) *
            (U x t - E x t) ∧
        ut =
          m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) *
            (E x t - U x t) := by
  rfl

/-- Pointwise closed-form coupled PDE system (Eq. `(12)` and the repaired Eq. `(13)` with
exponent `1 - (\alpha' + \beta)/4`) at `(x, t)`, witnessed via `HasDerivAt`. -/
def SatisfiesClosedPDEAt (m : MaterialModel) (omega : ℝ) (E U Ex : ℝ → ℝ → ℝ)
    (Et Fx Ut x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ E x s) Et t ∧
    HasDerivAt (fun z ↦ E z t) (Ex x t) x ∧
    HasDerivAt (fun y ↦ y ^ (omega * (1 + m.lam)) * (U y t) ^ (m.alpha / 4) * Ex y t) Fx x ∧
    HasDerivAt (fun s ↦ U x s) Ut t ∧
    Et =
      m.diffCoeffK * Fx +
        m.absCoeffM * x ^ (-(omega * (1 + m.lam'))) * (U x t) ^ (-(m.alpha' / 4)) *
          (U x t - E x t) ∧
    Ut =
      m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
        (U x t) ^ (1 - (m.alpha' + m.beta) / 4) * (E x t - U x t)

/-- Definitional equivalence for `SatisfiesClosedPDEAt`. -/
lemma satisfiesClosedPDEAt_iff (m : MaterialModel) (omega : ℝ) (E U Ex : ℝ → ℝ → ℝ)
    (Et Fx Ut x t : ℝ) :
    SatisfiesClosedPDEAt m omega E U Ex Et Fx Ut x t ↔
      HasDerivAt (fun s ↦ E x s) Et t ∧
        HasDerivAt (fun z ↦ E z t) (Ex x t) x ∧
        HasDerivAt (fun y ↦ y ^ (omega * (1 + m.lam)) * (U y t) ^ (m.alpha / 4) * Ex y t)
          Fx x ∧
        HasDerivAt (fun s ↦ U x s) Ut t ∧
        Et =
          m.diffCoeffK * Fx +
            m.absCoeffM * x ^ (-(omega * (1 + m.lam'))) * (U x t) ^ (-(m.alpha' / 4)) *
              (U x t - E x t) ∧
        Ut =
          m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
            (U x t) ^ (1 - (m.alpha' + m.beta) / 4) * (E x t - U x t) := by
  rfl

/-- Literal printed Eq. `(13)` (`\label{eq:Uform}`, `manuscript.tex:299`) with exponent
`-\alpha'/4` instead of `1 - (\alpha'+\beta)/4`, isolated for the Erratum 1 counterexample. -/
def SatisfiesLiteralEqUformAt (m : MaterialModel) (omega : ℝ) (E U : ℝ → ℝ → ℝ)
    (Ut x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ U x s) Ut t ∧
    Ut =
      m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (U x t) ^ (-(m.alpha' / 4)) *
        (E x t - U x t)

/-- Definitional equivalence for `SatisfiesLiteralEqUformAt`. -/
lemma satisfiesLiteralEqUformAt_iff (m : MaterialModel) (omega : ℝ) (E U : ℝ → ℝ → ℝ)
    (Ut x t : ℝ) :
    SatisfiesLiteralEqUformAt m omega E U Ut x t ↔
      HasDerivAt (fun s ↦ U x s) Ut t ∧
        Ut =
          m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (U x t) ^ (-(m.alpha' / 4)) *
            (E x t - U x t) := by
  rfl

/-- Pointwise dimensionless similarity ODE system `(27)`–`(28)` at `\xi`, with derivatives of
`f`, `f'`, and `g` witnessed via `HasDerivAt`. -/
def SatisfiesSimODEAt (m : MaterialModel) (tau omega delta A B : ℝ) (f f' g : ℝ → ℝ)
    (f'' g' xi : ℝ) : Prop :=
  HasDerivAt f (f' xi) xi ∧
    HasDerivAt f' f'' xi ∧
    HasDerivAt g g' xi ∧
    4 * tau * f xi - delta * xi * f' xi =
      xi ^ (omega * (1 + m.lam)) *
          ((1 / xi) * omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
            (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f'')) -
        A * xi ^ (-(omega * (1 + m.lam'))) * (g xi) ^ (-(m.alpha' / 4)) * (f xi - g xi) ∧
    4 * tau * g xi - delta * xi * g' =
      B * xi ^ (-(omega * (m.lam' + m.mu))) *
        (g xi) ^ (1 - (m.alpha' + m.beta) / 4) * (f xi - g xi)

/-- Definitional equivalence for `SatisfiesSimODEAt`. -/
lemma satisfiesSimODEAt_iff (m : MaterialModel) (tau omega delta A B : ℝ) (f f' g : ℝ → ℝ)
    (f'' g' xi : ℝ) :
    SatisfiesSimODEAt m tau omega delta A B f f' g f'' g' xi ↔
      HasDerivAt f (f' xi) xi ∧
        HasDerivAt f' f'' xi ∧
        HasDerivAt g g' xi ∧
        4 * tau * f xi - delta * xi * f' xi =
          xi ^ (omega * (1 + m.lam)) *
              ((1 / xi) * omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
                (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f'')) -
            A * xi ^ (-(omega * (1 + m.lam'))) * (g xi) ^ (-(m.alpha' / 4)) * (f xi - g xi) ∧
        4 * tau * g xi - delta * xi * g' =
          B * xi ^ (-(omega * (m.lam' + m.mu))) *
            (g xi) ^ (1 - (m.alpha' + m.beta) / 4) * (f xi - g xi) := by
  rfl

/-- Marshak boundary condition relating surface energy density `E_0`, net surface flux `F_0`,
incoming blackbody flux `F_{\mathrm{inc}}`, surface temperature `T_s`, and bath temperature
`T_{\mathrm{bath}}` (Eqs. `(44)`–`(45)`). -/
def SatisfiesMarshakBCAt (m : MaterialModel) (E0Val F0Val Finc Ts Tbath : ℝ) : Prop :=
  (4 / m.c) * Finc = E0Val + (2 / m.c) * F0Val ∧
    Finc = (m.a * m.c / 4) * Tbath ^ (4 : ℕ) ∧
    E0Val = m.a * Ts ^ (4 : ℕ)

/-- Definitional equivalence for `SatisfiesMarshakBCAt`. -/
lemma satisfiesMarshakBCAt_iff (m : MaterialModel) (E0Val F0Val Finc Ts Tbath : ℝ) :
    SatisfiesMarshakBCAt m E0Val F0Val Finc Ts Tbath ↔
      (4 / m.c) * Finc = E0Val + (2 / m.c) * F0Val ∧
        Finc = (m.a * m.c / 4) * Tbath ^ (4 : ℕ) ∧
        E0Val = m.a * Ts ^ (4 : ℕ) := by
  rfl

/-- Pointwise gray radiative transfer system (Eqs. `(51)`–`(52)`, `(54)`) at `(x, t)` for
specific intensity `I(x, \mu, t)` and material temperature
`T(x, t)`. -/
def SatisfiesGrayTransportAt (m : MaterialModel) (omega : ℝ) (I : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (It Ix : ℝ → ℝ) (ut x t : ℝ) : Prop :=
  (∀ muAng ∈ Set.Icc (-1 : ℝ) 1,
    HasDerivAt (fun s ↦ I x muAng s) (It muAng) t ∧
      HasDerivAt (fun y ↦ I y muAng t) (Ix muAng) x ∧
      (1 / m.c) * It muAng + muAng * Ix muAng +
        (m.absOpacity (T x t) (m.densityProfile omega x) +
          m.scatteringOpacity (T x t) (m.densityProfile omega x)) * I x muAng t =
        (m.a * m.c / (4 * Real.pi)) *
            m.absOpacity (T x t) (m.densityProfile omega x) * (T x t) ^ (4 : ℕ) +
          (1 / 2 : ℝ) * m.scatteringOpacity (T x t) (m.densityProfile omega x) *
            ∫ mp in (-1 : ℝ)..1, I x mp t) ∧
    HasDerivAt (fun s ↦ m.materialEnergy (T x s) (m.densityProfile omega x)) ut t ∧
    ut =
      m.absOpacity (T x t) (m.densityProfile omega x) *
        (2 * Real.pi * (∫ mp in (-1 : ℝ)..1, I x mp t) - m.a * m.c * (T x t) ^ (4 : ℕ))

/-- Definitional equivalence for `SatisfiesGrayTransportAt`. -/
lemma satisfiesGrayTransportAt_iff (m : MaterialModel) (omega : ℝ) (I : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (It Ix : ℝ → ℝ) (ut x t : ℝ) :
    SatisfiesGrayTransportAt m omega I T It Ix ut x t ↔
      (∀ muAng ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivAt (fun s ↦ I x muAng s) (It muAng) t ∧
          HasDerivAt (fun y ↦ I y muAng t) (Ix muAng) x ∧
          (1 / m.c) * It muAng + muAng * Ix muAng +
            (m.absOpacity (T x t) (m.densityProfile omega x) +
              m.scatteringOpacity (T x t) (m.densityProfile omega x)) * I x muAng t =
            (m.a * m.c / (4 * Real.pi)) *
                m.absOpacity (T x t) (m.densityProfile omega x) * (T x t) ^ (4 : ℕ) +
              (1 / 2 : ℝ) * m.scatteringOpacity (T x t) (m.densityProfile omega x) *
                ∫ mp in (-1 : ℝ)..1, I x mp t) ∧
        HasDerivAt (fun s ↦ m.materialEnergy (T x s) (m.densityProfile omega x)) ut t ∧
        ut =
          m.absOpacity (T x t) (m.densityProfile omega x) *
            (2 * Real.pi * (∫ mp in (-1 : ℝ)..1, I x mp t) -
              m.a * m.c * (T x t) ^ (4 : ℕ)) := by
  rfl

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate inhomogeneous physical material model (with rational exponents matching Test 2
of `manuscript.tex:1350-1372`, where `\alpha \ne \alpha'`, `\lambda \ne \lambda'`, `\beta \ne 4`,
and `0 < \mu < 1`). -/
noncomputable def samplePhysicalModel : MaterialModel where
  c := 30
  a := 1
  G := 1 / 1000
  G' := 10
  Fmat := 1
  rho0 := 1
  T0 := 1
  alpha := 3
  alpha' := 2
  lam := 1 / 5
  lam' := 1 / 10
  beta := 3
  mu := 2 / 5

/-- Definitional formula for `samplePhysicalModel`. -/
theorem samplePhysicalModel_def :
    samplePhysicalModel =
      { c := 30, a := 1, G := 1 / 1000, G' := 10, Fmat := 1, rho0 := 1, T0 := 1,
        alpha := 3, alpha' := 2, lam := 1 / 5, lam' := 1 / 10, beta := 3, mu := 2 / 5 } := by
  rfl

/-- Non-vacuity witness proving `samplePhysicalModel` satisfies `MaterialModel.IsPhysical`,
with `tau = 6`, `omega = -20 / 7`, `delta = 7 / 2`, and positive physical coefficients. -/
theorem samplePhysicalModel_isPhysical :
    samplePhysicalModel.IsPhysical ∧
      samplePhysicalModel.tau = 6 ∧
      samplePhysicalModel.omega = -(20 / 7 : ℝ) ∧
      samplePhysicalModel.delta = (7 / 2 : ℝ) := by
  have hm : samplePhysicalModel.IsPhysical := by
    refine
      { c_pos := by dsimp [samplePhysicalModel]; norm_num
        a_pos := by dsimp [samplePhysicalModel]; norm_num
        G_pos := by dsimp [samplePhysicalModel]; norm_num
        G'_pos := by dsimp [samplePhysicalModel]; norm_num
        Fmat_pos := by dsimp [samplePhysicalModel]; norm_num
        rho0_pos := by dsimp [samplePhysicalModel]; norm_num
        T0_pos := by dsimp [samplePhysicalModel]; norm_num
        alpha_nonneg := by dsimp [samplePhysicalModel]; norm_num
        alpha'_nonneg := by dsimp [samplePhysicalModel]; norm_num
        lam_nonneg := by dsimp [samplePhysicalModel]; norm_num
        lam'_nonneg := by dsimp [samplePhysicalModel]; norm_num
        beta_nonneg := by dsimp [samplePhysicalModel]; norm_num
        mu_nonneg := by dsimp [samplePhysicalModel]; norm_num
        mu_le_one := by dsimp [samplePhysicalModel]; norm_num }
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [MaterialModel.tau_def, MaterialModel.tauDenom_def]
    dsimp [samplePhysicalModel]
    norm_num
  · rw [MaterialModel.omega_def, MaterialModel.omegaDenom_def]
    dsimp [samplePhysicalModel]
    norm_num
  · rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
      MaterialModel.omega_def, MaterialModel.omegaDenom_def]
    dsimp [samplePhysicalModel]
    norm_num

end

end Papers.arxiv_2411_14891
