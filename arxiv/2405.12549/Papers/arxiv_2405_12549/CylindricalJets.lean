module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nektarios Vlahakis, "The Schwarzian
   Approach in Sturm-Liouville Problems", arXiv:2405.12549 (v1),
   https://arxiv.org/abs/2405.12549v1, DOI: https://doi.org/10.3390/sym16060648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12549.StabilitySystems
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical MHD Jets and Cohn's Stability Problem (Section 6 and Appendix D)

Formalizes **Appendix D** (`\label{appendixnonrelmhdeqs}`, Eqs. 63–67) and **Section 6**
(`\label{secexamplestability}`, lines 687–778 + Endnote 5) of Vlahakis (`arXiv:2405.12549v1`):
radial MHD equilibrium, linear stability coefficients, trace-freeness, $m \mapsto -m$ symmetry,
on-axis limits, Cohn's `Complex.besselJ`/`Complex.kummerU` solutions to `IsStabilityRiccatiYOn`,
interface quantization equivalences, and a joint non-vacuity witness.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_12549
open Filter Topology Set

/-! ### 1. Appendix D: Nonrelativistic Cylindrical MHD Linearized Stability System -/

/-- Unperturbed axisymmetric cylindrical MHD background state
$(\rho_0, P_0, V_0 \hat z, B_{0z}\hat z + B_{0\phi}\hat\phi)$ with polytropic index $\Gamma$
(Appendix D, lines 1117–1118). -/
@[ext] structure NonrelMHDState where
  /-- Unperturbed mass density profile $\rho_0(\varpi)$. -/ ρ₀ : ℝ → ℝ
  /-- Unperturbed thermal pressure profile $P_0(\varpi)$. -/ P₀ : ℝ → ℝ
  /-- Unperturbed axial bulk velocity profile $V_0(\varpi)$. -/ V₀ : ℝ → ℝ
  /-- Unperturbed axial magnetic field component $B_{0z}(\varpi)$. -/ B₀z : ℝ → ℝ
  /-- Unperturbed azimuthal magnetic field component $B_{0\phi}(\varpi)$. -/ B₀φ : ℝ → ℝ
  /-- Constant polytropic index $\Gamma$. -/ Γ : ℝ

/-- Radial magnetohydrostatic equilibrium (Appendix D, Eq. 63). -/
def IsMHDEquilibriumOn (st : NonrelMHDState) (S : Set ℝ) : Prop := ∀ ϖ ∈ S, ϖ ≠ 0 ∧
  DifferentiableAt ℝ st.P₀ ϖ ∧ DifferentiableAt ℝ (fun r ↦ st.B₀z r ^ 2 / 2) ϖ ∧
  DifferentiableAt ℝ (fun r ↦ r ^ 2 * st.B₀φ r ^ 2 / 2) ϖ ∧ deriv st.P₀ ϖ +
    deriv (fun r ↦ st.B₀z r ^ 2 / 2) ϖ + (1 / ϖ ^ 2) *
      deriv (fun r ↦ r ^ 2 * st.B₀φ r ^ 2 / 2) ϖ = 0
/-- Definitional unfolding of `IsMHDEquilibriumOn`. -/
theorem isMHDEquilibriumOn_def (st : NonrelMHDState) (S : Set ℝ) : IsMHDEquilibriumOn st S =
    (∀ ϖ ∈ S, ϖ ≠ 0 ∧ DifferentiableAt ℝ st.P₀ ϖ ∧ DifferentiableAt ℝ (fun r ↦ st.B₀z r ^ 2 / 2) ϖ ∧
      DifferentiableAt ℝ (fun r ↦ r ^ 2 * st.B₀φ r ^ 2 / 2) ϖ ∧ deriv st.P₀ ϖ +
        deriv (fun r ↦ st.B₀z r ^ 2 / 2) ϖ + (1 / ϖ ^ 2) *
          deriv (fun r ↦ r ^ 2 * st.B₀φ r ^ 2 / 2) ϖ = 0) := by rfl
/-- Pointwise characterization of `IsMHDEquilibriumOn`. -/
@[simp] theorem isMHDEquilibriumOn_iff {st : NonrelMHDState} {S : Set ℝ} :
    IsMHDEquilibriumOn st S ↔ ∀ ϖ ∈ S, ϖ ≠ 0 ∧ DifferentiableAt ℝ st.P₀ ϖ ∧
      DifferentiableAt ℝ (fun r ↦ st.B₀z r ^ 2 / 2) ϖ ∧
      DifferentiableAt ℝ (fun r ↦ r ^ 2 * st.B₀φ r ^ 2 / 2) ϖ ∧ deriv st.P₀ ϖ +
        deriv (fun r ↦ st.B₀z r ^ 2 / 2) ϖ + (1 / ϖ ^ 2) *
          deriv (fun r ↦ r ^ 2 * st.B₀φ r ^ 2 / 2) ϖ = 0 := by rfl

section AppendixDAux
variable (st : NonrelMHDState) (m : ℤ) (k : ℝ) (ω : ℂ) (ϖ : ℝ)
/-- Squared sound speed $c_s^2(\varpi) = \Gamma P_0(\varpi) / \rho_0(\varpi)$ (Eq. 67). -/
def mhdSoundSpeedSq : ℝ := st.Γ * st.P₀ ϖ / st.ρ₀ ϖ
/-- Definitional unfolding of `mhdSoundSpeedSq`. -/
theorem mhdSoundSpeedSq_def : mhdSoundSpeedSq st = fun ϖ ↦ st.Γ * st.P₀ ϖ / st.ρ₀ ϖ := by rfl
/-- Pointwise evaluation of `mhdSoundSpeedSq`. -/
@[simp] theorem mhdSoundSpeedSq_apply : mhdSoundSpeedSq st ϖ = st.Γ * st.P₀ ϖ / st.ρ₀ ϖ := by rfl
/-- Comoving wave frequency $\omega_{\mathrm{co}}(\varpi) = \omega - k V_0(\varpi)$ (Eq. 67). -/
def mhdOmegaCo : ℂ := ω - k * st.V₀ ϖ
/-- Definitional unfolding of `mhdOmegaCo`. -/
theorem mhdOmegaCo_def : mhdOmegaCo st k ω = fun ϖ ↦ ω - k * st.V₀ ϖ := by rfl
/-- Pointwise evaluation of `mhdOmegaCo`. -/
@[simp] theorem mhdOmegaCo_apply : mhdOmegaCo st k ω ϖ = ω - k * st.V₀ ϖ := by rfl
/-- Scalar product $\bm k_{\mathrm{co}} \cdot \bm B_0$ (Eq. 67). -/
def mhdKCoDotB0 : ℝ := k * st.B₀z ϖ + (m : ℝ) / ϖ * st.B₀φ ϖ
/-- Definitional unfolding of `mhdKCoDotB0`. -/
theorem mhdKCoDotB0_def :
    mhdKCoDotB0 st m k = fun ϖ ↦ k * st.B₀z ϖ + (m : ℝ) / ϖ * st.B₀φ ϖ := by rfl
/-- Pointwise evaluation of `mhdKCoDotB0`. -/
@[simp] theorem mhdKCoDotB0_apply :
    mhdKCoDotB0 st m k ϖ = k * st.B₀z ϖ + (m : ℝ) / ϖ * st.B₀φ ϖ := by rfl
/-- Squared comoving wavevector $\bm k_{\mathrm{co}}^2 = k^2 + (m / \varpi)^2$ (Eq. 67). -/
def mhdKCoSq : ℝ := k ^ 2 + ((m : ℝ) / ϖ) ^ 2
/-- Definitional unfolding of `mhdKCoSq`. -/
theorem mhdKCoSq_def : mhdKCoSq m k = fun ϖ ↦ k ^ 2 + ((m : ℝ) / ϖ) ^ 2 := by rfl
/-- Pointwise evaluation of `mhdKCoSq`. -/
@[simp] theorem mhdKCoSq_apply : mhdKCoSq m k ϖ = k ^ 2 + ((m : ℝ) / ϖ) ^ 2 := by rfl
/-- Squared equilibrium magnetic field $B_0^2 = B_{0z}^2 + B_{0\phi}^2$ (Eq. 67). -/
def mhdB0Sq : ℝ := st.B₀z ϖ ^ 2 + st.B₀φ ϖ ^ 2
/-- Definitional unfolding of `mhdB0Sq`. -/
theorem mhdB0Sq_def : mhdB0Sq st = fun ϖ ↦ st.B₀z ϖ ^ 2 + st.B₀φ ϖ ^ 2 := by rfl
/-- Pointwise evaluation of `mhdB0Sq`. -/
@[simp] theorem mhdB0Sq_apply : mhdB0Sq st ϖ = st.B₀z ϖ ^ 2 + st.B₀φ ϖ ^ 2 := by rfl
/-- Auxiliary radial wavenumber squared $\tilde{\kappa}^2(\varpi)$ (Appendix D, Eq. 67). -/
def mhdKappaTildeSq : ℂ :=
  (st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 4 / (((st.ρ₀ ϖ * mhdSoundSpeedSq st ϖ +
    mhdB0Sq st ϖ : ℝ) : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 -
      ((mhdSoundSpeedSq st ϖ * mhdKCoDotB0 st m k ϖ ^ 2 : ℝ) : ℂ)) - (mhdKCoSq m k ϖ : ℂ)
/-- Definitional unfolding of `mhdKappaTildeSq`. -/
theorem mhdKappaTildeSq_def : mhdKappaTildeSq st m k ω = fun ϖ ↦ (st.ρ₀ ϖ : ℂ) *
    mhdOmegaCo st k ω ϖ ^ 4 / (((st.ρ₀ ϖ * mhdSoundSpeedSq st ϖ + mhdB0Sq st ϖ : ℝ) : ℂ) *
      mhdOmegaCo st k ω ϖ ^ 2 - ((mhdSoundSpeedSq st ϖ * mhdKCoDotB0 st m k ϖ ^ 2 : ℝ) : ℂ)) -
    (mhdKCoSq m k ϖ : ℂ) := by rfl
/-- Pointwise evaluation of `mhdKappaTildeSq`. -/
@[simp] theorem mhdKappaTildeSq_apply : mhdKappaTildeSq st m k ω ϖ = (st.ρ₀ ϖ : ℂ) *
    mhdOmegaCo st k ω ϖ ^ 4 / (((st.ρ₀ ϖ * mhdSoundSpeedSq st ϖ + mhdB0Sq st ϖ : ℝ) : ℂ) *
      mhdOmegaCo st k ω ϖ ^ 2 - ((mhdSoundSpeedSq st ϖ * mhdKCoDotB0 st m k ϖ ^ 2 : ℝ) : ℂ)) -
    (mhdKCoSq m k ϖ : ℂ) := by rfl

/-- Nonrelativistic cylindrical ideal MHD stability coefficients $(\mathcal{D}, \mathcal{F}_{ij})$
(Appendix D, Eqs. 64–66) with $\mathcal{D}(\varpi) = \varpi$. -/
def mhdStabilityCoeffs : StabilityCoeffs ℝ ℂ where
  D ϖ := (ϖ : ℂ)
  F₁₁ ϖ := -((st.B₀φ ϖ ^ 2 : ℝ) * mhdKappaTildeSq st m k ω ϖ +
      ((2 * st.B₀φ ϖ * k * (st.B₀φ ϖ * k - st.B₀z ϖ * (m : ℝ) / ϖ) : ℝ) : ℂ)) /
    ((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ))
  F₁₂ ϖ := mhdKappaTildeSq st m k ω ϖ * (ϖ : ℂ) ^ 2 /
    ((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ))
  F₂₁ ϖ := -(((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ)) +
      ((st.B₀φ ϖ ^ 2 / ϖ ^ 2 : ℝ) : ℂ) * ((st.B₀φ ϖ ^ 2 : ℝ) * mhdKappaTildeSq st m k ω ϖ -
        ((4 * st.B₀z ϖ * k * mhdKCoDotB0 st m k ϖ : ℝ) : ℂ)) /
      ((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ)))
  F₂₂ ϖ := ((st.B₀φ ϖ ^ 2 : ℝ) * mhdKappaTildeSq st m k ω ϖ +
      ((2 * st.B₀φ ϖ * k * (st.B₀φ ϖ * k - st.B₀z ϖ * (m : ℝ) / ϖ) : ℝ) : ℂ)) /
    ((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ))
/-- Denominator projection `(mhdStabilityCoeffs st m k ω).D ϖ = ϖ`. -/
@[simp] theorem mhdStabilityCoeffs_D : (mhdStabilityCoeffs st m k ω).D ϖ = (ϖ : ℂ) := by rfl
/-- Matrix entry `(mhdStabilityCoeffs st m k ω).F₁₁ ϖ`. -/
@[simp] theorem mhdStabilityCoeffs_F₁₁ : (mhdStabilityCoeffs st m k ω).F₁₁ ϖ =
    -((st.B₀φ ϖ ^ 2 : ℝ) * mhdKappaTildeSq st m k ω ϖ + ((2 * st.B₀φ ϖ * k *
      (st.B₀φ ϖ * k - st.B₀z ϖ * (m : ℝ) / ϖ) : ℝ) : ℂ)) / ((st.ρ₀ ϖ : ℂ) *
        mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ)) := by rfl
/-- Matrix entry `(mhdStabilityCoeffs st m k ω).F₁₂ ϖ`. -/
@[simp] theorem mhdStabilityCoeffs_F₁₂ : (mhdStabilityCoeffs st m k ω).F₁₂ ϖ =
    mhdKappaTildeSq st m k ω ϖ * (ϖ : ℂ) ^ 2 / ((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 -
      (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ)) := by rfl
/-- Matrix entry `(mhdStabilityCoeffs st m k ω).F₂₁ ϖ`. -/
@[simp] theorem mhdStabilityCoeffs_F₂₁ : (mhdStabilityCoeffs st m k ω).F₂₁ ϖ =
    -(((st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ)) +
      ((st.B₀φ ϖ ^ 2 / ϖ ^ 2 : ℝ) : ℂ) * ((st.B₀φ ϖ ^ 2 : ℝ) * mhdKappaTildeSq st m k ω ϖ -
        ((4 * st.B₀z ϖ * k * mhdKCoDotB0 st m k ϖ : ℝ) : ℂ)) / ((st.ρ₀ ϖ : ℂ) *
          mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ))) := by rfl
/-- Matrix entry `(mhdStabilityCoeffs st m k ω).F₂₂ ϖ`. -/
@[simp] theorem mhdStabilityCoeffs_F₂₂ : (mhdStabilityCoeffs st m k ω).F₂₂ ϖ =
    ((st.B₀φ ϖ ^ 2 : ℝ) * mhdKappaTildeSq st m k ω ϖ + ((2 * st.B₀φ ϖ * k *
      (st.B₀φ ϖ * k - st.B₀z ϖ * (m : ℝ) / ϖ) : ℝ) : ℂ)) / ((st.ρ₀ ϖ : ℂ) *
        mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ)) := by rfl
/-- **Appendix D, Eq. (64) trace-free identity**: $\mathcal{F}_{11} + \mathcal{F}_{22} = 0$ and
$\mathcal{F}_{11}/\mathcal{D} + \mathcal{F}_{22}/\mathcal{D} = 0$. -/
theorem mhdStabilityCoeffs_trace_zero :
    (mhdStabilityCoeffs st m k ω).F₁₁ ϖ + (mhdStabilityCoeffs st m k ω).F₂₂ ϖ = 0 ∧
      (mhdStabilityCoeffs st m k ω).F₁₁ ϖ / (mhdStabilityCoeffs st m k ω).D ϖ +
        (mhdStabilityCoeffs st m k ω).F₂₂ ϖ / (mhdStabilityCoeffs st m k ω).D ϖ = 0 := by
  simp only [mhdStabilityCoeffs_F₁₁, mhdStabilityCoeffs_F₂₂, mhdStabilityCoeffs_D, neg_div]
  exact ⟨by ring, by ring⟩
end AppendixDAux

/-- Literal verification of **Appendix D, Eqs. (64)–(66)** for `ϖ ≠ 0`. -/
theorem mhdStabilityCoeffs_eq_appendixD (st : NonrelMHDState) (m : ℤ) (k : ℝ) (ω : ℂ)
    {ϖ : ℝ} (hϖ : ϖ ≠ 0) : let c := mhdStabilityCoeffs st m k ω;
    let denom := (st.ρ₀ ϖ : ℂ) * mhdOmegaCo st k ω ϖ ^ 2 - (mhdKCoDotB0 st m k ϖ ^ 2 : ℝ);
    let κ2 := mhdKappaTildeSq st m k ω ϖ; -(ϖ : ℂ) * (c.F₁₁ ϖ / c.D ϖ) =
      ((st.B₀φ ϖ ^ 2 : ℝ) * κ2 + ((2 * st.B₀φ ϖ * k *
        (st.B₀φ ϖ * k - st.B₀z ϖ * (m : ℝ) / ϖ) : ℝ) : ℂ)) / denom ∧
      c.F₂₂ ϖ / c.D ϖ = -(c.F₁₁ ϖ / c.D ϖ) ∧
      (ϖ : ℂ) * (c.F₁₂ ϖ / c.D ϖ) = κ2 * (ϖ : ℂ) ^ 2 / denom ∧
      -(ϖ : ℂ) * (c.F₂₁ ϖ / c.D ϖ) = denom + ((st.B₀φ ϖ ^ 2 / ϖ ^ 2 : ℝ) : ℂ) *
        ((st.B₀φ ϖ ^ 2 : ℝ) * κ2 - ((4 * st.B₀z ϖ * k * mhdKCoDotB0 st m k ϖ : ℝ) : ℂ)) /
          denom := by
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ
  exact ⟨by simp; field_simp [hϖc]; ring, by simp; ring, by simp; field_simp [hϖc],
    by simp only [mhdStabilityCoeffs_D, mhdStabilityCoeffs_F₂₁]; field_simp [hϖc]⟩
/-- **Section 6 (line 777) azimuthal reflection symmetry**: when $B_{0z} \equiv 0$,
`mhdStabilityCoeffs` is invariant under $m \mapsto -m$. -/
theorem mhdStabilityCoeffs_neg_m_of_B0z_zero {st : NonrelMHDState}
    (hBz : ∀ ϖ : ℝ, st.B₀z ϖ = 0) (m : ℤ) (k : ℝ) (ω : ℂ) :
    mhdStabilityCoeffs st (-m) k ω = mhdStabilityCoeffs st m k ω := by
  have hdot (ϖ : ℝ) : mhdKCoDotB0 st (-m) k ϖ ^ 2 = mhdKCoDotB0 st m k ϖ ^ 2 := by simp [hBz]; ring
  have hκ (ϖ : ℝ) : mhdKappaTildeSq st (-m) k ω ϖ = mhdKappaTildeSq st m k ω ϖ := by
    simp only [mhdKappaTildeSq_apply]
    rw [hdot ϖ, show mhdKCoSq (-m) k ϖ = mhdKCoSq m k ϖ by simp; ring]
  ext ϖ <;> simp only [mhdStabilityCoeffs_D, mhdStabilityCoeffs_F₁₁, mhdStabilityCoeffs_F₁₂,
    mhdStabilityCoeffs_F₂₁, mhdStabilityCoeffs_F₂₂] <;>
    try (rw [hdot ϖ, hκ ϖ]; simp [hBz ϖ])
  rw [hdot ϖ, hκ ϖ]
/-- **On-axis asymptotic limits (Appendix D $\to$ Appendix C)** for a uniform hydrodynamic state
($B_{0z} = B_{0\phi} = 0$, constant $\rho_0, P_0, V_0$) for both $m \ne 0$ and $m = 0$. -/
theorem mhdStabilityCoeffs_hydro_onAxis_limits {st : NonrelMHDState} {ρ₀ P₀ V₀ k : ℝ} {ω : ℂ}
    (hρ : ∀ ϖ, st.ρ₀ ϖ = ρ₀) (hP : ∀ ϖ, st.P₀ ϖ = P₀) (hV : ∀ ϖ, st.V₀ ϖ = V₀)
    (hBz : ∀ ϖ, st.B₀z ϖ = 0) (hBφ : ∀ ϖ, st.B₀φ ϖ = 0)
    (hρ_ne : ρ₀ ≠ 0) (hP_ne : P₀ ≠ 0) (hΓ_ne : st.Γ ≠ 0) (hω_ne : ω - k * V₀ ≠ 0) :
    let ωco := ω - (k : ℂ) * (V₀ : ℂ); let cs2 := st.Γ * P₀ / ρ₀;
    (∀ m : ℤ, m ≠ 0 → let c := mhdStabilityCoeffs st m k ω; let d₁₁ : ℂ := 0; let d₂₂ : ℂ := 0;
      let d₁₂ : ℂ := -(m : ℂ) ^ 2 / ((ρ₀ : ℂ) * ωco ^ 2); let d₂₁ : ℂ := -(ρ₀ : ℂ) * ωco ^ 2;
      (∀ ϖ : ℝ, ϖ ≠ 0 → (ϖ : ℂ) * (c.F₁₁ ϖ / c.D ϖ) = d₁₁) ∧
      (∀ ϖ : ℝ, ϖ ≠ 0 → (ϖ : ℂ) * (c.F₂₂ ϖ / c.D ϖ) = d₂₂) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * (c.F₁₂ ϖ / c.D ϖ)) (𝓝[>] 0) (𝓝 d₁₂) ∧
      (∀ ϖ : ℝ, ϖ ≠ 0 → (ϖ : ℂ) * (c.F₂₁ ϖ / c.D ϖ) = d₂₁) ∧
      d₁₂ ≠ 0 ∧ d₂₂ = -d₁₁ ∧ d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2) ∧
    (let c0 := mhdStabilityCoeffs st 0 k ω;
      (∀ ϖ : ℝ, ϖ ≠ 0 → c0.F₁₁ ϖ / ((ϖ : ℂ) * c0.D ϖ) = 0) ∧
      (∀ ϖ : ℝ, ϖ ≠ 0 → c0.F₂₂ ϖ / ((ϖ : ℂ) * c0.D ϖ) = 0) ∧
      (∀ ϖ : ℝ, ϖ ≠ 0 → c0.F₁₂ ϖ / ((ϖ : ℂ) * c0.D ϖ) =
        (ωco ^ 2 / (cs2 : ℂ) - (k : ℂ) ^ 2) / ((ρ₀ : ℂ) * ωco ^ 2)) ∧
      (∀ ϖ : ℝ, ϖ ≠ 0 → (ϖ : ℂ) * (c0.F₂₁ ϖ / c0.D ϖ) = -(ρ₀ : ℂ) * ωco ^ 2)) := by
  have hρc : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_ne
  have hΓc : (st.Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ_ne
  have hPc : (P₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_ne
  have hκ_eq (m : ℤ) {ϖ : ℝ} (hϖ : ϖ ≠ 0) : mhdKappaTildeSq st m k ω ϖ = (ω - k * V₀) ^ 2 /
      ((st.Γ * P₀ / ρ₀ : ℝ) : ℂ) - (k : ℂ) ^ 2 - ((m : ℂ) / (ϖ : ℂ)) ^ 2 := by
    have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ
    simp only [mhdKappaTildeSq_apply, mhdSoundSpeedSq_apply, mhdOmegaCo_apply, mhdKCoDotB0_apply,
      mhdKCoSq_apply, mhdB0Sq_apply, hρ, hP, hV, hBz, hBφ]; push_cast
    simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; field_simp [hρc, hΓc, hPc, hω_ne, hϖc]; ring
  have hF21 {m : ℤ} {ϖ : ℝ} (hϖ : ϖ ≠ 0) : (ϖ : ℂ) * ((mhdStabilityCoeffs st m k ω).F₂₁ ϖ /
      (mhdStabilityCoeffs st m k ω).D ϖ) = -(ρ₀ : ℂ) * (ω - k * V₀) ^ 2 := by
    have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ
    simp only [mhdStabilityCoeffs_F₂₁, mhdStabilityCoeffs_D, mhdOmegaCo_apply, mhdKCoDotB0_apply,
      hρ, hV, hBz, hBφ]; push_cast; field_simp [hϖc]; ring
  refine ⟨fun m hm ↦ ⟨fun _ _ ↦ by simp [hBz, hBφ], fun _ _ ↦ by simp [hBz, hBφ], ?_,
      fun _ hϖ ↦ hF21 hϖ, div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)))
        (mul_ne_zero hρc (pow_ne_zero 2 hω_ne)), by ring, by field_simp [hρc, hω_ne]; ring⟩,
    ⟨fun _ _ ↦ by simp [hBz, hBφ], fun _ _ ↦ by simp [hBz, hBφ], fun ϖ hϖ ↦ ?_,
      fun _ hϖ ↦ hF21 hϖ⟩⟩
  · have h0 : Continuous fun ϖ : ℝ ↦ ((ω - k * V₀) ^ 2 / ((st.Γ * P₀ / ρ₀ : ℝ) : ℂ) -
        (k : ℂ) ^ 2) * (ϖ : ℂ) ^ 2 / ((ρ₀ : ℂ) * (ω - k * V₀) ^ 2) -
        (m : ℂ) ^ 2 / ((ρ₀ : ℂ) * (ω - k * V₀) ^ 2) := by fun_prop
    refine (Tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun ϖ (hϖ : 0 < ϖ) ↦ ?_)
      (by convert ((h0.tendsto 0).mono_left nhdsWithin_le_nhds) using 1; simp; ring))
    have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
    simp only [mhdStabilityCoeffs_F₁₂, mhdStabilityCoeffs_D, mhdOmegaCo_apply, mhdKCoDotB0_apply,
      hρ, hV, hBz, hBφ, hκ_eq m hϖ.ne']; push_cast; field_simp [hρc, hω_ne, hϖc]; ring
  · have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ
    simp only [mhdStabilityCoeffs_F₁₂, mhdStabilityCoeffs_D, mhdOmegaCo_apply, mhdKCoDotB0_apply,
      hρ, hV, hBz, hBφ, hκ_eq 0 hϖ]; push_cast; field_simp [hϖc]; ring

/-! ### 2. Section 6 & Endnote 5: Cohn's Magnetized Jet Model and Analytical Solutions -/

/-- Cohn's uniform hydrodynamic jet interior profile (Section 6, line 692). -/
def cohnInteriorState (ρ_j c_sj V_j Γ : ℝ) : NonrelMHDState where
  ρ₀ := fun _ ↦ ρ_j; P₀ := fun _ ↦ ρ_j * c_sj ^ 2 / Γ; V₀ := fun _ ↦ V_j
  B₀z := fun _ ↦ 0; B₀φ := fun _ ↦ 0; Γ := Γ
/-- Definitional unfolding of `cohnInteriorState`. -/
theorem cohnInteriorState_def (ρ_j c_sj V_j Γ : ℝ) : cohnInteriorState ρ_j c_sj V_j Γ =
    ⟨fun _ ↦ ρ_j, fun _ ↦ ρ_j * c_sj ^ 2 / Γ, fun _ ↦ V_j, fun _ ↦ 0, fun _ ↦ 0, Γ⟩ := by rfl
/-- Cohn's cold, static, magnetized jet environment profile (Section 6, line 693). -/
def cohnExteriorState (ρ_e I_curr : ℝ) : NonrelMHDState where
  ρ₀ := fun _ ↦ ρ_e; P₀ := fun _ ↦ 0; V₀ := fun _ ↦ 0
  B₀z := fun _ ↦ 0; B₀φ := fun ϖ ↦ I_curr / ϖ; Γ := 5 / 3
/-- Definitional unfolding of `cohnExteriorState`. -/
theorem cohnExteriorState_def (ρ_e I_curr : ℝ) : cohnExteriorState ρ_e I_curr =
    ⟨fun _ ↦ ρ_e, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun ϖ ↦ I_curr / ϖ, 5 / 3⟩ := by rfl
/-- Radial pressure balance $P_j = \rho_j c_{sj}^2 / \Gamma = I^2 / (2 \varpi_j^2)$ (line 694). -/
def cohnPressureBalance (ρ_j c_sj Γ I_curr ϖ_j : ℝ) : Prop :=
  ρ_j * c_sj ^ 2 / Γ = I_curr ^ 2 / (2 * ϖ_j ^ 2)
/-- Definitional unfolding of `cohnPressureBalance`. -/
theorem cohnPressureBalance_def (ρ_j c_sj Γ I_curr ϖ_j : ℝ) : cohnPressureBalance ρ_j c_sj Γ
    I_curr ϖ_j = (ρ_j * c_sj ^ 2 / Γ = I_curr ^ 2 / (2 * ϖ_j ^ 2)) := by rfl
/-- Characterization of `cohnPressureBalance`. -/
@[simp] theorem cohnPressureBalance_iff {ρ_j c_sj Γ I_curr ϖ_j : ℝ} : cohnPressureBalance ρ_j c_sj
    Γ I_curr ϖ_j ↔ ρ_j * c_sj ^ 2 / Γ = I_curr ^ 2 / (2 * ϖ_j ^ 2) := by rfl

/-- Equilibrium verification for Cohn's uniform hydrodynamic interior on `{ϖ | ϖ ≠ 0}`. -/
theorem cohnInteriorState_isMHDEquilibriumOn (ρ_j c_sj V_j Γ : ℝ) :
    IsMHDEquilibriumOn (cohnInteriorState ρ_j c_sj V_j Γ) {ϖ : ℝ | ϖ ≠ 0} := fun ϖ hϖ ↦ by
  refine ⟨hϖ, ?_, ?_, ?_, ?_⟩ <;> simp [cohnInteriorState]

/-- **Equilibrium verification for Cohn's exterior azimuthal field** on `(0, ∞)` (Appendix D,
Eq. 63 & Section 6, line 693). -/
theorem cohnExteriorState_isMHDEquilibriumOn (ρ_e I_curr : ℝ) :
    IsMHDEquilibriumOn (cohnExteriorState ρ_e I_curr) (Ioi 0) := fun ϖ (hϖ : 0 < ϖ) ↦ by
  have hev : (fun r : ℝ ↦ r ^ 2 * (cohnExteriorState ρ_e I_curr).B₀φ r ^ 2 / 2) =ᶠ[𝓝 ϖ]
      fun _ : ℝ ↦ I_curr ^ 2 / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hϖ] with r (hr : 0 < r)
    change r ^ 2 * (I_curr / r) ^ 2 / 2 = _; field_simp [hr.ne']
  have hd := (hasDerivAt_const ϖ (I_curr ^ 2 / 2)).congr_of_eventuallyEq hev
  refine ⟨hϖ.ne', differentiableAt_const _, by simp [cohnExteriorState], hd.differentiableAt, ?_⟩
  rw [hd.deriv]; simp [cohnExteriorState]

/-- Cohn's analytical interior $m = 0$ Riccati solution (Section 6, Endnote 5):
$Y(\varpi) = -\frac{\lambda \varpi}{\rho_j \omega_0^2}
\frac{J_1(\lambda \varpi)}{J_0(\lambda \varpi)}$. -/
def cohnInteriorY (ρ_j : ℝ) (ω₀ lam : ℂ) (ϖ : ℝ) : ℂ := -(lam * (ϖ : ℂ)) / ((ρ_j : ℂ) * ω₀ ^ 2) *
  (Complex.besselJ 1 (lam * (ϖ : ℂ)) / Complex.besselJ 0 (lam * (ϖ : ℂ)))
/-- Definitional unfolding of `cohnInteriorY`. -/
theorem cohnInteriorY_def (ρ_j : ℝ) (ω₀ lam : ℂ) : cohnInteriorY ρ_j ω₀ lam = fun ϖ : ℝ ↦
    -(lam * (ϖ : ℂ)) / ((ρ_j : ℂ) * ω₀ ^ 2) *
      (Complex.besselJ 1 (lam * (ϖ : ℂ)) / Complex.besselJ 0 (lam * (ϖ : ℂ))) := by rfl
/-- Pointwise evaluation of `cohnInteriorY`. -/
@[simp] theorem cohnInteriorY_apply (ρ_j : ℝ) (ω₀ lam : ℂ) (ϖ : ℝ) :
    cohnInteriorY ρ_j ω₀ lam ϖ = -(lam * (ϖ : ℂ)) / ((ρ_j : ℂ) * ω₀ ^ 2) *
      (Complex.besselJ 1 (lam * (ϖ : ℂ)) / Complex.besselJ 0 (lam * (ϖ : ℂ))) := by rfl

private lemma hasDerivAt_besselJ_zero_comp {lam : ℂ} (ϖ : ℝ) : HasDerivAt (fun r : ℝ ↦
    Complex.besselJ 0 (lam * (r : ℂ))) (-lam * Complex.besselJ 1 (lam * (ϖ : ℂ))) ϖ := by
  have hz : HasDerivAt (fun r : ℝ ↦ lam * (r : ℂ)) lam ϖ := by
    simpa using ((hasDerivAt_id ϖ).ofReal_comp).const_mul lam
  have hJ := HasDerivAt.scomp ϖ (Complex.hasDerivAt_besselJ_int 0 (lam * (ϖ : ℂ))) hz
  have hneg := Complex.besselJ_neg_int 1 (lam * (ϖ : ℂ)); push_cast at hneg
  simp only [Function.comp_def, smul_eq_mul, Int.cast_zero, zero_sub, zero_add] at hJ
  rw [hneg] at hJ; exact hJ.congr_deriv (by simp; ring)

private lemma hasDerivAt_mul_besselJ_one_comp (lam : ℂ) (ϖ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (lam * (r : ℂ)) * Complex.besselJ 1 (lam * (r : ℂ)))
      (lam * (lam * (ϖ : ℂ)) * Complex.besselJ 0 (lam * (ϖ : ℂ))) ϖ := by
  have hz : HasDerivAt (fun r : ℝ ↦ lam * (r : ℂ)) lam ϖ := by
    simpa using ((hasDerivAt_id ϖ).ofReal_comp).const_mul lam
  have hJ := HasDerivAt.scomp ϖ (Complex.hasDerivAt_besselJ_int 1 (lam * (ϖ : ℂ))) hz
  have hrec := Complex.two_mul_self_mul_besselJ 1 (lam * (ϖ : ℂ)); have hmul := hz.fun_mul hJ
  simp only [Function.comp_def, smul_eq_mul, Int.cast_one, sub_self, one_add_one_eq_two] at hmul
  rw [show (1 - 1 : ℂ) = 0 by norm_num, show (1 + 1 : ℂ) = 2 by norm_num] at hrec
  exact hmul.congr_deriv (by linear_combination (lam / 2) * hrec)

/-- **Section 6 (Endnote 5) Interior Riccati Theorem**: `cohnInteriorY ρ_j ω₀ lam` solves
`IsStabilityRiccatiYOn` for Cohn's uniform hydrodynamic jet (`m = 0`) on
`{ϖ : ℝ | 0 < ϖ ∧ Complex.besselJ 0 (lam * (ϖ : ℂ)) ≠ 0}`. -/
theorem cohnInterior_isStabilityRiccatiYOn {ρ_j c_sj V_j Γ k : ℝ} {ω ω₀ lam : ℂ}
    (hρ : 0 < ρ_j) (hcs : 0 < c_sj) (hΓ : 0 < Γ) (hω₀ : ω₀ = ω - k * V_j) (hω₀_ne : ω₀ ≠ 0)
    (hlam : lam ^ 2 = ω₀ ^ 2 / (c_sj : ℂ) ^ 2 - (k : ℂ) ^ 2) :
    IsStabilityRiccatiYOn (mhdStabilityCoeffs (cohnInteriorState ρ_j c_sj V_j Γ) 0 k ω)
      (cohnInteriorY ρ_j ω₀ lam)
      {ϖ : ℝ | 0 < ϖ ∧ Complex.besselJ 0 (lam * (ϖ : ℂ)) ≠ 0} := by
  rw [isStabilityRiccatiYOn_iff]; intro ϖ ⟨hϖ, hJ0⟩
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hρc : (ρ_j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hcs_ne : (c_sj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcs.ne'
  have hΓ_ne : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ.ne'
  have hJ0_c : Complex.besselJ 0 ((ϖ : ℂ) * lam) ≠ 0 := by simpa [mul_comm] using hJ0
  have hdY : HasDerivAt (cohnInteriorY ρ_j ω₀ lam) (-((ρ_j : ℂ) * ω₀ ^ 2) / (ϖ : ℂ) *
      cohnInteriorY ρ_j ω₀ lam ϖ ^ 2 - lam ^ 2 * (ϖ : ℂ) / ((ρ_j : ℂ) * ω₀ ^ 2)) ϖ := by
    have hq := ((hasDerivAt_mul_besselJ_one_comp lam ϖ).fun_div
      (hasDerivAt_besselJ_zero_comp ϖ) hJ0).const_mul (-(1 / ((ρ_j : ℂ) * ω₀ ^ 2)))
    rw [show (fun r : ℝ ↦ -(1 / ((ρ_j : ℂ) * ω₀ ^ 2)) * ((lam * (r : ℂ)) *
        Complex.besselJ 1 (lam * (r : ℂ)) / Complex.besselJ 0 (lam * (r : ℂ)))) =
        cohnInteriorY ρ_j ω₀ lam by ext r; simp [cohnInteriorY_apply]; ring] at hq
    convert hq using 1; simp only [cohnInteriorY_apply]; field_simp [hϖc, hρc, hω₀_ne, hJ0_c]; ring
  have hκ : mhdKappaTildeSq (cohnInteriorState ρ_j c_sj V_j Γ) 0 k ω ϖ = lam ^ 2 := by
    simp only [mhdKappaTildeSq_apply, mhdSoundSpeedSq_apply, mhdOmegaCo_apply, mhdKCoDotB0_apply,
      mhdKCoSq_apply, mhdB0Sq_apply, cohnInteriorState, ← hω₀]; push_cast
    rw [hlam]; field_simp [hρc, hcs_ne, hΓ_ne, hω₀_ne]; ring
  refine ⟨hϖc, ?_⟩; convert hdY using 1
  simp only [mhdStabilityCoeffs_F₂₁, mhdStabilityCoeffs_F₂₂, mhdStabilityCoeffs_F₁₁,
    mhdStabilityCoeffs_F₁₂, mhdStabilityCoeffs_D, mhdOmegaCo_apply, mhdKCoDotB0_apply]
  rw [hκ]; simp only [cohnInteriorState]; push_cast
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]; rw [← hω₀]; field_simp [hϖc, hρc, hω₀_ne]; ring

/-- Non-vacuity of the interior regular set on $\mathcal{N}_>(0)$ for $\lambda \in \mathbb{C}$. -/
theorem cohnInterior_regular_eventually (lam : ℂ) :
    ∀ᶠ ϖ : ℝ in 𝓝[>] (0 : ℝ), 0 < ϖ ∧ Complex.besselJ 0 (lam * (ϖ : ℂ)) ≠ 0 :=
  eventually_mem_nhdsWithin.and ((((continuous_iff_continuousAt.mpr fun ϖ ↦
    (hasDerivAt_besselJ_zero_comp ϖ).continuousAt).tendsto 0).eventually_ne
      (by simp [Complex.besselJ_zero])).filter_mono nhdsWithin_le_nhds)

/-- Alfvén velocity scale $v_A = |I| / \sqrt{\rho_e}$ in Cohn's exterior (Section 6, Endnote 5). -/
def cohnAlfvenScale (I_curr ρ_e : ℝ) : ℝ := |I_curr| / Real.sqrt ρ_e
/-- Definitional unfolding of `cohnAlfvenScale`. -/
theorem cohnAlfvenScale_def (I ρ : ℝ) : cohnAlfvenScale I ρ = |I| / Real.sqrt ρ := by rfl
/-- Pointwise evaluation of `cohnAlfvenScale`. -/
@[simp] theorem cohnAlfvenScale_apply (I ρ : ℝ) : cohnAlfvenScale I ρ = |I| / Real.sqrt ρ := by rfl
/-- Positivity of `cohnAlfvenScale` when `I_curr ≠ 0` and `0 < ρ_e`. -/
theorem cohnAlfvenScale_pos {I_curr ρ_e : ℝ} (hI : I_curr ≠ 0) (hρ : 0 < ρ_e) :
    0 < cohnAlfvenScale I_curr ρ_e := div_pos (abs_pos.mpr hI) (Real.sqrt_pos.mpr hρ)
/-- Squared identity $v_A^2 = I^2 / \rho_e$ for `0 ≤ ρ_e`. -/
theorem cohnAlfvenScale_sq (I_curr : ℝ) {ρ_e : ℝ} (hρ : 0 ≤ ρ_e) :
    cohnAlfvenScale I_curr ρ_e ^ 2 = I_curr ^ 2 / ρ_e := by
  rw [cohnAlfvenScale_apply, div_pow, sq_abs, Real.sq_sqrt hρ]
/-- Kummer variable $\mathrm{z}(\varpi) = (-i \omega / v_A) \varpi^2$ (Section 6, Endnote 5). -/
def cohnExteriorZ (I_curr ρ_e : ℝ) (ω : ℂ) (ϖ : ℝ) : ℂ :=
  (-Complex.I * ω / (cohnAlfvenScale I_curr ρ_e : ℂ)) * (ϖ : ℂ) ^ 2
/-- Definitional unfolding of `cohnExteriorZ`. -/
theorem cohnExteriorZ_def (I_curr ρ_e : ℝ) (ω : ℂ) : cohnExteriorZ I_curr ρ_e ω = fun ϖ : ℝ ↦
    (-Complex.I * ω / (cohnAlfvenScale I_curr ρ_e : ℂ)) * (ϖ : ℂ) ^ 2 := by rfl
/-- Pointwise evaluation of `cohnExteriorZ`. -/
@[simp] theorem cohnExteriorZ_apply (I_curr ρ_e : ℝ) (ω : ℂ) (ϖ : ℝ) : cohnExteriorZ I_curr ρ_e
    ω ϖ = (-Complex.I * ω / (cohnAlfvenScale I_curr ρ_e : ℂ)) * (ϖ : ℂ) ^ 2 := by rfl
/-- Kummer parameter $a = \frac{3}{2} + i \frac{k^2 v_A}{4 \omega}$ (Section 6, Endnote 5). -/
def cohnExteriorParamA (I_curr ρ_e k : ℝ) (ω : ℂ) : ℂ :=
  (3 / 2 : ℂ) + Complex.I * ((k ^ 2 * cohnAlfvenScale I_curr ρ_e : ℝ) : ℂ) / (4 * ω)
/-- Definitional unfolding of `cohnExteriorParamA`. -/
theorem cohnExteriorParamA_def (I_curr ρ_e k : ℝ) (ω : ℂ) : cohnExteriorParamA I_curr ρ_e k ω =
    (3 / 2 : ℂ) + Complex.I * ((k ^ 2 * cohnAlfvenScale I_curr ρ_e : ℝ) : ℂ) / (4 * ω) := by rfl
/-- Pointwise evaluation of `cohnExteriorParamA`. -/
@[simp] theorem cohnExteriorParamA_apply (I_curr ρ_e k : ℝ) (ω : ℂ) : cohnExteriorParamA I_curr
    ρ_e k ω = (3 / 2 : ℂ) + Complex.I * ((k ^ 2 * cohnAlfvenScale I_curr ρ_e : ℝ) : ℂ) /
      (4 * ω) := by rfl
/-- Cohn's analytical exterior $m = 0$ Riccati solution via canonical `Complex.kummerU`
(Section 6, Endnote 5). -/
def cohnExteriorY (I_curr ρ_e k : ℝ) (ω : ℂ) (ϖ : ℝ) : ℂ :=
  let a := cohnExteriorParamA I_curr ρ_e k ω; let z := cohnExteriorZ I_curr ρ_e ω ϖ;
  let U := Complex.kummerU a 3 z; let dU := deriv (Complex.kummerU a 3) z;
  ((ϖ : ℂ) ^ 4 / (I_curr : ℂ) ^ 2) * (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1)⁻¹
/-- Definitional unfolding of `cohnExteriorY`. -/
theorem cohnExteriorY_def (I_curr ρ_e k : ℝ) (ω : ℂ) : cohnExteriorY I_curr ρ_e k ω = fun ϖ : ℝ ↦
    let a := cohnExteriorParamA I_curr ρ_e k ω; let z := cohnExteriorZ I_curr ρ_e ω ϖ;
    let U := Complex.kummerU a 3 z; let dU := deriv (Complex.kummerU a 3) z;
    ((ϖ : ℂ) ^ 4 / (I_curr : ℂ) ^ 2) * (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1)⁻¹ := by rfl
/-- Pointwise evaluation of `cohnExteriorY`. -/
@[simp] theorem cohnExteriorY_apply (I_curr ρ_e k : ℝ) (ω : ℂ) (ϖ : ℝ) : cohnExteriorY I_curr ρ_e
    k ω ϖ = let a := cohnExteriorParamA I_curr ρ_e k ω; let z := cohnExteriorZ I_curr ρ_e ω ϖ;
      let U := Complex.kummerU a 3 z; let dU := deriv (Complex.kummerU a 3) z;
      ((ϖ : ℂ) ^ 4 / (I_curr : ℂ) ^ 2) * (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1)⁻¹ := by rfl

/-- **Automatic right-half-plane positivity for $\mathrm{z}$** when `0 < ω.im`. -/
theorem cohnExteriorZ_re_pos {I_curr ρ_e : ℝ} {ω : ℂ} {ϖ : ℝ}
    (hI : I_curr ≠ 0) (hρ : 0 < ρ_e) (hω : 0 < ω.im) (hϖ : 0 < ϖ) :
    0 < (cohnExteriorZ I_curr ρ_e ω ϖ).re := by
  rw [cohnExteriorZ_apply, show (-Complex.I * ω / (cohnAlfvenScale I_curr ρ_e : ℂ)) * (ϖ : ℂ) ^ 2 =
      (-Complex.I * ω) * ((ϖ ^ 2 / cohnAlfvenScale I_curr ρ_e : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im, zero_mul, zero_sub]
  simpa using mul_pos hω (div_pos (sq_pos_of_pos hϖ) (cohnAlfvenScale_pos hI hρ))

/-- **Automatic right-half-plane positivity for $a$** when `0 < ω.im`. -/
theorem cohnExteriorParamA_re_pos {I_curr ρ_e k : ℝ} {ω : ℂ}
    (hI : I_curr ≠ 0) (hρ : 0 < ρ_e) (hω : 0 < ω.im) :
    0 < (cohnExteriorParamA I_curr ρ_e k ω).re := by
  have hvA := cohnAlfvenScale_pos hI hρ; have hω_ne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω
  have hdiv_re : (Complex.I / ω).re = ω.im / Complex.normSq ω := by
    rw [div_eq_mul_inv, Complex.inv_def]; simp [Complex.mul_re]; ring
  have hterm : 0 ≤ (Complex.I * ((k ^ 2 * cohnAlfvenScale I_curr ρ_e : ℝ) : ℂ) / (4 * ω)).re := by
    rw [show Complex.I * ((k ^ 2 * cohnAlfvenScale I_curr ρ_e : ℝ) : ℂ) / (4 * ω) =
        (Complex.I / ω) * (((k ^ 2 * cohnAlfvenScale I_curr ρ_e) / 4 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hdiv_re]
    exact mul_nonneg (div_nonneg hω.le (Complex.normSq_pos.mpr hω_ne).le) (by positivity)
  rw [cohnExteriorParamA, Complex.add_re]; linarith [show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num]

private lemma cohnExterior_hasDerivAt_kummerU_pair {I_curr ρ_e k : ℝ} {ω : ℂ}
    (hI : I_curr ≠ 0) (hρ : 0 < ρ_e) (hω : 0 < ω.im) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    let a := cohnExteriorParamA I_curr ρ_e k ω; let z : ℝ → ℂ := cohnExteriorZ I_curr ρ_e ω;
    let z' := 2 * (-Complex.I * ω / (cohnAlfvenScale I_curr ρ_e : ℂ)) * (ϖ : ℂ);
    HasDerivAt (fun r : ℝ ↦ Complex.kummerU a 3 (z r)) (z' * deriv (Complex.kummerU a 3) (z ϖ)) ϖ ∧
      HasDerivAt (fun r : ℝ ↦ deriv (Complex.kummerU a 3) (z r))
        (z' * deriv (deriv (Complex.kummerU a 3)) (z ϖ)) ϖ := by
  intro a z z'; have ha : 0 < a.re := cohnExteriorParamA_re_pos hI hρ hω
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have hz : 0 < (z ϖ).re := cohnExteriorZ_re_pos hI hρ hω hϖ
  have hdz : HasDerivAt z z' ϖ := ((((hasDerivAt_id ϖ).ofReal_comp).fun_pow 2).const_mul
    (-Complex.I * ω / (cohnAlfvenScale I_curr ρ_e : ℂ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [z])
      |>.congr_deriv (by simp [z']; ring))
  have hdU_ev : deriv (Complex.kummerU a 3) =ᶠ[𝓝 (z ϖ)] fun w ↦ -a * Complex.kummerU (a + 1) 4 w :=
    Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz) fun _ hw ↦ by
      simpa [show (3 : ℂ) + 1 = 4 by norm_num] using Complex.deriv_kummerU ha 3 hw
  have hU := (Complex.hasDerivAt_kummerU ha 3 hz).differentiableAt.hasDerivAt
  have hdU := (((Complex.hasDerivAt_kummerU ha1 4 hz).const_mul (-a)).differentiableAt
    |>.congr_of_eventuallyEq hdU_ev).hasDerivAt
  exact ⟨by simpa [Function.comp_def, smul_eq_mul] using HasDerivAt.scomp ϖ hU hdz,
    by simpa [Function.comp_def, smul_eq_mul] using HasDerivAt.scomp ϖ hdU hdz⟩

/-- **Section 6 (Endnote 5) Exterior Riccati Theorem**: for any unstable temporal mode `0 < ω.im`
($I \ne 0$, $\rho_e > 0$, $m = 0$), `cohnExteriorY I_curr ρ_e k ω` solves `IsStabilityRiccatiYOn`
for `mhdStabilityCoeffs (cohnExteriorState ρ_e I_curr) 0 k ω` on its regular domain. -/
theorem cohnExterior_isStabilityRiccatiYOn {I_curr ρ_e k : ℝ} {ω : ℂ}
    (hI : I_curr ≠ 0) (hρ : 0 < ρ_e) (hω : 0 < ω.im) :
    IsStabilityRiccatiYOn (mhdStabilityCoeffs (cohnExteriorState ρ_e I_curr) 0 k ω)
      (cohnExteriorY I_curr ρ_e k ω)
      {ϖ : ℝ | 0 < ϖ ∧ let a := cohnExteriorParamA I_curr ρ_e k ω;
        let z := cohnExteriorZ I_curr ρ_e ω ϖ; let U := Complex.kummerU a 3 z;
        let dU := deriv (Complex.kummerU a 3) z;
        ((4 - z) * U + 2 * z * dU) ≠ 0 ∧ (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1) ≠ 0} := by
  rw [isStabilityRiccatiYOn_iff]; rintro ϖ ⟨hϖ, hN0, hQ0⟩
  set vA := cohnAlfvenScale I_curr ρ_e; set α : ℂ := -Complex.I * ω / (vA : ℂ)
  have hvAc : (vA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cohnAlfvenScale_pos hI hρ).ne'
  have hvA_sq : ((vA : ℂ)) ^ 2 = (I_curr : ℂ) ^ 2 / (ρ_e : ℂ) := by
    norm_cast; exact cohnAlfvenScale_sq I_curr hρ.le
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hIc : (I_curr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI
  have hρc : (ρ_e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hω_ne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω
  have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hω_ne) hvAc
  set a := cohnExteriorParamA I_curr ρ_e k ω; set z : ℝ → ℂ := cohnExteriorZ I_curr ρ_e ω
  have ha : 0 < a.re := cohnExteriorParamA_re_pos hI hρ hω
  have hz : 0 < (z ϖ).re := cohnExteriorZ_re_pos hI hρ hω hϖ
  obtain ⟨hU, hdU⟩ := cohnExterior_hasDerivAt_kummerU_pair hI hρ hω hϖ
  have hode := Complex.kummerU_ode ha 3 hz; set U := Complex.kummerU a 3 (z ϖ)
  set dU := deriv (Complex.kummerU a 3) (z ϖ); set ddU := deriv (deriv (Complex.kummerU a 3)) (z ϖ)
  set N : ℂ := (4 - z ϖ) * U + 2 * z ϖ * dU; set M : ℂ := (z ϖ ^ 2 - z ϖ + 4) * U + 2 * z ϖ * dU
  have hM0 : M ≠ 0 := fun hM_eq ↦ hQ0 <| by
    rw [div_sub_one hN0, show -z ϖ ^ 2 * U - N = -M by dsimp [M, N]; ring, hM_eq, neg_zero]
    rw [zero_div]
  set z' : ℂ := 2 * α * (ϖ : ℂ)
  have hdz : HasDerivAt z z' ϖ :=
    ((((hasDerivAt_id ϖ).ofReal_comp).fun_pow 2).const_mul α |>.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp only [z, cohnExteriorZ_apply, α, id_eq]; ring)
      |>.congr_deriv (by simp [z']; ring))
  have hN : HasDerivAt (fun r : ℝ ↦ (4 - z r) * Complex.kummerU a 3 (z r) + 2 * z r *
      deriv (Complex.kummerU a 3) (z r)) (z' * ((2 * a - 1) * U + z ϖ * dU)) ϖ := by
    refine ((((hasDerivAt_const ϖ (4 : ℂ)).fun_sub hdz).fun_mul hU).fun_add
      ((hdz.const_mul (2 : ℂ)).fun_mul hdU)).congr_deriv ?_
    change (0 - z') * U + (4 - z ϖ) * (z' * dU) + (2 * z' * dU + 2 * z ϖ * (z' * ddU)) = _
    linear_combination 2 * z' * hode
  have hQ : HasDerivAt (fun r : ℝ ↦ -(z r) ^ 2 * Complex.kummerU a 3 (z r) / ((4 - z r) *
        Complex.kummerU a 3 (z r) + 2 * z r * deriv (Complex.kummerU a 3) (z r)) - 1)
      (((-(2 * z ϖ * z') * U + -(z ϖ) ^ 2 * (z' * dU)) * N - (-(z ϖ) ^ 2 * U) *
        (z' * ((2 * a - 1) * U + z ϖ * dU))) / N ^ 2) ϖ :=
    (((hdz.fun_pow 2).fun_neg.fun_mul hU |>.congr_deriv
      (show -(2 * z ϖ ^ (2 - 1) * z') * U + -z ϖ ^ 2 * (z' * dU) =
        -(2 * z ϖ * z') * U + -z ϖ ^ 2 * (z' * dU) by norm_num)).fun_div hN hN0).sub_const 1
  have hpref : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ 4 / (I_curr : ℂ) ^ 2)
      (4 * (ϖ : ℂ) ^ 3 / (I_curr : ℂ) ^ 2) ϖ := ((((hasDerivAt_id ϖ).ofReal_comp).fun_pow
        4).div_const ((I_curr : ℂ) ^ 2) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp) |>.congr_deriv (by simp [mul_div_assoc]))
  have hα2 : α ^ 2 = -((ρ_e : ℂ) * ω ^ 2) / (I_curr : ℂ) ^ 2 := by
    dsimp [α]; rw [div_pow, mul_pow, neg_sq, Complex.I_sq, hvA_sq]; field_simp [hρc, hIc]
  have hρ_eq : (ρ_e : ℂ) * ω ^ 2 = -(I_curr : ℂ) ^ 2 * α ^ 2 := by rw [hα2]; field_simp [hIc]
  have h2a1 : 2 * a - 1 = 2 + (k : ℂ) ^ 2 / (2 * α) := by
    dsimp [a, cohnExteriorParamA, α]; push_cast
    field_simp [Complex.I_ne_zero, hω_ne, hvAc]; ring_nf; simp [vA, Complex.I_sq]; ring
  have hQ_rw : -z ϖ ^ 2 * U / N - 1 = -(M / N) := by
    rw [div_sub_one hN0, show (-z ϖ ^ 2 * U - N) / N = -(M / N) by dsimp [M, N]; ring]
  have hMN_inv : (-(M / N))⁻¹ = -(N / M) := by rw [inv_neg, inv_div]
  have hdY : HasDerivAt (cohnExteriorY I_curr ρ_e k ω) (4 * (ϖ : ℂ) ^ 3 / (I_curr : ℂ) ^ 2 *
      (-(N / M)) + (ϖ : ℂ) ^ 4 / (I_curr : ℂ) ^ 2 *
        (-(((-(2 * z ϖ * z') * U + -(z ϖ) ^ 2 * (z' * dU)) * N - (-(z ϖ) ^ 2 * U) *
          (z' * ((2 + (k : ℂ) ^ 2 / (2 * α)) * U + z ϖ * dU))) / N ^ 2) / (-(M / N)) ^ 2)) ϖ := by
    refine (hpref.fun_mul (hQ.fun_inv hQ0)).congr_deriv ?_
    change 4 * (ϖ : ℂ) ^ 3 / (I_curr : ℂ) ^ 2 * (-z ϖ ^ 2 * U / N - 1)⁻¹ +
      (ϖ : ℂ) ^ 4 / (I_curr : ℂ) ^ 2 * _ = _; rw [hQ_rw, hMN_inv, h2a1]
  have hY_val : cohnExteriorY I_curr ρ_e k ω ϖ = (ϖ : ℂ) ^ 4 / (I_curr : ℂ) ^ 2 * (-(N / M)) := by
    rw [cohnExteriorY_apply]; dsimp only; rw [hQ_rw, hMN_inv]
  have hκ_ext : mhdKappaTildeSq (cohnExteriorState ρ_e I_curr) 0 k ω ϖ =
      -α ^ 2 * (ϖ : ℂ) ^ 2 - (k : ℂ) ^ 2 := by
    simp only [mhdKappaTildeSq_apply, mhdSoundSpeedSq_apply, mhdOmegaCo_apply, mhdKCoDotB0_apply,
      mhdKCoSq_apply, mhdB0Sq_apply, cohnExteriorState]; push_cast
    simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [show (ρ_e : ℂ) * ω ^ 4 = ((ρ_e : ℂ) * ω ^ 2) * ω ^ 2 by ring, hρ_eq]
    field_simp [hIc, hα_ne, hϖc]; ring
  refine ⟨hϖc, ?_⟩; convert hdY using 1
  simp only [mhdStabilityCoeffs_F₂₁, mhdStabilityCoeffs_F₂₂, mhdStabilityCoeffs_F₁₁,
    mhdStabilityCoeffs_F₁₂, mhdStabilityCoeffs_D, mhdOmegaCo_apply, mhdKCoDotB0_apply]
  rw [hκ_ext, hY_val]; simp only [cohnExteriorState]; push_cast
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [hρ_eq]; field_simp [hϖc, hIc, hα_ne, hN0, hM0]; dsimp only [M, N]
  rw [show z ϖ = α * (ϖ : ℂ) ^ 2 from rfl, show z' = 2 * α * (ϖ : ℂ) from rfl]; ring

/-- Non-vacuity of the exterior regular set at large radii for unstable modes `0 < ω.im`. -/
theorem cohnExterior_regular_eventually {I_curr ρ_e k : ℝ} {ω : ℂ}
    (hI : I_curr ≠ 0) (hρ : 0 < ρ_e) (hω : 0 < ω.im) :
    ∀ᶠ ϖ in atTop, 0 < ϖ ∧ let a := cohnExteriorParamA I_curr ρ_e k ω;
      let z := cohnExteriorZ I_curr ρ_e ω ϖ; let U := Complex.kummerU a 3 z;
      let dU := deriv (Complex.kummerU a 3) z;
      ((4 - z) * U + 2 * z * dU) ≠ 0 ∧ (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1) ≠ 0 := by
  set vA := cohnAlfvenScale I_curr ρ_e; have hvA : 0 < vA := cohnAlfvenScale_pos hI hρ
  set α : ℂ := -Complex.I * ω / (vA : ℂ)
  have hα_re : 0 < α.re := by
    rw [show α = (-Complex.I * ω) * ((vA⁻¹ : ℝ) : ℂ) by dsimp [α]; push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im, zero_mul, zero_sub]
    simpa using mul_pos hω (inv_pos.mpr hvA)
  have hα_norm : 0 < ‖α‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hα_re
  set δ : ℝ := α.re / ‖α‖; have hδ : 0 < δ := div_pos hα_re hα_norm
  set z : ℝ → ℂ := cohnExteriorZ I_curr ρ_e ω
  have hz_eq (ϖ : ℝ) : z ϖ = α * ((ϖ ^ 2 : ℝ) : ℂ) := by
    simp only [z, cohnExteriorZ_apply, α]; push_cast; ring
  have hnorm_top : Tendsto (fun ϖ : ℝ ↦ ‖z ϖ‖) atTop atTop := by
    rw [show (fun ϖ : ℝ ↦ ‖z ϖ‖) = fun ϖ : ℝ ↦ ‖α‖ * ϖ ^ 2 from funext fun ϖ ↦ by
      rw [hz_eq ϖ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]]
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop hα_norm
  have hz_top : Tendsto z atTop (comap norm atTop ⊓ 𝓟 {w : ℂ | δ * ‖w‖ ≤ w.re}) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hnorm_top, tendsto_principal.mpr <|
      Eventually.of_forall fun ϖ ↦ ?_⟩
    rw [hz_eq ϖ, mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ϖ)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show δ * (‖α‖ * ϖ ^ 2) = (δ * ‖α‖) * ϖ ^ 2 by ring, div_mul_cancel₀ _ hα_norm.ne']
  set a := cohnExteriorParamA I_curr ρ_e k ω
  have ha : 0 < a.re := cohnExteriorParamA_re_pos hI hρ hω
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have hU_lim := (Complex.tendsto_cpow_mul_kummerU_sector ha 3 hδ).comp hz_top
  have hU1_lim := (Complex.tendsto_cpow_mul_kummerU_sector ha1 4 hδ).comp hz_top
  have hz_inv : Tendsto (fun ϖ : ℝ ↦ (z ϖ)⁻¹) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    <| (tendsto_inv_atTop_zero.comp hnorm_top).congr fun ϖ ↦ by simp
  have hcongr (ϖ : ℝ) (hϖ : 0 < ϖ) : deriv (Complex.kummerU a 3) (z ϖ) = -a *
      Complex.kummerU (a + 1) 4 (z ϖ) ∧ (z ϖ) ^ (a + 1) = (z ϖ) ^ a * z ϖ ∧ z ϖ ≠ 0 := by
    have hz_re : 0 < (z ϖ).re := cohnExteriorZ_re_pos hI hρ hω hϖ
    have hz_ne : z ϖ ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
    exact ⟨by simpa [show (3 : ℂ) + 1 = 4 by norm_num] using Complex.deriv_kummerU ha 3 hz_re,
      by rw [Complex.cpow_add _ _ hz_ne, Complex.cpow_one], hz_ne⟩
  have hlim1 : Tendsto (fun ϖ : ℝ ↦ ((z ϖ) ^ a * (z ϖ)⁻¹) * ((4 - z ϖ) * Complex.kummerU a 3 (z ϖ)
      + 2 * z ϖ * deriv (Complex.kummerU a 3) (z ϖ))) atTop (𝓝 (-1)) := by
    refine (Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ϖ hϖ ↦ ?_) <| by
      simpa using (((hz_inv.const_mul 4).sub_const 1).mul hU_lim).add
        ((hz_inv.const_mul (-2 * a)).mul hU1_lim))
    obtain ⟨hd, hcp, hz_ne⟩ := hcongr ϖ hϖ; dsimp only; rw [hd, hcp]; field_simp [hz_ne]
  have hlim2 : Tendsto (fun ϖ : ℝ ↦ ((z ϖ) ^ a * (z ϖ)⁻¹ ^ 2) * (((z ϖ) ^ 2 - z ϖ + 4) *
      Complex.kummerU a 3 (z ϖ) + 2 * z ϖ * deriv (Complex.kummerU a 3) (z ϖ))) atTop (𝓝 1) := by
    refine (Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ϖ hϖ ↦ ?_) <| by
      simpa using ((((tendsto_const_nhds (x := (1 : ℂ)).sub hz_inv).add
        ((hz_inv.pow 2).const_mul 4)).mul hU_lim).add
        (((hz_inv.pow 2).const_mul (-2 * a)).mul hU1_lim)))
    obtain ⟨hd, hcp, hz_ne⟩ := hcongr ϖ hϖ; dsimp only; rw [hd, hcp]; field_simp [hz_ne]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim1.eventually_ne (show (-1 : ℂ) ≠ 0 by norm_num),
    hlim2.eventually_ne one_ne_zero] with ϖ hϖ h1 h2
  have hN_ne : (4 - z ϖ) * Complex.kummerU a 3 (z ϖ) + 2 * z ϖ *
      deriv (Complex.kummerU a 3) (z ϖ) ≠ 0 := fun h0 ↦ h1 (by simp [h0])
  have hM_ne : ((z ϖ) ^ 2 - z ϖ + 4) * Complex.kummerU a 3 (z ϖ) + 2 * z ϖ *
      deriv (Complex.kummerU a 3) (z ϖ) ≠ 0 := fun h0 ↦ h2 (by simp [h0])
  refine ⟨hϖ, hN_ne, fun hQ0 ↦ hM_ne ?_⟩
  rw [div_sub_one hN_ne, show -z ϖ ^ 2 * Complex.kummerU a 3 (z ϖ) - ((4 - z ϖ) *
      Complex.kummerU a 3 (z ϖ) + 2 * z ϖ * deriv (Complex.kummerU a 3) (z ϖ)) = -(((z ϖ) ^ 2 -
        z ϖ + 4) * Complex.kummerU a 3 (z ϖ) + 2 * z ϖ * deriv (Complex.kummerU a 3) (z ϖ)) by
      ring, neg_div, neg_eq_zero, div_eq_zero_iff] at hQ0
  exact hQ0.resolve_right hN_ne

/-! ### 3. Interface Jump Continuity vs. Schwarzian Quantization and Concrete Witness -/

/-- **Section 6, Schwarzian-$g$ interface quantization equivalence** (lines 683–685, 738, 749). -/
theorem schwarzianG_interface_continuity_iff {Y₄ Y₃ g₁ : ℝ → ℂ} {g₁_axis g₁_inf : ℂ} {ϖ_j : ℝ}
    (hg_axis : g₁ ϖ_j ≠ g₁_axis) (hg_inf : g₁ ϖ_j ≠ g₁_inf)
    (hW_neg : stabilityGSplit Y₄ Y₃ g₁ (-g₁_axis) ϖ_j ≠ 0)
    (hW_pos : stabilityGSplit Y₄ Y₃ g₁ (-g₁_inf) ϖ_j ≠ 0) :
    (stabilityGSplit Y₄ Y₃ g₁ (-g₁_inf) ϖ_j)⁻¹ = (stabilityGSplit Y₄ Y₃ g₁ (-g₁_axis) ϖ_j)⁻¹ ↔
      g₁_inf - g₁_axis = 0 := by
  have hd_axis : g₁ ϖ_j + -g₁_axis ≠ 0 := sub_ne_zero.mpr hg_axis
  have hd_inf : g₁ ϖ_j + -g₁_inf ≠ 0 := sub_ne_zero.mpr hg_inf
  rw [inv_eq_one_div, inv_eq_one_div, div_eq_div_iff hW_pos hW_neg, one_mul, one_mul, eq_comm,
    ← sub_eq_zero]; simp only [stabilityGSplit_apply]
  rw [show (Y₄ ϖ_j - Complex.exp (-2 * Y₃ ϖ_j) / (g₁ ϖ_j + -g₁_inf)) - (Y₄ ϖ_j -
      Complex.exp (-2 * Y₃ ϖ_j) / (g₁ ϖ_j + -g₁_axis)) = -(Complex.exp (-2 * Y₃ ϖ_j) *
        (g₁_inf - g₁_axis) / ((g₁ ϖ_j + -g₁_inf) * (g₁ ϖ_j + -g₁_axis))) by
      field_simp [hd_axis, hd_inf]; ring, neg_eq_zero, div_eq_zero_iff, mul_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right (mul_ne_zero hd_inf hd_axis)).resolve_left
    (Complex.exp_ne_zero _), fun h ↦ Or.inl (Or.inr h)⟩

/-- **Section 6, Schwarzian-$\Phi$ interface quantization equivalence** (lines 654–662, 761). -/
theorem schwarzianPhi_interface_continuity_iff {Y₄ Y₃ Φ₁ : ℝ → ℂ} {Φ₁_axis Φ₁_inf : ℂ} {ϖ_j : ℝ}
    (hY₃ : Y₃ ϖ_j ≠ 0) (hsin_axis : Complex.sin ((Φ₁ ϖ_j - Φ₁_axis) / 2) ≠ 0)
    (hsin_inf : Complex.sin ((Φ₁ ϖ_j - Φ₁_inf) / 2) ≠ 0)
    (hW_neg : stabilityPhiSplit Y₄ Y₃ Φ₁ (-Φ₁_axis) ϖ_j ≠ 0)
    (hW_pos : stabilityPhiSplit Y₄ Y₃ Φ₁ (-Φ₁_inf) ϖ_j ≠ 0) :
    (stabilityPhiSplit Y₄ Y₃ Φ₁ (-Φ₁_inf) ϖ_j)⁻¹ =
        (stabilityPhiSplit Y₄ Y₃ Φ₁ (-Φ₁_axis) ϖ_j)⁻¹ ↔
      Complex.sin ((Φ₁_inf - Φ₁_axis) / 2) = 0 := by
  rw [inv_eq_one_div, inv_eq_one_div, div_eq_div_iff hW_pos hW_neg, one_mul, one_mul, eq_comm,
    ← sub_eq_zero]
  simp only [stabilityPhiSplit_apply, Complex.cot_eq_cos_div_sin,
    show (Φ₁ ϖ_j + -Φ₁_axis) / 2 = (Φ₁ ϖ_j - Φ₁_axis) / 2 by ring,
    show (Φ₁ ϖ_j + -Φ₁_inf) / 2 = (Φ₁ ϖ_j - Φ₁_inf) / 2 by ring]
  have hdiff : Complex.sin ((Φ₁_inf - Φ₁_axis) / 2) =
      Complex.sin ((Φ₁ ϖ_j - Φ₁_axis) / 2) * Complex.cos ((Φ₁ ϖ_j - Φ₁_inf) / 2) -
        Complex.cos ((Φ₁ ϖ_j - Φ₁_axis) / 2) * Complex.sin ((Φ₁ ϖ_j - Φ₁_inf) / 2) := by
    rw [show (Φ₁_inf - Φ₁_axis) / 2 = (Φ₁ ϖ_j - Φ₁_axis) / 2 - (Φ₁ ϖ_j - Φ₁_inf) / 2 by ring,
      Complex.sin_sub]
  rw [show (Y₄ ϖ_j - Y₃ ϖ_j * (Complex.cos ((Φ₁ ϖ_j - Φ₁_inf) / 2) /
        Complex.sin ((Φ₁ ϖ_j - Φ₁_inf) / 2))) - (Y₄ ϖ_j - Y₃ ϖ_j *
        (Complex.cos ((Φ₁ ϖ_j - Φ₁_axis) / 2) / Complex.sin ((Φ₁ ϖ_j - Φ₁_axis) / 2))) =
      -(Y₃ ϖ_j * Complex.sin ((Φ₁_inf - Φ₁_axis) / 2) / (Complex.sin ((Φ₁ ϖ_j - Φ₁_axis) / 2) *
        Complex.sin ((Φ₁ ϖ_j - Φ₁_inf) / 2))) by rw [hdiff]; field_simp [hsin_axis, hsin_inf]; ring,
    neg_eq_zero, div_eq_zero_iff, mul_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right (mul_ne_zero hsin_axis hsin_inf)).resolve_left hY₃,
    fun h ↦ Or.inl (Or.inr h)⟩

/-- **Section 6 benchmark non-vacuity witness** ($M = 1$, $\eta = 0.01$, $\Gamma = 5/3$,
$\rho_j = 1$, $c_{sj} = 1$, $\varpi_j = 1$, $k = \pi$, $\omega = 3.08 + 1.97 i$). -/
theorem cohn_benchmark_joint_witness :
    let st_in := cohnInteriorState 1 1 1 (5 / 3);
    let st_ex := cohnExteriorState 0.01 (Real.sqrt (6 / 5));
    let ω : ℂ := 3.08 + 1.97 * Complex.I; let ω₀ : ℂ := ω - Real.pi;
    let lam : ℂ := (ω₀ ^ 2 - (Real.pi : ℂ) ^ 2) ^ (1 / 2 : ℂ);
    cohnPressureBalance 1 1 (5 / 3) (Real.sqrt (6 / 5)) 1 ∧
      IsMHDEquilibriumOn st_in (Ioi 0) ∧ IsMHDEquilibriumOn st_ex (Ioi 0) ∧
      mhdStabilityCoeffs st_ex (-1) Real.pi ω = mhdStabilityCoeffs st_ex 1 Real.pi ω ∧
      0 < (cohnExteriorParamA (Real.sqrt (6 / 5)) 0.01 Real.pi ω).re ∧
      (∃ ϖ ∈ Ioi (0 : ℝ), 0 < (cohnExteriorZ (Real.sqrt (6 / 5)) 0.01 ω ϖ).re) ∧
      IsStabilityRiccatiYOn (mhdStabilityCoeffs st_in 0 Real.pi ω)
        (cohnInteriorY 1 ω₀ lam) {ϖ : ℝ | 0 < ϖ ∧ Complex.besselJ 0 (lam * (ϖ : ℂ)) ≠ 0} ∧
      {ϖ : ℝ | 0 < ϖ ∧ Complex.besselJ 0 (lam * (ϖ : ℂ)) ≠ 0}.Nonempty ∧
      IsStabilityRiccatiYOn (mhdStabilityCoeffs st_ex 0 Real.pi ω)
        (cohnExteriorY (Real.sqrt (6 / 5)) 0.01 Real.pi ω)
        {ϖ : ℝ | 0 < ϖ ∧ let a := cohnExteriorParamA (Real.sqrt (6 / 5)) 0.01 Real.pi ω;
          let z := cohnExteriorZ (Real.sqrt (6 / 5)) 0.01 ω ϖ; let U := Complex.kummerU a 3 z;
          let dU := deriv (Complex.kummerU a 3) z;
          ((4 - z) * U + 2 * z * dU) ≠ 0 ∧ (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1) ≠ 0} ∧
      {ϖ : ℝ | 0 < ϖ ∧ let a := cohnExteriorParamA (Real.sqrt (6 / 5)) 0.01 Real.pi ω;
          let z := cohnExteriorZ (Real.sqrt (6 / 5)) 0.01 ω ϖ; let U := Complex.kummerU a 3 z;
          let dU := deriv (Complex.kummerU a 3) z; ((4 - z) * U + 2 * z * dU) ≠ 0 ∧
            (-z ^ 2 * U / ((4 - z) * U + 2 * z * dU) - 1) ≠ 0}.Nonempty := by
  have hI : Real.sqrt (6 / 5) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hρe : (0 : ℝ) < 0.01 := by norm_num
  have hω_im : 0 < (3.08 + 1.97 * Complex.I : ℂ).im := by norm_num
  have hω₀_ne : (3.08 + 1.97 * Complex.I : ℂ) - Real.pi ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hz₀_ne : ((3.08 + 1.97 * Complex.I : ℂ) - Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    have him : (((3.08 + 1.97 * Complex.I : ℂ) - Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2).im = 0 :=
      congrArg Complex.im h
    have him1 : ((3.08 + 1.97 * Complex.I : ℂ) - Real.pi).im = 1.97 := by simp
    have hre1 : ((3.08 + 1.97 * Complex.I : ℂ) - Real.pi).re = 3.08 - Real.pi := by simp
    simp only [Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him1, hre1,
      mul_zero] at him
    have hre_val : (((3.08 + 1.97 * Complex.I : ℂ) - Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2).re = 0 :=
      congrArg Complex.re h
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him1, hre1,
      mul_zero, sub_zero] at hre_val
    have hre0 : 3.08 - Real.pi = 0 := by linarith
    rw [hre0] at hre_val; nlinarith [Real.pi_pos]
  have hlam : ((((3.08 + 1.97 * Complex.I : ℂ) - Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2) ^
      (1 / 2 : ℂ)) ^ 2 = ((3.08 + 1.97 * Complex.I : ℂ) - Real.pi) ^ 2 / (1 : ℝ) ^ 2 -
        (Real.pi : ℂ) ^ 2 := by
    rw [sq, ← Complex.cpow_add _ _ hz₀_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      Complex.cpow_one]; simp
  refine ⟨?_, fun ϖ (hϖ : 0 < ϖ) ↦ cohnInteriorState_isMHDEquilibriumOn 1 1 1 (5 / 3) ϖ hϖ.ne',
    cohnExteriorState_isMHDEquilibriumOn _ _, mhdStabilityCoeffs_neg_m_of_B0z_zero (fun _ ↦ rfl) 1
      Real.pi _, cohnExteriorParamA_re_pos hI hρe hω_im, ⟨1, zero_lt_one, cohnExteriorZ_re_pos hI
      hρe hω_im zero_lt_one⟩, cohnInterior_isStabilityRiccatiYOn zero_lt_one zero_lt_one
      (by norm_num) (by simp) hω₀_ne hlam, (cohnInterior_regular_eventually _).exists,
    cohnExterior_isStabilityRiccatiYOn hI hρe hω_im,
    (cohnExterior_regular_eventually hI hρe hω_im).exists⟩
  rw [cohnPressureBalance_iff, Real.sq_sqrt (by norm_num)]; norm_num

end Papers.arxiv_2405_12549
