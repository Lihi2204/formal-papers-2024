module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11116.GibbsEuler

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Diffuse-Interface Functionals and Generalized Chemical Potential

This module formalizes Section 3.1 (`\label{ssec:chnsHS}`, lines 1136–1240) of
`arXiv:2402.11116v1` under standard Lean axioms (see
`Papers/arxiv_2402_11116/DiffuseInterfaceCoord.lean` for Section 3.2):

1. **Diffuse-interface functionals** (`\eqref{TE1}`–`\eqref{calf}`): `chnsTotalEnergyDensity`,
   `chnsHamiltonian`, `chnsTotalEntropyDensity`, `chnsEntropy`, `chnsFreeEnergy`, and
   `taylorCahnFreeEnergy`, together with specializations to the Guo–Lin (`a = 1`, `Γ = ‖·‖`) and
   Anderson–McFadden–Wheeler (`a = 0`, `λ_u = ε_E²`, `λ_s = -ε_S²`) models and the thermodynamic
   coefficient relation `chnsLamF` (`λ_f(T) = λ_u - T λ_s`) with `hasDerivAt_chnsLamF`.
2. **Anisotropy direction and generalized chemical potential** (`main.tex:1191`–`1237`):
   `chnsAnisotropyDir`, `chnsChemPot`, variational derivation `hasDerivAt_chnsFreeEnergy_conc`
   via `IsAnisotropyFunction.gradient_half_sq_eq`, isothermal `H^a - T₀ S^a` concentration
   variational derivatives, isotropic, Guo–Lin, Cahn–Hilliard, and Anderson–McFadden–Wheeler
   specializations, the bulk chain-rule identity `mul_deriv_internalEnergy_concTilde`, and
   counterexamples `not_chnsChemPot_eq_main_1217_div_term` and
   `not_chnsChemPot_eq_main_1217_anisotropic` refuting the divergence term on line 1217.

## Main declarations

- `Papers.arxiv_2402_11116.chnsTotalEnergyDensity`, `Papers.arxiv_2402_11116.chnsHamiltonian`,
  `Papers.arxiv_2402_11116.chnsTotalEntropyDensity`, `Papers.arxiv_2402_11116.chnsEntropy`,
  `Papers.arxiv_2402_11116.chnsFreeEnergy`, `Papers.arxiv_2402_11116.taylorCahnFreeEnergy`,
  `Papers.arxiv_2402_11116.chnsLamF`, `Papers.arxiv_2402_11116.hasDerivAt_chnsLamF`
- `Papers.arxiv_2402_11116.chnsAnisotropyDir`, `Papers.arxiv_2402_11116.chnsChemPot`,
  `Papers.arxiv_2402_11116.hasDerivAt_chnsFreeEnergy_conc`,
  `Papers.arxiv_2402_11116.hasDerivAt_chnsHamiltonian_sub_mul_chnsEntropy_conc`
- `Papers.arxiv_2402_11116.chnsChemPot_isotropic_eq`,
  `Papers.arxiv_2402_11116.chnsChemPot_guoLin_eq`,
  `Papers.arxiv_2402_11116.chnsChemPot_cahnHilliard_eq`,
  `Papers.arxiv_2402_11116.chnsChemPot_amw_eq`
- `Papers.arxiv_2402_11116.mul_deriv_internalEnergy_concTilde`,
  `Papers.arxiv_2402_11116.not_chnsChemPot_eq_main_1217_div_term`,
  `Papers.arxiv_2402_11116.not_chnsChemPot_eq_main_1217_anisotropic`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:chnsHS}`
  (lines 1136–1240): `\label{TE1}`, `\mu^a_\Gamma`,
  `\mu^a_{|\nabla c|}`, `\mu^1_{|\nabla c|}`, `\mu_{CH}`, `\mu^0_\Gamma`.

## Formalization Notes

- `main.tex:1217` writes `\mu^a_\Gamma = \rho \partial_{\tilde{c}} u - \nabla \cdot (\lambda_f
  \rho^a \Gamma \nabla c)`. While the bulk derivative satisfies `\rho \partial_{\tilde{c}} u = \mu`
  (`mul_deriv_internalEnergy_concTilde`), the capillary divergence term omits `1/\rho` and prints
  `\nabla c` instead of `\xi = \nabla \Gamma(\nabla c)`; these two discrepancies are refuted by
  `not_chnsChemPot_eq_main_1217_div_term` and `not_chnsChemPot_eq_main_1217_anisotropic`, while
  line 1219 gives the exact formula `chnsChemPot` proved in `hasDerivAt_chnsFreeEnergy_conc`.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### 1. Diffuse-Interface Energy, Entropy, and Free Energy Functionals -/

/-- Total diffuse-interface energy density `e^a_Total` (`\eqref{TE1}`). -/
def chnsTotalEnergyDensity (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψ : PhaseSpace) (x : Space3) : ℝ :=
  energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x) +
    (ψ.2.1 x ^ a / 2) * lam_u * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2

theorem chnsTotalEnergyDensity_def (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψ : PhaseSpace) (x : Space3) :
    chnsTotalEnergyDensity a lam_u Γ u ψ x =
      energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x) +
        (ψ.2.1 x ^ a / 2) * lam_u * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 := by
  rfl

@[simp, grind =]
theorem chnsTotalEnergyDensity_apply (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψ : PhaseSpace) (x : Space3) :
    chnsTotalEnergyDensity a lam_u Γ u ψ x =
      energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x) +
        (ψ.2.1 x ^ a / 2) * lam_u * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 := by
  rfl

/-- Diffuse-interface Hamiltonian functional `H^a` (`\eqref{TE1}`). -/
def chnsHamiltonian (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, chnsTotalEnergyDensity a lam_u Γ u ψ x

theorem chnsHamiltonian_def (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsHamiltonian a lam_u Γ u Ω ψ =
      ∫ x in Ω, chnsTotalEnergyDensity a lam_u Γ u ψ x := by
  rfl

/-- Total diffuse-interface entropy density `σ^a_Total` (`\eqref{CS2}`, `\eqref{sitotal}`). -/
def chnsTotalEntropyDensity (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace)
    (x : Space3) : ℝ :=
  ψ.2.2.2 x + (ψ.2.1 x ^ a / 2) * lam_s * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2

theorem chnsTotalEntropyDensity_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace)
    (x : Space3) :
    chnsTotalEntropyDensity a lam_s Γ ψ x =
      ψ.2.2.2 x + (ψ.2.1 x ^ a / 2) * lam_s * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 := by
  rfl

@[simp, grind =]
theorem chnsTotalEntropyDensity_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace)
    (x : Space3) :
    chnsTotalEntropyDensity a lam_s Γ ψ x =
      ψ.2.2.2 x + (ψ.2.1 x ^ a / 2) * lam_s * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 := by
  rfl

/-- Diffuse-interface entropy functional `S^a` (`\eqref{CS2}`). -/
def chnsEntropy (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, chnsTotalEntropyDensity a lam_s Γ ψ x

theorem chnsEntropy_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsEntropy a lam_s Γ Ω ψ = ∫ x in Ω, chnsTotalEntropyDensity a lam_s Γ ψ x := by
  rfl

/-- Diffuse-interface Helmholtz free-energy functional `𝔉^a` (`\eqref{calf}`). -/
def chnsFreeEnergy (a : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (Γ : Space3 → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, (ψ.2.1 x * f (ψ.2.1 x) (T x) (ψ.2.2.1 x / ψ.2.1 x) +
    (ψ.2.1 x ^ a / 2) * lamF (T x) * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2)

theorem chnsFreeEnergy_def (a : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (Γ : Space3 → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsFreeEnergy a f lamF T Γ Ω ψ =
      ∫ x in Ω, (ψ.2.1 x * f (ψ.2.1 x) (T x) (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * lamF (T x) * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) := by
  rfl

/-- Taylor–Cahn diffuse-interface free-energy functional `𝔉` (`main.tex:1141`). -/
def taylorCahnFreeEnergy (ε : ℝ) (Γ : Space3 → ℝ) (V : ℝ → ℝ) (Ω : Set Space3)
    (φ : Space3 → ℝ) : ℝ :=
  ∫ x in Ω, ((ε / 2) * Γ (∇ φ x) ^ 2 + (1 / ε) * V (φ x))

theorem taylorCahnFreeEnergy_def (ε : ℝ) (Γ : Space3 → ℝ) (V : ℝ → ℝ) (Ω : Set Space3)
    (φ : Space3 → ℝ) :
    taylorCahnFreeEnergy ε Γ V Ω φ =
      ∫ x in Ω, ((ε / 2) * Γ (∇ φ x) ^ 2 + (1 / ε) * V (φ x)) := by
  rfl

/-- Reduction of `chnsHamiltonian` to the isotropic Guo–Lin Hamiltonian (`a = 1`, `Γ = ‖·‖`). -/
theorem chnsHamiltonian_guoLin (lam_u : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3)
    (ψ : PhaseSpace) :
    chnsHamiltonian 1 lam_u (fun p ↦ ‖p‖) u Ω ψ =
      ∫ x in Ω, (energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x) +
        (ψ.2.1 x / 2) * lam_u * ‖∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x‖ ^ 2) := by
  simp [chnsHamiltonian_def]

/-- Reduction of `chnsEntropy` to the isotropic Guo–Lin entropy (`a = 1`, `Γ = ‖·‖`). -/
theorem chnsEntropy_guoLin (lam_s : ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsEntropy 1 lam_s (fun p ↦ ‖p‖) Ω ψ =
      ∫ x in Ω, (ψ.2.2.2 x +
        (ψ.2.1 x / 2) * lam_s * ‖∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x‖ ^ 2) := by
  simp [chnsEntropy_def]

/-- Reduction of `chnsHamiltonian` to the anisotropic Anderson–McFadden–Wheeler Hamiltonian
(`a = 0`, `λ_u = ε_E²`). -/
theorem chnsHamiltonian_amw (ε_E : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsHamiltonian 0 (ε_E ^ 2) Γ u Ω ψ =
      ∫ x in Ω, (energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x) +
        (ε_E ^ 2 / 2) * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) := by
  simp only [chnsHamiltonian_def, chnsTotalEnergyDensity_apply, Real.rpow_zero]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  ring

/-- Reduction of `chnsEntropy` to the anisotropic Anderson–McFadden–Wheeler entropy
(`a = 0`, `λ_s = -ε_S²`). -/
theorem chnsEntropy_amw (ε_S : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsEntropy 0 (-(ε_S ^ 2)) Γ Ω ψ =
      ∫ x in Ω, (ψ.2.2.2 x -
        (ε_S ^ 2 / 2) * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) := by
  simp only [chnsEntropy_def, chnsTotalEntropyDensity_apply, Real.rpow_zero]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  ring

/-- Thermodynamic capillary coefficient `λ_f(T) = λ_u - T λ_s` (`main.tex:1183`). -/
def chnsLamF (lam_u lam_s T : ℝ) : ℝ :=
  lam_u - T * lam_s

theorem chnsLamF_def (lam_u lam_s T : ℝ) :
    chnsLamF lam_u lam_s T = lam_u - T * lam_s := by
  rfl

@[simp, grind =]
theorem chnsLamF_apply (lam_u lam_s T : ℝ) :
    chnsLamF lam_u lam_s T = lam_u - T * lam_s := by
  rfl

/-- Temperature derivative of `chnsLamF lam_u lam_s` (`main.tex:1183`–`1184`). -/
theorem hasDerivAt_chnsLamF (lam_u lam_s T : ℝ) :
    HasDerivAt (chnsLamF lam_u lam_s) (-lam_s) T := by
  have hfn : chnsLamF lam_u lam_s = fun T' : ℝ ↦ lam_u - T' * lam_s := by
    ext T'; rw [chnsLamF_apply]
  rw [hfn]
  simpa using ((hasDerivAt_id T).mul_const lam_s).const_sub lam_u

/-- `deriv (chnsLamF lam_u lam_s) T = -lam_s` (`main.tex:1183`–`1184`). -/
theorem deriv_chnsLamF (lam_u lam_s T : ℝ) :
    deriv (chnsLamF lam_u lam_s) T = -lam_s :=
  (hasDerivAt_chnsLamF lam_u lam_s T).deriv

/-- Reduction of `H^a - T₀ S^a` at uniform temperature `T₀` to kinetic energy plus
`chnsFreeEnergy` when `f = u - T s`. -/
theorem chnsHamiltonian_sub_mul_chnsEntropy_eq {a lam_u lam_s T₀ : ℝ} {Γ : Space3 → ℝ}
    {u f : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hρ : ∀ x ∈ Ω, ψ.2.1 x ≠ 0)
    (hf : ∀ x ∈ Ω, f (ψ.2.1 x) T₀ (ψ.2.2.1 x / ψ.2.1 x) =
      u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        T₀ * (ψ.2.2.2 x / ψ.2.1 x))
    (hH_int : IntegrableOn (chnsTotalEnergyDensity a lam_u Γ u ψ) Ω volume)
    (hS_int : IntegrableOn (chnsTotalEntropyDensity a lam_s Γ ψ) Ω volume)
    (hkin_int : IntegrableOn (fun x ↦ ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x)) Ω volume)
    (hF_int : IntegrableOn (fun x ↦
      ψ.2.1 x * f (ψ.2.1 x) T₀ (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * chnsLamF lam_u lam_s T₀ *
          Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) Ω volume) :
    chnsHamiltonian a lam_u Γ u Ω ψ - T₀ * chnsEntropy a lam_s Γ Ω ψ =
      (∫ x in Ω, ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x)) +
        chnsFreeEnergy a f (chnsLamF lam_u lam_s) (fun _ ↦ T₀) Γ Ω ψ := by
  rw [chnsHamiltonian_def, chnsEntropy_def, chnsFreeEnergy_def,
    ← integral_const_mul, ← integral_sub hH_int (hS_int.const_mul T₀),
    ← integral_add hkin_int hF_int]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  rw [chnsTotalEnergyDensity_apply, chnsTotalEntropyDensity_apply, energyDensity_def, hf x hx,
    chnsLamF_apply]
  have hρx : ψ.2.1 x ≠ 0 := hρ x hx
  field_simp [hρx]
  ring

/-- At zero momentum (`m = 0`) and uniform temperature `T₀`, `H^a - T₀ S^a = 𝔉^a`. -/
theorem chnsHamiltonian_sub_mul_chnsEntropy_eq_freeEnergy {a lam_u lam_s T₀ : ℝ}
    {Γ : Space3 → ℝ} {u f : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hm : ∀ x ∈ Ω, ψ.1 x = 0) (hρ : ∀ x ∈ Ω, ψ.2.1 x ≠ 0)
    (hf : ∀ x ∈ Ω, f (ψ.2.1 x) T₀ (ψ.2.2.1 x / ψ.2.1 x) =
      u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        T₀ * (ψ.2.2.2 x / ψ.2.1 x))
    (hH_int : IntegrableOn (chnsTotalEnergyDensity a lam_u Γ u ψ) Ω volume)
    (hS_int : IntegrableOn (chnsTotalEntropyDensity a lam_s Γ ψ) Ω volume)
    (hF_int : IntegrableOn (fun x ↦
      ψ.2.1 x * f (ψ.2.1 x) T₀ (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * chnsLamF lam_u lam_s T₀ *
          Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) Ω volume) :
    chnsHamiltonian a lam_u Γ u Ω ψ - T₀ * chnsEntropy a lam_s Γ Ω ψ =
      chnsFreeEnergy a f (chnsLamF lam_u lam_s) (fun _ ↦ T₀) Γ Ω ψ := by
  have hkin_zero : ∫ x in Ω, ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x) = 0 := by
    have h0 : ∫ x in Ω, ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x) = ∫ _ in Ω, (0 : ℝ) :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by simp [hm x hx]
    rw [h0, integral_zero]
  have hkin_int : IntegrableOn (fun x ↦ ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x)) Ω volume :=
    integrableOn_zero.congr_fun (fun x hx ↦ by simp [hm x hx]) hΩ.measurableSet
  rw [chnsHamiltonian_sub_mul_chnsEntropy_eq hΩ hρ hf hH_int hS_int hkin_int hF_int,
    hkin_zero, zero_add]

/-- Reduction of `chnsFreeEnergy` at `a = 0`, `ρ = 1`, `λ_f = ε` to `taylorCahnFreeEnergy`. -/
theorem chnsFreeEnergy_eq_taylorCahnFreeEnergy (ε T₀ : ℝ) (Γ : Space3 → ℝ) (V : ℝ → ℝ)
    (Ω : Set Space3) (φ : Space3 → ℝ) :
    chnsFreeEnergy 0 (fun _ _ c ↦ (1 / ε) * V c) (fun _ ↦ ε) (fun _ ↦ T₀) Γ Ω
        (0, fun _ ↦ 1, φ, 0) =
      taylorCahnFreeEnergy ε Γ V Ω φ := by
  rw [chnsFreeEnergy_def, taylorCahnFreeEnergy_def]
  refine congr_arg (fun g : Space3 → ℝ ↦ ∫ x in Ω, g x) (funext fun x ↦ ?_)
  simp only [div_one, Real.rpow_zero, one_mul]
  ring

/-! ### 2. Anisotropy Direction and Generalized Chemical Potential -/

/-- Anisotropy gradient direction `ξ(∇c) = ∇Γ(∇c)` (`main.tex:1198`–`1210`). -/
def chnsAnisotropyDir (Γ : Space3 → ℝ) (c : Space3 → ℝ) (x : Space3) : Space3 :=
  ∇ Γ (∇ c x)

theorem chnsAnisotropyDir_def (Γ : Space3 → ℝ) (c : Space3 → ℝ) (x : Space3) :
    chnsAnisotropyDir Γ c x = ∇ Γ (∇ c x) := by
  rfl

@[simp, grind =]
theorem chnsAnisotropyDir_apply (Γ : Space3 → ℝ) (c : Space3 → ℝ) (x : Space3) :
    chnsAnisotropyDir Γ c x = ∇ Γ (∇ c x) := by
  rfl

/-- Global gradient identity `∇((1/2) Γ²)(∇c) = Γ(∇c) • chnsAnisotropyDir Γ c`. -/
theorem gradient_half_anisotropy_sq_at_grad {Γ : Space3 → ℝ} (hΓ : IsAnisotropyFunction Γ)
    (c : Space3 → ℝ) (x : Space3) :
    ∇ (fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2) (∇ c x) = Γ (∇ c x) • chnsAnisotropyDir Γ c x := by
  rw [chnsAnisotropyDir_apply, hΓ.gradient_half_sq_eq]

/-- Isotropic specialization `ξ(∇c) = ∇c / ‖∇c‖` wherever `∇c(x) ≠ 0` (`main.tex:1210`). -/
theorem chnsAnisotropyDir_norm {c : Space3 → ℝ} {x : Space3} (hc : ∇ c x ≠ 0) :
    chnsAnisotropyDir (fun p ↦ ‖p‖) c x = ‖∇ c x‖⁻¹ • ∇ c x := by
  rw [chnsAnisotropyDir_apply, gradient_norm_of_ne_zero hc]

/-- Global isotropic cancellation `‖∇c(x)‖ • ξ(∇c(x)) = ∇c(x)` for all `x` (including
`∇c(x) = 0`). -/
theorem norm_smul_chnsAnisotropyDir_norm (c : Space3 → ℝ) (x : Space3) :
    ‖∇ c x‖ • chnsAnisotropyDir (fun p ↦ ‖p‖) c x = ∇ c x := by
  by_cases hc : ∇ c x = 0
  · simp [hc]
  · rw [chnsAnisotropyDir_norm hc, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_smul]

/-- Generalized diffuse-interface chemical potential `μ^a_Γ = μ - (1/ρ) ∇ · (λ_f ρ^a Γ ξ)`
(`main.tex:1219`). -/
def chnsChemPot (a : ℝ) (Γ : Space3 → ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) : ℝ :=
  chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
    (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
      (ψ.2.1 y ^ a * lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
        ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x

theorem chnsChemPot_def (a : ℝ) (Γ : Space3 → ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    chnsChemPot a Γ lamF T u ψ x =
      chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
          (ψ.2.1 y ^ a * lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x := by
  rfl

@[simp, grind =]
theorem chnsChemPot_apply (a : ℝ) (Γ : Space3 → ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    chnsChemPot a Γ lamF T u ψ x =
      chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
          (ψ.2.1 y ^ a * lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x := by
  rfl

/-- Legendre-transform concentration derivative: when `f(ρ, T, c) = u(ρ, s₀(c), c) - T s₀(c)`
satisfies the equilibrium relation `∂u/∂s(ρ, s₀(c), c) = T`, `∂_c f = μ` (`main.tex:1179`). -/
theorem deriv_helmholtz_conc_eq_chemPotFromU {u : ℝ → ℝ → ℝ → ℝ} {ρ T c : ℝ}
    {s₀ : ℝ → ℝ} (hρ : ρ ≠ 0) (hs₀ : DifferentiableAt ℝ s₀ c)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s₀ c, c))
    (hT : tempFromU u ρ (s₀ c) c = T) :
    deriv (fun c' ↦ u ρ (s₀ c') c' - T * s₀ c') c = chemPotFromU u ρ (s₀ c) c := by
  have hcurve : HasDerivAt (fun c' : ℝ ↦ (ρ, s₀ c', c')) (0, deriv s₀ c, 1) c :=
    (hasDerivAt_const c ρ).prodMk (hs₀.hasDerivAt.prodMk (hasDerivAt_id c))
  have hcomp := (hu.hasFDerivAt.comp_hasDerivAt c hcurve).sub (hs₀.hasDerivAt.const_mul T)
  rw [fderiv_internalEnergy_apply hρ hu] at hcomp
  refine hcomp.congr_deriv ?_ |>.deriv
  simp only [hT]
  ring

private lemma contDiff_of_contDiffOn_of_compact_subset {n : ℕ∞ω} {Ω K : Set Space3}
    (hΩ : IsOpen Ω) (hK_closed : IsClosed K) (hK_sub : K ⊆ Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space3 → E}
    (hf_cd : ContDiffOn ℝ n f Ω) (hf_zero : ∀ x ∉ K, f x = 0) :
    ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ K
  · exact hf_cd.contDiffAt (hΩ.mem_nhds (hK_sub hx))
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with y hy using hf_zero y hy

private lemma integrableOn_of_continuousOn_compact_subset {Ω K : Set Space3} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hK_closed : IsClosed K) (hK_sub : K ⊆ Ω) {g : Space3 → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_zero : ∀ x ∉ K, g x = 0) :
    IntegrableOn g Ω volume := by
  have hc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · exact (hg_cont x (hK_sub hx)).continuousAt (hΩ.mem_nhds (hK_sub hx))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with y hy using (hg_zero y hy).symm
  have hcs : HasCompactSupport g :=
    hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal (fun x hx ↦ by
      by_contra hxK; exact hx (hg_zero x hxK)) hK_closed)
  exact (hc.integrable_of_hasCompactSupport hcs).integrableOn

private lemma contDiffOn_gradient_of_contDiffOn_two {Ω : Set Space3} (hΩ : IsOpen Ω)
    {f : Space3 → ℝ} (hf : ContDiffOn ℝ 2 f Ω) :
    ContDiffOn ℝ 1 (∇ f) Ω := by
  let dualInv : (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 :=
    (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : ∀ x ∈ Ω, ∇ f x = dualInv (fderiv ℝ f x) := fun x _ ↦ by
    apply ext_inner_right ℝ; intro v; rw [inner_gradient_left]
    change _ = ⟪(InnerProductSpace.toDual ℝ Space3).symm (fderiv ℝ f x), v⟫
    rw [InnerProductSpace.toDual_symm_apply]
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen hΩ (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  exact (dualInv.contDiff.comp_contDiffOn hfd).congr heq

private lemma divVec_smul_const {f : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (v : Space3) :
    TauCeti.PDE.divVec (fun y ↦ f y • v) x = ⟪∇ f x, v⟫ := by
  have h0 : TauCeti.PDE.divVec (fun _ : Space3 ↦ v) x = 0 := by
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
  rw [TauCeti.PDE.divVec_smul_fun hf (differentiableAt_const v), h0, mul_zero, add_zero]

private lemma hasDerivAt_half_anisotropy_sq {Γ : Space3 → ℝ}
    (hΓ : IsAnisotropyFunction Γ) (p v : Space3) (ε : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Γ (p + t • v) ^ 2)
      ⟪Γ (p + ε • v) • ∇ Γ (p + ε • v), v⟫ ε := by
  let Φhalf : Space3 → ℝ := fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2
  have hΓ_sq : ContDiff ℝ 2 (fun q ↦ Γ q ^ 2) := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hΦ_diff : DifferentiableAt ℝ Φhalf (p + ε • v) :=
    ((contDiff_const.mul hΓ_sq).differentiable (by norm_num)) (p + ε • v)
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v ε := by
    simpa using ((hasDerivAt_id ε).smul_const v).const_add p
  refine (hΦ_diff.hasFDerivAt.comp_hasDerivAt ε hline).congr_deriv ?_
  rw [← inner_gradient_left, hΓ.gradient_half_sq_eq]

private lemma chnsConc_core {a : ℝ} {lamW Γ : Space3 → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    {S₂ Φ_base : Space3 → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x) (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω) (hS₂ : ContinuousOn S₂ Ω) (hlam : ContDiffOn ℝ 1 lamW Ω)
    (hΦ_base : ContinuousOn Φ_base Ω)
    (hg_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (hint0 : IntegrableOn (fun x ↦
      Φ_base x + ψ.2.1 x * g (ψ.2.1 x) (S₂ x) (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * lamW x * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2)
      Ω volume)
    {dcTilde : Space3 → ℝ} (hδ_cd : ContDiff ℝ (⊤ : ℕ∞) dcTilde)
    (hδ_k : HasCompactSupport dcTilde) (hδ_s : tsupport dcTilde ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω,
        (Φ_base x + ψ.2.1 x * g (ψ.2.1 x) (S₂ x) ((ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x) +
          (ψ.2.1 x ^ a / 2) * lamW x *
            Γ (∇ (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) x) ^ 2))
      (∫ x in Ω,
        (deriv (fun c' ↦ g (ψ.2.1 x) (S₂ x) c') (ψ.2.2.1 x / ψ.2.1 x) -
          (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
            (ψ.2.1 y ^ a * lamW y * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
              ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x) * dcTilde x) 0 := by
  let K : Set Space3 := tsupport dcTilde
  have hK : IsCompact K := hδ_k.isCompact
  have hK_closed : IsClosed K := isClosed_tsupport dcTilde
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  let c₀ : Space3 → ℝ := fun y ↦ ψ.2.2.1 y / ψ.2.1 y
  let η : Space3 → ℝ := fun y ↦ dcTilde y / ψ.2.1 y
  let gradH : Space3 → Space3 := fun q ↦ ∇ (fun p ↦ (1 / 2 : ℝ) * Γ p ^ 2) q
  let F_orig : Space3 → Space3 := fun y ↦ (ψ.2.1 y ^ a * lamW y * Γ (∇ c₀ y)) • ∇ Γ (∇ c₀ y)
  let dg : ℝ × ℝ × ℝ → ℝ :=
    fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) q (0, 0, 1)
  have hc₀_cd : ContDiffOn ℝ 2 c₀ Ω := hc_cd.div hρ_cd hρne
  have hη_cd : ContDiffOn ℝ 2 η Ω := ((hδ_cd.of_le (by simp)).contDiffOn).div hρ_cd hρne
  have hgradc0_cd : ContDiffOn ℝ 1 (∇ c₀) Ω := contDiffOn_gradient_of_contDiffOn_two hΩ hc₀_cd
  have hgradEta_cd : ContDiffOn ℝ 1 (∇ η) Ω := contDiffOn_gradient_of_contDiffOn_two hΩ hη_cd
  have hc₀_diff : ∀ x ∈ Ω, DifferentiableAt ℝ c₀ x := fun x hx ↦
    (hc₀_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hη_diff : ∀ x ∈ Ω, DifferentiableAt ℝ η x := fun x hx ↦
    (hη_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hgrad_lin : ∀ t : ℝ, ∀ x ∈ Ω,
      ∇ (fun y ↦ (ψ.2.2.1 y + t * dcTilde y) / ψ.2.1 y) x = ∇ c₀ x + t • ∇ η x := fun t x hx ↦ by
    have hev : (fun y ↦ (ψ.2.2.1 y + t * dcTilde y) / ψ.2.1 y) =ᶠ[𝓝 x] (c₀ + t • η) := by
      filter_upwards [hΩ.mem_nhds hx] with y _
      simp only [c₀, η, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [gradient_congr_eventuallyEq hev,
      gradient_add_of_diff (hc₀_diff x hx) ((hη_diff x hx).const_smul t), gradient_const_smul]
  have hρa_cd : ContDiffOn ℝ 1 (fun y ↦ ψ.2.1 y ^ a) Ω :=
    (hρ_cd.of_le (by norm_num)).rpow_const_of_ne hρne
  have hΓ_sq : ContDiff ℝ 2 (fun q ↦ Γ q ^ 2) := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hgradH_cd : ContDiff ℝ 1 gradH := by
    rw [← contDiffOn_univ]
    exact contDiffOn_gradient_of_contDiffOn_two isOpen_univ (contDiff_const.mul hΓ_sq).contDiffOn
  have hdg_cont : ContinuousOn dg {q | 0 < q.1} :=
    (hg_cd.continuousOn_fderiv_of_isOpen isOpen_posFst le_rfl).clm_apply continuousOn_const
  have hdg_eq : ∀ q ∈ {q : ℝ × ℝ × ℝ | 0 < q.1}, deriv (fun c' ↦ g q.1 q.2.1 c') q.2.2 = dg q :=
    fun q hq ↦ by
      have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) q :=
        (hg_cd.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt one_ne_zero
      have hcurve : HasDerivAt (fun c' : ℝ ↦ (q.1, q.2.1, c')) (0, 0, 1) q.2.2 :=
        (hasDerivAt_const q.2.2 q.1).prodMk
          ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id _))
      exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2.2 hcurve).deriv
  let Φbulk : ℝ → Space3 → ℝ := fun ε x ↦
    Φ_base x + ψ.2.1 x * g (ψ.2.1 x) (S₂ x) ((ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x)
  let Φbulk' : ℝ → Space3 → ℝ := fun ε x ↦
    dcTilde x * dg (ψ.2.1 x, S₂ x, (ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x)
  let Φcap : ℝ → Space3 → ℝ := fun ε x ↦
    (ψ.2.1 x ^ a / 2) * lamW x * Γ (∇ (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) x) ^ 2
  let Φcap' : ℝ → Space3 → ℝ := fun ε x ↦
    (ψ.2.1 x ^ a * lamW x) * ⟪gradH (∇ c₀ x + ε • ∇ η x), ∇ η x⟫
  let Φ : ℝ → Space3 → ℝ := fun ε x ↦ Φbulk ε x + Φcap ε x
  let Φ' : ℝ → Space3 → ℝ := fun ε x ↦ Φbulk' ε x + Φcap' ε x
  have hbulk_cont : ∀ ε : ℝ, ContinuousOn (Φbulk ε) Ω := fun ε ↦ by
    have hq : ContinuousOn (fun x ↦
        (ψ.2.1 x, S₂ x, (ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x)) Ω :=
      hρ_cd.continuousOn.prodMk
        (hS₂.prodMk ((hc_cd.continuousOn.add (hδ_cd.continuous.continuousOn.const_mul ε)).div
          hρ_cd.continuousOn hρne))
    exact hΦ_base.add (hρ_cd.continuousOn.mul (hg_cd.continuousOn.comp hq fun x hx ↦ hρ x hx))
  have hcap_cont : ∀ ε : ℝ, ContinuousOn (Φcap ε) Ω := fun ε ↦ by
    have hcoeff : ContinuousOn (fun x ↦ (ψ.2.1 x ^ a / 2) * lamW x) Ω :=
      (hρa_cd.continuousOn.div_const 2).mul hlam.continuousOn
    have hγ : ContinuousOn (fun x ↦ Γ (∇ c₀ x + ε • ∇ η x) ^ 2) Ω :=
      hΓ_sq.continuous.comp_continuousOn
        (hgradc0_cd.continuousOn.add (hgradEta_cd.continuousOn.const_smul ε))
    exact (hcoeff.mul hγ).congr fun x hx ↦ by simp [Φcap, hgrad_lin ε x hx]
  have hbulk_cont' : ContinuousOn (fun p : ℝ × Space3 ↦ Φbulk' p.1 p.2)
      (Metric.closedBall 0 (1 / 2) ×ˢ K) := by
    let S : Set (ℝ × Space3) := Metric.closedBall 0 (1 / 2) ×ˢ K
    have hsnd : Set.MapsTo Prod.snd S Ω := fun _ hp ↦ hδ_s hp.2
    have hρS : ContinuousOn (fun p : ℝ × Space3 ↦ ψ.2.1 p.2) S :=
      hρ_cd.continuousOn.comp continuousOn_snd hsnd
    have hSS : ContinuousOn (fun p : ℝ × Space3 ↦ S₂ p.2) S := hS₂.comp continuousOn_snd hsnd
    have hcS : ContinuousOn (fun p : ℝ × Space3 ↦ ψ.2.2.1 p.2) S :=
      hc_cd.continuousOn.comp continuousOn_snd hsnd
    have hδS : ContinuousOn (fun p : ℝ × Space3 ↦ dcTilde p.2) S :=
      (hδ_cd.continuous.comp continuous_snd).continuousOn
    have hqS : ContinuousOn (fun p : ℝ × Space3 ↦
        (ψ.2.1 p.2, S₂ p.2, (ψ.2.2.1 p.2 + p.1 * dcTilde p.2) / ψ.2.1 p.2)) S :=
      hρS.prodMk (hSS.prodMk ((hcS.add (continuousOn_fst.mul hδS)).div hρS
        fun p hp ↦ hρne p.2 (hδ_s hp.2)))
    exact hδS.mul (hdg_cont.comp hqS fun p hp ↦ hρ p.2 (hδ_s hp.2))
  have hcap_cont' : ContinuousOn (fun p : ℝ × Space3 ↦ Φcap' p.1 p.2)
      (Metric.closedBall 0 (1 / 2) ×ˢ K) := by
    let S : Set (ℝ × Space3) := Metric.closedBall 0 (1 / 2) ×ˢ K
    have hsnd : Set.MapsTo Prod.snd S Ω := fun _ hp ↦ hδ_s hp.2
    have hcoeff : ContinuousOn (fun p : ℝ × Space3 ↦ ψ.2.1 p.2 ^ a * lamW p.2) S :=
      (hρa_cd.continuousOn.mul hlam.continuousOn).comp continuousOn_snd hsnd
    have hg0 : ContinuousOn (fun p : ℝ × Space3 ↦ ∇ c₀ p.2) S :=
      hgradc0_cd.continuousOn.comp continuousOn_snd hsnd
    have hg1 : ContinuousOn (fun p : ℝ × Space3 ↦ ∇ η p.2) S :=
      hgradEta_cd.continuousOn.comp continuousOn_snd hsnd
    exact hcoeff.mul
      ((hgradH_cd.continuous.comp_continuousOn (hg0.add (continuousOn_fst.smul hg1))).inner hg1)
  have hbulk_deriv : ∀ x ∈ Ω, ∀ ε : ℝ, HasDerivAt (fun t ↦ Φbulk t x) (Φbulk' ε x) ε := by
    intro x hx ε
    let cε := (ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) (ψ.2.1 x, S₂ x, cε) :=
      (hg_cd.contDiffAt (isOpen_posFst.mem_nhds (hρ x hx))).differentiableAt one_ne_zero
    have harg : HasDerivAt (fun t : ℝ ↦ (ψ.2.2.1 x + t * dcTilde x) / ψ.2.1 x)
        (dcTilde x / ψ.2.1 x) ε := by
      have hlin := ((hasDerivAt_id ε).mul_const (dcTilde x)).const_add (ψ.2.2.1 x)
      simpa [div_eq_mul_inv] using hlin.div_const (ψ.2.1 x)
    have hcurve : HasDerivAt (fun t : ℝ ↦ (ψ.2.1 x, S₂ x, (ψ.2.2.1 x + t * dcTilde x) / ψ.2.1 x))
        (0, 0, dcTilde x / ψ.2.1 x) ε :=
      (hasDerivAt_const ε (ψ.2.1 x)).prodMk ((hasDerivAt_const ε (S₂ x)).prodMk harg)
    have hcomp := ((hdiff.hasFDerivAt.comp_hasDerivAt ε hcurve).const_mul (ψ.2.1 x)).const_add
      (Φ_base x)
    refine hcomp.congr_deriv ?_
    have hsm : ((0 : ℝ), (0 : ℝ), dcTilde x / ψ.2.1 x) =
        (dcTilde x / ψ.2.1 x) • ((0 : ℝ), (0 : ℝ), 1) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
    dsimp only [Φbulk', dg, cε]
    field_simp [hρne x hx]
  have hcap_deriv : ∀ x ∈ Ω, ∀ ε : ℝ, HasDerivAt (fun t ↦ Φcap t x) (Φcap' ε x) ε := by
    intro x hx ε
    have hline : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Γ (∇ c₀ x + t • ∇ η x) ^ 2)
        ⟪gradH (∇ c₀ x + ε • ∇ η x), ∇ η x⟫ ε := by
      simpa only [gradH, hΓ.gradient_half_sq_eq] using
        hasDerivAt_half_anisotropy_sq hΓ (∇ c₀ x) (∇ η x) ε
    have hmul := hline.const_mul (ψ.2.1 x ^ a * lamW x)
    have hev : (fun t ↦ (ψ.2.1 x ^ a * lamW x) * ((1 / 2 : ℝ) * Γ (∇ c₀ x + t • ∇ η x) ^ 2)) =
        fun t ↦ Φcap t x := by
      ext t; simp only [Φcap, hgrad_lin t x hx]; ring
    rw [hev] at hmul
    exact hmul
  have hcap_supp : ∀ ε : ℝ, ∀ x ∈ Ω \ K, Φcap ε x = Φcap 0 x := fun ε x hx ↦ by
    have hδ0 : dcTilde =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx.2] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hev : (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) =ᶠ[𝓝 x] c₀ := by
      filter_upwards [hδ0] with y hy; simp [c₀, hy]
    have hev0 : (fun y ↦ (ψ.2.2.1 y + (0 : ℝ) * dcTilde y) / ψ.2.1 y) =ᶠ[𝓝 x] c₀ := by
      filter_upwards [hδ0] with y hy; simp [c₀, hy]
    simp only [Φcap, gradient_congr_eventuallyEq hev, gradient_congr_eventuallyEq hev0]
  have hcap_supp' : ∀ x ∈ Ω \ K, Φcap' 0 x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx.2] with y hy
      simp [η, image_eq_zero_of_notMem_tsupport hy]
    have hg0 : ∇ η x = 0 := by
      rw [gradient_congr_eventuallyEq hev]
      apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp
    dsimp only [Φcap']
    rw [hg0, inner_zero_right, mul_zero]
  have hint0_phi : IntegrableOn (Φ 0) Ω volume :=
    hint0.congr_fun (fun x _ ↦ by simp [Φ, Φbulk, Φcap]) hΩ.measurableSet
  have hda := hasDerivAt_integral_sub_of_compact_support hΩ hK hK_closed hδ_s hint0_phi
    (fun ε x hx ↦ by
      have hδ0 : dcTilde x = 0 := image_eq_zero_of_notMem_tsupport hx.2
      simp only [Φ, Φbulk, hδ0, mul_zero, add_zero, hcap_supp ε x hx])
    (fun x hx ↦ by
      have hδ0 : dcTilde x = 0 := image_eq_zero_of_notMem_tsupport hx.2
      simp only [Φbulk', hδ0, zero_mul, zero_add, hcap_supp' x hx])
    one_pos (fun ε _ ↦ (hbulk_cont ε).add (hcap_cont ε)) (hbulk_cont'.add hcap_cont')
    (fun x hx ε _ ↦ (hbulk_deriv x (hδ_s hx) ε).add (hcap_deriv x (hδ_s hx) ε))
  have hF_eq : F_orig = fun y ↦ (ψ.2.1 y ^ a * lamW y) • gradH (∇ c₀ y) := by
    ext y; simp only [F_orig, gradH, hΓ.gradient_half_sq_eq, smul_smul]
  have hF_cd : ContDiffOn ℝ 1 F_orig Ω := by
    rw [hF_eq]
    exact (hρa_cd.mul hlam).smul (hgradH_cd.contDiffOn.comp hgradc0_cd fun _ _ ↦ Set.mem_univ _)
  let G : Space3 → Space3 := fun y ↦ η y • F_orig y
  have hG_zero : ∀ x ∉ K, G x = 0 := fun x hx ↦ by
    simp [G, η, image_eq_zero_of_notMem_tsupport hx]
  have hG_cd : ContDiff ℝ 1 G :=
    contDiff_of_contDiffOn_of_compact_subset hΩ hK_closed hδ_s
      ((hη_cd.of_le (by norm_num)).smul hF_cd) hG_zero
  have hG_cs : HasCompactSupport G :=
    hK.of_isClosed_subset (isClosed_tsupport G)
      (closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (hG_zero x hxK)) hK_closed)
  have hdivG_cs : HasCompactSupport (TauCeti.PDE.divVec G) :=
    hG_cs.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
      by_contra hnx
      have hev : G =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport G).isOpen_compl.mem_nhds hnx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : TauCeti.PDE.divVec (0 : Space3 → Space3) x = 0 := by
        rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
      exact hx (by rw [divVec_congr_eventuallyEq3 hev, h0])) (isClosed_tsupport G))
  have hdivG_int : IntegrableOn (TauCeti.PDE.divVec G) Ω volume :=
    ((TauCeti.PDE.continuous_divVec hG_cd).integrable_of_hasCompactSupport hdivG_cs).integrableOn
  have hdivG_zero : ∫ x in Ω, TauCeti.PDE.divVec G x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_]
    · exact TauCeti.PDE.integral_divVec_eq_zero hG_cd hG_cs
    · have hev : G =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds fun h ↦ hxΩ (hδ_s h)] with y hy
        exact hG_zero y hy
      have h0 : TauCeti.PDE.divVec (0 : Space3 → Space3) x = 0 := by
        rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
      rw [divVec_congr_eventuallyEq3 hev, h0]
  have hmul_cont : ContinuousOn
      (fun x ↦ (-(1 / ψ.2.1 x) * TauCeti.PDE.divVec F_orig x) * dcTilde x) Ω :=
    (((continuousOn_const.div hρ_cd.continuousOn hρne).neg).mul
      (continuousOn_divVec_of_contDiffOn hΩ hF_cd)).mul hδ_cd.continuous.continuousOn
  have hmul_int : IntegrableOn
      (fun x ↦ (-(1 / ψ.2.1 x) * TauCeti.PDE.divVec F_orig x) * dcTilde x) Ω volume :=
    integrableOn_of_continuousOn_compact_subset hΩ hK hK_closed hδ_s hmul_cont fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hbulk'_int : IntegrableOn (fun x ↦ Φbulk' 0 x) Ω volume :=
    integrableOn_of_continuousOn_compact_subset hΩ hK hK_closed hδ_s (by
      have hq : ContinuousOn (fun x ↦ (ψ.2.1 x, S₂ x, ψ.2.2.1 x / ψ.2.1 x)) Ω :=
        hρ_cd.continuousOn.prodMk (hS₂.prodMk (hc_cd.continuousOn.div hρ_cd.continuousOn hρne))
      exact (hδ_cd.continuous.continuousOn.mul (hdg_cont.comp hq fun x hx ↦ hρ x hx)).congr
        fun _ _ ↦ by simp [Φbulk'])
      (fun x hx ↦ by simp [Φbulk', image_eq_zero_of_notMem_tsupport hx])
  have hcap'_cont0 : ContinuousOn (fun x ↦ Φcap' 0 x) Ω :=
    ((hρa_cd.continuousOn.mul hlam.continuousOn).mul
      ((hgradH_cd.continuous.comp_continuousOn hgradc0_cd.continuousOn).inner
        hgradEta_cd.continuousOn)).congr fun x _ ↦ by simp [Φcap']
  have hcap'_int : IntegrableOn (fun x ↦ Φcap' 0 x) Ω volume :=
    integrableOn_of_continuousOn_compact_subset hΩ hK hK_closed hδ_s hcap'_cont0 fun x hx ↦ by
      have hev : η =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with y hy
        simp [η, image_eq_zero_of_notMem_tsupport hy]
      have hg0 : ∇ η x = 0 := by
        rw [gradient_congr_eventuallyEq hev]
        apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp
      dsimp only [Φcap']
      rw [hg0, inner_zero_right, mul_zero]
  have hcap_int_eq : ∫ x in Ω, Φcap' 0 x =
      ∫ x in Ω, (-(1 / ψ.2.1 x) * TauCeti.PDE.divVec F_orig x) * dcTilde x := by
    have hpw : ∀ x ∈ Ω, Φcap' 0 x =
        TauCeti.PDE.divVec G x + (-(1 / ψ.2.1 x) * TauCeti.PDE.divVec F_orig x) * dcTilde x := by
      intro x hx
      have hF_diff : DifferentiableAt ℝ F_orig x :=
        (hF_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
      have hdiv := TauCeti.PDE.divVec_smul_fun (hη_diff x hx) hF_diff
      change TauCeti.PDE.divVec G x =
        ⟪∇ η x, F_orig x⟫ + η x * TauCeti.PDE.divVec F_orig x at hdiv
      have hΦ_eq : Φcap' 0 x = ⟪∇ η x, F_orig x⟫ := by
        have hF_x : F_orig x = (ψ.2.1 x ^ a * lamW x) • gradH (∇ c₀ x) := by rw [hF_eq]
        rw [hF_x, real_inner_comm, real_inner_smul_left]; simp [Φcap']
      rw [hΦ_eq, hdiv]; simp only [η]; ring
    rw [setIntegral_congr_fun hΩ.measurableSet hpw, integral_add hdivG_int hmul_int,
      hdivG_zero, zero_add]
  have hdg_int : IntegrableOn (fun x ↦
      deriv (fun c' ↦ g (ψ.2.1 x) (S₂ x) c') (ψ.2.2.1 x / ψ.2.1 x) * dcTilde x) Ω volume :=
    hbulk'_int.congr_fun (fun x hx ↦ by
      dsimp only [Φbulk']
      rw [zero_mul, add_zero, ← hdg_eq (ψ.2.1 x, S₂ x, ψ.2.2.1 x / ψ.2.1 x) (hρ x hx), mul_comm])
      hΩ.measurableSet
  have hbulk_eq : ∫ x in Ω, Φbulk' 0 x = ∫ x in Ω,
      deriv (fun c' ↦ g (ψ.2.1 x) (S₂ x) c') (ψ.2.2.1 x / ψ.2.1 x) * dcTilde x :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
      dsimp only [Φbulk']
      rw [zero_mul, add_zero, ← hdg_eq (ψ.2.1 x, S₂ x, ψ.2.2.1 x / ψ.2.1 x) (hρ x hx), mul_comm]
  have hRHS : ∫ x in Ω, Φ' 0 x = ∫ x in Ω,
      (deriv (fun c' ↦ g (ψ.2.1 x) (S₂ x) c') (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec F_orig x) * dcTilde x := by
    rw [integral_add hbulk'_int hcap'_int, hbulk_eq, hcap_int_eq, ← integral_add hdg_int hmul_int]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
  rw [← hRHS]
  simpa only [Φ, Φbulk, Φcap] using hda

private lemma continuousOn_chnsTotalEnergyDensity {a lam_u : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x) (hm : ContinuousOn ψ.1 Ω) (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω) (hσ : ContinuousOn ψ.2.2.2 Ω)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) :
    ContinuousOn (chnsTotalEnergyDensity a lam_u Γ u ψ) Ω := by
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hkin : ContinuousOn (fun x ↦ ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x)) Ω :=
    (hm.norm.pow 2).div (continuousOn_const.mul hρ_cd.continuousOn)
      fun x hx ↦ mul_ne_zero two_ne_zero (hρne x hx)
  have hq : ContinuousOn (fun x ↦ (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x)) Ω :=
    hρ_cd.continuousOn.prodMk
      ((hσ.div hρ_cd.continuousOn hρne).prodMk (hc_cd.continuousOn.div hρ_cd.continuousOn hρne))
  have hu_on := hρ_cd.continuousOn.mul (hu.continuousOn.comp hq fun x hx ↦ hρ x hx)
  have hρa : ContinuousOn (fun x ↦ ψ.2.1 x ^ a / 2 * lam_u) Ω :=
    (hρ_cd.rpow_const_of_ne hρne).continuousOn.div_const 2 |>.mul_const lam_u
  have hgradc : ContinuousOn (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y)) Ω :=
    (contDiffOn_gradient_of_contDiffOn_two hΩ (hc_cd.div hρ_cd hρne)).continuousOn
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  exact ((hkin.add hu_on).add (hρa.mul (hΓ_sq.continuous.comp_continuousOn hgradc))).congr
    fun y _ ↦ by simp [chnsTotalEnergyDensity_apply, energyDensity_def]

private lemma continuousOn_chnsTotalEntropyDensity {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω) (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω)
    (hσ : ContinuousOn ψ.2.2.2 Ω) (hΓ : IsAnisotropyFunction Γ) :
    ContinuousOn (chnsTotalEntropyDensity a lam_s Γ ψ) Ω := by
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hρa : ContinuousOn (fun x ↦ ψ.2.1 x ^ a / 2 * lam_s) Ω :=
    (hρ_cd.rpow_const_of_ne hρne).continuousOn.div_const 2 |>.mul_const lam_s
  have hgradc : ContinuousOn (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y)) Ω :=
    (contDiffOn_gradient_of_contDiffOn_two hΩ (hc_cd.div hρ_cd hρne)).continuousOn
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  exact (hσ.add (hρa.mul (hΓ_sq.continuous.comp_continuousOn hgradc))).congr
    fun y _ ↦ by simp [chnsTotalEntropyDensity_apply]

private lemma integrableOn_conc_perturbation {Ω K : Set Space3} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hK_closed : IsClosed K) (hK_sub : K ⊆ Ω) {f₀ f₁ : Space3 → ℝ}
    (hf₀_int : IntegrableOn f₀ Ω volume) (hf₀_cont : ContinuousOn f₀ Ω)
    (hf₁_cont : ContinuousOn f₁ Ω) (hagree : ∀ x ∉ K, f₁ x = f₀ x) :
    IntegrableOn f₁ Ω volume := by
  have hD_int := integrableOn_of_continuousOn_compact_subset hΩ hK hK_closed hK_sub
    (hf₁_cont.sub hf₀_cont) (fun x hx ↦ sub_eq_zero.mpr (hagree x hx))
  exact (hf₀_int.add hD_int).congr_fun
    (fun x _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) hΩ.measurableSet

private lemma integrableOn_chns_conc_perturbation {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x) (hm : ContinuousOn ψ.1 Ω) (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω) (hσ : ContinuousOn ψ.2.2.2 Ω)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (hH_int : IntegrableOn (chnsTotalEnergyDensity a lam_u Γ u ψ) Ω volume)
    (hS_int : IntegrableOn (chnsTotalEntropyDensity a lam_s Γ ψ) Ω volume)
    {dcTilde : Space3 → ℝ} (hδ_cd : ContDiff ℝ (⊤ : ℕ∞) dcTilde)
    (hδ_k : HasCompactSupport dcTilde) (hδ_s : tsupport dcTilde ⊆ Ω) (ε : ℝ) :
    IntegrableOn (chnsTotalEnergyDensity a lam_u Γ u (ψ + ε • (0, 0, dcTilde, 0))) Ω volume ∧
      IntegrableOn (chnsTotalEntropyDensity a lam_s Γ (ψ + ε • (0, 0, dcTilde, 0))) Ω volume := by
  let K : Set Space3 := tsupport dcTilde
  have hK : IsCompact K := hδ_k.isCompact
  have hK_closed : IsClosed K := isClosed_tsupport dcTilde
  have hH0 := continuousOn_chnsTotalEnergyDensity (a := a) (lam_u := lam_u)
    hΩ hρ hm hρ_cd hc_cd hσ hu hΓ
  have hS0 := continuousOn_chnsTotalEntropyDensity (a := a) (lam_s := lam_s)
    hΩ hρ hρ_cd hc_cd hσ hΓ
  have hcε : ContDiffOn ℝ 2 (ψ + ε • (0, 0, dcTilde, 0)).2.2.1 Ω := by
    have hδ2 : ContDiffOn ℝ 2 (fun x ↦ ε * dcTilde x) Ω :=
      contDiffOn_const.mul ((hδ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn)
    simpa [Pi.add_def, Pi.smul_def, smul_eq_mul] using hc_cd.add hδ2
  have hgrad_out : ∀ x ∉ K,
      ∇ (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) x =
        ∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x := fun x hx ↦ by
    have hev : (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) =ᶠ[𝓝 x]
        fun y ↦ ψ.2.2.1 y / ψ.2.1 y := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact gradient_congr_eventuallyEq hev
  refine ⟨?_, ?_⟩
  · exact integrableOn_conc_perturbation hΩ hK hK_closed hδ_s hH_int hH0
      (continuousOn_chnsTotalEnergyDensity hΩ (by simpa using hρ) (by simpa using hm)
        (by simpa using hρ_cd) hcε (by simpa using hσ) hu hΓ)
      fun x hx ↦ by
        simp [chnsTotalEnergyDensity_apply, image_eq_zero_of_notMem_tsupport hx, hgrad_out x hx]
  · exact integrableOn_conc_perturbation hΩ hK hK_closed hδ_s hS_int hS0
      (continuousOn_chnsTotalEntropyDensity hΩ (by simpa using hρ) (by simpa using hρ_cd) hcε
        (by simpa using hσ) hΓ)
      fun x hx ↦ by simp [chnsTotalEntropyDensity_apply, hgrad_out x hx]

/-- Variational derivative of `chnsFreeEnergy` with respect to concentration density `c̃`
(`main.tex:1216`–`1219`): `δ𝔉^a / δc̃ = μ - (1/ρ) ∇ · (λ_f ρ^a Γ ξ)`. -/
theorem hasDerivAt_chnsFreeEnergy_conc {a : ℝ} {f u : ℝ → ℝ → ℝ → ℝ} {lamF : ℝ → ℝ}
    {T : Space3 → ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω) (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω)
    (hT : ContinuousOn T Ω) (hlam : ContDiffOn ℝ 1 (fun y ↦ lamF (T y)) Ω)
    (hf_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hf_deriv : ∀ x ∈ Ω,
      deriv (fun c' ↦ f (ψ.2.1 x) (T x) c') (ψ.2.2.1 x / ψ.2.1 x) =
        chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x))
    (hΓ : IsAnisotropyFunction Γ)
    (hint : IntegrableOn (fun x ↦
      ψ.2.1 x * f (ψ.2.1 x) (T x) (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * lamF (T x) * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2)
      Ω volume)
    {dcTilde : Space3 → ℝ} (hδ_cd : ContDiff ℝ (⊤ : ℕ∞) dcTilde)
    (hδ_k : HasCompactSupport dcTilde) (hδ_s : tsupport dcTilde ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ chnsFreeEnergy a f lamF T Γ Ω (ψ + ε • (0, 0, dcTilde, 0)))
      (∫ x in Ω, chnsChemPot a Γ lamF T u ψ x * dcTilde x) 0 := by
  have hint0 : IntegrableOn (fun x ↦
      (0 : ℝ) + ψ.2.1 x * f (ψ.2.1 x) (T x) (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * lamF (T x) * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2)
      Ω volume := hint.congr_fun (fun x _ ↦ by ring) hΩ.measurableSet
  have hcore := chnsConc_core (a := a) (lamW := fun y ↦ lamF (T y)) (Γ := Γ) (g := f) (S₂ := T)
    (Φ_base := fun _ ↦ 0) hΩ hρ hρ_cd hc_cd hT hlam continuousOn_const hf_cd hΓ hint0
    hδ_cd hδ_k hδ_s
  have hLHS : (fun ε : ℝ ↦ chnsFreeEnergy a f lamF T Γ Ω (ψ + ε • (0, 0, dcTilde, 0))) =
      fun ε : ℝ ↦ ∫ x in Ω, ((0 : ℝ) +
        ψ.2.1 x * f (ψ.2.1 x) (T x) ((ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * lamF (T x) *
          Γ (∇ (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) x) ^ 2) := by
    ext ε; rw [chnsFreeEnergy_def]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by simp
  have hRHS : (∫ x in Ω, (deriv (fun c' ↦ f (ψ.2.1 x) (T x) c') (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
          (ψ.2.1 y ^ a * lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x) * dcTilde x) =
      ∫ x in Ω, chnsChemPot a Γ lamF T u ψ x * dcTilde x :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
      rw [hf_deriv x hx, chnsChemPot_apply]
  rw [hLHS, ← hRHS]
  exact hcore

/-- Isothermal `H^a - T₀ S^a` variational derivative with respect to `c̃` using
`chnsLamF lam_u lam_s` at uniform temperature `T₀` (`main.tex:1183`, `\eqref{TE1}`,
`\eqref{CS2}`). -/
theorem hasDerivAt_chnsHamiltonian_sub_mul_chnsEntropy_conc {a lam_u lam_s T₀ : ℝ}
    {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hm_cont : ContinuousOn ψ.1 Ω) (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω) (hσ_cont : ContinuousOn ψ.2.2.2 Ω)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (hH_int : IntegrableOn (chnsTotalEnergyDensity a lam_u Γ u ψ) Ω volume)
    (hS_int : IntegrableOn (chnsTotalEntropyDensity a lam_s Γ ψ) Ω volume)
    {dcTilde : Space3 → ℝ} (hδ_cd : ContDiff ℝ (⊤ : ℕ∞) dcTilde)
    (hδ_k : HasCompactSupport dcTilde) (hδ_s : tsupport dcTilde ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦
        chnsHamiltonian a lam_u Γ u Ω (ψ + ε • (0, 0, dcTilde, 0)) -
          T₀ * chnsEntropy a lam_s Γ Ω (ψ + ε • (0, 0, dcTilde, 0)))
      (∫ x in Ω, chnsChemPot a Γ (chnsLamF lam_u lam_s) (fun _ ↦ T₀) u ψ x * dcTilde x) 0 := by
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  let Φ_base : Space3 → ℝ := fun x ↦ ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x) - T₀ * ψ.2.2.2 x
  have hΦ_base : ContinuousOn Φ_base Ω :=
    ((hm_cont.norm.pow 2).div (continuousOn_const.mul hρ_cd.continuousOn)
      fun x hx ↦ mul_ne_zero two_ne_zero (hρne x hx)).sub (continuousOn_const.mul hσ_cont)
  have hint0 : IntegrableOn (fun x ↦
      Φ_base x + ψ.2.1 x * u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * chnsLamF lam_u lam_s T₀ *
          Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) Ω volume := by
    refine (hH_int.sub (hS_int.const_mul T₀)).congr_fun (fun x _ ↦ ?_) hΩ.measurableSet
    dsimp only [Pi.sub_apply, Φ_base]
    rw [chnsTotalEnergyDensity_apply, chnsTotalEntropyDensity_apply, energyDensity_def,
      chnsLamF_apply]
    ring
  have hcore := chnsConc_core (a := a) (lamW := fun _ ↦ chnsLamF lam_u lam_s T₀) (Γ := Γ)
    (g := u) (S₂ := fun x ↦ ψ.2.2.2 x / ψ.2.1 x) (Φ_base := Φ_base)
    hΩ hρ hρ_cd hc_cd (hσ_cont.div hρ_cd.continuousOn hρne) contDiffOn_const hΦ_base
    hu hΓ hint0 hδ_cd hδ_k hδ_s
  have hLHS : (fun ε : ℝ ↦
        chnsHamiltonian a lam_u Γ u Ω (ψ + ε • (0, 0, dcTilde, 0)) -
          T₀ * chnsEntropy a lam_s Γ Ω (ψ + ε • (0, 0, dcTilde, 0))) =
      fun ε : ℝ ↦ ∫ x in Ω, (Φ_base x +
        ψ.2.1 x * u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) ((ψ.2.2.1 x + ε * dcTilde x) / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * chnsLamF lam_u lam_s T₀ *
          Γ (∇ (fun y ↦ (ψ.2.2.1 y + ε * dcTilde y) / ψ.2.1 y) x) ^ 2) := by
    ext ε
    rcases integrableOn_chns_conc_perturbation hΩ hρ hm_cont hρ_cd hc_cd hσ_cont hu hΓ
      hH_int hS_int hδ_cd hδ_k hδ_s ε with ⟨hH_eps, hS_eps⟩
    rw [chnsHamiltonian_def, chnsEntropy_def, ← integral_const_mul,
      ← integral_sub hH_eps (hS_eps.const_mul T₀)]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    simp [Φ_base, chnsTotalEnergyDensity_apply, chnsTotalEntropyDensity_apply,
      energyDensity_def, chnsLamF_apply]
    ring
  have hRHS : (∫ x in Ω, (deriv (fun c' ↦ u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) c')
          (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
          (ψ.2.1 y ^ a * chnsLamF lam_u lam_s T₀ * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x) * dcTilde x) =
      ∫ x in Ω, chnsChemPot a Γ (chnsLamF lam_u lam_s) (fun _ ↦ T₀) u ψ x * dcTilde x :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      rw [← chemPotFromU_def, chnsChemPot_apply]
  rw [hLHS, ← hRHS]
  exact hcore

/-- Direct isothermal bridge via `chnsHamiltonian_sub_mul_chnsEntropy_eq` and
`hasDerivAt_chnsFreeEnergy_conc` when the specific entropy `σ / ρ` is uniform (`s₀`). -/
theorem hasDerivAt_chnsHamiltonian_sub_mul_chnsEntropy_conc_of_freeEnergy
    {a lam_u lam_s T₀ s₀ : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hm_cont : ContinuousOn ψ.1 Ω) (hρ_cd : ContDiffOn ℝ 2 ψ.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψ.2.2.1 Ω) (hσ : ∀ x ∈ Ω, ψ.2.2.2 x = s₀ * ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (hH_int : IntegrableOn (chnsTotalEnergyDensity a lam_u Γ u ψ) Ω volume)
    (hS_int : IntegrableOn (chnsTotalEntropyDensity a lam_s Γ ψ) Ω volume)
    (hkin_int : IntegrableOn (fun x ↦ ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x)) Ω volume)
    {dcTilde : Space3 → ℝ} (hδ_cd : ContDiff ℝ (⊤ : ℕ∞) dcTilde)
    (hδ_k : HasCompactSupport dcTilde) (hδ_s : tsupport dcTilde ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦
        chnsHamiltonian a lam_u Γ u Ω (ψ + ε • (0, 0, dcTilde, 0)) -
          T₀ * chnsEntropy a lam_s Γ Ω (ψ + ε • (0, 0, dcTilde, 0)))
      (∫ x in Ω, chnsChemPot a Γ (chnsLamF lam_u lam_s) (fun _ ↦ T₀) u ψ x * dcTilde x) 0 := by
  let f : ℝ → ℝ → ℝ → ℝ := fun ρ T c ↦ u ρ s₀ c - T * s₀
  have hq_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, s₀, q.2.2)) {q | 0 < q.1} :=
    contDiff_fst.contDiffOn.prodMk
      (contDiffOn_const.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hf_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) {q | 0 < q.1} :=
    (hu.comp hq_cd fun _ hq ↦ hq).sub
      (((contDiff_fst.comp contDiff_snd).contDiffOn).mul contDiffOn_const)
  have hf_deriv : ∀ x ∈ Ω,
      deriv (fun c' ↦ f (ψ.2.1 x) T₀ c') (ψ.2.2.1 x / ψ.2.1 x) =
        chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) := fun x hx ↦ by
    have hsx : ψ.2.2.2 x / ψ.2.1 x = s₀ := by
      rw [hσ x hx, mul_div_cancel_right₀ s₀ (hρ x hx).ne']
    rw [hsx, chemPotFromU_def]
    have hdiff_u : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
        (ψ.2.1 x, s₀, ψ.2.2.1 x / ψ.2.1 x) :=
      (hu.contDiffAt (isOpen_posFst.mem_nhds (hρ x hx))).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun c' : ℝ ↦ (ψ.2.1 x, s₀, c'))
        (0, 0, 1) (ψ.2.2.1 x / ψ.2.1 x) :=
      (hasDerivAt_const (ψ.2.2.1 x / ψ.2.1 x) (ψ.2.1 x)).prodMk
        ((hasDerivAt_const (ψ.2.2.1 x / ψ.2.1 x) s₀).prodMk (hasDerivAt_id _))
    have hdu := hdiff_u.hasFDerivAt.comp_hasDerivAt (ψ.2.2.1 x / ψ.2.1 x) hline
    exact (hdu.sub_const (T₀ * s₀)).deriv.trans hdu.deriv.symm
  have hf_val : ∀ x ∈ Ω, f (ψ.2.1 x) T₀ (ψ.2.2.1 x / ψ.2.1 x) =
      u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        T₀ * (ψ.2.2.2 x / ψ.2.1 x) := fun x hx ↦ by
    simp [f, hσ x hx, mul_div_cancel_right₀ s₀ (hρ x hx).ne']
  have hF_int : IntegrableOn (fun x ↦
      ψ.2.1 x * f (ψ.2.1 x) T₀ (ψ.2.2.1 x / ψ.2.1 x) +
        (ψ.2.1 x ^ a / 2) * chnsLamF lam_u lam_s T₀ *
          Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) Ω volume := by
    refine ((hH_int.sub (hS_int.const_mul T₀)).sub hkin_int).congr_fun (fun x hx ↦ ?_)
      hΩ.measurableSet
    dsimp only [Pi.sub_apply]
    rw [chnsTotalEnergyDensity_apply, chnsTotalEntropyDensity_apply, energyDensity_def,
      hf_val x hx, chnsLamF_apply]
    field_simp [(hρ x hx).ne']; ring
  have hda := hasDerivAt_chnsFreeEnergy_conc (a := a) (f := f) (u := u)
    (lamF := chnsLamF lam_u lam_s) (T := fun _ ↦ T₀) hΩ hρ hρ_cd hc_cd continuousOn_const
    contDiffOn_const hf_cd hf_deriv hΓ hF_int hδ_cd hδ_k hδ_s
  have hσ_cont : ContinuousOn ψ.2.2.2 Ω :=
    (continuousOn_const.mul hρ_cd.continuousOn).congr fun x hx ↦ hσ x hx
  have hLHS : ∀ ε : ℝ,
      chnsHamiltonian a lam_u Γ u Ω (ψ + ε • (0, 0, dcTilde, 0)) -
          T₀ * chnsEntropy a lam_s Γ Ω (ψ + ε • (0, 0, dcTilde, 0)) =
        (∫ x in Ω, ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x)) +
          chnsFreeEnergy a f (chnsLamF lam_u lam_s) (fun _ ↦ T₀) Γ Ω
            (ψ + ε • (0, 0, dcTilde, 0)) := fun ε ↦ by
    have hψ_eps : ∀ x ∈ Ω, (ψ + ε • (0, 0, dcTilde, 0)).2.1 x ≠ 0 := fun x hx ↦ by
      simpa using (hρ x hx).ne'
    have hf_eps : ∀ x ∈ Ω, f ((ψ + ε • (0, 0, dcTilde, 0)).2.1 x) T₀
        ((ψ + ε • (0, 0, dcTilde, 0)).2.2.1 x / (ψ + ε • (0, 0, dcTilde, 0)).2.1 x) =
        u ((ψ + ε • (0, 0, dcTilde, 0)).2.1 x)
          ((ψ + ε • (0, 0, dcTilde, 0)).2.2.2 x / (ψ + ε • (0, 0, dcTilde, 0)).2.1 x)
          ((ψ + ε • (0, 0, dcTilde, 0)).2.2.1 x / (ψ + ε • (0, 0, dcTilde, 0)).2.1 x) -
        T₀ * ((ψ + ε • (0, 0, dcTilde, 0)).2.2.2 x / (ψ + ε • (0, 0, dcTilde, 0)).2.1 x) :=
      fun x hx ↦ by simp [f, hσ x hx, mul_div_cancel_right₀ s₀ (hρ x hx).ne']
    have hkin_eps : IntegrableOn (fun x ↦
        ‖(ψ + ε • (0, 0, dcTilde, 0)).1 x‖ ^ 2 / (2 * (ψ + ε • (0, 0, dcTilde, 0)).2.1 x))
        Ω volume := hkin_int.congr_fun (fun x _ ↦ by simp) hΩ.measurableSet
    rcases integrableOn_chns_conc_perturbation hΩ hρ hm_cont hρ_cd hc_cd hσ_cont hu hΓ
      hH_int hS_int hδ_cd hδ_k hδ_s ε with ⟨hH_eps, hS_eps⟩
    have hF_eps : IntegrableOn (fun x ↦
        (ψ + ε • (0, 0, dcTilde, 0)).2.1 x * f ((ψ + ε • (0, 0, dcTilde, 0)).2.1 x) T₀
            ((ψ + ε • (0, 0, dcTilde, 0)).2.2.1 x / (ψ + ε • (0, 0, dcTilde, 0)).2.1 x) +
          ((ψ + ε • (0, 0, dcTilde, 0)).2.1 x ^ a / 2) * chnsLamF lam_u lam_s T₀ *
            Γ (∇ (fun y ↦ (ψ + ε • (0, 0, dcTilde, 0)).2.2.1 y /
              (ψ + ε • (0, 0, dcTilde, 0)).2.1 y) x) ^ 2) Ω volume := by
      refine ((hH_eps.sub (hS_eps.const_mul T₀)).sub hkin_eps).congr_fun (fun x hx ↦ ?_)
        hΩ.measurableSet
      dsimp only [Pi.sub_apply]
      rw [chnsTotalEnergyDensity_apply, chnsTotalEntropyDensity_apply, energyDensity_def,
        hf_eps x hx, chnsLamF_apply, mul_sub, mul_left_comm _ T₀,
        mul_div_cancel₀ _ (hψ_eps x hx)]
      ring
    rw [chnsHamiltonian_sub_mul_chnsEntropy_eq hΩ hψ_eps hf_eps hH_eps hS_eps hkin_eps hF_eps]
    congr 1
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by simp
  exact (hda.const_add (∫ x in Ω, ‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hLHS)

/-! ### 3. Specializations and Source Erratum Counterexamples -/

/-- Isotropic chemical potential `\mu^a_{|\nabla c|} = \mu - (1/\rho) \nabla \cdot (\lambda_f
\rho^a \nabla c)` (`main.tex:1223`). -/
theorem chnsChemPot_isotropic_eq (a : ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    chnsChemPot a (fun p ↦ ‖p‖) lamF T u ψ x =
      chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec
          (fun y ↦ (ψ.2.1 y ^ a * lamF (T y)) • ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) x := by
  have hvec : (fun y ↦ (ψ.2.1 y ^ a * lamF (T y) * ‖∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y‖) •
        ∇ (fun p : Space3 ↦ ‖p‖) (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) =
      fun y ↦ (ψ.2.1 y ^ a * lamF (T y)) • ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y := by
    ext y
    rw [mul_smul, ← chnsAnisotropyDir_apply (fun p ↦ ‖p‖), norm_smul_chnsAnisotropyDir_norm]
  rw [chnsChemPot_apply, hvec]

/-- Guo–Lin isotropic chemical potential `\mu^1_{|\nabla c|} = \mu - (1/\rho) \nabla \cdot
(\lambda_f \rho \nabla c)` (`main.tex:1227`). -/
theorem chnsChemPot_guoLin_eq (lamF : ℝ → ℝ) (T : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψ : PhaseSpace) (x : Space3) :
    chnsChemPot 1 (fun p ↦ ‖p‖) lamF T u ψ x =
      chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec
          (fun y ↦ (ψ.2.1 y * lamF (T y)) • ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) x := by
  rw [chnsChemPot_isotropic_eq]
  simp only [Real.rpow_one]

/-- Classical Cahn–Hilliard chemical potential `\mu_{CH} = c^3 - c - \lambda_f \Delta c` when
`a = 1`, `Γ = ‖·‖`, `λ_f ρ = lam₀` is constant on open `Ω`, and `μ = c^3 - c`
(`main.tex:1231`). -/
theorem chnsChemPot_cahnHilliard_eq {lamF : ℝ → ℝ} {T : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace} {lam₀ : ℝ}
    (hconst : ∀ y ∈ Ω, ψ.2.1 y * lamF (T y) = lam₀)
    {x : Space3} (hx : x ∈ Ω) (hρ0 : ψ.2.1 x ≠ 0)
    (hc_cd : ContDiffAt ℝ 2 (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x)
    (hμ : chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) =
      (ψ.2.2.1 x / ψ.2.1 x) ^ 3 - ψ.2.2.1 x / ψ.2.1 x) :
    chnsChemPot 1 (fun p ↦ ‖p‖) lamF T u ψ x =
      (ψ.2.2.1 x / ψ.2.1 x) ^ 3 - ψ.2.2.1 x / ψ.2.1 x -
        lamF (T x) * Laplacian.laplacian (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x := by
  let c : Space3 → ℝ := fun y ↦ ψ.2.2.1 y / ψ.2.1 y
  have hev : (fun y ↦ (ψ.2.1 y * lamF (T y)) • ∇ c y) =ᶠ[𝓝 x] fun y ↦ lam₀ • ∇ c y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hconst y hy]
  have hgradc_diff : DifferentiableAt ℝ (∇ c) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ c) x := hc_cd.fderiv_right (m := 1) (by norm_num)
    let dualInv : (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 :=
      (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : ∇ c = fun y ↦ dualInv (fderiv ℝ c y) := funext fun y ↦ by
      apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]
      change _ = ⟪(InnerProductSpace.toDual ℝ Space3).symm (fderiv ℝ c y), w⟫
      rw [InnerProductSpace.toDual_symm_apply]
    rw [heq]
    exact dualInv.differentiableAt.comp x (hfd.differentiableAt one_ne_zero)
  have hdiv := TauCeti.PDE.divVec_smul_fun (differentiableAt_const lam₀) hgradc_diff
  have hgrad0 : ∇ (fun _ : Space3 ↦ lam₀) x = 0 := by
    apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp
  rw [hgrad0, inner_zero_left, zero_add,
    TauCeti.PDE.divVec_gradient_eq_laplacian hc_cd] at hdiv
  rw [chnsChemPot_guoLin_eq, hμ, divVec_congr_eventuallyEq3 hev, hdiv]
  have hc0 : lam₀ = ψ.2.1 x * lamF (T x) := (hconst x hx).symm
  rw [hc0]
  field_simp [hρ0]

/-- Explicit quartic Landau potential `u(ρ, s, c) = (1/4)(c² - 1)²` yields `μ = c³ - c` and the
Cahn–Hilliard chemical potential `c³ - c - lam₀ Δc` at unit density `ρ = 1` and constant
`λ_f = lam₀` (`main.tex:1229`–`1231`). -/
theorem chnsChemPot_cahnHilliard_quartic_eq (lam₀ T₀ : ℝ) (c : Space3 → ℝ) {x : Space3}
    (hc_cd : ContDiffAt ℝ 2 c x) :
    chnsChemPot 1 (fun p ↦ ‖p‖) (fun _ ↦ lam₀) (fun _ ↦ T₀)
        (fun _ _ q ↦ (1 / 4 : ℝ) * (q ^ 2 - 1) ^ 2) (0, fun _ ↦ 1, c, 0) x =
      c x ^ 3 - c x - lam₀ * Laplacian.laplacian c x := by
  have hμ : chemPotFromU (fun _ _ q ↦ (1 / 4 : ℝ) * (q ^ 2 - 1) ^ 2) 1 (0 / 1) (c x / 1) =
      (c x / 1) ^ 3 - c x / 1 := by
    rw [chemPotFromU_def, div_one]
    have hq : HasDerivAt (fun q : ℝ ↦ q ^ 2 - 1) (2 * c x) (c x) := by
      simpa [pow_one] using (hasDerivAt_pow 2 (c x)).sub_const (1 : ℝ)
    have hsq := ((hasDerivAt_pow 2 (c x ^ 2 - 1)).comp (c x) hq).const_mul (1 / 4 : ℝ)
    exact (hsq.congr_deriv (by ring)).deriv
  have hc_div : (fun y ↦ c y / (1 : ℝ)) = c := by ext y; simp
  simpa [hc_div] using chnsChemPot_cahnHilliard_eq (lamF := fun _ ↦ lam₀) (T := fun _ ↦ T₀)
    (u := fun _ _ q ↦ (1 / 4 : ℝ) * (q ^ 2 - 1) ^ 2) isOpen_univ (ψ := (0, fun _ ↦ 1, c, 0))
    (lam₀ := lam₀) (fun _ _ ↦ one_mul lam₀) (Set.mem_univ x) one_ne_zero
    (by simpa [hc_div] using hc_cd) (by simpa using hμ)

/-- Anderson–McFadden–Wheeler chemical potential `\mu^0_\Gamma = \mu - (1/\rho) \nabla \cdot
(\lambda_f \Gamma \xi)` (`main.tex:1235`). -/
theorem chnsChemPot_amw_eq (Γ : Space3 → ℝ) (lamF : ℝ → ℝ) (T : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    chnsChemPot 0 Γ lamF T u ψ x =
      chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        (1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦
          (lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
            chnsAnisotropyDir Γ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) x := by
  simp [chnsChemPot_apply, chnsAnisotropyDir_apply]

/-- Chain-rule identity for the bulk term of `main.tex:1217`: holding `ρ ≠ 0` and `s` fixed and
writing `c = c̃ / ρ`, the mass-concentration derivative `ρ ∂_{c̃}[u(ρ, s, c̃/ρ)]` equals
`chemPotFromU u ρ s c`. -/
theorem mul_deriv_internalEnergy_concTilde {u : ℝ → ℝ → ℝ → ℝ} {ρ s c : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ (fun c' ↦ u ρ s c') c) :
    ρ * deriv (fun cTilde ↦ u ρ s (cTilde / ρ)) (ρ * c) = chemPotFromU u ρ s c := by
  have hdiv : HasDerivAt (fun cTilde : ℝ ↦ cTilde / ρ) (1 / ρ) (ρ * c) := by
    simpa only [one_div] using (hasDerivAt_id' (ρ * c)).div_const ρ
  have hcomp : HasDerivAt (fun cTilde ↦ u ρ s (cTilde / ρ))
      (deriv (fun c' ↦ u ρ s c') c * (1 / ρ)) (ρ * c) := by
    have hu' : HasDerivAt (fun c' ↦ u ρ s c') (deriv (fun c' ↦ u ρ s c') c) ((ρ * c) / ρ) := by
      simpa only [mul_div_cancel_left₀ _ hρ] using hu.hasDerivAt
    exact hu'.comp (ρ * c) hdiv
  rw [chemPotFromU_def, hcomp.deriv]
  field_simp

/-- Refutation of the capillary divergence term in `main.tex:1217`: even with the bulk term
`ρ ∂_{c̃} u = μ` (`mul_deriv_internalEnergy_concTilde`), the divergence term
`-divVec (λ_f ρ^a Γ ∇c)` differs from `-(1/ρ) divVec (λ_f ρ^a Γ ξ)` due to both the omitted
`1/ρ` prefactor and printing `∇c` instead of `ξ = ∇Γ(∇c)` (at `ρ = 2`, `c(x) = x₀² / 2`, `a = 0`,
`λ_f = 1`, `Γ = ‖·‖`, `x = stdBasis3 0`, giving `-2 ≠ -1/2`). -/
theorem not_chnsChemPot_eq_main_1217_div_term :
    let ψ : PhaseSpace := (0, fun _ ↦ 2, fun x ↦ (x 0) ^ 2, 0)
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let Γ : Space3 → ℝ := fun p ↦ ‖p‖
    let lamF : ℝ → ℝ := fun _ ↦ 1
    let T : Space3 → ℝ := fun _ ↦ 1
    let x : Space3 := stdBasis3 0
    chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
        TauCeti.PDE.divVec (fun y ↦
          (ψ.2.1 y ^ (0 : ℝ) * lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
            ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) x ≠
      chnsChemPot 0 Γ lamF T u ψ x := by
  intro ψ u Γ lamF T x
  have hc : (fun z : Space3 ↦ ψ.2.2.1 z / ψ.2.1 z) = fun z ↦ (z 0) ^ 2 / 2 := by
    ext z; simp [ψ]
  have h0_fd : ∀ y : Space3, HasFDerivAt (fun z : Space3 ↦ z 0) (innerSL ℝ (stdBasis3 0)) y :=
    fun y ↦ by
      have heq : (fun z : Space3 ↦ z 0) = fun z ↦ ⟪stdBasis3 0, z⟫ := by ext z; simp
      rw [heq]; exact (innerSL ℝ (stdBasis3 0)).hasFDerivAt
  have hgrad_c : ∀ y : Space3, ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y = y 0 • stdBasis3 0 := fun y ↦ by
    rw [hc]
    apply ext_inner_right ℝ; intro w
    have hsq : HasFDerivAt (fun z : Space3 ↦ (z 0) ^ 2 / 2)
        (((1 / 2 : ℝ) * ((2 : ℝ) * y 0)) • innerSL ℝ (stdBasis3 0)) y := by
      have h1 := ((h0_fd y).pow 2).const_mul (1 / 2 : ℝ)
      have hfn : (fun z : Space3 ↦ (1 / 2 : ℝ) * (z 0) ^ 2) = fun z ↦ (z 0) ^ 2 / 2 := by
        ext z; ring
      rw [hfn] at h1
      refine h1.congr_fderiv ?_
      ext v; simp [mul_assoc]
    rw [inner_gradient_left, hsq.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left,
      inner_stdBasis3_left]
    ring
  have hnorm0 : ‖stdBasis3 0‖ = 1 := by
    rw [stdBasis3_def]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hF1 : (fun y ↦ (ψ.2.1 y ^ (0 : ℝ) * lamF (T y) * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
        ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) =
      fun y ↦ (|y 0| * y 0) • stdBasis3 0 := funext fun y ↦ by
    rw [hgrad_c y]
    simp [lamF, Γ, norm_smul, Real.norm_eq_abs, hnorm0, smul_smul]
  have hF1_ev : (fun y ↦ (|y 0| * y 0) • stdBasis3 0) =ᶠ[𝓝 x]
      fun y ↦ ((y 0) ^ 2) • stdBasis3 0 := by
    have hopen : IsOpen {y : Space3 | 0 < y 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
    have hx0 : x ∈ {y : Space3 | 0 < y 0} := by simp [x]
    filter_upwards [hopen.mem_nhds hx0] with y hy
    rw [abs_of_pos (Set.mem_ofPred_eq.mp hy), sq]
  have hF2 : (fun y ↦ (ψ.2.1 y ^ (0 : ℝ) * lamF (T y)) • ∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) =
      fun y ↦ y 0 • stdBasis3 0 := funext fun y ↦ by rw [hgrad_c y]; simp [lamF]
  have hx0_eval : x 0 = 1 := by simp [x]
  have hdiv1 : TauCeti.PDE.divVec (fun y ↦ ((y 0) ^ 2) • stdBasis3 0) x = 2 := by
    have hsq := (h0_fd x).pow 2
    rw [divVec_smul_const hsq.differentiableAt, inner_gradient_left, hsq.fderiv]
    simp [hx0_eval, hnorm0]
  have hdiv2 : TauCeti.PDE.divVec (fun y ↦ y 0 • stdBasis3 0) x = 1 := by
    rw [divVec_smul_const (h0_fd x).differentiableAt, inner_gradient_left, (h0_fd x).fderiv]
    simp [hnorm0]
  have hμ : chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) = 0 := by
    simp [chemPotFromU_def, u]
  rw [chnsChemPot_isotropic_eq, hμ, hF1, divVec_congr_eventuallyEq3 hF1_ev, hdiv1, hF2, hdiv2]
  simp only [ψ, zero_sub]
  norm_num

/-- Anisotropic witness showing that `∇c` and `ξ(∇c) = ∇Γ(∇c)` are distinct directions in
`main.tex:1217` vs `1219` (for `Γ_A(p) = √(p₀² + 4 p₁² + p₂²)` and `p = stdBasis3 0 +
stdBasis3 1`, `Γ_A(p) • p ≠ Γ_A(p) • ∇Γ_A(p)`). -/
theorem not_chnsChemPot_eq_main_1217_anisotropic :
    let A : Space3 →L[ℝ] Space3 :=
      ContinuousLinearMap.id ℝ Space3 +
        (3 : ℝ) • (innerSL ℝ (stdBasis3 1)).smulRight (stdBasis3 1)
    let Γ : Space3 → ℝ := fun p ↦ Real.sqrt ⟪p, A p⟫
    let p : Space3 := stdBasis3 0 + stdBasis3 1
    IsAnisotropyFunction Γ ∧ Γ p • p ≠ Γ p • ∇ Γ p := by
  intro A Γ p
  have hinner : ∀ q : Space3, ⟪q, A q⟫ = q 0 ^ 2 + 4 * q 1 ^ 2 + q 2 ^ 2 := fun q ↦ by
    have hnorm : ⟪q, q⟫ = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, sq]
    simp only [A, add_apply, ContinuousLinearMap.id_apply, smul_apply, smulRight_apply,
      innerSL_apply_apply, inner_add_right, real_inner_smul_right, hnorm, inner_stdBasis3_right,
      inner_stdBasis3_left]
    ring
  have hpos : ∀ q : Space3, q ≠ 0 → 0 < ⟪q, A q⟫ := by
    intro q hq
    rw [hinner]
    by_contra hle
    have h0 : q 0 = 0 := by nlinarith
    have h1 : q 1 = 0 := by nlinarith
    have h2 : q 2 = 0 := by nlinarith
    apply hq; ext i; fin_cases i <;> assumption
  have hΓ : IsAnisotropyFunction Γ := isAnisotropyFunction_quadNorm hpos
  refine ⟨hΓ, fun heq ↦ ?_⟩
  have hgrad : Γ p • ∇ Γ p = ∇ (fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2) p :=
    (hΓ.gradient_half_sq_eq p).symm
  have hhalf_eq : (fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2) =
      fun q ↦ (1 / 2 : ℝ) * (q 0 ^ 2 + 4 * q 1 ^ 2 + q 2 ^ 2) := by
    ext q
    rw [← hinner q, Real.sq_sqrt (by
      by_cases hq : q = 0
      · subst hq; simp
      · exact (hpos q hq).le)]
  have hp_val : ⟪p, A p⟫ = 5 := by
    rw [hinner]
    simp only [p, PiLp.add_apply, stdBasis3_apply]
    norm_num
  have hΓp : Γ p = Real.sqrt 5 := by simp [Γ, hp_val]
  have hcomp1 := congr_arg (fun v : Space3 ↦ ⟪v, stdBasis3 1⟫) heq
  rw [hgrad, hhalf_eq] at hcomp1
  have hcoord : ∀ j : Fin 3, HasFDerivAt (fun q : Space3 ↦ q j) (innerSL ℝ (stdBasis3 j)) p :=
    fun j ↦ by
      have heqj : (fun q : Space3 ↦ q j) = fun q ↦ ⟪stdBasis3 j, q⟫ := by ext q; simp
      rw [heqj]; exact (innerSL ℝ (stdBasis3 j)).hasFDerivAt
  have hfd_p : HasFDerivAt (fun q : Space3 ↦ (1 / 2 : ℝ) * (q 0 ^ 2 + 4 * q 1 ^ 2 + q 2 ^ 2))
      ((p 0) • innerSL ℝ (stdBasis3 0) + (4 * p 1) • innerSL ℝ (stdBasis3 1) +
        (p 2) • innerSL ℝ (stdBasis3 2)) p := by
    have htot := (((hcoord 0).pow 2).add (((hcoord 1).pow 2).const_mul 4)).add
      ((hcoord 2).pow 2) |>.const_mul (1 / 2 : ℝ)
    refine htot.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [inner_gradient_left, hfd_p.fderiv] at hcomp1
  simp only [real_inner_smul_left, inner_add_left, inner_stdBasis3_left, stdBasis3_apply,
    add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, p, hΓp] at hcomp1
  norm_num at hcomp1
  have h5 : Real.sqrt 5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end

end Papers.arxiv_2402_11116
