module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.ForcingBounds

/-!
# Closed-Form Equatorial Multiple-Time-Scale Formulas and Pole-Free Confinement

Formalization of the equatorial ($\theta_0 = \pi/2$, arbitrary $\varphi_0$) repaired
multiple-time-scale (MTS) closed-form formulas, uniform $O(1)$ norm bounds, uniform pole-free
confinement (`θ ∈ [π/4, 3π/4]`), and zero-field potential-energy Lipschitz bound for
Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `slowForcing₁`, `slowForcing₂`, `slowForcing₁_def`, `slowForcing₂_def`, `repairedSlowXi`,
  `repairedSlowChi`, `repairedXi`, `repairedXiDeriv`, `repairedChi`, `repairedChiDeriv`:
  slow and fast equatorial MTS components along with `_def` equations and spherical
  specialization lemmas.
* `repairedQApprox`, `repairedPhiApprox`, `repairedThetaApprox`, `repairedPhiDerivApprox`,
  `repairedThetaDerivApprox`, `repairedQApprox_zero`: repaired closed-form equatorial
  approximation in `(ξ, ξ', χ, χ')` and spherical `(φ, φ', θ, θ')` coordinates.
* `repairedQApproxBound`, `repairedMuZero`, `norm_repairedQApprox_le`,
  `repairedThetaApprox_mem_Icc`: uniform $O(1)$ norm bound and uniform pole-free strip
  confinement for `0 < μ ≤ repairedMuZero ωHat EHat`.
* `abs_potentialEnergy_zero_sub_le`: global Lipschitz bound for zero-field `potentialEnergy`
  on unit magnetization vectors.

## Source correspondence

* `main.tex`, Sections 5–6 (`main.tex:618–747`, `851–939`):
  equatorial specialization ($\theta(0) = \pi/2$, arbitrary $\varphi(0)$) of
  and .

## Formalization Notes

*  (`main.tex:623–629`) and  (`main.tex:634–636`): signs,
  initial phase `φBase`, $O(\mu^2)$ cross terms, and the `μ ≤ 1` cap are repaired in
  `repairedPhiApprox`, `repairedThetaApprox`, and `repairedMuZero`. Full literal counterexamples
  appear in `Papers.arxiv_2410_16933.Approximation`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Dynamics.InertialLLG

/-! ### 1. Equatorial Closed-Form Formulas -/

section EquatorialFormulas

/-- First equatorial slow-time forcing `((e₀₀ - e₁₁) cos ψ sin ψ - e₀₁ cos(2ψ))`
(`sphericalRHS₁ EHat ψ 0 (π / 2)`). -/
noncomputable def slowForcing₁ (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) : ℝ :=
  (EHat 0 0 - EHat 1 1) * Real.cos ψ * Real.sin ψ - EHat 0 1 * Real.cos (2 * ψ)

/-- Second equatorial slow-time forcing `(e₁₂ sin ψ + e₀₂ cos ψ)`
(`sphericalRHS₂ EHat ψ (π / 2) 0`). -/
noncomputable def slowForcing₂ (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) : ℝ :=
  EHat 1 2 * Real.sin ψ + EHat 0 2 * Real.cos ψ

/-- Definitional unfolding of `Dynamics.InertialLLG.slowForcing₁`. -/
lemma slowForcing₁_def (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) :
    slowForcing₁ EHat ψ =
      (EHat 0 0 - EHat 1 1) * Real.cos ψ * Real.sin ψ - EHat 0 1 * Real.cos (2 * ψ) := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.slowForcing₂`. -/
lemma slowForcing₂_def (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) :
    slowForcing₂ EHat ψ = EHat 1 2 * Real.sin ψ + EHat 0 2 * Real.cos ψ := rfl

/-- Evaluation identity `slowForcing₁ EHat ψ = sphericalRHS₁ EHat ψ 0 (π / 2)`. -/
theorem slowForcing₁_eq_sphericalRHS₁ (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) :
    slowForcing₁ EHat ψ = sphericalRHS₁ EHat ψ 0 (Real.pi / 2) := by
  rw [slowForcing₁_def, sphericalRHS₁_def, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.cos_two_mul]
  ring

/-- Evaluation identity `slowForcing₂ EHat ψ = sphericalRHS₂ EHat ψ (π / 2) 0`. -/
theorem slowForcing₂_eq_sphericalRHS₂ (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) :
    slowForcing₂ EHat ψ = sphericalRHS₂ EHat ψ (Real.pi / 2) 0 := by
  rw [slowForcing₂_def, sphericalRHS₂_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- Repaired equatorial slow modulation of `ξ(τ)` along `ψ = φBase + μ * ωHat * τ`. -/
noncomputable def repairedSlowXi (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let ψ := φBase + μ * ωHat * τ
  ωHat⁻¹ * (EHat 1 2 * (Real.cos ψ - Real.cos φBase) - EHat 0 2 * (Real.sin ψ - Real.sin φBase))

/-- Repaired equatorial slow modulation of `χ(τ)` along `ψ = φBase + μ * ωHat * τ`. -/
noncomputable def repairedSlowChi (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let ψ := φBase + μ * ωHat * τ
  (2 * ωHat)⁻¹ *
    ((EHat 0 0 - EHat 1 1) * (Real.sin ψ ^ 2 - Real.sin φBase ^ 2) -
      EHat 0 1 * (Real.sin (2 * ψ) - Real.sin (2 * φBase)))

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedSlowXi`. -/
lemma repairedSlowXi_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedSlowXi ωHat EHat φBase μ τ =
      ωHat⁻¹ *
        (EHat 1 2 * (Real.cos (φBase + μ * ωHat * τ) - Real.cos φBase) -
          EHat 0 2 * (Real.sin (φBase + μ * ωHat * τ) - Real.sin φBase)) := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedSlowChi`. -/
lemma repairedSlowChi_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedSlowChi ωHat EHat φBase μ τ =
      (2 * ωHat)⁻¹ *
        ((EHat 0 0 - EHat 1 1) * (Real.sin (φBase + μ * ωHat * τ) ^ 2 - Real.sin φBase ^ 2) -
          EHat 0 1 * (Real.sin (2 * (φBase + μ * ωHat * τ)) - Real.sin (2 * φBase))) := rfl

/-- Repaired closed-form equatorial `ξ` component. -/
noncomputable def repairedXi (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let f10 := slowForcing₁ EHat φBase
  let f20 := slowForcing₂ EHat φBase
  repairedSlowXi ωHat EHat φBase μ τ - ωHat * Real.sin τ +
    μ * (f10 * (1 - Real.cos τ) + f20 * Real.sin τ)

/-- Repaired closed-form equatorial `ξ'` component. -/
noncomputable def repairedXiDeriv (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let ψ := φBase + μ * ωHat * τ
  let f10 := slowForcing₁ EHat φBase
  let f20 := slowForcing₂ EHat φBase
  μ * (f10 * Real.sin τ + f20 * Real.cos τ - slowForcing₂ EHat ψ) - ωHat * Real.cos τ

/-- Repaired closed-form equatorial `χ` component. -/
noncomputable def repairedChi (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let f10 := slowForcing₁ EHat φBase
  let f20 := slowForcing₂ EHat φBase
  repairedSlowChi ωHat EHat φBase μ τ - ωHat * (1 - Real.cos τ) +
    μ * (f20 * (1 - Real.cos τ) - f10 * Real.sin τ)

/-- Repaired closed-form equatorial `χ'` component. -/
noncomputable def repairedChiDeriv (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let ψ := φBase + μ * ωHat * τ
  let f10 := slowForcing₁ EHat φBase
  let f20 := slowForcing₂ EHat φBase
  μ * slowForcing₁ EHat ψ - ωHat * Real.sin τ + μ * (f20 * Real.sin τ - f10 * Real.cos τ)

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedXi`. -/
lemma repairedXi_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedXi ωHat EHat φBase μ τ =
      repairedSlowXi ωHat EHat φBase μ τ - ωHat * Real.sin τ +
        μ * (slowForcing₁ EHat φBase * (1 - Real.cos τ) +
          slowForcing₂ EHat φBase * Real.sin τ) := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedXiDeriv`. -/
lemma repairedXiDeriv_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedXiDeriv ωHat EHat φBase μ τ =
      μ * (slowForcing₁ EHat φBase * Real.sin τ + slowForcing₂ EHat φBase * Real.cos τ -
        slowForcing₂ EHat (φBase + μ * ωHat * τ)) - ωHat * Real.cos τ := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedChi`. -/
lemma repairedChi_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedChi ωHat EHat φBase μ τ =
      repairedSlowChi ωHat EHat φBase μ τ - ωHat * (1 - Real.cos τ) +
        μ * (slowForcing₂ EHat φBase * (1 - Real.cos τ) -
          slowForcing₁ EHat φBase * Real.sin τ) := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedChiDeriv`. -/
lemma repairedChiDeriv_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedChiDeriv ωHat EHat φBase μ τ =
      μ * slowForcing₁ EHat (φBase + μ * ωHat * τ) - ωHat * Real.sin τ +
        μ * (slowForcing₂ EHat φBase * Real.sin τ -
          slowForcing₁ EHat φBase * Real.cos τ) := rfl

/-- Repaired closed-form 4D `(ξ, ξ', χ, χ')` vector for equatorial trajectories (`θ₀ = π / 2`). -/
noncomputable def repairedQApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : Fin 4 → ℝ :=
  ![repairedXi ωHat EHat φBase μ τ, repairedXiDeriv ωHat EHat φBase μ τ,
    repairedChi ωHat EHat φBase μ τ, repairedChiDeriv ωHat EHat φBase μ τ]

/-- Repaired closed-form equatorial azimuth `φ(τ)` (, `θ₀ = π / 2`). -/
noncomputable def repairedPhiApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  φBase + μ * ωHat * τ + μ * repairedXi ωHat EHat φBase μ τ

/-- Repaired closed-form equatorial colatitude `θ(τ)` (, `θ₀ = π / 2`). -/
noncomputable def repairedThetaApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  Real.pi / 2 + μ * repairedChi ωHat EHat φBase μ τ

/-- Repaired closed-form equatorial azimuthal angular rate `φ'(τ)`. -/
noncomputable def repairedPhiDerivApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  μ * (ωHat + repairedXiDeriv ωHat EHat φBase μ τ)

/-- Repaired closed-form equatorial colatitudinal rate `θ'(τ)`. -/
noncomputable def repairedThetaDerivApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  μ * repairedChiDeriv ωHat EHat φBase μ τ

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedQApprox`. -/
lemma repairedQApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedQApprox ωHat EHat φBase μ τ =
      ![repairedXi ωHat EHat φBase μ τ, repairedXiDeriv ωHat EHat φBase μ τ,
        repairedChi ωHat EHat φBase μ τ, repairedChiDeriv ωHat EHat φBase μ τ] := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedPhiApprox`. -/
lemma repairedPhiApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedPhiApprox ωHat EHat φBase μ τ =
      φBase + μ * ωHat * τ + μ * repairedXi ωHat EHat φBase μ τ := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedThetaApprox`. -/
lemma repairedThetaApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedThetaApprox ωHat EHat φBase μ τ =
      Real.pi / 2 + μ * repairedChi ωHat EHat φBase μ τ := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedPhiDerivApprox`. -/
lemma repairedPhiDerivApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedPhiDerivApprox ωHat EHat φBase μ τ =
      μ * (ωHat + repairedXiDeriv ωHat EHat φBase μ τ) := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedThetaDerivApprox`. -/
lemma repairedThetaDerivApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    repairedThetaDerivApprox ωHat EHat φBase μ τ =
      μ * repairedChiDeriv ωHat EHat φBase μ τ := rfl

/-- Initial value `repairedQApprox ωHat EHat φBase μ 0 = ![0, -(ωHat * sin(π / 2)), 0, 0]`. -/
@[simp]
theorem repairedQApprox_zero (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ : ℝ) :
    repairedQApprox ωHat EHat φBase μ 0 = ![0, -(ωHat * Real.sin (Real.pi / 2)), 0, 0] := by
  ext i
  fin_cases i <;>
    simp [repairedQApprox_def, repairedXi_def, repairedXiDeriv_def, repairedChi_def,
      repairedChiDeriv_def, repairedSlowXi_def, repairedSlowChi_def]

end EquatorialFormulas

/-! ### 2. Uniform Bounds, Pole-Free Confinement, and Potential Energy Lipschitz Bound -/

section UniformBounds

/-- Uniform $O(1)$ norm bound constant for `repairedQApprox` when `|μ| ≤ 1` and `0 < ωHat`. -/
noncomputable def repairedQApproxBound (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * ωHat + 4 * eBound EHat * ωHat⁻¹ + 8 * eBound EHat

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedQApproxBound`. -/
lemma repairedQApproxBound_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    repairedQApproxBound ωHat EHat =
      2 * ωHat + 4 * eBound EHat * ωHat⁻¹ + 8 * eBound EHat := rfl

/-- Nonnegativity of `repairedQApproxBound` for `0 ≤ ωHat`. -/
theorem repairedQApproxBound_nonneg {ωHat : ℝ} (hω : 0 ≤ ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ repairedQApproxBound ωHat EHat := by
  have hE := eBound_nonneg EHat
  rw [repairedQApproxBound_def]
  positivity

/-- Repaired smallness threshold `μ₀` guaranteeing pole-free equatorial confinement
`θ ∈ [π/4, 3π/4]` uniformly for all `τ ∈ ℝ`. -/
noncomputable def repairedMuZero (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  min 1 ((Real.pi / 4) / (repairedQApproxBound ωHat EHat + 1 / 2))

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedMuZero`. -/
lemma repairedMuZero_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    repairedMuZero ωHat EHat =
      min 1 ((Real.pi / 4) / (repairedQApproxBound ωHat EHat + 1 / 2)) := rfl

/-- Positivity of `repairedMuZero` when `0 < ωHat`. -/
theorem repairedMuZero_pos {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    0 < repairedMuZero ωHat EHat := by
  have hB : 0 ≤ repairedQApproxBound ωHat EHat := repairedQApproxBound_nonneg hω.le EHat
  rw [repairedMuZero_def]
  exact lt_min zero_lt_one (div_pos (by linarith [Real.pi_pos]) (by linarith))

private lemma abs_E00_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 0| ≤ eBound EHat := by
  rw [eBound_def]; exact le_max_left _ _

private lemma abs_E01_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 1| ≤ eBound EHat := by
  rw [eBound_def]; exact (le_max_left _ _).trans (le_max_right _ _)

private lemma abs_E02_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 2| ≤ eBound EHat := by
  rw [eBound_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_E11_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 1 1| ≤ eBound EHat := by
  rw [eBound_def]
  exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)

private lemma abs_E12_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 1 2| ≤ eBound EHat := by
  rw [eBound_def]
  exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_fin4_le_norm' (v : Fin 4 → ℝ) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma abs_slowForcing₁_le (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) :
    |slowForcing₁ EHat ψ| ≤ 3 * eBound EHat := by
  rw [slowForcing₁_def]
  have hE := eBound_nonneg EHat
  have h00 := abs_E00_le_eBound' EHat
  have h11 := abs_E11_le_eBound' EHat
  have h01 := abs_E01_le_eBound' EHat
  have hc := Real.abs_cos_le_one ψ
  have hs := Real.abs_sin_le_one ψ
  have hc2 := Real.abs_cos_le_one (2 * ψ)
  have ht1 : |(EHat 0 0 - EHat 1 1) * Real.cos ψ * Real.sin ψ| ≤ 2 * eBound EHat := by
    rw [abs_mul, abs_mul]
    calc _ ≤ (|EHat 0 0| + |EHat 1 1|) * 1 * 1 := by gcongr; exact abs_sub _ _
      _ ≤ 2 * eBound EHat := by linarith
  have ht2 : |EHat 0 1 * Real.cos (2 * ψ)| ≤ eBound EHat := by
    rw [abs_mul]; calc _ ≤ eBound EHat * 1 := by gcongr
      _ = eBound EHat := mul_one _
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_slowForcing₂_le (EHat : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) :
    |slowForcing₂ EHat ψ| ≤ 2 * eBound EHat := by
  rw [slowForcing₂_def]
  have hE := eBound_nonneg EHat
  have h12 := abs_E12_le_eBound' EHat
  have h02 := abs_E02_le_eBound' EHat
  have hs := Real.abs_sin_le_one ψ
  have hc := Real.abs_cos_le_one ψ
  calc |EHat 1 2 * Real.sin ψ + EHat 0 2 * Real.cos ψ|
      ≤ |EHat 1 2 * Real.sin ψ| + |EHat 0 2 * Real.cos ψ| := abs_add_le _ _
    _ = |EHat 1 2| * |Real.sin ψ| + |EHat 0 2| * |Real.cos ψ| := by rw [abs_mul, abs_mul]
    _ ≤ eBound EHat * 1 + eBound EHat * 1 := by gcongr
    _ = 2 * eBound EHat := by ring

/-- Uniform bound on `‖repairedQApprox ωHat EHat φBase μ τ‖` for `0 < ωHat`, `|μ| ≤ 1`. -/
theorem norm_repairedQApprox_le {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ : |μ| ≤ 1) (τ : ℝ) :
    ‖repairedQApprox ωHat EHat φBase μ τ‖ ≤ repairedQApproxBound ωHat EHat := by
  let E := eBound EHat
  have hE : 0 ≤ E := eBound_nonneg EHat
  have h12 := abs_E12_le_eBound' EHat
  have h02 := abs_E02_le_eBound' EHat
  have h00 := abs_E00_le_eBound' EHat
  have h11 := abs_E11_le_eBound' EHat
  have h01 := abs_E01_le_eBound' EHat
  let ψ := φBase + μ * ωHat * τ
  have hf10 := abs_slowForcing₁_le EHat φBase
  have hf20 := abs_slowForcing₂_le EHat φBase
  have hf1ψ := abs_slowForcing₁_le EHat ψ
  have hf2ψ := abs_slowForcing₂_le EHat ψ
  have hsτ := Real.abs_sin_le_one τ
  have hcτ := Real.abs_cos_le_one τ
  have h1mcτ : |1 - Real.cos τ| ≤ 2 := (abs_sub _ _).trans (by norm_num at hcτ ⊢; linarith)
  have hfast : |slowForcing₁ EHat φBase * (1 - Real.cos τ) +
      slowForcing₂ EHat φBase * Real.sin τ| ≤ 8 * E := by
    calc _ ≤ |slowForcing₁ EHat φBase| * |1 - Real.cos τ| +
          |slowForcing₂ EHat φBase| * |Real.sin τ| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (3 * E) * 2 + (2 * E) * 1 := by gcongr
      _ = 8 * E := by ring
  have hfast2 : |slowForcing₂ EHat φBase * (1 - Real.cos τ) -
      slowForcing₁ EHat φBase * Real.sin τ| ≤ 7 * E := by
    calc _ ≤ |slowForcing₂ EHat φBase| * |1 - Real.cos τ| +
          |slowForcing₁ EHat φBase| * |Real.sin τ| :=
          (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (2 * E) * 2 + (3 * E) * 1 := by gcongr
      _ = 7 * E := by ring
  have hfast_d1 : |slowForcing₁ EHat φBase * Real.sin τ +
      slowForcing₂ EHat φBase * Real.cos τ| ≤ 5 * E := by
    calc _ ≤ |slowForcing₁ EHat φBase| * |Real.sin τ| +
          |slowForcing₂ EHat φBase| * |Real.cos τ| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (3 * E) * 1 + (2 * E) * 1 := by gcongr
      _ = 5 * E := by ring
  have hfast_d2 : |slowForcing₂ EHat φBase * Real.sin τ -
      slowForcing₁ EHat φBase * Real.cos τ| ≤ 5 * E := by
    calc _ ≤ |slowForcing₂ EHat φBase| * |Real.sin τ| +
          |slowForcing₁ EHat φBase| * |Real.cos τ| :=
          (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (2 * E) * 1 + (3 * E) * 1 := by gcongr
      _ = 5 * E := by ring
  have hsxi : |repairedSlowXi ωHat EHat φBase μ τ| ≤ 4 * E * ωHat⁻¹ := by
    rw [repairedSlowXi_def, abs_mul, abs_of_pos (inv_pos.mpr hω)]
    have ht1 : |EHat 1 2 * (Real.cos ψ - Real.cos φBase)| ≤ 2 * E := by
      rw [abs_mul]
      calc |EHat 1 2| * |Real.cos ψ - Real.cos φBase|
          ≤ E * (|Real.cos ψ| + |Real.cos φBase|) := mul_le_mul h12 (abs_sub _ _) (abs_nonneg _) hE
        _ ≤ E * 2 := by gcongr; linarith [Real.abs_cos_le_one ψ, Real.abs_cos_le_one φBase]
        _ = 2 * E := by ring
    have ht2 : |EHat 0 2 * (Real.sin ψ - Real.sin φBase)| ≤ 2 * E := by
      rw [abs_mul]
      calc |EHat 0 2| * |Real.sin ψ - Real.sin φBase|
          ≤ E * (|Real.sin ψ| + |Real.sin φBase|) := mul_le_mul h02 (abs_sub _ _) (abs_nonneg _) hE
        _ ≤ E * 2 := by gcongr; linarith [Real.abs_sin_le_one ψ, Real.abs_sin_le_one φBase]
        _ = 2 * E := by ring
    have hab := (abs_sub _ _).trans (add_le_add ht1 ht2)
    calc ωHat⁻¹ * |EHat 1 2 * (Real.cos ψ - Real.cos φBase) -
          EHat 0 2 * (Real.sin ψ - Real.sin φBase)| ≤ ωHat⁻¹ * (2 * E + 2 * E) :=
          mul_le_mul_of_nonneg_left hab (inv_pos.mpr hω).le
      _ = 4 * E * ωHat⁻¹ := by ring
  have hschi : |repairedSlowChi ωHat EHat φBase μ τ| ≤ 2 * E * ωHat⁻¹ := by
    rw [repairedSlowChi_def, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ωHat))]
    have hsdiff : |Real.sin ψ ^ 2 - Real.sin φBase ^ 2| ≤ 1 := by
      have h0 : 0 ≤ Real.sin ψ ^ 2 := sq_nonneg _
      have h1 : Real.sin ψ ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have h2 : 0 ≤ Real.sin φBase ^ 2 := sq_nonneg _
      have h3 : Real.sin φBase ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs2diff : |Real.sin (2 * ψ) - Real.sin (2 * φBase)| ≤ 2 :=
      (abs_sub _ _).trans
        (by linarith [Real.abs_sin_le_one (2 * ψ), Real.abs_sin_le_one (2 * φBase)])
    have ht1 : |(EHat 0 0 - EHat 1 1) * (Real.sin ψ ^ 2 - Real.sin φBase ^ 2)| ≤ 2 * E := by
      rw [abs_mul]
      calc |EHat 0 0 - EHat 1 1| * |Real.sin ψ ^ 2 - Real.sin φBase ^ 2|
          ≤ (|EHat 0 0| + |EHat 1 1|) * 1 := mul_le_mul (abs_sub _ _) hsdiff (abs_nonneg _)
            (by positivity)
        _ ≤ 2 * E := by linarith
    have ht2 : |EHat 0 1 * (Real.sin (2 * ψ) - Real.sin (2 * φBase))| ≤ 2 * E := by
      rw [abs_mul]; exact (mul_le_mul h01 hs2diff (abs_nonneg _) hE).trans_eq (by ring)
    have hab := (abs_sub _ _).trans (add_le_add ht1 ht2)
    calc (2 * ωHat)⁻¹ * |(EHat 0 0 - EHat 1 1) * (Real.sin ψ ^ 2 - Real.sin φBase ^ 2) -
          EHat 0 1 * (Real.sin (2 * ψ) - Real.sin (2 * φBase))|
        ≤ (2 * ωHat)⁻¹ * (2 * E + 2 * E) :=
          mul_le_mul_of_nonneg_left hab (inv_pos.mpr (by linarith : 0 < 2 * ωHat)).le
      _ = 2 * E * ωHat⁻¹ := by ring
  rw [pi_norm_le_iff_of_nonneg (repairedQApproxBound_nonneg hω.le EHat)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |repairedXi ωHat EHat φBase μ τ| ≤ repairedQApproxBound ωHat EHat
    rw [repairedXi_def]
    have ha := abs_add_le (repairedSlowXi ωHat EHat φBase μ τ - ωHat * Real.sin τ)
      (μ * (slowForcing₁ EHat φBase * (1 - Real.cos τ) + slowForcing₂ EHat φBase * Real.sin τ))
    have hb := abs_sub (repairedSlowXi ωHat EHat φBase μ τ) (ωHat * Real.sin τ)
    have hws : |ωHat * Real.sin τ| ≤ ωHat := by rw [abs_mul, abs_of_pos hω]; nlinarith
    have hmu : |μ * (slowForcing₁ EHat φBase * (1 - Real.cos τ) +
        slowForcing₂ EHat φBase * Real.sin τ)| ≤ 8 * E := by
      rw [abs_mul]; exact (mul_le_mul hμ hfast (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [repairedQApproxBound_def]; linarith
  · change |repairedXiDeriv ωHat EHat φBase μ τ| ≤ repairedQApproxBound ωHat EHat
    have hsplit : repairedXiDeriv ωHat EHat φBase μ τ =
        -(μ * slowForcing₂ EHat ψ) - ωHat * Real.cos τ +
          μ * (slowForcing₁ EHat φBase * Real.sin τ + slowForcing₂ EHat φBase * Real.cos τ) := by
      rw [repairedXiDeriv_def]; dsimp only [ψ]; ring
    rw [hsplit]
    have ha := abs_add_le (-(μ * slowForcing₂ EHat ψ) - ωHat * Real.cos τ)
      (μ * (slowForcing₁ EHat φBase * Real.sin τ + slowForcing₂ EHat φBase * Real.cos τ))
    have hb := abs_sub (-(μ * slowForcing₂ EHat ψ)) (ωHat * Real.cos τ)
    rw [abs_neg] at hb
    have hm1 : |μ * slowForcing₂ EHat ψ| ≤ 2 * E := by
      rw [abs_mul]; exact (mul_le_mul hμ hf2ψ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hwc : |ωHat * Real.cos τ| ≤ ωHat := by rw [abs_mul, abs_of_pos hω]; nlinarith
    have hm2 : |μ * (slowForcing₁ EHat φBase * Real.sin τ +
        slowForcing₂ EHat φBase * Real.cos τ)| ≤ 5 * E := by
      rw [abs_mul]; exact (mul_le_mul hμ hfast_d1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hw_inv : 0 ≤ 4 * E * ωHat⁻¹ := by positivity
    rw [repairedQApproxBound_def]; linarith
  · change |repairedChi ωHat EHat φBase μ τ| ≤ repairedQApproxBound ωHat EHat
    rw [repairedChi_def]
    have ha := abs_add_le (repairedSlowChi ωHat EHat φBase μ τ - ωHat * (1 - Real.cos τ))
      (μ * (slowForcing₂ EHat φBase * (1 - Real.cos τ) - slowForcing₁ EHat φBase * Real.sin τ))
    have hb := abs_sub (repairedSlowChi ωHat EHat φBase μ τ) (ωHat * (1 - Real.cos τ))
    have hwc : |ωHat * (1 - Real.cos τ)| ≤ 2 * ωHat := by
      rw [abs_mul, abs_of_pos hω]; exact (mul_le_mul_of_nonneg_left h1mcτ hω.le).trans_eq (by ring)
    have hm2 : |μ * (slowForcing₂ EHat φBase * (1 - Real.cos τ) -
        slowForcing₁ EHat φBase * Real.sin τ)| ≤ 7 * E := by
      rw [abs_mul]; exact (mul_le_mul hμ hfast2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hew : 0 ≤ E * ωHat⁻¹ := by positivity
    rw [repairedQApproxBound_def]; linarith
  · change |repairedChiDeriv ωHat EHat φBase μ τ| ≤ repairedQApproxBound ωHat EHat
    rw [repairedChiDeriv_def]
    have ha := abs_add_le (μ * slowForcing₁ EHat ψ - ωHat * Real.sin τ)
      (μ * (slowForcing₂ EHat φBase * Real.sin τ - slowForcing₁ EHat φBase * Real.cos τ))
    have hb := abs_sub (μ * slowForcing₁ EHat ψ) (ωHat * Real.sin τ)
    have hm1 : |μ * slowForcing₁ EHat ψ| ≤ 3 * E := by
      rw [abs_mul]; exact (mul_le_mul hμ hf1ψ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hws : |ωHat * Real.sin τ| ≤ ωHat := by rw [abs_mul, abs_of_pos hω]; nlinarith
    have hm2 : |μ * (slowForcing₂ EHat φBase * Real.sin τ -
        slowForcing₁ EHat φBase * Real.cos τ)| ≤ 5 * E := by
      rw [abs_mul]; exact (mul_le_mul hμ hfast_d2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hw_inv : 0 ≤ 4 * E * ωHat⁻¹ := by positivity
    rw [repairedQApproxBound_def]; linarith

/-- Uniform pole-avoidance bound `repairedThetaApprox τ ∈ Icc (π / 4) (3 * π / 4)` for all `τ : ℝ`
whenever `0 < ωHat` and `0 < μ ≤ repairedMuZero ωHat EHat`. -/
theorem repairedThetaApprox_mem_Icc {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ repairedMuZero ωHat EHat) (τ : ℝ) :
    repairedThetaApprox ωHat EHat φBase μ τ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4) := by
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]
    exact hμ.trans (min_le_left _ _)
  have hq := norm_repairedQApprox_le hω EHat φBase hμ_abs τ
  have hq2 : |repairedQApprox ωHat EHat φBase μ τ 2| ≤ repairedQApproxBound ωHat EHat :=
    (abs_fin4_le_norm' _ 2).trans hq
  have hB : 0 ≤ repairedQApproxBound ωHat EHat := (norm_nonneg _).trans hq
  have hμ_div : μ ≤ (Real.pi / 4) / (repairedQApproxBound ωHat EHat + 1 / 2) :=
    hμ.trans (min_le_right _ _)
  have hmul : μ * |repairedQApprox ωHat EHat φBase μ τ 2| ≤ Real.pi / 4 := by
    calc μ * |repairedQApprox ωHat EHat φBase μ τ 2|
        ≤ μ * (repairedQApproxBound ωHat EHat + 1 / 2) := by gcongr; linarith
      _ ≤ (Real.pi / 4) / (repairedQApproxBound ωHat EHat + 1 / 2) *
            (repairedQApproxBound ωHat EHat + 1 / 2) := by gcongr
      _ = Real.pi / 4 :=
          div_mul_cancel₀ _ (show repairedQApproxBound ωHat EHat + 1 / 2 ≠ 0 by linarith)
  have h2_eq : repairedChi ωHat EHat φBase μ τ = repairedQApprox ωHat EHat φBase μ τ 2 := rfl
  have habs := abs_le.mp (show |μ * repairedChi ωHat EHat φBase μ τ| ≤ Real.pi / 4 by
    rw [h2_eq, abs_mul, abs_of_pos hμ0]; exact hmul)
  rw [repairedThetaApprox_def]
  exact ⟨by linarith, by linarith⟩

/-- Zero-field potential energy Lipschitz bound on unit magnetization vectors:
`|potentialEnergy 0 D m₁ - potentialEnergy 0 D m₂| ≤ (|D 0| + |D 1| + |D 2|) * ‖m₁ - m₂‖`. -/
theorem abs_potentialEnergy_zero_sub_le (D : Fin 3 → ℝ)
    {m₁ m₂ : EuclideanSpace ℝ (Fin 3)} (hm₁ : ‖m₁‖ = 1) (hm₂ : ‖m₂‖ = 1) :
    |potentialEnergy 0 D m₁ - potentialEnergy 0 D m₂| ≤
      (|D 0| + |D 1| + |D 2|) * ‖m₁ - m₂‖ := by
  have hdiff : potentialEnergy 0 D m₁ - potentialEnergy 0 D m₂ =
      (1 / 2 : ℝ) * ∑ j : Fin 3, D j * (m₁ j - m₂ j) * (m₁ j + m₂ j) := by
    simp only [potentialEnergy_def, inner_zero_left, sub_zero, Fin.sum_univ_three]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hterm : ∀ j : Fin 3,
      |D j * (m₁ j - m₂ j) * (m₁ j + m₂ j)| ≤ 2 * |D j| * ‖m₁ - m₂‖ := fun j ↦ by
    have h1 : |m₁ j| ≤ 1 := by
      have h := PiLp.norm_apply_le m₁ j
      simpa only [hm₁, Real.norm_eq_abs] using h
    have h2 : |m₂ j| ≤ 1 := by
      have h := PiLp.norm_apply_le m₂ j
      simpa only [hm₂, Real.norm_eq_abs] using h
    have hsum : |m₁ j + m₂ j| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have hsub : |m₁ j - m₂ j| ≤ ‖m₁ - m₂‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (m₁ - m₂) j
    rw [abs_mul, abs_mul]
    calc |D j| * |m₁ j - m₂ j| * |m₁ j + m₂ j| ≤ |D j| * ‖m₁ - m₂‖ * 2 := by gcongr
      _ = 2 * |D j| * ‖m₁ - m₂‖ := by ring
  have hsum_le : |∑ j : Fin 3, D j * (m₁ j - m₂ j) * (m₁ j + m₂ j)| ≤
      2 * (|D 0| + |D 1| + |D 2|) * ‖m₁ - m₂‖ := by
    calc |∑ j : Fin 3, D j * (m₁ j - m₂ j) * (m₁ j + m₂ j)|
        ≤ ∑ j : Fin 3, |D j * (m₁ j - m₂ j) * (m₁ j + m₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, 2 * |D j| * ‖m₁ - m₂‖ := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (|D 0| + |D 1| + |D 2|) * ‖m₁ - m₂‖ := by rw [Fin.sum_univ_three]; ring
  linarith

end UniformBounds

end Dynamics.InertialLLG
