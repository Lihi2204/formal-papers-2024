module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Redle, Michael Herty, "An
   Asymptotic-Preserving Scheme for Isentropic Flow in Pipe Networks", arXiv:2411.09162,
   https://arxiv.org/abs/2411.09162v1, DOI: https://doi.org/10.3934/nhm.2025013. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09162.IsentropicPipeFlow

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Low-Mach / High-Friction Asymptotic Hierarchy for Isentropic Pipe Flow

This module formalizes Section 2.2 (`\label{sec2.2}`, `\eqref{eq:A_expan_pr}`, `\eqref{eq:A_Behav}`)
of Michael Redle and Michael Herty, *An Asymptotic-Preserving Scheme for Isentropic Flow in Pipe
Networks*, *Networks and Heterogeneous Media* **20**(1) (2025), 254–285 (`arXiv:2411.09162v1`):

1. **Pressure and quadratic-friction asymptotic expansions** (`\eqref{eq:A_expan_pr}`):
   `hasDerivAt_isentropicPressure_expansion`, `tendsto_pressure_expansion_div_sq`, and the
   all-sign one-sided expansion `hasDerivWithinAt_friction_expansion`.
2. **Continuous asymptotic hierarchy** (`\eqref{eq:A_Behav}`):
   `scaledMassResidual`, `scaledMomentumResidual`, `IsLeadingDarcyWeisbachBalance`
   ($\mathcal{O}(\varepsilon^{-2})$ pressure-friction balance), `IsLeadingMassConservation`
   ($\mathcal{O}(1)$ mass conservation), `IsSecondOrderMomentumBalance` ($\mathcal{O}(1)$ momentum
   balance), and exact filter characterizations `tendsto_mul_sq_momentum_residual_iff_leading`,
   `tendsto_mass_residual_iff_leading`, and `tendsto_momentum_residual_iff_secondOrder`.
3. **Second-order friction sign analysis**:
   same-sign agreement `secondOrder_friction_eq_verbatim_of_mul_nonneg` ($u^{(0)} u^{(2)} \ge 0$)
   and an exact smooth positive strictly subsonic traveling-wave solution family
   `exists_subsonic_verbatim_secondOrder_friction_discrepancy` of `IsScaledPipeEulerSolution` on
   $(-1, 1) \times (-1, 1)$ quantifying the residual discrepancy when
   $\rho^{(0)} |u^{(0)}| u^{(2)}$ is replaced by $\rho^{(0)} u^{(0)} |u^{(2)}|$ while
   $u^{(0)} > 0 > u^{(2)}$.

## Main declarations

- `ConservationLaw.PipeNetwork.hasDerivAt_isentropicPressure_expansion`
- `ConservationLaw.PipeNetwork.tendsto_pressure_expansion_div_sq`
- `ConservationLaw.PipeNetwork.hasDerivWithinAt_friction_expansion`
- `ConservationLaw.PipeNetwork.scaledMassResidual`
- `ConservationLaw.PipeNetwork.scaledMomentumResidual`
- `ConservationLaw.PipeNetwork.IsLeadingDarcyWeisbachBalance`
- `ConservationLaw.PipeNetwork.IsLeadingMassConservation`
- `ConservationLaw.PipeNetwork.IsSecondOrderMomentumBalance`
- `ConservationLaw.PipeNetwork.tendsto_mul_sq_momentum_residual_iff_leading`
- `ConservationLaw.PipeNetwork.tendsto_mass_residual_iff_leading`
- `ConservationLaw.PipeNetwork.tendsto_momentum_residual_iff_secondOrder`
- `ConservationLaw.PipeNetwork.secondOrder_friction_eq_verbatim_of_mul_nonneg`
- `ConservationLaw.PipeNetwork.exists_subsonic_verbatim_secondOrder_friction_discrepancy`

## Source correspondence

- `main.tex` (`arXiv:2411.09162v1`):
  `\label{sec2.2}`, `\eqref{eq:A_expan_pr}`, `\eqref{eq:A_Behav}`.

## Formalization Notes

- In `\eqref{eq:A_Behav}` (`main.tex` line 445), the third product term in the $\mathcal{O}(1)$
  friction expansion is printed as $\rho^{(0)} u^{(0)} |u^{(2)}|$ rather than
  $\rho^{(0)} |u^{(0)}| u^{(2)}$. Both expressions agree when $u^{(0)} u^{(2)} \ge 0$
  (`secondOrder_friction_eq_verbatim_of_mul_nonneg`), and differ by
  $-C_\delta \kappa \rho^{(0)} u^{(0)} u^{(2)} = 1 / 4 > 0$ at $(0, 0)$ on the exact smooth
  strictly subsonic traveling-wave solution of `IsScaledPipeEulerSolution` constructed in
  `exists_subsonic_verbatim_secondOrder_friction_discrepancy`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ConservationLaw.PipeNetwork

section AsymptoticExpansion

/-- First-order asymptotic derivative of $p(\rho_0 + s \rho_2)$ at $s = 0$. -/
theorem hasDerivAt_isentropicPressure_expansion {γ ρ₀ ρ₂ : ℝ} (hρ₀ : 0 < ρ₀) :
    HasDerivAt (fun s ↦ isentropicPressure γ (ρ₀ + s * ρ₂)) (γ * ρ₀ ^ (γ - 1) * ρ₂) 0 := by
  have hlin : HasDerivAt (fun s ↦ ρ₀ + s * ρ₂) ρ₂ 0 := by
    simpa using (hasDerivAt_const 0 ρ₀).fun_add ((hasDerivAt_id 0).mul_const ρ₂)
  have hcomp := (hasDerivAt_isentropicPressure (γ := γ) (by simpa using hρ₀)).comp 0 hlin
  simpa only [Function.comp_def, zero_mul, add_zero, isentropicPressureDeriv_def] using hcomp

private lemma tendsto_sq_nhdsWithin_Ioi :
    Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      Set.mem_Ioi.mpr (sq_pos_of_pos (Set.mem_Ioi.mp hε))⟩

/-- Asymptotic pressure remainder $((\rho_0 + \varepsilon^2 \rho_2)^\gamma - (\rho_0^\gamma +
\varepsilon^2 \gamma \rho_0^{\gamma - 1} \rho_2)) / \varepsilon^2 \to 0$ as $\varepsilon \to 0$.
-/
theorem tendsto_pressure_expansion_div_sq {γ ρ₀ ρ₂ : ℝ} (hρ₀ : 0 < ρ₀) :
    Tendsto (fun ε : ℝ ↦ (isentropicPressure γ (ρ₀ + ε ^ 2 * ρ₂) -
      (isentropicPressure γ ρ₀ + ε ^ 2 * (γ * ρ₀ ^ (γ - 1) * ρ₂))) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hslope : Tendsto (fun s : ℝ ↦
      (isentropicPressure γ (ρ₀ + s * ρ₂) - isentropicPressure γ ρ₀) / s)
      (nhdsWithin 0 (Ioi 0)) (nhds (γ * ρ₀ ^ (γ - 1) * ρ₂)) := by
    have hd := (hasDerivAt_isentropicPressure_expansion (γ := γ) (ρ₂ := ρ₂) hρ₀).tendsto_slope_zero
    refine (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul]
  have hcomp := (hslope.comp tendsto_sq_nhdsWithin_Ioi).sub
    (tendsto_const_nhds (x := γ * ρ₀ ^ (γ - 1) * ρ₂))
  rw [sub_self] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
  dsimp only [Function.comp_def]; field_simp [hε_ne]; ring

/-- Exact one-sided first-order asymptotic derivative of
$(\rho_0 + s \rho_2)(u_0 + s u_2)|u_0 + s u_2|$ as $s \to 0^+$. Across all sign regimes ($u_0 > 0$,
$u_0 < 0$, $u_0 = 0$), the coefficient of $s$ is
$\rho_2 u_0 |u_0| + \rho_0 u_2 |u_0| + \rho_0 |u_0| u_2$ (with $|u_0| u_2$, not $u_0 |u_2|$). -/
theorem hasDerivWithinAt_friction_expansion (ρ₀ ρ₂ u₀ u₂ : ℝ) :
    HasDerivWithinAt (fun s ↦ (ρ₀ + s * ρ₂) * (u₀ + s * u₂) * |u₀ + s * u₂|)
      (ρ₂ * u₀ * |u₀| + ρ₀ * u₂ * |u₀| + ρ₀ * |u₀| * u₂) (Ici 0) 0 := by
  have hρ : HasDerivAt (fun s ↦ ρ₀ + s * ρ₂) ρ₂ 0 := by
    simpa using (hasDerivAt_const 0 ρ₀).fun_add ((hasDerivAt_id 0).mul_const ρ₂)
  have hu : HasDerivAt (fun s ↦ u₀ + s * u₂) u₂ 0 := by
    simpa using (hasDerivAt_const 0 u₀).fun_add ((hasDerivAt_id 0).mul_const u₂)
  rcases lt_trichotomy u₀ 0 with hu_neg | rfl | hu_pos
  · have hev : ∀ᶠ s in nhds (0 : ℝ),
        (ρ₀ + s * ρ₂) * (u₀ + s * u₂) * |u₀ + s * u₂| =
          -((ρ₀ + s * ρ₂) * (u₀ + s * u₂) ^ 2) := by
      filter_upwards [hu.continuousAt.eventually (gt_mem_nhds (by simpa using hu_neg))] with s hs
      rw [abs_of_neg hs]; ring
    refine (((hρ.fun_mul (hu.fun_pow 2)).neg).congr_of_eventuallyEq hev).hasDerivWithinAt
      |>.congr_deriv ?_
    simp only [zero_mul, add_zero, abs_of_neg hu_neg]; ring
  · have h_zero : (fun s : ℝ ↦ (ρ₀ + s * ρ₂) * (0 + s * u₂) * |0 + s * u₂|) =ᶠ[nhdsWithin 0 (Ici 0)]
        fun s ↦ s ^ 2 * ((ρ₀ + s * ρ₂) * (u₂ * |u₂|)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [zero_add, abs_mul, abs_of_nonneg (Set.mem_Ici.mp hs)]; ring
    have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ((ρ₀ + s * ρ₂) * (u₂ * |u₂|))) 0 0 := by
      have hd := ((hasDerivAt_id 0).pow 2).fun_mul (hρ.mul_const (u₂ * |u₂|))
      simpa using hd
    have h0w := (h0.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq h_zero (by simp)
    refine h0w.congr_deriv (by simp)
  · have hev : ∀ᶠ s in nhds (0 : ℝ),
        (ρ₀ + s * ρ₂) * (u₀ + s * u₂) * |u₀ + s * u₂| =
          (ρ₀ + s * ρ₂) * (u₀ + s * u₂) ^ 2 := by
      filter_upwards [hu.continuousAt.eventually (lt_mem_nhds (by simpa using hu_pos))] with s hs
      rw [abs_of_pos hs]; ring
    refine ((hρ.fun_mul (hu.fun_pow 2)).congr_of_eventuallyEq hev).hasDerivWithinAt
      |>.congr_deriv ?_
    simp only [zero_mul, add_zero, abs_of_pos hu_pos]; ring

/-- Scaled mass-conservation residual at `(t, x)`:
$\partial_t \rho + \partial_x (\rho u)$. -/
def scaledMassResidual (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * u t y) x

theorem scaledMassResidual_def (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaledMassResidual ρ u t x =
      deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * u t y) x := rfl

/-- Scaled momentum-balance residual at `(t, x)`:
$\partial_t (\rho u) + \partial_x (\rho u^2 + p(\rho) / \varepsilon^2) -
(-(C_\delta \kappa / (2 \varepsilon^2)) \rho u |u|)$. -/
def scaledMomentumResidual (γ Cδ κ ε : ℝ) (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ ρ s x * u s x) t +
    deriv (fun y ↦ ρ t y * u t y ^ 2 + isentropicPressure γ (ρ t y) / ε ^ 2) x -
    -(Cδ * κ / (2 * ε ^ 2)) * ρ t x * u t x * |u t x|

theorem scaledMomentumResidual_def (γ Cδ κ ε : ℝ) (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaledMomentumResidual γ Cδ κ ε ρ u t x =
      deriv (fun s ↦ ρ s x * u s x) t +
        deriv (fun y ↦ ρ t y * u t y ^ 2 + isentropicPressure γ (ρ t y) / ε ^ 2) x -
        -(Cδ * κ / (2 * ε ^ 2)) * ρ t x * u t x * |u t x| := rfl

/-- Leading-order $\mathcal{O}(\varepsilon^{-2})$ Darcy–Weisbach pressure-friction balance
$\partial_x ((\rho^{(0)})^\gamma) = -\frac{C_\delta \kappa}{2} \rho^{(0)} u^{(0)} |u^{(0)}|$. -/
def IsLeadingDarcyWeisbachBalance (γ Cδ κ : ℝ) (ρ₀ u₀ : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ isentropicPressure γ (ρ₀ p.1 x)) p.2 ∧
    deriv (fun x ↦ isentropicPressure γ (ρ₀ p.1 x)) p.2 =
      -(Cδ * κ / 2) * ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2|

@[simp, grind =]
theorem isLeadingDarcyWeisbachBalance_iff {γ Cδ κ : ℝ} {ρ₀ u₀ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsLeadingDarcyWeisbachBalance γ Cδ κ ρ₀ u₀ Ω ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ isentropicPressure γ (ρ₀ p.1 x)) p.2 ∧
        deriv (fun x ↦ isentropicPressure γ (ρ₀ p.1 x)) p.2 =
          -(Cδ * κ / 2) * ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| := Iff.rfl

/-- Leading-order $\mathcal{O}(1)$ mass conservation equation
$\partial_t \rho^{(0)} + \partial_x (\rho^{(0)} u^{(0)}) = 0$. -/
def IsLeadingMassConservation (ρ₀ u₀ : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ ρ₀ p.1 x * u₀ p.1 x) p.2 ∧
    deriv (fun t ↦ ρ₀ t p.2) p.1 + deriv (fun x ↦ ρ₀ p.1 x * u₀ p.1 x) p.2 = 0

@[simp, grind =]
theorem isLeadingMassConservation_iff {ρ₀ u₀ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsLeadingMassConservation ρ₀ u₀ Ω ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ ρ₀ p.1 x * u₀ p.1 x) p.2 ∧
        deriv (fun t ↦ ρ₀ t p.2) p.1 + deriv (fun x ↦ ρ₀ p.1 x * u₀ p.1 x) p.2 = 0 := Iff.rfl

/-- Characterization of the leading-order $\mathcal{O}(1)$ mass conservation balance via
`scaledMassResidual` converging to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_mass_residual_iff_leading {ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hρ₀_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2) p.1)
    (hρ₂_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₂ t p.2) p.1)
    (hρ₀_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ρ₀ p.1 x) p.2)
    (hρ₂_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ρ₂ p.1 x) p.2)
    (hu₀_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ u₀ p.1 x) p.2)
    (hu₂_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ u₂ p.1 x) p.2) :
    (∀ p ∈ Ω, Tendsto (fun ε : ℝ ↦ scaledMassResidual
        (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) p.1 p.2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) ↔ IsLeadingMassConservation ρ₀ u₀ Ω := by
  rw [isLeadingMassConservation_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have hdt : ∀ ε : ℝ, deriv (fun s ↦ ρ₀ s p.2 + ε ^ 2 * ρ₂ s p.2) p.1 =
      deriv (fun s ↦ ρ₀ s p.2) p.1 + ε ^ 2 * deriv (fun s ↦ ρ₂ s p.2) p.1 := fun ε ↦ by
    rw [deriv_fun_add (hρ₀_t p hp) ((hρ₂_t p hp).const_mul (ε ^ 2)),
      deriv_const_mul _ (hρ₂_t p hp)]
  have hdx : ∀ ε : ℝ, deriv (fun y ↦ (ρ₀ p.1 y + ε ^ 2 * ρ₂ p.1 y) *
        (u₀ p.1 y + ε ^ 2 * u₂ p.1 y)) p.2 =
      deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y) p.2 +
        ε ^ 2 * deriv (fun y ↦ ρ₀ p.1 y * u₂ p.1 y + ρ₂ p.1 y * u₀ p.1 y) p.2 +
        ε ^ 4 * deriv (fun y ↦ ρ₂ p.1 y * u₂ p.1 y) p.2 := fun ε ↦ by
    have h0 := (hρ₀_x p hp).fun_mul (hu₀_x p hp)
    have h2 := (((hρ₀_x p hp).fun_mul (hu₂_x p hp)).fun_add
      ((hρ₂_x p hp).fun_mul (hu₀_x p hp))).const_mul (ε ^ 2)
    have h4 := ((hρ₂_x p hp).fun_mul (hu₂_x p hp)).const_mul (ε ^ 4)
    have heq : (fun y ↦ (ρ₀ p.1 y + ε ^ 2 * ρ₂ p.1 y) * (u₀ p.1 y + ε ^ 2 * u₂ p.1 y)) =
        fun y ↦ ρ₀ p.1 y * u₀ p.1 y +
          ε ^ 2 * (ρ₀ p.1 y * u₂ p.1 y + ρ₂ p.1 y * u₀ p.1 y) +
          ε ^ 4 * (ρ₂ p.1 y * u₂ p.1 y) := by funext y; ring
    rw [heq, deriv_fun_add (h0.fun_add h2) h4, deriv_fun_add h0 h2,
      deriv_const_mul _ (((hρ₀_x p hp).fun_mul (hu₂_x p hp)).fun_add
        ((hρ₂_x p hp).fun_mul (hu₀_x p hp))),
      deriv_const_mul _ ((hρ₂_x p hp).fun_mul (hu₂_x p hp))]
  have hlim : Tendsto (fun ε : ℝ ↦ scaledMassResidual
      (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) p.1 p.2)
      (nhdsWithin 0 (Ioi 0))
      (nhds (deriv (fun s ↦ ρ₀ s p.2) p.1 + deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y) p.2)) := by
    have hpoly : Continuous (fun ε : ℝ ↦
        (deriv (fun s ↦ ρ₀ s p.2) p.1 + ε ^ 2 * deriv (fun s ↦ ρ₂ s p.2) p.1) +
        (deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y) p.2 +
          ε ^ 2 * deriv (fun y ↦ ρ₀ p.1 y * u₂ p.1 y + ρ₂ p.1 y * u₀ p.1 y) p.2 +
          ε ^ 4 * deriv (fun y ↦ ρ₂ p.1 y * u₂ p.1 y) p.2)) := by fun_prop
    have hc : Tendsto (fun ε : ℝ ↦
        (deriv (fun s ↦ ρ₀ s p.2) p.1 + ε ^ 2 * deriv (fun s ↦ ρ₂ s p.2) p.1) +
        (deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y) p.2 +
          ε ^ 2 * deriv (fun y ↦ ρ₀ p.1 y * u₂ p.1 y + ρ₂ p.1 y * u₀ p.1 y) p.2 +
          ε ^ 4 * deriv (fun y ↦ ρ₂ p.1 y * u₂ p.1 y) p.2))
        (nhdsWithin 0 (Ioi 0))
        (nhds (deriv (fun s ↦ ρ₀ s p.2) p.1 + deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y) p.2)) := by
      simpa using (hpoly.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.congr fun ε ↦ by rw [scaledMassResidual_def, hdt ε, hdx ε]
  refine ⟨fun h0 ↦ ⟨hρ₀_t p hp, (hρ₀_x p hp).fun_mul (hu₀_x p hp),
      tendsto_nhds_unique hlim h0⟩,
    fun ⟨_, _, heq⟩ ↦ heq ▸ hlim⟩

/-- Second-order $\mathcal{O}(1)$ momentum balance equation with the $\varepsilon^2$ quadratic
friction derivative term $\rho^{(0)} |u^{(0)}| u^{(2)}$. -/
def IsSecondOrderMomentumBalance (γ Cδ κ : ℝ) (ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2 * u₀ t p.2) p.1 ∧
    DifferentiableAt ℝ
      (fun x ↦ ρ₀ p.1 x * u₀ p.1 x ^ 2 + γ * ρ₀ p.1 x ^ (γ - 1) * ρ₂ p.1 x) p.2 ∧
    deriv (fun t ↦ ρ₀ t p.2 * u₀ t p.2) p.1 +
      deriv (fun x ↦ ρ₀ p.1 x * u₀ p.1 x ^ 2 + γ * ρ₀ p.1 x ^ (γ - 1) * ρ₂ p.1 x) p.2 =
      -(Cδ * κ / 2) * (ρ₂ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| +
        ρ₀ p.1 p.2 * u₂ p.1 p.2 * |u₀ p.1 p.2| +
        ρ₀ p.1 p.2 * |u₀ p.1 p.2| * u₂ p.1 p.2)

@[simp, grind =]
theorem isSecondOrderMomentumBalance_iff {γ Cδ κ : ℝ} {ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} :
    IsSecondOrderMomentumBalance γ Cδ κ ρ₀ ρ₂ u₀ u₂ Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2 * u₀ t p.2) p.1 ∧
        DifferentiableAt ℝ
          (fun x ↦ ρ₀ p.1 x * u₀ p.1 x ^ 2 + γ * ρ₀ p.1 x ^ (γ - 1) * ρ₂ p.1 x) p.2 ∧
        deriv (fun t ↦ ρ₀ t p.2 * u₀ t p.2) p.1 +
          deriv (fun x ↦ ρ₀ p.1 x * u₀ p.1 x ^ 2 + γ * ρ₀ p.1 x ^ (γ - 1) * ρ₂ p.1 x) p.2 =
          -(Cδ * κ / 2) * (ρ₂ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| +
            ρ₀ p.1 p.2 * u₂ p.1 p.2 * |u₀ p.1 p.2| +
            ρ₀ p.1 p.2 * |u₀ p.1 p.2| * u₂ p.1 p.2) := Iff.rfl

private lemma asymptotic_momentum_decomposition {γ Cδ κ t x : ℝ}
    {ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ}
    (hρ₀_pos : 0 < ρ₀ t x)
    (hρ₀_t : DifferentiableAt ℝ (fun s ↦ ρ₀ s x) t)
    (hρ₂_t : DifferentiableAt ℝ (fun s ↦ ρ₂ s x) t)
    (hu₀_t : DifferentiableAt ℝ (fun s ↦ u₀ s x) t)
    (hu₂_t : DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hρ₀_x : DifferentiableAt ℝ (fun y ↦ ρ₀ t y) x)
    (hρ₂_x : DifferentiableAt ℝ (fun y ↦ ρ₂ t y) x)
    (hu₀_x : DifferentiableAt ℝ (fun y ↦ u₀ t y) x)
    (hu₂_x : DifferentiableAt ℝ (fun y ↦ u₂ t y) x) :
    ∃ R : ℝ → ℝ,
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        scaledMomentumResidual γ Cδ κ ε
          (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) t x =
          (deriv (fun y ↦ isentropicPressure γ (ρ₀ t y)) x +
            (Cδ * κ / 2) * ρ₀ t x * u₀ t x * |u₀ t x|) / ε ^ 2 + R ε) ∧
      Tendsto R (nhdsWithin 0 (Ioi 0)) (nhds (
        deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
        deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2 + γ * ρ₀ t y ^ (γ - 1) * ρ₂ t y) x +
        (Cδ * κ / 2) * (ρ₂ t x * u₀ t x * |u₀ t x| + ρ₀ t x * u₂ t x * |u₀ t x| +
          ρ₀ t x * |u₀ t x| * u₂ t x))) := by
  let a : ℝ := ρ₀ t x; let a₂ : ℝ := ρ₂ t x
  let b : ℝ := u₀ t x; let b₂ : ℝ := u₂ t x
  let ρ₀' : ℝ := deriv (fun y ↦ ρ₀ t y) x
  let ρ₂' : ℝ := deriv (fun y ↦ ρ₂ t y) x
  have hρ₀_eps_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < a + ε ^ 2 * a₂ := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ a + ε ^ 2 * a₂) 0 :=
      continuousAt_const.add
        (((continuous_pow 2).continuousAt (x := (0 : ℝ))).mul continuousAt_const)
    have h0 : 0 < a + (0 : ℝ) ^ 2 * a₂ := by simpa [a] using hρ₀_pos
    exact (hcont.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hA : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      deriv (fun s ↦ (ρ₀ s x + ε ^ 2 * ρ₂ s x) * (u₀ s x + ε ^ 2 * u₂ s x)) t =
        deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
        ε ^ 2 * deriv (fun s ↦ ρ₀ s x * u₂ s x + ρ₂ s x * u₀ s x) t +
        ε ^ 4 * deriv (fun s ↦ ρ₂ s x * u₂ s x) t := by
    refine Eventually.of_forall fun ε ↦ ?_
    have h1 := hρ₀_t.fun_mul hu₀_t
    have h2 := ((hρ₀_t.fun_mul hu₂_t).fun_add (hρ₂_t.fun_mul hu₀_t)).const_mul (ε ^ 2)
    have h3 := (hρ₂_t.fun_mul hu₂_t).const_mul (ε ^ 4)
    have heq : (fun s ↦ (ρ₀ s x + ε ^ 2 * ρ₂ s x) * (u₀ s x + ε ^ 2 * u₂ s x)) =
        fun s ↦ ρ₀ s x * u₀ s x + ε ^ 2 * (ρ₀ s x * u₂ s x + ρ₂ s x * u₀ s x) +
          ε ^ 4 * (ρ₂ s x * u₂ s x) := by funext s; ring
    rw [heq, deriv_fun_add (h1.fun_add h2) h3, deriv_fun_add h1 h2,
      deriv_const_mul _ ((hρ₀_t.fun_mul hu₂_t).fun_add (hρ₂_t.fun_mul hu₀_t)),
      deriv_const_mul _ (hρ₂_t.fun_mul hu₂_t)]
  have hB : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      deriv (fun y ↦ (ρ₀ t y + ε ^ 2 * ρ₂ t y) * (u₀ t y + ε ^ 2 * u₂ t y) ^ 2) x =
        deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
        ε ^ 2 * deriv (fun y ↦ 2 * ρ₀ t y * u₀ t y * u₂ t y + ρ₂ t y * u₀ t y ^ 2) x +
        ε ^ 4 * deriv (fun y ↦ ρ₀ t y * u₂ t y ^ 2 + 2 * ρ₂ t y * u₀ t y * u₂ t y) x +
        ε ^ 6 * deriv (fun y ↦ ρ₂ t y * u₂ t y ^ 2) x := by
    refine Eventually.of_forall fun ε ↦ ?_
    have hd0 := hρ₀_x.fun_mul (hu₀_x.fun_pow 2)
    have hd2 := (((((hρ₀_x.const_mul 2).fun_mul hu₀_x).fun_mul hu₂_x).fun_add
      (hρ₂_x.fun_mul (hu₀_x.fun_pow 2)))).const_mul (ε ^ 2)
    have hd4 := (((hρ₀_x.fun_mul (hu₂_x.fun_pow 2)).fun_add
      (((hρ₂_x.const_mul 2).fun_mul hu₀_x).fun_mul hu₂_x))).const_mul (ε ^ 4)
    have hd6 := (hρ₂_x.fun_mul (hu₂_x.fun_pow 2)).const_mul (ε ^ 6)
    have heq : (fun y ↦ (ρ₀ t y + ε ^ 2 * ρ₂ t y) * (u₀ t y + ε ^ 2 * u₂ t y) ^ 2) =
        fun y ↦ ρ₀ t y * u₀ t y ^ 2 +
          ε ^ 2 * (2 * ρ₀ t y * u₀ t y * u₂ t y + ρ₂ t y * u₀ t y ^ 2) +
          ε ^ 4 * (ρ₀ t y * u₂ t y ^ 2 + 2 * ρ₂ t y * u₀ t y * u₂ t y) +
          ε ^ 6 * (ρ₂ t y * u₂ t y ^ 2) := by funext y; ring
    rw [heq, deriv_fun_add ((hd0.fun_add hd2).fun_add hd4) hd6, deriv_fun_add (hd0.fun_add hd2) hd4,
      deriv_fun_add hd0 hd2,
      deriv_const_mul _ (((hρ₀_x.const_mul 2).fun_mul hu₀_x).fun_mul hu₂_x |>.fun_add
        (hρ₂_x.fun_mul (hu₀_x.fun_pow 2))),
      deriv_const_mul _ ((hρ₀_x.fun_mul (hu₂_x.fun_pow 2)).fun_add
        (((hρ₂_x.const_mul 2).fun_mul hu₀_x).fun_mul hu₂_x)),
      deriv_const_mul _ (hρ₂_x.fun_mul (hu₂_x.fun_pow 2))]
  have hP0 : deriv (fun y ↦ isentropicPressure γ (ρ₀ t y)) x = γ * a ^ (γ - 1) * ρ₀' := by
    have hp0 := (hasDerivAt_isentropicPressure (γ := γ) hρ₀_pos).comp x hρ₀_x.hasDerivAt
    exact hp0.deriv
  have hP1 : deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2 + γ * ρ₀ t y ^ (γ - 1) * ρ₂ t y) x =
      deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
      (γ * (γ - 1) * a ^ (γ - 2) * a₂ * ρ₀' + γ * a ^ (γ - 1) * ρ₂') := by
    have hd_rpow : HasDerivAt (fun y ↦ ρ₀ t y ^ (γ - 1))
        ((γ - 1) * a ^ ((γ - 1) - 1) * ρ₀') x :=
      (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hρ₀_pos.ne')).comp x hρ₀_x.hasDerivAt
    have hd_term : HasDerivAt (fun y ↦ γ * ρ₀ t y ^ (γ - 1) * ρ₂ t y)
        (γ * (γ - 1) * a ^ (γ - 2) * a₂ * ρ₀' + γ * a ^ (γ - 1) * ρ₂') x := by
      have hd := (hd_rpow.const_mul γ).fun_mul hρ₂_x.hasDerivAt
      refine hd.congr_deriv ?_
      change γ * ((γ - 1) * a ^ ((γ - 1) - 1) * ρ₀') * a₂ + γ * a ^ (γ - 1) * ρ₂' =
        γ * (γ - 1) * a ^ (γ - 2) * a₂ * ρ₀' + γ * a ^ (γ - 1) * ρ₂'
      rw [show (γ - 1) - 1 = γ - 2 by ring]; ring
    rw [deriv_fun_add (hρ₀_x.fun_mul (hu₀_x.fun_pow 2)) hd_term.differentiableAt, hd_term.deriv]
  have hP_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      deriv (fun y ↦ isentropicPressure γ (ρ₀ t y + ε ^ 2 * ρ₂ t y) / ε ^ 2) x =
        deriv (fun y ↦ isentropicPressure γ (ρ₀ t y)) x / ε ^ 2 +
        (γ * (a + ε ^ 2 * a₂) ^ (γ - 1) - γ * a ^ (γ - 1)) / ε ^ 2 * ρ₀' +
        γ * (a + ε ^ 2 * a₂) ^ (γ - 1) * ρ₂' := by
    filter_upwards [hρ₀_eps_pos, self_mem_nhdsWithin] with ε hε_pos hε_gt
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_gt).ne'
    have hd_sum : HasDerivAt (fun y ↦ ρ₀ t y + ε ^ 2 * ρ₂ t y) (ρ₀' + ε ^ 2 * ρ₂') x :=
      hρ₀_x.hasDerivAt.fun_add (hρ₂_x.hasDerivAt.const_mul (ε ^ 2))
    have hd_p : HasDerivAt (fun y ↦ isentropicPressure γ (ρ₀ t y + ε ^ 2 * ρ₂ t y))
        (isentropicPressureDeriv γ (a + ε ^ 2 * a₂) * (ρ₀' + ε ^ 2 * ρ₂')) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_isentropicPressure (γ := γ) hε_pos).comp x hd_sum
    have hd_div := hd_p.div_const (ε ^ 2)
    rw [hd_div.deriv, isentropicPressureDeriv_def, hP0]
    field_simp [hε_ne]; ring
  have hBx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      deriv (fun y ↦ (ρ₀ t y + ε ^ 2 * ρ₂ t y) * (u₀ t y + ε ^ 2 * u₂ t y) ^ 2 +
          isentropicPressure γ (ρ₀ t y + ε ^ 2 * ρ₂ t y) / ε ^ 2) x =
        deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
        ε ^ 2 * deriv (fun y ↦ 2 * ρ₀ t y * u₀ t y * u₂ t y + ρ₂ t y * u₀ t y ^ 2) x +
        ε ^ 4 * deriv (fun y ↦ ρ₀ t y * u₂ t y ^ 2 + 2 * ρ₂ t y * u₀ t y * u₂ t y) x +
        ε ^ 6 * deriv (fun y ↦ ρ₂ t y * u₂ t y ^ 2) x +
        (deriv (fun y ↦ isentropicPressure γ (ρ₀ t y)) x / ε ^ 2 +
        (γ * (a + ε ^ 2 * a₂) ^ (γ - 1) - γ * a ^ (γ - 1)) / ε ^ 2 * ρ₀' +
        γ * (a + ε ^ 2 * a₂) ^ (γ - 1) * ρ₂') := by
    filter_upwards [hρ₀_eps_pos, hB, hP_eps] with ε hε_pos hB_eq hP_eq
    have hd_vel := (hρ₀_x.fun_add (hρ₂_x.const_mul (ε ^ 2))).fun_mul
      ((hu₀_x.fun_add (hu₂_x.const_mul (ε ^ 2))).fun_pow 2)
    have hd_p : DifferentiableAt ℝ
        (fun y ↦ isentropicPressure γ (ρ₀ t y + ε ^ 2 * ρ₂ t y) / ε ^ 2) x := by
      have hp := (hasDerivAt_isentropicPressure (γ := γ) hε_pos).comp x
        (hρ₀_x.hasDerivAt.fun_add (hρ₂_x.hasDerivAt.const_mul (ε ^ 2)))
      exact (hp.div_const (ε ^ 2)).differentiableAt
    rw [deriv_fun_add hd_vel hd_p, hB_eq, hP_eq]
  let fricTerm : ℝ → ℝ := fun ε ↦
    ((Cδ * κ / 2) * ((a + ε ^ 2 * a₂) * (b + ε ^ 2 * b₂) * |b + ε ^ 2 * b₂| -
      a * b * |b|)) / ε ^ 2
  let R : ℝ → ℝ := fun ε ↦
    deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
      ε ^ 2 * deriv (fun s ↦ ρ₀ s x * u₂ s x + ρ₂ s x * u₀ s x) t +
      ε ^ 4 * deriv (fun s ↦ ρ₂ s x * u₂ s x) t +
      (deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
        ε ^ 2 * deriv (fun y ↦ 2 * ρ₀ t y * u₀ t y * u₂ t y + ρ₂ t y * u₀ t y ^ 2) x +
        ε ^ 4 * deriv (fun y ↦ ρ₀ t y * u₂ t y ^ 2 + 2 * ρ₂ t y * u₀ t y * u₂ t y) x +
        ε ^ 6 * deriv (fun y ↦ ρ₂ t y * u₂ t y ^ 2) x +
        (γ * (a + ε ^ 2 * a₂) ^ (γ - 1) - γ * a ^ (γ - 1)) / ε ^ 2 * ρ₀' +
        γ * (a + ε ^ 2 * a₂) ^ (γ - 1) * ρ₂') +
      fricTerm ε
  refine ⟨R, ?_, ?_⟩
  · filter_upwards [hA, hBx, self_mem_nhdsWithin] with ε hA_eq hBx_eq hε_gt
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_gt).ne'
    rw [scaledMomentumResidual_def, hA_eq, hBx_eq]
    dsimp only [R, fricTerm, a, a₂, b, b₂]
    field_simp [hε_ne]; ring
  · have hε2_nhds := tendsto_sq_nhdsWithin_Ioi
    have hpow_d : HasDerivAt (fun s ↦ γ * (a + s * a₂) ^ (γ - 1))
        (γ * (γ - 1) * a ^ (γ - 2) * a₂) 0 := by
      have hl : HasDerivAt (fun s ↦ a + s * a₂) a₂ 0 := by
        simpa using (hasDerivAt_const 0 a).fun_add ((hasDerivAt_id 0).mul_const a₂)
      have ha0 : a + 0 * a₂ ≠ 0 := by simpa [a] using hρ₀_pos.ne'
      have hd := ((Real.hasDerivAt_rpow_const (x := a + 0 * a₂) (p := γ - 1)
        (Or.inl ha0)).comp 0 hl).const_mul γ
      refine hd.congr_deriv ?_
      simp only [zero_mul, add_zero, show (γ - 1) - 1 = γ - 2 by ring]; ring
    have hpow_slope :
        Tendsto (fun ε : ℝ ↦ (γ * (a + ε ^ 2 * a₂) ^ (γ - 1) - γ * a ^ (γ - 1)) / ε ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds (γ * (γ - 1) * a ^ (γ - 2) * a₂)) := by
      have hs := hpow_d.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
      refine (hs.comp hε2_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp only [Function.comp_def, zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul]
    have hpow_val : Tendsto (fun ε : ℝ ↦ γ * (a + ε ^ 2 * a₂) ^ (γ - 1) * ρ₂')
        (nhdsWithin 0 (Ioi 0)) (nhds (γ * a ^ (γ - 1) * ρ₂')) := by
      have ha_ne : a ≠ 0 := by simpa [a] using hρ₀_pos.ne'
      have hc : ContinuousAt (fun ε : ℝ ↦ γ * (a + ε ^ 2 * a₂) ^ (γ - 1) * ρ₂') 0 :=
        (((continuousAt_const.add
          (((continuous_pow 2).continuousAt (x := (0 : ℝ))).mul continuousAt_const)).rpow
          continuousAt_const (Or.inl (by simpa using ha_ne))).const_mul γ).mul continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hfric : Tendsto fricTerm (nhdsWithin 0 (Ioi 0))
        (nhds ((Cδ * κ / 2) * (a₂ * b * |b| + a * b₂ * |b| + a * |b| * b₂))) := by
      have hfd := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_friction_expansion a a₂ b b₂)
      have hfd_gt : Tendsto
          (fun s : ℝ ↦ ((a + s * a₂) * (b + s * b₂) * |b + s * b₂| - a * b * |b|) / s)
          (nhdsWithin 0 (Ioi 0)) (nhds (a₂ * b * |b| + a * b₂ * |b| + a * |b| * b₂)) := by
        have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 (Ici 0 \ {0}) :=
          nhdsWithin_mono 0 fun _ hx ↦ ⟨(Set.mem_Ioi.mp hx).le, (Set.mem_Ioi.mp hx).ne'⟩
        exact (hfd.mono_left hsub).congr' (by
          filter_upwards [self_mem_nhdsWithin] with s _
          simp only [slope_def_field, sub_zero, zero_mul, add_zero, div_eq_inv_mul])
      have hcomp := (hfd_gt.comp hε2_nhds).const_mul (Cδ * κ / 2)
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _; dsimp [Function.comp_def, fricTerm]; ring
    have hpoly1 : Tendsto (fun ε : ℝ ↦ deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
          ε ^ 2 * deriv (fun s ↦ ρ₀ s x * u₂ s x + ρ₂ s x * u₀ s x) t +
          ε ^ 4 * deriv (fun s ↦ ρ₂ s x * u₂ s x) t)
        (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun s ↦ ρ₀ s x * u₀ s x) t)) := by
      have hc : Continuous (fun ε : ℝ ↦ deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
          ε ^ 2 * deriv (fun s ↦ ρ₀ s x * u₂ s x + ρ₂ s x * u₀ s x) t +
          ε ^ 4 * deriv (fun s ↦ ρ₂ s x * u₂ s x) t) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hpoly2 : Tendsto (fun ε : ℝ ↦ deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
          ε ^ 2 * deriv (fun y ↦ 2 * ρ₀ t y * u₀ t y * u₂ t y + ρ₂ t y * u₀ t y ^ 2) x +
          ε ^ 4 * deriv (fun y ↦ ρ₀ t y * u₂ t y ^ 2 + 2 * ρ₂ t y * u₀ t y * u₂ t y) x +
          ε ^ 6 * deriv (fun y ↦ ρ₂ t y * u₂ t y ^ 2) x)
        (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x)) := by
      have hc : Continuous (fun ε : ℝ ↦ deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
          ε ^ 2 * deriv (fun y ↦ 2 * ρ₀ t y * u₀ t y * u₂ t y + ρ₂ t y * u₀ t y ^ 2) x +
          ε ^ 4 * deriv (fun y ↦ ρ₀ t y * u₂ t y ^ 2 + 2 * ρ₂ t y * u₀ t y * u₂ t y) x +
          ε ^ 6 * deriv (fun y ↦ ρ₂ t y * u₂ t y ^ 2) x) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_sum := (hpoly1.add ((hpoly2.add (hpow_slope.mul_const ρ₀')).add hpow_val)).add hfric
    have htarget : deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
        ((deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2) x +
          γ * (γ - 1) * a ^ (γ - 2) * a₂ * ρ₀') + γ * a ^ (γ - 1) * ρ₂') +
        (Cδ * κ / 2) * (a₂ * b * |b| + a * b₂ * |b| + a * |b| * b₂) =
        deriv (fun s ↦ ρ₀ s x * u₀ s x) t +
        deriv (fun y ↦ ρ₀ t y * u₀ t y ^ 2 + γ * ρ₀ t y ^ (γ - 1) * ρ₂ t y) x +
        (Cδ * κ / 2) * (ρ₂ t x * u₀ t x * |u₀ t x| + ρ₀ t x * u₂ t x * |u₀ t x| +
          ρ₀ t x * |u₀ t x| * u₂ t x) := by
      rw [hP1]; simp only [a, a₂, b, b₂, ρ₀', ρ₂']; ring
    rw [htarget] at hlim_sum
    exact hlim_sum

/-- Characterization of the leading-order $\mathcal{O}(\varepsilon^{-2})$ Darcy–Weisbach balance
via $\varepsilon^2 \cdot \mathrm{residual} \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_mul_sq_momentum_residual_iff_leading {γ Cδ κ : ℝ}
    {ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hρ₀_pos : ∀ p ∈ Ω, 0 < ρ₀ p.1 p.2)
    (hρ₀_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2) p.1)
    (hρ₂_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₂ t p.2) p.1)
    (hu₀_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ u₀ t p.2) p.1)
    (hu₂_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ u₂ t p.2) p.1)
    (hρ₀_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ρ₀ p.1 x) p.2)
    (hρ₂_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ρ₂ p.1 x) p.2)
    (hu₀_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ u₀ p.1 x) p.2)
    (hu₂_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ u₂ p.1 x) p.2) :
    (∀ p ∈ Ω, Tendsto (fun ε ↦ ε ^ 2 * scaledMomentumResidual γ Cδ κ ε
        (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) p.1 p.2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) ↔ IsLeadingDarcyWeisbachBalance γ Cδ κ ρ₀ u₀ Ω := by
  rw [isLeadingDarcyWeisbachBalance_iff]
  refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨R, hR_eq, hR_lim⟩ := asymptotic_momentum_decomposition (γ := γ) (Cδ := Cδ) (κ := κ)
    (hρ₀_pos p hp) (hρ₀_t p hp) (hρ₂_t p hp) (hu₀_t p hp) (hu₂_t p hp)
    (hρ₀_x p hp) (hρ₂_x p hp) (hu₀_x p hp) (hu₂_x p hp)
  have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ ↦ ε ^ 2 * scaledMomentumResidual γ Cδ κ ε
      (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) p.1 p.2)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun y ↦ isentropicPressure γ (ρ₀ p.1 y)) p.2 +
        (Cδ * κ / 2) * ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2|)) := by
    let c₀ := deriv (fun y ↦ isentropicPressure γ (ρ₀ p.1 y)) p.2 +
      (Cδ * κ / 2) * ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2|
    have hlim := (tendsto_const_nhds (x := c₀)).add (hε2.mul hR_lim)
    rw [zero_mul, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hR_eq, self_mem_nhdsWithin] with ε hε_eq hε_gt
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_gt).ne'
    rw [hε_eq]; dsimp only [c₀]; field_simp [hε_ne]
  have hdp : DifferentiableAt ℝ (fun y ↦ isentropicPressure γ (ρ₀ p.1 y)) p.2 :=
    ((hasDerivAt_isentropicPressure (γ := γ) (hρ₀_pos p hp)).comp p.2
      (hρ₀_x p hp).hasDerivAt).differentiableAt
  refine ⟨fun h0 ↦ ⟨hdp, by linarith [tendsto_nhds_unique hprod h0]⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  have heq0 : deriv (fun y ↦ isentropicPressure γ (ρ₀ p.1 y)) p.2 +
      (Cδ * κ / 2) * ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| = 0 := by linarith
  rwa [heq0] at hprod

/-- Characterization of the $\mathcal{O}(1)$ second-order momentum balance (with the
$\rho^{(0)} |u^{(0)}| u^{(2)}$ friction derivative) under `IsLeadingDarcyWeisbachBalance`. -/
theorem tendsto_momentum_residual_iff_secondOrder {γ Cδ κ : ℝ}
    {ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hlead : IsLeadingDarcyWeisbachBalance γ Cδ κ ρ₀ u₀ Ω) (hρ₀_pos : ∀ p ∈ Ω, 0 < ρ₀ p.1 p.2)
    (hρ₀_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₀ t p.2) p.1)
    (hρ₂_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ρ₂ t p.2) p.1)
    (hu₀_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ u₀ t p.2) p.1)
    (hu₂_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ u₂ t p.2) p.1)
    (hρ₀_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ρ₀ p.1 x) p.2)
    (hρ₂_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ρ₂ p.1 x) p.2)
    (hu₀_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ u₀ p.1 x) p.2)
    (hu₂_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ u₂ p.1 x) p.2) :
    (∀ p ∈ Ω, Tendsto (fun ε ↦ scaledMomentumResidual γ Cδ κ ε
        (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) p.1 p.2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) ↔ IsSecondOrderMomentumBalance γ Cδ κ ρ₀ ρ₂ u₀ u₂ Ω := by
  rw [isSecondOrderMomentumBalance_iff]; refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨R, hR_eq, hR_lim⟩ := asymptotic_momentum_decomposition (γ := γ) (Cδ := Cδ) (κ := κ)
    (hρ₀_pos p hp) (hρ₀_t p hp) (hρ₂_t p hp) (hu₀_t p hp) (hu₂_t p hp)
    (hρ₀_x p hp) (hρ₂_x p hp) (hu₀_x p hp) (hu₂_x p hp)
  have hL0 : deriv (fun y ↦ isentropicPressure γ (ρ₀ p.1 y)) p.2 +
      (Cδ * κ / 2) * ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| = 0 := by linarith [(hlead p hp).2]
  have hres_lim : Tendsto (fun ε ↦ scaledMomentumResidual γ Cδ κ ε
      (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) p.1 p.2)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun s ↦ ρ₀ s p.2 * u₀ s p.2) p.1 +
        deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y ^ 2 + γ * ρ₀ p.1 y ^ (γ - 1) * ρ₂ p.1 y) p.2 +
        (Cδ * κ / 2) * (ρ₂ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| +
          ρ₀ p.1 p.2 * u₂ p.1 p.2 * |u₀ p.1 p.2| +
          ρ₀ p.1 p.2 * |u₀ p.1 p.2| * u₂ p.1 p.2))) := hR_lim.congr' (by
    filter_upwards [hR_eq] with ε hε_eq; rw [hL0, zero_div, zero_add] at hε_eq; exact hε_eq.symm)
  have hdt := (hρ₀_t p hp).fun_mul (hu₀_t p hp)
  have hdx : DifferentiableAt ℝ
      (fun x ↦ ρ₀ p.1 x * u₀ p.1 x ^ 2 + γ * ρ₀ p.1 x ^ (γ - 1) * ρ₂ p.1 x) p.2 := by
    have hrpow := ((Real.hasDerivAt_rpow_const (p := γ - 1)
      (Or.inl (hρ₀_pos p hp).ne')).comp p.2 (hρ₀_x p hp).hasDerivAt).differentiableAt
    rw [Function.comp_def] at hrpow
    exact ((hρ₀_x p hp).fun_mul ((hu₀_x p hp).fun_pow 2)).fun_add
      ((hrpow.const_mul γ).fun_mul (hρ₂_x p hp))
  refine ⟨fun h0 ↦ ⟨hdt, hdx, by linarith [tendsto_nhds_unique hres_lim h0]⟩, fun ⟨_, _, heq⟩ ↦ ?_⟩
  have hsum0 : deriv (fun s ↦ ρ₀ s p.2 * u₀ s p.2) p.1 +
      deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y ^ 2 + γ * ρ₀ p.1 y ^ (γ - 1) * ρ₂ p.1 y) p.2 +
      (Cδ * κ / 2) * (ρ₂ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| +
        ρ₀ p.1 p.2 * u₂ p.1 p.2 * |u₀ p.1 p.2| +
        ρ₀ p.1 p.2 * |u₀ p.1 p.2| * u₂ p.1 p.2) = 0 := by linarith
  rwa [hsum0] at hres_lim

/-- Same-sign agreement ($u_0 u_2 \ge 0$) between $\rho_0 u_0 |u_2|$ and $\rho_0 |u_0| u_2$ in the
second-order friction expansion. -/
theorem secondOrder_friction_eq_verbatim_of_mul_nonneg {Cδ κ ρ₀ ρ₂ u₀ u₂ : ℝ}
    (hsign : 0 ≤ u₀ * u₂) :
    -(Cδ * κ / 2) * (ρ₂ * u₀ * |u₀| + ρ₀ * u₂ * |u₀| + ρ₀ * u₀ * |u₂|) =
      -(Cδ * κ / 2) * (ρ₂ * u₀ * |u₀| + ρ₀ * u₂ * |u₀| + ρ₀ * |u₀| * u₂) := by
  have habs : u₀ * |u₂| = |u₀| * u₂ := by
    rcases le_or_gt 0 u₀ with hu₀ | hu₀
    · rcases eq_or_lt_of_le hu₀ with rfl | hu₀_pos
      · simp
      · rw [abs_of_pos hu₀_pos, abs_of_nonneg (nonneg_of_mul_nonneg_right hsign hu₀_pos)]
    · rw [abs_of_neg hu₀, abs_of_nonpos (nonpos_of_mul_nonneg_right hsign hu₀)]; ring
  rw [mul_assoc ρ₀ u₀ |u₂|, mul_assoc ρ₀ |u₀| u₂, habs]

/-- Exact smooth positive strictly subsonic traveling-wave solution family ($\gamma = 5/3$,
$C_\delta = 1 > 0$, $\kappa = 1 > 0$) of `IsScaledPipeEulerSolution` on
$\Omega = (-1, 1) \times (-1, 1)$ satisfying `IsAdmissibleSubsonicState`,
`IsStrictlySubsonicState`, and all asymptotic balances with $u^{(0)} = 1/2 > 0$ and
$u^{(2)} = -1/2 < 0$, where replacing $\rho^{(0)} |u^{(0)}| u^{(2)}$ by
$\rho^{(0)} u^{(0)} |u^{(2)}|$ creates the positive residual discrepancy
$-C_\delta \kappa \rho^{(0)} u^{(0)} u^{(2)} = 1/4$ at $(0, 0)$. -/
theorem exists_subsonic_verbatim_secondOrder_friction_discrepancy :
    ∃ (γ Cδ κ : ℝ) (ρ u : ℝ → ℝ → ℝ → ℝ) (ρ₀ ρ₂ u₀ u₂ : ℝ → ℝ → ℝ)
      (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ),
      γ = 5 / 3 ∧ 0 < Cδ ∧ 0 < κ ∧ IsOpen Ω ∧ p ∈ Ω ∧
      0 < ρ₀ p.1 p.2 ∧ 0 < u₀ p.1 p.2 ∧ u₂ p.1 p.2 < 0 ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1,
        IsScaledPipeEulerSolution γ Cδ κ ε (ρ ε) (u ε) Ω ∧
        ∀ q ∈ Ω, IsAdmissibleSubsonicState γ ε (ρ ε q.1 q.2) (u ε q.1 q.2) ∧
          IsStrictlySubsonicState γ ε (ρ ε q.1 q.2) (u ε q.1 q.2)) ∧
      (∀ q ∈ Ω,
        Tendsto (fun ε ↦ (ρ ε q.1 q.2 - (ρ₀ q.1 q.2 + ε ^ 2 * ρ₂ q.1 q.2)) / ε ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        ∀ ε, u ε q.1 q.2 = u₀ q.1 q.2 + ε ^ 2 * u₂ q.1 q.2) ∧
      IsLeadingDarcyWeisbachBalance γ Cδ κ ρ₀ u₀ Ω ∧
      IsLeadingMassConservation ρ₀ u₀ Ω ∧
      IsSecondOrderMomentumBalance γ Cδ κ ρ₀ ρ₂ u₀ u₂ Ω ∧
      (∀ q ∈ Ω,
        Tendsto (fun ε ↦ scaledMassResidual
          (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) q.1 q.2 /
            ε ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ scaledMomentumResidual γ Cδ κ ε
          (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y) (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) q.1 q.2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
      deriv (fun s ↦ ρ₀ s p.2 * u₀ s p.2) p.1 +
        deriv (fun y ↦ ρ₀ p.1 y * u₀ p.1 y ^ 2 + γ * ρ₀ p.1 y ^ (γ - 1) * ρ₂ p.1 y) p.2 -
        (-(Cδ * κ / 2) * (ρ₂ p.1 p.2 * u₀ p.1 p.2 * |u₀ p.1 p.2| +
          ρ₀ p.1 p.2 * u₂ p.1 p.2 * |u₀ p.1 p.2| + ρ₀ p.1 p.2 * u₀ p.1 p.2 * |u₂ p.1 p.2|)) =
        -Cδ * κ * ρ₀ p.1 p.2 * u₀ p.1 p.2 * u₂ p.1 p.2 ∧
      -Cδ * κ * ρ₀ p.1 p.2 * u₀ p.1 p.2 * u₂ p.1 p.2 = 1 / 4 := by
  let Ω : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let B : ℝ → ℝ := fun ε ↦ (1 - ε ^ 2) / 2
  let ϕ : ℝ → ℝ → ℝ → ℝ := fun ε t x ↦
    1 + (1 / 5 : ℝ) * B ε ^ 3 * t - (1 / 5 : ℝ) * B ε ^ 2 * x
  let ρ : ℝ → ℝ → ℝ → ℝ := fun ε t x ↦ ϕ ε t x ^ (3 / 2 : ℝ)
  let u : ℝ → ℝ → ℝ → ℝ := fun ε _ _ ↦ B ε
  let ϕ₀ : ℝ → ℝ → ℝ := fun t x ↦ 1 + (1 / 40 : ℝ) * t - (1 / 20 : ℝ) * x
  let ϕ₂ : ℝ → ℝ → ℝ := fun t x ↦ -(3 / 40 : ℝ) * t + (1 / 10 : ℝ) * x
  let ρ₀ : ℝ → ℝ → ℝ := fun t x ↦ ϕ₀ t x ^ (3 / 2 : ℝ)
  let ρ₂ : ℝ → ℝ → ℝ := fun t x ↦ (3 / 2 : ℝ) * ϕ₀ t x ^ (1 / 2 : ℝ) * ϕ₂ t x
  let u₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let u₂ : ℝ → ℝ → ℝ := fun _ _ ↦ -(1 / 2)
  have hB : ∀ ε ∈ Ioo (0 : ℝ) 1, 0 < B ε ∧ B ε < 1 / 2 := fun ε hε ↦ by
    have hsq0 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
    have hsq1 : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
    exact ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
  have hϕ_gt : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ω, (37 / 40 : ℝ) < ϕ ε q.1 q.2 := fun ε hε q hq ↦ by
    obtain ⟨hb0, hb1⟩ := hB ε hε
    have hb2_0 : 0 < B ε ^ 2 := sq_pos_of_pos hb0
    have hb2_1 : B ε ^ 2 < 1 / 4 := by nlinarith
    have hb3_0 : 0 < B ε ^ 3 := pow_pos hb0 3
    have hb3_1 : B ε ^ 3 < 1 / 8 := by nlinarith
    have ht : -(1 / 8 : ℝ) < B ε ^ 3 * q.1 := by nlinarith [hq.1.1]
    have hx : B ε ^ 2 * q.2 < 1 / 4 := by nlinarith [hq.2.2]
    dsimp [ϕ]; linarith
  have hϕ₀_gt : ∀ q ∈ Ω, (37 / 40 : ℝ) < ϕ₀ q.1 q.2 := fun q hq ↦ by
    dsimp [ϕ₀]; linarith [hq.1.1, hq.2.2]
  have hϕ₀_pos : ∀ q ∈ Ω, 0 < ϕ₀ q.1 q.2 := fun q hq ↦ by linarith [hϕ₀_gt q hq]
  have hrpow_p : ∀ z : ℝ, 0 < z →
      isentropicPressureDeriv (5 / 3) (z ^ (3 / 2 : ℝ)) = (5 / 3 : ℝ) * z := fun z hz ↦ by
    rw [isentropicPressureDeriv_def, ← Real.rpow_mul hz.le,
      show (3 / 2 : ℝ) * (5 / 3 - 1) = 1 by norm_num, Real.rpow_one]
  have hmul_half : ∀ z : ℝ, 0 < z → z * z ^ (1 / 2 : ℝ) = z ^ (3 / 2 : ℝ) := fun z hz ↦ by
    calc z * z ^ (1 / 2 : ℝ) = z ^ (1 : ℝ) * z ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = z ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hz]; norm_num
  have hϕ₀_t : ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ ϕ₀ s q.2) (1 / 40 : ℝ) q.1 := fun q ↦
    (((hasDerivAt_const q.1 (1 : ℝ)).fun_add
      ((hasDerivAt_id q.1).const_mul (1 / 40 : ℝ))).fun_sub
      (hasDerivAt_const q.1 ((1 / 20 : ℝ) * q.2))).congr_deriv (by ring)
  have hϕ₀_x : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ ϕ₀ q.1 y) (-(1 / 20 : ℝ)) q.2 := fun q ↦
    ((hasDerivAt_const q.2 (1 + (1 / 40 : ℝ) * q.1)).fun_sub
      ((hasDerivAt_id q.2).const_mul (1 / 20 : ℝ))).congr_deriv (by ring)
  have hϕ₂_t : ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ ϕ₂ s q.2) (-(3 / 40 : ℝ)) q.1 := fun q ↦
    (((hasDerivAt_id q.1).const_mul (-(3 / 40 : ℝ))).fun_add
      (hasDerivAt_const q.1 ((1 / 10 : ℝ) * q.2))).congr_deriv (by ring)
  have hϕ₂_x : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ ϕ₂ q.1 y) (1 / 10 : ℝ) q.2 := fun q ↦
    ((hasDerivAt_const q.2 (-(3 / 40 : ℝ) * q.1)).fun_add
      ((hasDerivAt_id q.2).const_mul (1 / 10 : ℝ))).congr_deriv (by ring)
  have hρ₀_t : ∀ q ∈ Ω,
      HasDerivAt (fun s ↦ ρ₀ s q.2) ((3 / 80 : ℝ) * ϕ₀ q.1 q.2 ^ (1 / 2 : ℝ)) q.1 :=
    fun q hq ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
        (Or.inl (hϕ₀_pos q hq).ne')).comp q.1 (hϕ₀_t q)
      rw [Function.comp_def] at hd
      exact hd.congr_deriv (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
  have hρ₀_x : ∀ q ∈ Ω,
      HasDerivAt (fun y ↦ ρ₀ q.1 y) (-(3 / 40 : ℝ) * ϕ₀ q.1 q.2 ^ (1 / 2 : ℝ)) q.2 :=
    fun q hq ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
        (Or.inl (hϕ₀_pos q hq).ne')).comp q.2 (hϕ₀_x q)
      rw [Function.comp_def] at hd
      exact hd.congr_deriv (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
  have hρ₂_t : ∀ q ∈ Ω, HasDerivAt (fun s ↦ ρ₂ s q.2)
      ((3 / 160 : ℝ) * ϕ₀ q.1 q.2 ^ (-(1 / 2 : ℝ)) * ϕ₂ q.1 q.2 -
        (9 / 80 : ℝ) * ϕ₀ q.1 q.2 ^ (1 / 2 : ℝ)) q.1 := fun q hq ↦ by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (hϕ₀_pos q hq).ne')).comp q.1 (hϕ₀_t q)
    rw [Function.comp_def] at hr
    exact (((hr.const_mul (3 / 2 : ℝ)).fun_mul (hϕ₂_t q))).congr_deriv
      (by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]; ring)
  have hρ₂_x : ∀ q ∈ Ω, HasDerivAt (fun y ↦ ρ₂ q.1 y)
      (-(3 / 80 : ℝ) * ϕ₀ q.1 q.2 ^ (-(1 / 2 : ℝ)) * ϕ₂ q.1 q.2 +
        (3 / 20 : ℝ) * ϕ₀ q.1 q.2 ^ (1 / 2 : ℝ)) q.2 := fun q hq ↦ by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (hϕ₀_pos q hq).ne')).comp q.2 (hϕ₀_x q)
    rw [Function.comp_def] at hr
    exact (((hr.const_mul (3 / 2 : ℝ)).fun_mul (hϕ₂_x q))).congr_deriv
      (by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]; ring)
  have hlead : IsLeadingDarcyWeisbachBalance (5 / 3) 1 1 ρ₀ u₀ Ω := fun q hq ↦ by
    have hρ_pos : 0 < ρ₀ q.1 q.2 := Real.rpow_pos_of_pos (hϕ₀_pos q hq) _
    have hd_p := (hasDerivAt_isentropicPressure (γ := 5 / 3) hρ_pos).comp q.2 (hρ₀_x q hq)
    rw [Function.comp_def] at hd_p
    refine ⟨hd_p.differentiableAt, ?_⟩
    rw [hd_p.deriv, hrpow_p _ (hϕ₀_pos q hq)]
    dsimp [ρ₀, u₀]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linear_combination -(1 / 8 : ℝ) * hmul_half (ϕ₀ q.1 q.2) (hϕ₀_pos q hq)
  have hmass : IsLeadingMassConservation ρ₀ u₀ Ω := fun q hq ↦ by
    have hd_x := (hρ₀_x q hq).mul_const (1 / 2 : ℝ)
    exact ⟨(hρ₀_t q hq).differentiableAt, hd_x.differentiableAt,
      by rw [(hρ₀_t q hq).deriv, hd_x.deriv]; ring⟩
  have hsec : IsSecondOrderMomentumBalance (5 / 3) 1 1 ρ₀ ρ₂ u₀ u₂ Ω := fun q hq ↦ by
    have hd_t := (hρ₀_t q hq).mul_const (1 / 2 : ℝ)
    have hconv1 := (hρ₀_x q hq).mul_const ((1 / 2 : ℝ) ^ 2)
    have hp2_eq : (fun y ↦ (5 / 3 : ℝ) * ρ₀ q.1 y ^ ((5 / 3 : ℝ) - 1) * ρ₂ q.1 y) =ᶠ[nhds q.2]
        fun y ↦ (5 / 2 : ℝ) * ρ₀ q.1 y * ϕ₂ q.1 y := by
      filter_upwards [Ioo_mem_nhds hq.2.1 hq.2.2] with y hy
      have hpos_y : 0 < ϕ₀ q.1 y := hϕ₀_pos (q.1, y) ⟨hq.1, hy⟩
      have hr1 : ρ₀ q.1 y ^ ((5 / 3 : ℝ) - 1) = ϕ₀ q.1 y := by
        dsimp [ρ₀]
        rw [← Real.rpow_mul hpos_y.le, show (3 / 2 : ℝ) * (5 / 3 - 1) = 1 by norm_num,
          Real.rpow_one]
      rw [hr1]
      dsimp [ρ₀, ρ₂]
      linear_combination (5 / 2 : ℝ) * ϕ₂ q.1 y * hmul_half (ϕ₀ q.1 y) hpos_y
    have hconv2 := (((hρ₀_x q hq).const_mul (5 / 2 : ℝ)).fun_mul (hϕ₂_x q)).congr_of_eventuallyEq
      hp2_eq
    have hd_x := hconv1.fun_add hconv2
    refine ⟨hd_t.differentiableAt, hd_x.differentiableAt, ?_⟩
    rw [hd_t.deriv, hd_x.deriv]
    dsimp [ρ₀, ρ₂, u₀, u₂]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hp_mem : ((0 : ℝ), (0 : ℝ)) ∈ Ω := ⟨by norm_num, by norm_num⟩
  have hρ00 : ρ₀ 0 0 = 1 := by dsimp [ρ₀, ϕ₀]; norm_num
  have hρ20 : ρ₂ 0 0 = 0 := by dsimp [ρ₂, ϕ₀, ϕ₂]; norm_num
  have hu00 : u₀ 0 0 = 1 / 2 := rfl
  have hu20 : u₂ 0 0 = -(1 / 2 : ℝ) := rfl
  refine ⟨5 / 3, 1, 1, ρ, u, ρ₀, ρ₂, u₀, u₂, Ω, (0, 0), rfl, one_pos, one_pos,
    isOpen_Ioo.prod isOpen_Ioo, hp_mem,
    by dsimp; rw [hρ00]; norm_num, by dsimp; rw [hu00]; norm_num, by dsimp; rw [hu20]; norm_num,
    ?_, ?_, hlead, hmass, hsec, ?_, ?_, by dsimp; rw [hρ00, hu00, hu20]; norm_num⟩
  · intro ε hε
    obtain ⟨hb0, hb1⟩ := hB ε hε
    refine ⟨?_, ?_⟩
    · intro q hq
      have hϕ_pos : 0 < ϕ ε q.1 q.2 := by linarith [hϕ_gt ε hε q hq]
      have hρ_pos : 0 < ρ ε q.1 q.2 := Real.rpow_pos_of_pos hϕ_pos _
      have hd_ϕ_t : HasDerivAt (fun s ↦ ϕ ε s q.2) ((1 / 5 : ℝ) * B ε ^ 3) q.1 :=
        (((hasDerivAt_const q.1 (1 : ℝ)).fun_add
          ((hasDerivAt_id q.1).const_mul ((1 / 5 : ℝ) * B ε ^ 3))).fun_sub
          (hasDerivAt_const q.1 ((1 / 5 : ℝ) * B ε ^ 2 * q.2))).congr_deriv (by ring)
      have hd_ϕ_x : HasDerivAt (fun y ↦ ϕ ε q.1 y) (-(1 / 5 : ℝ) * B ε ^ 2) q.2 :=
        ((hasDerivAt_const q.2 (1 + (1 / 5 : ℝ) * B ε ^ 3 * q.1)).fun_sub
          ((hasDerivAt_id q.2).const_mul ((1 / 5 : ℝ) * B ε ^ 2))).congr_deriv (by ring)
      have hd_t : HasDerivAt (fun s ↦ ρ ε s q.2)
          ((3 / 10 : ℝ) * B ε ^ 3 * ϕ ε q.1 q.2 ^ (1 / 2 : ℝ)) q.1 := by
        have hr := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
          (Or.inl hϕ_pos.ne')).comp q.1 hd_ϕ_t
        rw [Function.comp_def] at hr
        exact hr.congr_deriv (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
      have hd_x : HasDerivAt (fun y ↦ ρ ε q.1 y)
          (-(3 / 10 : ℝ) * B ε ^ 2 * ϕ ε q.1 q.2 ^ (1 / 2 : ℝ)) q.2 := by
        have hr := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
          (Or.inl hϕ_pos.ne')).comp q.2 hd_ϕ_x
        rw [Function.comp_def] at hr
        exact hr.congr_deriv (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
      have hd_ρu_x := hd_x.mul_const (B ε)
      have hd_ρu_t := hd_t.mul_const (B ε)
      have hd_p_raw := (hasDerivAt_isentropicPressure (γ := 5 / 3) hρ_pos).comp q.2 hd_x
      rw [Function.comp_def] at hd_p_raw
      have hd_flux_x := (hd_x.mul_const (B ε ^ 2)).fun_add (hd_p_raw.div_const (ε ^ 2))
      refine ⟨hd_t.differentiableAt, hd_ρu_x.differentiableAt, hd_ρu_t.differentiableAt,
        hd_flux_x.differentiableAt, by rw [hd_t.deriv, hd_ρu_x.deriv]; ring, ?_⟩
      rw [hd_ρu_t.deriv, hd_flux_x.deriv, hrpow_p _ hϕ_pos]
      change (3 / 10 : ℝ) * B ε ^ 3 * ϕ ε q.1 q.2 ^ (1 / 2 : ℝ) * B ε +
          (-(3 / 10 : ℝ) * B ε ^ 2 * ϕ ε q.1 q.2 ^ (1 / 2 : ℝ) * B ε ^ 2 +
            (5 / 3 : ℝ) * ϕ ε q.1 q.2 *
              (-(3 / 10 : ℝ) * B ε ^ 2 * ϕ ε q.1 q.2 ^ (1 / 2 : ℝ)) / ε ^ 2) =
        -(1 * 1 / (2 * ε ^ 2)) * ϕ ε q.1 q.2 ^ (3 / 2 : ℝ) * B ε * |B ε|
      rw [abs_of_pos hb0, ← hmul_half (ϕ ε q.1 q.2) hϕ_pos]
      field_simp [hε.1.ne']; ring
    · intro q hq
      have hϕ_q := hϕ_gt ε hε q hq
      have hϕ_pos : 0 < ϕ ε q.1 q.2 := by linarith
      have hρ_pos : 0 < ρ ε q.1 q.2 := Real.rpow_pos_of_pos hϕ_pos _
      have hp'_gt : 1 < isentropicPressureDeriv (5 / 3) (ρ ε q.1 q.2) := by
        rw [hrpow_p _ hϕ_pos]; linarith
      have hc_gt : 1 < isentropicSoundSpeed (5 / 3) ε (ρ ε q.1 q.2) := by
        rw [isentropicSoundSpeed_eq_sqrt_div, lt_div_iff₀ hε.1]
        have h1 : 1 * ε < 1 := by linarith [hε.2]
        exact h1.trans (by rwa [Real.lt_sqrt zero_le_one, one_pow])
      refine ⟨⟨hρ_pos, hb0.le, ?_⟩, ⟨hρ_pos, ?_⟩⟩
      · dsimp [u]; linarith
      · dsimp [u]; rw [abs_of_pos hb0]; linarith
  · intro q hq
    refine ⟨?_, fun ε ↦ by dsimp [u, B, u₀, u₂]; ring⟩
    let g : ℝ → ℝ := fun s ↦
      1 + (1 / 5 : ℝ) * ((1 - s) / 2) ^ 3 * q.1 - (1 / 5 : ℝ) * ((1 - s) / 2) ^ 2 * q.2
    have hg0 : g 0 = ϕ₀ q.1 q.2 := by dsimp [g, ϕ₀]; ring
    have hbs : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(1 / 2 : ℝ)) 0 :=
      (((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id 0)).div_const 2).congr_deriv
        (by norm_num)
    have hgd : HasDerivAt g (ϕ₂ q.1 q.2) 0 :=
      (((hasDerivAt_const 0 (1 : ℝ)).fun_add
        (((hbs.pow 3).const_mul (1 / 5 : ℝ)).mul_const q.1)).fun_sub
        (((hbs.pow 2).const_mul (1 / 5 : ℝ)).mul_const q.2)).congr_deriv
          (by dsimp [ϕ₂]; ring)
    have hfd : HasDerivAt (fun s ↦ g s ^ (3 / 2 : ℝ)) (ρ₂ q.1 q.2) 0 := by
      have hr := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
        (Or.inl (hg0 ▸ (hϕ₀_pos q hq).ne'))).comp 0 hgd
      rw [Function.comp_def] at hr
      exact hr.congr_deriv (by rw [hg0, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num])
    have hslope : Tendsto (fun s : ℝ ↦ (g s ^ (3 / 2 : ℝ) - ρ₀ q.1 q.2) / s)
        (nhdsWithin 0 (Ioi 0)) (nhds (ρ₂ q.1 q.2)) := by
      have hd := hfd.tendsto_slope_zero
      refine (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      dsimp [ρ₀]
      rw [← hg0]
      simp only [zero_add, div_eq_inv_mul]
    have hcomp := (hslope.comp tendsto_sq_nhdsWithin_Ioi).sub
      (tendsto_const_nhds (x := ρ₂ q.1 q.2))
    rw [sub_self] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
    dsimp only [Function.comp_def, ρ, ϕ, B, g]
    field_simp [hε_ne]; ring
  · intro q hq
    refine ⟨?_, ?_⟩
    · have hmass_ε : ∀ ε : ℝ, ε ≠ 0 →
          scaledMassResidual (fun s y ↦ ρ₀ s y + ε ^ 2 * ρ₂ s y)
            (fun s y ↦ u₀ s y + ε ^ 2 * u₂ s y) q.1 q.2 / ε ^ 2 =
            ε ^ 2 * (-(1 / 2 : ℝ) * deriv (fun y ↦ ρ₂ q.1 y) q.2) := fun ε hε ↦ by
        have hdt := (hρ₀_t q hq).fun_add ((hρ₂_t q hq).const_mul (ε ^ 2))
        have hdx0 := (hρ₀_x q hq).mul_const (1 / 2 - ε ^ 2 / 2)
        have hdx2 := ((hρ₂_x q hq).const_mul (ε ^ 2)).mul_const (1 / 2 - ε ^ 2 / 2)
        have hdx : HasDerivAt (fun y ↦ (ρ₀ q.1 y + ε ^ 2 * ρ₂ q.1 y) *
            (u₀ q.1 y + ε ^ 2 * u₂ q.1 y))
            ((-(3 / 40 : ℝ) * ϕ₀ q.1 q.2 ^ (1 / 2 : ℝ)) * (1 / 2 - ε ^ 2 / 2) +
              ε ^ 2 * (-(3 / 80 : ℝ) * ϕ₀ q.1 q.2 ^ (-(1 / 2 : ℝ)) * ϕ₂ q.1 q.2 +
                (3 / 20 : ℝ) * ϕ₀ q.1 q.2 ^ (1 / 2 : ℝ)) * (1 / 2 - ε ^ 2 / 2)) q.2 := by
          have heq : (fun y ↦ (ρ₀ q.1 y + ε ^ 2 * ρ₂ q.1 y) * (u₀ q.1 y + ε ^ 2 * u₂ q.1 y)) =
              fun y ↦ ρ₀ q.1 y * (1 / 2 - ε ^ 2 / 2) +
                (ε ^ 2 * ρ₂ q.1 y) * (1 / 2 - ε ^ 2 / 2) := by
            funext y; dsimp [u₀, u₂]; ring
          rw [heq]
          exact hdx0.fun_add hdx2
        rw [scaledMassResidual_def, hdt.deriv, hdx.deriv, (hρ₂_x q hq).deriv]
        field_simp [hε]; ring
      have hc : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (-(1 / 2 : ℝ) * deriv (fun y ↦ ρ₂ q.1 y) q.2))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (0 ^ 2)) :=
          ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hm := h0.mul_const (-(1 / 2 : ℝ) * deriv (fun y ↦ ρ₂ q.1 y) q.2)
        rwa [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hm
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hmass_ε ε (Set.mem_Ioi.mp hε).ne').symm
    · exact ((tendsto_momentum_residual_iff_secondOrder hlead
        (fun r hr ↦ Real.rpow_pos_of_pos (hϕ₀_pos r hr) _)
        (fun r hr ↦ (hρ₀_t r hr).differentiableAt)
        (fun r hr ↦ (hρ₂_t r hr).differentiableAt)
        (fun _ _ ↦ differentiableAt_const _)
        (fun _ _ ↦ differentiableAt_const _)
        (fun r hr ↦ (hρ₀_x r hr).differentiableAt)
        (fun r hr ↦ (hρ₂_x r hr).differentiableAt)
        (fun _ _ ↦ differentiableAt_const _)
        (fun _ _ ↦ differentiableAt_const _)).mpr hsec) q hq
  · have hsec0 := (hsec (0, 0) hp_mem).2.2; dsimp only at hsec0 ⊢
    rw [hu00, hu20] at hsec0 ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsec0 ⊢
    rw [abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]; linarith

end AsymptoticExpansion

end ConservationLaw.PipeNetwork
