module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16746.StaggeredGrid

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Modal Macro-Micro Scheme: Asymptotic Preservation and Linear Energy Stability

Formalizes the fully discrete modal macro-micro scheme, its asymptotic-preserving diffusion limit
(`theorem:APLin`), its linear energy-stability analysis (`theorem:LinMacMicEnStab`), local and
global mass conservation, and a reusable step-level energy dissipation lemma for dynamical
low-rank integrators from Section 3 and Appendix A of `arXiv:2402.16746`.

## Main declarations

- `faceAvg`, `IsNonlinearModalMacMicStep`, `IsNonlinearModalMacMicStepLiteral`: fully discrete
  nonlinear modal macro-micro step (`eq:FDLMM`) and literal `Ψ`-inside-`δ⁰` variant.
- `nonlinearModalMacMic_eq_diffusion_at_zero`, `tendsto_nonlinearModalMacMic_diffusion_limit`
  (`theorem:APLin`): exact `ε = 0` discrete diffusion equivalence and `ε → 0` convergence.
- `nonlinearPsi_placement_erratum_counterexample`: counterexample showing literal placement of
  `Ψ` inside `δ⁰` (`main.tex:355`) alters the diffusion limit.
- `IsLinearModalMacMicStep`, `SatisfiesCFL`, `modalEnergy`: linearized modal macro-micro scheme
  (`eq:LinMacMicsys`), hybrid kinetic/parabolic CFL condition (`eq:CFLCond`), and discrete energy.
- `linearModalEnergy_step_le`: reusable energy-dissipation lemma shared with low-rank BUG schemes.
- `linearModalMacMic_energy_stable` (`theorem:LinMacMicEnStab`): discrete energy dissipation.
- `linearModalMacMic_local_mass_conservation`, `linearModalMacMic_global_mass_conservation`:
  discrete mass balance laws.

## Source correspondence

- `main.tex`, Section 3.1 (`eq:FDLMM`, `\label{theorem:APLin}`),
  Section 3.2 (`eq:LinMacMicsys`, `\label{theorem:LinMacMicEnStab}`, `\label{eq:CFLCond}`), and
  Appendix A (`eq:Thm1Eq1`–`eq:Thm1Eq26`).

## Source discrepancies

- In `eq:FDLMMmic` (`main.tex:355`), `Ψ^n_{i+1/2}` is written inside
  `δ⁰(a c Ψ^n_{i+1/2} T^n_{i+1/2})` rather than outside `δ⁰` as in `eq:eq5` (`main.tex:381`) and
  the continuous system (`main.tex:155, 198`); `nonlinearPsi_placement_erratum_counterexample`
  records the discrepancy.
-/

public section

namespace Papers.arxiv_2402_16746

open scoped Matrix
open Filter

/-! ### 1. Nonlinear Modal Macro-Micro Scheme and Asymptotic Preservation (`theorem:APLin`) -/

/-- Interface arithmetic average `(u_{i+1} + u_i) / 2` on the periodic staggered grid. -/
noncomputable def faceAvg {Nx : ℕ} [NeZero Nx] (u : Fin Nx → ℝ) (i : Fin Nx) : ℝ :=
  (u (i + 1) + u i) / 2

/-- Definitional expansion of `faceAvg`. -/
theorem faceAvg_def {Nx : ℕ} [NeZero Nx] (u : Fin Nx → ℝ) :
    faceAvg u = fun i ↦ (u (i + 1) + u i) / 2 := (rfl)

/-- `@[simp]` evaluation of `faceAvg`. -/
@[simp] theorem faceAvg_apply {Nx : ℕ} [NeZero Nx] (u : Fin Nx → ℝ) (i : Fin Nx) :
    faceAvg u i = (u (i + 1) + u i) / 2 := (rfl)

/-- Corrected fully discrete nonlinear modal macro-micro scheme `eq:FDLMM` (`main.tex:350-360`
and `eq:eq5` at `main.tex:381`, with `Ψ^n_{i+1/2}` multiplying `δ⁰ T^n_{i+1/2}`). -/
def IsNonlinearModalMacMicStep (N Nx : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ) (g₀ g₁ : Fin Nx → Fin N → ℝ) : Prop :=
  (∀ i : Fin Nx,
    (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
      (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i) ∧
  (∀ i : Fin Nx,
    (ε ^ 2 / c) • (dt⁻¹ • (g₁ i - g₀ i)) + ε • advecOp N dx g₀ i +
      (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) •
        momentCouplingVec N = (-σaf i) • g₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)

/-- Definitional expansion of `IsNonlinearModalMacMicStep`. -/
theorem isNonlinearModalMacMicStep_def (N Nx : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ) (g₀ g₁ : Fin Nx → Fin N → ℝ) :
    IsNonlinearModalMacMicStep N Nx a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ Ψ g₀ g₁ ↔
      (∀ i : Fin Nx,
        (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
          (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i) ∧
      (∀ i : Fin Nx,
        (ε ^ 2 / c) • (dt⁻¹ • (g₁ i - g₀ i)) + ε • advecOp N dx g₀ i +
          (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) •
            momentCouplingVec N = (-σaf i) • g₁ i) ∧
      (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) :=
  Iff.rfl

/-- Literal `main.tex:355` discretization with `Ψ^n` inside `δ⁰(a c Ψ^n T^n + ε² h^n)`. -/
def IsNonlinearModalMacMicStepLiteral (N Nx : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ) (g₀ g₁ : Fin Nx → Fin N → ℝ) : Prop :=
  (∀ i : Fin Nx,
    (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
      (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i) ∧
  (∀ i : Fin Nx,
    (ε ^ 2 / c) • (dt⁻¹ • (g₁ i - g₀ i)) + ε • advecOp N dx g₀ i +
      deltaZero dx (fun j ↦ a * c * Ψ j * T₀ j + ε ^ 2 * h₀ j) i •
        momentCouplingVec N = (-σaf i) • g₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)

private lemma momentCouplingVec_dot_diffZero {N Nx : ℕ} [NeZero Nx] (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) :
    momentCouplingVec N ⬝ᵥ diffZero dx g i =
      dx⁻¹ * (momentCouplingVec N ⬝ᵥ g i - momentCouplingVec N ⬝ᵥ g (i - 1)) := by
  rw [diffZero_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]

private lemma momentCouplingVec_dot_self_eq (N : ℕ) [NeZero N] :
    momentCouplingVec N ⬝ᵥ momentCouplingVec N = 2 / 3 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  subst hm
  rw [dotProduct, Fin.sum_univ_succ]
  have h0 : momentCouplingVec (m + 1) 0 * momentCouplingVec (m + 1) 0 = 2 / 3 := by
    simp only [momentCouplingVec_apply, Fin.val_zero, ↓reduceIte]
    rw [← sq, legendreNorm_sq, legendreNormSq_one]
  have hr : ∑ j : Fin m, momentCouplingVec (m + 1) j.succ * momentCouplingVec (m + 1) j.succ =
      0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [momentCouplingVec_apply]
  rw [h0, hr, add_zero]

private lemma diffusionStencil_eq_of_moments {N Nx : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt : ℝ} (hcν : c_ν ≠ 0) (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ T₁ h₁ Ψ : Fin Nx → ℝ} {g₁ : Fin Nx → Fin N → ℝ}
    (hσaf : ∀ i, σaf i ≠ 0)
    (hmes : ∀ i, a * (2 / c_ν) * σac i * Ψ i * h₁ i +
      (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i)
    (hmic : ∀ i, (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) •
      momentCouplingVec N = (-σaf i) • g₁ i)
    (hmac : ∀ i, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) (i : Fin Nx) :
    (1 + 2 * a * Ψ i / c_ν) * ((T₁ i - T₀ i) / dt) =
      (2 * a * c / (3 * c_ν)) *
        (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
          (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
  have hg_dot : ∀ j : Fin Nx,
      momentCouplingVec N ⬝ᵥ g₁ j =
        -(2 / 3 : ℝ) * (faceAvg Ψ j / σaf j) * (a * c * ((T₀ (j + 1) - T₀ j) / dx)) := by
    intro j
    have h1 := congrArg (fun v ↦ momentCouplingVec N ⬝ᵥ v) (hmic j)
    simp only [dotProduct_smul, smul_eq_mul, momentCouplingVec_dot_self_eq] at h1
    have hσj := hσaf j
    have hmul : momentCouplingVec N ⬝ᵥ g₁ j =
        -(2 / 3 : ℝ) * (faceAvg Ψ j * deltaZero dx (fun k ↦ a * c * T₀ k) j) / σaf j := by
      field_simp [hσj] at h1 ⊢
      linarith
    rw [hmul, deltaZero_apply, smul_eq_mul]
    ring_nf
  have hmes_i := hmes i
  have hlhs : (1 + 2 * a * Ψ i / c_ν) * (σac i * h₁ i) =
      -(1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) := by
    have : a * (2 / c_ν) * σac i * Ψ i * h₁ i + σac i * h₁ i =
        (1 + 2 * a * Ψ i / c_ν) * (σac i * h₁ i) := by ring
    linarith [hmes_i]
  have hmac_mul : T₁ i - T₀ i = ((2 / c_ν) * σac i * h₁ i) * dt := (div_eq_iff hdt).mp (hmac i)
  have hlhs2 : (1 + 2 * a * Ψ i / c_ν) * ((T₁ i - T₀ i) / dt) =
      -(1 / c_ν) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) := by
    rw [hmac_mul, mul_div_cancel_right₀ _ hdt]
    calc (1 + 2 * a * Ψ i / c_ν) * (2 / c_ν * σac i * h₁ i)
        = (2 / c_ν) * ((1 + 2 * a * Ψ i / c_ν) * (σac i * h₁ i)) := by ring
      _ = (2 / c_ν) * (-(1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i)) := by rw [hlhs]
      _ = -(1 / c_ν) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) := by ring
  rw [hlhs2, momentCouplingVec_dot_diffZero, hg_dot i, hg_dot (i - 1), sub_add_cancel]
  field_simp [hcν, hdx]
  ring

/-- **Theorem 1 (`theorem:APLin`, exact `ε = 0` limit)**: at `ε = 0` (`N ≥ 1`), the nonlinear
modal macro-micro scheme `IsNonlinearModalMacMicStep` reduces identically to the centered-in-space,
explicit-Euler discretization of the limiting nonlinear diffusion equation (`main.tex:397`). -/
theorem nonlinearModalMacMic_eq_diffusion_at_zero {N Nx : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt : ℝ} (hcν : c_ν ≠ 0) (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ} {g₀ g₁ : Fin Nx → Fin N → ℝ}
    (hσaf : ∀ i, σaf i ≠ 0)
    (hstep : IsNonlinearModalMacMicStep N Nx a c c_ν 0 dx dt σac σaf T₀ h₀ T₁ h₁ Ψ g₀ g₁) :
    ∀ i : Fin Nx,
      (1 + 2 * a * Ψ i / c_ν) * ((T₁ i - T₀ i) / dt) =
        (2 * a * c / (3 * c_ν)) *
          (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
            (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
  rcases hstep with ⟨hmes, hmic, hmac⟩
  have hmes0 : ∀ i, a * (2 / c_ν) * σac i * Ψ i * h₁ i +
      (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i := by
    intro i; simpa using hmes i
  have hmic0 : ∀ i, (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) •
      momentCouplingVec N = (-σaf i) • g₁ i := by
    intro i; simpa using hmic i
  exact diffusionStencil_eq_of_moments hcν hdx hdt hσaf hmes0 hmic0 hmac

/-- **Theorem 1 (`theorem:APLin`, `ε → 0` asymptotic convergence)**: for any family of solutions
`(T₁ ε, h₁ ε, g₁ ε)` satisfying `IsNonlinearModalMacMicStep` near `ε = 0` with `0 < σac`, `0 < σaf`,
`0 < 1 + 2 a Ψ / c_ν`, `0 < c, c_ν, dx, dt`, the temperature tendency converges as `ε → 0` to
the exact discrete diffusion equation (`main.tex:397`). -/
theorem tendsto_nonlinearModalMacMic_diffusion_limit {N Nx : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt : ℝ} (hc : 0 < c) (hcν : 0 < c_ν) (hdx : 0 < dx) (hdt : 0 < dt)
    {σac σaf T₀ h₀ Ψ : Fin Nx → ℝ} {g₀ : Fin Nx → Fin N → ℝ}
    (hσac : ∀ i, 0 < σac i) (hσaf : ∀ i, 0 < σaf i)
    (hden : ∀ i, 0 < 1 + 2 * a * Ψ i / c_ν)
    {T₁ h₁ : ℝ → Fin Nx → ℝ} {g₁ : ℝ → Fin Nx → Fin N → ℝ}
    (hstep : ∀ᶠ ε in nhds (0 : ℝ),
      IsNonlinearModalMacMicStep N Nx a c c_ν ε dx dt σac σaf T₀ h₀ (T₁ ε) (h₁ ε) Ψ g₀ (g₁ ε)) :
    ∀ i : Fin Nx,
      Tendsto (fun ε ↦ (1 + 2 * a * Ψ i / c_ν) * ((T₁ ε i - T₀ i) / dt)) (nhds 0)
        (nhds ((2 * a * c / (3 * c_ν)) *
          (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
            (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2))) := by
  have hg_lim : ∀ i : Fin Nx, Tendsto (fun ε ↦ momentCouplingVec N ⬝ᵥ g₁ ε i) (nhds 0)
      (nhds (-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) * (a * c * ((T₀ (i + 1) - T₀ i) / dx)))) := by
    intro i
    have hmic_ev : ∀ᶠ ε in nhds (0 : ℝ),
        momentCouplingVec N ⬝ᵥ g₁ ε i =
          -(ε ^ 2 / (c * dt) * (momentCouplingVec N ⬝ᵥ g₁ ε i - momentCouplingVec N ⬝ᵥ g₀ i) +
            ε * (momentCouplingVec N ⬝ᵥ advecOp N dx g₀ i) +
            (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) *
              (2 / 3 : ℝ)) / σaf i := by
      refine hstep.mono fun ε hε ↦ ?_
      have hmi := hε.2.1 i
      have hdot := congrArg (fun v ↦ momentCouplingVec N ⬝ᵥ v) hmi
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, momentCouplingVec_dot_self_eq]
        at hdot
      have hσi := (hσaf i).ne'
      have hsub : momentCouplingVec N ⬝ᵥ (g₁ ε i - g₀ i) =
          momentCouplingVec N ⬝ᵥ g₁ ε i - momentCouplingVec N ⬝ᵥ g₀ i := dotProduct_sub _ _ _
      rw [hsub] at hdot
      field_simp [hσi, hc.ne', hdt.ne'] at hdot ⊢
      linarith
    have hev_sol : ∀ᶠ ε in nhds (0 : ℝ),
        momentCouplingVec N ⬝ᵥ g₁ ε i =
          ((ε ^ 2 / (c * dt)) * (momentCouplingVec N ⬝ᵥ g₀ i) -
            ε * (momentCouplingVec N ⬝ᵥ advecOp N dx g₀ i) -
            (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) *
              (2 / 3 : ℝ)) / (ε ^ 2 / (c * dt) + σaf i) := by
      refine hmic_ev.mono fun ε hε ↦ ?_
      have hσpos : 0 < ε ^ 2 / (c * dt) + σaf i := add_pos_of_nonneg_of_pos
        (div_nonneg (sq_nonneg _) (mul_pos hc hdt).le) (hσaf i)
      have hσpos2 : 0 < ε ^ 2 + c * dt * σaf i := add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (mul_pos hc hdt) (hσaf i))
      have hσi := (hσaf i).ne'
      field_simp [hσpos.ne', hσpos2.ne', hσi, hc.ne', hdt.ne'] at hε ⊢
      linarith
    have hnum : Tendsto (fun ε : ℝ ↦
        (ε ^ 2 / (c * dt)) * (momentCouplingVec N ⬝ᵥ g₀ i) -
          ε * (momentCouplingVec N ⬝ᵥ advecOp N dx g₀ i) -
          (faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) *
            (2 / 3 : ℝ)) (nhds 0)
        (nhds (-(faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) * (2 / 3 : ℝ))) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := tendsto_id
      have ht := (((hid.pow 2).div_const (c * dt)).mul_const
          (momentCouplingVec N ⬝ᵥ g₀ i)).sub
        (hid.mul_const (momentCouplingVec N ⬝ᵥ advecOp N dx g₀ i))
      have hsrc :=
        ((tendsto_const_nhds (x := faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i)).add
          ((hid.pow 2).mul_const (deltaZero dx h₀ i))).mul_const (2 / 3 : ℝ)
      simpa using ht.sub hsrc
    have hden_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (c * dt) + σaf i) (nhds 0) (nhds (σaf i)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := tendsto_id
      simpa using ((hid.pow 2).div_const (c * dt)).add (tendsto_const_nhds (x := σaf i))
    have hfrac := (hnum.div hden_lim (hσaf i).ne').congr' (hev_sol.mono fun _ h ↦ h.symm)
    have heq_target : (-(faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) * (2 / 3 : ℝ)) /
          σaf i =
        -(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) * (a * c * ((T₀ (i + 1) - T₀ i) / dx)) := by
      rw [deltaZero_apply, smul_eq_mul]; ring
    rwa [heq_target] at hfrac
  have hdz_lim : ∀ i : Fin Nx,
      Tendsto (fun ε ↦ momentCouplingVec N ⬝ᵥ diffZero dx (g₁ ε) i) (nhds 0)
        (nhds (dx⁻¹ * ((-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) *
            (a * c * ((T₀ (i + 1) - T₀ i) / dx))) -
          (-(2 / 3 : ℝ) * (faceAvg Ψ (i - 1) / σaf (i - 1)) *
            (a * c * ((T₀ i - T₀ (i - 1)) / dx)))))) := by
    intro i
    have hfun : (fun ε ↦ momentCouplingVec N ⬝ᵥ diffZero dx (g₁ ε) i) =
        fun ε ↦ dx⁻¹ * (momentCouplingVec N ⬝ᵥ g₁ ε i - momentCouplingVec N ⬝ᵥ g₁ ε (i - 1)) := by
      ext ε; exact momentCouplingVec_dot_diffZero dx (g₁ ε) i
    rw [hfun]
    have hs := (hg_lim i).sub (hg_lim (i - 1))
    rw [sub_add_cancel] at hs
    exact hs.const_mul dx⁻¹
  intro i
  have hh_lim : Tendsto (fun ε ↦ σac i * h₁ ε i) (nhds 0)
      (nhds (-(1 / 2 : ℝ) * (dx⁻¹ * ((-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) *
          (a * c * ((T₀ (i + 1) - T₀ i) / dx))) -
        (-(2 / 3 : ℝ) * (faceAvg Ψ (i - 1) / σaf (i - 1)) *
          (a * c * ((T₀ i - T₀ (i - 1)) / dx))))) / (1 + 2 * a * Ψ i / c_ν))) := by
    have hev_h : ∀ᶠ ε in nhds (0 : ℝ),
        σac i * h₁ ε i =
          ((ε ^ 2 / (c * dt)) * h₀ i -
            (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (g₁ ε) i)) /
            (ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν)) := by
      refine hstep.mono fun ε hε ↦ ?_
      have hme := hε.1 i
      have hpos : 0 < ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν) :=
        add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (mul_pos (mul_pos hc hdt) (hσac i)).le)
          (hden i)
      have hden_pos : 0 < c_ν + 2 * a * Ψ i := by
        have h1 : 0 < c_ν * (1 + 2 * a * Ψ i / c_ν) := mul_pos hcν (hden i)
        have h2 : c_ν * (1 + 2 * a * Ψ i / c_ν) = c_ν + 2 * a * Ψ i := by
          field_simp [hcν.ne']
        linarith
      have hpos2 : 0 < ε ^ 2 * c_ν + c * dt * σac i * (c_ν + 2 * a * Ψ i) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hcν.le)
          (mul_pos (mul_pos (mul_pos hc hdt) (hσac i)) hden_pos)
      have hpos2' : ε ^ 2 * c_ν + c * dt * σac i * (c_ν + a * 2 * Ψ i) ≠ 0 := by
        have : ε ^ 2 * c_ν + c * dt * σac i * (c_ν + a * 2 * Ψ i) =
            ε ^ 2 * c_ν + c * dt * σac i * (c_ν + 2 * a * Ψ i) := by ring
        linarith
      field_simp [hpos.ne', hpos2', (hσac i).ne', hc.ne', hcν.ne', hdt.ne'] at hme ⊢
      linarith
    have hnum : Tendsto (fun ε : ℝ ↦
        (ε ^ 2 / (c * dt)) * h₀ i -
          (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (g₁ ε) i)) (nhds 0)
        (nhds (-(1 / 2 : ℝ) * (dx⁻¹ * ((-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) *
            (a * c * ((T₀ (i + 1) - T₀ i) / dx))) -
          (-(2 / 3 : ℝ) * (faceAvg Ψ (i - 1) / σaf (i - 1)) *
            (a * c * ((T₀ i - T₀ (i - 1)) / dx))))))) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := tendsto_id
      have ht := (((hid.pow 2).div_const (c * dt)).mul_const (h₀ i)).sub
        ((hdz_lim i).const_mul (1 / 2 : ℝ))
      simpa using ht
    have hden_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν))
        (nhds 0) (nhds (1 + 2 * a * Ψ i / c_ν)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := tendsto_id
      simpa using ((hid.pow 2).div_const (c * dt * σac i)).add
        (tendsto_const_nhds (x := 1 + 2 * a * Ψ i / c_ν))
    exact (hnum.div hden_lim (hden i).ne').congr' (hev_h.mono fun _ h ↦ h.symm)
  have hev_T : ∀ᶠ ε in nhds (0 : ℝ),
      (1 + 2 * a * Ψ i / c_ν) * ((T₁ ε i - T₀ i) / dt) =
        (1 + 2 * a * Ψ i / c_ν) * (2 / c_ν) * (σac i * h₁ ε i) := by
    refine hstep.mono fun ε hε ↦ ?_
    rw [hε.2.2 i]; ring
  have hTlim := (hh_lim.const_mul ((1 + 2 * a * Ψ i / c_ν) * (2 / c_ν))).congr'
    (hev_T.mono fun _ h ↦ h.symm)
  have htarget_eq : (1 + 2 * a * Ψ i / c_ν) * (2 / c_ν) *
        (-(1 / 2 : ℝ) * (dx⁻¹ * ((-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) *
            (a * c * ((T₀ (i + 1) - T₀ i) / dx))) -
          (-(2 / 3 : ℝ) * (faceAvg Ψ (i - 1) / σaf (i - 1)) *
            (a * c * ((T₀ i - T₀ (i - 1)) / dx))))) / (1 + 2 * a * Ψ i / c_ν)) =
      (2 * a * c / (3 * c_ν)) *
        (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
          (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
    have hdne := (hden i).ne'
    let X := dx⁻¹ * ((-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) *
        (a * c * ((T₀ (i + 1) - T₀ i) / dx))) -
      (-(2 / 3 : ℝ) * (faceAvg Ψ (i - 1) / σaf (i - 1)) *
        (a * c * ((T₀ i - T₀ (i - 1)) / dx))))
    calc (1 + 2 * a * Ψ i / c_ν) * (2 / c_ν) * (-(1 / 2 : ℝ) * X / (1 + 2 * a * Ψ i / c_ν))
        = ((1 + 2 * a * Ψ i / c_ν) / (1 + 2 * a * Ψ i / c_ν)) * (2 / c_ν) *
            (-(1 / 2 : ℝ) * X) := by ring
      _ = -(1 / c_ν) * X := by rw [div_self hdne]; ring
      _ = (2 * a * c / (3 * c_ν)) *
            (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
              (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
          dsimp only [X]; field_simp [hcν.ne', hdx.ne']; ring
  rwa [htarget_eq] at hTlim

/-- **Counterexample to literal `Ψ` placement inside `δ⁰` (`main.tex:355`)**:
for `N = 1`, `Nx = 3`, unit parameters `a = c = c_ν = dx = dt = σ = 1`, `T₀ = ![1, 2, 0]`,
`Ψ = ![4, 32, 0]`, the literal `ε = 0` system yields `(1 + 2 Ψ_0) (T₁_0 - T₀_0) = 112 / 3`,
whereas the limiting diffusion stencil `eq:APLin` (`main.tex:397`) equals `32 / 3`. -/
theorem nonlinearPsi_placement_erratum_counterexample :
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let Ψ : Fin 3 → ℝ := ![4, 32, 0]
    let σ : Fin 3 → ℝ := ![1, 1, 1]
    let h₀ : Fin 3 → ℝ := 0
    let g₀ : Fin 3 → Fin 1 → ℝ := 0
    let g₁ : Fin 3 → Fin 1 → ℝ := fun i ↦ -(deltaZero 1 (fun j ↦ Ψ j * T₀ j) i) •
      momentCouplingVec 1
    let h₁ : Fin 3 → ℝ := fun i ↦
      -(1 / 2 : ℝ) * (momentCouplingVec 1 ⬝ᵥ diffZero 1 g₁ i) / (1 + 2 * Ψ i)
    let T₁ : Fin 3 → ℝ := fun i ↦ T₀ i + 2 * σ i * h₁ i
    IsNonlinearModalMacMicStepLiteral 1 3 1 1 1 0 1 1 σ σ T₀ h₀ T₁ h₁ Ψ g₀ g₁ ∧
    (1 + 2 * 1 * Ψ 0 / 1) * ((T₁ 0 - T₀ 0) / 1) ≠
      (2 * 1 * 1 / (3 * 1)) *
        (((faceAvg Ψ 0 / σ 0) * (T₀ (0 + 1) - T₀ 0) -
          (faceAvg Ψ (0 - 1) / σ (0 - 1)) * (T₀ 0 - T₀ (0 - 1))) / 1 ^ 2) := by
  intro T₀ Ψ σ h₀ g₀ g₁ h₁ T₁
  have hΨ_pos : ∀ i : Fin 3, 1 + 2 * Ψ i ≠ 0 := by
    intro i; fin_cases i <;> simp [Ψ] <;> norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hhi := hΨ_pos i
    have hσi : σ i = 1 := by fin_cases i <;> rfl
    simp only [zero_pow two_ne_zero, zero_mul, zero_add, one_mul, div_one, hσi, mul_one]
    dsimp only [h₁]
    field_simp [hhi]
    linarith
  · intro i
    have hσi : σ i = 1 := by fin_cases i <;> rfl
    simp only [zero_pow two_ne_zero, zero_div, zero_smul, zero_add, zero_mul, add_zero, one_mul,
      hσi, g₁]
    rw [neg_smul, one_smul, neg_smul, neg_neg]
  · intro i
    simp only [T₁, div_one, add_sub_cancel_left]
  · have hT_lhs : (1 + 2 * 1 * Ψ 0 / 1) * ((T₁ 0 - T₀ 0) / 1) = (112 / 3 : ℝ) := by
      have hgdot : ∀ j : Fin 3, momentCouplingVec 1 ⬝ᵥ g₁ j =
          -(2 / 3 : ℝ) * deltaZero 1 (fun k ↦ Ψ k * T₀ k) j := by
        intro j
        simp only [g₁, dotProduct_smul, smul_eq_mul, momentCouplingVec_dot_self_eq]
        ring
      have hlhs : (1 + 2 * 1 * Ψ 0 / 1) * ((T₁ 0 - T₀ 0) / 1) =
          -(momentCouplingVec 1 ⬝ᵥ diffZero 1 g₁ 0) := by
        have h0 : σ 0 = 1 := rfl
        have hpos0 := hΨ_pos 0
        simp only [T₁, h₁, h0, div_one, add_sub_cancel_left, mul_one]
        field_simp [hpos0]
      rw [hlhs, momentCouplingVec_dot_diffZero, hgdot 0, hgdot (0 - 1)]
      have h01 : (0 : Fin 3) + 1 = 1 := by decide
      have hm1 : (0 : Fin 3) - 1 = 2 := by decide
      have hm2 : (2 : Fin 3) + 1 = 0 := by decide
      simp only [deltaZero_apply, h01, hm1, hm2, smul_eq_mul, inv_one, one_mul, Ψ, T₀]
      norm_num
    have h_rhs : (2 * 1 * 1 / (3 * 1)) *
        (((faceAvg Ψ 0 / σ 0) * (T₀ (0 + 1) - T₀ 0) -
          (faceAvg Ψ (0 - 1) / σ (0 - 1)) * (T₀ 0 - T₀ (0 - 1))) / 1 ^ 2) = 32 / 3 := by
      have h01 : (0 : Fin 3) + 1 = 1 := by decide
      have hm1 : (0 : Fin 3) - 1 = 2 := by decide
      simp only [faceAvg_apply, h01, hm1, σ, Ψ, T₀]
      norm_num
    rw [hT_lhs, h_rhs]
    norm_num

/-! ### 2. Linearized Scheme, Energy, CFL Condition, and Stability (`theorem:LinMacMicEnStab`) -/

/-- Fully discrete linearized modal macro-micro scheme `eq:LinMacMicsys` (`main.tex:407-417`). -/
def IsLinearModalMacMicStep (N Nx : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ) (g₀ g₁ : Fin Nx → Fin N → ℝ) : Prop :=
  (∀ i : Fin Nx,
    (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
      (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i) ∧
  (∀ i : Fin Nx,
    (ε ^ 2 / c) • (dt⁻¹ • (g₁ i - g₀ i)) + ε • advecOp N dx g₀ i +
      deltaZero dx (fun j ↦ a * c * T₀ j + ε ^ 2 * h₀ j) i • momentCouplingVec N =
        (-σaf i) • g₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)

/-- Definitional expansion of `IsLinearModalMacMicStep`. -/
theorem isLinearModalMacMicStep_def (N Nx : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ) (g₀ g₁ : Fin Nx → Fin N → ℝ) :
    IsLinearModalMacMicStep N Nx a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ g₀ g₁ ↔
      (∀ i : Fin Nx,
        (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
          (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = -σac i * h₁ i) ∧
      (∀ i : Fin Nx,
        (ε ^ 2 / c) • (dt⁻¹ • (g₁ i - g₀ i)) + ε • advecOp N dx g₀ i +
          deltaZero dx (fun j ↦ a * c * T₀ j + ε ^ 2 * h₀ j) i • momentCouplingVec N =
            (-σaf i) • g₁ i) ∧
      (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) :=
  Iff.rfl

/-- Hybrid kinetic/parabolic CFL condition `eq:CFLCond` (`main.tex:426`):
for every nonzero Gauss–Legendre node `μ_k ≠ 0`,
`Δt ≤ (1 / (5 c β_N)) (2 ε Δx / |μ_k| + σ₀ Δx² / μ_k²)`. -/
def SatisfiesCFL (N : ℕ) (c ε σ0 dx dt : ℝ) : Prop :=
  ∀ k : Fin (N + 1), glNode N k ≠ 0 →
    dt ≤ (1 / (5 * c * betaN N)) * (2 * ε * dx / |glNode N k| + σ0 * dx ^ 2 / glNode N k ^ 2)

/-- Definitional expansion of `SatisfiesCFL`. -/
theorem satisfiesCFL_def (N : ℕ) (c ε σ0 dx dt : ℝ) :
    SatisfiesCFL N c ε σ0 dx dt ↔
      ∀ k : Fin (N + 1), glNode N k ≠ 0 →
        dt ≤ (1 / (5 * c * betaN N)) *
          (2 * ε * dx / |glNode N k| + σ0 * dx ^ 2 / glNode N k ^ 2) :=
  Iff.rfl

/-- Discrete energy functional `e^n = ‖a T^n + (ε²/c) h^n‖² + ‖(ε / (γ₀ c)) g^n‖² +
‖√(a c_ν / 2) T^n‖²` (`main.tex:430`, `eq:ESDLRAthm2` at `main.tex:620`). -/
noncomputable def modalEnergy (N Nx : ℕ) (a c c_ν ε dx : ℝ) (T h : Fin Nx → ℝ)
    (g : Fin Nx → Fin N → ℝ) : ℝ :=
  scalarGridNormSq dx (fun i ↦ a * T i + (ε ^ 2 / c) * h i) +
    (ε / (legendreNorm 0 * c)) ^ 2 * vecGridNormSq dx g +
    (a * c_ν / 2) * scalarGridNormSq dx T

/-- Definitional expansion of `modalEnergy`. -/
theorem modalEnergy_def (N Nx : ℕ) (a c c_ν ε dx : ℝ) (T h : Fin Nx → ℝ)
    (g : Fin Nx → Fin N → ℝ) :
    modalEnergy N Nx a c c_ν ε dx T h g =
      scalarGridNormSq dx (fun i ↦ a * T i + (ε ^ 2 / c) * h i) +
        (ε / (legendreNorm 0 * c)) ^ 2 * vecGridNormSq dx g +
        (a * c_ν / 2) * scalarGridNormSq dx T := (rfl)

/-- Equivalence with the square-root norm `scalarGridNormSq dx (fun i ↦ √(a c_ν / 2) * T i)` when
`0 ≤ a * c_ν / 2`. -/
theorem modalEnergy_eq_sqrt (N Nx : ℕ) {a c c_ν ε dx : ℝ} (hac : 0 ≤ a * c_ν / 2)
    (T h : Fin Nx → ℝ) (g : Fin Nx → Fin N → ℝ) :
    modalEnergy N Nx a c c_ν ε dx T h g =
      scalarGridNormSq dx (fun i ↦ a * T i + (ε ^ 2 / c) * h i) +
        vecGridNormSq dx (fun i ↦ (ε / (legendreNorm 0 * c)) • g i) +
        scalarGridNormSq dx (fun i ↦ Real.sqrt (a * c_ν / 2) * T i) := by
  rw [modalEnergy_def,
    show (fun i ↦ (ε / (legendreNorm 0 * c)) • g i) = (ε / (legendreNorm 0 * c)) • g from rfl,
    vecGridNormSq_smul,
    show (fun i ↦ Real.sqrt (a * c_ν / 2) * T i) = Real.sqrt (a * c_ν / 2) • T from rfl,
    scalarGridNormSq_smul, Real.sq_sqrt hac]

/-- Nonnegativity `0 ≤ modalEnergy` when `0 ≤ a`, `0 ≤ c_ν`, `0 ≤ dx`. -/
theorem modalEnergy_nonneg (N Nx : ℕ) {a c c_ν ε dx : ℝ} (ha : 0 ≤ a) (hcν : 0 ≤ c_ν)
    (hdx : 0 ≤ dx) (T h : Fin Nx → ℝ) (g : Fin Nx → Fin N → ℝ) :
    0 ≤ modalEnergy N Nx a c c_ν ε dx T h g := by
  rw [modalEnergy_def]
  exact add_nonneg
    (add_nonneg (scalarGridNormSq_nonneg hdx _)
      (mul_nonneg (sq_nonneg _) (vecGridNormSq_nonneg hdx g)))
    (mul_nonneg (div_nonneg (mul_nonneg ha hcν) (by norm_num)) (scalarGridNormSq_nonneg hdx T))

private lemma young_real_ineq {dt : ℝ} (hdt : 0 < dt) (u v : ℝ) :
    u * v ≤ (1 / (2 * dt)) * u ^ 2 + (dt / 2) * v ^ 2 := by
  have hsq : 0 ≤ (u / Real.sqrt (2 * dt) - Real.sqrt (dt / 2) * v) ^ 2 := sq_nonneg _
  have h2dt : 0 < 2 * dt := by linarith
  have hdt2 : 0 < dt / 2 := by linarith
  have hprod : Real.sqrt (2 * dt)⁻¹ * Real.sqrt (dt / 2) = 1 / 2 := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr h2dt.le)]
    have hq : (2 * dt)⁻¹ * (dt / 2) = 1 / 4 := by field_simp [hdt.ne']; ring
    rw [hq, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp : (u / Real.sqrt (2 * dt) - Real.sqrt (dt / 2) * v) ^ 2 =
      (1 / (2 * dt)) * u ^ 2 + (dt / 2) * v ^ 2 - u * v := by
    rw [sub_sq, div_pow, Real.sq_sqrt h2dt.le, mul_pow, Real.sq_sqrt hdt2.le]
    have hcross : 2 * (u / Real.sqrt (2 * dt)) * (Real.sqrt (dt / 2) * v) = u * v := by
      calc 2 * (u / Real.sqrt (2 * dt)) * (Real.sqrt (dt / 2) * v)
          = 2 * (Real.sqrt (2 * dt)⁻¹ * Real.sqrt (dt / 2)) * (u * v) := by
            rw [div_eq_mul_inv, Real.sqrt_inv]; ring
        _ = 2 * (1 / 2 : ℝ) * (u * v) := by rw [hprod]
        _ = u * v := by ring
    rw [hcross]
    ring
  linarith

private lemma coupling_dot_diffPlus_sq_bound {N Nx : ℕ} [NeZero Nx] (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2 ≤
      betaN N * ∑ i : Fin Nx, ∑ k : Fin (N + 1),
        glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2 := by
  have hconv : ∀ i : Fin Nx,
      (momentCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2 =
        2 * (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2 := by
    intro i
    rw [scaledCouplingVec_def, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, legendreNorm_sq,
      legendreNormSq_zero]
    ring
  have hcs : ∀ i : Fin Nx,
      (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2 ≤
        ((N : ℝ) + 1) * ∑ k : Fin (N + 1),
          (glWeight N k / 2) * glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2 := by
    intro i
    rw [pnPreservation_coupling]
    have hsum : ((fullTransformMatrix N)ᵀ *ᵥ fullCouplingVec N) ⬝ᵥ hatMicVec N (diffPlus dx g i) =
        ∑ k : Fin (N + 1), (Real.sqrt (glWeight N k / 2) * glNode N k) *
          hatMicVec N (diffPlus dx g i) k := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fullTransformMatrix_transpose_mulVec_fullCouplingVec]
    rw [hsum]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
      (f := fun k : Fin (N + 1) ↦
        (Real.sqrt (glWeight N k / 2) * glNode N k) * hatMicVec N (diffPlus dx g i) k)
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hsq
    refine hsq.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (glWeight_pos N k).le (by norm_num))]
  have hbeta : ∀ i : Fin Nx,
      2 * (((N : ℝ) + 1) * ∑ k : Fin (N + 1),
          (glWeight N k / 2) * glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2) ≤
        betaN N * ∑ k : Fin (N + 1),
          glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hbw := mul_glWeight_le_betaN N k
    have hnn : 0 ≤ glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc 2 * (((N : ℝ) + 1) * ((glWeight N k / 2) * glNode N k ^ 2 *
          hatMicVec N (diffPlus dx g i) k ^ 2))
        = (((N : ℝ) + 1) * glWeight N k) *
            (glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2) := by ring
      _ ≤ betaN N * (glNode N k ^ 2 * hatMicVec N (diffPlus dx g i) k ^ 2) :=
          mul_le_mul_of_nonneg_right hbw hnn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hconv i]
  exact (mul_le_mul_of_nonneg_left (hcs i) (by norm_num)).trans (hbeta i)

private lemma hatMicVec_diffPlus_comm {N Nx : ℕ} [NeZero Nx] (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) :
    hatMicVec N (diffPlus dx g i) = diffPlus dx (fun j ↦ hatMicVec N (g j)) i := by
  ext k
  rw [hatMicVec_eq_trunc, diffPlus_apply, diffPlus_apply, Matrix.mulVec_smul, Matrix.mulVec_sub,
    ← hatMicVec_eq_trunc, ← hatMicVec_eq_trunc]

private lemma linearModalEnergy_macro_step_eq {N Nx : ℕ} [NeZero Nx] {dx dt : ℝ}
    {σac h₁ u₀ u₁ : Fin Nx → ℝ} {g_step : Fin Nx → Fin N → ℝ}
    (hu_step : ∀ i : Fin Nx,
      (u₁ i - u₀ i) / dt + (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) =
        -σac i * h₁ i) :
    (1 / (2 * dt)) * (scalarGridNormSq dx u₁ - scalarGridNormSq dx u₀ +
        scalarGridNormSq dx (u₁ - u₀)) +
      (1 / 2 : ℝ) * ∑ i : Fin Nx, u₁ i * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) * dx =
      -∑ i : Fin Nx, u₁ i * σac i * h₁ i * dx := by
  have hpol := sum_of_squares Finset.univ u₁ u₀
  have hsum_sq : ∑ i : Fin Nx, u₁ i * (u₁ i - u₀ i) =
      (1 / 2 : ℝ) * ∑ i : Fin Nx, u₁ i ^ 2 - (1 / 2 : ℝ) * ∑ i : Fin Nx, u₀ i ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin Nx, (u₁ i - u₀ i) ^ 2 := by
    have hs1 : ∑ i : Fin Nx, u₁ i * (u₁ i - u₀ i) =
        ∑ i : Fin Nx, u₁ i ^ 2 - ∑ i : Fin Nx, u₁ i * u₀ i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs1, hpol]; ring
  have hid : ∑ i : Fin Nx, u₁ i * (u₁ i - u₀ i) / dt * dx =
      (1 / (2 * dt)) * (scalarGridNormSq dx u₁ - scalarGridNormSq dx u₀ +
        scalarGridNormSq dx (u₁ - u₀)) := by
    rw [scalarGridNormSq_def, scalarGridNormSq_def, scalarGridNormSq_def]
    simp_rw [Pi.sub_apply]
    calc ∑ i : Fin Nx, u₁ i * (u₁ i - u₀ i) / dt * dx
        = (dt⁻¹ * dx) * ∑ i : Fin Nx, u₁ i * (u₁ i - u₀ i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (dt⁻¹ * dx) * ((1 / 2 : ℝ) * ∑ i : Fin Nx, u₁ i ^ 2 -
            (1 / 2 : ℝ) * ∑ i : Fin Nx, u₀ i ^ 2 +
            (1 / 2 : ℝ) * ∑ i : Fin Nx, (u₁ i - u₀ i) ^ 2) := by rw [hsum_sq]
      _ = (1 / (2 * dt)) * ((∑ i : Fin Nx, u₁ i ^ 2 * dx) -
            (∑ i : Fin Nx, u₀ i ^ 2 * dx) + (∑ i : Fin Nx, (u₁ i - u₀ i) ^ 2 * dx)) := by
          simp_rw [← Finset.sum_mul]; ring
  rw [← hid, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hu_step i
  calc u₁ i * (u₁ i - u₀ i) / dt * dx +
        (1 / 2 : ℝ) * (u₁ i * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) * dx)
      = u₁ i * ((u₁ i - u₀ i) / dt +
          (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i)) * dx := by ring
    _ = u₁ i * (-σac i * h₁ i) * dx := by rw [hi]
    _ = -(u₁ i * σac i * h₁ i * dx) := by ring

private lemma linearModalEnergy_temp_step_eq {Nx : ℕ} {a c_ν dx dt : ℝ}
    (hcν : c_ν ≠ 0) (hdt : dt ≠ 0) {σac T₀ T₁ h₁ : Fin Nx → ℝ}
    (hmac : ∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) :
    (1 / (2 * dt)) * ((a * c_ν / 2) * scalarGridNormSq dx T₁ -
        (a * c_ν / 2) * scalarGridNormSq dx T₀ +
        (a * c_ν / 2) * scalarGridNormSq dx (T₁ - T₀)) =
      ∑ i : Fin Nx, a * T₁ i * σac i * h₁ i * dx := by
  have hpol := sum_of_squares Finset.univ T₁ T₀
  have hs1 : ∑ i : Fin Nx, T₁ i * (T₁ i - T₀ i) =
      (1 / 2 : ℝ) * ∑ i : Fin Nx, T₁ i ^ 2 - (1 / 2 : ℝ) * ∑ i : Fin Nx, T₀ i ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin Nx, (T₁ i - T₀ i) ^ 2 := by
    have hs0 : ∑ i : Fin Nx, T₁ i * (T₁ i - T₀ i) =
        ∑ i : Fin Nx, T₁ i ^ 2 - ∑ i : Fin Nx, T₁ i * T₀ i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs0, hpol]; ring
  have hrhs : ∑ i : Fin Nx, a * T₁ i * σac i * h₁ i * dx =
      (a * c_ν / (2 * dt)) * ∑ i : Fin Nx, T₁ i * (T₁ i - T₀ i) * dx := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hmac i
    have hmul : T₁ i - T₀ i = dt * ((2 / c_ν) * σac i * h₁ i) := by
      rw [← hi]; field_simp [hdt]
    rw [hmul]
    field_simp [hdt, hcν]
  rw [hrhs, scalarGridNormSq_def, scalarGridNormSq_def, scalarGridNormSq_def]
  simp_rw [← Finset.sum_mul, Pi.sub_apply]
  rw [hs1]
  ring

private lemma linearModalEnergy_macro_cross_le {N Nx : ℕ} [NeZero Nx] {dx dt : ℝ}
    (hdx : 0 ≤ dx) (hdt : 0 < dt) (u₀ u₁ : Fin Nx → ℝ) (g_step : Fin Nx → Fin N → ℝ) :
    -(1 / 2 : ℝ) * ∑ i : Fin Nx, u₁ i * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) * dx -
      (1 / 2 : ℝ) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g_step i) * deltaZero dx u₀ i * dx ≤
      (1 / (2 * dt)) * scalarGridNormSq dx (u₁ - u₀) +
        (dt / 8) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2 * dx := by
  have hsbp_macro : ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g_step i) * deltaZero dx u₀ i * dx =
      -∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) * u₀ i * dx := by
    have hdz : ∀ i : Fin Nx,
        diffZero dx (fun j ↦ momentCouplingVec N ⬝ᵥ g_step j) i =
          momentCouplingVec N ⬝ᵥ diffZero dx g_step i := fun i ↦ by
      rw [diffZero_apply, diffZero_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    have hs := sumByParts_scalar_deltaZero dx (fun j ↦ momentCouplingVec N ⬝ᵥ g_step j) u₀
    have hs_dx := congrArg (fun x ↦ x * dx) hs
    simp only [Finset.sum_mul, neg_mul, hdz] at hs_dx
    exact hs_dx
  rw [hsbp_macro]
  have hcomb : -(1 / 2 : ℝ) * ∑ i : Fin Nx,
        u₁ i * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) * dx -
      (1 / 2 : ℝ) * (-∑ i : Fin Nx,
        (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) * u₀ i * dx) =
      ∑ i : Fin Nx,
        (-(u₁ i - u₀ i) * ((1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i))) *
          dx := by
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcomb, scalarGridNormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hy := young_real_ineq hdt (-(u₁ i - u₀ i))
    ((1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i))
  have hym := mul_le_mul_of_nonneg_right hy hdx
  refine hym.trans_eq ?_
  simp only [Pi.sub_apply]
  ring

private lemma linearModalEnergy_q_bound {N Nx : ℕ} [NeZero Nx] {c ε dx dt : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hdx : 0 ≤ dx) (hdt : 0 < dt)
    (g_ref g_step : Fin Nx → Fin N → ℝ) :
    (ε / (2 * c)) * ∑ i : Fin Nx, ((g_ref i - g_step i) ⬝ᵥ advecOpAdj N dx g_step i) * dx ≤
      (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) * vecGridNormSq dx (g_step - g_ref) +
        (dt / 4) * ∑ i : Fin Nx, (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i) * dx := by
  by_cases hε0 : ε = 0
  · subst hε0
    simp only [zero_div, zero_mul, mul_zero, zero_pow two_ne_zero, zero_add]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) hdx)
  · have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have hα_pos : 0 < ε / (2 * c * dt) := div_pos hεpos (by positivity)
    have hpt : ∀ i : Fin Nx,
        (ε / (2 * c)) * ((g_ref i - g_step i) ⬝ᵥ advecOpAdj N dx g_step i) ≤
          (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) * ((g_step i - g_ref i) ⬝ᵥ (g_step i - g_ref i)) +
            (dt / 4) * (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i) := by
      intro i
      have hsum_y : ∑ k : Fin N, (g_ref i k - g_step i k) * advecOpAdj N dx g_step i k ≤
          ∑ k : Fin N, ((ε / (2 * c * dt)) * (g_step i k - g_ref i k) ^ 2 +
            (c * dt / (2 * ε)) * advecOpAdj N dx g_step i k ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hsq : 0 ≤ (Real.sqrt (ε / (2 * c * dt)) * (g_ref i k - g_step i k) -
            Real.sqrt (c * dt / (2 * ε)) * advecOpAdj N dx g_step i k) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ c * dt / (2 * ε) := by positivity
        have hpr : Real.sqrt (ε / (2 * c * dt)) * Real.sqrt (c * dt / (2 * ε)) = 1 / 2 := by
          rw [← Real.sqrt_mul hα_pos.le]
          have hq : (ε / (2 * c * dt)) * (c * dt / (2 * ε)) = (1 / 2) ^ 2 := by
            field_simp [hεpos.ne', hc.ne', hdt.ne']
          rw [hq, Real.sqrt_sq (by norm_num)]
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hα_pos.le, Real.sq_sqrt h2] at hsq
        have hcr : 2 * (Real.sqrt (ε / (2 * c * dt)) * (g_ref i k - g_step i k)) *
            (Real.sqrt (c * dt / (2 * ε)) * advecOpAdj N dx g_step i k) =
            (g_ref i k - g_step i k) * advecOpAdj N dx g_step i k := by
          calc 2 * (Real.sqrt (ε / (2 * c * dt)) * (g_ref i k - g_step i k)) *
                (Real.sqrt (c * dt / (2 * ε)) * advecOpAdj N dx g_step i k)
              = 2 * (Real.sqrt (ε / (2 * c * dt)) * Real.sqrt (c * dt / (2 * ε))) *
                  ((g_ref i k - g_step i k) * advecOpAdj N dx g_step i k) := by ring
            _ = (g_ref i k - g_step i k) * advecOpAdj N dx g_step i k := by rw [hpr]; ring
        rw [hcr] at hsq
        have hneg : (g_step i k - g_ref i k) ^ 2 = (g_ref i k - g_step i k) ^ 2 := by ring
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_y
      have hym := mul_le_mul_of_nonneg_left hsum_y (by positivity : (0 : ℝ) ≤ ε / (2 * c))
      have hd1 : (g_ref i - g_step i) ⬝ᵥ advecOpAdj N dx g_step i =
          ∑ k : Fin N, (g_ref i k - g_step i k) * advecOpAdj N dx g_step i k := rfl
      have hd2 : (g_step i - g_ref i) ⬝ᵥ (g_step i - g_ref i) =
          ∑ k : Fin N, (g_step i k - g_ref i k) ^ 2 := by
        simp only [dotProduct, Pi.sub_apply, sq]
      have hd3 : advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i =
          ∑ k : Fin N, advecOpAdj N dx g_step i k ^ 2 := by
        simp only [dotProduct, sq]
      rw [hd1, hd2, hd3]
      refine hym.trans_eq ?_
      field_simp [hεpos.ne', hc.ne', hdt.ne']
      ring
    rw [vecGridNormSq_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (ε / (2 * c)) * ((g_ref i - g_step i) ⬝ᵥ advecOpAdj N dx g_step i * dx)
        = ((ε / (2 * c)) * ((g_ref i - g_step i) ⬝ᵥ advecOpAdj N dx g_step i)) * dx := by ring
      _ ≤ ((1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) *
              ((g_step i - g_ref i) ⬝ᵥ (g_step i - g_ref i)) +
            (dt / 4) * (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i)) * dx :=
          mul_le_mul_of_nonneg_right (hpt i) hdx
      _ = (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) *
            ((g_step - g_ref) i ⬝ᵥ (g_step - g_ref) i * dx) +
            (dt / 4) * (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i * dx) := by
          simp only [Pi.sub_apply]
          ring

private lemma linearModalEnergy_adv_coup_sum_le {N Nx : ℕ} [NeZero Nx] {c ε dx dt σ0 : ℝ}
    (hdx : 0 ≤ dx) (hdt : 0 ≤ dt) (g_step : Fin Nx → Fin N → ℝ) :
    let vhat : Fin Nx → Fin (N + 1) → ℝ := fun i ↦ hatMicVec N (g_step i);
    -(σ0 / (2 * c)) * vecGridNormSq dx g_step +
        (dt / 4) * ∑ i : Fin Nx, (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i) * dx +
        (dt / 8) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2 * dx -
        (ε * dx / (4 * c)) * ∑ i : Fin Nx,
          (diffPlus dx g_step i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g_step i)) * dx ≤
      ∑ k : Fin (N + 1),
        (-(σ0 / (2 * c)) * (∑ i : Fin Nx, vhat i k ^ 2 * dx) +
          ((dt / 2 + dt * betaN N / 8) * glNode N k ^ 2 - (ε * dx / (4 * c)) * |glNode N k|) *
            (∑ i : Fin Nx, diffPlus dx vhat i k ^ 2 * dx)) := by
  intro vhat
  have hbd_adv : (dt / 4) * ∑ i : Fin Nx,
        (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i) * dx ≤
      (dt / 2) * ∑ i : Fin Nx, ∑ k : Fin (N + 1),
        glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2 * dx := by
    rw [← Finset.sum_mul]
    simp_rw [← Finset.sum_mul]
    have hb := sum_advecOpAdj_sq_le_hat N dx g_step
    have hM2 : ∀ i : Fin Nx,
        hatMicVec N (diffPlus dx g_step i) ⬝ᵥ
          ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N (diffPlus dx g_step i)) =
          ∑ k : Fin (N + 1), glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2 := by
      intro i
      have hsq : nodeDiagMatrix N ^ 2 = Matrix.diagonal (fun k ↦ glNode N k ^ 2) := by
        rw [sq, nodeDiagMatrix_def, Matrix.diagonal_mul_diagonal]
        congr 1; ext k; ring
      rw [hsq, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_diagonal]; ring
    simp_rw [hM2] at hb
    calc (dt / 4) * ((∑ i : Fin Nx, advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i) * dx)
        ≤ (dt / 4) * ((2 * ∑ i : Fin Nx, ∑ k : Fin (N + 1),
            glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2) * dx) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hdx) (by linarith)
      _ = (dt / 2) * ((∑ i : Fin Nx, ∑ k : Fin (N + 1),
            glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2) * dx) := by ring
  have hbd_coup : (dt / 8) * ∑ i : Fin Nx,
        (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2 * dx ≤
      (dt * betaN N / 8) * ∑ i : Fin Nx, ∑ k : Fin (N + 1),
        glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2 * dx := by
    have hshift : ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2 =
        ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffPlus dx g_step i) ^ 2 := by
      refine (Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx))
        (fun i ↦ (momentCouplingVec N ⬝ᵥ diffPlus dx g_step i) ^ 2)
        (fun i ↦ (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2) fun i ↦ ?_).symm
      rw [diffZero_def, diffPlus_eq_diffMinus_succ]; rfl
    rw [← Finset.sum_mul, hshift]
    simp_rw [← Finset.sum_mul]
    have hc_bd := coupling_dot_diffPlus_sq_bound dx g_step
    calc (dt / 8) * ((∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffPlus dx g_step i) ^ 2) * dx)
        ≤ (dt / 8) * ((betaN N * ∑ i : Fin Nx, ∑ k : Fin (N + 1),
            glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2) * dx) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_bd hdx) (by linarith)
      _ = (dt * betaN N / 8) * ((∑ i : Fin Nx, ∑ k : Fin (N + 1),
            glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2) * dx) := by ring
  have hpos_hat : ∑ i : Fin Nx,
        (diffPlus dx g_step i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g_step i)) * dx =
      ∑ i : Fin Nx, ∑ k : Fin (N + 1),
        |glNode N k| * hatMicVec N (diffPlus dx g_step i) k ^ 2 * dx := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pnPreservation_absFluxMatrix, absNodeDiagMatrix_def, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; ring
  have hnorm_hat : vecGridNormSq dx g_step =
      ∑ i : Fin Nx, ∑ k : Fin (N + 1), hatMicVec N (g_step i) k ^ 2 * dx := by
    rw [← vecGridNormSq_hatMicVec N dx g_step, vecGridNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdcomm : ∀ i : Fin Nx, ∀ k : Fin (N + 1),
      hatMicVec N (diffPlus dx g_step i) k = diffPlus dx vhat i k := fun i k ↦ by
    rw [hatMicVec_diffPlus_comm]
  have hsplit_sum :
      -(σ0 / (2 * c)) * vecGridNormSq dx g_step +
        (dt / 2) * (∑ i : Fin Nx, ∑ k : Fin (N + 1),
          glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2 * dx) +
        (dt * betaN N / 8) * (∑ i : Fin Nx, ∑ k : Fin (N + 1),
          glNode N k ^ 2 * hatMicVec N (diffPlus dx g_step i) k ^ 2 * dx) -
        (ε * dx / (4 * c)) * (∑ i : Fin Nx,
          (diffPlus dx g_step i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g_step i)) * dx) =
      ∑ k : Fin (N + 1),
        (-(σ0 / (2 * c)) * (∑ i : Fin Nx, vhat i k ^ 2 * dx) +
          ((dt / 2 + dt * betaN N / 8) * glNode N k ^ 2 -
            (ε * dx / (4 * c)) * |glNode N k|) *
            (∑ i : Fin Nx, diffPlus dx vhat i k ^ 2 * dx)) := by
    rw [hpos_hat, hnorm_hat]
    simp_rw [hdcomm]
    have hsw1 : (∑ i : Fin Nx, ∑ k : Fin (N + 1), hatMicVec N (g_step i) k ^ 2 * dx) =
        ∑ k : Fin (N + 1), ∑ i : Fin Nx, vhat i k ^ 2 * dx := Finset.sum_comm
    have hsw2 : (∑ i : Fin Nx, ∑ k : Fin (N + 1),
          glNode N k ^ 2 * diffPlus dx vhat i k ^ 2 * dx) =
        ∑ k : Fin (N + 1), ∑ i : Fin Nx, glNode N k ^ 2 * diffPlus dx vhat i k ^ 2 * dx :=
      Finset.sum_comm
    have hsw3 : (∑ i : Fin Nx, ∑ k : Fin (N + 1),
          |glNode N k| * diffPlus dx vhat i k ^ 2 * dx) =
        ∑ k : Fin (N + 1), ∑ i : Fin Nx, |glNode N k| * diffPlus dx vhat i k ^ 2 * dx :=
      Finset.sum_comm
    rw [hsw1, hsw2, hsw3]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith [hbd_adv, hbd_coup, hsplit_sum]

private lemma linearModalEnergy_mode_nonpos_of_cfl {N Nx : ℕ} [NeZero Nx] {c ε dx dt σ0 : ℝ}
    (hc : 0 < c) (hdx : 0 < dx) (hdt : 0 ≤ dt) (hσ0 : 0 ≤ σ0)
    (hcfl : SatisfiesCFL N c ε σ0 dx dt) (vhat : Fin Nx → Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    -(σ0 / (2 * c)) * (∑ i : Fin Nx, vhat i k ^ 2 * dx) +
      ((dt / 2 + dt * betaN N / 8) * glNode N k ^ 2 - (ε * dx / (4 * c)) * |glNode N k|) *
        (∑ i : Fin Nx, diffPlus dx vhat i k ^ 2 * dx) ≤ 0 := by
  have hv_nn : 0 ≤ ∑ i : Fin Nx, vhat i k ^ 2 * dx :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) hdx.le
  have hsig_le : -(σ0 / (2 * c)) * (∑ i : Fin Nx, vhat i k ^ 2 * dx) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hσ0 (by linarith))) hv_nn
  let coef := (dt / 2 + dt * betaN N / 8) * glNode N k ^ 2 - (ε * dx / (4 * c)) * |glNode N k|
  change -(σ0 / (2 * c)) * (∑ i : Fin Nx, vhat i k ^ 2 * dx) +
    coef * (∑ i : Fin Nx, diffPlus dx vhat i k ^ 2 * dx) ≤ 0
  by_cases hcoef : coef ≤ 0
  · have hdp_nn : 0 ≤ ∑ i : Fin Nx, diffPlus dx vhat i k ^ 2 * dx :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) hdx.le
    exact add_nonpos hsig_le (mul_nonpos_of_nonpos_of_nonneg hcoef hdp_nn)
  · have hcoef_pos : 0 < coef := lt_of_not_ge hcoef
    have hμne : glNode N k ≠ 0 := by
      intro h0
      dsimp only [coef] at hcoef_pos
      rw [h0, zero_pow two_ne_zero, mul_zero, abs_zero, mul_zero, sub_self] at hcoef_pos
      exact lt_irrefl _ hcoef_pos
    have hdp := sum_diffPlus_scalar_sq_le dx hdx.ne' (fun i ↦ vhat i k)
    have hdv : ∀ i : Fin Nx, diffPlus dx vhat i k = diffPlus dx (fun j ↦ vhat j k) i := by
      intro i; simp [diffPlus_apply]
    have hdp_dx : ∑ i : Fin Nx, diffPlus dx vhat i k ^ 2 * dx ≤
        (4 / dx ^ 2) * ∑ i : Fin Nx, vhat i k ^ 2 * dx := by
      simp_rw [hdv, ← Finset.sum_mul]
      have hm := mul_le_mul_of_nonneg_right hdp hdx.le
      refine hm.trans_eq (by ring)
    have hle1 := mul_le_mul_of_nonneg_left hdp_dx hcoef_pos.le
    have hcfl_k := hcfl k hμne
    have hbeta_2 : 2 ≤ betaN N := two_le_betaN N
    have hcoeff_beta : dt / 2 + dt * betaN N / 8 ≤ (5 / 8 : ℝ) * dt * betaN N := by
      nlinarith [mul_nonneg hdt (sub_nonneg.mpr hbeta_2)]
    have hcoef_le : coef ≤ (5 / 8 : ℝ) * dt * betaN N * glNode N k ^ 2 -
        (ε * dx / (4 * c)) * |glNode N k| := by
      dsimp only [coef]
      have h1 := mul_le_mul_of_nonneg_right hcoeff_beta (sq_nonneg (glNode N k))
      linarith
    have hstep1 : -(σ0 / (2 * c)) + (4 / dx ^ 2) * coef ≤
        -(σ0 / (2 * c)) + (4 / dx ^ 2) *
          ((5 / 8 : ℝ) * dt * betaN N * glNode N k ^ 2 -
            (ε * dx / (4 * c)) * |glNode N k|) := by
      have := mul_le_mul_of_nonneg_left hcoef_le (by positivity : (0 : ℝ) ≤ 4 / dx ^ 2)
      linarith
    have hcfl_bound : -(σ0 / (2 * c)) + (4 / dx ^ 2) *
        ((5 / 8 : ℝ) * dt * betaN N * glNode N k ^ 2 -
          (ε * dx / (4 * c)) * |glNode N k|) ≤ 0 := by
      have hmul_pos : 0 < (5 / 2 : ℝ) * betaN N * glNode N k ^ 2 / dx ^ 2 := by
        have hbpos : 0 < betaN N := lt_of_lt_of_le (by norm_num) hbeta_2
        have hμsq : 0 < glNode N k ^ 2 := sq_pos_of_ne_zero hμne
        positivity
      have hcfl_rearr : dt - (1 / (5 * c * betaN N)) *
          (2 * ε * dx / |glNode N k| + σ0 * dx ^ 2 / glNode N k ^ 2) ≤ 0 := by linarith
      have hscaled := mul_nonpos_of_nonneg_of_nonpos hmul_pos.le hcfl_rearr
      refine hscaled.trans_eq' ?_
      have hμabs : |glNode N k| ≠ 0 := abs_ne_zero.mpr hμne
      have hbn : betaN N ≠ 0 := (lt_of_lt_of_le (by norm_num) hbeta_2).ne'
      have hsqabs : |glNode N k| ^ 2 = glNode N k ^ 2 := sq_abs (glNode N k)
      field_simp [hc.ne', hdx.ne', hμne, hμabs, hbn]
      linear_combination (16 : ℝ) * dx * ε * hsqabs
    have htot : (-(σ0 / (2 * c)) + (4 / dx ^ 2) * coef) *
        (∑ i : Fin Nx, vhat i k ^ 2 * dx) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hstep1.trans hcfl_bound) hv_nn
    linarith

/-- **Reusable one-step energy dissipation lemma**: shared by the full modal macro-micro scheme
(`theorem:LinMacMicEnStab`), the fixed-rank BUG scheme (`theorem:DLRALinMacMicEnStab`), and the
modified augmented BUG scheme (`theorem:raBUGMacMicEnStab`). -/
theorem linearModalEnergy_step_le {N Nx : ℕ} [NeZero Nx] {a c c_ν ε dx dt σ0 : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hcν : 0 < c_ν) (hε : 0 ≤ ε) (hdx : 0 < dx) (hdt : 0 < dt)
    (hσ0 : 0 ≤ σ0) (hcfl : SatisfiesCFL N c ε σ0 dx dt)
    {σac T₀ h₀ T₁ h₁ : Fin Nx → ℝ} (hσac : ∀ i, σ0 ≤ σac i)
    {g₀ g_ref g_step g_final : Fin Nx → Fin N → ℝ}
    (hmes : ∀ i : Fin Nx,
      (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_final i) = -σac i * h₁ i)
    (hmac : ∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)
    (hmic_ineq :
      (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) *
          (vecGridNormSq dx g_step - vecGridNormSq dx g_ref +
            vecGridNormSq dx (g_step - g_ref)) +
        (ε / (2 * c)) * ∑ i : Fin Nx, (g_step i ⬝ᵥ advecOp N dx g_ref i) * dx ≤
      -(σ0 / (2 * c)) * vecGridNormSq dx g_step -
        (1 / 2 : ℝ) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g_step i) *
          deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i * dx)
    (hcons_div : ∀ i : Fin Nx,
      momentCouplingVec N ⬝ᵥ diffZero dx g_final i = momentCouplingVec N ⬝ᵥ diffZero dx g_step i)
    (href_norm : vecGridNormSq dx g_ref ≤ vecGridNormSq dx g₀)
    (hfinal_norm : vecGridNormSq dx g_final ≤ vecGridNormSq dx g_step) :
    modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_final ≤ modalEnergy N Nx a c c_ν ε dx T₀ h₀ g₀ := by
  let u₀ : Fin Nx → ℝ := fun i ↦ a * T₀ i + (ε ^ 2 / c) * h₀ i
  let u₁ : Fin Nx → ℝ := fun i ↦ a * T₁ i + (ε ^ 2 / c) * h₁ i
  have hu_step : ∀ i : Fin Nx,
      (u₁ i - u₀ i) / dt + (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) =
        -σac i * h₁ i := fun i ↦ by
    have hme := hmes i
    rw [hcons_div i] at hme
    have hm := hmac i
    have hid : (u₁ i - u₀ i) / dt =
        a * ((T₁ i - T₀ i) / dt) + (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) := by
      dsimp only [u₀, u₁]; ring
    rw [hid, hm]
    linarith
  have heq2 := linearModalEnergy_macro_step_eq hu_step
  have heq10 := linearModalEnergy_temp_step_eq (a := a) (dx := dx) hcν.ne' hdt.ne' hmac
  have hmacro_cross := linearModalEnergy_macro_cross_le hdx.le hdt u₀ u₁ g_step
  have habs_h : -∑ i : Fin Nx, u₁ i * σac i * h₁ i * dx +
      ∑ i : Fin Nx, a * T₁ i * σac i * h₁ i * dx ≤ 0 := by
    have hsum : -∑ i : Fin Nx, u₁ i * σac i * h₁ i * dx +
        ∑ i : Fin Nx, a * T₁ i * σac i * h₁ i * dx =
        -(ε ^ 2 / c) * ∑ i : Fin Nx, σac i * h₁ i ^ 2 * dx := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u₁]; ring
    rw [hsum]
    have hnn : 0 ≤ ∑ i : Fin Nx, σac i * h₁ i ^ 2 * dx :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hσ0.trans (hσac i)) (sq_nonneg _)) hdx.le
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hc.le)) hnn
  have hT_diss : 0 ≤ (1 / (2 * dt)) * ((a * c_ν / 2) * scalarGridNormSq dx (T₁ - T₀)) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith))
      (mul_nonneg (div_nonneg (mul_nonneg ha hcν.le) (by norm_num))
        (scalarGridNormSq_nonneg hdx.le _))
  have hl0 : legendreNorm 0 ^ 2 = 2 := by rw [legendreNorm_sq, legendreNormSq_zero]
  have henergy_split : modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_step -
      modalEnergy N Nx a c c_ν ε dx T₀ h₀ g_ref =
      (scalarGridNormSq dx u₁ - scalarGridNormSq dx u₀) +
        (ε ^ 2 / (2 * c ^ 2)) * (vecGridNormSq dx g_step - vecGridNormSq dx g_ref) +
        ((a * c_ν / 2) * scalarGridNormSq dx T₁ - (a * c_ν / 2) * scalarGridNormSq dx T₀) := by
    simp only [modalEnergy_def, u₁, u₀]
    rw [div_pow, mul_pow, hl0]
    ring
  have hcomb_eq11 :
      (1 / (2 * dt)) * (modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_step -
          modalEnergy N Nx a c c_ν ε dx T₀ h₀ g_ref) +
        (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) * vecGridNormSq dx (g_step - g_ref) +
        (ε / (2 * c)) * ∑ i : Fin Nx, (g_step i ⬝ᵥ advecOp N dx g_ref i) * dx ≤
      -(σ0 / (2 * c)) * vecGridNormSq dx g_step +
        (dt / 8) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2 * dx := by
    rw [henergy_split]
    linarith [heq2, heq10, hmic_ineq, hmacro_cross, habs_h, hT_diss]
  have hstep_adv : (ε / (2 * c)) * ∑ i : Fin Nx, (g_step i ⬝ᵥ advecOp N dx g_ref i) * dx =
      (ε * dx / (4 * c)) * ∑ i : Fin Nx,
        (diffPlus dx g_step i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g_step i)) * dx -
      (ε / (2 * c)) * ∑ i : Fin Nx,
        ((g_ref i - g_step i) ⬝ᵥ advecOpAdj N dx g_step i) * dx := by
    have hs := sum_advecOp_step N dx g_ref g_step
    rw [← Finset.sum_mul, hs]
    simp_rw [← Finset.sum_mul]
    ring
  have hQ_bound := linearModalEnergy_q_bound (N := N) hc hε hdx.le hdt g_ref g_step
  have hcomb_pq :
      (1 / (2 * dt)) * (modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_step -
          modalEnergy N Nx a c c_ν ε dx T₀ h₀ g_ref) ≤
      -(σ0 / (2 * c)) * vecGridNormSq dx g_step +
        (dt / 4) * ∑ i : Fin Nx, (advecOpAdj N dx g_step i ⬝ᵥ advecOpAdj N dx g_step i) * dx +
        (dt / 8) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) ^ 2 * dx -
        (ε * dx / (4 * c)) * ∑ i : Fin Nx,
          (diffPlus dx g_step i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g_step i)) * dx := by
    rw [hstep_adv] at hcomb_eq11
    linarith [hcomb_eq11, hQ_bound]
  let vhat : Fin Nx → Fin (N + 1) → ℝ := fun i ↦ hatMicVec N (g_step i)
  have hadv_sum :=
    linearModalEnergy_adv_coup_sum_le (c := c) (ε := ε) (σ0 := σ0) hdx.le hdt.le g_step
  have hsum_nonpos : (1 / (2 * dt)) * (modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_step -
      modalEnergy N Nx a c c_ν ε dx T₀ h₀ g_ref) ≤ 0 :=
    (hcomb_pq.trans hadv_sum).trans
      (Finset.sum_nonpos fun k _ ↦
        linearModalEnergy_mode_nonpos_of_cfl hc hdx hdt.le hσ0 hcfl vhat k)
  have he_step_le : modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_step ≤
      modalEnergy N Nx a c c_ν ε dx T₀ h₀ g_ref := by
    have hpos : 0 < 1 / (2 * dt) := div_pos (by norm_num) (by linarith)
    nlinarith
  have he_final_le : modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_final ≤
      modalEnergy N Nx a c c_ν ε dx T₁ h₁ g_step := by
    rw [modalEnergy_def, modalEnergy_def]
    have hm := mul_le_mul_of_nonneg_left hfinal_norm (sq_nonneg (ε / (legendreNorm 0 * c)))
    linarith
  have he_ref_le : modalEnergy N Nx a c c_ν ε dx T₀ h₀ g_ref ≤
      modalEnergy N Nx a c c_ν ε dx T₀ h₀ g₀ := by
    rw [modalEnergy_def, modalEnergy_def]
    have hm := mul_le_mul_of_nonneg_left href_norm (sq_nonneg (ε / (legendreNorm 0 * c)))
    linarith
  exact he_final_le.trans (he_step_le.trans he_ref_le)

/-- **Theorem 2 (`theorem:LinMacMicEnStab`)**: under the CFL condition `SatisfiesCFL`, the
linearized modal macro-micro scheme `IsLinearModalMacMicStep` dissipates the discrete energy
`e^{n+1} ≤ e^n` (`main.tex:423-432`). -/
theorem linearModalMacMic_energy_stable {N Nx : ℕ} [NeZero Nx] {a c c_ν ε dx dt σ0 : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hcν : 0 < c_ν) (hε : 0 ≤ ε) (hdx : 0 < dx) (hdt : 0 < dt)
    (hσ0 : 0 ≤ σ0) (hcfl : SatisfiesCFL N c ε σ0 dx dt)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ} (hσac : ∀ i, σ0 ≤ σac i) (hσaf : ∀ i, σ0 ≤ σaf i)
    {g₀ g₁ : Fin Nx → Fin N → ℝ}
    (hstep : IsLinearModalMacMicStep N Nx a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ g₀ g₁) :
    modalEnergy N Nx a c c_ν ε dx T₁ h₁ g₁ ≤ modalEnergy N Nx a c c_ν ε dx T₀ h₀ g₀ := by
  rcases hstep with ⟨hmes, hmic, hmac⟩
  refine linearModalEnergy_step_le ha hc hcν hε hdx hdt hσ0 hcfl hσac hmes hmac ?_
    (fun _ ↦ rfl) le_rfl le_rfl
  have hdot : ∀ i : Fin Nx,
      (ε ^ 2 / (2 * c ^ 2)) * ((g₁ i ⬝ᵥ (g₁ i - g₀ i)) / dt) +
        (ε / (2 * c)) * (g₁ i ⬝ᵥ advecOp N dx g₀ i) +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ g₁ i) *
          deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i =
        -(σaf i / (2 * c)) * (g₁ i ⬝ᵥ g₁ i) := by
    intro i
    have hmi := congrArg (fun v ↦ g₁ i ⬝ᵥ v) (hmic i)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub] at hmi
    have hd_src : deltaZero dx (fun j ↦ a * c * T₀ j + ε ^ 2 * h₀ j) i =
        c * deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i := by
      simp only [deltaZero_apply, smul_eq_mul]
      field_simp [hc.ne']
    rw [hd_src, dotProduct_comm (g₁ i) (momentCouplingVec N)] at hmi
    have hm := congrArg (fun x ↦ (1 / (2 * c)) * x) hmi
    calc (ε ^ 2 / (2 * c ^ 2)) * ((g₁ i ⬝ᵥ (g₁ i - g₀ i)) / dt) +
          (ε / (2 * c)) * (g₁ i ⬝ᵥ advecOp N dx g₀ i) +
          (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ g₁ i) *
            deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i
        = (ε ^ 2 / (2 * c ^ 2)) * ((g₁ i ⬝ᵥ g₁ i - g₁ i ⬝ᵥ g₀ i) / dt) +
          (ε / (2 * c)) * (g₁ i ⬝ᵥ advecOp N dx g₀ i) +
          (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ g₁ i) *
            deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i := by rw [dotProduct_sub]
      _ = (1 / (2 * c)) *
            ((ε ^ 2 / c) * (dt⁻¹ * (g₁ i ⬝ᵥ g₁ i - g₁ i ⬝ᵥ g₀ i)) +
              ε * (g₁ i ⬝ᵥ advecOp N dx g₀ i) +
              c * deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i *
                (momentCouplingVec N ⬝ᵥ g₁ i)) := by
            field_simp [hc.ne']
      _ = (1 / (2 * c)) * (-σaf i * (g₁ i ⬝ᵥ g₁ i)) := hm
      _ = -(σaf i / (2 * c)) * (g₁ i ⬝ᵥ g₁ i) := by ring
  have hs := congrArg (fun f : Fin Nx → ℝ ↦ ∑ i : Fin Nx, f i * dx) (funext hdot)
  simp_rw [add_mul, Finset.sum_add_distrib] at hs
  have hpol_g : (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) *
      (vecGridNormSq dx g₁ - vecGridNormSq dx g₀ + vecGridNormSq dx (g₁ - g₀)) =
      ∑ i : Fin Nx, (ε ^ 2 / (2 * c ^ 2)) * ((g₁ i ⬝ᵥ (g₁ i - g₀ i)) / dt) * dx := by
    have hpol := sum_of_squares_dotProduct Finset.univ g₁ g₀
    have hdiff : ∑ i : Fin Nx, g₁ i ⬝ᵥ (g₁ i - g₀ i) =
        (1 / 2 : ℝ) * ∑ i : Fin Nx, (g₁ i ⬝ᵥ g₁ i) -
          (1 / 2 : ℝ) * ∑ i : Fin Nx, (g₀ i ⬝ᵥ g₀ i) +
          (1 / 2 : ℝ) * ∑ i : Fin Nx, ((g₁ - g₀) i ⬝ᵥ (g₁ - g₀) i) := by
      have hs0 : ∑ i : Fin Nx, g₁ i ⬝ᵥ (g₁ i - g₀ i) =
          ∑ i : Fin Nx, (g₁ i ⬝ᵥ g₁ i) - ∑ i : Fin Nx, (g₁ i ⬝ᵥ g₀ i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ dotProduct_sub _ _ _
      rw [hs0, hpol]
      simp only [Pi.sub_apply]
      ring
    calc (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) *
          (vecGridNormSq dx g₁ - vecGridNormSq dx g₀ + vecGridNormSq dx (g₁ - g₀))
        = (ε ^ 2 / (2 * c ^ 2) * dt⁻¹ * dx) *
            ((1 / 2 : ℝ) * ∑ i : Fin Nx, (g₁ i ⬝ᵥ g₁ i) -
              (1 / 2 : ℝ) * ∑ i : Fin Nx, (g₀ i ⬝ᵥ g₀ i) +
              (1 / 2 : ℝ) * ∑ i : Fin Nx, ((g₁ - g₀) i ⬝ᵥ (g₁ - g₀) i)) := by
          rw [vecGridNormSq_def, vecGridNormSq_def, vecGridNormSq_def]
          simp_rw [← Finset.sum_mul]
          ring
      _ = (ε ^ 2 / (2 * c ^ 2) * dt⁻¹ * dx) * ∑ i : Fin Nx, g₁ i ⬝ᵥ (g₁ i - g₀ i) := by
          rw [← hdiff]
      _ = ∑ i : Fin Nx, (ε ^ 2 / (2 * c ^ 2)) * ((g₁ i ⬝ᵥ (g₁ i - g₀ i)) / dt) * dx := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hσ_bd : ∑ i : Fin Nx, -(σaf i / (2 * c)) * (g₁ i ⬝ᵥ g₁ i) * dx ≤
      -(σ0 / (2 * c)) * vecGridNormSq dx g₁ := by
    rw [vecGridNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hg_nn : 0 ≤ g₁ i ⬝ᵥ g₁ i := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hle : -(σaf i / (2 * c)) ≤ -(σ0 / (2 * c)) := by
      have : σ0 / (2 * c) ≤ σaf i / (2 * c) :=
        div_le_div_of_nonneg_right (hσaf i) (by linarith)
      linarith
    have hm := mul_le_mul_of_nonneg_right hle (mul_nonneg hg_nn hdx.le)
    refine hm.trans_eq' (by ring) |>.trans_eq (by ring)
  have hs' : (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) *
        (vecGridNormSq dx g₁ - vecGridNormSq dx g₀ + vecGridNormSq dx (g₁ - g₀)) +
      (ε / (2 * c)) * ∑ i : Fin Nx, (g₁ i ⬝ᵥ advecOp N dx g₀ i) * dx +
      (1 / 2 : ℝ) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g₁ i) *
        deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i * dx =
      ∑ i : Fin Nx, -(σaf i / (2 * c)) * (g₁ i ⬝ᵥ g₁ i) * dx := by
    rw [hpol_g, ← hs]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hs', hσ_bd]

/-- Discrete scalar flux `Φ_i = a c T_i + ε² h_i` (`main.tex:715`). -/
def scalarFluxGrid {Nx : ℕ} (a c ε : ℝ) (T h : Fin Nx → ℝ) (i : Fin Nx) : ℝ :=
  a * c * T i + ε ^ 2 * h i

/-- Definitional expansion of `scalarFluxGrid`. -/
theorem scalarFluxGrid_def {Nx : ℕ} (a c ε : ℝ) (T h : Fin Nx → ℝ) :
    scalarFluxGrid a c ε T h = fun i ↦ a * c * T i + ε ^ 2 * h i := (rfl)

/-- `@[simp]` evaluation of `scalarFluxGrid`. -/
@[simp] theorem scalarFluxGrid_apply {Nx : ℕ} (a c ε : ℝ) (T h : Fin Nx → ℝ) (i : Fin Nx) :
    scalarFluxGrid a c ε T h i = a * c * T i + ε ^ 2 * h i := (rfl)

/-- Discrete total mass `∑_i (Φ_i / c + (c_ν / 2) T_i) Δx` (`main.tex:726`, `940`). -/
noncomputable def totalDiscreteMass {Nx : ℕ} (c c_ν dx : ℝ)
    (phi T : Fin Nx → ℝ) : ℝ :=
  ∑ i : Fin Nx, (phi i / c + (c_ν / 2) * T i) * dx

/-- Definitional expansion of `totalDiscreteMass`. -/
theorem totalDiscreteMass_def {Nx : ℕ} (c c_ν dx : ℝ) (phi T : Fin Nx → ℝ) :
    totalDiscreteMass c c_ν dx phi T = ∑ i : Fin Nx, (phi i / c + (c_ν / 2) * T i) * dx := (rfl)

/-- **Local mass conservation** for the linearized modal macro-micro scheme (`eq:ConsPhi`):
`(Φ¹_i - Φ⁰_i)/Δt + c (1/2) (b ⬝ᵥ D⁰ g¹_i) = -c σac_i h¹_i` and
`(c_ν / 2) (T¹_i - T⁰_i)/Δt = σac_i h¹_i`. -/
theorem linearModalMacMic_local_mass_conservation {N Nx : ℕ} [NeZero Nx]
    {a c c_ν ε dx dt : ℝ} (hc : c ≠ 0) (hcν : c_ν ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ} {g₀ g₁ : Fin Nx → Fin N → ℝ}
    (hstep : IsLinearModalMacMicStep N Nx a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ g₀ g₁) :
    ∀ i : Fin Nx,
      ((scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt +
        c * ((1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i)) = -c * σac i * h₁ i) ∧
      (c_ν / 2) * ((T₁ i - T₀ i) / dt) = σac i * h₁ i := by
  intro i
  rcases hstep with ⟨hmes, -, hmac⟩
  have hTdiff : T₁ i - T₀ i = ((2 / c_ν) * σac i * h₁ i) * dt := (div_eq_iff hdt).mp (hmac i)
  refine ⟨?_, ?_⟩
  · have hm := hmac i
    have he := hmes i
    have hsplit : (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt =
        a * c * ((T₁ i - T₀ i) / dt) + ε ^ 2 * ((h₁ i - h₀ i) / dt) := by
      simp only [scalarFluxGrid_apply]; ring
    rw [hsplit, hm]
    calc a * c * (2 / c_ν * σac i * h₁ i) + ε ^ 2 * ((h₁ i - h₀ i) / dt) +
          c * ((1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i))
        = c * ((ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
            (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i)) := by
          field_simp [hc]; ring
      _ = c * (-σac i * h₁ i) := by rw [he]
      _ = -c * σac i * h₁ i := by ring
  · rw [hTdiff, mul_div_cancel_right₀ _ hdt]
    field_simp [hcν]

/-- **Global mass conservation** for the linearized modal macro-micro scheme on periodic
staggered grids (`main.tex:726`). -/
theorem linearModalMacMic_global_mass_conservation {N Nx : ℕ} [NeZero Nx]
    {a c c_ν ε dx dt : ℝ} (hc : c ≠ 0) (hcν : c_ν ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ} {g₀ g₁ : Fin Nx → Fin N → ℝ}
    (hstep : IsLinearModalMacMicStep N Nx a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ g₀ g₁) :
    totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₁ h₁) T₁ =
      totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₀ h₀) T₀ := by
  have hloc := linearModalMacMic_local_mass_conservation hc hcν hdt hstep
  have hflux_zero : ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) = 0 := by
    have hlin : (∑ i : Fin Nx, momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) =
        momentCouplingVec N ⬝ᵥ (∑ i : Fin Nx, diffZero dx g₁ i) := by
      simp only [dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_apply, Finset.mul_sum]
    rw [hlin, sum_diffZero_eq_zero, dotProduct_zero]
  have hdiff : totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₁ h₁) T₁ -
      totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₀ h₀) T₀ = 0 := by
    have h1 : totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₁ h₁) T₁ -
        totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₀ h₀) T₀ =
        (dt * dx) * ∑ i : Fin Nx,
          ((scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt / c +
            (c_ν / 2) * ((T₁ i - T₀ i) / dt)) := by
      rw [totalDiscreteMass_def, totalDiscreteMass_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hc, hdt]
      ring
    have h2 : ∑ i : Fin Nx,
          ((scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt / c +
            (c_ν / 2) * ((T₁ i - T₀ i) / dt)) =
        -(1 / 2 : ℝ) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) := by
      have hterm : ∀ i : Fin Nx,
          (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt / c +
            (c_ν / 2) * ((T₁ i - T₀ i) / dt) =
          -(1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) := fun i ↦ by
        rcases hloc i with ⟨hl1, hl2⟩
        have hsum := congrArg (· / c) hl1
        calc (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt / c +
              (c_ν / 2) * ((T₁ i - T₀ i) / dt)
            = (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt / c +
                σac i * h₁ i := by rw [hl2]
          _ = ((scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt +
                c * ((1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i))) / c -
                (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) +
                σac i * h₁ i := by field_simp [hc]; ring
          _ = (-c * σac i * h₁ i) / c -
                (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) +
                σac i * h₁ i := by rw [hsum]
          _ = -(1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g₁ i) := by
              field_simp [hc]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [h1, h2, hflux_zero, mul_zero, mul_zero]
  exact sub_eq_zero.mp hdiff

end Papers.arxiv_2402_16746
