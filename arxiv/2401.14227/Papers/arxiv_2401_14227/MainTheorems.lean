module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrina Agaoglou, Michal Feckan, Michal
   Pospisil, Vassilis M. Rothos, Alexander F. Vakakis, "Periodically Forced Nonlinear
   Oscillatory Acoustic Vacuum", arXiv:2401.14227 (v1), https://arxiv.org/abs/2401.14227v1, DOI:
   https://doi.org/10.3390/axioms7040069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14227/README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Papers.arxiv_2401_14227.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_14227.MelnikovIntegrals
import Papers.arxiv_2401_14227.PicardFlow
import Papers.arxiv_2401_14227.UnperturbedFlow
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Persistence of Periodic Oscillations and Asymptotic Bifurcation Branches

Formalizes the two main persistence results of `arXiv:2401.14227v1` (Section 4) under standard
Lean axioms, combining the smooth action-angle Picard flow and bifurcation map (`PicardFlow.lean`)
with the exact finite-amplitude Melnikov reductions and `ρ → ∞` asymptotics
(`MelnikovIntegrals.lean`):

## Main declarations

* `melnikovTilde_eq_zero_of_con1`: vanishing of the scalar Melnikov determinant `\tilde M` from a
  unit-circle kernel vector `(μ₁₀, μ₂₀)` solving the reduced bifurcation equations.
* `theorem_periodic_persistence`: Theorem 1 (`th1`), persistence of `2π / P`-periodic orbits of
  the two-mode system (`eq.29`) near the resonant unperturbed orbit (`eq.34c`) for small `ε ≠ 0`
  and `(μ₁, μ₂)` near `(μ₁₀, μ₂₀)` at any simple Melnikov root.
* `corollary_asymptotic_periodic_oscillations`: Corollary 1 (`co1`), existence of continuous
  parameter branches `(μ₁(ρ, ε), μ₂(ρ, ε), β₁(ρ, ε))` on the unit circle `μ₁² + μ₂² = 1` for all
  sufficiently large `ρ` and small `ε ≠ 0` yielding `2π / P`-periodic solutions of `eq.29` near
  both the finite-`ρ` resonant orbit `eq.34c` and the `ρ → ∞` asymptotic profile `eq.34d`.
* `nonvacuity_corollary_k1_P1_branch1`, `nonvacuity_corollary_k1_P1_branch2`,
  `nonvacuity_unperturbed_k1_P1_rho3`: concrete intended-domain instantiations at `k = 1, P = 1`.

## Source correspondence

* `P7.tex` (`arXiv:2401.14227v1`), Section 4:
  `m4` (L447), `con1` (L451–455), Theorem 1 `th1` (L459–461), Corollary 1 `co1` (L515–559).

## Axioms

All results are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14227

open Real Set Filter Topology
open scoped ContDiff

/-! ### Auxiliary Linear Algebra and Calculus Helpers -/

private lemma isInvertible_of_injective_r3 (L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))
    (hL : Function.Injective L) : L.IsInvertible := by
  have hsurj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hL
  let eLin : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) := LinearEquiv.ofBijective L.toLinearMap ⟨hL, hsurj⟩
  let invCLM : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := eLin.symm.toLinearMap.toContinuousLinearMap
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse L invCLM
      (fun v ↦ eLin.symm_apply_apply v) (fun v ↦ eLin.apply_symm_apply v)
  exact ⟨e, rfl⟩

private lemma hasDerivAt_resonantK_local (k : ℕ) (P : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (resonantK k P) (-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3) ρ := by
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  have hmul : HasDerivAt (resonantK k P)
      (4 * (k : ℝ) ^ 3 * P ^ 4 * (-(2 * ρ) / (ρ ^ 2) ^ 2)) ρ :=
    ((hpow.inv (pow_ne_zero 2 hρ)).const_mul (4 * (k : ℝ) ^ 3 * P ^ 4)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by rw [resonantK_def, div_eq_mul_inv]; rfl)
  convert hmul using 1
  field_simp [hρ]
  ring

private lemma solve_linear_two_by_two {a₁₁ a₁₂ a₂₁ a₂₂ x y : ℝ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    (h1 : a₁₁ * x + a₁₂ * y = 0) (h2 : a₂₁ * x + a₂₂ * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a₁₁ * a₂₂ - a₁₂ * a₂₁) * x = 0 := by
    calc (a₁₁ * a₂₂ - a₁₂ * a₂₁) * x
        = a₂₂ * (a₁₁ * x + a₁₂ * y) - a₁₂ * (a₂₁ * x + a₂₂ * y) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hy : (a₁₁ * a₂₂ - a₁₂ * a₂₁) * y = 0 := by
    calc (a₁₁ * a₂₂ - a₁₂ * a₂₁) * y
        = a₁₁ * (a₂₁ * x + a₂₂ * y) - a₂₁ * (a₁₁ * x + a₁₂ * y) := by ring
      _ = 0 := by rw [h1, h2]; ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private lemma hasFDerivAt_trig_bilinear (c₁ c₂ Γ β₁ : ℝ) :
    HasFDerivAt
      (fun w : ℝ × ℝ ↦ c₁ * (Real.sin w.1 * Real.cos w.2) + c₂ * (Real.cos w.1 * Real.sin w.2))
      ((c₁ * Real.cos Γ * Real.cos β₁ - c₂ * Real.sin Γ * Real.sin β₁) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(c₁ * Real.sin Γ * Real.sin β₁) + c₂ * Real.cos Γ * Real.cos β₁) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Γ, β₁) := by
  have h1 := (Real.hasDerivAt_sin Γ).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := (Real.hasDerivAt_cos β₁).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_snd (𝕜 := ℝ))
  have h3 := (Real.hasDerivAt_cos Γ).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_fst (𝕜 := ℝ))
  have h4 := (Real.hasDerivAt_sin β₁).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_snd (𝕜 := ℝ))
  have hfull := ((h1.mul h2).const_mul c₁).add ((h3.mul h4).const_mul c₂)
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [Function.comp_apply]
  ring

/-! ### Section 1: Scalar Melnikov Determinant and Theorem 1 -/

/-- Any unit-circle solution `(μ₁₀, μ₂₀)` of the homogeneous linear reduced Melnikov system
forces the scalar Melnikov determinant `\tilde M(β₁₀, ρ₀)` to vanish. -/
theorem melnikovTilde_eq_zero_of_con1 {k : ℕ} {P β₁₀ ρ₀ μ₁₀ μ₂₀ : ℝ}
    (hμ₀ : μ₁₀ ^ 2 + μ₂₀ ^ 2 = 1)
    (hcon1_1 : μ₁₀ * melnikovBar11 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar12 k P β₁₀ ρ₀ = 0)
    (hcon1_2 : μ₁₀ * melnikovBar21 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar22 k P β₁₀ ρ₀ = 0) :
    melnikovTilde k P β₁₀ ρ₀ = 0 := by
  have h1 : μ₁₀ * melnikovTilde k P β₁₀ ρ₀ = 0 := by
    rw [melnikovTilde_def]
    calc _ = melnikovBar22 k P β₁₀ ρ₀ *
          (μ₁₀ * melnikovBar11 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar12 k P β₁₀ ρ₀) -
        melnikovBar12 k P β₁₀ ρ₀ *
          (μ₁₀ * melnikovBar21 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar22 k P β₁₀ ρ₀) := by ring
      _ = 0 := by rw [hcon1_1, hcon1_2]; ring
  have h2 : μ₂₀ * melnikovTilde k P β₁₀ ρ₀ = 0 := by
    rw [melnikovTilde_def]
    calc _ = melnikovBar11 k P β₁₀ ρ₀ *
          (μ₁₀ * melnikovBar21 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar22 k P β₁₀ ρ₀) -
        melnikovBar21 k P β₁₀ ρ₀ *
          (μ₁₀ * melnikovBar11 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar12 k P β₁₀ ρ₀) := by ring
      _ = 0 := by rw [hcon1_1, hcon1_2]; ring
  calc melnikovTilde k P β₁₀ ρ₀
      = (μ₁₀ ^ 2 + μ₂₀ ^ 2) * melnikovTilde k P β₁₀ ρ₀ := by rw [hμ₀, one_mul]
    _ = μ₁₀ * (μ₁₀ * melnikovTilde k P β₁₀ ρ₀) +
        μ₂₀ * (μ₂₀ * melnikovTilde k P β₁₀ ρ₀) := by ring
    _ = 0 := by rw [h1, h2]; ring

/-- Persistence of `2π / P`-periodic orbits of the perturbed two-mode acoustic-vacuum system
(`eq.29`) near the resonant unperturbed orbit (`eq.34c`) at a simple Melnikov zero. -/
theorem theorem_periodic_persistence {k : ℕ} {P β₁₀ ρ₀ μ₁₀ μ₂₀ : ℝ}
    (hk : 0 < k) (hP : 0 < P)
    (hρ₀ : rhoThreshold k P < ρ₀)
    (hcon1_1 : μ₁₀ * melnikovBar11 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar12 k P β₁₀ ρ₀ = 0)
    (hcon1_2 : μ₁₀ * melnikovBar21 k P β₁₀ ρ₀ + μ₂₀ * melnikovBar22 k P β₁₀ ρ₀ = 0)
    (hdet : melnikovJacobianDet k P μ₁₀ μ₂₀ β₁₀ ρ₀ ≠ 0) :
    ∃ (β₁ ρ : ℝ → ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ × ℝ)),
      IsOpen W ∧ (0, μ₁₀, μ₂₀) ∈ W ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ β₁ q.1 q.2.1 q.2.2) W ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ρ q.1 q.2.1 q.2.2) W ∧
      β₁ 0 μ₁₀ μ₂₀ = β₁₀ ∧ ρ 0 μ₁₀ μ₂₀ = ρ₀ ∧
      (∀ δ > 0, ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ (0, μ₁₀, μ₂₀) ∈ V ∧ V ⊆ W ∧
        ∀ ε μ₁ μ₂, (ε, μ₁, μ₂) ∈ V → μ₁ ^ 2 + μ₂ ^ 2 = 1 → ε ≠ 0 →
          rhoThreshold k P < ρ ε μ₁ μ₂ ∧
          ∃ x : ℝ → ℝ × ℝ × ℝ,
            ODE.IsNonautPeriodicODESol (forcingPeriod P)
              (twoModeVectorField k P μ₁ μ₂ (β₁ ε μ₁ μ₂) ε) x ∧
            (x 0).2.2 = ρ ε μ₁ μ₂ ∧
            ∀ τ : ℝ, ‖x τ - unpertOrbit k P (ρ ε μ₁ μ₂) τ‖ < δ) := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hρ₀_pos : 0 < ρ₀ := (rhoThreshold_pos hk hP).trans hρ₀
  have hT_pos : 0 < forcingPeriod P := forcingPeriod_pos hP
  obtain ⟨γ, Φ, U, hU, hp₀U, hγU, hΦU, hγbase, -, hΦ_zero, hΦ_per⟩ :=
    exists_paramFlow_and_bifurcationMap μ₁₀ μ₂₀ β₁₀ hk hP hρ₀
  let q₀ : ℝ × ℝ × ℝ := (0, μ₁₀, μ₂₀)
  let y₀ : ℝ × ℝ × ℝ := (resonantK k P ρ₀, β₁₀, ρ₀)
  let p₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := (q₀, y₀)
  have hMbar1_zero : melnikovBar1 k P μ₁₀ μ₂₀ β₁₀ ρ₀ = 0 := by
    rw [melnikovBar1_eq_linear hk hP μ₁₀ μ₂₀ β₁₀ hρ₀, hcon1_1]
  have hMbar2_zero : melnikovBar2 k P μ₁₀ μ₂₀ β₁₀ ρ₀ = 0 := by
    rw [melnikovBar2_eq_linear k P μ₁₀ μ₂₀ β₁₀ ρ₀, hcon1_2]
  have hΦp₀ : Φ p₀ = 0 := by
    obtain ⟨-, h1, h23⟩ := hΦ_zero p₀ hp₀U rfl
    obtain ⟨h2, h3⟩ := h23 rfl hρ₀
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [h1, aaDrift_resonantK hk hP hρ₀_pos.ne' 0]; rfl
    · rw [h2, hMbar1_zero, mul_zero]; rfl
    · rw [h3, hMbar2_zero]; rfl
  have hΦ_at : ContDiffAt ℝ (2 : ℕ∞ω) Φ p₀ := hΦU.contDiffAt (hU.mem_nhds hp₀U)
  have hΦ_diff : DifferentiableAt ℝ Φ p₀ := hΦ_at.differentiableAt (by simp)
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    fderiv ℝ Φ p₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
  have hΦ_y : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ Φ (q₀, y)) L y₀ :=
    hΦ_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right q₀ y₀)
  -- Step 1: First component of `L (1, 0, 0)` equals `c₁ > 0`.
  let c₁ : ℝ := forcingPeriod P * ρ₀ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hL_e1_fst : (L (1, 0, 0)).1 = c₁ := by
    let line : ℝ → ℝ × ℝ × ℝ := fun t ↦ (resonantK k P ρ₀ + t, β₁₀, ρ₀)
    have hline_deriv : HasDerivAt line ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0 : ℝ) :=
      HasDerivAt.prodMk ((hasDerivAt_id (0 : ℝ)).const_add (resonantK k P ρ₀))
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) β₁₀) (hasDerivAt_const (0 : ℝ) ρ₀))
    have hline_zero : line 0 = y₀ := by simp [line, y₀]
    have hcomp1 : HasDerivAt (fun t : ℝ ↦ (Φ (q₀, line t)).1) (L (1, 0, 0)).1 (0 : ℝ) := by
      have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ (Φ (q₀, y)).1)
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘L L) (line 0) := by
        rw [hline_zero]
        exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp y₀ hΦ_y
      exact h1.comp_hasDerivAt (0 : ℝ) hline_deriv
    have hev : (fun t : ℝ ↦ (Φ (q₀, line t)).1) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ aaDrift k P (resonantK k P ρ₀ + t, 0, ρ₀) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (q₀, line t)) 0 :=
        continuousAt_const.prodMk hline_deriv.continuousAt
      filter_upwards [hcont.eventually (hU.mem_nhds (by simpa only [hline_zero] using hp₀U))]
        with t ht
      exact (hΦ_zero (q₀, line t) ht rfl).2.1
    have hdrift : HasDerivAt (fun t : ℝ ↦ aaDrift k P (resonantK k P ρ₀ + t, 0, ρ₀)) c₁ 0 := by
      have hsub := ((((hasDerivAt_id (0 : ℝ)).const_add (resonantK k P ρ₀)).mul_const
        (ρ₀ ^ 2)).div_const (4 * (k : ℝ) ^ 3 * P ^ 3)).sub_const P |>.const_mul (forcingPeriod P)
      refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp only [aaDrift_def, id_eq])).congr_deriv ?_
      dsimp only [c₁]
      ring
    exact (hcomp1.congr_of_eventuallyEq hev.symm).unique hdrift
  -- Step 2: Action of `L` tangent to the resonant surface `ψ (β₁, ρ) = (resonantK k P ρ, β₁, ρ)`.
  let K' : ℝ := -(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ₀ ^ 3
  let ψ : ℝ × ℝ → ℝ × ℝ × ℝ := fun w ↦ (resonantK k P w.2, w.1, w.2)
  let dψ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (K' • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hψ_deriv : HasFDerivAt ψ dψ (β₁₀, ρ₀) := by
    have hK := (hasDerivAt_resonantK_local k P hρ₀_pos.ne').comp_hasFDerivAt (β₁₀, ρ₀)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (β₁₀, ρ₀)))
    have hfull := hK.prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (β₁₀, ρ₀))).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (β₁₀, ρ₀))))
    refine hfull.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [dψ, K']
  have hψ_base : ψ (β₁₀, ρ₀) = y₀ := rfl
  have hΦψ : HasFDerivAt (fun w : ℝ × ℝ ↦ Φ (q₀, ψ w)) (L ∘L dψ) (β₁₀, ρ₀) :=
    HasFDerivAt.comp (f := ψ) (β₁₀, ρ₀) hΦ_y hψ_deriv
  have hnear_res : ∀ᶠ w : ℝ × ℝ in 𝓝 (β₁₀, ρ₀),
      (q₀, ψ w) ∈ U ∧ rhoThreshold k P < w.2 := by
    have h1 := (continuousAt_const.prodMk hψ_deriv.continuousAt).eventually
      (hU.mem_nhds (by simpa only [hψ_base] using hp₀U))
    have h2 := (continuousAt_snd (p := (β₁₀, ρ₀))).eventually (isOpen_Ioi.mem_nhds hρ₀)
    exact h1.and h2
  have hLdψ_1 : ∀ v : ℝ × ℝ, (L (dψ v)).1 = 0 := by
    have hcomp1 : HasFDerivAt (fun w : ℝ × ℝ ↦ (Φ (q₀, ψ w)).1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘L (L ∘L dψ)) (β₁₀, ρ₀) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp (β₁₀, ρ₀) hΦψ
    have hev0 : (fun w : ℝ × ℝ ↦ (Φ (q₀, ψ w)).1) =ᶠ[𝓝 (β₁₀, ρ₀)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnear_res] with w ⟨hwU, hwρ⟩
      have hw_pos : 0 < w.2 := (rhoThreshold_pos hk hP).trans hwρ
      rw [(hΦ_zero (q₀, ψ w) hwU rfl).2.1]
      exact aaDrift_resonantK hk hP hw_pos.ne' 0
    have hzero := (hcomp1.congr_of_eventuallyEq hev0.symm).unique
      (hasFDerivAt_const (0 : ℝ) (β₁₀, ρ₀))
    intro v
    exact DFunLike.congr_fun hzero v
  let F₁ : ℝ × ℝ → ℝ := fun w ↦ melnikovBar1 k P μ₁₀ μ₂₀ w.1 w.2
  let F₂ : ℝ × ℝ → ℝ := fun w ↦ melnikovBar2 k P μ₁₀ μ₂₀ w.1 w.2
  have hF₁_fderiv : ∀ v : ℝ × ℝ, fderiv ℝ F₁ (β₁₀, ρ₀) v = ρ₀ * (L (dψ v)).2.1 := by
    let proj₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hcomp2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (Φ (q₀, ψ w)).2.1) (proj₂ ∘L (L ∘L dψ)) (β₁₀, ρ₀) :=
      proj₂.hasFDerivAt.comp (β₁₀, ρ₀) hΦψ
    have hmul := (hasFDerivAt_snd (𝕜 := ℝ) (p := (β₁₀, ρ₀))).mul hcomp2
    have hevF₁ : (fun w : ℝ × ℝ ↦ w.2 * (Φ (q₀, ψ w)).2.1) =ᶠ[𝓝 (β₁₀, ρ₀)] F₁ := by
      filter_upwards [hnear_res] with w ⟨hwU, hwρ⟩
      have hw_pos : 0 < w.2 := (rhoThreshold_pos hk hP).trans hwρ
      have h2 := ((hΦ_zero (q₀, ψ w) hwU rfl).2.2 rfl hwρ).1
      dsimp only [F₁]
      rw [h2, mul_inv_cancel_left₀ hw_pos.ne']
    have hF₁_at := hmul.congr_of_eventuallyEq hevF₁.symm
    intro v
    rw [hF₁_at.fderiv]
    have h0 : (Φ (q₀, ψ (β₁₀, ρ₀))).2.1 = 0 := by rw [hψ_base]; exact congrArg (·.2.1) hΦp₀
    simp [proj₂, h0]
  have hF₂_fderiv : ∀ v : ℝ × ℝ, fderiv ℝ F₂ (β₁₀, ρ₀) v = (L (dψ v)).2.2 := by
    let proj₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hcomp3 : HasFDerivAt (fun w : ℝ × ℝ ↦ (Φ (q₀, ψ w)).2.2) (proj₃ ∘L (L ∘L dψ)) (β₁₀, ρ₀) :=
      proj₃.hasFDerivAt.comp (β₁₀, ρ₀) hΦψ
    have hevF₂ : (fun w : ℝ × ℝ ↦ (Φ (q₀, ψ w)).2.2) =ᶠ[𝓝 (β₁₀, ρ₀)] F₂ := by
      filter_upwards [hnear_res] with w ⟨hwU, hwρ⟩
      exact ((hΦ_zero (q₀, ψ w) hwU rfl).2.2 rfl hwρ).2
    have hF₂_at := hcomp3.congr_of_eventuallyEq hevF₂.symm
    intro v
    rw [hF₂_at.fderiv]
    rfl
  -- Step 3: Injectivity (hence invertibility) of `L`.
  have hL_inv : L.IsInvertible := by
    refine isInvertible_of_injective_r3 L ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases v with ⟨dI, dβ, dρ⟩
    have hv_decomp : (dI, dβ, dρ) = (dI - K' * dρ) • ((1 : ℝ), 0, 0) + dψ (dβ, dρ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [dψ]
    have hfst0 : (L (dI, dβ, dρ)).1 = 0 := congrArg Prod.fst hv
    rw [hv_decomp, map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      hL_e1_fst, hLdψ_1 (dβ, dρ), add_zero] at hfst0
    have hdI_sub : dI - K' * dρ = 0 := (mul_eq_zero.mp hfst0).resolve_right hc₁_pos.ne'
    have hdI : dI = K' * dρ := sub_eq_zero.mp hdI_sub
    have hLdψ0 : L (dψ (dβ, dρ)) = 0 := by
      have : dψ (dβ, dρ) = (dI, dβ, dρ) := by
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        simp [dψ, hdI]
      rw [this, hv]
    have h1 : fderiv ℝ F₁ (β₁₀, ρ₀) (dβ, dρ) = 0 := by
      rw [hF₁_fderiv (dβ, dρ), hLdψ0]; simp
    have h2 : fderiv ℝ F₂ (β₁₀, ρ₀) (dβ, dρ) = 0 := by
      rw [hF₂_fderiv (dβ, dρ), hLdψ0]; rfl
    have hv2 : (dβ, dρ) = dβ • ((1 : ℝ), 0) + dρ • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hv2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1 h2
    have hdet' : fderiv ℝ F₁ (β₁₀, ρ₀) (1, 0) * fderiv ℝ F₂ (β₁₀, ρ₀) (0, 1) -
        fderiv ℝ F₁ (β₁₀, ρ₀) (0, 1) * fderiv ℝ F₂ (β₁₀, ρ₀) (1, 0) ≠ 0 := by
      simpa only [melnikovJacobianDet_def, F₁, F₂] using hdet
    obtain ⟨hdβ, hdρ⟩ :=
      solve_linear_two_by_two (x := dβ) (y := dρ) hdet' (by linarith) (by linarith)
    refine Prod.ext ?_ (Prod.ext hdβ hdρ)
    rw [hdI, hdρ, mul_zero]
    rfl
  -- Step 4: Implicit function theorem on `Φ` at `p₀`.
  have hn : (2 : ℕ∞ω) ≠ 0 := by simp
  let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := hΦ_at.implicitFunction hn hL_inv
  obtain ⟨W₁, hW₁, hq₀W₁, hgW₁⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hΦU hU hp₀U hn hL_inv
  have hg_self : g q₀ = y₀ := hΦ_at.implicitFunction_apply_self hn hL_inv
  have hg_contAt : ContinuousAt g q₀ := (hgW₁.contDiffAt (hW₁.mem_nhds hq₀W₁)).continuousAt
  have hΦg : ∀ᶠ q in 𝓝 q₀, Φ (q, g q) = 0 := by
    filter_upwards [hΦ_at.eventually_apply_implicitFunction hn hL_inv] with q hq
    rw [hq, hΦp₀]
  have hmemU : ∀ᶠ q in 𝓝 q₀, (q, g q) ∈ U :=
    (continuousAt_id.prodMk hg_contAt).eventually
      (hU.mem_nhds (by simpa only [id_eq, hg_self] using hp₀U))
  have hρ_gt : ∀ᶠ q in 𝓝 q₀, rhoThreshold k P < (g q).2.2 := by
    have hcontρ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ (g q).2.2) q₀ :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hg_contAt
    exact hcontρ.eventually (isOpen_Ioi.mem_nhds (by
      change rhoThreshold k P < (g q₀).2.2; rw [hg_self]; exact hρ₀))
  obtain ⟨W₂, hW₂sub, hW₂, hq₀W₂⟩ := mem_nhds_iff.mp (hΦg.and (hmemU.and hρ_gt))
  let W : Set (ℝ × ℝ × ℝ) := W₁ ∩ W₂
  have hW : IsOpen W := hW₁.inter hW₂
  have hq₀W : q₀ ∈ W := ⟨hq₀W₁, hq₀W₂⟩
  let β₁ : ℝ → ℝ → ℝ → ℝ := fun ε μ₁ μ₂ ↦ (g (ε, μ₁, μ₂)).2.1
  let ρ : ℝ → ℝ → ℝ → ℝ := fun ε μ₁ μ₂ ↦ (g (ε, μ₁, μ₂)).2.2
  have hgW_cont : ContinuousOn g W := hgW₁.continuousOn.mono inter_subset_left
  refine ⟨β₁, ρ, W, hW, hq₀W, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_fst.comp continuous_snd).continuousOn.comp hgW_cont (mapsTo_univ _ _))
  · exact ((continuous_snd.comp continuous_snd).continuousOn.comp hgW_cont (mapsTo_univ _ _))
  · exact congrArg (·.2.1) hg_self
  · exact congrArg (·.2.2) hg_self
  · intro δ hδ
    obtain ⟨η₁, hη₁, hprox_per⟩ :=
      exists_norm_periodic_sub_unpertOrbit_lt hk hP hρ₀ (half_pos hδ)
    obtain ⟨η₂, hη₂, hprox_unp⟩ :=
      exists_norm_unpertOrbit_sub_lt hk hP hρ₀ (half_pos hδ)
    have hγ_at : ContinuousAt γ (q₀, g q₀) := by
      rw [hg_self]; exact (hγU.contDiffAt (hU.mem_nhds hp₀U)).continuousAt
    have hγg_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ γ (q, g q)) q₀ :=
      ContinuousAt.comp (g := γ) (f := fun q ↦ (q, g q)) hγ_at
        (continuousAt_id.prodMk hg_contAt)
    have hγ_near : ∀ᶠ q in 𝓝 q₀,
        ‖γ (q, g q) - ContinuousMap.const _ (resonantK k P ρ₀, 0, ρ₀)‖ < η₁ := by
      have hball := hγg_cont.eventually (Metric.ball_mem_nhds _ hη₁)
      filter_upwards [hball] with q hq
      rw [dist_eq_norm, hg_self] at hq
      simpa only [q₀, y₀, hγbase] using hq
    have hρ_near : ∀ᶠ q in 𝓝 q₀, |(g q).2.2 - ρ₀| < η₂ := by
      have hcontρ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ (g q).2.2) q₀ :=
        (continuous_snd.comp continuous_snd).continuousAt.comp hg_contAt
      have hball := hcontρ.eventually (Metric.ball_mem_nhds _ hη₂)
      filter_upwards [hball] with q hq
      simpa only [Metric.mem_ball, Real.dist_eq, hg_self] using hq
    obtain ⟨V₀, hV₀sub, hV₀, hq₀V₀⟩ := mem_nhds_iff.mp (hγ_near.and hρ_near)
    refine ⟨W ∩ V₀, hW.inter hV₀, ⟨hq₀W, hq₀V₀⟩, inter_subset_left, ?_⟩
    intro ε μ₁ μ₂ hmem _ _
    have hW₂q := hW₂sub hmem.1.2
    have hV₀q := hV₀sub hmem.2
    refine ⟨hW₂q.2.2, ?_⟩
    obtain ⟨x, hx_per, hx_eq, hx0⟩ := hΦ_per ((ε, μ₁, μ₂), g (ε, μ₁, μ₂)) hW₂q.2.1 hW₂q.1
    refine ⟨x, hx_per, congrArg (·.2.2) hx0, fun τ ↦ ?_⟩
    have h1 := hprox_per (γ ((ε, μ₁, μ₂), g (ε, μ₁, μ₂))) x hV₀q.1 hx_per.1 hx_eq τ
    have h2 := hprox_unp (ρ ε μ₁ μ₂) hV₀q.2 τ
    calc ‖x τ - unpertOrbit k P (ρ ε μ₁ μ₂) τ‖
        = ‖(x τ - unpertOrbit k P ρ₀ τ) +
            (unpertOrbit k P ρ₀ τ - unpertOrbit k P (ρ ε μ₁ μ₂) τ)‖ := by
          congr 1; abel
      _ ≤ ‖x τ - unpertOrbit k P ρ₀ τ‖ +
            ‖unpertOrbit k P ρ₀ τ - unpertOrbit k P (ρ ε μ₁ μ₂) τ‖ := norm_add_le _ _
      _ = ‖x τ - unpertOrbit k P ρ₀ τ‖ +
            ‖unpertOrbit k P (ρ ε μ₁ μ₂) τ - unpertOrbit k P ρ₀ τ‖ := by
          rw [norm_sub_rev (unpertOrbit k P ρ₀ τ)]
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ

/-! ### Section 2: Asymptotic Bifurcation Branches and Corollary 1 -/

private lemma exists_asymptotic_branch_at_rho {k : ℕ} {P Γ₀ β₁₀ ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ)
    (hbranch : (Real.sin Γ₀ = 0 ∧ Real.sin β₁₀ = 0) ∨ (Real.cos Γ₀ = 0 ∧ Real.cos β₁₀ = 0))
    (hdetA : melnikovA₁₁ k P ρ * melnikovB₂₂ k P ρ -
      melnikovB₁₂ k P ρ * melnikovA₂₁ k P ρ ≠ 0) :
    ∃ (μ₁ μ₂ β₁ : ℝ → ℝ),
      (∃ ε₀ > 0,
        ContinuousOn μ₁ (Ioo (-ε₀) ε₀) ∧
        ContinuousOn μ₂ (Ioo (-ε₀) ε₀) ∧
        ContinuousOn β₁ (Ioo (-ε₀) ε₀) ∧
        μ₁ 0 = Real.sin Γ₀ ∧ μ₂ 0 = Real.cos Γ₀ ∧ β₁ 0 = β₁₀ ∧
        (∀ ε ∈ Ioo (-ε₀) ε₀, μ₁ ε ^ 2 + μ₂ ε ^ 2 = 1)) ∧
      (∀ δ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
        μ₁ ε ^ 2 + μ₂ ε ^ 2 = 1 ∧
        ∃ x : ℝ → ℝ × ℝ × ℝ,
          ODE.IsNonautPeriodicODESol (forcingPeriod P)
            (twoModeVectorField k P (μ₁ ε) (μ₂ ε) (β₁ ε) ε) x ∧
          (x 0).2.2 = ρ ∧
          ∀ τ : ℝ, ‖x τ - unpertOrbit k P ρ τ‖ < δ) := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hρ_pos : 0 < ρ := (rhoThreshold_pos hk hP).trans hρ
  have hT_pos : 0 < forcingPeriod P := forcingPeriod_pos hP
  obtain ⟨γ, Φ, U, hU, hp₀U, hγU, hΦU, hγbase, -, hΦ_zero, hΦ_per⟩ :=
    exists_paramFlow_and_bifurcationMap (Real.sin Γ₀) (Real.cos Γ₀) β₁₀ hk hP hρ
  let embed : ℝ × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
    fun z ↦ ((z.1, Real.sin z.2.2.1, Real.cos z.2.2.1), (z.2.1, z.2.2.2, ρ))
  have hembed_cd : ContDiff ℝ (⊤ : ℕ∞ω) embed := by
    have hε : ContDiff ℝ (⊤ : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ × ℝ) ↦ z.1) := contDiff_fst
    have hI : ContDiff ℝ (⊤ : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ × ℝ) ↦ z.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hΓ : ContDiff ℝ (⊤ : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ × ℝ) ↦ z.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hβ : ContDiff ℝ (⊤ : ℕ∞ω) (fun z : ℝ × (ℝ × ℝ × ℝ) ↦ z.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    exact (hε.prodMk ((Real.contDiff_sin.comp hΓ).prodMk (Real.contDiff_cos.comp hΓ))).prodMk
      (hI.prodMk (hβ.prodMk contDiff_const))
  let Ψ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun z ↦ Φ (embed z)
  let S : Set (ℝ × (ℝ × ℝ × ℝ)) := embed ⁻¹' U
  let y₀ : ℝ × ℝ × ℝ := (resonantK k P ρ, Γ₀, β₁₀)
  let z₀ : ℝ × (ℝ × ℝ × ℝ) := (0, y₀)
  have hS : IsOpen S := hU.preimage hembed_cd.continuous
  have hz₀S : z₀ ∈ S := hp₀U
  have hΨS : ContDiffOn ℝ (2 : ℕ∞ω) Ψ S :=
    hΦU.comp (hembed_cd.of_le le_top).contDiffOn (mapsTo_preimage _ _)
  have hΨ_at : ContDiffAt ℝ (2 : ℕ∞ω) Ψ z₀ := hΨS.contDiffAt (hS.mem_nhds hz₀S)
  have hΨ_diff : DifferentiableAt ℝ Ψ z₀ := hΨ_at.differentiableAt (by simp)
  -- Exact evaluation of `Ψ` on the resonant surface `ε = 0, I₀ = resonantK k P ρ`.
  have hΨ_res : ∀ Γ β₁, (0, (resonantK k P ρ, Γ, β₁)) ∈ S →
      (Ψ (0, (resonantK k P ρ, Γ, β₁))).1 = 0 ∧
      (Ψ (0, (resonantK k P ρ, Γ, β₁))).2.1 =
        ρ⁻¹ * (melnikovA₁₁ k P ρ * (Real.sin Γ * Real.cos β₁) +
          melnikovB₁₂ k P ρ * (Real.cos Γ * Real.sin β₁)) ∧
      (Ψ (0, (resonantK k P ρ, Γ, β₁))).2.2 =
        melnikovA₂₁ k P ρ * (Real.sin Γ * Real.cos β₁) +
          melnikovB₂₂ k P ρ * (Real.cos Γ * Real.sin β₁) := by
    intro Γ β₁ hmem
    obtain ⟨-, h1, h23⟩ := hΦ_zero (embed (0, (resonantK k P ρ, Γ, β₁))) hmem rfl
    obtain ⟨h2, h3⟩ := h23 rfl hρ
    refine ⟨?_, ?_, ?_⟩
    · change (Φ (embed (0, (resonantK k P ρ, Γ, β₁)))).1 = 0
      rw [h1, aaDrift_resonantK hk hP hρ_pos.ne' 0]
    · change (Φ (embed (0, (resonantK k P ρ, Γ, β₁)))).2.1 = _
      rw [h2, melnikovBar1_eq_linear hk hP _ _ _ hρ,
        melnikovBar11_eq_mul_cos hk hP β₁ hρ, melnikovBar12_eq_mul_sin hk hP β₁ hρ]
      ring
    · change (Φ (embed (0, (resonantK k P ρ, Γ, β₁)))).2.2 = _
      rw [h3, melnikovBar2_eq_linear,
        melnikovBar21_eq_mul_cos hP β₁ ρ, melnikovBar22_eq_mul_sin hP β₁ ρ]
      ring
  have hΨz₀ : Ψ z₀ = 0 := by
    obtain ⟨h1, h2, h3⟩ := hΨ_res Γ₀ β₁₀ hz₀S
    refine Prod.ext h1 (Prod.ext ?_ ?_)
    · rw [h2]; rcases hbranch with ⟨hΓ, hβ⟩ | ⟨hΓ, hβ⟩ <;> simp [hΓ, hβ]
    · rw [h3]; rcases hbranch with ⟨hΓ, hβ⟩ | ⟨hΓ, hβ⟩ <;> simp [hΓ, hβ]
  -- Invertibility of the `(I₀, Γ, β₁)` Fréchet derivative of `Ψ` at `z₀`.
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    fderiv ℝ Ψ z₀ ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)
  have hΨ_y : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ Ψ (0, y)) L y₀ :=
    hΨ_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (0 : ℝ) y₀)
  let c₁ : ℝ := forcingPeriod P * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hL_fst : ∀ v : ℝ × ℝ × ℝ, (L v).1 = c₁ * v.1 := by
    have hcomp1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ (Ψ (0, y)).1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘L L) y₀ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp y₀ hΨ_y
    have hev : (fun y : ℝ × ℝ × ℝ ↦ (Ψ (0, y)).1) =ᶠ[𝓝 y₀]
        fun y : ℝ × ℝ × ℝ ↦ aaDrift k P (y.1, 0, ρ) := by
      have hcont : ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ ((0 : ℝ), y)) y₀ :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.eventually (hS.mem_nhds hz₀S)] with y hy
      exact (hΦ_zero (embed (0, y)) hy rfl).2.1
    have hdrift : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ aaDrift k P (y.1, 0, ρ))
        (c₁ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) y₀ := by
      have hlin := ((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := y₀)).mul_const
        (ρ ^ 2)).mul_const (4 * (k : ℝ) ^ 3 * P ^ 3)⁻¹).sub_const P).const_mul (forcingPeriod P)
      refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp only [aaDrift_def, div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [c₁, div_eq_mul_inv]
      ring
    have heq := (hcomp1.congr_of_eventuallyEq hev.symm).unique hdrift
    intro v
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      smul_apply, smul_eq_mul] using DFunLike.congr_fun heq v
  have hL_inv : L.IsInvertible := by
    refine isInvertible_of_injective_r3 L ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases v with ⟨dI, dΓ, dβ⟩
    have hdI : dI = 0 := by
      have h0 : c₁ * dI = 0 := by rw [← hL_fst (dI, dΓ, dβ), hv]; rfl
      exact (mul_eq_zero.mp h0).resolve_left hc₁_pos.ne'
    let slice : ℝ × ℝ → ℝ × ℝ × ℝ := fun w ↦ (resonantK k P ρ, w.1, w.2)
    have hslice_deriv : HasFDerivAt slice
        ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (Γ₀, β₁₀) :=
      (hasFDerivAt_const (resonantK k P ρ) (Γ₀, β₁₀)).prodMk (hasFDerivAt_id (Γ₀, β₁₀))
    have hΨslice : HasFDerivAt (fun w : ℝ × ℝ ↦ Ψ (0, slice w))
        (L ∘L ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) (Γ₀, β₁₀) :=
      HasFDerivAt.comp (f := slice) (Γ₀, β₁₀) hΨ_y hslice_deriv
    have hnear_slice : ∀ᶠ w : ℝ × ℝ in 𝓝 (Γ₀, β₁₀), (0, slice w) ∈ S :=
      (continuousAt_const.prodMk hslice_deriv.continuousAt).eventually (hS.mem_nhds hz₀S)
    let proj₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let proj₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hcomp2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (Ψ (0, slice w)).2.1)
        (proj₂ ∘L (L ∘L ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))))
        (Γ₀, β₁₀) :=
      proj₂.hasFDerivAt.comp (Γ₀, β₁₀) hΨslice
    have hev2 : (fun w : ℝ × ℝ ↦ (Ψ (0, slice w)).2.1) =ᶠ[𝓝 (Γ₀, β₁₀)]
        fun w : ℝ × ℝ ↦ ρ⁻¹ * (melnikovA₁₁ k P ρ * (Real.sin w.1 * Real.cos w.2) +
          melnikovB₁₂ k P ρ * (Real.cos w.1 * Real.sin w.2)) := by
      filter_upwards [hnear_slice] with w hw
      exact (hΨ_res w.1 w.2 hw).2.1
    have h2_eq := (hcomp2.congr_of_eventuallyEq hev2.symm).unique
      ((hasFDerivAt_trig_bilinear (melnikovA₁₁ k P ρ) (melnikovB₁₂ k P ρ) Γ₀ β₁₀).const_mul ρ⁻¹)
    have hcomp3 : HasFDerivAt (fun w : ℝ × ℝ ↦ (Ψ (0, slice w)).2.2)
        (proj₃ ∘L (L ∘L ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))))
        (Γ₀, β₁₀) :=
      proj₃.hasFDerivAt.comp (Γ₀, β₁₀) hΨslice
    have hev3 : (fun w : ℝ × ℝ ↦ (Ψ (0, slice w)).2.2) =ᶠ[𝓝 (Γ₀, β₁₀)]
        fun w : ℝ × ℝ ↦ melnikovA₂₁ k P ρ * (Real.sin w.1 * Real.cos w.2) +
          melnikovB₂₂ k P ρ * (Real.cos w.1 * Real.sin w.2) := by
      filter_upwards [hnear_slice] with w hw
      exact (hΨ_res w.1 w.2 hw).2.2
    have h3_eq := (hcomp3.congr_of_eventuallyEq hev3.symm).unique
      (hasFDerivAt_trig_bilinear (melnikovA₂₁ k P ρ) (melnikovB₂₂ k P ρ) Γ₀ β₁₀)
    have hv_zero : L (0, dΓ, dβ) = 0 := by rwa [hdI] at hv
    have heq2 : ρ⁻¹ * ((melnikovA₁₁ k P ρ * Real.cos Γ₀ * Real.cos β₁₀ -
          melnikovB₁₂ k P ρ * Real.sin Γ₀ * Real.sin β₁₀) * dΓ +
        (-(melnikovA₁₁ k P ρ * Real.sin Γ₀ * Real.sin β₁₀) +
          melnikovB₁₂ k P ρ * Real.cos Γ₀ * Real.cos β₁₀) * dβ) = 0 := by
      have h := DFunLike.congr_fun h2_eq (dΓ, dβ)
      simp only [proj₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, add_apply, smul_eq_mul, hv_zero] at h
      exact h.symm
    have heq3 : (melnikovA₂₁ k P ρ * Real.cos Γ₀ * Real.cos β₁₀ -
          melnikovB₂₂ k P ρ * Real.sin Γ₀ * Real.sin β₁₀) * dΓ +
        (-(melnikovA₂₁ k P ρ * Real.sin Γ₀ * Real.sin β₁₀) +
          melnikovB₂₂ k P ρ * Real.cos Γ₀ * Real.cos β₁₀) * dβ = 0 := by
      have h := DFunLike.congr_fun h3_eq (dΓ, dβ)
      simp only [proj₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, add_apply, smul_eq_mul, hv_zero] at h
      exact h.symm
    have heq2' : (melnikovA₁₁ k P ρ * Real.cos Γ₀ * Real.cos β₁₀ -
          melnikovB₁₂ k P ρ * Real.sin Γ₀ * Real.sin β₁₀) * dΓ +
        (-(melnikovA₁₁ k P ρ * Real.sin Γ₀ * Real.sin β₁₀) +
          melnikovB₁₂ k P ρ * Real.cos Γ₀ * Real.cos β₁₀) * dβ = 0 :=
      (mul_eq_zero.mp heq2).resolve_left (inv_ne_zero hρ_pos.ne')
    rcases hbranch with ⟨hΓ, hβ⟩ | ⟨hΓ, hβ⟩
    · have hcosΓ : Real.cos Γ₀ ≠ 0 := by
        intro hc; have := Real.sin_sq_add_cos_sq Γ₀; rw [hΓ, hc] at this; norm_num at this
      have hcosβ : Real.cos β₁₀ ≠ 0 := by
        intro hc; have := Real.sin_sq_add_cos_sq β₁₀; rw [hβ, hc] at this; norm_num at this
      have hcc : Real.cos Γ₀ * Real.cos β₁₀ ≠ 0 := mul_ne_zero hcosΓ hcosβ
      have hl1 : melnikovA₁₁ k P ρ * dΓ + melnikovB₁₂ k P ρ * dβ = 0 := by
        have hfac : (Real.cos Γ₀ * Real.cos β₁₀) *
            (melnikovA₁₁ k P ρ * dΓ + melnikovB₁₂ k P ρ * dβ) = 0 := by
          rw [hΓ, hβ] at heq2'; linarith
        exact (mul_eq_zero.mp hfac).resolve_left hcc
      have hl2 : melnikovA₂₁ k P ρ * dΓ + melnikovB₂₂ k P ρ * dβ = 0 := by
        have hfac : (Real.cos Γ₀ * Real.cos β₁₀) *
            (melnikovA₂₁ k P ρ * dΓ + melnikovB₂₂ k P ρ * dβ) = 0 := by
          rw [hΓ, hβ] at heq3; linarith
        exact (mul_eq_zero.mp hfac).resolve_left hcc
      obtain ⟨hdΓ, hdβ⟩ := solve_linear_two_by_two hdetA hl1 hl2
      exact Prod.ext hdI (Prod.ext hdΓ hdβ)
    · have hsinΓ : Real.sin Γ₀ ≠ 0 := by
        intro hs; have := Real.sin_sq_add_cos_sq Γ₀; rw [hs, hΓ] at this; norm_num at this
      have hsinβ : Real.sin β₁₀ ≠ 0 := by
        intro hs; have := Real.sin_sq_add_cos_sq β₁₀; rw [hs, hβ] at this; norm_num at this
      have hss : Real.sin Γ₀ * Real.sin β₁₀ ≠ 0 := mul_ne_zero hsinΓ hsinβ
      have hl1 : melnikovA₁₁ k P ρ * dβ + melnikovB₁₂ k P ρ * dΓ = 0 := by
        have hfac : (Real.sin Γ₀ * Real.sin β₁₀) *
            (melnikovA₁₁ k P ρ * dβ + melnikovB₁₂ k P ρ * dΓ) = 0 := by
          rw [hΓ, hβ] at heq2'; linarith
        exact (mul_eq_zero.mp hfac).resolve_left hss
      have hl2 : melnikovA₂₁ k P ρ * dβ + melnikovB₂₂ k P ρ * dΓ = 0 := by
        have hfac : (Real.sin Γ₀ * Real.sin β₁₀) *
            (melnikovA₂₁ k P ρ * dβ + melnikovB₂₂ k P ρ * dΓ) = 0 := by
          rw [hΓ, hβ] at heq3; linarith
        exact (mul_eq_zero.mp hfac).resolve_left hss
      obtain ⟨hdβ, hdΓ⟩ := solve_linear_two_by_two hdetA hl1 hl2
      exact Prod.ext hdI (Prod.ext hdΓ hdβ)
  -- Apply the implicit function theorem to `Ψ` at `z₀`.
  have hn : (2 : ℕ∞ω) ≠ 0 := by simp
  let h : ℝ → ℝ × ℝ × ℝ := hΨ_at.implicitFunction hn hL_inv
  obtain ⟨I₁, hI₁, h0I₁, hhI₁⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hΨS hS hz₀S hn hL_inv
  have hh_self : h 0 = y₀ := hΨ_at.implicitFunction_apply_self hn hL_inv
  have hh_contAt : ContinuousAt h 0 := (hhI₁.contDiffAt (hI₁.mem_nhds h0I₁)).continuousAt
  have hΨh : ∀ᶠ ε in 𝓝 (0 : ℝ), Ψ (ε, h ε) = 0 := by
    filter_upwards [hΨ_at.eventually_apply_implicitFunction hn hL_inv] with ε hε
    rw [hε, hΨz₀]
  have hmemS : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε, h ε) ∈ S :=
    (continuousAt_id.prodMk hh_contAt).eventually
      (hS.mem_nhds (by simpa only [id_eq, hh_self] using hz₀S))
  have hI₁_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I₁ := hI₁.mem_nhds h0I₁
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I₁ ∧ Ψ (ε, h ε) = 0 ∧ (ε, h ε) ∈ S :=
    hI₁_ev.and (hΨh.and hmemS)
  obtain ⟨ε₀, hε₀, hε₀_spec⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let μ₁ : ℝ → ℝ := fun ε ↦ Real.sin (h ε).2.1
  let μ₂ : ℝ → ℝ := fun ε ↦ Real.cos (h ε).2.1
  let β₁ : ℝ → ℝ := fun ε ↦ (h ε).2.2
  have hsubI₁ : Ioo (-ε₀) ε₀ ⊆ I₁ := fun ε hε ↦
    (hε₀_spec ε (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hε)).1
  have hh_contOn : ContinuousOn h (Ioo (-ε₀) ε₀) := hhI₁.continuousOn.mono hsubI₁
  have hΓ_contOn : ContinuousOn (fun ε ↦ (h ε).2.1) (Ioo (-ε₀) ε₀) :=
    (continuous_fst.comp continuous_snd).continuousOn.comp hh_contOn (mapsTo_univ _ _)
  refine ⟨μ₁, μ₂, β₁, ⟨ε₀, hε₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Real.continuous_sin.continuousOn.comp hΓ_contOn (mapsTo_univ _ _)
  · exact Real.continuous_cos.continuousOn.comp hΓ_contOn (mapsTo_univ _ _)
  · exact (continuous_snd.comp continuous_snd).continuousOn.comp hh_contOn (mapsTo_univ _ _)
  · dsimp only [μ₁]; rw [hh_self]
  · dsimp only [μ₂]; rw [hh_self]
  · dsimp only [β₁]; rw [hh_self]
  · intro ε _; exact Real.sin_sq_add_cos_sq _
  · intro δ hδ
    obtain ⟨η, hη, hprox⟩ := exists_norm_periodic_sub_unpertOrbit_lt hk hP hρ hδ
    have hγ_at : ContinuousAt γ (embed (0, h 0)) := by
      rw [hh_self]; exact (hγU.contDiffAt (hU.mem_nhds hp₀U)).continuousAt
    have hγh_cont : ContinuousAt (fun ε : ℝ ↦ γ (embed (ε, h ε))) 0 :=
      ContinuousAt.comp (g := γ) (f := fun ε : ℝ ↦ embed (ε, h ε)) hγ_at
        (hembed_cd.continuous.continuousAt.comp (continuousAt_id.prodMk hh_contAt))
    have hγ_near : ∀ᶠ ε in 𝓝 (0 : ℝ),
        ‖γ (embed (ε, h ε)) - ContinuousMap.const _ (resonantK k P ρ, 0, ρ)‖ < η := by
      have hball := hγh_cont.eventually (Metric.ball_mem_nhds _ hη)
      filter_upwards [hball] with ε hε
      rw [dist_eq_norm, hh_self] at hε
      simpa only [embed, y₀, hγbase] using hε
    obtain ⟨ε₂, hε₂, hε₂_spec⟩ := Metric.eventually_nhds_iff_ball.mp hγ_near
    refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, fun ε hε _ ↦ ?_⟩
    have hball₀ : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε.trans_le (min_le_left _ _)
    have hball₂ : ε ∈ Metric.ball (0 : ℝ) ε₂ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε.trans_le (min_le_right _ _)
    obtain ⟨-, hΨ0, hSε⟩ := hε₀_spec ε hball₀
    have hηε := hε₂_spec ε hball₂
    refine ⟨Real.sin_sq_add_cos_sq _, ?_⟩
    obtain ⟨x, hx_per, hx_eq, hx0⟩ := hΦ_per (embed (ε, h ε)) hSε hΨ0
    exact ⟨x, hx_per, congrArg (·.2.2) hx0,
      hprox (γ (embed (ε, h ε))) x hηε hx_per.1 hx_eq⟩

/-- Asymptotic existence of two branches of `2π / P`-periodic solutions of the perturbed two-mode
acoustic-vacuum system (`eq.29`) for all sufficiently large amplitudes `ρ` and sufficiently small
`ε ≠ 0`, with unit-circle forcing ratios `(μ₁, μ₂)` approaching `(0, ±1)` with `sin β₁ = 0` or
`(±1, 0)` with `cos β₁ = 0`, and orbits approaching both the finite-`ρ` resonant orbit (`eq.34c`)
and the `ρ → ∞` limiting profiles (`eq.34d`). -/
theorem corollary_asymptotic_periodic_oscillations {k : ℕ} {P Γ₀ β₁₀ : ℝ}
    (hk : 0 < k) (hP : 0 < P)
    (hbranch : (Real.sin Γ₀ = 0 ∧ Real.sin β₁₀ = 0) ∨ (Real.cos Γ₀ = 0 ∧ Real.cos β₁₀ = 0)) :
    ∃ (R : ℝ) (μ₁ μ₂ β₁ : ℝ → ℝ → ℝ),
      rhoThreshold k P < R ∧
      (∀ ρ ≥ R,
        (∃ ε₀ > 0,
          ContinuousOn (μ₁ ρ) (Ioo (-ε₀) ε₀) ∧
          ContinuousOn (μ₂ ρ) (Ioo (-ε₀) ε₀) ∧
          ContinuousOn (β₁ ρ) (Ioo (-ε₀) ε₀) ∧
          μ₁ ρ 0 = Real.sin Γ₀ ∧ μ₂ ρ 0 = Real.cos Γ₀ ∧ β₁ ρ 0 = β₁₀ ∧
          (∀ ε ∈ Ioo (-ε₀) ε₀, μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1)) ∧
        (∀ δ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
          μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1 ∧
          ∃ x : ℝ → ℝ × ℝ × ℝ,
            ODE.IsNonautPeriodicODESol (forcingPeriod P)
              (twoModeVectorField k P (μ₁ ρ ε) (μ₂ ρ ε) (β₁ ρ ε) ε) x ∧
            (x 0).2.2 = ρ ∧
            ∀ τ : ℝ, ‖x τ - unpertOrbit k P ρ τ‖ < δ)) ∧
      (∀ δ > 0, ∃ R₁ ≥ R, ∀ ρ ≥ R₁, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
        μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1 ∧
        ∃ x : ℝ → ℝ × ℝ × ℝ,
          ODE.IsNonautPeriodicODESol (forcingPeriod P)
            (twoModeVectorField k P (μ₁ ρ ε) (μ₂ ρ ε) (β₁ ρ ε) ε) x ∧
          (x 0).2.2 = ρ ∧
          ∀ τ ∈ Icc (0 : ℝ) (forcingPeriod P), |(x τ).1 - asympTheta P τ| < δ) ∧
      (∀ τ ∈ Icc (0 : ℝ) (forcingPeriod P), ∀ δ > 0,
        ∃ R₁ ≥ R, ∀ ρ ≥ R₁, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
          μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1 ∧
          ∃ x : ℝ → ℝ × ℝ × ℝ,
            ODE.IsNonautPeriodicODESol (forcingPeriod P)
              (twoModeVectorField k P (μ₁ ρ ε) (μ₂ ρ ε) (β₁ ρ ε) ε) x ∧
            (x 0).2.2 = ρ ∧
            |(x τ).1 - asympTheta P τ| < δ ∧
            |(x τ).2.1 - asympDelta P τ| < δ) := by
  classical
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_melnikovAmplitudeDet_ne_zero hk hP)
  let R : ℝ := max R₀ (rhoThreshold k P + 1)
  have hR_gt : rhoThreshold k P < R :=
    lt_of_lt_of_le (by linarith) (le_max_right R₀ (rhoThreshold k P + 1))
  have hbranch_at : ∀ ρ : ℝ, R ≤ ρ →
      ∃ (f : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)),
        (∃ ε₀ > 0,
          ContinuousOn f.1 (Ioo (-ε₀) ε₀) ∧
          ContinuousOn f.2.1 (Ioo (-ε₀) ε₀) ∧
          ContinuousOn f.2.2 (Ioo (-ε₀) ε₀) ∧
          f.1 0 = Real.sin Γ₀ ∧ f.2.1 0 = Real.cos Γ₀ ∧ f.2.2 0 = β₁₀ ∧
          (∀ ε ∈ Ioo (-ε₀) ε₀, f.1 ε ^ 2 + f.2.1 ε ^ 2 = 1)) ∧
        (∀ δ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
          f.1 ε ^ 2 + f.2.1 ε ^ 2 = 1 ∧
          ∃ x : ℝ → ℝ × ℝ × ℝ,
            ODE.IsNonautPeriodicODESol (forcingPeriod P)
              (twoModeVectorField k P (f.1 ε) (f.2.1 ε) (f.2.2 ε) ε) x ∧
            (x 0).2.2 = ρ ∧
            ∀ τ : ℝ, ‖x τ - unpertOrbit k P ρ τ‖ < δ) := by
    intro ρ hρR
    have hρ_gt : rhoThreshold k P < ρ := lt_of_lt_of_le hR_gt hρR
    have hdetA := hR₀ ρ (le_trans (le_max_left _ _) hρR)
    obtain ⟨m₁, m₂, b₁, hreg, hex⟩ := exists_asymptotic_branch_at_rho hk hP hρ_gt hbranch hdetA
    exact ⟨(m₁, m₂, b₁), hreg, hex⟩
  let chosen (ρ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : R ≤ ρ then Classical.choose (hbranch_at ρ h) else (0, 0, 0)
  let μ₁ : ℝ → ℝ → ℝ := fun ρ ↦ (chosen ρ).1
  let μ₂ : ℝ → ℝ → ℝ := fun ρ ↦ (chosen ρ).2.1
  let β₁ : ℝ → ℝ → ℝ := fun ρ ↦ (chosen ρ).2.2
  have hspec : ∀ ρ ≥ R,
      (∃ ε₀ > 0,
        ContinuousOn (μ₁ ρ) (Ioo (-ε₀) ε₀) ∧
        ContinuousOn (μ₂ ρ) (Ioo (-ε₀) ε₀) ∧
        ContinuousOn (β₁ ρ) (Ioo (-ε₀) ε₀) ∧
        μ₁ ρ 0 = Real.sin Γ₀ ∧ μ₂ ρ 0 = Real.cos Γ₀ ∧ β₁ ρ 0 = β₁₀ ∧
        (∀ ε ∈ Ioo (-ε₀) ε₀, μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1)) ∧
      (∀ δ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
        μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1 ∧
        ∃ x : ℝ → ℝ × ℝ × ℝ,
          ODE.IsNonautPeriodicODESol (forcingPeriod P)
            (twoModeVectorField k P (μ₁ ρ ε) (μ₂ ρ ε) (β₁ ρ ε) ε) x ∧
          (x 0).2.2 = ρ ∧
          ∀ τ : ℝ, ‖x τ - unpertOrbit k P ρ τ‖ < δ) := by
    intro ρ hρR
    have hch : chosen ρ = Classical.choose (hbranch_at ρ hρR) := by
      dsimp only [chosen]; split_ifs with h
      · rfl
      · exact absurd hρR h
    simpa only [μ₁, μ₂, β₁, hch] using Classical.choose_spec (hbranch_at ρ hρR)
  refine ⟨R, μ₁, μ₂, β₁, hR_gt, hspec, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨Rθ, hRθ⟩ := tendstoUniformlyOn_unpertTheta_atTop hk hP (δ / 2) (half_pos hδ)
    refine ⟨max R Rθ, le_max_left _ _, fun ρ hρ ↦ ?_⟩
    obtain ⟨ε₁, hε₁, hsol⟩ := (hspec ρ (le_trans (le_max_left _ _) hρ)).2 (δ / 2) (half_pos hδ)
    refine ⟨ε₁, hε₁, fun ε hε hε0 ↦ ?_⟩
    obtain ⟨hunit, x, hx_per, hx0, hprox⟩ := hsol ε hε hε0
    refine ⟨hunit, x, hx_per, hx0, fun τ hτ ↦ ?_⟩
    have h1 : |(x τ).1 - unpertTheta k P ρ τ| < δ / 2 := by
      have hle : |(x τ).1 - unpertTheta k P ρ τ| ≤ ‖x τ - unpertOrbit k P ρ τ‖ := by
        simpa only [Real.norm_eq_abs, Prod.fst_sub, unpertOrbit_def] using
          norm_fst_le (x τ - unpertOrbit k P ρ τ)
      exact hle.trans_lt (hprox τ)
    have h2 : |unpertTheta k P ρ τ - asympTheta P τ| < δ / 2 :=
      hRθ ρ (le_trans (le_max_right _ _) hρ) τ hτ
    calc |(x τ).1 - asympTheta P τ|
        = |((x τ).1 - unpertTheta k P ρ τ) + (unpertTheta k P ρ τ - asympTheta P τ)| := by
          ring_nf
      _ ≤ |(x τ).1 - unpertTheta k P ρ τ| + |unpertTheta k P ρ τ - asympTheta P τ| :=
          abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  · intro τ hτ δ hδ
    obtain ⟨Rθ, hRθ⟩ := tendstoUniformlyOn_unpertTheta_atTop hk hP (δ / 2) (half_pos hδ)
    obtain ⟨RΔ, hRΔ⟩ :=
      Metric.tendsto_atTop.mp (tendsto_unpertDelta_atTop hk hP hτ) (δ / 2) (half_pos hδ)
    refine ⟨max R (max Rθ RΔ), le_max_left _ _, fun ρ hρ ↦ ?_⟩
    have hρR : R ≤ ρ := le_trans (le_max_left _ _) hρ
    have hρθ : Rθ ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρ
    have hρΔ : RΔ ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρ
    obtain ⟨ε₁, hε₁, hsol⟩ := (hspec ρ hρR).2 (δ / 2) (half_pos hδ)
    refine ⟨ε₁, hε₁, fun ε hε hε0 ↦ ?_⟩
    obtain ⟨hunit, x, hx_per, hx0, hprox⟩ := hsol ε hε hε0
    refine ⟨hunit, x, hx_per, hx0, ?_, ?_⟩
    · have h1 : |(x τ).1 - unpertTheta k P ρ τ| < δ / 2 := by
        have hle : |(x τ).1 - unpertTheta k P ρ τ| ≤ ‖x τ - unpertOrbit k P ρ τ‖ := by
          simpa only [Real.norm_eq_abs, Prod.fst_sub, unpertOrbit_def] using
            norm_fst_le (x τ - unpertOrbit k P ρ τ)
        exact hle.trans_lt (hprox τ)
      have h2 := hRθ ρ hρθ τ hτ
      calc |(x τ).1 - asympTheta P τ|
          = |((x τ).1 - unpertTheta k P ρ τ) + (unpertTheta k P ρ τ - asympTheta P τ)| := by
            ring_nf
        _ ≤ |(x τ).1 - unpertTheta k P ρ τ| + |unpertTheta k P ρ τ - asympTheta P τ| :=
            abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    · have h1 : |(x τ).2.1 - unpertDelta k P ρ τ| < δ / 2 := by
        have hle : |(x τ).2.1 - unpertDelta k P ρ τ| ≤ ‖x τ - unpertOrbit k P ρ τ‖ := by
          have hfst := norm_fst_le (x τ - unpertOrbit k P ρ τ).2
          have hsnd := norm_snd_le (x τ - unpertOrbit k P ρ τ)
          simpa only [Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, unpertOrbit_def] using
            hfst.trans hsnd
        exact hle.trans_lt (hprox τ)
      have h2 : |unpertDelta k P ρ τ - asympDelta P τ| < δ / 2 := by
        simpa only [Real.dist_eq] using hRΔ ρ hρΔ
      calc |(x τ).2.1 - asympDelta P τ|
          = |((x τ).2.1 - unpertDelta k P ρ τ) + (unpertDelta k P ρ τ - asympDelta P τ)| := by
            ring_nf
        _ ≤ |(x τ).2.1 - unpertDelta k P ρ τ| + |unpertDelta k P ρ τ - asympDelta P τ| :=
            abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ

/-! ### Section 3: Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness of Branch 1 of `corollary_asymptotic_periodic_oscillations` at
`k = 1`, `P = 1`, `Γ₀ = 0`, `β₁₀ = 0`, yielding `2π`-periodic solutions of `eq.29` with
`(μ₁, μ₂) → (0, 1)` and `β₁ → 0`. -/
theorem nonvacuity_corollary_k1_P1_branch1 :
    ∃ (R : ℝ) (μ₁ μ₂ β₁ : ℝ → ℝ → ℝ),
      2 < R ∧
      ∀ ρ ≥ R,
        (∃ ε₀ > 0,
          ContinuousOn (μ₁ ρ) (Ioo (-ε₀) ε₀) ∧
          ContinuousOn (μ₂ ρ) (Ioo (-ε₀) ε₀) ∧
          ContinuousOn (β₁ ρ) (Ioo (-ε₀) ε₀) ∧
          μ₁ ρ 0 = 0 ∧ μ₂ ρ 0 = 1 ∧ β₁ ρ 0 = 0 ∧
          (∀ ε ∈ Ioo (-ε₀) ε₀, μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1)) ∧
        (∀ δ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
          μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1 ∧
          ∃ x : ℝ → ℝ × ℝ × ℝ,
            ODE.IsNonautPeriodicODESol (2 * Real.pi)
              (twoModeVectorField 1 1 (μ₁ ρ ε) (μ₂ ρ ε) (β₁ ρ ε) ε) x ∧
            (x 0).2.2 = ρ ∧
            ∀ τ : ℝ, ‖x τ - unpertOrbit 1 1 ρ τ‖ < δ) := by
  have hbr : (Real.sin 0 = 0 ∧ Real.sin 0 = 0) ∨ (Real.cos 0 = 0 ∧ Real.cos 0 = 0) :=
    Or.inl ⟨Real.sin_zero, Real.sin_zero⟩
  obtain ⟨R, μ₁, μ₂, β₁, hR, hspec, -, -⟩ :=
    corollary_asymptotic_periodic_oscillations (k := 1) (P := 1) (Γ₀ := 0) (β₁₀ := 0)
      Nat.one_pos zero_lt_one hbr
  have hth : rhoThreshold 1 1 = 2 := by rw [rhoThreshold_def]; norm_num
  have hper : forcingPeriod 1 = 2 * Real.pi := by rw [forcingPeriod_def]; ring
  refine ⟨R, μ₁, μ₂, β₁, by rwa [hth] at hR, fun ρ hρ ↦ ?_⟩
  obtain ⟨⟨ε₀, hε₀, hc₁, hc₂, hc₃, hμ₁0, hμ₂0, hβ₁0, hunit⟩, hex⟩ := hspec ρ hρ
  rw [Real.sin_zero] at hμ₁0
  rw [Real.cos_zero] at hμ₂0
  refine ⟨⟨ε₀, hε₀, hc₁, hc₂, hc₃, hμ₁0, hμ₂0, hβ₁0, hunit⟩, ?_⟩
  simpa only [hper] using hex

/-- Concrete intended-domain witness of Branch 2 of `corollary_asymptotic_periodic_oscillations` at
`k = 1`, `P = 1`, `Γ₀ = π / 2`, `β₁₀ = π / 2`, yielding `2π`-periodic solutions of `eq.29` with
`(μ₁, μ₂) → (1, 0)` and `β₁ → π / 2`. -/
theorem nonvacuity_corollary_k1_P1_branch2 :
    ∃ (R : ℝ) (μ₁ μ₂ β₁ : ℝ → ℝ → ℝ),
      2 < R ∧
      ∀ ρ ≥ R,
        (∃ ε₀ > 0,
          ContinuousOn (μ₁ ρ) (Ioo (-ε₀) ε₀) ∧
          ContinuousOn (μ₂ ρ) (Ioo (-ε₀) ε₀) ∧
          ContinuousOn (β₁ ρ) (Ioo (-ε₀) ε₀) ∧
          μ₁ ρ 0 = 1 ∧ μ₂ ρ 0 = 0 ∧ β₁ ρ 0 = Real.pi / 2 ∧
          (∀ ε ∈ Ioo (-ε₀) ε₀, μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1)) ∧
        (∀ δ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ → ε ≠ 0 →
          μ₁ ρ ε ^ 2 + μ₂ ρ ε ^ 2 = 1 ∧
          ∃ x : ℝ → ℝ × ℝ × ℝ,
            ODE.IsNonautPeriodicODESol (2 * Real.pi)
              (twoModeVectorField 1 1 (μ₁ ρ ε) (μ₂ ρ ε) (β₁ ρ ε) ε) x ∧
            (x 0).2.2 = ρ ∧
            ∀ τ : ℝ, ‖x τ - unpertOrbit 1 1 ρ τ‖ < δ) := by
  have hbr : (Real.sin (Real.pi / 2) = 0 ∧ Real.sin (Real.pi / 2) = 0) ∨
      (Real.cos (Real.pi / 2) = 0 ∧ Real.cos (Real.pi / 2) = 0) :=
    Or.inr ⟨Real.cos_pi_div_two, Real.cos_pi_div_two⟩
  obtain ⟨R, μ₁, μ₂, β₁, hR, hspec, -, -⟩ :=
    corollary_asymptotic_periodic_oscillations (k := 1) (P := 1)
      (Γ₀ := Real.pi / 2) (β₁₀ := Real.pi / 2) Nat.one_pos zero_lt_one hbr
  have hth : rhoThreshold 1 1 = 2 := by rw [rhoThreshold_def]; norm_num
  have hper : forcingPeriod 1 = 2 * Real.pi := by rw [forcingPeriod_def]; ring
  refine ⟨R, μ₁, μ₂, β₁, by rwa [hth] at hR, fun ρ hρ ↦ ?_⟩
  obtain ⟨⟨ε₀, hε₀, hc₁, hc₂, hc₃, hμ₁0, hμ₂0, hβ₁0, hunit⟩, hex⟩ := hspec ρ hρ
  rw [Real.sin_pi_div_two] at hμ₁0
  rw [Real.cos_pi_div_two] at hμ₂0
  refine ⟨⟨ε₀, hε₀, hc₁, hc₂, hc₃, hμ₁0, hμ₂0, hβ₁0, hunit⟩, ?_⟩
  simpa only [hper] using hex

/-- Concrete unperturbed `2π`-periodic orbit witness at `k = 1`, `P = 1`, `ρ = 3 > 2`. -/
theorem nonvacuity_unperturbed_k1_P1_rho3 :
    ODE.IsNonautPeriodicODESol (2 * Real.pi)
      (twoModeVectorField 1 1 0 1 0 0) (unpertOrbit 1 1 3) := by
  have hρ : rhoThreshold 1 1 < 3 := by rw [rhoThreshold_def]; norm_num
  have hper : forcingPeriod 1 = 2 * Real.pi := by rw [forcingPeriod_def]; ring
  simpa only [hper] using
    unpertOrbit_isNonautPeriodicODESol (k := 1) (P := 1) (ρ := 3) 0 1 0
      Nat.one_pos zero_lt_one hρ

end Papers.arxiv_2401_14227

end
