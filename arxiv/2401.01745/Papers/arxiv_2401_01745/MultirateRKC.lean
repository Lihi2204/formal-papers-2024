module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevRatioBounds
public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStageRecurrence
public import Papers.arxiv_2401_01745.ExponentialMultirate
public import Papers.arxiv_2401_01745.Monodomain

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Explicit Stabilized RKC, Multirate RKC, Monodomain Splitting, and Power Iteration

Formalization of Sections 3.1, 3.3, 3.4 (`src/mES.tex`) and Appendix A (`src/app_power_it.tex`) of
`arXiv:2401.01745` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Standard damped first-order RKC step (`algo:rkc`), quadratic stage scaling, universal trough
  lower bound `-(1 + ε)⁻¹ ≤ R_s^ε(z)` on `[-β(ε) s², 0]`, oscillation-band bound
  `|R_s^ε(z)| ≤ (1 + ε)⁻¹`, and explicit refutation witness `rkc_damping_one_minus_eps_refuted`
  clarifying `src/mES.tex:81`.
* Full multirate RKC step (`algo:mRKC`), evaluation-count and stability-product estimates
  (`eq:s_approx`, `eq:sm_approx`), and gating-variable splitting (`eq:mono_in_FS`,
  `rem:splitting`).
* Nonlinear power iteration (`algo:powiter`), exact Cauchy–Schwarz Rayleigh quotient lower bound
  (`app_power_it.tex:48`), Fréchet derivative limits as `δ → 0⁺`, and upper bounds via
  `Matrix.IsHermitian.eigenvaluesInc`.

## Formalization Notes

* `src/mES.tex:81` states `|R_s(z)| ≤ 1 - ε` on `[-β s², -δ]`; the sharp damped bound on the
  oscillation band is `(1 + ε)⁻¹ > 1 - ε` (`rkc_damping_one_minus_eps_refuted`).
-/

public section

namespace Papers.arxiv_2401_01745

open Filter NumericalAnalysis Polynomial Polynomial.Chebyshev Set Topology
open scoped InnerProductSpace

/-! ### Explicit Stabilized RKC Step and Damped Stability Bounds (`src/mES.tex` §3.1) -/

section RKCAlgorithm

/-- Default RKC damping parameter `ε = 1 / 20`. -/
noncomputable def rkcDefaultEps : ℝ := 1 / 20

/-- Definitional unfolding of `rkcDefaultEps`. -/
theorem rkcDefaultEps_def : rkcDefaultEps = (1 / 20 : ℝ) := by rfl

/-- Stage-count selector `⌈√(Δt * ρ / β(ε))⌉` for damped RKC. -/
noncomputable def rkcGetStages (Δt ρ ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (Δt * ρ / rkcBeta ε))

/-- Definitional unfolding of `rkcGetStages`. -/
theorem rkcGetStages_def :
    rkcGetStages = fun Δt ρ ε ↦ Nat.ceil (Real.sqrt (Δt * ρ / rkcBeta ε)) := by rfl

/-- Evaluation formula for `rkcGetStages`. -/
@[simp, grind =]
theorem rkcGetStages_apply (Δt ρ ε : ℝ) :
    rkcGetStages Δt ρ ε = Nat.ceil (Real.sqrt (Δt * ρ / rkcBeta ε)) := by rfl

/-- Quadratic RKC stability domain length `ℓ_s = β(ε) s²`. -/
noncomputable def rkcStabilityDomain (s : ℕ) (ε : ℝ) : ℝ :=
  rkcBeta ε * (s : ℝ) ^ 2

/-- Definitional unfolding of `rkcStabilityDomain`. -/
theorem rkcStabilityDomain_def :
    rkcStabilityDomain = fun (s : ℕ) (ε : ℝ) ↦ rkcBeta ε * (s : ℝ) ^ 2 := by rfl

/-- Evaluation formula for `rkcStabilityDomain`. -/
@[simp, grind =]
theorem rkcStabilityDomain_apply (s : ℕ) (ε : ℝ) :
    rkcStabilityDomain s ε = rkcBeta ε * (s : ℝ) ^ 2 := by rfl

/-- One step of the explicit damped first-order RKC method (`algo:rkc`). -/
noncomputable def rkcStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (y : E) (Δt : ℝ) (f : ℝ → E → E) (ρ ε : ℝ) : E :=
  let s := max 1 (rkcGetStages Δt ρ ε)
  rkcStageIter s ε Δt f t y s

/-- Definitional unfolding of `rkcStep`. -/
theorem rkcStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @rkcStep E _ _ = fun t y Δt f ρ ε ↦
      let s := max 1 (rkcGetStages Δt ρ ε)
      rkcStageIter s ε Δt f t y s := by rfl

/-- Evaluation formula for `rkcStep`. -/
@[simp, grind =]
theorem rkcStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (y : E) (Δt : ℝ) (f : ℝ → E → E) (ρ ε : ℝ) :
    rkcStep t y Δt f ρ ε =
      rkcStageIter (max 1 (rkcGetStages Δt ρ ε)) ε Δt f t y (max 1 (rkcGetStages Δt ρ ε)) := by
  rfl

/-- Positivity of `rkcBeta ε` for `ε < 3 / 2`. -/
theorem rkcBeta_pos_of_lt {ε : ℝ} (hε : ε < 3 / 2) : 0 < rkcBeta ε := by
  rw [rkcBeta_def]; linarith

/-- Exact value `rkcBeta rkcDefaultEps = 29 / 15` at the default damping `1 / 20`. -/
theorem rkcBeta_default_eq : rkcBeta rkcDefaultEps = 29 / 15 := by
  rw [rkcBeta_def, rkcDefaultEps_def]; norm_num

/-- Stage-selection stability guarantee `Δt * ρ ≤ rkcBeta ε * s²`. -/
theorem mul_le_rkcStabilityDomain_getStages {Δt ρ ε : ℝ} (hΔt : 0 ≤ Δt) (hρ : 0 ≤ ρ)
    (hε : ε < 3 / 2) : Δt * ρ ≤ rkcStabilityDomain (rkcGetStages Δt ρ ε) ε := by
  have hβ : 0 < rkcBeta ε := rkcBeta_pos_of_lt hε
  have hrad : 0 ≤ Δt * ρ / rkcBeta ε := div_nonneg (mul_nonneg hΔt hρ) hβ.le
  have hceil : Real.sqrt (Δt * ρ / rkcBeta ε) ≤ (rkcGetStages Δt ρ ε : ℝ) := by
    rw [rkcGetStages_apply]; exact Nat.le_ceil _
  have hsq : Δt * ρ / rkcBeta ε ≤ (rkcGetStages Δt ρ ε : ℝ) ^ 2 :=
    (Real.sq_sqrt hrad).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) hceil 2
  rw [rkcStabilityDomain_apply]
  exact (div_le_iff₀' hβ).mp hsq

/-- Stage-selection stability guarantee for `max 1 (rkcGetStages Δt ρ ε)`. -/
theorem mul_le_rkcStabilityDomain_max_getStages {Δt ρ ε : ℝ} (hΔt : 0 ≤ Δt) (hρ : 0 ≤ ρ)
    (hε : ε < 3 / 2) : Δt * ρ ≤ rkcStabilityDomain (max 1 (rkcGetStages Δt ρ ε)) ε := by
  have hβ : 0 < rkcBeta ε := rkcBeta_pos_of_lt hε
  have hle : (rkcGetStages Δt ρ ε : ℝ) ≤ (max 1 (rkcGetStages Δt ρ ε) : ℕ) := by
    exact_mod_cast le_max_right 1 (rkcGetStages Δt ρ ε)
  refine (mul_le_rkcStabilityDomain_getStages hΔt hρ hε).trans ?_
  rw [rkcStabilityDomain_apply, rkcStabilityDomain_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) hβ.le

/-- Upper bound on the stage count `rkcGetStages Δt ρ ε`: `< √(Δt * ρ / β(ε)) + 1`. -/
theorem rkcGetStages_lt_sqrt_add_one (Δt ρ ε : ℝ) :
    (rkcGetStages Δt ρ ε : ℝ) < Real.sqrt (Δt * ρ / rkcBeta ε) + 1 := by
  rw [rkcGetStages_apply]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

/-- Quadratic scaling of the stability domain: `rkcStabilityDomain (k * s) ε = k² *
rkcStabilityDomain s ε`. -/
theorem rkcStabilityDomain_quadratic_scaling (k s : ℕ) (ε : ℝ) :
    rkcStabilityDomain (k * s) ε = (k : ℝ) ^ 2 * rkcStabilityDomain s ε := by
  simp only [rkcStabilityDomain_apply, Nat.cast_mul]; ring

/-- Containment of the quadratic stability domain inside `rkcStabilityLimit`. -/
theorem rkcStabilityDomain_le_rkcStabilityLimit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    rkcStabilityDomain s ε ≤ rkcStabilityLimit s ε := by
  rw [rkcStabilityDomain_apply]; exact rkcBeta_mul_sq_le_rkcStabilityLimit hs hε

/-- Exact evaluation of `rkcStep` on a linear vector field `u ↦ λ • u`. -/
theorem rkcStep_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (y : E) (Δt lam ρ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    rkcStep t y Δt (fun _ u ↦ lam • u) ρ ε =
      rkcStabilityPoly (max 1 (rkcGetStages Δt ρ ε)) ε (Δt * lam) • y := by
  rw [rkcStep_apply]
  simpa only [add_zero, smul_zero] using
    rkcStageIter_affine (E := E) (le_max_left 1 (rkcGetStages Δt ρ ε)) hε Δt lam 0 t y

/-- On `[-β(ε) s², 0]`, `-(1 + ε)⁻¹ ≤ R_s^ε(z) ≤ 1`. -/
theorem rkcStabilityPoly_bounds_on_domain {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℝ} (hz : z ∈ Set.Icc (-rkcStabilityDomain s ε) 0) :
    -(1 + ε)⁻¹ ≤ rkcStabilityPoly s ε z ∧ rkcStabilityPoly s ε z ≤ 1 := by
  rw [rkcStabilityDomain_apply] at hz
  have hlo := neg_inv_one_add_le_rkcStabilityPoly hs hε hz
  have hlim : -rkcStabilityLimit s ε ≤ z :=
    (neg_le_neg_iff.mpr (rkcBeta_mul_sq_le_rkcStabilityLimit hs hε)).trans hz.1
  exact ⟨hlo, (abs_le.mp (abs_rkcStabilityPoly_le_one hs hε ⟨hlim, hz.2⟩)).2⟩

/-- Sharp lower bound `1 / s² ≤ ω₁(s, ε)` for all `s ≥ 1` and `ε ≥ 0`. -/
theorem inv_sq_le_rkcOmegaOne {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    1 / (s : ℝ) ^ 2 ≤ rkcOmegaOne s ε := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [rkcOmegaOne_zero_damping]
  · set ω₀ := rkcOmegaZero s ε
    have hω₀_gt : 1 < ω₀ := one_lt_rkcOmegaZero hs hε_pos
    set θ : ℝ := Real.arcosh ω₀
    have hθ_pos : 0 < θ := Real.arcosh_pos hω₀_gt
    have hcosh : Real.cosh θ = ω₀ := Real.cosh_arcosh hω₀_gt.le
    have hsh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    set u : ℝ := (s : ℝ) * θ
    have hu_pos : 0 < u := mul_pos hs_pos hθ_pos
    have hT : (T ℝ s).eval ω₀ = Real.cosh u := by rw [← hcosh, T_real_cosh, Int.cast_natCast]
    have hU_mul : (U ℝ (s - 1 : ℕ)).eval ω₀ * Real.sinh θ = Real.sinh u := by
      have h := U_real_cosh θ ((s - 1 : ℕ) : ℤ)
      rw [hcosh, Int.cast_natCast] at h
      have hadd : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        have : s - 1 + 1 = s := Nat.sub_add_cancel hs
        exact_mod_cast this
      rwa [hadd] at h
    have hU : (U ℝ (s - 1 : ℕ)).eval ω₀ = Real.sinh u / Real.sinh θ :=
      eq_div_of_mul_eq hsh_pos.ne' hU_mul
    have hsin_lt : Real.sinh u < u * Real.cosh u := by
      let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
      have hf_d : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t ↦
        (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
          (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
      have hmono : StrictMonoOn f (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0)
          ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
          fun t ht ↦ ?_
        rw [interior_Ici] at ht
        rw [(hf_d t).deriv]
        exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
      have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu_pos.le hu_pos
      dsimp only [f] at hlt
      simp only [zero_mul, Real.sinh_zero, sub_self] at hlt
      linarith
    have hprod_lt : (s : ℝ) * θ * Real.sinh u < (s : ℝ) * Real.sinh θ * (u * Real.cosh u) :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.mpr hθ_pos) hs_pos)
        hsin_lt (by positivity) (by positivity)
    have hω1_eq : rkcOmegaOne s ε = Real.cosh u * Real.sinh θ / ((s : ℝ) * Real.sinh u) := by
      rw [rkcOmegaOne_eq_div_U hs]
      change (T ℝ s).eval ω₀ / ((s : ℝ) * (U ℝ (s - 1 : ℕ)).eval ω₀) = _
      rw [hT, hU]
      field_simp [hs_pos.ne', hsh_pos.ne', (Real.sinh_pos_iff.mpr hu_pos).ne']
    rw [hω1_eq, div_le_div_iff₀ (pow_pos hs_pos 2)
      (mul_pos hs_pos (Real.sinh_pos_iff.mpr hu_pos))]
    calc 1 * ((s : ℝ) * Real.sinh u) = (s : ℝ) * θ * Real.sinh u / θ := by
          field_simp [hθ_pos.ne']
      _ ≤ (s : ℝ) * Real.sinh θ * (u * Real.cosh u) / θ :=
          (div_lt_div_of_pos_right hprod_lt hθ_pos).le
      _ = Real.cosh u * Real.sinh θ * (s : ℝ) ^ 2 := by
          dsimp only [u]; field_simp [hθ_pos.ne']

/-- Damped stability bound `|R_s^ε(z)| ≤ (1 + ε)⁻¹` on the Chebyshev oscillation band
`[-β(ε) s², (1 - ω₀(s, ε)) / ω₁(s, ε)]`. -/
theorem abs_rkcStabilityPoly_le_inv_one_add_of_le {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℝ} (hz : z ∈ Set.Icc (-rkcStabilityDomain s ε)
      ((1 - rkcOmegaZero s ε) / rkcOmegaOne s ε)) :
    |rkcStabilityPoly s ε z| ≤ (1 + ε)⁻¹ := by
  have hω1_pos : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs hε
  have hT_lb : 1 + ε ≤ (T ℝ s).eval (rkcOmegaZero s ε) := one_add_le_eval_T_rkcOmegaZero hs hε
  have hT_pos : 0 < (T ℝ s).eval (rkcOmegaZero s ε) := by linarith
  have hx_lo : -1 ≤ rkcOmegaZero s ε + rkcOmegaOne s ε * z := by
    have h1 := neg_one_le_rkcOmegaZero_sub_rkcOmegaOne_mul_rkcBeta hs hε
    have hz1 : -(rkcBeta ε * (s : ℝ) ^ 2) ≤ z := by simpa [rkcStabilityDomain_apply] using hz.1
    have h2 : -(rkcBeta ε * (s : ℝ) ^ 2) * rkcOmegaOne s ε ≤ z * rkcOmegaOne s ε :=
      mul_le_mul_of_nonneg_right hz1 hω1_pos.le
    linarith
  have hx_hi : rkcOmegaZero s ε + rkcOmegaOne s ε * z ≤ 1 := by
    have hmul : rkcOmegaOne s ε * z ≤ 1 - rkcOmegaZero s ε := by
      simpa only [mul_comm] using (le_div_iff₀ hω1_pos).mp hz.2
    linarith
  have hnum : |(T ℝ s).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z)| ≤ 1 :=
    abs_eval_T_real_le_one s (abs_le.mpr ⟨hx_lo, hx_hi⟩)
  rw [rkcStabilityPoly_def, abs_div, abs_of_pos hT_pos]
  calc |(T ℝ s).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z)| / (T ℝ s).eval (rkcOmegaZero s ε)
      ≤ 1 / (T ℝ s).eval (rkcOmegaZero s ε) := div_le_div_of_nonneg_right hnum hT_pos.le
    _ = ((T ℝ s).eval (rkcOmegaZero s ε))⁻¹ := one_div _
    _ ≤ (1 + ε)⁻¹ := (inv_le_inv₀ hT_pos (by linarith)).mpr hT_lb

/-- Damped stability bound `|R_s^ε(z)| ≤ (1 + ε)⁻¹` on `[-β(ε) s², -ε]`. -/
theorem abs_rkcStabilityPoly_le_inv_one_add_of_le_neg_eps {s : ℕ} (hs : 1 ≤ s) {ε : ℝ}
    (hε : 0 ≤ ε) {z : ℝ} (hz : z ∈ Set.Icc (-rkcStabilityDomain s ε) (-ε)) :
    |rkcStabilityPoly s ε z| ≤ (1 + ε)⁻¹ := by
  refine abs_rkcStabilityPoly_le_inv_one_add_of_le hs hε ⟨hz.1, hz.2.trans ?_⟩
  rw [le_div_iff₀ (rkcOmegaOne_pos hs hε), show 1 - rkcOmegaZero s ε = -(ε / (s : ℝ) ^ 2) by
    rw [rkcOmegaZero_def]; ring, neg_mul, neg_le_neg_iff]
  calc ε / (s : ℝ) ^ 2 = ε * (1 / (s : ℝ) ^ 2) := by ring
    _ ≤ ε * rkcOmegaOne s ε := mul_le_mul_of_nonneg_left (inv_sq_le_rkcOmegaOne hs hε) hε

/-- Clarification of `src/mES.tex:81`: `1 - ε < (1 + ε)⁻¹` for `ε > 0`, and at `s = 2`,
`ε = 1 / 20`, `z₀ = -ω₀ / ω₁ = -13122 / 3361` lies in `[-β(1/20) · 2², -δ]` for every
`δ ∈ (0, 3]` and achieves `|R_2^(1/20)(z₀)| = 3200 / 3361 > 19 / 20 = 1 - 1 / 20`, refuting the
general `1 - ε` oscillation-band claim while verifying `|R_2^(1/20)(z₀)| ≤ (1 + 1/20)⁻¹`. -/
theorem rkc_damping_one_minus_eps_refuted :
    (∀ {ε : ℝ}, 0 < ε → 1 - ε < (1 + ε)⁻¹) ∧
      let z₀ : ℝ := -(rkcOmegaZero 2 rkcDefaultEps) / rkcOmegaOne 2 rkcDefaultEps
      (∀ δ ∈ Set.Ioc (0 : ℝ) 3, z₀ ∈ Set.Icc (-rkcStabilityDomain 2 rkcDefaultEps) (-δ)) ∧
        rkcStabilityPoly 2 rkcDefaultEps z₀ = -(3200 / 3361 : ℝ) ∧
        1 - rkcDefaultEps < |rkcStabilityPoly 2 rkcDefaultEps z₀| ∧
        |rkcStabilityPoly 2 rkcDefaultEps z₀| ≤ (1 + rkcDefaultEps)⁻¹ := by
  refine ⟨fun {ε} hε ↦ ?_, ?_⟩
  · rw [inv_eq_one_div, lt_div_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hε]
  · have hω0 : rkcOmegaZero 2 rkcDefaultEps = 81 / 80 := by
      rw [rkcOmegaZero_def, rkcDefaultEps_def]; norm_num
    have hT2 : (T ℝ ((2 : ℕ) : ℤ)).eval (81 / 80 : ℝ) = 3361 / 3200 := by
      have h := congr_arg (Polynomial.eval (81 / 80 : ℝ)) (T_two ℝ)
      norm_num at h
      exact h
    have hω1 : rkcOmegaOne 2 rkcDefaultEps = 3361 / 12960 := by
      rw [rkcOmegaOne_eq_div_U (by decide : 1 ≤ 2), hω0, hT2]
      norm_num [U_one]
    have hdom : rkcStabilityDomain 2 rkcDefaultEps = 116 / 15 := by
      rw [rkcStabilityDomain_apply, rkcBeta_default_eq]; norm_num
    have hz0 : -(rkcOmegaZero 2 rkcDefaultEps) / rkcOmegaOne 2 rkcDefaultEps =
        -(13122 / 3361 : ℝ) := by
      rw [hω0, hω1]; norm_num
    have hR : rkcStabilityPoly 2 rkcDefaultEps
        (-(rkcOmegaZero 2 rkcDefaultEps) / rkcOmegaOne 2 rkcDefaultEps) =
        -(3200 / 3361 : ℝ) := by
      rw [rkcStabilityPoly_def]
      have harg : rkcOmegaZero 2 rkcDefaultEps + rkcOmegaOne 2 rkcDefaultEps *
          (-(rkcOmegaZero 2 rkcDefaultEps) / rkcOmegaOne 2 rkcDefaultEps) = 0 := by
        rw [hω0, hω1]; norm_num
      rw [harg, hω0, hT2]
      have hT0 : (T ℝ ((2 : ℕ) : ℤ)).eval (0 : ℝ) = -1 := by
        rw [show ((2 : ℕ) : ℤ) = 2 by rfl, T_two]
        norm_num
      rw [hT0]
      norm_num
    refine ⟨fun δ hδ ↦ ?_, hR, ?_, ?_⟩
    · rw [hz0, hdom]; constructor <;> linarith [hδ.1, hδ.2]
    · rw [hR, rkcDefaultEps_def]; norm_num
    · rw [hR, rkcDefaultEps_def]; norm_num

end RKCAlgorithm

/-! ### Full Multirate RKC Algorithm and Monodomain Splitting (`src/mES.tex` §§3.3–3.4) -/

section MRKCAlgorithm

/-- Default damping parameter `ε = 1 / 20` used in `algo:mRKC`. -/
noncomputable def mrkcDefaultEps : ℝ := 1 / 20

/-- Definitional unfolding of `mrkcDefaultEps`. -/
theorem mrkcDefaultEps_def : mrkcDefaultEps = (1 / 20 : ℝ) := by rfl

/-- Stage selector `get_stages(Δt, ρ, ε)` returning `(s, ℓ_s)` (`algo:mRKC`). -/
noncomputable def mrkcGetStages (dt rho eps : ℝ) : ℕ × ℝ :=
  emrkcGetStages dt rho eps

/-- Definitional unfolding of `mrkcGetStages`. -/
theorem mrkcGetStages_def (dt rho eps : ℝ) :
    mrkcGetStages dt rho eps = emrkcGetStages dt rho eps := by rfl

/-- Auxiliary step size `η = 2 Δt / ℓ_s` (`algo:mRKC_def_s`). -/
noncomputable def mrkcEta (dt rhoS eps : ℝ) : ℝ :=
  2 * dt / (mrkcGetStages dt rhoS eps).2

/-- Definitional unfolding of `mrkcEta`. -/
theorem mrkcEta_def (dt rhoS eps : ℝ) :
    mrkcEta dt rhoS eps = 2 * dt / (mrkcGetStages dt rhoS eps).2 := by rfl

/-- Inner RKC-approximated averaged force `Averaged_Force(t, y, η, f_F, f_S, m)` (`algo:mRKC`).
-/
noncomputable def mrkcAveragedForce {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps : ℝ) (m : ℕ) (t η : ℝ) (y : E) : E :=
  if η = 0 then 0
  else
    let uEta := rkcStageIter m eps η (fun r u ↦ fF r u + fS t y) t y m
    η⁻¹ • (uEta - y)

/-- Definitional unfolding of `mrkcAveragedForce`. -/
theorem mrkcAveragedForce_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps : ℝ) (m : ℕ) (t η : ℝ) (y : E) :
    mrkcAveragedForce fF fS eps m t η y =
      if η = 0 then 0
      else η⁻¹ • (rkcStageIter m eps η (fun r u ↦ fF r u + fS t y) t y m - y) := by rfl

@[simp, grind =]
theorem mrkcAveragedForce_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps : ℝ) (m : ℕ) (t : ℝ) (y : E) :
    mrkcAveragedForce fF fS eps m t 0 y = 0 := by simp [mrkcAveragedForce_def]

@[simp, grind =]
theorem mrkcAveragedForce_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps : ℝ) (m : ℕ) (t : ℝ) {η : ℝ} (hη : η ≠ 0) (y : E) :
    mrkcAveragedForce fF fS eps m t η y =
      η⁻¹ • (rkcStageIter m eps η (fun r u ↦ fF r u + fS t y) t y m - y) := by
  simp [mrkcAveragedForce_def, hη]

/-- Outer stage iteration of `algo:mRKC`. -/
noncomputable def mrkcStageIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps rhoF rhoS t dt : ℝ) (y : E) (j : ℕ) : E :=
  let s := (mrkcGetStages dt rhoS eps).1
  let η := mrkcEta dt rhoS eps
  let m := (mrkcGetStages η rhoF eps).1
  rkcStageIter s eps dt (fun τ w ↦ mrkcAveragedForce fF fS eps m τ η w) t y j

/-- Definitional unfolding of `mrkcStageIter`. -/
theorem mrkcStageIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps rhoF rhoS t dt : ℝ) (y : E) (j : ℕ) :
    mrkcStageIter fF fS eps rhoF rhoS t dt y j =
      let s := (mrkcGetStages dt rhoS eps).1
      let η := mrkcEta dt rhoS eps
      let m := (mrkcGetStages η rhoF eps).1
      rkcStageIter s eps dt (fun τ w ↦ mrkcAveragedForce fF fS eps m τ η w) t y j := by rfl

/-- One full step of `mRKC_Step` (`algo:mRKC`). -/
noncomputable def mrkcStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps rhoF rhoS t dt : ℝ) (y : E) : E :=
  mrkcStageIter fF fS eps rhoF rhoS t dt y (mrkcGetStages dt rhoS eps).1

/-- Definitional unfolding of `mrkcStep`. -/
theorem mrkcStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps rhoF rhoS t dt : ℝ) (y : E) :
    mrkcStep fF fS eps rhoF rhoS t dt y =
      mrkcStageIter fF fS eps rhoF rhoS t dt y (mrkcGetStages dt rhoS eps).1 := by rfl

@[simp, grind =]
theorem mrkcStep_zero_dt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fF fS : ℝ → E → E) (eps rhoF rhoS t : ℝ) (y : E) :
    mrkcStep fF fS eps rhoF rhoS t 0 y = y := by
  rw [mrkcStep_def, mrkcStageIter_def, mrkcGetStages_def, emrkcGetStages_def]
  simp [rkcStageIter_one]

/-- Number of `f_S` evaluations per mRKC step (`eq:s_approx`). -/
noncomputable def mrkcSlowEvals (dt rhoS eps : ℝ) : ℕ :=
  (mrkcGetStages dt rhoS eps).1

/-- Number of `f_F` evaluations `s * m` per mRKC step (`eq:sm_approx`). -/
noncomputable def mrkcFastEvals (dt rhoF rhoS eps : ℝ) : ℕ :=
  mrkcSlowEvals dt rhoS eps * (mrkcGetStages (mrkcEta dt rhoS eps) rhoF eps).1

/-- Definitional unfolding of `mrkcSlowEvals`. -/
theorem mrkcSlowEvals_def (dt rhoS eps : ℝ) :
    mrkcSlowEvals dt rhoS eps = (mrkcGetStages dt rhoS eps).1 := by rfl

/-- Definitional unfolding of `mrkcFastEvals`. -/
theorem mrkcFastEvals_def (dt rhoF rhoS eps : ℝ) :
    mrkcFastEvals dt rhoF rhoS eps =
      mrkcSlowEvals dt rhoS eps * (mrkcGetStages (mrkcEta dt rhoS eps) rhoF eps).1 := by rfl

/-- Exact square-root lower bound `√(Δt ρ_S / β(ε)) ≤ s` for `mrkcSlowEvals` (`eq:s_approx`). -/
theorem sqrt_le_mrkcSlowEvals (dt rhoS eps : ℝ) :
    Real.sqrt (dt * rhoS / rkcBeta eps) ≤ (mrkcSlowEvals dt rhoS eps : ℝ) := by
  rw [mrkcSlowEvals_def, mrkcGetStages_def, emrkcGetStages_def]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- Sharp upper bound `s ≤ max 1 (√(Δt ρ_S / β(ε)) + 1)` on `mrkcSlowEvals` (`eq:s_approx`). -/
theorem mrkcSlowEvals_le_max_sqrt_add_one (dt rhoS eps : ℝ) :
    (mrkcSlowEvals dt rhoS eps : ℝ) ≤ max 1 (Real.sqrt (dt * rhoS / rkcBeta eps) + 1) := by
  rw [mrkcSlowEvals_def, mrkcGetStages_def, emrkcGetStages_def]
  dsimp only
  rcases le_total (Nat.ceil (Real.sqrt (dt * rhoS / rkcBeta eps))) 1 with h | h
  · rw [max_eq_left h]; norm_num
  · rw [max_eq_right h]
    exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (le_max_right _ _)

/-- Multiplicative stability guarantee `(2 / β(ε)) Δt ρ_F ≤ β(ε) (s m)^2` (`eq:sm_approx`). -/
theorem two_div_beta_mul_le_mrkcFastEvals_sq {dt rhoF rhoS eps : ℝ} (hdt : 0 ≤ dt)
    (hrhoF : 0 ≤ rhoF) (heps : eps < 3 / 2) :
    (2 / rkcBeta eps) * dt * rhoF ≤ rkcBeta eps * (mrkcFastEvals dt rhoF rhoS eps : ℝ) ^ 2 := by
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps
  set s := mrkcSlowEvals dt rhoS eps
  set ellS := (mrkcGetStages dt rhoS eps).2
  set η := mrkcEta dt rhoS eps
  set m := (emrkcGetStages η rhoF eps).1
  have hs_pos : (0 : ℝ) < (s : ℝ) :=
    Nat.cast_pos.mpr (one_le_emrkcGetStages dt rhoS eps)
  have hellS_eq : ellS = rkcBeta eps * (s : ℝ) ^ 2 := emrkcGetStages_snd dt rhoS eps
  have hellS_pos : 0 < ellS := by rw [hellS_eq]; positivity
  have hη_nn : 0 ≤ η := by rw [show η = 2 * dt / ellS from rfl]; positivity
  have hm_bound := mul_le_emrkcGetStages_snd (dt := η) (rho := rhoF) (eps := eps) hη_nn hrhoF heps
  rw [emrkcGetStages_snd] at hm_bound
  have hmul := mul_le_mul_of_nonneg_left hm_bound (sq_nonneg (s : ℝ))
  have hleft : (s : ℝ) ^ 2 * (η * rhoF) = (2 / rkcBeta eps) * dt * rhoF := by
    dsimp [η]; rw [mrkcEta_def]; change (s : ℝ) ^ 2 * (2 * dt / ellS * rhoF) = _
    rw [hellS_eq]; field_simp [hβ.ne', hs_pos.ne']
  have hright : (s : ℝ) ^ 2 * (rkcBeta eps * (m : ℝ) ^ 2) =
      rkcBeta eps * (mrkcFastEvals dt rhoF rhoS eps : ℝ) ^ 2 := by
    rw [mrkcFastEvals_def, mrkcGetStages_def]; push_cast; ring
  linarith

/-- Square-root lower bound `√(2 Δt ρ_F / β(ε)^2) ≤ s * m` (`eq:sm_approx`). -/
theorem sqrt_two_mul_div_beta_sq_le_mrkcFastEvals {dt rhoF rhoS eps : ℝ} (hdt : 0 ≤ dt)
    (hrhoF : 0 ≤ rhoF) (heps : eps < 3 / 2) :
    Real.sqrt (2 * dt * rhoF / rkcBeta eps ^ 2) ≤ (mrkcFastEvals dt rhoF rhoS eps : ℝ) := by
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps
  have hsq := two_div_beta_mul_le_mrkcFastEvals_sq (rhoS := rhoS) hdt hrhoF heps
  have hdiv : 2 * dt * rhoF / rkcBeta eps ^ 2 ≤ (mrkcFastEvals dt rhoF rhoS eps : ℝ) ^ 2 := by
    rw [div_le_iff₀ (pow_pos hβ 2)]
    calc 2 * dt * rhoF = ((2 / rkcBeta eps) * dt * rhoF) * rkcBeta eps := by
          field_simp [hβ.ne']
      _ ≤ (rkcBeta eps * (mrkcFastEvals dt rhoF rhoS eps : ℝ) ^ 2) * rkcBeta eps :=
          mul_le_mul_of_nonneg_right hsq hβ.le
      _ = (mrkcFastEvals dt rhoF rhoS eps : ℝ) ^ 2 * rkcBeta eps ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hdiv⟩

section MonodomainSplitting

variable {ι κ σ : Type*}

/-- Componentwise masked gating vector keeping indices `k` where `mask k = true`. -/
def gatingSplitForce (mask : κ → Bool) (α β : ℝ → κ → ℝ) (V : ℝ) (z : κ → ℝ) : κ → ℝ :=
  fun k ↦ if mask k then gatingForce α β V z k else 0

/-- Definitional unfolding of `gatingSplitForce`. -/
theorem gatingSplitForce_def (mask : κ → Bool) (α β : ℝ → κ → ℝ) :
    gatingSplitForce mask α β =
      fun V z k ↦ if mask k then gatingForce α β V z k else 0 := by rfl

/-- Evaluation formula for `gatingSplitForce`. -/
@[simp, grind =]
theorem gatingSplitForce_apply (mask : κ → Bool) (α β : ℝ → κ → ℝ) (V : ℝ) (z : κ → ℝ) (k : κ) :
    gatingSplitForce mask α β V z k = if mask k then gatingForce α β V z k else 0 := by rfl

/-- Stiff gating sub-vector `f_E^1(t, y)` kept in `tilde f_F` (`eq:mono_in_FS`). -/
def monodomainSplitE1 (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) (_t : ℝ)
    (y : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState 0 (fun i ↦ gatingSplitForce isStiff α β (monodomainV y i) (monodomainZE y i)) 0

/-- Non-stiff gating sub-vector `f_E^2(t, y)` absorbed into `tilde f_S` (`eq:mono_in_FS`). -/
def monodomainSplitE2 (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) (_t : ℝ)
    (y : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState 0
    (fun i ↦ gatingSplitForce (fun k ↦ !isStiff k) α β (monodomainV y i) (monodomainZE y i)) 0

/-- Definitional unfolding of `monodomainSplitE1`. -/
theorem monodomainSplitE1_def (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) :
    (monodomainSplitE1 (ι := ι) (σ := σ) isStiff α β) = fun _ y ↦
      mkMonodomainState 0
        (fun i ↦ gatingSplitForce isStiff α β (monodomainV y i) (monodomainZE y i)) 0 := by rfl

/-- Definitional unfolding of `monodomainSplitE2`. -/
theorem monodomainSplitE2_def (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) :
    (monodomainSplitE2 (ι := ι) (σ := σ) isStiff α β) = fun _ y ↦ mkMonodomainState 0
      (fun i ↦ gatingSplitForce (fun k ↦ !isStiff k) α β (monodomainV y i) (monodomainZE y i))
      0 := by rfl

/-- Exact gating split `f_E^1 + f_E^2 = f_E` (`eq:mono_in_FS`). -/
theorem monodomainSplitE1_add_E2 (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) (t : ℝ)
    (y : MonodomainState ι κ σ) :
    monodomainSplitE1 isStiff α β t y + monodomainSplitE2 isStiff α β t y =
      monodomainSplitE α β t y := by
  apply monodomainState_ext
  · simp [monodomainSplitE1, monodomainSplitE2, monodomainSplitE_apply]
  · ext i k
    simp only [monodomainZE_add, monodomainSplitE1, monodomainSplitE2, monodomainSplitE_apply,
      monodomainZE_mk, gatingSplitForce_apply, Pi.add_apply]
    cases isStiff k <;> simp
  · simp [monodomainSplitE1, monodomainSplitE2, monodomainSplitE_apply]

/-- Fast mRKC monodomain splitting term `tilde f_F = f_F + f_E^1` (`eq:mRCK_fFfS_monodomain`). -/
noncomputable def mrkcMonodomainTildeF [Fintype ι] (χ C_m : ℝ) (m : ι → ℝ) (A : Matrix ι ι ℝ)
    (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) (t : ℝ) (y : MonodomainState ι κ σ) :
    MonodomainState ι κ σ :=
  monodomainSplitF χ C_m m A t y + monodomainSplitE1 isStiff α β t y

/-- Slow mRKC monodomain splitting term `tilde f_S = f_S + f_E^2` (`eq:mRCK_fFfS_monodomain`). -/
noncomputable def mrkcMonodomainTildeS (C_m : ℝ) (iStim : ℝ → ι → ℝ)
    (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ) (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ)
    (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) (t : ℝ) (y : MonodomainState ι κ σ) :
    MonodomainState ι κ σ :=
  monodomainSplitS C_m iStim iIon gS t y + monodomainSplitE2 isStiff α β t y

/-- Definitional unfolding of `mrkcMonodomainTildeF`. -/
theorem mrkcMonodomainTildeF_def [Fintype ι] (χ C_m : ℝ) (m : ι → ℝ) (A : Matrix ι ι ℝ)
    (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) :
    (mrkcMonodomainTildeF (σ := σ) χ C_m m A isStiff α β) =
      fun t y ↦ monodomainSplitF χ C_m m A t y + monodomainSplitE1 isStiff α β t y := by rfl

/-- Definitional unfolding of `mrkcMonodomainTildeS`. -/
theorem mrkcMonodomainTildeS_def (C_m : ℝ) (iStim : ℝ → ι → ℝ)
    (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ) (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ)
    (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) :
    mrkcMonodomainTildeS C_m iStim iIon gS isStiff α β =
      fun t y ↦ monodomainSplitS C_m iStim iIon gS t y + monodomainSplitE2 isStiff α β t y := by
  rfl

/-- Exact recovery `tilde f_F + tilde f_S = semidiscreteMonodomainRHS` (`eq:mono_in_FS`). -/
theorem mrkcMonodomain_sum_eq_rhs [Fintype ι] (χ C_m : ℝ) (m : ι → ℝ) (A : Matrix ι ι ℝ)
    (iStim : ℝ → ι → ℝ) (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ) (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ)
    (isStiff : κ → Bool) (α β : ℝ → κ → ℝ) (t : ℝ) (y : MonodomainState ι κ σ) :
    mrkcMonodomainTildeF χ C_m m A isStiff α β t y +
        mrkcMonodomainTildeS C_m iStim iIon gS isStiff α β t y =
      semidiscreteMonodomainRHS χ C_m m A iStim iIon α β gS t y := by
  rw [mrkcMonodomainTildeF_def, mrkcMonodomainTildeS_def]
  have hE := monodomainSplitE1_add_E2 (ι := ι) (σ := σ) isStiff α β t y
  have hrhs := monodomainSplit_sum_eq_rhs χ C_m m A iStim iIon α β gS t y
  rw [fseTimeRHS_apply] at hrhs
  calc (monodomainSplitF χ C_m m A t y + monodomainSplitE1 isStiff α β t y) +
        (monodomainSplitS C_m iStim iIon gS t y + monodomainSplitE2 isStiff α β t y)
      = (monodomainSplitF χ C_m m A t y + monodomainSplitS C_m iStim iIon gS t y) +
          (monodomainSplitE1 isStiff α β t y + monodomainSplitE2 isStiff α β t y) := by abel
    _ = semidiscreteMonodomainRHS χ C_m m A iStim iIon α β gS t y := by rw [hE, hrhs]

end MonodomainSplitting

end MRKCAlgorithm

/-! ### Nonlinear Power Iteration (`src/app_power_it.tex`, Appendix A) -/

section PowerIteration

/-- Default perturbation factor `10⁻⁸` used in `algo:powiter`. -/
noncomputable def powerIterDefaultEps : ℝ := 1e-8

/-- Default relative stopping tolerance `10⁻²` used in `algo:powiter`. -/
noncomputable def powerIterDefaultTol : ℝ := 1e-2

/-- Definitional unfolding of `powerIterDefaultEps`. -/
theorem powerIterDefaultEps_def : powerIterDefaultEps = 1e-8 := by rfl

/-- Definitional unfolding of `powerIterDefaultTol`. -/
theorem powerIterDefaultTol_def : powerIterDefaultTol = 1e-2 := by rfl

section NormedPowerIter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One iteration of `Compute_Rho` (`algo:powiter`): given `(v_old, epsPow)`, sets
`δ = ‖y‖ * epsPow`, `z = y + (δ / ‖v_old‖) • v_old`, `v_new = f t z - f t y`, and
`ρ_new = ‖v_new‖ / δ` (guarded to `0` when `δ = 0` or `‖v_old‖ = 0`). -/
noncomputable def powerIterStep (f : ℝ → E → E) (t : ℝ) (y vOld : E) (epsPow : ℝ) : E × ℝ :=
  let delta := ‖y‖ * epsPow
  if delta = 0 ∨ ‖vOld‖ = 0 then (0, 0)
  else
    let q := delta / ‖vOld‖
    let vNew := f t (y + q • vOld) - f t y
    (vNew, ‖vNew‖ / delta)

/-- Definitional unfolding of `powerIterStep`. -/
theorem powerIterStep_def (f : ℝ → E → E) (t : ℝ) (y vOld : E) (epsPow : ℝ) :
    powerIterStep f t y vOld epsPow =
      if ‖y‖ * epsPow = 0 ∨ ‖vOld‖ = 0 then (0, 0)
      else (f t (y + (‖y‖ * epsPow / ‖vOld‖) • vOld) - f t y,
        ‖f t (y + (‖y‖ * epsPow / ‖vOld‖) • vOld) - f t y‖ / (‖y‖ * epsPow)) := by rfl

/-- Nonnegativity of the spectral-radius estimate returned by `powerIterStep`. -/
theorem powerIterStep_snd_nonneg (f : ℝ → E → E) (t : ℝ) (y vOld : E) {epsPow : ℝ}
    (heps : 0 ≤ epsPow) : 0 ≤ (powerIterStep f t y vOld epsPow).2 := by
  rw [powerIterStep_def]
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) heps)

/-- Fuel-bounded loop for `Compute_Rho` (`algo:powiter`), terminating when
`|ρ_new - ρ_old| < tol * ρ_new` or fuel reaches `0`. -/
noncomputable def powerIter (f : ℝ → E → E) (t : ℝ) (y : E) (epsPow tol : ℝ) :
    ℕ → E → ℝ → E × ℝ
  | 0, v, rho => (v, rho)
  | n + 1, v, rhoOld =>
      let (vNew, rhoNew) := powerIterStep f t y v epsPow
      if |rhoNew - rhoOld| < tol * rhoNew then (vNew, rhoNew)
      else powerIter f t y epsPow tol n vNew rhoNew

/-- Base case `powerIter ... 0 v rho = (v, rho)`. -/
theorem powerIter_zero (f : ℝ → E → E) (t : ℝ) (y : E) (epsPow tol : ℝ) (v : E) (rho : ℝ) :
    powerIter f t y epsPow tol 0 v rho = (v, rho) := by rfl

/-- Exact Cauchy–Schwarz Rayleigh quotient lower bound (`app_power_it.tex:48`):
`⟪f t z - f t y, z - y⟫ / ‖z - y‖² ≤ ‖f t z - f t y‖ / ‖z - y‖` for any `z ≠ y`. -/
theorem inner_div_sq_norm_le_norm_div {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : ℝ → F → F) (t : ℝ) {y z : F} (hzy : z ≠ y) :
    ⟪f t z - f t y, z - y⟫_ℝ / ‖z - y‖ ^ 2 ≤ ‖f t z - f t y‖ / ‖z - y‖ := by
  have hnorm_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
  rw [div_le_div_iff₀ (pow_pos hnorm_pos 2) hnorm_pos]
  calc ⟪f t z - f t y, z - y⟫_ℝ * ‖z - y‖
      ≤ (‖f t z - f t y‖ * ‖z - y‖) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right (real_inner_le_norm _ _) hnorm_pos.le
    _ = ‖f t z - f t y‖ * ‖z - y‖ ^ 2 := by ring

/-- Fréchet derivative limits (`app_power_it.tex:44,48`) as `δ → 0⁺` for both the finite-difference
amplification ratio `‖f(y + q v) - f(y)‖ / δ` and its Rayleigh quotient. -/
theorem tendsto_powerIter_rayleigh {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → F} {Df : F →L[ℝ] F} {y v : F} (hf : HasFDerivAt f Df y) (hv : v ≠ 0) :
    Filter.Tendsto (fun δ : ℝ ↦ ‖f (y + (δ / ‖v‖) • v) - f y‖ / δ) (𝓝[>] 0)
        (𝓝 (‖Df v‖ / ‖v‖)) ∧
      Filter.Tendsto
        (fun δ : ℝ ↦ ⟪f (y + (δ / ‖v‖) • v) - f y, (δ / ‖v‖) • v⟫_ℝ / ‖(δ / ‖v‖) • v‖ ^ 2)
        (𝓝[>] 0) (𝓝 (⟪Df v, v⟫_ℝ / ‖v‖ ^ 2)) := by
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : F := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn_pos.ne']
  have hline : HasDerivAt (fun δ : ℝ ↦ y + δ • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
  have hcomp : HasDerivAt (fun δ : ℝ ↦ f (y + δ • u)) (Df u) 0 := by
    have hf0 := hf
    rw [show y = y + (0 : ℝ) • u by simp] at hf0
    exact (hf0.comp_hasDerivAt 0 hline).congr_deriv (by simp)
  have htend_dir := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ hx.ne'))
  simp only [zero_add, zero_smul, add_zero] at htend_dir
  have hslope_eq : ∀ δ : ℝ, 0 < δ →
      ‖δ⁻¹ • (f (y + δ • u) - f y)‖ = ‖f (y + (δ / ‖v‖) • v) - f y‖ / δ := fun δ hδ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), inv_mul_eq_div,
      show δ • u = (δ / ‖v‖) • v by dsimp [u]; rw [smul_smul, div_eq_mul_inv]]
  have hray_eq : ∀ δ : ℝ, 0 < δ →
      ⟪δ⁻¹ • (f (y + δ • u) - f y), u⟫_ℝ =
        ⟪f (y + (δ / ‖v‖) • v) - f y, (δ / ‖v‖) • v⟫_ℝ / ‖(δ / ‖v‖) • v‖ ^ 2 := fun δ hδ ↦ by
    have hq : (δ / ‖v‖) • v = δ • u := by dsimp [u]; rw [smul_smul, div_eq_mul_inv]
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, hu_norm, mul_one, real_inner_smul_left]
    dsimp only [u]
    simp only [real_inner_smul_right]
    field_simp [hδ.ne', hvn_pos.ne']
  refine ⟨?_, ?_⟩
  · have htend_n := (htend_dir.norm).congr'
      (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ hslope_eq δ hδ)
    have heq : ‖Df u‖ = ‖Df v‖ / ‖v‖ := by
      simp [u, map_smul, norm_smul, div_eq_inv_mul]
    exact heq ▸ htend_n
  · have htend_i := (htend_dir.inner tendsto_const_nhds).congr'
      (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ hray_eq δ hδ)
    have heq : ⟪Df u, u⟫_ℝ = ⟪Df v, v⟫_ℝ / ‖v‖ ^ 2 := by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hvn_pos.ne']
    exact heq ▸ htend_i

/-- Upper bound on the Euclidean Rayleigh quotient of a Hermitian Jacobian matrix `A` via
`Matrix.IsHermitian.eigenvaluesInc` (`PaperLib.Analysis.Matrix.Interlacing`). -/
theorem rayleigh_le_eigenvaluesInc_last {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ⟪A.toEuclideanLin v, v⟫_ℝ / ‖v‖ ^ 2 ≤
      hA.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_injective 2) (by simpa using h))
  have h1 := hA.rayleighQuotient_le_eigenvaluesInc_last hv_lp
  rwa [Matrix.rayleighQuotient_eq_re_inner_div_sq_norm A v, RCLike.re_to_real] at h1

end NormedPowerIter

end PowerIteration

/-! ### Non-Vacuity Witness for RKC, Multirate RKC, and Power Iteration -/

section Witness

/-- Concrete witness instantiating `rkcStep` damped stability, `mrkcStep` evaluation counts
(`two_div_beta_mul_le_mrkcFastEvals_sq`), `mrkcMonodomain_sum_eq_rhs`, and `powerIterStep` +
`rayleigh_le_eigenvaluesInc_last` on `Fin 2`. -/
theorem exists_multirate_rkc_and_power_iter_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.twoNodeLaplacian
    have hA : A.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr Matrix.posSemidef_twoNodeLaplacian.isHermitian.isSymm.neg
    ∃ v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧
      |rkcStabilityPoly 2 rkcDefaultEps (-3)| ≤ (1 + rkcDefaultEps)⁻¹ ∧
      2 * (1 / 2) * 1 / rkcBeta mrkcDefaultEps ≤
        rkcBeta mrkcDefaultEps * (mrkcFastEvals (1 / 2) 1 1 mrkcDefaultEps : ℝ) ^ 2 ∧
      (0 ≤ (powerIterStep (fun _ w ↦ A.toEuclideanLin w) 0
          (WithLp.toLp 2 ![1, 0]) v powerIterDefaultEps).2 ∧
        ⟪A.toEuclideanLin v, v⟫_ℝ / ‖v‖ ^ 2 ≤
          hA.eigenvaluesInc ⟨Fintype.card (Fin 2) - 1,
            Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro A hA
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv : v ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [v] at this
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · refine abs_rkcStabilityPoly_le_inv_one_add_of_le_neg_eps (by decide)
      (by rw [rkcDefaultEps_def]; norm_num) ?_
    rw [rkcStabilityDomain_apply, rkcBeta_default_eq, rkcDefaultEps_def]
    constructor <;> norm_num
  · have hstep := two_div_beta_mul_le_mrkcFastEvals_sq (dt := 1 / 2) (rhoF := 1) (rhoS := 1)
      (eps := mrkcDefaultEps) (by norm_num) (by norm_num) (by rw [mrkcDefaultEps_def]; norm_num)
    have hrw : (2 / rkcBeta mrkcDefaultEps) * (1 / 2) * 1 =
        2 * (1 / 2) * 1 / rkcBeta mrkcDefaultEps := by ring
    linarith
  · exact ⟨powerIterStep_snd_nonneg _ 0 _ v (by rw [powerIterDefaultEps_def]; norm_num),
      rayleigh_le_eigenvaluesInc_last hA hv⟩

end Witness

end Papers.arxiv_2401_01745
