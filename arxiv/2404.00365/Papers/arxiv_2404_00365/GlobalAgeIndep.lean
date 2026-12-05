module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samiran Ghosh, Malay Banerjee, Vitaly
   Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination
   decision", arXiv:2404.00365 (v1), https://arxiv.org/abs/2404.00365. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_00365.AgeIndependent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Age-Independent Immuno-Epidemiological Solutions

This module formalizes global classical solutions on `[0, ∞)` of the reduced age-independent
immuno-epidemiological model (Section 4.1, `\label{final_size_eqn_1}`–`\label{final_size_eqn_2}`)
of Ghosh, Banerjee, and Volpert, *"An age-distributed immuno-epidemiological model with
information-based vaccination decision"* (`arXiv:2404.00365v1`), establishing uniform a priori
bounds via constant-in-age embedding, population conservation, integrating-factor representations,
and monotonicity of the susceptible compartment `S(t)`.

## Main declarations

* Global subunitarity and solution predicate on `[0, ∞)`:
  `SubunitaryRecoveryDeathIndep`, `subunitaryRecoveryDeathIndep_def`,
  `subunitaryRecoveryDeathIndep_iff`, `subunitaryRecoveryDeathIndep_shifted_iff`,
  `IsGlobalAgeIndepEpidemicSolution`, `isGlobalAgeIndepEpidemicSolution_def`,
  `isGlobalAgeIndepEpidemicSolution_iff`, and projections
  `IsGlobalAgeIndepEpidemicSolution.continuousOn_S`,
  `IsGlobalAgeIndepEpidemicSolution.continuousOn_I`,
  `IsGlobalAgeIndepEpidemicSolution.continuousOn_R`,
  `IsGlobalAgeIndepEpidemicSolution.continuousOn_D`,
  `IsGlobalAgeIndepEpidemicSolution.continuousOn_ρ`,
  `IsGlobalAgeIndepEpidemicSolution.S_init`, `IsGlobalAgeIndepEpidemicSolution.I_init`,
  `IsGlobalAgeIndepEpidemicSolution.R_init`, `IsGlobalAgeIndepEpidemicSolution.D_init`,
  `IsGlobalAgeIndepEpidemicSolution.ρ_init`,
  `IsGlobalAgeIndepEpidemicSolution.hasDeriv_S`, `IsGlobalAgeIndepEpidemicSolution.hasDeriv_I`,
  `IsGlobalAgeIndepEpidemicSolution.hasDeriv_R`, `IsGlobalAgeIndepEpidemicSolution.hasDeriv_D`,
  `IsGlobalAgeIndepEpidemicSolution.hasDeriv_ρ`.
* Horizon restriction, bounds, conservation, integrating factors, and monotonicity:
  `IsGlobalAgeIndepEpidemicSolution.to_Icc`, `IsGlobalAgeIndepEpidemicSolution.bounds`,
  `IsGlobalAgeIndepEpidemicSolution.total_population_eq`,
  `IsGlobalAgeIndepEpidemicSolution.integral_newlyInfectedIndep_eq`,
  `IsGlobalAgeIndepEpidemicSolution.intervalIntegral_newlyInfectedIndep_eq`,
  `IsGlobalAgeIndepEpidemicSolution.one_sub_rho_eq`,
  `IsGlobalAgeIndepEpidemicSolution.susceptible_eq`,
  `IsGlobalAgeIndepEpidemicSolution.antitoneOn_S`.

## Source correspondence

* Section 4.1:
  `SubunitaryRecoveryDeathIndep`, `IsGlobalAgeIndepEpidemicSolution`,
  `IsGlobalAgeIndepEpidemicSolution.bounds`,
  `IsGlobalAgeIndepEpidemicSolution.total_population_eq`,
  `IsGlobalAgeIndepEpidemicSolution.integral_newlyInfectedIndep_eq`,
  `IsGlobalAgeIndepEpidemicSolution.intervalIntegral_newlyInfectedIndep_eq`,
  `IsGlobalAgeIndepEpidemicSolution.one_sub_rho_eq`,
  `IsGlobalAgeIndepEpidemicSolution.susceptible_eq`,
  `IsGlobalAgeIndepEpidemicSolution.antitoneOn_S`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2404_00365

/-! ### Private Calculus Helpers -/

section GlobalHelpers

private lemma continuousOn_primitive_Ici {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Set.Icc 0 T) := by
  have hint : IntegrableOn g (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT]
    exact hg.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rwa [Set.uIcc_of_le hT] at hprim

private lemma integral_hasDerivWithinAt_right_Ici {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (g τ) (Set.Icc 0 T) τ := by
  have : Fact (τ ∈ Set.Icc 0 T) := ⟨hτ⟩
  have hsub : Set.uIcc 0 τ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hτ
  exact intervalIntegral.integral_hasDerivWithinAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ hτ)

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (g τ) (Set.Icc 0 T) τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ τ in (0 : ℝ)..t, g τ) = f t - f 0 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..τ, g x
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := continuousOn_primitive_Ici hT hg
  have hdiff : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun x ↦ F x - f x) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    simpa [sub_self] using
      (integral_hasDerivWithinAt_right_Ici hT hg hτ).fun_sub (hderiv τ hτ)
  have hconst := eq_of_hasDerivWithinAt_zero_Icc (hF_cont.sub hf) hdiff t ht
  simp only [F, Pi.sub_apply, intervalIntegral.integral_same] at hconst
  linarith

end GlobalHelpers

/-! ### Global Solutions on `[0, ∞)` -/

section GlobalSolutions

/-- Epidemiological subunitarity condition on time-post-infection recovery and death rates
on `[0, ∞)`: for every `ζ ≥ 0` and `t₀ > ζ`, `∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ)) ≤ 1`. -/
def SubunitaryRecoveryDeathIndep (r d : ℝ → ℝ) : Prop :=
  ∀ ζ ∈ Set.Ici (0 : ℝ), ∀ t₀ ∈ Set.Ioi ζ,
    ∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ)) ≤ 1

/-- Definitional equality for `SubunitaryRecoveryDeathIndep`. -/
theorem subunitaryRecoveryDeathIndep_def (r d : ℝ → ℝ) :
    SubunitaryRecoveryDeathIndep r d ↔
      ∀ ζ ∈ Set.Ici (0 : ℝ), ∀ t₀ ∈ Set.Ioi ζ,
        ∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ)) ≤ 1 :=
  Iff.rfl

/-- Unfolding lemma for `SubunitaryRecoveryDeathIndep`. -/
@[simp, grind =]
theorem subunitaryRecoveryDeathIndep_iff (r d : ℝ → ℝ) :
    SubunitaryRecoveryDeathIndep r d ↔
      ∀ ζ ∈ Set.Ici (0 : ℝ), ∀ t₀ ∈ Set.Ioi ζ,
        ∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ)) ≤ 1 :=
  Iff.rfl

/-- Shifted-variable equivalence for `SubunitaryRecoveryDeathIndep`:
`SubunitaryRecoveryDeathIndep r d` holds if and only if `∫ τ in 0..s, (r τ + d τ) ≤ 1` for
all `s > 0`. -/
theorem subunitaryRecoveryDeathIndep_shifted_iff (r d : ℝ → ℝ) :
    SubunitaryRecoveryDeathIndep r d ↔
      ∀ s ∈ Set.Ioi (0 : ℝ), ∫ τ in (0 : ℝ)..s, (r τ + d τ) ≤ 1 := by
  constructor
  · intro h s hs; simpa [sub_zero] using h 0 le_rfl s hs
  · intro h ζ _hζ t₀ ht₀
    rw [integral_sub_left_eq ζ t₀ (fun τ ↦ r τ + d τ)]
    exact h (t₀ - ζ) (sub_pos.mpr ht₀)

/-- Global classical solution predicate on `[0, ∞)` for the reduced age-independent
immuno-epidemiological system. -/
def IsGlobalAgeIndepEpidemicSolution (β S₀ I₀ R₀ D₀ ρ₀ : ℝ) (r d : ℝ → ℝ)
    (m : (ℝ → ℝ) → ℝ → ℝ) (P : ℝ → ℝ) (S I R D ρ : ℝ → ℝ) : Prop :=
  ContinuousOn S (Set.Ici 0) ∧ ContinuousOn I (Set.Ici 0) ∧
  ContinuousOn R (Set.Ici 0) ∧ ContinuousOn D (Set.Ici 0) ∧
  ContinuousOn ρ (Set.Ici 0) ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧ D 0 = D₀ ∧ ρ 0 = ρ₀ ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt I
      (newlyInfectedIndep β S I ρ t -
        (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
        (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
      (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt R
      (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt D
      (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Ici 0) t)

/-- Definitional equality for `IsGlobalAgeIndepEpidemicSolution`. -/
theorem isGlobalAgeIndepEpidemicSolution_def (β S₀ I₀ R₀ D₀ ρ₀ : ℝ) (r d : ℝ → ℝ)
    (m : (ℝ → ℝ) → ℝ → ℝ) (P : ℝ → ℝ) (S I R D ρ : ℝ → ℝ) :
    IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S (Set.Ici 0) ∧ ContinuousOn I (Set.Ici 0) ∧
      ContinuousOn R (Set.Ici 0) ∧ ContinuousOn D (Set.Ici 0) ∧
      ContinuousOn ρ (Set.Ici 0) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧ D 0 = D₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt I
          (newlyInfectedIndep β S I ρ t -
            (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
            (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
          (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt R
          (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt D
          (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Ici 0) t) :=
  Iff.rfl

/-- Unfolding lemma for `IsGlobalAgeIndepEpidemicSolution`. -/
theorem isGlobalAgeIndepEpidemicSolution_iff (β S₀ I₀ R₀ D₀ ρ₀ : ℝ) (r d : ℝ → ℝ)
    (m : (ℝ → ℝ) → ℝ → ℝ) (P : ℝ → ℝ) (S I R D ρ : ℝ → ℝ) :
    IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S (Set.Ici 0) ∧ ContinuousOn I (Set.Ici 0) ∧
      ContinuousOn R (Set.Ici 0) ∧ ContinuousOn D (Set.Ici 0) ∧
      ContinuousOn ρ (Set.Ici 0) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧ D 0 = D₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt I
          (newlyInfectedIndep β S I ρ t -
            (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
            (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
          (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt R
          (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt D
          (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Ici 0) t) :=
  Iff.rfl

section GlobalProjections

variable {β S₀ I₀ R₀ D₀ ρ₀ : ℝ} {r d : ℝ → ℝ}
  {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}

/-- Continuity of `S` on `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.continuousOn_S
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn S (Set.Ici 0) := hsol.1

/-- Continuity of `I` on `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.continuousOn_I
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn I (Set.Ici 0) := hsol.2.1

/-- Continuity of `R` on `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.continuousOn_R
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn R (Set.Ici 0) := hsol.2.2.1

/-- Continuity of `D` on `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.continuousOn_D
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn D (Set.Ici 0) := hsol.2.2.2.1

/-- Continuity of `ρ` on `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.continuousOn_ρ
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn ρ (Set.Ici 0) := hsol.2.2.2.2.1

/-- Initial value `S 0 = S₀` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.S_init
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    S 0 = S₀ := hsol.2.2.2.2.2.1

/-- Initial value `I 0 = I₀` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.I_init
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    I 0 = I₀ := hsol.2.2.2.2.2.2.1

/-- Initial value `R 0 = R₀` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.R_init
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    R 0 = R₀ := hsol.2.2.2.2.2.2.2.1

/-- Initial value `D 0 = D₀` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.D_init
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    D 0 = D₀ := hsol.2.2.2.2.2.2.2.2.1

/-- Initial value `ρ 0 = ρ₀` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.ρ_init
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ρ 0 = ρ₀ := hsol.2.2.2.2.2.2.2.2.2.1

/-- Time derivative of `S` within `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.hasDeriv_S
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Ici 0) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `I` within `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.hasDeriv_I
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt I
      (newlyInfectedIndep β S I ρ t -
        (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
        (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
      (Set.Ici 0) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `R` within `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.hasDeriv_R
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt R
      (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `D` within `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.hasDeriv_D
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt D
      (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Ici 0) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `ρ` within `[0, ∞)` from `IsGlobalAgeIndepEpidemicSolution`. -/
theorem IsGlobalAgeIndepEpidemicSolution.hasDeriv_ρ
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Ici 0) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht

/-- Restriction of a global age-independent solution on `[0, ∞)` to any finite horizon `[0, T]`. -/
theorem IsGlobalAgeIndepEpidemicSolution.to_Icc
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (T : ℝ) :
    IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  exact (isAgeIndepEpidemicSolution_iff ..).mpr
    ⟨hsol.continuousOn_S.mono hsub, hsol.continuousOn_I.mono hsub,
     hsol.continuousOn_R.mono hsub, hsol.continuousOn_D.mono hsub,
     hsol.continuousOn_ρ.mono hsub,
     hsol.S_init, hsol.I_init, hsol.R_init, hsol.D_init, hsol.ρ_init,
     fun t ht ↦ (hsol.hasDeriv_S (hsub ht)).mono hsub,
     fun t ht ↦ (hsol.hasDeriv_I (hsub ht)).mono hsub,
     fun t ht ↦ (hsol.hasDeriv_R (hsub ht)).mono hsub,
     fun t ht ↦ (hsol.hasDeriv_D (hsub ht)).mono hsub,
     fun t ht ↦ (hsol.hasDeriv_ρ (hsub ht)).mono hsub⟩

private lemma to_ageSolution_unit {T β S₀ I₀ R₀ D₀ ρ₀ : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    IsAgeEpidemicSolution 1 T (fun _ ↦ β) (fun _ ↦ 1) (fun _ ↦ S₀) (fun _ ↦ I₀)
      (fun _ ↦ R₀) (fun _ ↦ D₀) (fun _ ↦ ρ₀) (fun _ t ↦ r t) (fun _ t ↦ d t)
      (fun I_age _ t ↦ m (fun τ ↦ I_age 0 τ) t) P
      (fun _ t ↦ S t) (fun _ t ↦ I t) (fun _ t ↦ R t) (fun _ t ↦ D t) (fun _ t ↦ ρ t) := by
  have hJ : ∀ a t : ℝ,
      newlyInfected (fun _ ↦ β) (fun _ ↦ 1) 1
        (fun _ τ ↦ S τ) (fun _ τ ↦ I τ) (fun _ τ ↦ ρ τ) a t =
      newlyInfectedIndep β S I ρ t := fun a t ↦ by
    rw [newlyInfected_apply, newlyInfectedIndep_apply]
    simp
  refine (isAgeEpidemicSolution_iff ..).mpr
    ⟨hsol.continuousOn_S.comp continuousOn_snd fun _ hp ↦ hp.2,
     hsol.continuousOn_I.comp continuousOn_snd fun _ hp ↦ hp.2,
     hsol.continuousOn_R.comp continuousOn_snd fun _ hp ↦ hp.2,
     hsol.continuousOn_D.comp continuousOn_snd fun _ hp ↦ hp.2,
     hsol.continuousOn_ρ.comp continuousOn_snd fun _ hp ↦ hp.2,
     fun _ _ ↦ hsol.S_init, fun _ _ ↦ hsol.I_init, fun _ _ ↦ hsol.R_init,
     fun _ _ ↦ hsol.D_init, fun _ _ ↦ hsol.ρ_init, ?_, ?_, ?_, ?_, ?_⟩
  · intro a _ t ht; simpa [hJ a t] using hsol.hasDeriv_S ht
  · intro a _ t ht; simpa [hJ a] using hsol.hasDeriv_I ht
  · intro a _ t ht; simpa [hJ a] using hsol.hasDeriv_R ht
  · intro a _ t ht; simpa [hJ a] using hsol.hasDeriv_D ht
  · intro a _ t ht; simpa using hsol.hasDeriv_ρ ht

/-- Positivity and uniform a priori bounds on `[0, ∞)` for a global age-independent solution
with zero initial recovered and dead counts, obtained via constant-in-age embedding on
`[0, 1] × [0, T]`. -/
theorem IsGlobalAgeIndepEpidemicSolution.bounds
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      (0 ≤ S t ∧ S t ≤ S₀ + I₀) ∧ (0 ≤ I t ∧ I t ≤ S₀ + I₀) ∧
      (0 ≤ R t ∧ R t ≤ S₀ + I₀) ∧ (0 ≤ D t ∧ D t ≤ S₀ + I₀) ∧ (0 ≤ ρ t ∧ ρ t ≤ 1) := by
  intro t ht
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hage := to_ageSolution_unit (hsol.to_Icc t)
  have hcond_age : SubunitaryRecoveryDeath (fun _ τ ↦ r τ) (fun _ τ ↦ d τ) 1 t :=
    (subunitaryRecoveryDeath_iff ..).mpr fun _ _ ζ hζ t₀ ht₀ ↦ hcond ζ hζ.1 t₀ ht₀.1
  have hb := hage.bounds_of_zero_recovered_dead zero_le_one ht
    continuousOn_const (fun _ _ ↦ hβ) continuousOn_const (fun _ _ ↦ zero_le_one)
    ((hr_cont.mono hsub).comp continuousOn_snd fun _ hp ↦ hp.2)
    (fun _ _ τ hτ ↦ hr_nonneg τ (hsub hτ))
    ((hd_cont.mono hsub).comp continuousOn_snd fun _ hp ↦ hp.2)
    (fun _ _ τ hτ ↦ hd_nonneg τ (hsub hτ)) hcond_age
    (fun _ _ ↦ hS₀) (fun _ _ ↦ hI₀) (fun _ _ ↦ hρ₀)
    ((hPm_cont.mono hsub).comp continuousOn_snd fun _ hp ↦ hp.2)
    (fun _ _ τ hτ ↦ hPm_nonneg τ (hsub hτ)) (fun _ _ ↦ hR₀) (fun _ _ ↦ hD₀)
    0 ⟨le_rfl, zero_le_one⟩ t ⟨ht, le_rfl⟩
  simpa using hb

/-- Conservation of total population on `[0, ∞)` for a global age-independent solution. -/
theorem IsGlobalAgeIndepEpidemicSolution.total_population_eq
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    S t + I t + R t + D t = S₀ + I₀ + R₀ + D₀ :=
  (to_ageSolution_unit (hsol.to_Icc t)).total_population_eq ⟨le_rfl, zero_le_one⟩ ⟨ht, le_rfl⟩

/-- Cumulative newly infected integral identity on `[0, t]` in terms of `I`, `R`, `D`. -/
theorem IsGlobalAgeIndepEpidemicSolution.integral_newlyInfectedIndep_eq
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hd_cont : ContinuousOn d (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (∫ ζ in (0 : ℝ)..t, newlyInfectedIndep β S I ρ ζ) =
      (I t - I₀) + (R t - R₀) + (D t - D₀) := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hage := to_ageSolution_unit (hsol.to_Icc t)
  have h1 := hage.integral_newlyInfected_eq continuousOn_const continuousOn_const
    ((hr_cont.mono hsub).comp continuousOn_snd fun _ hp ↦ hp.2)
    ((hd_cont.mono hsub).comp continuousOn_snd fun _ hp ↦ hp.2)
    ⟨le_rfl, zero_le_one⟩ ⟨ht, le_rfl⟩
  have hcongr : (∫ ζ in (0 : ℝ)..t,
      newlyInfected (fun _ ↦ β) (fun _ ↦ 1) 1
        (fun _ τ ↦ S τ) (fun _ τ ↦ I τ) (fun _ τ ↦ ρ τ) 0 ζ) =
      ∫ ζ in (0 : ℝ)..t, newlyInfectedIndep β S I ρ ζ :=
    intervalIntegral.integral_congr fun ζ _ ↦ by
      rw [newlyInfected_apply, newlyInfectedIndep_apply]
      simp
  simpa [hcongr] using h1

/-- Cumulative newly infected integral identity on `[0, t]` in terms of `S₀ - S(t)`. -/
theorem IsGlobalAgeIndepEpidemicSolution.intervalIntegral_newlyInfectedIndep_eq
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ζ in (0 : ℝ)..t, newlyInfectedIndep β S I ρ ζ) = S₀ - S t := by
  have hloc := hsol.to_Icc t
  have hJ_cont := continuousOn_newlyInfectedIndep
    β hloc.continuousOn_S hloc.continuousOn_I hloc.continuousOn_ρ
  have hnegJ : ContinuousOn (fun τ ↦ -newlyInfectedIndep β S I ρ τ) (Set.Icc 0 t) :=
    hJ_cont.neg
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici
    hloc.continuousOn_S hnegJ (fun τ hτ ↦ hloc.hasDeriv_S hτ) ⟨ht, le_rfl⟩
  rw [intervalIntegral.integral_neg] at hftc
  linarith [hloc.S_init]

/-- Integrating-factor representation for `1 - ρ(t)` on `[0, ∞)`. -/
theorem IsGlobalAgeIndepEpidemicSolution.one_sub_rho_eq
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    1 - ρ t = (1 - ρ₀) * Real.exp (-∫ ζ in (0 : ℝ)..t, P (m I ζ)) := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hloc := hsol.to_Icc t
  have h := one_sub_rho_eq_of_hasDerivWithinAt hloc.continuousOn_ρ (hPm_cont.mono hsub)
    (fun τ hτ ↦ hloc.hasDeriv_ρ hτ) t ⟨ht, le_rfl⟩
  simpa [hloc.ρ_init] using h

/-- Integrating-factor representation for `S(t)` on `[0, ∞)`. -/
theorem IsGlobalAgeIndepEpidemicSolution.susceptible_eq
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    S t = S₀ * Real.exp (-β * ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ) := by
  have hloc := hsol.to_Icc t
  let h : ℝ → ℝ := fun τ ↦ β * ((1 - ρ τ) * I τ)
  have hh_cont : ContinuousOn h (Set.Icc 0 t) :=
    continuousOn_const.mul ((continuousOn_const.sub hloc.continuousOn_ρ).mul hloc.continuousOn_I)
  have hs_deriv : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt S (-h τ * S τ) (Set.Icc 0 t) τ := by
    intro τ hτ
    convert hloc.hasDeriv_S hτ using 1
    simp only [h, newlyInfectedIndep_apply]
    ring
  have hrep := susceptible_eq_of_hasDerivWithinAt hloc.continuousOn_S hh_cont hs_deriv
    t ⟨ht, le_rfl⟩
  simpa [h, hloc.S_init, intervalIntegral.integral_const_mul] using hrep

/-- Susceptible compartment `S` is nonincreasing on `[0, ∞)` along a nonnegative global
solution. -/
theorem IsGlobalAgeIndepEpidemicSolution.antitoneOn_S
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t)) :
    AntitoneOn S (Set.Ici 0) := by
  have hb := hsol.bounds hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ hI₀ hR₀ hD₀ hρ₀
    hPm_cont hPm_nonneg
  intro t₁ ht₁ t₂ ht₂ hle
  rw [hsol.susceptible_eq ht₁, hsol.susceptible_eq ht₂]
  have hsub2 : Set.Icc (0 : ℝ) t₂ ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hg_cont : ContinuousOn (fun ζ ↦ (1 - ρ ζ) * I ζ) (Set.Icc 0 t₂) :=
    (continuousOn_const.sub (hsol.continuousOn_ρ.mono hsub2)).mul
      (hsol.continuousOn_I.mono hsub2)
  have hi1 : IntervalIntegrable (fun ζ ↦ (1 - ρ ζ) * I ζ) volume 0 t₁ :=
    (hg_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht₂⟩ ⟨ht₁, hle⟩)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun ζ ↦ (1 - ρ ζ) * I ζ) volume t₁ t₂ :=
    (hg_cont.mono (Set.uIcc_subset_Icc ⟨ht₁, hle⟩ ⟨ht₁.trans hle, le_rfl⟩)).intervalIntegrable
  have htail_nonneg : 0 ≤ ∫ ζ in t₁..t₂, (1 - ρ ζ) * I ζ :=
    intervalIntegral.integral_nonneg hle fun ζ hζ ↦
      mul_nonneg (sub_nonneg.mpr (hb ζ (ht₁.trans hζ.1)).2.2.2.2.2)
        (hb ζ (ht₁.trans hζ.1)).2.1.1
  have hint_le : (∫ ζ in (0 : ℝ)..t₁, (1 - ρ ζ) * I ζ) ≤
      ∫ ζ in (0 : ℝ)..t₂, (1 - ρ ζ) * I ζ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    linarith
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hS₀
  have hmul := mul_le_mul_of_nonneg_left hint_le hβ
  linarith

end GlobalProjections

end GlobalSolutions

end Papers.arxiv_2404_00365
