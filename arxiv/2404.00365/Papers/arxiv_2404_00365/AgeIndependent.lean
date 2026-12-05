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
public import Papers.arxiv_2404_00365.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Age-Independent Immuno-Epidemiological Model and Reduction

This module formalizes Section 4 (the reduced age-independent integro-differential system and the
age-integration reduction theorem from the age-distributed model) of Ghosh, Banerjee, and Volpert,
*"An age-distributed immuno-epidemiological model with information-based vaccination decision"*
(`arXiv:2404.00365v1`).

## Main declarations

* Age-independent incidence and classical solution predicate:
  `newlyInfectedIndep`, `newlyInfectedIndep_def`, `newlyInfectedIndep_apply`,
  `continuousOn_newlyInfectedIndep`, `IsAgeIndepEpidemicSolution`,
  `isAgeIndepEpidemicSolution_def`, `isAgeIndepEpidemicSolution_iff`, and projection lemmas
  `IsAgeIndepEpidemicSolution.continuousOn_S`, `IsAgeIndepEpidemicSolution.continuousOn_I`,
  `IsAgeIndepEpidemicSolution.continuousOn_R`, `IsAgeIndepEpidemicSolution.continuousOn_D`,
  `IsAgeIndepEpidemicSolution.continuousOn_ρ`, `IsAgeIndepEpidemicSolution.S_init`,
  `IsAgeIndepEpidemicSolution.I_init`, `IsAgeIndepEpidemicSolution.R_init`,
  `IsAgeIndepEpidemicSolution.D_init`, `IsAgeIndepEpidemicSolution.ρ_init`,
  `IsAgeIndepEpidemicSolution.hasDeriv_S`, `IsAgeIndepEpidemicSolution.hasDeriv_I`,
  `IsAgeIndepEpidemicSolution.hasDeriv_R`, `IsAgeIndepEpidemicSolution.hasDeriv_D`,
  `IsAgeIndepEpidemicSolution.hasDeriv_ρ`.
* Age-independent reduction theorem:
  `ageIndependent_reduction`.

## Source correspondence

* Section 4 (`\label{age_independent_model}`, `\eqref{hpp11}`–`\eqref{hpp15}`):
  `newlyInfectedIndep`, `IsAgeIndepEpidemicSolution`, `ageIndependent_reduction`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2404_00365

/-! ### Private Calculus and Age-Integration Helpers -/

section PrivateHelpers

private lemma continuousOn_slice_right_indep {A_max T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) :
    ContinuousOn (fun τ ↦ F a τ) (Set.Icc 0 T) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _τ hτ ↦ ⟨ha, hτ⟩

private lemma continuousOn_primitive_Icc_indep {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Set.Icc 0 T) := by
  have hint : IntegrableOn g (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT]
    exact hg.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rwa [Set.uIcc_of_le hT] at hprim

private lemma integral_hasDerivWithinAt_right_Icc_indep {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (g τ) (Set.Icc 0 T) τ := by
  have : Fact (τ ∈ Set.Icc 0 T) := ⟨hτ⟩
  have hsub : Set.uIcc 0 τ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hτ
  exact intervalIntegral.integral_hasDerivWithinAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ hτ)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_indep {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (g τ) (Set.Icc 0 T) τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ τ in (0 : ℝ)..t, g τ) = f t - f 0 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..τ, g x
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := continuousOn_primitive_Icc_indep hT hg
  have hdiff : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun x ↦ F x - f x) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    simpa [sub_self] using
      (integral_hasDerivWithinAt_right_Icc_indep hT hg hτ).fun_sub (hderiv τ hτ)
  have hconst := eq_of_hasDerivWithinAt_zero_Icc (hF_cont.sub hf) hdiff t ht
  simp only [F, Pi.sub_apply, intervalIntegral.integral_same] at hconst
  linarith

private lemma integral_age_sub_init_eq {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {F : ℝ → ℝ → ℝ} {F₀ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {G_hat : ℝ → ℝ}
    (hF_cont : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hF_init : ∀ a ∈ Set.Icc 0 A_max, F a 0 = F₀ a)
    (hG_cont : ContinuousOn G.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hF_deriv : ∀ a ∈ Set.Icc 0 A_max, ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun x ↦ F a x) (G a τ) (Set.Icc 0 T) τ)
    (hG_hat : ∀ τ ∈ Set.Icc 0 T, (∫ a in (0 : ℝ)..A_max, G a τ) = G_hat τ)
    (hG_hat_cont : ContinuousOn G_hat (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ ∫ a in (0 : ℝ)..A_max, F a τ) (G_hat t) (Set.Icc 0 T) t := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hsubA : Set.uIcc 0 A_max ⊆ Set.Icc 0 A_max := by rw [Set.uIcc_of_le hA]
  have hiF0 : IntervalIntegrable (fun a ↦ F a 0) volume 0 A_max :=
    ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun a ha ↦ ⟨ha, h0T⟩).mono hsubA).intervalIntegrable
  have heq : ∀ t ∈ Set.Icc 0 T,
      (∫ a in (0 : ℝ)..A_max, F a t) =
        (∫ a in (0 : ℝ)..A_max, F₀ a) + ∫ τ in (0 : ℝ)..t, G_hat τ := by
    intro t ht
    have hiFt : IntervalIntegrable (fun a ↦ F a t) volume 0 A_max :=
      ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun a ha ↦ ⟨ha, ht⟩).mono hsubA).intervalIntegrable
    have hsub_prod : Set.uIoc 0 A_max ×ˢ Set.uIoc 0 t ⊆ Set.Icc 0 A_max ×ˢ Set.Icc 0 T := by
      rw [Set.uIoc_of_le hA, Set.uIoc_of_le ht.1]
      exact Set.prod_mono Set.Ioc_subset_Icc_self
        ((Set.Ioc_subset_Ioc_right ht.2).trans Set.Ioc_subset_Icc_self)
    have hG_int : IntegrableOn G.uncurry (Set.uIoc 0 A_max ×ˢ Set.uIoc 0 t) volume :=
      (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_prod
    have hswap := intervalIntegral_intervalIntegral_swap (F := G) hG_int
    have h1 : (∫ a in (0 : ℝ)..A_max, F a t) - (∫ a in (0 : ℝ)..A_max, F a 0) =
        ∫ a in (0 : ℝ)..A_max, ∫ τ in (0 : ℝ)..t, G a τ := by
      rw [← intervalIntegral.integral_sub hiFt hiF0]
      refine intervalIntegral.integral_congr fun a ha ↦ ?_
      rw [Set.uIcc_of_le hA] at ha
      exact (integral_eq_sub_of_hasDerivWithinAt_Icc_indep
        (continuousOn_slice_right_indep hF_cont ha) (continuousOn_slice_right_indep hG_cont ha)
        (hF_deriv a ha) ht).symm
    have h2 : (∫ τ in (0 : ℝ)..t, ∫ a in (0 : ℝ)..A_max, G a τ) =
        ∫ τ in (0 : ℝ)..t, G_hat τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht.1] at hτ
        exact hG_hat τ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hinit_eq : (∫ a in (0 : ℝ)..A_max, F a 0) = ∫ a in (0 : ℝ)..A_max, F₀ a :=
      intervalIntegral.integral_congr fun a ha ↦ hF_init a (by rwa [Set.uIcc_of_le hA] at ha)
    linarith [h1, hswap, h2, hinit_eq]
  intro t ht
  have hderiv : HasDerivWithinAt
      (fun τ ↦ (∫ a in (0 : ℝ)..A_max, F₀ a) + ∫ x in (0 : ℝ)..τ, G_hat x)
      (G_hat t) (Set.Icc 0 T) t := by
    simpa using (hasDerivWithinAt_const t (Set.Icc 0 T)
      (∫ a in (0 : ℝ)..A_max, F₀ a)).fun_add
      (integral_hasDerivWithinAt_right_Icc_indep hT hG_hat_cont ht)
  exact hderiv.congr heq (heq t ht)

end PrivateHelpers

/-! ### Section 4: Age-Independent Model and Reduction Theorem -/

section AgeIndependentModel

/-- Rate `J(t) = β * S(t) * (1 - ρ(t)) * I(t)` of newly infected individuals in the
age-independent model. -/
noncomputable def newlyInfectedIndep (β : ℝ) (S I ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * S t * (1 - ρ t) * I t

/-- Definitional equality for `newlyInfectedIndep`. -/
theorem newlyInfectedIndep_def (β : ℝ) (S I ρ : ℝ → ℝ) :
    newlyInfectedIndep β S I ρ = fun t ↦ β * S t * (1 - ρ t) * I t :=
  rfl

/-- Pointwise evaluation lemma for `newlyInfectedIndep`. -/
@[simp, grind =]
theorem newlyInfectedIndep_apply (β : ℝ) (S I ρ : ℝ → ℝ) (t : ℝ) :
    newlyInfectedIndep β S I ρ t = β * S t * (1 - ρ t) * I t :=
  rfl

/-- Continuity on `s` of `newlyInfectedIndep β S I ρ` when `S`, `I`, and `ρ` are continuous
on `s`. -/
theorem continuousOn_newlyInfectedIndep (β : ℝ) {s : Set ℝ} {S I ρ : ℝ → ℝ}
    (hS : ContinuousOn S s) (hI : ContinuousOn I s) (hρ : ContinuousOn ρ s) :
    ContinuousOn (newlyInfectedIndep β S I ρ) s :=
  ContinuousOn.mul
    (ContinuousOn.mul (ContinuousOn.mul continuousOn_const hS)
      (ContinuousOn.sub continuousOn_const hρ))
    hI

/-- Classical solution predicate on `[0, T]` for the reduced age-independent
immuno-epidemiological integro-differential system. -/
def IsAgeIndepEpidemicSolution (T β S₀ I₀ R₀ D₀ ρ₀ : ℝ) (r d : ℝ → ℝ)
    (m : (ℝ → ℝ) → ℝ → ℝ) (P : ℝ → ℝ) (S I R D ρ : ℝ → ℝ) : Prop :=
  ContinuousOn S (Set.Icc 0 T) ∧ ContinuousOn I (Set.Icc 0 T) ∧
  ContinuousOn R (Set.Icc 0 T) ∧ ContinuousOn D (Set.Icc 0 T) ∧
  ContinuousOn ρ (Set.Icc 0 T) ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧ D 0 = D₀ ∧ ρ 0 = ρ₀ ∧
  (∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Icc 0 T) t) ∧
  (∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt I
      (newlyInfectedIndep β S I ρ t -
        (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
        (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
      (Set.Icc 0 T) t) ∧
  (∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt R
      (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t) ∧
  (∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt D
      (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t) ∧
  (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Icc 0 T) t)

/-- Definitional equality for `IsAgeIndepEpidemicSolution`. -/
theorem isAgeIndepEpidemicSolution_def (T β S₀ I₀ R₀ D₀ ρ₀ : ℝ) (r d : ℝ → ℝ)
    (m : (ℝ → ℝ) → ℝ → ℝ) (P : ℝ → ℝ) (S I R D ρ : ℝ → ℝ) :
    IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S (Set.Icc 0 T) ∧ ContinuousOn I (Set.Icc 0 T) ∧
      ContinuousOn R (Set.Icc 0 T) ∧ ContinuousOn D (Set.Icc 0 T) ∧
      ContinuousOn ρ (Set.Icc 0 T) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧ D 0 = D₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt I
          (newlyInfectedIndep β S I ρ t -
            (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
            (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
          (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt R
          (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt D
          (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Icc 0 T) t) :=
  Iff.rfl

/-- Unfolding lemma for `IsAgeIndepEpidemicSolution`. -/
theorem isAgeIndepEpidemicSolution_iff (T β S₀ I₀ R₀ D₀ ρ₀ : ℝ) (r d : ℝ → ℝ)
    (m : (ℝ → ℝ) → ℝ → ℝ) (P : ℝ → ℝ) (S I R D ρ : ℝ → ℝ) :
    IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S (Set.Icc 0 T) ∧ ContinuousOn I (Set.Icc 0 T) ∧
      ContinuousOn R (Set.Icc 0 T) ∧ ContinuousOn D (Set.Icc 0 T) ∧
      ContinuousOn ρ (Set.Icc 0 T) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧ D 0 = D₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt I
          (newlyInfectedIndep β S I ρ t -
            (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
            (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
          (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt R
          (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt D
          (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Icc 0 T) t) :=
  Iff.rfl

section IndepProjections

variable {T β S₀ I₀ R₀ D₀ ρ₀ : ℝ} {r d : ℝ → ℝ}
  {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}

/-- Continuity of `S` on `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.continuousOn_S
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn S (Set.Icc 0 T) := hsol.1

/-- Continuity of `I` on `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.continuousOn_I
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn I (Set.Icc 0 T) := hsol.2.1

/-- Continuity of `R` on `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.continuousOn_R
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn R (Set.Icc 0 T) := hsol.2.2.1

/-- Continuity of `D` on `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.continuousOn_D
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn D (Set.Icc 0 T) := hsol.2.2.2.1

/-- Continuity of `ρ` on `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.continuousOn_ρ
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn ρ (Set.Icc 0 T) := hsol.2.2.2.2.1

/-- Initial value `S 0 = S₀` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.S_init
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    S 0 = S₀ := hsol.2.2.2.2.2.1

/-- Initial value `I 0 = I₀` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.I_init
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    I 0 = I₀ := hsol.2.2.2.2.2.2.1

/-- Initial value `R 0 = R₀` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.R_init
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    R 0 = R₀ := hsol.2.2.2.2.2.2.2.1

/-- Initial value `D 0 = D₀` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.D_init
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    D 0 = D₀ := hsol.2.2.2.2.2.2.2.2.1

/-- Initial value `ρ 0 = ρ₀` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.ρ_init
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ρ 0 = ρ₀ := hsol.2.2.2.2.2.2.2.2.2.1

/-- Time derivative of `S` within `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.hasDeriv_S
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt S (-newlyInfectedIndep β S I ρ t) (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `I` within `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.hasDeriv_I
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt I
      (newlyInfectedIndep β S I ρ t -
        (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) -
        (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ))
      (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `R` within `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.hasDeriv_R
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt R
      (∫ ζ in (0 : ℝ)..t, r (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `D` within `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.hasDeriv_D
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt D
      (∫ ζ in (0 : ℝ)..t, d (t - ζ) * newlyInfectedIndep β S I ρ ζ) (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Time derivative of `ρ` within `[0, T]` from `IsAgeIndepEpidemicSolution`. -/
theorem IsAgeIndepEpidemicSolution.hasDeriv_ρ
    (hsol : IsAgeIndepEpidemicSolution T β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt ρ (P (m I t) * (1 - ρ t)) (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht

end IndepProjections

private lemma volterra_age_reduction {A_max T : ℝ} (hA : 0 ≤ A_max)
    {k : ℝ → ℝ → ℝ} {k₀ : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {J_hat : ℝ → ℝ}
    (hk : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, k a t = k₀ t)
    (hk₀_cont : ContinuousOn k₀ (Set.Icc 0 T))
    (hJ_cont : ContinuousOn J.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hJ_hat : ∀ t ∈ Set.Icc 0 T, (∫ a in (0 : ℝ)..A_max, J a t) = J_hat t)
    (hJ_hat_cont : ContinuousOn J_hat (Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun a t ↦ ∫ ζ in (0 : ℝ)..t, k a (t - ζ) * J a ζ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      (∫ a in (0 : ℝ)..A_max, ∫ ζ in (0 : ℝ)..t, k a (t - ζ) * J a ζ) =
        ∫ ζ in (0 : ℝ)..t, k₀ (t - ζ) * J_hat ζ) ∧
    ContinuousOn (fun t ↦ ∫ ζ in (0 : ℝ)..t, k₀ (t - ζ) * J_hat ζ) (Set.Icc 0 T) := by
  let kExt : ℝ → ℝ → ℝ := fun _ t ↦ k₀ t
  have hkExt_cont : ContinuousOn kExt.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hk₀_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hconv : ContinuousOn
      (Function.uncurry fun a t ↦ ∫ ζ in (0 : ℝ)..t, k a (t - ζ) * J a ζ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
    refine (continuousOn_volterraConv (k := kExt) (f := J) hkExt_cont hJ_cont).congr
      fun p hp ↦ intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le hp.2.1] at hζ
    have hsubT : p.2 - ζ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hζ.2, by linarith [hζ.1, hp.2.2]⟩
    simp only [kExt, hk p.1 hp.1 (p.2 - ζ) hsubT]
  have hint : ∀ t ∈ Set.Icc 0 T,
      (∫ a in (0 : ℝ)..A_max, ∫ ζ in (0 : ℝ)..t, k a (t - ζ) * J a ζ) =
        ∫ ζ in (0 : ℝ)..t, k₀ (t - ζ) * J_hat ζ := by
    intro t ht
    let G : ℝ → ℝ → ℝ := fun a ζ ↦ k₀ (t - ζ) * J a ζ
    have hG_cont : ContinuousOn G.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 t) :=
      show ContinuousOn (fun p : ℝ × ℝ ↦ k₀ (t - p.2) * J p.1 p.2)
          (Set.Icc 0 A_max ×ˢ Set.Icc 0 t) from
        (hk₀_cont.comp
          (continuousOn_const.sub continuousOn_snd (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 t))
          fun p hp ↦ ⟨sub_nonneg.mpr hp.2.2, by dsimp; linarith [hp.2.1, ht.2]⟩).mul
          (hJ_cont.mono (Set.prod_mono le_rfl (Set.Icc_subset_Icc_right ht.2)))
    have hsub_prod : Set.uIoc 0 A_max ×ˢ Set.uIoc 0 t ⊆ Set.Icc 0 A_max ×ˢ Set.Icc 0 t := by
      rw [Set.uIoc_of_le hA, Set.uIoc_of_le ht.1]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hG_int : IntegrableOn G.uncurry (Set.uIoc 0 A_max ×ˢ Set.uIoc 0 t) volume :=
      (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_prod
    have hL : (∫ a in (0 : ℝ)..A_max, ∫ ζ in (0 : ℝ)..t, k a (t - ζ) * J a ζ) =
        ∫ a in (0 : ℝ)..A_max, ∫ ζ in (0 : ℝ)..t, G a ζ :=
      intervalIntegral.integral_congr fun a ha ↦ intervalIntegral.integral_congr fun ζ hζ ↦ by
        rw [Set.uIcc_of_le hA] at ha
        rw [Set.uIcc_of_le ht.1] at hζ
        simp only [G, hk a ha (t - ζ) ⟨sub_nonneg.mpr hζ.2, by linarith [hζ.1, ht.2]⟩]
    have hR : (∫ ζ in (0 : ℝ)..t, ∫ a in (0 : ℝ)..A_max, G a ζ) =
        ∫ ζ in (0 : ℝ)..t, k₀ (t - ζ) * J_hat ζ :=
      intervalIntegral.integral_congr fun ζ hζ ↦ by
        rw [Set.uIcc_of_le ht.1] at hζ
        simp only [G, intervalIntegral.integral_const_mul, hJ_hat ζ ⟨hζ.1, hζ.2.trans ht.2⟩]
    rw [hL, intervalIntegral_intervalIntegral_swap (F := G) hG_int, hR]
  have hhat_cont : ContinuousOn (fun t ↦ ∫ ζ in (0 : ℝ)..t, k₀ (t - ζ) * J_hat ζ)
      (Set.Icc 0 T) :=
    continuousOn_slice_right_indep (continuousOn_volterraConv
      (k := fun _ t ↦ k₀ t) (f := fun _ t ↦ J_hat t)
      (hk₀_cont.comp (continuousOn_snd (s := Set.Icc 0 0 ×ˢ Set.Icc 0 T)) fun _ hp ↦ hp.2)
      (hJ_hat_cont.comp (continuousOn_snd (s := Set.Icc 0 0 ×ˢ Set.Icc 0 T)) fun _ hp ↦ hp.2))
      ⟨le_rfl, le_rfl⟩
  exact ⟨hconv, hint, hhat_cont⟩

/-- Age-Independent Reduction Theorem: when all parameters and the information index of an
age-distributed solution are independent of age `a ∈ [0, A_max]`, the age-integrated compartments
`(∫ S, ∫ I, ∫ R, ∫ D, ρ 0)` satisfy `IsAgeIndepEpidemicSolution`. -/
theorem ageIndependent_reduction {A_max T α₀ W ρ₀_const : ℝ}
    {α V S₀ I₀ R₀ D₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {r₀ d₀ : ℝ → ℝ}
    {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {m_ind : (ℝ → ℝ) → ℝ → ℝ}
    {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ → ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα : ∀ a ∈ Set.Icc 0 A_max, α a = α₀)
    (hV : ∀ a ∈ Set.Icc 0 A_max, V a = W)
    (hr : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, r a t = r₀ t)
    (hd : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, d a t = d₀ t)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, ρ₀ a = ρ₀_const)
    (hm : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      m I a t = m_ind (fun τ ↦ ∫ y in (0 : ℝ)..A_max, I y τ) t)
    (hr₀_cont : ContinuousOn r₀ (Set.Icc 0 T))
    (hd₀_cont : ContinuousOn d₀ (Set.Icc 0 T))
    (hPm_cont : ContinuousOn
      (fun t ↦ P (m_ind (fun τ ↦ ∫ y in (0 : ℝ)..A_max, I y τ) t)) (Set.Icc 0 T)) :
    IsAgeIndepEpidemicSolution T (α₀ * W)
      (∫ a in (0 : ℝ)..A_max, S₀ a) (∫ a in (0 : ℝ)..A_max, I₀ a)
      (∫ a in (0 : ℝ)..A_max, R₀ a) (∫ a in (0 : ℝ)..A_max, D₀ a)
      ρ₀_const r₀ d₀ m_ind P
      (fun t ↦ ∫ a in (0 : ℝ)..A_max, S a t)
      (fun t ↦ ∫ a in (0 : ℝ)..A_max, I a t)
      (fun t ↦ ∫ a in (0 : ℝ)..A_max, R a t)
      (fun t ↦ ∫ a in (0 : ℝ)..A_max, D a t)
      (fun t ↦ ρ 0 t) := by
  let S_hat : ℝ → ℝ := fun t ↦ ∫ a in (0 : ℝ)..A_max, S a t
  let I_hat : ℝ → ℝ := fun t ↦ ∫ a in (0 : ℝ)..A_max, I a t
  let R_hat : ℝ → ℝ := fun t ↦ ∫ a in (0 : ℝ)..A_max, R a t
  let D_hat : ℝ → ℝ := fun t ↦ ∫ a in (0 : ℝ)..A_max, D a t
  let rho_hat : ℝ → ℝ := fun t ↦ ρ 0 t
  have h0A : (0 : ℝ) ∈ Set.Icc 0 A_max := ⟨le_rfl, hA⟩
  have hS_cont := continuousOn_integral_left_of_nonneg hA hsol.continuousOn_S
  have hI_cont := continuousOn_integral_left_of_nonneg hA hsol.continuousOn_I
  have hR_cont := continuousOn_integral_left_of_nonneg hA hsol.continuousOn_R
  have hD_cont := continuousOn_integral_left_of_nonneg hA hsol.continuousOn_D
  have hrho_cont := continuousOn_slice_right_indep hsol.continuousOn_ρ h0A
  have hS_init : S_hat 0 = ∫ a in (0 : ℝ)..A_max, S₀ a :=
    intervalIntegral.integral_congr fun a ha ↦ hsol.S_init (by rwa [Set.uIcc_of_le hA] at ha)
  have hI_init : I_hat 0 = ∫ a in (0 : ℝ)..A_max, I₀ a :=
    intervalIntegral.integral_congr fun a ha ↦ hsol.I_init (by rwa [Set.uIcc_of_le hA] at ha)
  have hR_init : R_hat 0 = ∫ a in (0 : ℝ)..A_max, R₀ a :=
    intervalIntegral.integral_congr fun a ha ↦ hsol.R_init (by rwa [Set.uIcc_of_le hA] at ha)
  have hD_init : D_hat 0 = ∫ a in (0 : ℝ)..A_max, D₀ a :=
    intervalIntegral.integral_congr fun a ha ↦ hsol.D_init (by rwa [Set.uIcc_of_le hA] at ha)
  have hrho_init : rho_hat 0 = ρ₀_const := by
    rw [show rho_hat 0 = ρ 0 0 from rfl, hsol.ρ_init h0A, hρ₀ 0 h0A]
  have hrho_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, ρ a t = rho_hat t := by
    intro a ha t ht
    have ha_rep := one_sub_rho_eq_of_hasDerivWithinAt
      (continuousOn_slice_right_indep hsol.continuousOn_ρ ha) hPm_cont
      (fun τ hτ ↦ by simpa [I_hat, hm a ha τ hτ] using hsol.hasDeriv_ρ ha hτ) t ht
    have h0_rep := one_sub_rho_eq_of_hasDerivWithinAt
      (continuousOn_slice_right_indep hsol.continuousOn_ρ h0A) hPm_cont
      (fun τ hτ ↦ by simpa [I_hat, hm 0 h0A τ hτ] using hsol.hasDeriv_ρ h0A hτ) t ht
    rw [hsol.ρ_init ha, hρ₀ a ha] at ha_rep
    rw [hsol.ρ_init h0A, hρ₀ 0 h0A] at h0_rep
    linarith
  let J := newlyInfected α V A_max S I ρ
  let J_hat := newlyInfectedIndep (α₀ * W) S_hat I_hat rho_hat
  have hJ_cont : ContinuousOn J.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hsol.continuousOn_newlyInfected (continuousOn_const.congr hα) (continuousOn_const.congr hV)
  have hJ_hat_cont := continuousOn_newlyInfectedIndep (α₀ * W) hS_cont hI_cont hrho_cont
  have hJ_hat_eq : ∀ t ∈ Set.Icc 0 T, (∫ a in (0 : ℝ)..A_max, J a t) = J_hat t := by
    intro t ht
    have hVI : (∫ y in (0 : ℝ)..A_max, V y * I y t) = W * I_hat t := by
      calc
        (∫ y in (0 : ℝ)..A_max, V y * I y t)
            = ∫ y in (0 : ℝ)..A_max, W * I y t :=
              intervalIntegral.integral_congr fun y hy ↦ by
                rw [Set.uIcc_of_le hA] at hy
                rw [hV y hy]
        _ = W * I_hat t := intervalIntegral.integral_const_mul W _
    have hcongr : (∫ a in (0 : ℝ)..A_max, J a t) =
        ∫ a in (0 : ℝ)..A_max, S a t * (α₀ * W * (1 - rho_hat t) * I_hat t) := by
      refine intervalIntegral.integral_congr fun a ha ↦ ?_
      rw [Set.uIcc_of_le hA] at ha
      dsimp only [J]
      rw [newlyInfected_apply, hα a ha, hrho_eq a ha t ht, hVI]
      ring
    rw [hcongr, intervalIntegral.integral_mul_const]
    simp only [J_hat, newlyInfectedIndep_apply, S_hat]
    ring
  have hnegJ_cont : ContinuousOn (Function.uncurry fun a τ ↦ -J a τ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hJ_cont.neg
  have hnegJ_hat_cont : ContinuousOn (fun τ ↦ -J_hat τ) (Set.Icc 0 T) :=
    hJ_hat_cont.neg
  have hS_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt S_hat (-J_hat t) (Set.Icc 0 T) t :=
    integral_age_sub_init_eq hA hT hsol.continuousOn_S (fun _ h ↦ hsol.S_init h)
      hnegJ_cont (fun _ h1 _ h2 ↦ hsol.hasDeriv_S h1 h2)
      (fun t ht ↦ by rw [intervalIntegral.integral_neg, hJ_hat_eq t ht]) hnegJ_hat_cont
  obtain ⟨hconv_r_cont, hint_r, hhat_r_cont⟩ :=
    volterra_age_reduction hA hr hr₀_cont hJ_cont hJ_hat_eq hJ_hat_cont
  obtain ⟨hconv_d_cont, hint_d, hhat_d_cont⟩ :=
    volterra_age_reduction hA hd hd₀_cont hJ_cont hJ_hat_eq hJ_hat_cont
  have hR_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt R_hat (∫ ζ in (0 : ℝ)..t, r₀ (t - ζ) * J_hat ζ) (Set.Icc 0 T) t :=
    integral_age_sub_init_eq hA hT hsol.continuousOn_R (fun _ h ↦ hsol.R_init h)
      hconv_r_cont (fun _ h1 _ h2 ↦ hsol.hasDeriv_R h1 h2) hint_r hhat_r_cont
  have hD_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt D_hat (∫ ζ in (0 : ℝ)..t, d₀ (t - ζ) * J_hat ζ) (Set.Icc 0 T) t :=
    integral_age_sub_init_eq hA hT hsol.continuousOn_D (fun _ h ↦ hsol.D_init h)
      hconv_d_cont (fun _ h1 _ h2 ↦ hsol.hasDeriv_D h1 h2) hint_d hhat_d_cont
  let G_I : ℝ → ℝ → ℝ := fun a t ↦
    J a t - (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * J a ζ) -
      (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * J a ζ)
  let G_I_hat : ℝ → ℝ := fun t ↦
    J_hat t - (∫ ζ in (0 : ℝ)..t, r₀ (t - ζ) * J_hat ζ) -
      (∫ ζ in (0 : ℝ)..t, d₀ (t - ζ) * J_hat ζ)
  have hGI_cont : ContinuousOn G_I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    (hJ_cont.sub hconv_r_cont).sub hconv_d_cont
  have hGI_hat_cont : ContinuousOn G_I_hat (Set.Icc 0 T) :=
    (hJ_hat_cont.sub hhat_r_cont).sub hhat_d_cont
  have hsubA : Set.uIcc 0 A_max ⊆ Set.Icc 0 A_max := by rw [Set.uIcc_of_le hA]
  have hGI_eq : ∀ t ∈ Set.Icc 0 T, (∫ a in (0 : ℝ)..A_max, G_I a t) = G_I_hat t := by
    intro t ht
    have hiJ : IntervalIntegrable (fun a ↦ J a t) volume 0 A_max :=
      ((hJ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun a ha ↦ ⟨ha, ht⟩).mono hsubA).intervalIntegrable
    have hir : IntervalIntegrable (fun a ↦ ∫ ζ in (0 : ℝ)..t, r a (t - ζ) * J a ζ) volume 0 A_max :=
      ((hconv_r_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun a ha ↦ ⟨ha, ht⟩).mono hsubA).intervalIntegrable
    have hid : IntervalIntegrable (fun a ↦ ∫ ζ in (0 : ℝ)..t, d a (t - ζ) * J a ζ) volume 0 A_max :=
      ((hconv_d_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun a ha ↦ ⟨ha, ht⟩).mono hsubA).intervalIntegrable
    simp only [G_I, G_I_hat]
    rw [intervalIntegral.integral_sub (hiJ.sub hir) hid, intervalIntegral.integral_sub hiJ hir,
      hJ_hat_eq t ht, hint_r t ht, hint_d t ht]
  have hI_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt I_hat (G_I_hat t) (Set.Icc 0 T) t :=
    integral_age_sub_init_eq hA hT hsol.continuousOn_I (fun _ h ↦ hsol.I_init h)
      hGI_cont (fun _ h1 _ h2 ↦ hsol.hasDeriv_I h1 h2) hGI_eq hGI_hat_cont
  have hrho_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt rho_hat (P (m_ind I_hat t) * (1 - rho_hat t)) (Set.Icc 0 T) t :=
    fun t ht ↦ by simpa [rho_hat, I_hat, hm 0 h0A t ht] using hsol.hasDeriv_ρ h0A ht
  exact (isAgeIndepEpidemicSolution_iff ..).mpr
    ⟨hS_cont, hI_cont, hR_cont, hD_cont, hrho_cont,
     hS_init, hI_init, hR_init, hD_init, hrho_init,
     hS_deriv, hI_deriv, hR_deriv, hD_deriv, hrho_deriv⟩

end AgeIndependentModel

end Papers.arxiv_2404_00365
