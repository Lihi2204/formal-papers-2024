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
public import Papers.arxiv_2404_00365.ContractionEstimate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Age-Distributed Immuno-Epidemiological Model: Existence and Uniqueness

This module formalizes the main well-posedness theorem (`\label{existence_uniqueness}` in
Section 3.3) of Ghosh, Banerjee, and Volpert, *"An age-distributed immuno-epidemiological model
with information-based vaccination decision"* (`arXiv:2404.00365v1`), establishing existence and
uniqueness of a positive classical solution on `[0, A_max] × [0, T]` via the Banach fixed-point
theorem in Bielecki's weighted metric space.

## Main declarations

* Unique fixed point and equivalence with classical solutions:
  `existsUnique_fixedPoint_fixedPointMap`, `isAgeEpidemicSolution_iff_fixedPoint`.
* Main existence and uniqueness theorems:
  `exists_and_uniqueOn_ageEpidemicSolution`,
  `exists_and_uniqueOn_ageEpidemicSolution_pointwise`.

## Source correspondence

* Section 3.3:
  `existsUnique_fixedPoint_fixedPointMap`, `isAgeEpidemicSolution_iff_fixedPoint`,
  `exists_and_uniqueOn_ageEpidemicSolution`,
  `exists_and_uniqueOn_ageEpidemicSolution_pointwise`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2404_00365

/-! ### Private Calculus and Volterra Congruence Helpers -/

section WellPosednessHelpers

private lemma continuous_of_abs_sub_le_wp {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact hf x y).continuous

private lemma continuousOn_slice_right_wp {A_max T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) :
    ContinuousOn (fun τ ↦ F a τ) (Set.Icc 0 T) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _τ hτ ↦ ⟨ha, hτ⟩

private lemma continuousOn_primitive_Icc_wp {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Set.Icc 0 T) := by
  have hint : IntegrableOn g (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT]
    exact hg.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rwa [Set.uIcc_of_le hT] at hprim

private lemma integral_hasDerivWithinAt_right_Icc_wp {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (g τ) (Set.Icc 0 T) τ := by
  have : Fact (τ ∈ Set.Icc 0 T) := ⟨hτ⟩
  have hsub : Set.uIcc 0 τ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hτ
  exact intervalIntegral.integral_hasDerivWithinAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ hτ)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_wp {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (g τ) (Set.Icc 0 T) τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ τ in (0 : ℝ)..t, g τ) = f t - f 0 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..τ, g x
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := continuousOn_primitive_Icc_wp hT hg
  have hdiff : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun x ↦ F x - f x) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    simpa [sub_self] using
      (integral_hasDerivWithinAt_right_Icc_wp hT hg hτ).fun_sub (hderiv τ hτ)
  have hconst := eq_of_hasDerivWithinAt_zero_Icc (hF_cont.sub hf) hdiff t ht
  simp only [F, Pi.sub_apply, intervalIntegral.integral_same] at hconst
  linarith

private lemma hasDerivWithinAt_volterra_integral {A_max T : ℝ} (hT : 0 ≤ T)
    {k : ℝ → ℝ → ℝ} (hk_cont : ContinuousOn k.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {J : ℝ → ℝ → ℝ} (hJ_cont : ContinuousOn J.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun τ ↦ ∫ ζ in (0 : ℝ)..τ, ∫ ξ in (0 : ℝ)..ζ, k a (ζ - ξ) * J a ξ)
      (∫ ξ in (0 : ℝ)..t, k a (t - ξ) * J a ξ) (Set.Icc 0 T) t :=
  integral_hasDerivWithinAt_right_Icc_wp hT
    (continuousOn_slice_right_wp (continuousOn_volterraConv (k := k) (f := J) hk_cont hJ_cont) ha)
    ht

private lemma volterra_integral_congr_right {t : ℝ} (ht : 0 ≤ t) {k J₁ J₂ : ℝ → ℝ}
    (hJ : ∀ ξ ∈ Set.Icc 0 t, J₁ ξ = J₂ ξ) :
    (∫ ξ in (0 : ℝ)..t, k (t - ξ) * J₁ ξ) = ∫ ξ in (0 : ℝ)..t, k (t - ξ) * J₂ ξ := by
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [Set.uIcc_of_le ht] at hξ
  rw [hJ ξ hξ]

private lemma infectedKernelOp_eq_sub_integrals {A_max T : ℝ}
    {α V S₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hJ_cont : ContinuousOn (Function.uncurry (newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a ζ : ℝ} (ha : a ∈ Set.Icc 0 A_max) (hζ : ζ ∈ Set.Icc 0 T) :
    infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ =
      newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ζ -
        (∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ξ) -
        (∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ξ) := by
  let J := newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ
  have hsubζ : Set.Icc 0 ζ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hζ.2
  have hsub_uIcc : Set.uIcc 0 ζ ⊆ Set.Icc 0 ζ := by rw [Set.uIcc_of_le hζ.1]
  have hr_slice : ContinuousOn (fun ξ ↦ r a (ζ - ξ)) (Set.Icc 0 ζ) :=
    (continuousOn_slice_right_wp hr_cont ha).comp
      (continuousOn_const.sub continuousOn_id (s := Set.Icc 0 ζ))
      fun ξ hξ ↦ ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hζ.2]⟩
  have hd_slice : ContinuousOn (fun ξ ↦ d a (ζ - ξ)) (Set.Icc 0 ζ) :=
    (continuousOn_slice_right_wp hd_cont ha).comp
      (continuousOn_const.sub continuousOn_id (s := Set.Icc 0 ζ))
      fun ξ hξ ↦ ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hζ.2]⟩
  have hJ_slice := (continuousOn_slice_right_wp hJ_cont ha).mono hsubζ
  have hir : IntervalIntegrable (fun ξ ↦ r a (ζ - ξ) * J a ξ) volume 0 ζ :=
    ((hr_slice.mul hJ_slice).mono hsub_uIcc).intervalIntegrable
  have hid : IntervalIntegrable (fun ξ ↦ d a (ζ - ξ) * J a ξ) volume 0 ζ :=
    ((hd_slice.mul hJ_slice).mono hsub_uIcc).intervalIntegrable
  have hadd : (fun ξ ↦ (r a (ζ - ξ) + d a (ζ - ξ)) * J a ξ) =
      (fun ξ ↦ r a (ζ - ξ) * J a ξ + d a (ζ - ξ) * J a ξ) := by ext ξ; ring
  simp only [infectedKernelOp_apply]
  rw [hadd, intervalIntegral.integral_add hir hid]
  ring

end WellPosednessHelpers

/-! ### Existence and Uniqueness of Positive Solution -/

section ExistenceAndUniqueness

/-- Unique fixed point of `fixedPointMap` in `EpidemicDomain hA hT δ S₀ I₀`. -/
theorem existsUnique_fixedPoint_fixedPointMap {A_max T : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    {K_m K_P : ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x) :
    ∃! I_u : EpidemicDomain hA hT δ S₀ I₀,
      fixedPointMap hA hT δ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
        hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
        (fun _ ↦ hm.continuousOn)
        ((LipschitzWith.of_dist_le_mul (K := ⟨K_P, hKP⟩) fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq]
          exact hP_lip x y).continuous) hP_nonneg I_u = I_u := by
  have hP_cont := continuous_of_abs_sub_le_wp hKP hP_lip
  obtain ⟨δ', _, r_contr, hr_contr⟩ := exists_delta_isBanachContraction_fixedPointMap
    hA hT hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀ hm hKP hP_lip hP_nonneg
  have : Nonempty (EpidemicDomain hA hT δ' S₀ I₀) :=
    (nonempty_epidemicDomain_of_nonneg hA hT δ' hS₀_nonneg hI₀_nonneg).to_subtype
  obtain ⟨u', hu'_fp, hu'_uniq⟩ := banach_contraction_fixedPoint hr_contr
  let castDom : ∀ {δ₁ δ₂ : ℝ}, EpidemicDomain hA hT δ₁ S₀ I₀ → EpidemicDomain hA hT δ₂ S₀ I₀ :=
    fun Φ ↦ ⟨⟨Φ.1.toContinuousMap⟩, fun a ha t ht ↦ Φ.2 a ha t ht⟩
  have hcast_fp : ∀ {δ₁ δ₂ : ℝ} (Φ : EpidemicDomain hA hT δ₁ S₀ I₀),
      fixedPointMap hA hT δ₁ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
        hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
        (fun _ ↦ hm.continuousOn) hP_cont hP_nonneg Φ = Φ →
      fixedPointMap hA hT δ₂ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
        hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
        (fun _ ↦ hm.continuousOn) hP_cont hP_nonneg (castDom Φ) = castDom Φ := by
    intro δ₁ δ₂ Φ hΦ
    ext ⟨⟨a, t⟩, ha, ht⟩
    have h1 : (fixedPointMap hA hT δ₂ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
        hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
        (fun _ ↦ hm.continuousOn) hP_cont hP_nonneg (castDom Φ)).1.eval hA hT a t =
        (fixedPointMap hA hT δ₁ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
          hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
          (fun _ ↦ hm.continuousOn) hP_cont hP_nonneg Φ).1.eval hA hT a t := by
      rw [fixedPointMap_eval (Φ := castDom Φ) (ha := ha) (ht := ht),
        fixedPointMap_eval (Φ := Φ) (ha := ha) (ht := ht)]
      rfl
    rw [hΦ] at h1
    simpa [castDom, ha, ht] using h1
  refine ⟨castDom u', hcast_fp u' hu'_fp, fun y hy ↦ ?_⟩
  have hy' : castDom y = u' := hu'_uniq (castDom y) (hcast_fp y hy)
  ext ⟨⟨a, t⟩, ha, ht⟩
  have := congrArg (fun z : EpidemicDomain hA hT δ' S₀ I₀ ↦ z.1 ⟨(a, t), ⟨ha, ht⟩⟩) hy'
  simpa [castDom] using this

/-- Equivalence between classical solutions of the age-distributed epidemic system (with zero
initial recovered and dead compartments) and fixed points of `fixedPointMap` on
`[0, A_max] × [0, T]`. -/
theorem isAgeEpidemicSolution_iff_fixedPoint {A_max T : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    {K_m K_P : ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (S I R D ρ : ℝ → ℝ → ℝ) :
    IsAgeEpidemicSolution A_max T α V S₀ I₀ (fun _ ↦ 0) (fun _ ↦ 0) ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn R.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn D.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn ρ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ∃ Φ : EpidemicDomain hA hT δ S₀ I₀,
        fixedPointMap hA hT δ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
          hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
          (fun _ ↦ hm.continuousOn)
          ((LipschitzWith.of_dist_le_mul (K := ⟨K_P, hKP⟩) fun x y ↦ by
            rw [Real.dist_eq, Real.dist_eq]
            exact hP_lip x y).continuous) hP_nonneg Φ = Φ ∧
        ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
          S a t = susceptibleApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a t ∧
          I a t = Φ.1.eval hA hT a t ∧
          R a t = (∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
            r a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a ξ) ∧
          D a t = (∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
            d a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a ξ) ∧
          ρ a t = rhoApprox ρ₀ m P (Φ.1.eval hA hT) a t := by
  have hP_cont := continuous_of_abs_sub_le_wp hKP hP_lip
  let F := fixedPointMap hA hT δ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
    hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
    (fun _ ↦ hm.continuousOn) hP_cont hP_nonneg
  constructor
  · intro hsol
    have hbounds := hsol.bounds_of_zero_recovered_dead hA hT hα_cont hα_nonneg hV_cont
      hV_nonneg hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_nonneg hI₀_nonneg hρ₀
      (hP_cont.comp_continuousOn (hm.continuousOn hsol.continuousOn_I))
      (fun _ _ _ _ ↦ hP_nonneg _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    let Φ : EpidemicDomain hA hT δ S₀ I₀ :=
      ⟨WeightedContinuousMap.ofContinuousOn δ hsol.continuousOn_I,
        fun a ha t ht ↦ by
          rw [WeightedContinuousMap.ofContinuousOn_eval hA hT δ _ ha ht]
          exact (hbounds a ha t ht).2.1⟩
    have hΦ_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, Φ.1.eval hA hT a t = I a t :=
      fun a ha t ht ↦
        WeightedContinuousMap.ofContinuousOn_eval hA hT δ hsol.continuousOn_I ha ht
    have hm_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        m (Φ.1.eval hA hT) a t = m I a t := fun a ha t ht ↦
      hm.congr (Φ.1.continuousOn_eval hA hT) hsol.continuousOn_I ha ht
        fun y hy ξ hξ ↦ hΦ_eq y hy ξ ⟨hξ.1, hξ.2.trans ht.2⟩
    have hρ_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        ρ a t = rhoApprox ρ₀ m P (Φ.1.eval hA hT) a t := by
      intro a ha t ht
      have h1 := one_sub_rho_eq_of_hasDerivWithinAt
        (continuousOn_slice_right_wp hsol.continuousOn_ρ ha)
        (continuousOn_slice_right_wp
          (show ContinuousOn (Function.uncurry fun x y ↦ P (m I x y))
              (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) from
            hP_cont.comp_continuousOn (hm.continuousOn hsol.continuousOn_I)) ha)
        (fun τ hτ ↦ hsol.hasDeriv_ρ ha hτ) t ht
      rw [hsol.ρ_init ha] at h1
      have hint : (∫ ζ in (0 : ℝ)..t, P (m I a ζ)) =
          ∫ ζ in (0 : ℝ)..t, P (m (Φ.1.eval hA hT) a ζ) := by
        refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hζ
        rw [hm_eq a ha ζ ⟨hζ.1, hζ.2.trans ht.2⟩]
      rw [rhoApprox_apply, ← hint]
      linarith
    have hS_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        S a t = susceptibleApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a t := by
      intro a ha t ht
      have hVI : ContinuousOn (Function.uncurry fun y τ ↦ V y * I y τ)
          (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
        (hV_cont.comp continuousOn_fst (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 T)
          fun _ hp ↦ hp.1).mul hsol.continuousOn_I
      have hh_cont : ContinuousOn
          (fun τ ↦ α a * (1 - ρ a τ) * ∫ y in (0 : ℝ)..A_max, V y * I y τ) (Set.Icc 0 T) :=
        (continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_slice_right_wp hsol.continuousOn_ρ ha))).mul
          (continuousOn_integral_left_of_nonneg hA hVI)
      have hs_deriv : ∀ τ ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun x ↦ S a x)
            (-(α a * (1 - ρ a τ) * ∫ y in (0 : ℝ)..A_max, V y * I y τ) * S a τ)
            (Set.Icc 0 T) τ := by
        intro τ hτ
        convert hsol.hasDeriv_S ha hτ using 1
        rw [newlyInfected_apply]
        ring
      have h1 := susceptible_eq_of_hasDerivWithinAt
        (continuousOn_slice_right_wp hsol.continuousOn_S ha) hh_cont hs_deriv t ht
      rw [hsol.S_init ha] at h1
      have hint : (∫ ζ in (0 : ℝ)..t, α a * (1 - ρ a ζ) * ∫ y in (0 : ℝ)..A_max, V y * I y ζ) =
          α a * ∫ ζ in (0 : ℝ)..t, (1 - rhoApprox ρ₀ m P (Φ.1.eval hA hT) a ζ) *
            ∫ y in (0 : ℝ)..A_max, V y * Φ.1.eval hA hT y ζ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hζ
        have hζT : ζ ∈ Set.Icc 0 T := ⟨hζ.1, hζ.2.trans ht.2⟩
        rw [hρ_eq a ha ζ hζT, mul_assoc]
        congr 2
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hA] at hy
        rw [hΦ_eq y hy ζ hζT]
      rw [susceptibleApprox_apply, neg_mul, ← hint]
      exact h1
    have hJ_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T,
        newlyInfected α V A_max S I ρ a ζ =
          newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a ζ := by
      intro a ha ζ hζ
      rw [newlyInfected_apply, newlyInfectedApprox_apply, hS_eq a ha ζ hζ, hρ_eq a ha ζ hζ]
      congr 1
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hA] at hy
      rw [hΦ_eq y hy ζ hζ]
    have hJ_cont := hsol.continuousOn_newlyInfected hα_cont hV_cont
    have hJ_approx_cont := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont
      hρ₀_cont (Φ.1.continuousOn_eval hA hT)
      (hm.continuousOn (Φ.1.continuousOn_eval hA hT)) hP_cont
    have hconv_r_all := continuousOn_volterraConv
      (k := r) (f := newlyInfected α V A_max S I ρ) hr_cont hJ_cont
    have hconv_d_all := continuousOn_volterraConv
      (k := d) (f := newlyInfected α V A_max S I ρ) hd_cont hJ_cont
    have hR_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        R a t = ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
          r a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a ξ := by
      intro a ha t ht
      have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc_wp
        (continuousOn_slice_right_wp hsol.continuousOn_R ha)
        (continuousOn_slice_right_wp hconv_r_all ha)
        (fun τ hτ ↦ hsol.hasDeriv_R ha hτ) ht
      rw [hsol.R_init ha, sub_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hζ
      exact volterra_integral_congr_right hζ.1 fun ξ hξ ↦
        hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans (hζ.2.trans ht.2)⟩
    have hD_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        D a t = ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
          d a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a ξ := by
      intro a ha t ht
      have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc_wp
        (continuousOn_slice_right_wp hsol.continuousOn_D ha)
        (continuousOn_slice_right_wp hconv_d_all ha)
        (fun τ hτ ↦ hsol.hasDeriv_D ha hτ) ht
      rw [hsol.D_init ha, sub_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hζ
      exact volterra_integral_congr_right hζ.1 fun ξ hξ ↦
        hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans (hζ.2.trans ht.2)⟩
    have hfp : F Φ = Φ := by
      refine Subtype.ext (WeightedContinuousMap.ext_eval hA hT fun a ha t ht ↦ ?_)
      dsimp only [F]
      rw [fixedPointMap_eval (Φ := Φ) (ha := ha) (ht := ht), hΦ_eq a ha t ht]
      have hconv_r := continuousOn_slice_right_wp hconv_r_all ha
      have hconv_d := continuousOn_slice_right_wp hconv_d_all ha
      have hJ_slice := continuousOn_slice_right_wp hJ_cont ha
      have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc_wp
        (continuousOn_slice_right_wp hsol.continuousOn_I ha)
        ((hJ_slice.sub hconv_r).sub hconv_d) (fun τ hτ ↦ hsol.hasDeriv_I ha hτ) ht
      rw [hsol.I_init ha] at h1
      dsimp only [Pi.sub_apply] at h1
      have hint_eq : (∫ ζ in (0 : ℝ)..t,
          infectedKernelOp α V S₀ ρ₀ A_max r d m P (Φ.1.eval hA hT) a ζ) =
          ∫ ζ in (0 : ℝ)..t,
            (newlyInfected α V A_max S I ρ a ζ -
              (∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ) -
              (∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ)) := by
        refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hζ
        have hζT : ζ ∈ Set.Icc 0 T := ⟨hζ.1, hζ.2.trans ht.2⟩
        rw [infectedKernelOp_eq_sub_integrals hr_cont hd_cont hJ_approx_cont ha hζT,
          hJ_eq a ha ζ hζT,
          volterra_integral_congr_right hζ.1 (fun ξ hξ ↦
            (hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans hζT.2⟩).symm),
          volterra_integral_congr_right hζ.1 (fun ξ hξ ↦
            (hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans hζT.2⟩).symm)]
      rw [fixedPointMapFun_apply, hint_eq, h1]
      ring
    exact ⟨hsol.continuousOn_S, hsol.continuousOn_I, hsol.continuousOn_R, hsol.continuousOn_D,
      hsol.continuousOn_ρ, Φ, hfp, fun a ha t ht ↦
        ⟨hS_eq a ha t ht, (hΦ_eq a ha t ht).symm, hR_eq a ha t ht, hD_eq a ha t ht,
          hρ_eq a ha t ht⟩⟩
  · rintro ⟨hS_cont, hI_cont, hR_cont, hD_cont, hρ_cont, Φ, hfp, hcomp⟩
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hmΦ := hm.continuousOn (Φ.1.continuousOn_eval hA hT)
    have hJ_cont := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
      (Φ.1.continuousOn_eval hA hT) hmΦ hP_cont
    have hJ_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T,
        newlyInfected α V A_max S I ρ a ζ =
          newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ.1.eval hA hT) a ζ := by
      intro a ha ζ hζ
      rcases hcomp a ha ζ hζ with ⟨hS, _, _, _, hρ⟩
      rw [newlyInfected_apply, newlyInfectedApprox_apply, hS, hρ]
      congr 1
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hA] at hy
      rw [(hcomp y hy ζ hζ).2.1]
    have hm_eq : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        m I a t = m (Φ.1.eval hA hT) a t := fun a ha t ht ↦
      hm.congr hI_cont (Φ.1.continuousOn_eval hA hT) ha ht
        fun y hy ξ hξ ↦ (hcomp y hy ξ ⟨hξ.1, hξ.2.trans ht.2⟩).2.1
    have hF_fp : F Φ = Φ := hfp
    rw [isAgeEpidemicSolution_iff]
    refine ⟨hS_cont, hI_cont, hR_cont, hD_cont, hρ_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; simpa using (hcomp a ha 0 h0T).1
    · intro a ha
      have h1 : (F Φ).1.eval hA hT a 0 = Φ.1.eval hA hT a 0 := by rw [hF_fp]
      dsimp only [F] at h1
      rw [fixedPointMap_eval (Φ := Φ) (ha := ha) (ht := h0T), fixedPointMapFun_zero] at h1
      rw [(hcomp a ha 0 h0T).2.1, ← h1]
    · intro a ha; simpa using (hcomp a ha 0 h0T).2.2.1
    · intro a ha; simpa using (hcomp a ha 0 h0T).2.2.2.1
    · intro a ha; simpa using (hcomp a ha 0 h0T).2.2.2.2
    · intro a ha t ht
      have hderiv := hasDerivWithinAt_susceptibleApprox (α := α) (S₀ := S₀) hA hT hV_cont
        hρ₀_cont (Φ.1.continuousOn_eval hA hT) hmΦ hP_cont ha ht
      rw [← hJ_eq a ha t ht] at hderiv
      exact hderiv.congr (fun τ hτ ↦ (hcomp a ha τ hτ).1) (hcomp a ha t ht).1
    · intro a ha t ht
      have hderiv := hasDerivWithinAt_fixedPointMapFun (I₀ := I₀) hA hT hα_cont hV_cont
        hr_cont hd_cont hS₀_cont hρ₀_cont (Φ.1.continuousOn_eval hA hT) hmΦ hP_cont ha ht
      have hcongr_fun : ∀ τ ∈ Set.Icc 0 T,
          I a τ = fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ.1.eval hA hT) a τ := by
        intro τ hτ
        have hfp_eval : (F Φ).1.eval hA hT a τ = Φ.1.eval hA hT a τ := by rw [hF_fp]
        dsimp only [F] at hfp_eval
        rw [(hcomp a ha τ hτ).2.1, ← hfp_eval,
          fixedPointMap_eval (Φ := Φ) (ha := ha) (ht := hτ)]
      have hderiv' := hderiv.congr hcongr_fun (hcongr_fun t ht)
      rw [infectedKernelOp_eq_sub_integrals hr_cont hd_cont hJ_cont ha ht, ← hJ_eq a ha t ht,
        volterra_integral_congr_right ht.1 (fun ξ hξ ↦
          (hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans ht.2⟩).symm),
        volterra_integral_congr_right ht.1 (fun ξ hξ ↦
          (hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans ht.2⟩).symm)] at hderiv'
      exact hderiv'
    · intro a ha t ht
      have hderiv := hasDerivWithinAt_volterra_integral hT hr_cont hJ_cont ha ht
      rw [volterra_integral_congr_right ht.1 (fun ξ hξ ↦
        (hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans ht.2⟩).symm)] at hderiv
      exact hderiv.congr (fun τ hτ ↦ (hcomp a ha τ hτ).2.2.1) (hcomp a ha t ht).2.2.1
    · intro a ha t ht
      have hderiv := hasDerivWithinAt_volterra_integral hT hd_cont hJ_cont ha ht
      rw [volterra_integral_congr_right ht.1 (fun ξ hξ ↦
        (hJ_eq a ha ξ ⟨hξ.1, hξ.2.trans ht.2⟩).symm)] at hderiv
      exact hderiv.congr (fun τ hτ ↦ (hcomp a ha τ hτ).2.2.2.1) (hcomp a ha t ht).2.2.2.1
    · intro a ha t ht
      have hderiv := hasDerivWithinAt_rhoApprox (ρ₀ := ρ₀) hT hmΦ hP_cont ha ht
      rw [← hm_eq a ha t ht, ← (hcomp a ha t ht).2.2.2.2] at hderiv
      exact hderiv.congr (fun τ hτ ↦ (hcomp a ha τ hτ).2.2.2.2) (hcomp a ha t ht).2.2.2.2

/-- Existence and uniqueness on `[0, A_max] × [0, T]` of a positive classical solution to the
age-distributed immuno-epidemiological model with information-based vaccination decision. -/
theorem exists_and_uniqueOn_ageEpidemicSolution {A_max T : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    {K_m K_P : ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x) :
    ∃ S I R D ρ : ℝ → ℝ → ℝ,
      IsAgeEpidemicSolution A_max T α V S₀ I₀ (fun _ ↦ 0) (fun _ ↦ 0) ρ₀ r d m P S I R D ρ ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        (0 ≤ S a t ∧ S a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ I a t ∧ I a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ R a t ∧ R a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ D a t ∧ D a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ ρ a t ∧ ρ a t ≤ 1)) ∧
      (∀ S' I' R' D' ρ' : ℝ → ℝ → ℝ,
        IsAgeEpidemicSolution A_max T α V S₀ I₀ (fun _ ↦ 0) (fun _ ↦ 0) ρ₀ r d m P
          S' I' R' D' ρ' →
        ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
          S' a t = S a t ∧ I' a t = I a t ∧ R' a t = R a t ∧
          D' a t = D a t ∧ ρ' a t = ρ a t) := by
  have hP_cont := continuous_of_abs_sub_le_wp hKP hP_lip
  obtain ⟨Iu, hIu_fp, hIu_uniq⟩ := existsUnique_fixedPoint_fixedPointMap
    hA hT (0 : ℝ) hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg hd_cont hd_nonneg
    hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀ hm hKP hP_lip hP_nonneg
  let I : ℝ → ℝ → ℝ := Iu.1.eval hA hT
  let S : ℝ → ℝ → ℝ := susceptibleApprox α V S₀ ρ₀ A_max m P I
  let ρ : ℝ → ℝ → ℝ := rhoApprox ρ₀ m P I
  let R : ℝ → ℝ → ℝ := fun a t ↦ ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
    r a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P I a ξ
  let D : ℝ → ℝ → ℝ := fun a t ↦ ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
    d a (ζ - ξ) * newlyInfectedApprox α V S₀ ρ₀ A_max m P I a ξ
  have hI_cont : ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    Iu.1.continuousOn_eval hA hT
  have hmI := hm.continuousOn hI_cont
  have hS_cont := continuousOn_susceptibleApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    hI_cont hmI hP_cont
  have hρ_cont := continuousOn_rhoApprox hρ₀_cont hmI hP_cont
  have hJ_cont := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    hI_cont hmI hP_cont
  have hR_cont : ContinuousOn R.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_integral_right
      (continuousOn_volterraConv (k := r)
        (f := newlyInfectedApprox α V S₀ ρ₀ A_max m P I) hr_cont hJ_cont)
  have hD_cont : ContinuousOn D.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_integral_right
      (continuousOn_volterraConv (k := d)
        (f := newlyInfectedApprox α V S₀ ρ₀ A_max m P I) hd_cont hJ_cont)
  have hiff := isAgeEpidemicSolution_iff_fixedPoint hA hT (0 : ℝ) hα_cont hα_nonneg hV_cont
    hV_nonneg hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg
    hρ₀_cont hρ₀ hm hKP hP_lip hP_nonneg
  have hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ (fun _ ↦ 0) (fun _ ↦ 0) ρ₀
      r d m P S I R D ρ :=
    (hiff S I R D ρ).mpr ⟨hS_cont, hI_cont, hR_cont, hD_cont, hρ_cont,
      Iu, hIu_fp, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have hbounds := hsol.bounds_of_zero_recovered_dead hA hT hα_cont hα_nonneg hV_cont
    hV_nonneg hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_nonneg hI₀_nonneg hρ₀
    (hP_cont.comp_continuousOn hmI) (fun _ _ _ _ ↦ hP_nonneg _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨S, I, R, D, ρ, hsol, hbounds, fun S' I' R' D' ρ' hsol' a ha t ht ↦ ?_⟩
  rcases (hiff S' I' R' D' ρ').mp hsol' with ⟨_, _, _, _, _, Φ', hΦ'_fp, hcomp'⟩
  obtain rfl : Φ' = Iu := hIu_uniq Φ' hΦ'_fp
  exact hcomp' a ha t ht

/-- Specialization of `exists_and_uniqueOn_ageEpidemicSolution` to pointwise information
indices `m(I)(a, t) = m₀(I(a, t))`. -/
theorem exists_and_uniqueOn_ageEpidemicSolution_pointwise {A_max T : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m₀ P : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    {K_m K_P : ℝ}
    (hKm : 0 ≤ K_m) (hm₀ : ∀ x y : ℝ, |m₀ x - m₀ y| ≤ K_m * |x - y|)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x) :
    ∃ S I R D ρ : ℝ → ℝ → ℝ,
      IsAgeEpidemicSolution A_max T α V S₀ I₀ (fun _ ↦ 0) (fun _ ↦ 0) ρ₀
        r d (fun Φ a t ↦ m₀ (Φ a t)) P S I R D ρ ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        (0 ≤ S a t ∧ S a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ I a t ∧ I a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ R a t ∧ R a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ D a t ∧ D a t ≤ S₀ a + I₀ a) ∧
        (0 ≤ ρ a t ∧ ρ a t ≤ 1)) ∧
      (∀ S' I' R' D' ρ' : ℝ → ℝ → ℝ,
        IsAgeEpidemicSolution A_max T α V S₀ I₀ (fun _ ↦ 0) (fun _ ↦ 0) ρ₀
          r d (fun Φ a t ↦ m₀ (Φ a t)) P S' I' R' D' ρ' →
        ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
          S' a t = S a t ∧ I' a t = I a t ∧ R' a t = R a t ∧
          D' a t = D a t ∧ ρ' a t = ρ a t) :=
  exists_and_uniqueOn_ageEpidemicSolution hA hT hα_cont hα_nonneg hV_cont hV_nonneg
    hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg
    hρ₀_cont hρ₀ (isCausalLipschitzInfo_pointwise A_max T hKm hm₀) hKP hP_lip hP_nonneg

end ExistenceAndUniqueness

end Papers.arxiv_2404_00365
