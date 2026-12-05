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
public import Papers.arxiv_2404_00365.FixedPointOperator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Age-Distributed Immuno-Epidemiological Model: Bielecki Contraction Estimate

This module formalizes the Bielecki-weighted contraction estimate (Section 3.3, contraction
lemma) for the fixed-point operator `fixedPointMap` on `EpidemicDomain` of Ghosh, Banerjee,
and Volpert, *"An age-distributed immuno-epidemiological model with information-based vaccination
decision"* (`arXiv:2404.00365v1`).

## Main declarations

* Contraction lemma for sufficiently large exponential weight `δ > 0`:
  `exists_delta_isBanachContraction_fixedPointMap`.

## Source correspondence

* Section 3.3 (contraction lemma preceding `\label{existence_uniqueness}`):
  `exists_delta_isBanachContraction_fixedPointMap`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2404_00365

/-! ### Private Integral and Lipschitz Helpers -/

section ContractionHelpers

private lemma continuous_of_abs_sub_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact hf x y).continuous

private lemma continuousOn_slice_right_contr {A_max T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) :
    ContinuousOn (fun τ ↦ F a τ) (Set.Icc 0 T) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _τ hτ ↦ ⟨ha, hτ⟩

private lemma intervalIntegrable_on_sub_Icc_contr {T b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable f volume 0 b :=
  (hf.mono (Set.uIcc_subset_Icc ⟨le_rfl, hb.1.trans hb.2⟩ hb)).intervalIntegrable

private lemma integral_exp_mul_le {δ t : ℝ} (hδ : 0 < δ) :
    (∫ ξ in (0 : ℝ)..t, Real.exp (δ * ξ)) ≤ Real.exp (δ * t) / δ := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y ↦ Real.exp (δ * y) / δ) (Real.exp (δ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ Real.exp (δ * y)) (Real.exp (δ * x) * δ) x := by
      simpa using ((hasDerivAt_id x).const_mul δ).exp
    simpa [hδ.ne'] using h1.div_const δ
  have hint : IntervalIntegrable (fun y ↦ Real.exp (δ * y)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero,
    ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hδ.le

private lemma integral_abs_sub_le_exp_mul {T δ C ζ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hζ : ζ ∈ Set.Icc 0 T)
    (hbound : ∀ ξ ∈ Set.Icc 0 T, |f ξ - g ξ| ≤ C * Real.exp (δ * ξ)) :
    |(∫ ξ in (0 : ℝ)..ζ, f ξ) - (∫ ξ in (0 : ℝ)..ζ, g ξ)| ≤
      C * (Real.exp (δ * ζ) / δ) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_on_sub_Icc_contr hf hζ)
    (intervalIntegrable_on_sub_Icc_contr hg hζ)]
  have hi1 := intervalIntegrable_on_sub_Icc_contr (hf.sub hg).abs hζ
  have hi2 : IntervalIntegrable (fun ξ ↦ C * Real.exp (δ * ξ)) volume 0 ζ :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 ζ
  calc
    |∫ ξ in (0 : ℝ)..ζ, (f ξ - g ξ)|
        ≤ ∫ ξ in (0 : ℝ)..ζ, |f ξ - g ξ| := intervalIntegral.abs_integral_le_integral_abs hζ.1
    _ ≤ ∫ ξ in (0 : ℝ)..ζ, C * Real.exp (δ * ξ) :=
          intervalIntegral.integral_mono_on hζ.1 hi1 hi2 fun ξ hξ ↦
            hbound ξ ⟨hξ.1, hξ.2.trans hζ.2⟩
    _ = C * ∫ ξ in (0 : ℝ)..ζ, Real.exp (δ * ξ) := intervalIntegral.integral_const_mul _ _
    _ ≤ C * (Real.exp (δ * ζ) / δ) := mul_le_mul_of_nonneg_left (integral_exp_mul_le hδ) hC

private lemma integral_recovery_add_death_le_one {r d : ℝ → ℝ → ℝ} {A_max T : ℝ}
    (hcond : SubunitaryRecoveryDeath r d A_max T) {a : ℝ} (ha : a ∈ Set.Icc 0 A_max)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 T) :
    ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) ≤ 1 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ r a s + d a s) ζ, sub_self, sub_zero]
  rcases hζ.1.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · exact (subunitaryRecoveryDeath_shifted_iff r d A_max T).mp hcond a ha ζ ⟨hpos, hζ.2⟩

end ContractionHelpers

/-! ### Bielecki Weighted Contraction Estimate -/

section ContractionEstimate

private lemma abs_rhoApprox_sub_le {A_max T K_m K_P δ : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T) (hδ : 0 < δ)
    {ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (Φ₁ Φ₂ : WeightedContinuousMap A_max T δ)
    {a ζ : ℝ} (ha : a ∈ Set.Icc 0 A_max) (hζ : ζ ∈ Set.Icc 0 T) :
    |rhoApprox ρ₀ m P (Φ₁.eval hA hT) a ζ - rhoApprox ρ₀ m P (Φ₂.eval hA hT) a ζ| ≤
      (K_P * K_m / δ) * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
  have hP_cont := continuous_of_abs_sub_le hKP hP_lip
  have hsub_eq : rhoApprox ρ₀ m P (Φ₁.eval hA hT) a ζ -
      rhoApprox ρ₀ m P (Φ₂.eval hA hT) a ζ =
      (1 - ρ₀ a) * (Real.exp (-∫ ξ in (0 : ℝ)..ζ, P (m (Φ₂.eval hA hT) a ξ)) -
        Real.exp (-∫ ξ in (0 : ℝ)..ζ, P (m (Φ₁.eval hA hT) a ξ))) := by
    simp only [rhoApprox_apply]
    ring
  rw [hsub_eq, abs_mul]
  have h1sub : |1 - ρ₀ a| ≤ 1 := abs_le.mpr ⟨by linarith [(hρ₀ a ha).2], by linarith [(hρ₀ a ha).1]⟩
  have hp2 : 0 ≤ ∫ ξ in (0 : ℝ)..ζ, P (m (Φ₂.eval hA hT) a ξ) :=
    intervalIntegral.integral_nonneg hζ.1 fun ξ _ ↦ hP_nonneg _
  have hp1 : 0 ≤ ∫ ξ in (0 : ℝ)..ζ, P (m (Φ₁.eval hA hT) a ξ) :=
    intervalIntegral.integral_nonneg hζ.1 fun ξ _ ↦ hP_nonneg _
  have hPm1 : ContinuousOn (fun ξ ↦ P (m (Φ₁.eval hA hT) a ξ)) (Set.Icc 0 T) :=
    continuousOn_slice_right_contr
      (show ContinuousOn (Function.uncurry fun x y ↦ P (m (Φ₁.eval hA hT) x y))
          (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) from
        hP_cont.comp_continuousOn (hm.continuousOn (Φ₁.continuousOn_eval hA hT))) ha
  have hPm2 : ContinuousOn (fun ξ ↦ P (m (Φ₂.eval hA hT) a ξ)) (Set.Icc 0 T) :=
    continuousOn_slice_right_contr
      (show ContinuousOn (Function.uncurry fun x y ↦ P (m (Φ₂.eval hA hT) x y))
          (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) from
        hP_cont.comp_continuousOn (hm.continuousOn (Φ₂.continuousOn_eval hA hT))) ha
  have hc0 : 0 ≤ K_P * K_m * dist Φ₁ Φ₂ := mul_nonneg (mul_nonneg hKP hm.nonneg) dist_nonneg
  have hint := integral_abs_sub_le_exp_mul hδ hc0 hPm2 hPm1 hζ fun ξ hξ ↦ by
    calc
      |P (m (Φ₂.eval hA hT) a ξ) - P (m (Φ₁.eval hA hT) a ξ)|
          ≤ K_P * |m (Φ₂.eval hA hT) a ξ - m (Φ₁.eval hA hT) a ξ| := hP_lip _ _
      _ = K_P * |m (Φ₁.eval hA hT) a ξ - m (Φ₂.eval hA hT) a ξ| := by rw [abs_sub_comm]
      _ ≤ K_P * (K_m * Real.exp (δ * ξ) * dist Φ₁ Φ₂) :=
            mul_le_mul_of_nonneg_left
              (hm.abs_sub_le_exp_mul_dist hA hT hδ.le Φ₁ Φ₂ ha hξ) hKP
      _ = (K_P * K_m * dist Φ₁ Φ₂) * Real.exp (δ * ξ) := by ring
  have hle := (mul_le_mul h1sub ((abs_exp_neg_sub_exp_neg_le hp2 hp1).trans hint)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact hle.trans_eq (by ring)

private lemma integral_V_mul_le {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {V S₀ I₀ : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (Φ : EpidemicDomain hA hT δ S₀ I₀) {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 T) :
    (∫ y in (0 : ℝ)..A_max, V y * Φ.1.eval hA hT y ζ) ≤
      ∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y) := by
  have hsubA : Set.uIcc 0 A_max ⊆ Set.Icc 0 A_max := Set.uIcc_subset_Icc ⟨le_rfl, hA⟩ ⟨hA, le_rfl⟩
  have hΦ_slice : ContinuousOn (fun y ↦ Φ.1.eval hA hT y ζ) (Set.Icc 0 A_max) :=
    (Φ.1.continuousOn_eval hA hT).comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, hζ⟩
  have hi1 : IntervalIntegrable (fun y ↦ V y * Φ.1.eval hA hT y ζ) volume 0 A_max :=
    ((hV_cont.mul hΦ_slice).mono hsubA).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y ↦ V y * (S₀ y + I₀ y)) volume 0 A_max :=
    ((hV_cont.mul (hS₀_cont.add hI₀_cont)).mono hsubA).intervalIntegrable
  exact intervalIntegral.integral_mono_on hA hi1 hi2
    fun y hy ↦ mul_le_mul_of_nonneg_left (Φ.2 y hy ζ hζ).2 (hV_nonneg y hy)

private lemma abs_effectiveInfectionApprox_sub_le {A_max T K_m K_P δ : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T) (hδ : 0 < δ)
    {V S₀ I₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (Φ₁ Φ₂ : EpidemicDomain hA hT δ S₀ I₀)
    {a ζ : ℝ} (ha : a ∈ Set.Icc 0 A_max) (hζ : ζ ∈ Set.Icc 0 T) :
    |effectiveInfectionApprox ρ₀ m P V A_max (Φ₁.1.eval hA hT) a ζ -
      effectiveInfectionApprox ρ₀ m P V A_max (Φ₂.1.eval hA hT) a ζ| ≤
      ((∫ y in (0 : ℝ)..A_max, V y) +
        (∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y)) * (K_P * K_m / δ)) *
        Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
  have hsubA : Set.uIcc 0 A_max ⊆ Set.Icc 0 A_max := Set.uIcc_subset_Icc ⟨le_rfl, hA⟩ ⟨hA, le_rfl⟩
  have hΦ1_slice : ContinuousOn (fun y ↦ Φ₁.1.eval hA hT y ζ) (Set.Icc 0 A_max) :=
    (Φ₁.1.continuousOn_eval hA hT).comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, hζ⟩
  have hΦ2_slice : ContinuousOn (fun y ↦ Φ₂.1.eval hA hT y ζ) (Set.Icc 0 A_max) :=
    (Φ₂.1.continuousOn_eval hA hT).comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, hζ⟩
  have hi1 : IntervalIntegrable (fun y ↦ V y * Φ₁.1.eval hA hT y ζ) volume 0 A_max :=
    ((hV_cont.mul hΦ1_slice).mono hsubA).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y ↦ V y * Φ₂.1.eval hA hT y ζ) volume 0 A_max :=
    ((hV_cont.mul hΦ2_slice).mono hsubA).intervalIntegrable
  have hdecomp : effectiveInfectionApprox ρ₀ m P V A_max (Φ₁.1.eval hA hT) a ζ -
      effectiveInfectionApprox ρ₀ m P V A_max (Φ₂.1.eval hA hT) a ζ =
      (1 - rhoApprox ρ₀ m P (Φ₁.1.eval hA hT) a ζ) *
        (∫ y in (0 : ℝ)..A_max, V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ)) +
      (∫ y in (0 : ℝ)..A_max, V y * Φ₂.1.eval hA hT y ζ) *
        (rhoApprox ρ₀ m P (Φ₂.1.eval hA hT) a ζ - rhoApprox ρ₀ m P (Φ₁.1.eval hA hT) a ζ) := by
    simp only [effectiveInfectionApprox_apply]
    have hmul_sub : (fun y ↦ V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ)) =
        (fun y ↦ V y * Φ₁.1.eval hA hT y ζ - V y * Φ₂.1.eval hA hT y ζ) := by
      ext y
      ring
    rw [hmul_sub, intervalIntegral.integral_sub hi1 hi2]
    ring
  have h1sub_abs : |1 - rhoApprox ρ₀ m P (Φ₁.1.eval hA hT) a ζ| ≤ 1 := by
    have hρ := rhoApprox_bounds (m := m) (Φ := Φ₁.1.eval hA hT) hρ₀ hP_nonneg ha hζ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_diff : |∫ y in (0 : ℝ)..A_max, V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ)| ≤
      (∫ y in (0 : ℝ)..A_max, V y) * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
    have hi_abs : IntervalIntegrable
        (fun y ↦ |V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ)|) volume 0 A_max :=
      (((hV_cont.mul (hΦ1_slice.sub hΦ2_slice)).abs).mono hsubA).intervalIntegrable
    have hi_rhs : IntervalIntegrable
        (fun y ↦ V y * (Real.exp (δ * ζ) * dist Φ₁ Φ₂)) volume 0 A_max :=
      ((hV_cont.mul continuousOn_const).mono hsubA).intervalIntegrable
    calc
      |∫ y in (0 : ℝ)..A_max, V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ)|
          ≤ ∫ y in (0 : ℝ)..A_max, |V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ)| :=
            intervalIntegral.abs_integral_le_integral_abs hA
      _ ≤ ∫ y in (0 : ℝ)..A_max, V y * (Real.exp (δ * ζ) * dist Φ₁ Φ₂) := by
            refine intervalIntegral.integral_mono_on hA hi_abs hi_rhs fun y hy ↦ ?_
            rw [abs_mul, abs_of_nonneg (hV_nonneg y hy)]
            exact mul_le_mul_of_nonneg_left
              (abs_sub_eval_le_exp_mul_dist hA hT Φ₁.1 Φ₂.1 hy hζ) (hV_nonneg y hy)
      _ = (∫ y in (0 : ℝ)..A_max, V y) * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
            rw [intervalIntegral.integral_mul_const]
            ring
  have hVΦ2_0 : 0 ≤ ∫ y in (0 : ℝ)..A_max, V y * Φ₂.1.eval hA hT y ζ :=
    intervalIntegral.integral_nonneg hA fun y hy ↦ mul_nonneg (hV_nonneg y hy) (Φ₂.2 y hy ζ hζ).1
  have hint_Φ2 : |∫ y in (0 : ℝ)..A_max, V y * Φ₂.1.eval hA hT y ζ| ≤
      ∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y) := by
    rw [abs_of_nonneg hVΦ2_0]
    exact integral_V_mul_le hA hT hV_cont hV_nonneg hS₀_cont hI₀_cont Φ₂ hζ
  have hrho_diff := abs_rhoApprox_sub_le hA hT hδ hρ₀ hm hKP hP_lip hP_nonneg Φ₁.1 Φ₂.1 ha hζ
  rw [abs_sub_comm] at hrho_diff
  have hterm1 : |(1 - rhoApprox ρ₀ m P (Φ₁.1.eval hA hT) a ζ) *
      (∫ y in (0 : ℝ)..A_max, V y * (Φ₁.1.eval hA hT y ζ - Φ₂.1.eval hA hT y ζ))| ≤
      (∫ y in (0 : ℝ)..A_max, V y) * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
    rw [abs_mul]
    exact (mul_le_mul h1sub_abs hint_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm2 : |(∫ y in (0 : ℝ)..A_max, V y * Φ₂.1.eval hA hT y ζ) *
      (rhoApprox ρ₀ m P (Φ₂.1.eval hA hT) a ζ - rhoApprox ρ₀ m P (Φ₁.1.eval hA hT) a ζ)| ≤
      (∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y)) *
        ((K_P * K_m / δ) * Real.exp (δ * ζ) * dist Φ₁ Φ₂) := by
    rw [abs_mul]
    exact mul_le_mul hint_Φ2 hrho_diff (abs_nonneg _)
      (hVΦ2_0.trans (integral_V_mul_le hA hT hV_cont hV_nonneg hS₀_cont hI₀_cont Φ₂ hζ))
  rw [hdecomp]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma abs_newlyInfectedApprox_sub_le {A_max T K_m K_P δ : ℝ}
    (hA : 0 ≤ A_max) (hT : 0 ≤ T) (hδ : 0 < δ)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hKP : 0 ≤ K_P) (hP_lip : ∀ x y : ℝ, |P x - P y| ≤ K_P * |x - y|)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (Φ₁ Φ₂ : EpidemicDomain hA hT δ S₀ I₀)
    {a ζ : ℝ} (ha : a ∈ Set.Icc 0 A_max) (hζ : ζ ∈ Set.Icc 0 T) :
    |newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ₁.1.eval hA hT) a ζ -
      newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ₂.1.eval hA hT) a ζ| ≤
      α a * S₀ a *
        ((∫ y in (0 : ℝ)..A_max, V y) +
          (∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y)) * (K_P * K_m / δ)) *
        (1 + α a * (∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y)) / δ) *
        Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
  have hP_cont := continuous_of_abs_sub_le hKP hP_lip
  let g1 := effectiveInfectionApprox ρ₀ m P V A_max (Φ₁.1.eval hA hT)
  let g2 := effectiveInfectionApprox ρ₀ m P V A_max (Φ₂.1.eval hA hT)
  let E1 : ℝ := Real.exp (-α a * ∫ ν in (0 : ℝ)..ζ, g1 a ν)
  let E2 : ℝ := Real.exp (-α a * ∫ ν in (0 : ℝ)..ζ, g2 a ν)
  have hg1_cont : ContinuousOn (g1 a) (Set.Icc 0 T) :=
    continuousOn_slice_right_contr
      (continuousOn_effectiveInfectionApprox hA hV_cont hρ₀_cont (Φ₁.1.continuousOn_eval hA hT)
        (hm.continuousOn (Φ₁.1.continuousOn_eval hA hT)) hP_cont) ha
  have hg2_cont : ContinuousOn (g2 a) (Set.Icc 0 T) :=
    continuousOn_slice_right_contr
      (continuousOn_effectiveInfectionApprox hA hV_cont hρ₀_cont (Φ₂.1.continuousOn_eval hA hT)
        (hm.continuousOn (Φ₂.1.continuousOn_eval hA hT)) hP_cont) ha
  have hg1_nonneg : ∀ ν ∈ Set.Icc 0 T, 0 ≤ g1 a ν := fun ν hν ↦
    mul_nonneg (sub_nonneg.mpr (rhoApprox_bounds hρ₀ hP_nonneg ha hν).2)
      (intervalIntegral.integral_nonneg hA fun y hy ↦
        mul_nonneg (hV_nonneg y hy) (Φ₁.2 y hy ν hν).1)
  have hg2_nonneg : ∀ ν ∈ Set.Icc 0 T, 0 ≤ g2 a ν := fun ν hν ↦
    mul_nonneg (sub_nonneg.mpr (rhoApprox_bounds hρ₀ hP_nonneg ha hν).2)
      (intervalIntegral.integral_nonneg hA fun y hy ↦
        mul_nonneg (hV_nonneg y hy) (Φ₂.2 y hy ν hν).1)
  have hE1_le : E1 ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hα_nonneg a ha)) (intervalIntegral.integral_nonneg hζ.1 fun ν hν ↦
      hg1_nonneg ν ⟨hν.1, hν.2.trans hζ.2⟩))
  have hp1 : 0 ≤ α a * ∫ ν in (0 : ℝ)..ζ, g1 a ν := mul_nonneg (hα_nonneg a ha)
    (intervalIntegral.integral_nonneg hζ.1 fun ν hν ↦ hg1_nonneg ν ⟨hν.1, hν.2.trans hζ.2⟩)
  have hp2 : 0 ≤ α a * ∫ ν in (0 : ℝ)..ζ, g2 a ν := mul_nonneg (hα_nonneg a ha)
    (intervalIntegral.integral_nonneg hζ.1 fun ν hν ↦ hg2_nonneg ν ⟨hν.1, hν.2.trans hζ.2⟩)
  let MΦ := ∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y)
  have hMΦ0 : 0 ≤ MΦ := intervalIntegral.integral_nonneg hA fun y hy ↦
    mul_nonneg (hV_nonneg y hy) ((Φ₁.2 y hy ζ hζ).1.trans (Φ₁.2 y hy ζ hζ).2)
  let M3 := (∫ y in (0 : ℝ)..A_max, V y) + MΦ * (K_P * K_m / δ)
  have hM3_nonneg : 0 ≤ M3 := add_nonneg (intervalIntegral.integral_nonneg hA hV_nonneg)
    (mul_nonneg hMΦ0 (div_nonneg (mul_nonneg hKP hm.nonneg) hδ.le))
  have hint_g := integral_abs_sub_le_exp_mul hδ (mul_nonneg hM3_nonneg dist_nonneg)
    hg1_cont hg2_cont hζ fun ν hν ↦ (abs_effectiveInfectionApprox_sub_le hA hT hδ hV_cont
      hV_nonneg hS₀_cont hI₀_cont hρ₀ hm hKP hP_lip hP_nonneg Φ₁ Φ₂ ha hν).trans_eq (by ring)
  have hE_diff : |E1 - E2| ≤ α a * M3 * (Real.exp (δ * ζ) / δ) * dist Φ₁ Φ₂ := by
    have hneg1 : -α a * ∫ ν in (0 : ℝ)..ζ, g1 a ν = -(α a * ∫ ν in (0 : ℝ)..ζ, g1 a ν) := by ring
    have hneg2 : -α a * ∫ ν in (0 : ℝ)..ζ, g2 a ν = -(α a * ∫ ν in (0 : ℝ)..ζ, g2 a ν) := by ring
    have h1 : |E1 - E2| ≤ |(α a * ∫ ν in (0 : ℝ)..ζ, g1 a ν) -
        α a * ∫ ν in (0 : ℝ)..ζ, g2 a ν| := by
      change |Real.exp (-α a * ∫ ν in (0 : ℝ)..ζ, g1 a ν) -
        Real.exp (-α a * ∫ ν in (0 : ℝ)..ζ, g2 a ν)| ≤ _
      rw [hneg1, hneg2]
      exact abs_exp_neg_sub_exp_neg_le hp1 hp2
    rw [← mul_sub, abs_mul, abs_of_nonneg (hα_nonneg a ha)] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hint_g (hα_nonneg a ha))).trans_eq (by ring)
  have hg2_le : g2 a ζ ≤ MΦ := by
    have h1sub : 1 - rhoApprox ρ₀ m P (Φ₂.1.eval hA hT) a ζ ≤ 1 := by
      linarith [(rhoApprox_bounds (m := m) (Φ := Φ₂.1.eval hA hT) hρ₀ hP_nonneg ha hζ).1]
    have hint := integral_V_mul_le hA hT hV_cont hV_nonneg hS₀_cont hI₀_cont Φ₂ hζ
    have hVΦ0 : 0 ≤ ∫ y in (0 : ℝ)..A_max, V y * Φ₂.1.eval hA hT y ζ :=
      intervalIntegral.integral_nonneg hA fun y hy ↦ mul_nonneg (hV_nonneg y hy) (Φ₂.2 y hy ζ hζ).1
    exact (mul_le_mul h1sub hint hVΦ0 zero_le_one).trans_eq (one_mul _)
  have hg_diff := abs_effectiveInfectionApprox_sub_le hA hT hδ hV_cont hV_nonneg hS₀_cont
    hI₀_cont hρ₀ hm hKP hP_lip hP_nonneg Φ₁ Φ₂ ha hζ
  have hsplit : E1 * g1 a ζ - E2 * g2 a ζ = E1 * (g1 a ζ - g2 a ζ) + (E1 - E2) * g2 a ζ := by ring
  have hA1 : |E1 * (g1 a ζ - g2 a ζ)| ≤ M3 * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hE1_le hg_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hA2 : |(E1 - E2) * g2 a ζ| ≤
      (α a * M3 * (Real.exp (δ * ζ) / δ) * dist Φ₁ Φ₂) * MΦ := by
    rw [abs_mul, abs_of_nonneg (hg2_nonneg ζ hζ)]
    exact mul_le_mul hE_diff hg2_le (hg2_nonneg ζ hζ)
      (mul_nonneg (mul_nonneg (mul_nonneg (hα_nonneg a ha) hM3_nonneg)
        (div_nonneg (Real.exp_pos _).le hδ.le)) dist_nonneg)
  have hprod : |E1 * g1 a ζ - E2 * g2 a ζ| ≤
      M3 * (1 + α a * MΦ / δ) * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hA1 hA2).trans_eq (by ring))
  have hJ_repr : ∀ Ψ : ℝ → ℝ → ℝ, newlyInfectedApprox α V S₀ ρ₀ A_max m P Ψ a ζ =
      α a * S₀ a *
        (Real.exp (-α a * ∫ ν in (0 : ℝ)..ζ, effectiveInfectionApprox ρ₀ m P V A_max Ψ a ν) *
          effectiveInfectionApprox ρ₀ m P V A_max Ψ a ζ) := by
    intro Ψ
    rw [newlyInfectedApprox_apply, susceptibleApprox_apply]
    simp only [effectiveInfectionApprox_apply]
    ring
  rw [hJ_repr (Φ₁.1.eval hA hT), hJ_repr (Φ₂.1.eval hA hT), ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg (hα_nonneg a ha) (hS₀_nonneg a ha))]
  exact (mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (hα_nonneg a ha) (hS₀_nonneg a ha))).trans_eq (by ring)

/-- Contraction lemma: for sufficiently large `δ > 0`, `fixedPointMap` is a Banach contraction on
`EpidemicDomain hA hT δ S₀ I₀`. -/
theorem exists_delta_isBanachContraction_fixedPointMap {A_max T : ℝ}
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
    ∃ δ > 0, ∃ r_contr : ℝ,
      IsBanachContraction r_contr
        (fixedPointMap hA hT δ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
          hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
          (fun _ ↦ hm.continuousOn)
          ((LipschitzWith.of_dist_le_mul (K := ⟨K_P, hKP⟩) fun x y ↦ by
            rw [Real.dist_eq, Real.dist_eq]
            exact hP_lip x y).continuous) hP_nonneg) := by
  have hP_cont := continuous_of_abs_sub_le hKP hP_lip
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₀_cont
  have h0A : (0 : ℝ) ∈ Set.Icc 0 A_max := ⟨le_rfl, hA⟩
  have hMα0 : 0 ≤ Mα := (norm_nonneg (α 0)).trans (hMα 0 h0A)
  have hMS0 : 0 ≤ MS := (norm_nonneg (S₀ 0)).trans (hMS 0 h0A)
  let MV : ℝ := ∫ y in (0 : ℝ)..A_max, V y
  let MΦ : ℝ := ∫ y in (0 : ℝ)..A_max, V y * (S₀ y + I₀ y)
  have hMV0 : 0 ≤ MV := intervalIntegral.integral_nonneg hA hV_nonneg
  have hMΦ0 : 0 ≤ MΦ := intervalIntegral.integral_nonneg hA fun y hy ↦
    mul_nonneg (hV_nonneg y hy) (add_nonneg (hS₀_nonneg y hy) (hI₀_nonneg y hy))
  let c1 : ℝ := 2 * Mα * MS * MV
  let c2 : ℝ := 2 * Mα * MS * (MV * Mα * MΦ + MΦ * K_P * K_m)
  let c3 : ℝ := 2 * Mα * MS * MΦ * K_P * K_m * Mα * MΦ
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by have := hm.nonneg; positivity
  have hc3 : 0 ≤ c3 := by have := hm.nonneg; positivity
  let δ : ℝ := c1 + c2 + c3 + 1
  have hδ1 : 1 ≤ δ := by linarith
  have hδ : 0 < δ := by linarith
  let r_contr : ℝ := (c1 + c2 + c3) / δ
  refine ⟨δ, hδ, r_contr, div_nonneg (by linarith) hδ.le,
    (div_lt_one hδ).mpr (by linarith), fun Φ₁ Φ₂ ↦ ?_⟩
  let F := fixedPointMap hA hT δ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
    hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
    (fun _ ↦ hm.continuousOn) hP_cont hP_nonneg
  change dist (F Φ₁).1 (F Φ₂).1 ≤ r_contr * dist Φ₁ Φ₂
  refine dist_le_of_exp_neg_mul_abs_sub_eval_le hA hT
    (mul_nonneg (div_nonneg (by linarith) hδ.le) dist_nonneg) fun a ha t ht ↦ ?_
  dsimp only [F]
  rw [fixedPointMap_eval (Φ := Φ₁) (ha := ha) (ht := ht),
    fixedPointMap_eval (Φ := Φ₂) (ha := ha) (ht := ht)]
  let CJ : ℝ := Mα * MS * (MV + MΦ * (K_P * K_m / δ)) * (1 + Mα * MΦ / δ)
  have hCJ0 : 0 ≤ CJ := by have := hm.nonneg; positivity
  have hJ_unif : ∀ ζ ∈ Set.Icc 0 T,
      |newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ₁.1.eval hA hT) a ζ -
        newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ₂.1.eval hA hT) a ζ| ≤
        CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
    intro ζ hζ
    have hα_le : α a ≤ Mα := (Real.norm_eq_abs (α a) ▸ le_abs_self (α a)).trans (hMα a ha)
    have hS_le : S₀ a ≤ MS := (Real.norm_eq_abs (S₀ a) ▸ le_abs_self (S₀ a)).trans (hMS a ha)
    have hbase := abs_newlyInfectedApprox_sub_le hA hT hδ hα_nonneg hV_cont hV_nonneg
      hS₀_cont hS₀_nonneg hI₀_cont hρ₀_cont hρ₀ hm hKP hP_lip hP_nonneg Φ₁ Φ₂ ha hζ
    have hM3_0 : 0 ≤ MV + MΦ * (K_P * K_m / δ) := by have := hm.nonneg; positivity
    have hprod2 : α a * S₀ a * (MV + MΦ * (K_P * K_m / δ)) ≤
        Mα * MS * (MV + MΦ * (K_P * K_m / δ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hα_le hS_le (hS₀_nonneg a ha) hMα0) hM3_0
    have hfac1 : 0 ≤ 1 + α a * MΦ / δ := by have := hα_nonneg a ha; positivity
    have hfac2 : 1 + α a * MΦ / δ ≤ 1 + Mα * MΦ / δ := by gcongr
    have hprod3 : α a * S₀ a * (MV + MΦ * (K_P * K_m / δ)) * (1 + α a * MΦ / δ) ≤ CJ :=
      mul_le_mul hprod2 hfac2 hfac1 (mul_nonneg (mul_nonneg hMα0 hMS0) hM3_0)
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod3 (Real.exp_pos _).le) dist_nonneg)
  have hJ1_cont := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    (Φ₁.1.continuousOn_eval hA hT) (hm.continuousOn (Φ₁.1.continuousOn_eval hA hT)) hP_cont
  have hJ2_cont := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    (Φ₂.1.continuousOn_eval hA hT) (hm.continuousOn (Φ₂.1.continuousOn_eval hA hT)) hP_cont
  have hker1_cont := continuousOn_infectedKernelOp hA hα_cont hV_cont hr_cont hd_cont
    hS₀_cont hρ₀_cont (Φ₁.1.continuousOn_eval hA hT)
    (hm.continuousOn (Φ₁.1.continuousOn_eval hA hT)) hP_cont
  have hker2_cont := continuousOn_infectedKernelOp hA hα_cont hV_cont hr_cont hd_cont
    hS₀_cont hρ₀_cont (Φ₂.1.continuousOn_eval hA hT)
    (hm.continuousOn (Φ₂.1.continuousOn_eval hA hT)) hP_cont
  have hA_unif : ∀ ζ ∈ Set.Icc 0 T,
      |infectedKernelOp α V S₀ ρ₀ A_max r d m P (Φ₁.1.eval hA hT) a ζ -
        infectedKernelOp α V S₀ ρ₀ A_max r d m P (Φ₂.1.eval hA hT) a ζ| ≤
        (2 * CJ) * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
    intro ζ hζ
    let J1 := newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ₁.1.eval hA hT)
    let J2 := newlyInfectedApprox α V S₀ ρ₀ A_max m P (Φ₂.1.eval hA hT)
    have hsubζ : Set.Icc 0 ζ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hζ.2
    have hrd_cont : ContinuousOn (Function.uncurry fun a s ↦ r a s + d a s)
        (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
      hr_cont.add hd_cont
    have hrd_slice : ContinuousOn (fun ξ ↦ r a (ζ - ξ) + d a (ζ - ξ)) (Set.Icc 0 ζ) :=
      (continuousOn_slice_right_contr hrd_cont ha).comp
        (continuousOn_const.sub continuousOn_id (s := Set.Icc 0 ζ))
        fun ξ hξ ↦ ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hζ.2]⟩
    have hJ1_slice := (continuousOn_slice_right_contr hJ1_cont ha).mono hsubζ
    have hJ2_slice := (continuousOn_slice_right_contr hJ2_cont ha).mono hsubζ
    have hsub_uIcc : Set.uIcc 0 ζ ⊆ Set.Icc 0 ζ := by rw [Set.uIcc_of_le hζ.1]
    have hi_k1 : IntervalIntegrable
        (fun ξ ↦ (r a (ζ - ξ) + d a (ζ - ξ)) * J1 a ξ) volume 0 ζ :=
      ((hrd_slice.mul hJ1_slice).mono hsub_uIcc).intervalIntegrable
    have hi_k2 : IntervalIntegrable
        (fun ξ ↦ (r a (ζ - ξ) + d a (ζ - ξ)) * J2 a ξ) volume 0 ζ :=
      ((hrd_slice.mul hJ2_slice).mono hsub_uIcc).intervalIntegrable
    have hker_eq : infectedKernelOp α V S₀ ρ₀ A_max r d m P (Φ₁.1.eval hA hT) a ζ -
        infectedKernelOp α V S₀ ρ₀ A_max r d m P (Φ₂.1.eval hA hT) a ζ =
        (J1 a ζ - J2 a ζ) -
          ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) * (J1 a ξ - J2 a ξ) := by
      simp only [infectedKernelOp_apply]
      have hmul : (fun ξ ↦ (r a (ζ - ξ) + d a (ζ - ξ)) * (J1 a ξ - J2 a ξ)) =
          (fun ξ ↦ (r a (ζ - ξ) + d a (ζ - ξ)) * J1 a ξ -
            (r a (ζ - ξ) + d a (ζ - ξ)) * J2 a ξ) := by ext ξ; ring
      rw [hmul, intervalIntegral.integral_sub hi_k1 hi_k2]
      ring
    have hi_abs : IntervalIntegrable
        (fun ξ ↦ |(r a (ζ - ξ) + d a (ζ - ξ)) * (J1 a ξ - J2 a ξ)|) volume 0 ζ :=
      (((hrd_slice.mul (hJ1_slice.sub hJ2_slice)).abs).mono hsub_uIcc).intervalIntegrable
    have hi_rhs : IntervalIntegrable
        (fun ξ ↦ (r a (ζ - ξ) + d a (ζ - ξ)) * (CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂))
        volume 0 ζ :=
      ((hrd_slice.mul continuousOn_const).mono hsub_uIcc).intervalIntegrable
    have hint_bound : |∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) * (J1 a ξ - J2 a ξ)| ≤
        CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := by
      calc
        |∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) * (J1 a ξ - J2 a ξ)|
            ≤ ∫ ξ in (0 : ℝ)..ζ, |(r a (ζ - ξ) + d a (ζ - ξ)) * (J1 a ξ - J2 a ξ)| :=
              intervalIntegral.abs_integral_le_integral_abs hζ.1
        _ ≤ ∫ ξ in (0 : ℝ)..ζ,
              (r a (ζ - ξ) + d a (ζ - ξ)) * (CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂) := by
              refine intervalIntegral.integral_mono_on hζ.1 hi_abs hi_rhs fun ξ hξ ↦ ?_
              have hsubT : ζ - ξ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hζ.2]⟩
              have hrd0 := add_nonneg (hr_nonneg a ha (ζ - ξ) hsubT) (hd_nonneg a ha (ζ - ξ) hsubT)
              rw [abs_mul, abs_of_nonneg hrd0]
              have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ.2 hδ.le)
              exact mul_le_mul_of_nonneg_left ((hJ_unif ξ (hsubζ hξ)).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le hCJ0) dist_nonneg)) hrd0
        _ = (∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ))) *
              (CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂) := intervalIntegral.integral_mul_const _ _
        _ ≤ 1 * (CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂) :=
              mul_le_mul_of_nonneg_right (integral_recovery_add_death_le_one hcond ha hζ)
                (mul_nonneg (mul_nonneg hCJ0 (Real.exp_pos _).le) dist_nonneg)
        _ = CJ * Real.exp (δ * ζ) * dist Φ₁ Φ₂ := one_mul _
    rw [hker_eq]
    exact (abs_sub _ _).trans ((add_le_add (hJ_unif ζ hζ) hint_bound).trans_eq (by ring))
  have hint_F := integral_abs_sub_le_exp_mul hδ (mul_nonneg (mul_nonneg zero_le_two hCJ0)
    dist_nonneg) (continuousOn_slice_right_contr hker1_cont ha)
    (continuousOn_slice_right_contr hker2_cont ha) ht fun ζ hζ ↦ (hA_unif ζ hζ).trans_eq (by ring)
  have hF_abs : |fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ₁.1.eval hA hT) a t -
      fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ₂.1.eval hA hT) a t| ≤
      (2 * CJ / δ) * Real.exp (δ * t) * dist Φ₁ Φ₂ := by
    simp only [fixedPointMapFun_apply, add_sub_add_left_eq_sub]
    exact hint_F.trans_eq (by ring)
  have hpoly : 2 * CJ / δ ≤ r_contr := by
    have hexp_poly : 2 * CJ / δ = c1 / δ + c2 / δ ^ 2 + c3 / δ ^ 3 := by
      dsimp [CJ, c1, c2, c3]
      field_simp [hδ.ne']
      ring
    have hδ_le2 : δ ≤ δ ^ 2 := by nlinarith
    have hδ_le3 : δ ≤ δ ^ 3 := by nlinarith
    have hd2 := div_le_div_of_nonneg_left hc2 hδ hδ_le2
    have hd3 := div_le_div_of_nonneg_left hc3 hδ hδ_le3
    have hsum_div : c1 / δ + c2 / δ + c3 / δ = r_contr := by dsimp [r_contr]; ring
    linarith
  have hmul_exp := mul_le_mul_of_nonneg_left hF_abs (Real.exp_pos (-δ * t)).le
  have hsum : -δ * t + δ * t = 0 := by ring
  have hweighted : Real.exp (-δ * t) *
      |fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ₁.1.eval hA hT) a t -
        fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ₂.1.eval hA hT) a t| ≤
      (2 * CJ / δ) * dist Φ₁ Φ₂ := by
    calc
      Real.exp (-δ * t) *
          |fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ₁.1.eval hA hT) a t -
            fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ₂.1.eval hA hT) a t|
          ≤ Real.exp (-δ * t) * ((2 * CJ / δ) * Real.exp (δ * t) * dist Φ₁ Φ₂) := hmul_exp
      _ = (2 * CJ / δ) * (Real.exp (-δ * t) * Real.exp (δ * t)) * dist Φ₁ Φ₂ := by ring
      _ = (2 * CJ / δ) * dist Φ₁ Φ₂ := by rw [← Real.exp_add, hsum, Real.exp_zero, mul_one]
  exact hweighted.trans (mul_le_mul_of_nonneg_right hpoly dist_nonneg)

end ContractionEstimate

end Papers.arxiv_2404_00365
