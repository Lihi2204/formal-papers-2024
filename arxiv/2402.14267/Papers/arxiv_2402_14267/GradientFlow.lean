module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v1), https://arxiv.org/abs/2402.14267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14267.DualGeometry
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Coercive

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Newton's Law of Cooling as a Riemannian Gradient Flow

Formalization of Section 3 of `arXiv:2402.14267v1` under standard Lean axioms:
- **Riemannian gradient flow & TUR**:
  `IsRiemannianGradFlow`, `deriv_along_gradFlow` (`Eq. (11)`), `dissipatedAvail_eq_integral`,
  `tur_availability_bound`.
- **Horse-Carrot Theorem** (Corollary 1):
  `timeDepDissipation`, `weightedRelaxTimeAvg`, `horse_carrot_dissipation_eq`,
  `horse_carrot_theorem`.
- **Hessian gradient flow & Theorem 1**: `HasHessianGradFlow`,
  `coerciveMetric_mgradient_bregman_iff`, `dualCoord_ode_of_hessGradFlow`,
  `newton_law_of_cooling_of_gradFlow`, `hessGradFlow_pregeodesic`.
- **Availability & KL** (`\label{eq:Dc}`, `D_q^* = T_q D_KL`): `thermodynamicAvail`,
  `thermodynamicAvail_eq`, `toEntropyCoord`,
  `avail_eq_temp_mul_bregmanDivergence_of_entropyInv`, `gibbs_avail_eq_temp_mul_klDiv`,
  `gibbs_avail_eq_temp_mul_discreteKLDiv`.
- **Non-vacuity**: `quadPot_gradFlow_witness` (`φ(x) = x² / 2`, `γ(t) = exp(-t)`),
  `horse_carrot_timeDep_witness` (`λ(t) = t + 1`, `q(t) = t + (t + 1)⁻¹`), and
  `boltzmannExp_gibbs_witness` (continuous Lebesgue exponential family on `(0, ∞)`).
- **Source discrepancies**: None.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Manifold Topology

namespace Papers.arxiv_2402_14267

open TauCeti.Manifold

section RiemannianGradientFlow

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Total availability dissipated along `γ` driven by `D (·, q t)` over `[0, τ]`. -/
noncomputable def timeDepDissipation (D : M → M → ℝ) (q : ℝ → M) (γ : ℝ → M) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, -(mvfderiv I (fun x ↦ D x (q t)) (γ t) (curveVelocity I γ t))

variable (I) in
/-- Definitional unfolding of `timeDepDissipation`. -/
theorem timeDepDissipation_def (D : M → M → ℝ) (q : ℝ → M) (γ : ℝ → M) (τ : ℝ) :
    timeDepDissipation I D q γ τ =
      ∫ t in (0 : ℝ)..τ, -(mvfderiv I (fun x ↦ D x (q t)) (γ t) (curveVelocity I γ t)) := by
  rw [timeDepDissipation]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- `‖γ̇‖²`-weighted average relaxation time `ε̄` of `ε(t) = 1 / λ(t)` over `[0, τ]`. -/
noncomputable def weightedRelaxTimeAvg (lam : ℝ → ℝ) (γ : ℝ → M) (τ : ℝ) : ℝ :=
  if ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 = 0 then 0
  else (∫ t in (0 : ℝ)..τ, (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2) /
    (∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2)

variable (I) in
/-- Definitional unfolding of `weightedRelaxTimeAvg`. -/
theorem weightedRelaxTimeAvg_def (lam : ℝ → ℝ) (γ : ℝ → M) (τ : ℝ) :
    weightedRelaxTimeAvg I lam γ τ =
      if ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 = 0 then 0
      else (∫ t in (0 : ℝ)..τ, (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2) /
        (∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2) := by
  rw [weightedRelaxTimeAvg]

variable (I) in
/-- Simplification of `weightedRelaxTimeAvg` when the speed-squared integral vanishes. -/
@[simp]
theorem weightedRelaxTimeAvg_eq_zero_of_integral_eq_zero (lam : ℝ → ℝ) (γ : ℝ → M) (τ : ℝ)
    (h0 : ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 = 0) :
    weightedRelaxTimeAvg I lam γ τ = 0 := by
  rw [weightedRelaxTimeAvg_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

private lemma pathELength_sq_le_ofReal_mul_integral {γ : ℝ → M} {τ : ℝ} (hτ : 0 ≤ τ)
    (hvel : IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) volume 0 τ) :
    Manifold.pathELength I γ 0 τ ^ 2 ≤
      ENNReal.ofReal (τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2) := by
  have heq : 2 * (τ - 0) * energy I γ 0 τ = τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 := by
    rw [energy_def]; ring
  have hnn : 0 ≤ τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 :=
    mul_nonneg hτ (intervalIntegral.integral_nonneg hτ fun _ _ ↦ sq_nonneg _)
  have hlen := pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hτ hvel
  rw [heq] at hlen
  have hsq : Manifold.pathELength I γ 0 τ ^ 2 ≤
      (ENNReal.ofReal √(τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2)) ^ 2 := by gcongr
  rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hnn] at hsq

variable (I) in
/-- Finiteness guard (`L_γ ≠ ⊤`) ensuring `.toReal` in `horse_carrot_theorem` is exact. -/
theorem horse_carrot_pathELength_ne_top {γ : ℝ → M} {τ : ℝ} (hτ : 0 ≤ τ)
    (hvel : IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) volume 0 τ) :
    Manifold.pathELength I γ 0 τ ≠ ⊤ := by
  have hsq := pathELength_sq_le_ofReal_mul_integral (I := I) hτ hvel
  intro htop
  rw [htop] at hsq
  simp only [ENNReal.top_pow (by norm_num : 2 ≠ 0), top_le_iff] at hsq
  exact ENNReal.ofReal_ne_top hsq

end Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A curve `γ : ℝ → M` solves the Riemannian gradient flow of `D : M → ℝ` with rate `lam : ℝ`
on `s : Set ℝ` if `γ̇(t) = -lam • grad D (γ t)` for every `t ∈ s`. -/
def IsRiemannianGradFlow (D : M → ℝ) (lam : ℝ) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, curveVelocity I γ t = (-lam) • mgradient I D (γ t)

variable (I) in
/-- Definitional unfolding of `IsRiemannianGradFlow`. -/
theorem isRiemannianGradFlow_def (D : M → ℝ) (lam : ℝ) (γ : ℝ → M) (s : Set ℝ) :
    IsRiemannianGradFlow I D lam γ s ↔
      ∀ t ∈ s, curveVelocity I γ t = (-lam) • mgradient I D (γ t) := by rw [IsRiemannianGradFlow]

variable (I) in
/-- Simp-normal characterization of `IsRiemannianGradFlow`. -/
@[simp]
theorem isRiemannianGradFlow_iff (D : M → ℝ) (lam : ℝ) (γ : ℝ → M) (s : Set ℝ) :
    IsRiemannianGradFlow I D lam γ s ↔
      ∀ t ∈ s, curveVelocity I γ t = -(lam • mgradient I D (γ t)) := by
  simp only [isRiemannianGradFlow_def, neg_smul]

/-- Pointwise velocity formula along a Riemannian gradient flow. -/
theorem isRiemannianGradFlow_apply {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {s : Set ℝ}
    (h : IsRiemannianGradFlow I D lam γ s) {t : ℝ} (ht : t ∈ s) :
    curveVelocity I γ t = (-lam) • mgradient I D (γ t) := h t ht

/-- Derivative of `D ∘ γ` along a Riemannian gradient flow in terms of `‖grad D‖²`. -/
theorem hasDerivAt_along_gradFlow {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {t : ℝ}
    (hD : MDifferentiableAt I 𝓘(ℝ) D (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : curveVelocity I γ t = (-lam) • mgradient I D (γ t)) :
    HasDerivAt (D ∘ γ) (-(lam * ‖mgradient I D (γ t)‖ ^ 2)) t := by
  have hval : mvfderiv I D (γ t) (curveVelocity I γ t) = -(lam * ‖mgradient I D (γ t)‖ ^ 2) := by
    rw [hflow, map_smul, smul_eq_mul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]; ring
  simpa only [hval] using hasDerivAt_comp_curve hD (hasMFDerivAt_curveVelocity hγ)

/-- **Availability dissipation rate identity** (`Eq. (11)`): `-λ d(D ∘ γ)/dt = ‖γ̇‖²`. -/
theorem deriv_along_gradFlow {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {t : ℝ}
    (hD : MDifferentiableAt I 𝓘(ℝ) D (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : curveVelocity I γ t = (-lam) • mgradient I D (γ t)) :
    (-lam) * deriv (D ∘ γ) t = ‖curveVelocity I γ t‖ ^ 2 := by
  rw [(hasDerivAt_along_gradFlow hD hγ hflow).deriv, hflow, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, neg_sq]; ring

private lemma hasDerivAt_neg_along_gradFlow_velocity {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {t : ℝ}
    (hlam : lam ≠ 0) (hD : MDifferentiableAt I 𝓘(ℝ) D (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : curveVelocity I γ t = (-lam) • mgradient I D (γ t)) :
    HasDerivAt (fun r ↦ -(D (γ r))) (‖curveVelocity I γ t‖ ^ 2 / lam) t := by
  refine (hasDerivAt_along_gradFlow hD hγ hflow).neg.congr_deriv ?_
  rw [hflow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]; field_simp [hlam]

private lemma intervalIntegrable_norm_curveVelocity_sq_of_gradFlow {D : M → ℝ} {lam : ℝ}
    {γ : ℝ → M} {τ : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam) (hcont : ContinuousOn (D ∘ γ) (Icc 0 τ))
    (hD : ∀ t ∈ Ioo 0 τ, MDifferentiableAt I 𝓘(ℝ) D (γ t))
    (hγ : ∀ t ∈ Ioo 0 τ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : IsRiemannianGradFlow I D lam γ (Ioo 0 τ)) :
    IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) volume 0 τ := by
  have hcont_neg : ContinuousOn (fun r ↦ -(D (γ r))) (Icc 0 τ) := hcont.neg
  have hdiv_ii : IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖ ^ 2 / lam) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).2
      (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont_neg
        (fun t ht ↦ hasDerivAt_neg_along_gradFlow_velocity hlam.ne' (hD t ht) (hγ t ht)
          (hflow t ht))
        (fun _ _ ↦ div_nonneg (sq_nonneg _) hlam.le))
  rw [show (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) = lam • fun t ↦ ‖curveVelocity I γ t‖ ^ 2 / lam
    from funext fun t ↦ (mul_div_cancel₀ _ hlam.ne').symm]
  exact hdiv_ii.smul lam

/-- **Dissipated availability formula** (`Eq. (12)`):
`D(γ(0)) - D(γ(τ)) = (1 / lam) * ∫₀^τ ‖γ̇(t)‖² dt`. -/
theorem dissipatedAvail_eq_integral {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {τ : ℝ}
    (hτ : 0 ≤ τ) (hlam : 0 < lam) (hcont : ContinuousOn (D ∘ γ) (Icc 0 τ))
    (hD : ∀ t ∈ Ioo 0 τ, MDifferentiableAt I 𝓘(ℝ) D (γ t))
    (hγ : ∀ t ∈ Ioo 0 τ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : IsRiemannianGradFlow I D lam γ (Ioo 0 τ)) :
    D (γ 0) - D (γ τ) = (1 / lam) * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 := by
  have hcont_neg : ContinuousOn (fun r ↦ -(D (γ r))) (Icc 0 τ) := hcont.neg
  have hint := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hτ hcont_neg
    (fun t ht ↦ hasDerivAt_neg_along_gradFlow_velocity hlam.ne' (hD t ht) (hγ t ht) (hflow t ht))
    (fun _ _ ↦ div_nonneg (sq_nonneg _) hlam.le)
  have hmul : ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 / lam =
      (1 / lam) * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- `ENNReal` length-squared thermodynamic uncertainty relation (`Eq. (12)`). -/
theorem tur_availability_bound_ennreal {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {τ : ℝ}
    (hτ : 0 ≤ τ) (hlam : 0 < lam) (hcont : ContinuousOn (D ∘ γ) (Icc 0 τ))
    (hD : ∀ t ∈ Ioo 0 τ, MDifferentiableAt I 𝓘(ℝ) D (γ t))
    (hγ : ∀ t ∈ Ioo 0 τ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : IsRiemannianGradFlow I D lam γ (Ioo 0 τ)) :
    Manifold.pathELength I γ 0 τ ^ 2 ≤ ENNReal.ofReal (lam * τ * (D (γ 0) - D (γ τ))) := by
  have hlen := pathELength_sq_le_ofReal_mul_integral hτ
    (intervalIntegrable_norm_curveVelocity_sq_of_gradFlow hτ hlam hcont hD hγ hflow)
  have heq :
      τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 = lam * τ * (D (γ 0) - D (γ τ)) := by
    rw [dissipatedAvail_eq_integral hτ hlam hcont hD hγ hflow]; field_simp [hlam.ne']
  rwa [heq] at hlen

/-- **Thermodynamic uncertainty relation** (`Eq. (12)`):
`L_γ² / (lam * τ) ≤ D(γ(0)) - D(γ(τ))`. -/
theorem tur_availability_bound {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {τ : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hcont : ContinuousOn (D ∘ γ) (Icc 0 τ))
    (hD : ∀ t ∈ Ioo 0 τ, MDifferentiableAt I 𝓘(ℝ) D (γ t))
    (hγ : ∀ t ∈ Ioo 0 τ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hflow : IsRiemannianGradFlow I D lam γ (Ioo 0 τ)) :
    ((Manifold.pathELength I γ 0 τ).toReal) ^ 2 / (lam * τ) ≤ D (γ 0) - D (γ τ) := by
  have hnn : 0 ≤ lam * τ * (D (γ 0) - D (γ τ)) := by
    rw [dissipatedAvail_eq_integral hτ.le hlam hcont hD hγ hflow]
    have hi : 0 ≤ ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hτ.le fun t _ ↦ sq_nonneg (‖curveVelocity I γ t‖)
    positivity
  have hreal := ENNReal.toReal_le_of_le_ofReal hnn
    (tur_availability_bound_ennreal hτ.le hlam hcont hD hγ hflow)
  rw [ENNReal.toReal_pow] at hreal; exact (div_le_iff₀' (mul_pos hlam hτ)).mpr hreal

/-- `C¹` curve specialization of `tur_availability_bound`. -/
theorem tur_availability_bound_of_contMDiff {D : M → ℝ} {lam : ℝ} {γ : ℝ → M} {τ : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hD : ContMDiff I 𝓘(ℝ) 1 D)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 τ))
    (hflow : IsRiemannianGradFlow I D lam γ (Ioo 0 τ)) :
    ((Manifold.pathELength I γ 0 τ).toReal) ^ 2 / (lam * τ) ≤ D (γ 0) - D (γ τ) :=
  tur_availability_bound hτ hlam (hD.continuous.comp_continuousOn hγ.continuousOn)
    (fun _ _ ↦ hD.mdifferentiable one_ne_zero _)
    (fun _ ht ↦ (hγ.mdifferentiableOn one_ne_zero _ (Ioo_subset_Icc_self ht)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)) hflow

/-- **Horse-Carrot dissipation identity** (`Eq. (13)` equality): `δA = ε̄ ∫₀^τ ‖γ̇‖² dt`. -/
theorem horse_carrot_dissipation_eq {D : M → M → ℝ} {lam : ℝ → ℝ} {q γ : ℝ → M} {τ : ℝ}
    (hτ : 0 ≤ τ) (hlam : ∀ t ∈ Icc 0 τ, 0 < lam t)
    (hflow : ∀ t ∈ Icc 0 τ,
      curveVelocity I γ t = (-lam t) • mgradient I (fun x ↦ D x (q t)) (γ t))
    (hvel : IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) volume 0 τ)
    (hdiss : IntervalIntegrable (fun t ↦ (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2) volume 0 τ) :
    timeDepDissipation I D q γ τ =
      weightedRelaxTimeAvg I lam γ τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 := by
  have hcongr : timeDepDissipation I D q γ τ =
      ∫ t in (0 : ℝ)..τ, (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2 := by
    rw [timeDepDissipation_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτ] at ht; have hfl := hflow t ht
    have h1 : -(mvfderiv I (fun x ↦ D x (q t)) (γ t) (curveVelocity I γ t)) =
        lam t * ‖mgradient I (fun x ↦ D x (q t)) (γ t)‖ ^ 2 := by
      rw [hfl, map_smul, smul_eq_mul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]; ring
    have h2 :
        ‖curveVelocity I γ t‖ ^ 2 = lam t ^ 2 * ‖mgradient I (fun x ↦ D x (q t)) (γ t)‖ ^ 2 := by
      rw [hfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    rw [h1, h2]; field_simp [(hlam t ht).ne']
  rw [hcongr]; by_cases h0 : ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 = 0
  · rw [weightedRelaxTimeAvg_eq_zero_of_integral_eq_zero I lam γ τ h0, h0, mul_zero]
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg (‖curveVelocity I γ _‖)) hvel).mp h0
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 τ ∪ Ioc τ 0)]
        fun t ↦ (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2 :=
      ae_restrict_of_forall_mem (measurableSet_Ioc.union measurableSet_Ioc) fun t ht ↦
        mul_nonneg (one_div_nonneg.mpr (hlam t
          (by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)).le)
          (sq_nonneg _)
    exact (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn hdiss).mpr
      (by filter_upwards [hae] with t ht; simp [ht])
  · rw [weightedRelaxTimeAvg_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0, div_mul_cancel₀ _ h0]

/-- **Corollary 1: Horse-Carrot Theorem** (`Eqs. (13)–(14)`): `ε̄ L_γ² / τ ≤ δA`. -/
theorem horse_carrot_theorem {D : M → M → ℝ} {lam : ℝ → ℝ} {q γ : ℝ → M} {τ : ℝ}
    (hτ : 0 < τ) (hlam : ∀ t ∈ Icc 0 τ, 0 < lam t)
    (hflow : ∀ t ∈ Icc 0 τ,
      curveVelocity I γ t = (-lam t) • mgradient I (fun x ↦ D x (q t)) (γ t))
    (hvel : IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) volume 0 τ)
    (hdiss : IntervalIntegrable (fun t ↦ (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2) volume 0 τ) :
    weightedRelaxTimeAvg I lam γ τ * ((Manifold.pathELength I γ 0 τ).toReal) ^ 2 / τ ≤
      timeDepDissipation I D q γ τ := by
  rw [horse_carrot_dissipation_eq hτ.le hlam hflow hvel hdiss]
  have hreal_sq : ((Manifold.pathELength I γ 0 τ).toReal) ^ 2 ≤
      τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 := by
    have hnn_e : 0 ≤ τ * ∫ t in (0 : ℝ)..τ, ‖curveVelocity I γ t‖ ^ 2 := mul_nonneg hτ.le
      (intervalIntegral.integral_nonneg hτ.le fun t _ ↦ sq_nonneg (‖curveVelocity I γ t‖))
    simpa only [ENNReal.toReal_pow] using
      ENNReal.toReal_le_of_le_ofReal hnn_e (pathELength_sq_le_ofReal_mul_integral hτ.le hvel)
  have heps : 0 ≤ weightedRelaxTimeAvg I lam γ τ := by
    rw [weightedRelaxTimeAvg_def]; split_ifs
    · exact le_rfl
    · exact div_nonneg (intervalIntegral.integral_nonneg hτ.le fun t ht ↦
        mul_nonneg (one_div_nonneg.mpr (hlam t ht).le) (sq_nonneg _))
        (intervalIntegral.integral_nonneg hτ.le fun t _ ↦ sq_nonneg (‖curveVelocity I γ t‖))
  rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hτ).mpr hreal_sq) heps

/-- `C¹`-curve and continuous-rate version of the Horse-Carrot Theorem. -/
theorem horse_carrot_theorem_of_contMDiffOn
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {D : M → M → ℝ} {lam : ℝ → ℝ} {q γ : ℝ → M} {τ : ℝ}
    (hτ : 0 < τ) (hlam : ∀ t ∈ Icc 0 τ, 0 < lam t) (hlam_cont : ContinuousOn lam (Icc 0 τ))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 τ))
    (hflow : ∀ t ∈ Icc 0 τ,
      curveVelocity I γ t = (-lam t) • mgradient I (fun x ↦ D x (q t)) (γ t)) :
    weightedRelaxTimeAvg I lam γ τ * ((Manifold.pathELength I γ 0 τ).toReal) ^ 2 / τ ≤
      timeDepDissipation I D q γ τ := by
  have hvel := hγ.intervalIntegrable_norm_curveVelocity_sq
    ((uniqueMDiffOn_iff_uniqueDiffOn (𝕜 := ℝ)).2 (uniqueDiffOn_Icc hτ)) (by rw [uIcc_of_le hτ.le])
  have hinv_cont : ContinuousOn (fun t ↦ 1 / lam t) [[(0 : ℝ), τ]] := by
    rw [uIcc_of_le hτ.le]; exact continuousOn_const.div hlam_cont fun t ht ↦ (hlam t ht).ne'
  have hdiss : IntervalIntegrable (fun t ↦ (1 / lam t) * ‖curveVelocity I γ t‖ ^ 2) volume 0 τ :=
    by simpa only [mul_comm, smul_eq_mul] using hvel.smul_continuousOn hinv_cont
  exact horse_carrot_theorem hτ hlam hflow hvel hdiss

end RiemannianGradientFlow

section DuallyFlatGradientFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` solves the dually flat Hessian gradient flow of `φ : E → ℝ` toward
`q : E` with rate `lam : ℝ` on `s : Set ℝ`. -/
def HasHessianGradFlow (φ : E → ℝ) (q : E) (lam : ℝ) (γ : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ γ t ∧
    ∀ v : E, hessMetric φ (γ t) (deriv γ t) v = (-lam) * (fderiv ℝ φ (γ t) v - fderiv ℝ φ q v)

/-- Definitional unfolding of `HasHessianGradFlow`. -/
theorem hasHessianGradFlow_def (φ : E → ℝ) (q : E) (lam : ℝ) (γ : ℝ → E) (s : Set ℝ) :
    HasHessianGradFlow φ q lam γ s ↔
      ∀ t ∈ s, DifferentiableAt ℝ γ t ∧
        ∀ v : E, hessMetric φ (γ t) (deriv γ t) v =
          (-lam) * (fderiv ℝ φ (γ t) v - fderiv ℝ φ q v) := by rw [HasHessianGradFlow]

/-- Differentiability extracted from `HasHessianGradFlow`. -/
theorem hasHessianGradFlow_differentiableAt {φ : E → ℝ} {q : E} {lam : ℝ} {γ : ℝ → E}
    {s : Set ℝ} (h : HasHessianGradFlow φ q lam γ s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ γ t := (h t ht).1

/-- Pointwise metric gradient equation extracted from `HasHessianGradFlow`. -/
theorem hasHessianGradFlow_apply {φ : E → ℝ} {q : E} {lam : ℝ} {γ : ℝ → E}
    {s : Set ℝ} (h : HasHessianGradFlow φ q lam γ s) {t : ℝ} (ht : t ∈ s) (v : E) :
    hessMetric φ (γ t) (deriv γ t) v = (-lam) * (fderiv ℝ φ (γ t) v - fderiv ℝ φ q v) :=
  (h t ht).2 v

/-- **Equivalence between Riemannian and Hessian gradient flows** (`Eq. (8)`). -/
theorem coerciveMetric_mgradient_bregman_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞ω} {φ : F → ℝ} (hg : ContDiff ℝ n (fun x : F ↦ fderiv ℝ (fderiv ℝ φ) x))
    (symm : ∀ x v w, fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v)
    (hcoerc : ∀ x, IsCoercive (fderiv ℝ (fderiv ℝ φ) x))
    {q : F} {lam : ℝ} {γ : ℝ → F} {t : ℝ} (hφ : DifferentiableAt ℝ φ (γ t)) :
    let : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(TauCeti.coerciveRiemannianMetric (fun x ↦ fderiv ℝ (fderiv ℝ φ) x)
        hg symm hcoerc).toRiemannianMetric⟩
    curveVelocity 𝓘(ℝ, F) γ t =
        (-lam) • mgradient 𝓘(ℝ, F) (fun p ↦ bregmanDivergence φ p q) (γ t) ↔
      ∀ v : F, hessMetric φ (γ t) (deriv γ t) v =
        (-lam) * (fderiv ℝ φ (γ t) v - fderiv ℝ φ q v) := by
  intro _
  let gM := TauCeti.coerciveRiemannianMetric (fun x ↦ fderiv ℝ (fderiv ℝ φ) x) hg symm hcoerc
  have hderiv_breg :
      fderiv ℝ (fun p ↦ bregmanDivergence φ p q) (γ t) = fderiv ℝ φ (γ t) - fderiv ℝ φ q := by
    simp_rw [bregmanDivergence_eq_add_legendrePot]
    exact ((hφ.hasFDerivAt.add_const (legendrePot φ q)).sub (fderiv ℝ φ q).hasFDerivAt).fderiv
  have hinner_iff : ∀ w : TangentSpace 𝓘(ℝ, F) (γ t),
      w = (-lam) • mgradient 𝓘(ℝ, F) (fun p ↦ bregmanDivergence φ p q) (γ t) ↔
        ∀ v : TangentSpace 𝓘(ℝ, F) (γ t),
          inner ℝ w v =
            (-lam) * mvfderiv 𝓘(ℝ, F) (fun p ↦ bregmanDivergence φ p q) (γ t) v := by
    intro w; refine ⟨fun hw v ↦ by rw [hw, real_inner_smul_left, inner_mgradient], fun hall ↦ ?_⟩
    refine eq_of_sub_eq_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    rw [inner_sub_left, hall _, real_inner_smul_left, inner_mgradient, sub_self]
  rw [hinner_iff]
  have h1 (v : TangentSpace 𝓘(ℝ, F) (γ t)) :
      inner ℝ (curveVelocity 𝓘(ℝ, F) γ t) v = hessMetric φ (γ t) (deriv γ t) v := by
    refine (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle gM (γ t) _ v).trans
      ((TauCeti.coerciveRiemannianMetric_inner _ hg symm hcoerc (γ t) _ v).trans ?_)
    let vF : F := v; change fderiv ℝ (fderiv ℝ φ) (γ t) (curveVelocity 𝓘(ℝ, F) γ t) vF =
      hessMetric φ (γ t) (deriv γ t) vF; rw [curveVelocity_eq_deriv, hessMetric_def]
  have h2 (v : TangentSpace 𝓘(ℝ, F) (γ t)) :
      mvfderiv 𝓘(ℝ, F) (fun p ↦ bregmanDivergence φ p q) (γ t) v =
        fderiv ℝ φ (γ t) v - fderiv ℝ φ q v := by
    refine (TauCeti.mvfderiv_eq_fderiv_apply (fun p ↦ bregmanDivergence φ p q) (γ t) v).trans ?_
    let vF : F := v; change fderiv ℝ (fun p ↦ bregmanDivergence φ p q) (γ t) vF =
      fderiv ℝ φ (γ t) vF - fderiv ℝ φ q vF; rw [hderiv_breg]; rfl
  exact ⟨fun h v ↦ (h1 v).symm.trans ((h v).trans (congrArg ((-lam) * ·) (h2 v))),
    fun h v ↦ (h1 v).trans ((h v).trans (congrArg ((-lam) * ·) (h2 v).symm))⟩

/-- **Dual coordinate ODE along a Hessian gradient flow** (`Eq. (7)`):
`d(Dφ(γ t) v)/dt = -lam * (Dφ(γ t) v - Dφ(q) v)`. -/
theorem dualCoord_ode_of_hessGradFlow {φ : E → ℝ} {q : E} {lam : ℝ} {γ : ℝ → E}
    {s : Set ℝ} (hflow : HasHessianGradFlow φ q lam γ s) {t : ℝ} (ht : t ∈ s)
    (hφ : ContDiffAt ℝ 2 φ (γ t)) (v : E) :
    HasDerivAt (fun r ↦ fderiv ℝ φ (γ r) v)
      ((-lam) * (fderiv ℝ φ (γ t) v - fderiv ℝ φ q v)) t := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ φ) (γ t) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf : HasDerivAt (fun r ↦ fderiv ℝ φ (γ r)) (fderiv ℝ (fderiv ℝ φ) (γ t) (deriv γ t)) t :=
    HasFDerivAt.comp_hasDerivAt t hd1.hasFDerivAt
      (hasHessianGradFlow_differentiableAt hflow ht).hasDerivAt
  have hode := hasHessianGradFlow_apply hflow ht v; rw [hessMetric_def] at hode
  simpa only [map_zero, add_zero, hode] using hdf.clm_apply (hasDerivAt_const t v)

/-- **Theorem 1: Newton's Law of Cooling from Hessian gradient flow** (`Eq. (1)`). -/
theorem newton_law_of_cooling_of_gradFlow {U : E → ℝ} {q : E} {lam : ℝ} {γ : ℝ → E}
    {s : Set ℝ} (hflow : HasHessianGradFlow U q lam γ s) {t : ℝ} (ht : t ∈ s)
    (hU : ContDiffAt ℝ 2 U (γ t)) (e₀ : E) :
    HasDerivAt (fun r ↦ fderiv ℝ U (γ r) e₀)
      ((-lam) * (fderiv ℝ U (γ t) e₀ - fderiv ℝ U q e₀)) t :=
  dualCoord_ode_of_hessGradFlow hflow ht hU e₀

/-- Riemannian gradient flow form of Theorem 1 on a finite-dimensional space. -/
theorem newton_law_of_cooling_of_riemannianGradFlow
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞ω} {U : F → ℝ} (hg : ContDiff ℝ n (fun x : F ↦ fderiv ℝ (fderiv ℝ U) x))
    (symm : ∀ x v w, fderiv ℝ (fderiv ℝ U) x v w = fderiv ℝ (fderiv ℝ U) x w v)
    (hcoerc : ∀ x, IsCoercive (fderiv ℝ (fderiv ℝ U) x))
    {q : F} {lam : ℝ} {γ : ℝ → F} {t : ℝ}
    (hU : ContDiffAt ℝ 2 U (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (hflow :
      let : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
        ⟨(TauCeti.coerciveRiemannianMetric (fun x ↦ fderiv ℝ (fderiv ℝ U) x)
          hg symm hcoerc).toRiemannianMetric⟩
      curveVelocity 𝓘(ℝ, F) γ t =
        (-lam) • mgradient 𝓘(ℝ, F) (fun p ↦ bregmanDivergence U p q) (γ t))
    (e₀ : F) :
    HasDerivAt (fun r ↦ fderiv ℝ U (γ r) e₀)
      ((-lam) * (fderiv ℝ U (γ t) e₀ - fderiv ℝ U q e₀)) t :=
  dualCoord_ode_of_hessGradFlow (s := {t}) (fun _ hr ↦ by rcases hr with rfl; exact ⟨hγ,
    (coerciveMetric_mgradient_bregman_iff hg symm hcoerc
      (hU.differentiableAt (by norm_num))).mp hflow⟩) rfl hU e₀

/-- **`∇*`-pregeodesic identity in metric pairing form** (`Eq. (9)`). -/
theorem hessMetric_hessGradFlow_pregeodesic {φ : E → ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {q : E} {lam : ℝ} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hflow : HasHessianGradFlow φ q lam γ s) (hs : s ∈ 𝓝 t)
    (hφ : ContDiffAt ℝ 3 φ (γ t)) (hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t)
    (hgInv : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ t) (gInv (γ t) α) v = α v) (v : E) :
    hessMetric φ (γ t)
      (deriv (deriv γ) t + gInv (γ t) (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (γ t) (deriv γ t)
        (deriv γ t))) v = hessMetric φ (γ t) ((-lam) • deriv γ t) v := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) (γ t) :=
    ((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlhs : HasDerivAt (fun r ↦ hessMetric φ (γ r) (deriv γ r) v)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (γ t) (deriv γ t) (deriv γ t) v +
        hessMetric φ (γ t) (deriv (deriv γ) t) v) t := by
    have hclm := ((hd2.hasFDerivAt.comp_hasDerivAt t
      (hasHessianGradFlow_differentiableAt hflow ht).hasDerivAt).clm_apply hγ2).clm_apply
      (hasDerivAt_const t v)
    change HasDerivAt (fun r ↦ fderiv ℝ (fderiv ℝ φ) (γ r) (deriv γ r) v) _ t at hclm
    simp_rw [← hessMetric_def] at hclm
    simpa only [hessMetric_def, Function.comp_apply, add_apply, map_zero, add_zero] using hclm
  have hrhs : HasDerivAt (fun r ↦ (-lam) * (fderiv ℝ φ (γ r) v - fderiv ℝ φ q v))
      ((-lam) * hessMetric φ (γ t) (deriv γ t) v) t := by
    have hsc := ((dualCoord_ode_of_hessGradFlow hflow ht (hφ.of_le (by norm_num)) v).sub_const
      (fderiv ℝ φ q v)).const_mul (-lam)
    rwa [← hasHessianGradFlow_apply hflow ht v] at hsc
  have heq := (hlhs.congr_of_eventuallyEq (Filter.Eventually.mono hs fun r hr ↦
    (hasHessianGradFlow_apply hflow hr v).symm)).unique hrhs
  conv_lhs => rw [hessMetric_def, map_add, add_apply, ← hessMetric_def, ← hessMetric_def, hgInv]
  conv_rhs => rw [hessMetric_def, map_smul, smul_apply, smul_eq_mul, ← hessMetric_def]
  linarith

/-- **`∇*`-pregeodesic equation** (`Eq. (9)`):
`γ̈ t + g⁻¹(D³φ(γ t)(γ̇ t, γ̇ t, ·)) = -λ γ̇ t`. -/
theorem hessGradFlow_pregeodesic {φ : E → ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {q : E} {lam : ℝ} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hflow : HasHessianGradFlow φ q lam γ s) (hs : s ∈ 𝓝 t)
    (hφ : ContDiffAt ℝ 3 φ (γ t)) (hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t)
    (hgInv : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ t) (gInv (γ t) α) v = α v)
    (hnondeg : ∀ w : E, (∀ v : E, hessMetric φ (γ t) w v = 0) → w = 0) :
    deriv (deriv γ) t + gInv (γ t) (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (γ t) (deriv γ t)
        (deriv γ t)) = (-lam) • deriv γ t := by
  refine eq_of_sub_eq_zero (hnondeg _ fun v ↦ ?_)
  have hpre := hessMetric_hessGradFlow_pregeodesic hflow hs hφ hγ2 hgInv v
  rw [hessMetric_def, map_sub, sub_apply, ← hessMetric_def, ← hessMetric_def, hpre, sub_self]

/-- Thermodynamic availability divergence `D*_q(p) = D_U(p ‖ q)` (`Eq. (10)`). -/
noncomputable abbrev thermodynamicAvail (U : E → ℝ) (q p : E) : ℝ :=
  bregmanDivergence U p q

/-- **Availability coordinate expansion** (`Eq. (10)`). -/
theorem thermodynamicAvail_eq {n : ℕ} (U : E → ℝ) (q p : E)
    (e₀ : E) (e : Fin n → E) (S : ℝ) (θ : Fin n → ℝ)
    (hp : p = S • e₀ + ∑ k : Fin n, θ k • e k) :
    thermodynamicAvail U q p =
      U p + legendrePot U q - fderiv ℝ U q e₀ * S -
        ∑ k : Fin n, fderiv ℝ U q (e k) * θ k := by
  rw [thermodynamicAvail, bregmanDivergence_eq_add_legendrePot, hp, map_add, map_smul, map_sum,
    smul_eq_mul]
  simp only [map_smul, smul_eq_mul, mul_comm _ (fderiv ℝ U q _)]; ring

/-- Availability coordinate expansion on `Fin (n + 1) → ℝ`. -/
theorem thermodynamicAvail_eq_pi {n : ℕ} (U : (Fin (n + 1) → ℝ) → ℝ) (q p : Fin (n + 1) → ℝ) :
    thermodynamicAvail U q p =
      U p + legendrePot U q - fderiv ℝ U q (Pi.single 0 1) * p 0 -
        ∑ k : Fin n, fderiv ℝ U q (Pi.single k.succ 1) * p k.succ := by
  refine thermodynamicAvail_eq U q p (Pi.single 0 1) (fun k ↦ Pi.single k.succ 1) (p 0)
    (fun k ↦ p k.succ) (funext fun i ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [Pi.single_apply]

section ThermodynamicCoordinateInversion

open ProbabilityTheory

/-- Coordinate map `(u, θ¹,…,θⁿ) ↦ (-φ(u, θ), θ¹,…,θⁿ) = (S, θ¹,…,θⁿ)` converting
energy-expectation coordinates `m : Fin (n + 1) → ℝ` into entropy coordinates `(S, θ)` under
`φ = -S`. -/
noncomputable def toEntropyCoord {n : ℕ} (φ : (Fin (n + 1) → ℝ) → ℝ)
    (m : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (-φ m) (fun k ↦ m k.succ)

/-- Definitional unfolding of `toEntropyCoord`. -/
theorem toEntropyCoord_def {n : ℕ} (φ : (Fin (n + 1) → ℝ) → ℝ) (m : Fin (n + 1) → ℝ) :
    toEntropyCoord φ m = Fin.cons (-φ m) (fun k ↦ m k.succ) := by
  rw [toEntropyCoord]

/-- Zeroth coordinate of `toEntropyCoord φ m` is entropy `S = -φ m`. -/
@[simp]
theorem toEntropyCoord_zero {n : ℕ} (φ : (Fin (n + 1) → ℝ) → ℝ) (m : Fin (n + 1) → ℝ) :
    toEntropyCoord φ m 0 = -φ m := by
  rw [toEntropyCoord_def, Fin.cons_zero]

/-- Succ-indexed coordinates of `toEntropyCoord φ m` preserve `m k.succ`. -/
@[simp]
theorem toEntropyCoord_succ {n : ℕ} (φ : (Fin (n + 1) → ℝ) → ℝ) (m : Fin (n + 1) → ℝ)
    (k : Fin n) :
    toEntropyCoord φ m k.succ = m k.succ := by
  rw [toEntropyCoord_def, Fin.cons_succ]

private lemma pi_expand_basis {n : ℕ} (w : Fin (n + 1) → ℝ) :
    w = w 0 • Pi.single (0 : Fin (n + 1)) (1 : ℝ) +
      ∑ k : Fin n, w k.succ • Pi.single k.succ (1 : ℝ) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [Pi.single_apply]

/-- **First-Law coordinate inversion and availability scaling** (`arXiv:2402.14267v1`,
Eqs. `(10)`–`(11)`, `drafta.tex:300–330`): given a negentropy potential `φ(u, θ) = -S(u, θ)`
with `dφ(m₂) = ∑ j, η₂ j dθ_j` and an internal energy potential `U(S, θ)` inverting the `0`-th
coordinate locally near `m₂` (`U (-φ(u, θ), θ) = u` near `m₂` and at `m₁`), the equilibrium First
Law holds (`∂_S U = -(η₂ 0)⁻¹ = T_q`, `∂_{θ_k} U = T_q η₂ (k+1)`), and the thermodynamic
availability equals `D_U((S₁, θ₁) ‖ (S₂, θ₂)) = T_q * D_φ(m₁ ‖ m₂)`. -/
theorem avail_eq_temp_mul_bregmanDivergence_of_entropyInv {n : ℕ}
    {φ U : (Fin (n + 1) → ℝ) → ℝ} {m₁ m₂ η₂ : Fin (n + 1) → ℝ} (hη₂0 : η₂ 0 ≠ 0)
    (hφ₂ : HasFDerivAt φ
      (∑ j : Fin (n + 1), η₂ j • (ContinuousLinearMap.proj j : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) m₂)
    (hU : DifferentiableAt ℝ U (toEntropyCoord φ m₂))
    (hinv₁ : U (toEntropyCoord φ m₁) = m₁ 0)
    (hinv_nhds : ∀ᶠ m in 𝓝 m₂, U (toEntropyCoord φ m) = m 0) :
    let q := toEntropyCoord φ m₂
    let p := toEntropyCoord φ m₁
    fderiv ℝ U q (Pi.single 0 1) = -(η₂ 0)⁻¹ ∧
      (∀ k : Fin n, fderiv ℝ U q (Pi.single k.succ 1) = (-(η₂ 0)⁻¹) * η₂ k.succ) ∧
      thermodynamicAvail U q p = (-(η₂ 0)⁻¹) * bregmanDivergence φ m₁ m₂ := by
  let q : Fin (n + 1) → ℝ := toEntropyCoord φ m₂
  let p : Fin (n + 1) → ℝ := toEntropyCoord φ m₁
  let Dφ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (n + 1), η₂ j • (ContinuousLinearMap.proj j : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
  let Df : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases (-Dφ)
      (fun k ↦ (ContinuousLinearMap.proj k.succ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)))
  have hToEnt : HasFDerivAt (toEntropyCoord φ) Df m₂ := by
    rw [show toEntropyCoord φ = fun m j ↦ toEntropyCoord φ m j from rfl]
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    induction j using Fin.cases with
    | zero =>
      change HasFDerivAt (fun m ↦ -φ m) (-Dφ) m₂
      exact hφ₂.fun_neg
    | succ k =>
      change HasFDerivAt (fun m ↦ m k.succ) (ContinuousLinearMap.proj k.succ) m₂
      exact (ContinuousLinearMap.proj k.succ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun m ↦ U (toEntropyCoord φ m))
      ((fderiv ℝ U q).comp Df) m₂ := hU.hasFDerivAt.comp m₂ hToEnt
  have hproj0 : HasFDerivAt (fun m : Fin (n + 1) → ℝ ↦ m 0)
      (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) m₂ :=
    (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hL_eq : (fderiv ℝ U q).comp Df =
      (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :=
    (hcomp.congr_of_eventuallyEq (hinv_nhds.mono fun _ h ↦ h.symm)).unique hproj0
  have hDf0 : Df (Pi.single 0 1) = (-η₂ 0) • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
    ext i
    induction i using Fin.cases with
    | zero =>
      simp [Df, Dφ, Fin.cases_zero, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply]
    | succ k =>
      simp [Df, Fin.cases_succ, ContinuousLinearMap.proj_apply, Fin.succ_ne_zero]
  have hT_eq : fderiv ℝ U q (Pi.single 0 1) = -(η₂ 0)⁻¹ := by
    have h1 := congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1)) hL_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, hDf0, map_smul, smul_eq_mul] at h1
    have h2 : (-η₂ 0) * fderiv ℝ U q (Pi.single 0 1) = 1 := h1
    rw [show -(η₂ 0)⁻¹ = (-η₂ 0)⁻¹ by ring]
    exact eq_inv_of_mul_eq_one_right h2
  have hDfk : ∀ k : Fin n,
      Df (Pi.single k.succ 1) = (-η₂ k.succ) • Pi.single (0 : Fin (n + 1)) (1 : ℝ) +
        Pi.single k.succ (1 : ℝ) := fun k ↦ by
    ext i
    induction i using Fin.cases with
    | zero =>
      simp [Df, Dφ, Fin.cases_zero, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, (Fin.succ_ne_zero k).symm]
    | succ j =>
      simp [Df, Fin.cases_succ, ContinuousLinearMap.proj_apply, Pi.single_apply,
        Fin.succ_ne_zero]
  have hα_eq : ∀ k : Fin n, fderiv ℝ U q (Pi.single k.succ 1) = (-(η₂ 0)⁻¹) * η₂ k.succ :=
    fun k ↦ by
      have hk := congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k.succ 1)) hL_eq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        hDfk k, map_add, map_smul, smul_eq_mul, hT_eq, Pi.single_apply,
        (Fin.succ_ne_zero k).symm, ↓reduceIte] at hk
      linarith
  refine ⟨hT_eq, hα_eq, ?_⟩
  have hinv₂ : U q = m₂ 0 := hinv_nhds.self_of_nhds
  have hdiff_sub : p - q = (-(φ m₁ - φ m₂)) • Pi.single (0 : Fin (n + 1)) (1 : ℝ) +
      ∑ k : Fin n, (m₁ k.succ - m₂ k.succ) • Pi.single k.succ (1 : ℝ) := by
    rw [pi_expand_basis (p - q)]
    simp only [p, q, Pi.sub_apply, toEntropyCoord_zero, toEntropyCoord_succ]
    rw [show -(φ m₁) - -(φ m₂) = -(φ m₁ - φ m₂) by ring]
  rw [thermodynamicAvail, bregmanDivergence_def, hinv₁, hinv₂, hdiff_sub, map_add, map_smul,
    map_sum, hT_eq]
  simp_rw [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun k _ ↦ by rw [hα_eq k])]
  rw [hφ₂.bregmanDivergence_eq m₁]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  have h1 : m₁ 0 - m₂ 0 = (-(η₂ 0)⁻¹) * -(η₂ 0 * (m₁ 0 - m₂ 0)) := by
    field_simp [hη₂0]
  have hsum : ∑ k : Fin n, (m₁ k.succ - m₂ k.succ) * (-(η₂ 0)⁻¹ * η₂ k.succ) =
      -(η₂ 0)⁻¹ * ∑ k : Fin n, η₂ k.succ * (m₁ k.succ - m₂ k.succ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, h1]
  field_simp [hη₂0]
  ring

/-- **Availability proportionality to general `InformationTheory.klDiv`**
(`arXiv:2402.14267v1`, Eq. `(10)` and `drafta.tex:329`: `D*_q(p) = T_q D_KL(p ‖ q)`):
for any minimal exponential family on `[MeasurableSpace 𝒳]` with energy observable `F x 0` and
conjugate negative entropy `φ = gibbsNegEntropy μ a F Ω`, an internal energy `U(S, θ)` inverting
the `0`-th coordinate locally near `m(η₂)` satisfies `T_q = ∂_S U|_q = -(η₂ 0)⁻¹` and
`thermodynamicAvail U q p = T_q * (InformationTheory.klDiv P₁ P₂).toReal`. -/
theorem gibbs_avail_eq_temp_mul_klDiv {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {F : 𝒳 → Fin (n + 1) → ℝ} (hF : Measurable F) {Ω : Set (Fin (n + 1) → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a F)
    (hmin : IsMinimalExpFamily μ a F Ω) {η₁ η₂ : Fin (n + 1) → ℝ}
    (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω) (hη₂0 : η₂ 0 ≠ 0) {U : (Fin (n + 1) → ℝ) → ℝ}
    (hU : DifferentiableAt ℝ U
      (toEntropyCoord (gibbsNegEntropy μ a F Ω) (expFamilyMeanParam μ a F η₂)))
    (hinv₁ : U (toEntropyCoord (gibbsNegEntropy μ a F Ω) (expFamilyMeanParam μ a F η₁)) =
      expFamilyMeanParam μ a F η₁ 0)
    (hinv_nhds : ∀ᶠ m in 𝓝 (expFamilyMeanParam μ a F η₂),
      U (toEntropyCoord (gibbsNegEntropy μ a F Ω) m) = m 0) :
    let φ := gibbsNegEntropy μ a F Ω
    let q := toEntropyCoord φ (expFamilyMeanParam μ a F η₂)
    let p := toEntropyCoord φ (expFamilyMeanParam μ a F η₁)
    fderiv ℝ U q (Pi.single 0 1) = -(η₂ 0)⁻¹ ∧
      thermodynamicAvail U q p = (-(η₂ 0)⁻¹) *
        (InformationTheory.klDiv (expFamilyMeasure μ a F η₁)
          (expFamilyMeasure μ a F η₂)).toReal := by
  have hres := avail_eq_temp_mul_bregmanDivergence_of_entropyInv hη₂0
    (hasFDerivAt_gibbsNegEntropy ha_meas ha_nn hF hΩ hΩ_conv hΩ_sub hmin hη₂)
    hU hinv₁ hinv_nhds
  refine ⟨hres.1, ?_⟩
  rw [hres.2.2, bregmanDivergence_gibbsNegEntropy_eq_klDiv ha_meas ha_nn hF hΩ hΩ_conv hΩ_sub
    hmin hη₁ hη₂]

/-- Finite-state specialization of `gibbs_avail_eq_temp_mul_klDiv` to
`InformationTheory.discreteKLDiv`. -/
theorem gibbs_avail_eq_temp_mul_discreteKLDiv {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (F : ι → Fin (n + 1) → ℝ)
    (hmin : IsMinimalExpFamily Measure.count w F Set.univ)
    {η₁ η₂ : Fin (n + 1) → ℝ} (hη₂0 : η₂ 0 ≠ 0) {U : (Fin (n + 1) → ℝ) → ℝ}
    (hU : DifferentiableAt ℝ U
      (toEntropyCoord (gibbsNegEntropy Measure.count w F Set.univ)
        (expFamilyMeanParam Measure.count w F η₂)))
    (hinv₁ : U (toEntropyCoord (gibbsNegEntropy Measure.count w F Set.univ)
        (expFamilyMeanParam Measure.count w F η₁)) =
      expFamilyMeanParam Measure.count w F η₁ 0)
    (hinv_nhds : ∀ᶠ m in 𝓝 (expFamilyMeanParam Measure.count w F η₂),
      U (toEntropyCoord (gibbsNegEntropy Measure.count w F Set.univ) m) = m 0) :
    let φ := gibbsNegEntropy Measure.count w F Set.univ
    let q := toEntropyCoord φ (expFamilyMeanParam Measure.count w F η₂)
    let p := toEntropyCoord φ (expFamilyMeanParam Measure.count w F η₁)
    fderiv ℝ U q (Pi.single 0 1) = -(η₂ 0)⁻¹ ∧
      thermodynamicAvail U q p = (-(η₂ 0)⁻¹) *
        InformationTheory.discreteKLDiv
          (expFamilyPDFReal Measure.count w F η₁) (expFamilyPDFReal Measure.count w F η₂) := by
  have ha_meas : Measurable w := measurable_of_countable w
  have ha_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw x).le
  have hF : Measurable F := measurable_of_countable F
  have hdom : (Set.univ : Set (Fin (n + 1) → ℝ)) ⊆ naturalParamDomain Measure.count w F :=
    fun η _ ↦ by
      refine ⟨Integrable.of_finite, ?_⟩
      rw [partitionFn_apply, integral_fintype Integrable.of_finite]
      simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      exact Finset.sum_pos (fun x _ ↦ mul_pos (hw x) (Real.exp_pos _)) Finset.univ_nonempty
  have hres := avail_eq_temp_mul_bregmanDivergence_of_entropyInv hη₂0
    (hasFDerivAt_gibbsNegEntropy ha_meas ha_nn hF isOpen_univ convex_univ hdom hmin
      (Set.mem_univ η₂))
    hU hinv₁ hinv_nhds
  refine ⟨hres.1, ?_⟩
  rw [hres.2.2, bregmanDivergence_gibbsNegEntropy_eq_bregmanDivergence_logPartition ha_meas ha_nn
      hF isOpen_univ convex_univ hdom hmin (Set.mem_univ η₁) (Set.mem_univ η₂),
    expFamily_bregmanDivergence_eq_discreteKLDiv hw F η₁ η₂]

end ThermodynamicCoordinateInversion

end DuallyFlatGradientFlow

section NonVacuityWitness

private noncomputable def quadMetricFormR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

private lemma hasFDerivAt_quadPotR (x : ℝ) :
    HasFDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (x • ContinuousLinearMap.id ℝ ℝ) x := by
  refine ((hasDerivAt_pow 2 x).mul_const (2⁻¹ : ℝ)).hasFDerivAt.congr_fderiv ?_; ext; simp; ring

private lemma hasFDerivAt_fderiv_quadPotR (x : ℝ) :
    HasFDerivAt (fderiv ℝ (fun y : ℝ ↦ y ^ 2 / 2)) quadMetricFormR x := by
  rw [show fderiv ℝ (fun y : ℝ ↦ y ^ 2 / 2) = fun y : ℝ ↦ y • ContinuousLinearMap.id ℝ ℝ from
    funext fun y ↦ (hasFDerivAt_quadPotR y).fderiv]
  exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)

private lemma quadMetric_symm (_ : ℝ) (v w : ℝ) : quadMetricFormR v w = quadMetricFormR w v := by
  simp [quadMetricFormR, mul_comm]

private lemma quadMetric_coerc (_ : ℝ) :
    IsCoercive (quadMetricFormR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  ⟨1, zero_lt_one, fun v ↦ by simp [quadMetricFormR, Real.norm_eq_abs, ← sq, sq_abs]⟩

/-- Non-vacuity witness on `ℝ` with potential `φ(x) = x² / 2` and curve `γ(t) = exp(-t)`. -/
theorem quadPot_gradFlow_witness :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let γ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    HasHessianGradFlow φ 0 1 γ Set.univ ∧
      (∀ t : ℝ, HasDerivAt (fun r ↦ fderiv ℝ φ (γ r) 1)
        ((-1) * (fderiv ℝ φ (γ t) 1 - fderiv ℝ φ 0 1)) t) ∧
      (∀ t : ℝ, deriv (deriv γ) t = (-1 : ℝ) • deriv γ t) ∧
      (∃ (hg : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : ℝ ↦ fderiv ℝ (fderiv ℝ φ) x))
         (symm : ∀ x v w, fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v)
         (hcoerc : ∀ x, IsCoercive (fderiv ℝ (fderiv ℝ φ) x)),
        let : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
          ⟨(TauCeti.coerciveRiemannianMetric (fun x ↦ fderiv ℝ (fderiv ℝ φ) x)
            hg symm hcoerc).toRiemannianMetric⟩
        ((Manifold.pathELength 𝓘(ℝ, ℝ) γ 0 1).toReal) ^ 2 / (1 * 1) ≤
          bregmanDivergence φ (γ 0) 0 - bregmanDivergence φ (γ 1) 0) := by
  dsimp only
  set φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2; set γ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt γ (-γ t) t := fun t ↦
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by simp [γ])
  have h2d : fderiv ℝ (fderiv ℝ φ) = fun _ ↦ quadMetricFormR :=
    funext fun x ↦ (hasFDerivAt_fderiv_quadPotR x).fderiv
  have hflow : HasHessianGradFlow φ 0 1 γ Set.univ := fun t _ ↦ ⟨(hderiv t).differentiableAt,
    fun v ↦ by rw [hessMetric_def, h2d, (hasFDerivAt_quadPotR _).fderiv,
      (hasFDerivAt_quadPotR _).fderiv, (hderiv t).deriv]; simp [quadMetricFormR, γ]⟩
  have hcd : ContDiff ℝ 3 φ := (contDiff_id.pow 2).div_const 2
  have hg : ContDiff ℝ (⊤ : ℕ∞ω) (fderiv ℝ (fderiv ℝ φ)) := by rw [h2d]; exact contDiff_const
  have hsymm : ∀ x v w, fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v :=
    fun x v w ↦ by rw [h2d]; exact quadMetric_symm x v w
  have hcoerc : ∀ x, IsCoercive (fderiv ℝ (fderiv ℝ φ) x) := fun x ↦ by
    rw [h2d]; exact quadMetric_coerc x
  refine ⟨hflow, fun t ↦ newton_law_of_cooling_of_gradFlow hflow (Set.mem_univ t)
      (hcd.of_le (by norm_num)).contDiffAt 1, ?_, hg, hsymm, hcoerc, ?_⟩
  · intro t
    have hd2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t := by
      have h : HasDerivAt (fun r ↦ -γ r) (-(-γ t)) t := (hderiv t).neg
      rw [show (fun r ↦ -γ r) = deriv γ from funext fun r ↦ (hderiv r).deriv.symm] at h
      simpa only [h.deriv] using h
    have hpre := hessGradFlow_pregeodesic hflow Filter.univ_mem hcd.contDiffAt hd2
      (gInv := fun _ α ↦ α 1) (fun α v ↦ by
        rw [hessMetric_def, h2d]
        simpa [quadMetricFormR, smul_eq_mul, mul_comm] using (α.map_smul v 1).symm)
      (fun w hw ↦ by
        have h0 := hw 1; rw [hessMetric_def, h2d] at h0; simpa [quadMetricFormR] using h0)
    have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (γ t) = 0 := by
      rw [h2d]; exact fderiv_const_apply _
    simpa only [h3, zero_apply, map_zero, add_zero] using hpre
  · let : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(TauCeti.coerciveRiemannianMetric (fun x ↦ fderiv ℝ (fderiv ℝ φ) x)
        hg hsymm hcoerc).toRiemannianMetric⟩
    have hD_cd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 (fun p ↦ bregmanDivergence φ p 0) := by
      simp_rw [bregmanDivergence_eq_add_legendrePot]
      exact (((hcd.of_le (by norm_num)).add contDiff_const).sub
        (fderiv ℝ φ 0).contDiff).contMDiff
    exact tur_availability_bound_of_contMDiff zero_lt_one zero_lt_one hD_cd
      contDiff_id.neg.exp.contMDiff.contMDiffOn (fun r _ ↦
        (coerciveMetric_mgradient_bregman_iff hg hsymm hcoerc
          (hcd.differentiable (by norm_num) (γ r))).mpr
          (hasHessianGradFlow_apply hflow (Set.mem_univ r)))

/-- Time-dependent non-vacuity witness for Corollary 1 (`horse_carrot_theorem_of_contMDiffOn`)
on `ℝ` with time-varying relaxation rate `λ(t) = t + 1`, driving equilibrium `q(t) = t + (t+1)⁻¹`,
and trajectory `γ(t) = t` over `[0, 1]`. -/
theorem horse_carrot_timeDep_witness :
    let D : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2 / 2
    let lam : ℝ → ℝ := fun t ↦ t + 1
    let q : ℝ → ℝ := fun t ↦ t + (t + 1)⁻¹
    let γ : ℝ → ℝ := fun t ↦ t
    lam 0 ≠ lam 1 ∧ q 0 ≠ q 1 ∧
      let g₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
      ∃ (hg : ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : ℝ ↦ g₀))
        (symm : ∀ (_ : ℝ) v w, g₀ v w = g₀ w v)
        (hcoerc : ∀ (_ : ℝ), IsCoercive g₀),
        let : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
          ⟨(TauCeti.coerciveRiemannianMetric (fun _ ↦ g₀)
            hg symm hcoerc).toRiemannianMetric⟩
        0 < timeDepDissipation 𝓘(ℝ, ℝ) D q γ 1 ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            curveVelocity 𝓘(ℝ, ℝ) γ t = (-lam t) • mgradient 𝓘(ℝ, ℝ) (fun x ↦ D x (q t)) (γ t)) ∧
          weightedRelaxTimeAvg 𝓘(ℝ, ℝ) lam γ 1 *
              ((Manifold.pathELength 𝓘(ℝ, ℝ) γ 0 1).toReal) ^ 2 / 1 ≤
            timeDepDissipation 𝓘(ℝ, ℝ) D q γ 1 := by
  dsimp only
  set D : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2 / 2
  set lam : ℝ → ℝ := fun t ↦ t + 1
  set q : ℝ → ℝ := fun t ↦ t + (t + 1)⁻¹
  set γ : ℝ → ℝ := fun t ↦ t
  have hg : ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : ℝ ↦ quadMetricFormR) := contDiff_const
  refine ⟨by norm_num [lam], by norm_num [q], hg, quadMetric_symm, quadMetric_coerc, ?_⟩
  let gM := TauCeti.coerciveRiemannianMetric (fun _ ↦ quadMetricFormR)
    hg quadMetric_symm quadMetric_coerc
  let : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) := ⟨gM.toRiemannianMetric⟩
  have hD_fderiv : ∀ t x : ℝ,
      fderiv ℝ (fun y ↦ D y (q t)) x = (x - q t) • ContinuousLinearMap.id ℝ ℝ := fun t x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ (y - q t) ^ 2 / 2) (x - q t) x := by
      have h1 := ((hasDerivAt_id x).sub_const (q t)).pow 2
      simpa using h1.div_const 2
    refine ContinuousLinearMap.ext fun _ ↦ ?_
    rw [hd.hasFDerivAt.fderiv]; simp [smul_eq_mul, mul_comm]
  have hvel : ∀ t : ℝ, curveVelocity 𝓘(ℝ, ℝ) γ t = (1 : ℝ) := fun t ↦ by
    rw [curveVelocity_eq_deriv]; exact (hasDerivAt_id t).deriv
  have hmgrad : ∀ t ∈ Icc (0 : ℝ) 1,
      curveVelocity 𝓘(ℝ, ℝ) γ t = (-lam t) • mgradient 𝓘(ℝ, ℝ) (fun x ↦ D x (q t)) (γ t) :=
    fun t ht ↦ by
      have hlam_pos : 0 < lam t := by dsimp [lam]; linarith [ht.1]
      refine eq_of_sub_eq_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
      rw [inner_sub_left]
      have h_eq : ∀ v : TangentSpace 𝓘(ℝ, ℝ) (γ t),
          inner ℝ (curveVelocity 𝓘(ℝ, ℝ) γ t) v =
            inner ℝ ((-lam t) • mgradient 𝓘(ℝ, ℝ) (fun x ↦ D x (q t)) (γ t)) v := fun v ↦ by
        rw [real_inner_smul_left, inner_mgradient,
          TauCeti.mvfderiv_eq_fderiv_apply (fun x ↦ D x (q t)) (γ t) v]
        let vR : ℝ := v
        have hlhs : inner ℝ (curveVelocity 𝓘(ℝ, ℝ) γ t) v = vR := by
          refine (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle gM (γ t) _ v).trans
            ((TauCeti.coerciveRiemannianMetric_inner _ hg quadMetric_symm quadMetric_coerc
              (γ t) _ v).trans ?_)
          change quadMetricFormR (curveVelocity 𝓘(ℝ, ℝ) γ t) vR = vR
          rw [hvel t]; simp [quadMetricFormR]
        have hrhs : fderiv ℝ (fun x ↦ D x (q t)) (γ t) vR = (γ t - q t) * vR := by
          rw [hD_fderiv]; simp [smul_eq_mul]
        change inner ℝ (curveVelocity 𝓘(ℝ, ℝ) γ t) v =
          (-lam t) * fderiv ℝ (fun x ↦ D x (q t)) (γ t) vR
        rw [hlhs, hrhs]; dsimp [lam, q, γ]
        have hne : t + 1 ≠ 0 := hlam_pos.ne'
        field_simp [hne]; ring
      rw [h_eq, sub_self]
  have hcont_int : ContinuousOn (fun t ↦ -(mvfderiv 𝓘(ℝ, ℝ) (fun x ↦ D x (q t)) (γ t)
      (curveVelocity 𝓘(ℝ, ℝ) γ t))) (Icc (0 : ℝ) 1) := by
    have heq : EqOn (fun t ↦ -(mvfderiv 𝓘(ℝ, ℝ) (fun x ↦ D x (q t)) (γ t)
        (curveVelocity 𝓘(ℝ, ℝ) γ t))) (fun t ↦ (t + 1)⁻¹) (Icc (0 : ℝ) 1) := fun t _ ↦ by
      dsimp only
      rw [TauCeti.mvfderiv_eq_fderiv_apply, hvel t]
      change -(fderiv ℝ (fun x ↦ D x (q t)) (γ t) (1 : ℝ)) = (t + 1)⁻¹
      rw [hD_fderiv]; simp [smul_eq_mul, q, γ]
    exact (continuousOn_id.add continuousOn_const |>.inv₀ fun t ht ↦ by
      dsimp; linarith [ht.1]).congr heq
  have hdiss_pos : 0 < timeDepDissipation 𝓘(ℝ, ℝ) D q γ 1 := by
    rw [timeDepDissipation_def]
    refine intervalIntegral.integral_pos zero_lt_one hcont_int (fun t ht ↦ ?_) ⟨0, left_mem_Icc.mpr
      zero_le_one, ?_⟩
    · rw [TauCeti.mvfderiv_eq_fderiv_apply, hvel t]
      change 0 ≤ -(fderiv ℝ (fun x ↦ D x (q t)) (γ t) (1 : ℝ))
      rw [hD_fderiv]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        q, γ]
      rw [show -(t - (t + (t + 1)⁻¹)) = (t + 1)⁻¹ by ring]
      exact inv_nonneg.mpr (by linarith [ht.1])
    · rw [TauCeti.mvfderiv_eq_fderiv_apply, hvel 0]
      change 0 < -(fderiv ℝ (fun x ↦ D x (q 0)) (γ 0) (1 : ℝ))
      rw [hD_fderiv]; norm_num [q, γ]
  refine ⟨hdiss_pos, hmgrad, ?_⟩
  have hnorm_sq : ∀ t : ℝ, ‖curveVelocity 𝓘(ℝ, ℝ) γ t‖ ^ 2 = 1 := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq]
    refine (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle gM (γ t) _ _).trans
      ((TauCeti.coerciveRiemannianMetric_inner _ hg quadMetric_symm quadMetric_coerc
        (γ t) _ _).trans ?_)
    change quadMetricFormR (curveVelocity 𝓘(ℝ, ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ) γ t) = 1
    rw [hvel t]; simp [quadMetricFormR]
  have hvel_int : IntervalIntegrable (fun t ↦ ‖curveVelocity 𝓘(ℝ, ℝ) γ t‖ ^ 2) volume 0 1 := by
    simp_rw [hnorm_sq]; exact intervalIntegrable_const
  have hdiss_int : IntervalIntegrable
      (fun t ↦ (1 / lam t) * ‖curveVelocity 𝓘(ℝ, ℝ) γ t‖ ^ 2) volume 0 1 := by
    simp_rw [hnorm_sq, mul_one]
    exact (continuousOn_const.div (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ by dsimp [lam]; linarith [ht.1]).intervalIntegrable_of_Icc zero_le_one
  exact horse_carrot_theorem zero_lt_one (fun t ht ↦ by dsimp [lam]; linarith [ht.1])
    hmgrad hvel_int hdiss_int

/-- Continuous Lebesgue-measure Gibbs witness for `gibbs_avail_eq_temp_mul_klDiv` on `(0, ∞)`
with `a = indicator (Ioi 0) 1`, energy `F x 0 = x`, `Ω = {η | η 0 < 0}`, `U(S) = exp (S 0 - 1)`,
and states `η₁ = -1/2`, `η₂ = -1` (`T_q = 1`, `D_U = 1 * klDiv(P₁ ‖ P₂) = 1 - log 2 > 0`). -/
theorem boltzmannExp_gibbs_witness :
    let a : ℝ → ℝ := Set.indicator (Set.Ioi 0) 1
    let F : ℝ → Fin 1 → ℝ := fun x _ ↦ x
    let Ω : Set (Fin 1 → ℝ) := {η | η 0 < 0}
    let φ := gibbsNegEntropy volume a F Ω
    let U : (Fin 1 → ℝ) → ℝ := fun S ↦ Real.exp (S 0 - 1)
    let η₁ : Fin 1 → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    let η₂ : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
    let q := toEntropyCoord φ (ProbabilityTheory.expFamilyMeanParam volume a F η₂)
    let p := toEntropyCoord φ (ProbabilityTheory.expFamilyMeanParam volume a F η₁)
    ProbabilityTheory.IsMinimalExpFamily volume a F Ω ∧
      fderiv ℝ U q (Pi.single 0 1) = 1 ∧
      thermodynamicAvail U q p =
        1 * (InformationTheory.klDiv (ProbabilityTheory.expFamilyMeasure volume a F η₁)
          (ProbabilityTheory.expFamilyMeasure volume a F η₂)).toReal ∧
      0 < thermodynamicAvail U q p ∧
      thermodynamicAvail U q p = 1 - Real.log 2 := by
  dsimp only
  set a : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
  set F : ℝ → Fin 1 → ℝ := fun x _ ↦ x
  set Ω : Set (Fin 1 → ℝ) := {η : Fin 1 → ℝ | η 0 < 0}
  set φ := gibbsNegEntropy volume a F Ω
  set U : (Fin 1 → ℝ) → ℝ := fun S ↦ Real.exp (S 0 - 1)
  set η₁ : Fin 1 → ℝ := fun _ ↦ -(1 / 2 : ℝ)
  set η₂ : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
  have ha_meas : Measurable a := measurable_const.indicator measurableSet_Ioi
  have ha_nn : ∀ x, 0 ≤ a x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hF : Measurable F := Measurable.of_eval fun _ ↦ measurable_id
  have hΩ_open : IsOpen Ω := isOpen_lt (continuous_apply 0) continuous_const
  have hΩ_conv : Convex ℝ Ω := by
    intro η ha_mem η' hb_mem u v hu hv huv
    change u * η 0 + v * η' 0 < 0
    have hη : η 0 < 0 := ha_mem
    have hη' : η' 0 < 0 := hb_mem
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      rw [hv1]; nlinarith
    · linarith [mul_neg_of_pos_of_neg hu_pos hη, mul_nonpos_of_nonneg_of_nonpos hv hη'.le]
  have hint_eq : ∀ η : Fin 1 → ℝ, ProbabilityTheory.expFamilyIntegrand a F η =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (η 0 * x)) := fun η ↦ by
    funext x; dsimp [a, F]
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp [hx]
    · simp [hx]
  have hZ : ∀ η ∈ Ω,
      η ∈ ProbabilityTheory.naturalParamDomain volume a F ∧
        ProbabilityTheory.partitionFn volume a F η = -(η 0)⁻¹ ∧
        ProbabilityTheory.logPartition volume a F η = -Real.log (-(η 0)) := fun η hη ↦ by
    have hη0 : η 0 < 0 := hη
    have hint_on := integrableOn_exp_mul_Ioi (a := η 0) hη0 0
    have hint : Integrable (ProbabilityTheory.expFamilyIntegrand a F η) volume := by
      rw [hint_eq]; exact (integrable_indicator_iff measurableSet_Ioi).2 hint_on
    have hpart : ProbabilityTheory.partitionFn volume a F η = -(η 0)⁻¹ := by
      rw [ProbabilityTheory.partitionFn_apply, hint_eq, integral_indicator measurableSet_Ioi,
        integral_exp_mul_Ioi hη0 0, mul_zero, Real.exp_zero]; ring
    have hpos : 0 < ProbabilityTheory.partitionFn volume a F η := by
      rw [hpart]; exact neg_pos.mpr (inv_neg''.mpr hη0)
    have hlog : ProbabilityTheory.logPartition volume a F η = -Real.log (-(η 0)) := by
      rw [ProbabilityTheory.logPartition_apply, hpart, show -(η 0)⁻¹ = (-(η 0))⁻¹ by ring,
        Real.log_inv]
    exact ⟨⟨hint, hpos⟩, hpart, hlog⟩
  have hΩ_sub : Ω ⊆ ProbabilityTheory.naturalParamDomain volume a F := fun η hη ↦ (hZ η hη).1
  have hmean : ∀ η ∈ Ω,
      ProbabilityTheory.expFamilyMeanParam volume a F η = fun _ ↦ -(η 0)⁻¹ := fun η hη ↦ by
    have hη0 : η 0 < 0 := hη
    have hg : HasDerivAt (fun s : ℝ ↦ s • (fun _ : Fin 1 ↦ (1 : ℝ)))
        ((1 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ))) (η 0) :=
      (hasDerivAt_id (η 0)).smul_const (fun _ : Fin 1 ↦ (1 : ℝ))
    have hη_smul : (η 0) • (fun _ : Fin 1 ↦ (1 : ℝ)) = η :=
      funext fun j ↦ by rw [Fin.eq_zero j]; simp
    have hfd := (ProbabilityTheory.hasFDerivAt_logPartition ha_meas ha_nn hF hΩ_open hΩ_sub
      (by rwa [hη_smul] : (η 0) • (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Ω)) |>.comp_hasDerivAt (η 0) hg
    have hlog_eq : (fun s : ℝ ↦
        ProbabilityTheory.logPartition volume a F (s • (fun _ : Fin 1 ↦ (1 : ℝ)))) =ᶠ[𝓝 (η 0)]
        fun s ↦ -Real.log (-s) := by
      filter_upwards [Iio_mem_nhds hη0] with s hs
      have hs_smul : s • (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ s := funext fun _ ↦ by simp
      rw [hs_smul]
      exact (hZ (fun _ ↦ s) hs).2.2
    have hfd_log : HasDerivAt (fun s : ℝ ↦ -Real.log (-s)) (-(η 0)⁻¹) (η 0) := by
      have h1 := (Real.hasDerivAt_log (neg_ne_zero.mpr hη0.ne)).comp (η 0) (hasDerivAt_id _).neg
      refine h1.neg.congr_deriv ?_; field_simp [hη0.ne]
    have huniq := (hfd.congr_of_eventuallyEq hlog_eq.symm).unique hfd_log
    simp only [hη_smul, one_smul, smul_apply, ContinuousLinearMap.proj_apply,
      Fin.sum_univ_one, smul_eq_mul, mul_one] at huniq
    exact funext fun j ↦ by rw [Fin.eq_zero j, huniq]
  have hmin : ProbabilityTheory.IsMinimalExpFamily volume a F Ω := by
    intro η hη y ⟨c, hc⟩
    by_contra hy0
    have hy0' : y 0 ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
    have hprob := ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
    have h_ae_ne : ProbabilityTheory.expFamilyMeasure volume a F η {x : ℝ | y 0 * x ≠ c} = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [hc] with x hx
      simpa [F, Fin.sum_univ_one] using hx
    have h_ae_eq : ProbabilityTheory.expFamilyMeasure volume a F η {x : ℝ | y 0 * x = c} = 0 := by
      have hac : ProbabilityTheory.expFamilyMeasure volume a F η ≪ volume :=
        MeasureTheory.withDensity_absolutelyContinuous _ _
      have hsub : {x : ℝ | y 0 * x = c} ⊆ ({c / y 0} : Set ℝ) := fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx
        rw [Set.mem_singleton_iff]
        exact (eq_div_iff hy0').mpr (by linarith)
      exact measure_mono_null hsub (hac Real.volume_singleton)
    have huniv : ProbabilityTheory.expFamilyMeasure volume a F η Set.univ = 0 := by
      have hcov : (Set.univ : Set ℝ) = {x : ℝ | y 0 * x = c} ∪ {x : ℝ | y 0 * x ≠ c} := by
        ext x; simp [em]
      rw [hcov]
      exact measure_union_null h_ae_eq h_ae_ne
    exact one_ne_zero (hprob.measure_univ.symm.trans huniv)
  have hη₁ : η₁ ∈ Ω := by dsimp [Ω, η₁]; norm_num
  have hη₂ : η₂ ∈ Ω := by dsimp [Ω, η₂]; norm_num
  have hm₁ : ProbabilityTheory.expFamilyMeanParam volume a F η₁ = fun _ ↦ (2 : ℝ) := by
    rw [hmean η₁ hη₁]; ext; norm_num [η₁]
  have hm₂ : ProbabilityTheory.expFamilyMeanParam volume a F η₂ = fun _ ↦ (1 : ℝ) := by
    rw [hmean η₂ hη₂]; ext; norm_num [η₂]
  have hinv_pos : ∀ m : Fin 1 → ℝ, 0 < m 0 → U (toEntropyCoord φ m) = m 0 := fun m hm ↦ by
    let ηm : Fin 1 → ℝ := fun _ ↦ -(m 0)⁻¹
    have hηm : ηm ∈ Ω := neg_lt_zero.mpr (inv_pos.mpr hm)
    have hmean_m : ProbabilityTheory.expFamilyMeanParam volume a F ηm = m := by
      rw [hmean ηm hηm]; exact funext fun j ↦ by rw [Fin.eq_zero j]; simp [ηm]
    have hφ_m : φ m = -1 - Real.log (m 0) := by
      dsimp only [φ]
      rw [← hmean_m, gibbsNegEntropy_apply_meanParam ha_meas ha_nn hF hΩ_open hΩ_conv hΩ_sub hηm,
        hmean_m, (hZ ηm hηm).2.2, Fin.sum_univ_one]
      have h1 : ηm 0 * m 0 = -1 := by dsimp [ηm]; field_simp [hm.ne']
      have h2 : -Real.log (-ηm 0) = -Real.log (m 0)⁻¹ := by dsimp [ηm]; ring_nf
      rw [h1, h2, Real.log_inv]; ring
    dsimp [U]; rw [toEntropyCoord_zero, hφ_m, show -(-1 - Real.log (m 0)) - 1 = Real.log (m 0)
      by ring, Real.exp_log hm]
  have hU_diff : DifferentiableAt ℝ U
      (toEntropyCoord φ (ProbabilityTheory.expFamilyMeanParam volume a F η₂)) :=
    (Real.differentiable_exp.comp
      (((ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).differentiable).sub_const 1)) _
  have hinv₁ : U (toEntropyCoord φ (ProbabilityTheory.expFamilyMeanParam volume a F η₁)) =
      ProbabilityTheory.expFamilyMeanParam volume a F η₁ 0 := hinv_pos _ (by rw [hm₁]; norm_num)
  have hinv_nhds : ∀ᶠ m in 𝓝 (ProbabilityTheory.expFamilyMeanParam volume a F η₂),
      U (toEntropyCoord φ m) = m 0 := by
    have hopen : IsOpen {m : Fin 1 → ℝ | 0 < m 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hmem : ProbabilityTheory.expFamilyMeanParam volume a F η₂ ∈ {m : Fin 1 → ℝ | 0 < m 0} := by
      rw [hm₂]; norm_num
    filter_upwards [hopen.mem_nhds hmem] with m hm
    exact hinv_pos m hm
  have hgibbs := gibbs_avail_eq_temp_mul_klDiv ha_meas ha_nn hF hΩ_open hΩ_conv hΩ_sub hmin
    hη₁ hη₂ (by dsimp [η₂]; norm_num) hU_diff hinv₁ hinv_nhds
  have htemp : -(η₂ 0)⁻¹ = 1 := by dsimp [η₂]; norm_num
  have hkl_val : (InformationTheory.klDiv (ProbabilityTheory.expFamilyMeasure volume a F η₁)
      (ProbabilityTheory.expFamilyMeasure volume a F η₂)).toReal = 1 - Real.log 2 := by
    rw [← expFamily_bregmanDivergence_eq_klDiv ha_meas ha_nn hF hΩ_open hΩ_sub hη₁ (hΩ_sub hη₂),
      (ProbabilityTheory.hasFDerivAt_logPartition ha_meas ha_nn hF hΩ_open hΩ_sub
        hη₁).bregmanDivergence_eq,
      (hZ η₁ hη₁).2.2, (hZ η₂ hη₂).2.2]
    simp only [hm₁, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
      Fin.sum_univ_one, smul_eq_mul]
    simp only [η₁, η₂, neg_neg, Real.log_one, neg_zero]
    rw [one_div, Real.log_inv]; ring
  have hlog2_pos : 0 < 1 - Real.log 2 := by
    have : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    linarith [(Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr this]
  rw [htemp] at hgibbs
  refine ⟨hmin, hgibbs.1, hgibbs.2, ?_, ?_⟩
  · rw [hgibbs.2, hkl_val, one_mul]; exact hlog2_pos
  · rw [hgibbs.2, hkl_val, one_mul]

end NonVacuityWitness

end Papers.arxiv_2402_14267
