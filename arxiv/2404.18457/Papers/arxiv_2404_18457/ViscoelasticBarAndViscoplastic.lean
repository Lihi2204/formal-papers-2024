module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2404_18457.PeriodicOscillation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Longitudinal Motions of a Viscoelastic Bar and Viscoplastic Response

Formalization of Sections 3.2 and 3.3 of `arXiv:2404.18457` (Tzavaras):
- Section 3.2 (`longonev`, `sec:1dnonmon`): distributional weak solutions of the 1D viscoelastic
  bar with nonmonotone stress `σ(u)` and viscosity `μ / u`, universal uniform shear (`unifshear`),
  stationary Rankine–Hugoniot jump reduction (`sec7RH`), common total stress `S(t)` under
  (`condnonm`), periodic solution `(U, Y, V)` (`perU`, `perY`), rescaled sequence `(y_n, u_n, v_n)`
  (`exsoln3`) on `Q = (1, 2) × (-1, 1)`, all four weak-$\star$ / strong `L²` oscillation limits,
  canonical `MeasureTheory.IsYoungMeasure` characterization `ν = θ δ_{at} + (1 - θ) δ_{bt}`, and a
  concrete smooth nonmonotone witness exhibiting a strict Jensen gap.
- Section 3.3 (`viscopl`, `sec:mdvisco`): distributional weak solutions of the nonlinear
  viscoplastic system `u_t = v_x`, `v_t = ∂_x (σ(u, v_x))`, uniform shear, stationary
  Rankine–Hugoniot reduction (`sec7bRH`), periodic and rescaled oscillatory solutions under
  (`hypvp`) with the same weak-$\star$ / strong `L²` / Young-measure limits, and the power-law model
  `σ(p, q) = φ(p) q^m` (`m > 0`, `φ > 0`) with strict parabolicity `∂_q σ > 0` and an explicit
  smooth positive witness `φ`.
-/

public section

namespace Papers.arxiv_2404_18457

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Spacetime Test-Function Helpers on `(1, 2) × Ω` -/

private lemma bar_test_time_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ φ (t, x)) :=
  (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)

private lemma bar_test_space_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ ↦ φ (t, x)) :=
  (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)

private lemma bar_test_time_hasCompactSupport {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ)
    (x : ℝ) : HasCompactSupport (fun t : ℝ ↦ φ (t, x)) :=
  HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst) fun t ht ↦
    ⟨(t, x), subset_tsupport φ ht, rfl⟩

private lemma bar_test_space_hasCompactSupport {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ)
    (t : ℝ) : HasCompactSupport (fun x : ℝ ↦ φ (t, x)) :=
  HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd) fun x hx ↦
    ⟨(t, x), subset_tsupport φ hx, rfl⟩

private lemma bar_continuous_partial_t {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) := by
    ext p
    have hf : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
    exact (hf.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1)
      (hasDerivAt_const p.1 p.2))).deriv
  rw [heq]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma bar_continuous_partial_x {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) := by
    ext p
    have hf : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
    exact (hf.comp_hasDerivAt p.2 (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1)
      (hasDerivAt_id p.2))).deriv
  rw [heq]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma bar_hasCompactSupport_partial_t {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) := by
    ext p
    have hf : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
    exact (hf.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1)
      (hasDerivAt_const p.1 p.2))).deriv
  rw [heq]
  exact (hsupp.fderiv ℝ).mono fun p hp ↦ by
    intro h0
    exact hp (by simp [h0])

private lemma bar_hasCompactSupport_partial_x {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) := by
    ext p
    have hf : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
    exact (hf.comp_hasDerivAt p.2 (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1)
      (hasDerivAt_id p.2))).deriv
  rw [heq]
  exact (hsupp.fderiv ℝ).mono fun p hp ↦ by
    intro h0
    exact hp (by simp [h0])

private lemma bar_time_integral_eq {Ω : Set ℝ} {φ : ℝ × ℝ → ℝ}
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω) (f : ℝ → ℝ) (x : ℝ) :
    ∫ t in Ioo (1 : ℝ) 2, f t * φ (t, x) = ∫ t : ℝ, f t * φ (t, x) := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (1 : ℝ) 2
  · simp [ht]
  · have h0 : φ (t, x) = 0 := by
      by_contra hne
      exact ht (hsub (subset_tsupport φ hne)).1
    simp [ht, h0]

private lemma bar_time_deriv_integral_eq {Ω : Set ℝ} {φ : ℝ × ℝ → ℝ}
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω) (f : ℝ → ℝ) (x : ℝ) :
    ∫ t in Ioo (1 : ℝ) 2, f t * deriv (fun s ↦ φ (s, x)) t =
      ∫ t : ℝ, f t * deriv (fun s ↦ φ (s, x)) t := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (1 : ℝ) 2
  · simp [ht]
  · have h0 : deriv (fun s ↦ φ (s, x)) t = 0 := by
      have hnot : (t, x) ∉ tsupport φ := fun h ↦ ht (hsub h).1
      have hnhds : {s : ℝ | (s, x) ∈ (tsupport φ)ᶜ} ∈ 𝓝 t :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
      have hev : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hnhds] with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      simpa using hev.deriv_eq
    simp [ht, h0]

private lemma bar_space_integral_eq {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {φ : ℝ × ℝ → ℝ}
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω) (f : ℝ → ℝ) (t : ℝ) :
    ∫ x in Ω, f x * φ (t, x) = ∫ x : ℝ, f x * φ (t, x) := by
  rw [← integral_indicator hΩ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp [hx]
  · have h0 : φ (t, x) = 0 := by
      by_contra hne
      exact hx (hsub (subset_tsupport φ hne)).2
    simp [hx, h0]

private lemma bar_space_deriv_integral_eq {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {φ : ℝ × ℝ → ℝ}
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω) (f : ℝ → ℝ) (t : ℝ) :
    ∫ x in Ω, f x * deriv (fun y ↦ φ (t, y)) x =
      ∫ x : ℝ, f x * deriv (fun y ↦ φ (t, y)) x := by
  rw [← integral_indicator hΩ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp [hx]
  · have h0 : deriv (fun y ↦ φ (t, y)) x = 0 := by
      have hnot : (t, x) ∉ tsupport φ := fun h ↦ hx (hsub h).2
      have hnhds : {y : ℝ | (t, y) ∈ (tsupport φ)ᶜ} ∈ 𝓝 x :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
      have hev : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hnhds] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      simpa using hev.deriv_eq
    simp [hx, h0]

private lemma bar_ibp_1d_id {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ s : ℝ, s * deriv φ s = -∫ s : ℝ, φ s := by
  have h := integral_periodicPrimitive_mul_deriv (θ := 1 / 2) (by norm_num) (by norm_num)
    one_pos 1 1 hφ hsupp
  have hp : ∀ y : ℝ, periodicPrimitive (1 / 2) 1 1 y = y := by
    intro y
    rw [periodicPrimitive_apply]
    have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    split_ifs <;> [ (conv_rhs => rw [hy]); (conv_rhs => rw [hy]) ] <;> ring
  have hs : ∀ y : ℝ, periodicStep (1 / 2) 1 1 y = 1 := fun y ↦ by simp [periodicStep_apply]
  simpa only [one_mul, inv_one, hp, hs] using h

/-- Shared weak-solution engine for any 1D system `u_t = v_x`, `v_t = ∂_x (S(p))` with weak
derivative `vx = v_x`, whenever the total stress `S(t, x) = S₀(t)` depends only on `t` and is
continuous on `[1, 2]`. -/
private lemma periodic_kinematics_weak_eq {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {c : ℝ} (hc : 0 < c) (a b : ℝ)
    {S : ℝ × ℝ → ℝ} {S₀ : ℝ → ℝ} (hS_cont : ContinuousOn S₀ (Icc 1 2))
    (hS_eq : ∀ p ∈ Ioo (1 : ℝ) 2 ×ˢ Ω, S p = S₀ p.1)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω) :
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      ((periodicStep θ a b (c * p.2) * p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 -
        (c⁻¹ * periodicPrimitive θ a b (c * p.2)) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      ((c⁻¹ * periodicPrimitive θ a b (c * p.2)) * deriv (fun t ↦ φ (t, p.2)) p.1 -
        S p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      ((c⁻¹ * periodicPrimitive θ a b (c * p.2)) * deriv (fun x ↦ φ (p.1, x)) p.2 +
        periodicStep θ a b (c * p.2) * φ p) = 0) := by
  have hprod_swap : ∀ {f : ℝ × ℝ → ℝ},
      IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Ω) volume →
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, f p = ∫ x in Ω, ∫ t in Ioo (1 : ℝ) 2, f (t, x) := by
    intro f hf
    have hf' : IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Ω) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hf
    rw [Measure.volume_eq_prod, setIntegral_prod _ hf']
    exact integral_integral_swap (by rwa [Measure.prod_restrict])
  have hprod_ord : ∀ {f : ℝ × ℝ → ℝ},
      IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Ω) volume →
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, f p = ∫ t in Ioo (1 : ℝ) 2, ∫ x in Ω, f (t, x) := by
    intro f hf
    have hf' : IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Ω) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hf
    rw [Measure.volume_eq_prod, setIntegral_prod _ hf']
  have hprim_cont : Continuous (fun p : ℝ × ℝ ↦ c⁻¹ * periodicPrimitive θ a b (c * p.2)) :=
    continuous_const.mul ((continuous_periodicPrimitive (le_of_lt hθ0) (le_of_lt hθ1) a b).comp
      (continuous_const.mul continuous_snd))
  have hint_cont : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → HasCompactSupport g →
      IntegrableOn g (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    fun hg hgs ↦ (hg.integrable_of_hasCompactSupport hgs).integrableOn
  have hint_step : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → HasCompactSupport g →
      IntegrableOn (fun p : ℝ × ℝ ↦ periodicStep θ a b (c * p.2) * g p)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume := by
    intro g hg hgs
    have hgi := hint_cont hg hgs
    have hm : Measurable (fun p : ℝ × ℝ ↦ periodicStep θ a b (c * p.2)) :=
      (measurable_periodicStep θ a b).comp (measurable_const.mul measurable_snd)
    refine (hgi.norm.const_mul (max |a| |b|)).mono'
      (hm.aestronglyMeasurable.mul hgi.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (periodicStep _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (abs_periodicStep_le _ _ _ _) (norm_nonneg _)
  have hint_v_dx : IntegrableOn (fun p : ℝ × ℝ ↦
      (c⁻¹ * periodicPrimitive θ a b (c * p.2)) * deriv (fun x ↦ φ (p.1, x)) p.2)
      (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_cont (hprim_cont.mul (bar_continuous_partial_x hφ))
      (bar_hasCompactSupport_partial_x hφ hsupp).mul_left
  have hint_vx_φ : IntegrableOn (fun p : ℝ × ℝ ↦ periodicStep θ a b (c * p.2) * φ p)
      (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_step hφ.continuous hsupp
  have hint_grad : IntegrableOn (fun p : ℝ × ℝ ↦
      (c⁻¹ * periodicPrimitive θ a b (c * p.2)) * deriv (fun x ↦ φ (p.1, x)) p.2 +
        periodicStep θ a b (c * p.2) * φ p) (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_v_dx.add hint_vx_φ
  have hgrad : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, ((c⁻¹ * periodicPrimitive θ a b (c * p.2)) *
      deriv (fun x ↦ φ (p.1, x)) p.2 + periodicStep θ a b (c * p.2) * φ p) = 0 := by
    rw [hprod_ord hint_grad]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    have hi1 : IntegrableOn (fun x : ℝ ↦
        (c⁻¹ * periodicPrimitive θ a b (c * x)) * deriv (fun y ↦ φ (t, y)) x) Ω volume :=
      ((continuous_const.mul ((continuous_periodicPrimitive (le_of_lt hθ0) (le_of_lt hθ1) a b).comp
        (continuous_const.mul continuous_id))).mul
        ((bar_test_space_contDiff hφ t).continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        ((bar_test_space_hasCompactSupport hsupp t).deriv.mul_left) |>.integrableOn
    have hi2 : IntegrableOn (fun x : ℝ ↦ periodicStep θ a b (c * x) * φ (t, x)) Ω volume := by
      have hφt : Integrable (fun x ↦ φ (t, x)) volume :=
        (bar_test_space_contDiff hφ t).continuous.integrable_of_hasCompactSupport
          (bar_test_space_hasCompactSupport hsupp t)
      have h := integrable_mul_periodicStep hφt θ a b c
      exact (h.congr (.of_forall fun x ↦ by dsimp only; ring)).integrableOn
    rw [integral_add hi1 hi2,
      bar_space_deriv_integral_eq hΩ hsub (fun x ↦ c⁻¹ * periodicPrimitive θ a b (c * x)) t,
      bar_space_integral_eq hΩ hsub (fun x ↦ periodicStep θ a b (c * x)) t,
      integral_periodicPrimitive_mul_deriv hθ0 hθ1 hc a b (bar_test_space_contDiff hφ t)
        (bar_test_space_hasCompactSupport hsupp t),
      neg_add_cancel]
  refine ⟨?_, ?_, hgrad⟩
  · have hint_u_dt : IntegrableOn (fun p : ℝ × ℝ ↦
        (periodicStep θ a b (c * p.2) * p.1) * deriv (fun t ↦ φ (t, p.2)) p.1)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume := by
      have hrew : (fun p : ℝ × ℝ ↦
          (periodicStep θ a b (c * p.2) * p.1) * deriv (fun t ↦ φ (t, p.2)) p.1) =
          fun p ↦ periodicStep θ a b (c * p.2) * (p.1 * deriv (fun t ↦ φ (t, p.2)) p.1) := by
        ext p; ring
      rw [hrew]
      exact hint_step (continuous_fst.mul (bar_continuous_partial_t hφ))
        (bar_hasCompactSupport_partial_t hφ hsupp).mul_left
    have htime : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, (periodicStep θ a b (c * p.2) * p.1) *
          deriv (fun t ↦ φ (t, p.2)) p.1 =
        -∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, periodicStep θ a b (c * p.2) * φ p := by
      rw [hprod_swap hint_u_dt, hprod_swap hint_vx_φ, ← integral_neg]
      refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
      have h1 : ∫ t in Ioo (1 : ℝ) 2, (periodicStep θ a b (c * x) * t) *
            deriv (fun s ↦ φ (s, x)) t =
          periodicStep θ a b (c * x) * ∫ t : ℝ, t * deriv (fun s ↦ φ (s, x)) t := by
        rw [bar_time_deriv_integral_eq hsub (fun t ↦ periodicStep θ a b (c * x) * t) x]
        have hrew : (fun t : ℝ ↦ (periodicStep θ a b (c * x) * t) * deriv (fun s ↦ φ (s, x)) t) =
            fun t ↦ periodicStep θ a b (c * x) * (t * deriv (fun s ↦ φ (s, x)) t) := by
          ext t; ring
        rw [hrew, integral_const_mul]
      rw [h1, bar_time_integral_eq hsub (fun _ ↦ periodicStep θ a b (c * x)) x,
        integral_const_mul, bar_ibp_1d_id (bar_test_time_contDiff hφ x)
          (bar_test_time_hasCompactSupport hsupp x)]
      ring
    rw [integral_sub hint_u_dt hint_v_dx, htime]
    rw [integral_add hint_v_dx hint_vx_φ] at hgrad
    linarith
  · have hint_v_dt : IntegrableOn (fun p : ℝ × ℝ ↦
        (c⁻¹ * periodicPrimitive θ a b (c * p.2)) * deriv (fun t ↦ φ (t, p.2)) p.1)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
      hint_cont (hprim_cont.mul (bar_continuous_partial_t hφ))
        (bar_hasCompactSupport_partial_t hφ hsupp).mul_left
    have hv_zero : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, (c⁻¹ * periodicPrimitive θ a b (c * p.2)) *
        deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
      rw [hprod_swap hint_v_dt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      rw [bar_time_deriv_integral_eq hsub (fun _ ↦ c⁻¹ * periodicPrimitive θ a b (c * x)) x,
        integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport
          (bar_test_time_contDiff hφ x) (bar_test_time_hasCompactSupport hsupp x), mul_zero]
    have hS_rew : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, ((c⁻¹ * periodicPrimitive θ a b (c * p.2)) *
          deriv (fun t ↦ φ (t, p.2)) p.1 - S p * deriv (fun x ↦ φ (p.1, x)) p.2) =
        ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, ((c⁻¹ * periodicPrimitive θ a b (c * p.2)) *
          deriv (fun t ↦ φ (t, p.2)) p.1 - S₀ p.1 * deriv (fun x ↦ φ (p.1, x)) p.2) := by
      refine setIntegral_congr_fun (measurableSet_Ioo.prod hΩ) fun p hp ↦ ?_
      rw [hS_eq p hp]
    rw [hS_rew]
    have hint_S₀ : IntegrableOn (fun p : ℝ × ℝ ↦ S₀ p.1 * deriv (fun x ↦ φ (p.1, x)) p.2)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_cont
      have hdx := hint_cont (bar_continuous_partial_x hφ) (bar_hasCompactSupport_partial_x hφ hsupp)
      have hae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ S₀ p.1)
          (volume.restrict (Ioo (1 : ℝ) 2 ×ˢ Ω)) :=
        (hS_cont.comp continuous_fst.continuousOn
          (fun p (hp : p ∈ Ioo (1 : ℝ) 2 ×ˢ Ω) ↦ Ioo_subset_Icc_self hp.1)).aestronglyMeasurable
          (measurableSet_Ioo.prod hΩ)
      refine (hdx.norm.const_mul (max C 0)).mono' (hae.mul hdx.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod hΩ) fun p hp ↦ ?_
      rw [norm_mul, Real.norm_eq_abs (S₀ _)]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by simpa [Real.norm_eq_abs] using hC p.1 (Ioo_subset_Icc_self hp.1))
          (le_max_left _ _)) (norm_nonneg _)
    have hS₀_zero : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, S₀ p.1 * deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
      rw [hprod_ord hint_S₀]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      rw [bar_space_deriv_integral_eq hΩ hsub (fun _ ↦ S₀ t) t, integral_const_mul,
        integral_deriv_eq_zero_of_hasCompactSupport (bar_test_space_contDiff hφ t)
          (bar_test_space_hasCompactSupport hsupp t), mul_zero]
    rw [integral_sub hint_v_dt hint_S₀, hv_zero, hS₀_zero, sub_self]

/-! ### 2. Section 3.2: Longitudinal Motions of a Viscoelastic Bar -/

/-- Distributional weak solution predicate for the 1D viscoelastic bar (`longonev`) on
`(1, 2) × Ω`. -/
def IsViscoBarWeakSolOn (Ω : Set ℝ) (mu : ℝ) (sigma : ℝ → ℝ)
    (u v vx : ℝ × ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω →
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (u p * deriv (fun t ↦ φ (t, p.2)) p.1 - v p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (v p * deriv (fun t ↦ φ (t, p.2)) p.1 -
        (sigma (u p) + (mu / u p) * vx p) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (v p * deriv (fun x ↦ φ (p.1, x)) p.2 + vx p * φ p) = 0)

/-- Global weak solution predicate for (`longonev`) on `(1, 2) × ℝ`. -/
def IsViscoBarWeakSol (mu : ℝ) (sigma : ℝ → ℝ) (u v vx : ℝ × ℝ → ℝ) : Prop :=
  IsViscoBarWeakSolOn Set.univ mu sigma u v vx

@[simp] theorem isViscoBarWeakSolOn_iff (Ω : Set ℝ) (mu : ℝ) (sigma : ℝ → ℝ)
    (u v vx : ℝ × ℝ → ℝ) :
    IsViscoBarWeakSolOn Ω mu sigma u v vx ↔
      ∀ (φ : ℝ × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω →
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (u p * deriv (fun t ↦ φ (t, p.2)) p.1 - v p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (v p * deriv (fun t ↦ φ (t, p.2)) p.1 -
            (sigma (u p) + (mu / u p) * vx p) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (v p * deriv (fun x ↦ φ (p.1, x)) p.2 + vx p * φ p) = 0) := by
  rfl

@[simp] theorem isViscoBarWeakSol_iff (mu : ℝ) (sigma : ℝ → ℝ) (u v vx : ℝ × ℝ → ℝ) :
    IsViscoBarWeakSol mu sigma u v vx ↔ IsViscoBarWeakSolOn Set.univ mu sigma u v vx := by
  rfl

/-- **Universal Uniform Shear (`unifshear`)**: `u(t, x) = κ t`, `v(t, x) = κ x`, `vx(t, x) = κ`
solves the viscoelastic bar system (`longonev`) on `(1, 2) × Ω` for any `σ` continuous along
`t ↦ σ(κ t)` on `[1, 2]`. -/
theorem isViscoBarWeakSolOn_uniformShear {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (mu : ℝ) (sigma : ℝ → ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (κ * t)) (Icc 1 2)) :
    IsViscoBarWeakSolOn Ω mu sigma (fun p ↦ κ * p.1) (fun p ↦ κ * p.2) (fun _ ↦ κ) := by
  intro φ hφ hsupp hsub
  have hS_cont : ContinuousOn (fun t : ℝ ↦ sigma (κ * t) + mu / t) (Icc 1 2) :=
    hσ.add (continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1])
  have h := periodic_kinematics_weak_eq hΩ (θ := 1 / 2) (by norm_num) (by norm_num) one_pos κ κ
    (S := fun p ↦ sigma (κ * p.1) + (mu / (κ * p.1)) * κ)
    (S₀ := fun t ↦ sigma (κ * t) + mu / t) hS_cont
    (fun p hp ↦ by
      have ht : p.1 ≠ 0 := by linarith [hp.1.1]
      field_simp [hκ, ht])
    hφ hsupp hsub
  have hp : ∀ y : ℝ, periodicPrimitive (1 / 2) κ κ y = κ * y := by
    intro y
    rw [periodicPrimitive_apply]
    have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    split_ifs <;> [ (conv_rhs => rw [hy]); (conv_rhs => rw [hy]) ] <;> ring
  have hs : ∀ y : ℝ, periodicStep (1 / 2) κ κ y = κ := fun y ↦ by simp [periodicStep_apply]
  simpa only [one_mul, inv_one, hp, hs] using h

/-- Rankine–Hugoniot jump conditions for the 1D viscoelastic bar (`longonev`). -/
def ViscoBarRH (mu : ℝ) (sigma : ℝ → ℝ)
    (s u_minus u_plus v_minus v_plus vx_minus vx_plus : ℝ) : Prop :=
  -s * (u_plus - u_minus) = v_plus - v_minus ∧
  -s * (v_plus - v_minus) =
    (sigma u_plus + (mu / u_plus) * vx_plus) - (sigma u_minus + (mu / u_minus) * vx_minus)

@[simp] theorem viscoBarRH_iff (mu : ℝ) (sigma : ℝ → ℝ)
    (s u_minus u_plus v_minus v_plus vx_minus vx_plus : ℝ) :
    ViscoBarRH mu sigma s u_minus u_plus v_minus v_plus vx_minus vx_plus ↔
      -s * (u_plus - u_minus) = v_plus - v_minus ∧
      -s * (v_plus - v_minus) =
        (sigma u_plus + (mu / u_plus) * vx_plus) - (sigma u_minus + (mu / u_minus) * vx_minus) := by
  rfl

/-- **Stationary Shock Reduction (`sec7RH`)**: when `v` is continuous (`v_plus = v_minus`) and
`[u] ≠ 0`, the Rankine–Hugoniot conditions reduce to `s = 0` and `[σ(u) + (μ / u) v_x] = 0`. -/
theorem viscoBarRH_stationary_iff (mu : ℝ) (sigma : ℝ → ℝ)
    {s u_minus u_plus v vx_minus vx_plus : ℝ} (hu : u_plus ≠ u_minus) :
    ViscoBarRH mu sigma s u_minus u_plus v v vx_minus vx_plus ↔
      s = 0 ∧
        sigma u_plus + (mu / u_plus) * vx_plus =
          sigma u_minus + (mu / u_minus) * vx_minus := by
  rw [viscoBarRH_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [sub_self] at h1 h2
    have hs : s = 0 := by
      rcases mul_eq_zero.mp h1 with hneg | hdiff
      · linarith
      · exact absurd (sub_eq_zero.mp hdiff) hu
    exact ⟨hs, by linarith⟩
  · rintro ⟨rfl, hS⟩
    exact ⟨by ring, by linarith⟩

/-- Nonmonotone stress matching hypothesis (`condnonm`): `σ(τ a) = σ(τ b)` for all `τ ∈ [1, 2]`. -/
def BarNonmonotoneCond (sigma : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc (1 : ℝ) 2, sigma (t * a) = sigma (t * b)

@[simp] theorem barNonmonotoneCond_iff (sigma : ℝ → ℝ) (a b : ℝ) :
    BarNonmonotoneCond sigma a b ↔ ∀ t ∈ Icc (1 : ℝ) 2, sigma (t * a) = sigma (t * b) := by
  rfl

/-- Common total stress `S(t) = σ(t a) + μ / t` shared by the two phases under (`condnonm`). -/
noncomputable def barTotalStress (mu : ℝ) (sigma : ℝ → ℝ) (a t : ℝ) : ℝ :=
  sigma (t * a) + mu / t

theorem barTotalStress_def (mu : ℝ) (sigma : ℝ → ℝ) (a t : ℝ) :
    barTotalStress mu sigma a t = sigma (t * a) + mu / t := by
  rfl

/-- Total stress identity in phase `a`: `σ(t a) + (μ / (t a)) a = S(t)`. -/
theorem barTotalStress_eq_left (mu : ℝ) (sigma : ℝ → ℝ) {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    sigma (t * a) + (mu / (t * a)) * a = barTotalStress mu sigma a t := by
  rw [barTotalStress_def]
  field_simp [ha, ht]

/-- Total stress identity in phase `b`: `σ(t b) + (μ / (t b)) b = S(t)` under (`condnonm`). -/
theorem barTotalStress_eq_right (mu : ℝ) {sigma : ℝ → ℝ} {a b t : ℝ}
    (hb : b ≠ 0) (ht : t ∈ Icc (1 : ℝ) 2) (hcond : BarNonmonotoneCond sigma a b) :
    sigma (t * b) + (mu / (t * b)) * b = barTotalStress mu sigma a t := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  rw [barTotalStress_def, hcond t ht]
  field_simp [hb, ht0]

/-- Periodic strain field `U(t, x)` (`perU`). -/
noncomputable def barPeriodicU (θ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  periodicStep θ a b p.2 * p.1

/-- Periodic displacement field `Y(t, x) = ∫_0^x U(t, y) dy` (`perY`). -/
noncomputable def barPeriodicY (θ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  periodicPrimitive θ a b p.2 * p.1

/-- Periodic velocity field `V(t, x) = ∂_t Y(t, x)` (`perY`). -/
noncomputable def barPeriodicV (θ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  periodicPrimitive θ a b p.2

/-- Periodic strain rate `∂_x V(t, x)` (`perU`). -/
noncomputable def barPeriodicVx (θ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  periodicStep θ a b p.2

@[simp] theorem barPeriodicU_apply (θ a b : ℝ) (p : ℝ × ℝ) :
    barPeriodicU θ a b p = periodicStep θ a b p.2 * p.1 := by
  rfl

@[simp] theorem barPeriodicY_apply (θ a b : ℝ) (p : ℝ × ℝ) :
    barPeriodicY θ a b p = periodicPrimitive θ a b p.2 * p.1 := by
  rfl

@[simp] theorem barPeriodicV_apply (θ a b : ℝ) (p : ℝ × ℝ) :
    barPeriodicV θ a b p = periodicPrimitive θ a b p.2 := by
  rfl

@[simp] theorem barPeriodicVx_apply (θ a b : ℝ) (p : ℝ × ℝ) :
    barPeriodicVx θ a b p = periodicStep θ a b p.2 := by
  rfl

/-- Exact integral representation `Y(t, x) = ∫_0^x U(t, y) dy` (`perY`). -/
theorem barPeriodicY_eq_intervalIntegral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b t x : ℝ) :
    barPeriodicY θ a b (t, x) = ∫ y in (0 : ℝ)..x, barPeriodicU θ a b (t, y) := by
  simp only [barPeriodicY_apply, barPeriodicU_apply, intervalIntegral.integral_mul_const,
    periodicPrimitive_eq_intervalIntegral hθ0 hθ1]

/-- Exact time derivative `∂_t Y(t, x) = V(t, x)` (`perY`). -/
theorem hasDerivAt_barPeriodicY_t (θ a b t x : ℝ) :
    HasDerivAt (fun s ↦ barPeriodicY θ a b (s, x)) (barPeriodicV θ a b (t, x)) t := by
  simpa [barPeriodicY_apply, barPeriodicV_apply] using
    (hasDerivAt_id t).const_mul (periodicPrimitive θ a b x)

/-- Classical satisfaction of (`longonev`) on each left strip `(1, 2) × (k, k + θ)`. -/
theorem barPeriodic_classical_left {θ a b t x : ℝ} {k : ℤ}
    (hθ : θ ≤ 1) (h1 : (k : ℝ) < x) (h2 : x < k + θ) :
    HasDerivAt (fun s ↦ barPeriodicU θ a b (s, x)) a t ∧
    HasDerivAt (fun y ↦ barPeriodicV θ a b (t, y)) a x ∧
    HasDerivAt (fun s ↦ barPeriodicV θ a b (s, x)) 0 t := by
  refine ⟨?_, ?_, ?_⟩
  · have hstep : periodicStep θ a b x = a := periodicStep_eq_left hθ h1 h2
    have hfun : (fun s : ℝ ↦ barPeriodicU θ a b (s, x)) = fun s ↦ a * s := by
      ext s; simp only [barPeriodicU_apply, hstep]
    rw [hfun]
    simpa using (hasDerivAt_id t).const_mul a
  · exact hasDerivAt_periodicPrimitive_left hθ h1 h2
  · exact hasDerivAt_const t (periodicPrimitive θ a b x)

/-- Classical satisfaction of (`longonev`) on each right strip `(1, 2) × (k + θ, k + 1)`. -/
theorem barPeriodic_classical_right {θ a b t x : ℝ} {k : ℤ}
    (hθ : 0 ≤ θ) (h1 : (k : ℝ) + θ < x) (h2 : x < k + 1) :
    HasDerivAt (fun s ↦ barPeriodicU θ a b (s, x)) b t ∧
    HasDerivAt (fun y ↦ barPeriodicV θ a b (t, y)) b x ∧
    HasDerivAt (fun s ↦ barPeriodicV θ a b (s, x)) 0 t := by
  refine ⟨?_, ?_, ?_⟩
  · have hstep : periodicStep θ a b x = b := periodicStep_eq_right hθ h1 h2
    have hfun : (fun s : ℝ ↦ barPeriodicU θ a b (s, x)) = fun s ↦ b * s := by
      ext s; simp only [barPeriodicU_apply, hstep]
    rw [hfun]
    simpa using (hasDerivAt_id t).const_mul b
  · exact hasDerivAt_periodicPrimitive_right hθ h1 h2
  · exact hasDerivAt_const t (periodicPrimitive θ a b x)

/-- Rescaled displacement `y_n(t, x) = (n + 1)⁻¹ Y(t, (n + 1) x)` (`exsoln3`). -/
noncomputable def barRescaledY (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * barPeriodicY θ a b (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled strain `u_n(t, x) = U(t, (n + 1) x)` (`exsoln3`). -/
noncomputable def barRescaledU (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  barPeriodicU θ a b (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled velocity `v_n(t, x) = (n + 1)⁻¹ V(t, (n + 1) x)` (`exsoln3`). -/
noncomputable def barRescaledV (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * barPeriodicV θ a b (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled strain rate `∂_x v_n(t, x) = ∂_x V(t, (n + 1) x)` (`exsoln3`). -/
noncomputable def barRescaledVx (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  barPeriodicVx θ a b (p.1, ((n : ℝ) + 1) * p.2)

@[simp] theorem barRescaledU_apply (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    barRescaledU θ a b n p = periodicStep θ a b (((n : ℝ) + 1) * p.2) * p.1 := by
  rfl

@[simp] theorem barRescaledV_apply (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    barRescaledV θ a b n p = ((n : ℝ) + 1)⁻¹ * periodicPrimitive θ a b (((n : ℝ) + 1) * p.2) := by
  rfl

@[simp] theorem barRescaledVx_apply (θ a b : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    barRescaledVx θ a b n p = periodicStep θ a b (((n : ℝ) + 1) * p.2) := by
  rfl

private lemma isViscoBarWeakSolOn_of_freq {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {c : ℝ} (hc : 0 < c)
    (mu : ℝ) {sigma : ℝ → ℝ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcond : BarNonmonotoneCond sigma a b)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (t * a)) (Icc 1 2)) :
    IsViscoBarWeakSolOn Ω mu sigma
      (fun p ↦ periodicStep θ a b (c * p.2) * p.1)
      (fun p ↦ c⁻¹ * periodicPrimitive θ a b (c * p.2))
      (fun p ↦ periodicStep θ a b (c * p.2)) := by
  intro φ hφ hsupp hsub
  have hS_cont : ContinuousOn (barTotalStress mu sigma a) (Icc 1 2) :=
    hσ.add (continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1])
  have hS_eq : ∀ p ∈ Ioo (1 : ℝ) 2 ×ˢ Ω,
      sigma (periodicStep θ a b (c * p.2) * p.1) +
        (mu / (periodicStep θ a b (c * p.2) * p.1)) * periodicStep θ a b (c * p.2) =
      barTotalStress mu sigma a p.1 := by
    intro p hp
    have htIcc : p.1 ∈ Icc (1 : ℝ) 2 := Ioo_subset_Icc_self hp.1
    have ht0 : p.1 ≠ 0 := by linarith [htIcc.1]
    rw [periodicStep_apply]
    split_ifs
    · rw [mul_comm a p.1]; exact barTotalStress_eq_left mu sigma ha ht0
    · rw [mul_comm b p.1]; exact barTotalStress_eq_right mu hb htIcc hcond
  exact periodic_kinematics_weak_eq hΩ hθ0 hθ1 hc a b hS_cont hS_eq hφ hsupp hsub

/-- **Periodic Viscoelastic Bar Weak Solution**: under (`condnonm`), `(U, V, Vx)` solves
(`longonev`) weakly on `(1, 2) × ℝ`. -/
theorem isViscoBarWeakSol_periodic {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (mu : ℝ) {sigma : ℝ → ℝ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcond : BarNonmonotoneCond sigma a b)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (t * a)) (Icc 1 2)) :
    IsViscoBarWeakSol mu sigma (barPeriodicU θ a b) (barPeriodicV θ a b) (barPeriodicVx θ a b) := by
  simpa [IsViscoBarWeakSol, barPeriodicU, barPeriodicV, barPeriodicVx] using
    isViscoBarWeakSolOn_of_freq MeasurableSet.univ hθ0 hθ1 one_pos mu ha hb hcond hσ

/-- The spacetime rectangle `Q = (1, 2) × (-1, 1)` of Section 3.2 (`exsoln3`). -/
def barRectQ : Set (ℝ × ℝ) := Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1

theorem barRectQ_def : barRectQ = Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 := by
  rfl

/-- **Rescaled Viscoelastic Bar Weak Solution (`exsoln3`)**: for every `n : ℕ`,
`(u_n, v_n, ∂_x v_n)` solves (`longonev`) weakly on `Q = (1, 2) × (-1, 1)`. -/
theorem isViscoBarWeakSolOn_rescaled {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (mu : ℝ) {sigma : ℝ → ℝ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcond : BarNonmonotoneCond sigma a b)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (t * a)) (Icc 1 2)) (n : ℕ) :
    IsViscoBarWeakSolOn (Ioo (-1 : ℝ) 1) mu sigma
      (barRescaledU θ a b n) (barRescaledV θ a b n) (barRescaledVx θ a b n) :=
  isViscoBarWeakSolOn_of_freq measurableSet_Ioo hθ0 hθ1 (by positivity) mu ha hb hcond hσ

/-! ### 3. Weak-$\star$, Strong `L²`, and Young-Measure Limits on `Q = (1, 2) × (-1, 1)` -/

/-- **Limit 1 (`main.tex:1191`)**: `u_n ⇀* (a θ + b (1 - θ)) t` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_barRescaledU_weakStar {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ barRectQ (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦ ∫ p in barRectQ, ψ p * barRescaledU θ a b n p)
      atTop (𝓝 (∫ p in barRectQ, ψ p * ((a * θ + b * (1 - θ)) * p.1))) := by
  have h := tendsto_setIntegral_prod_mul_periodicStep hθ0 hθ1 measurableSet_Ioo measurableSet_Ioo
    (a := fun t ↦ a * t) (b := fun t ↦ b * t) (c := fun _ ↦ 1)
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id) measurable_const
    (fun _ _ ↦ one_pos)
    (M := 2 * max |a| |b|)
    (fun t ht ↦ by
      rw [abs_mul, abs_of_pos (show 0 < t by linarith [ht.1])]
      have h1 : |a| ≤ max |a| |b| := le_max_left _ _
      nlinarith [ht.2, abs_nonneg a])
    (fun t ht ↦ by
      rw [abs_mul, abs_of_pos (show 0 < t by linarith [ht.1])]
      have h1 : |b| ≤ max |a| |b| := le_max_right _ _
      nlinarith [ht.2, abs_nonneg b])
    hψ
  have hlim : (fun p : ℝ × ℝ ↦ ψ p * (θ * (a * p.1) + (1 - θ) * (b * p.1))) =
      fun p ↦ ψ p * ((a * θ + b * (1 - θ)) * p.1) := by ext p; ring
  rw [hlim] at h
  refine h.congr fun n ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  simp only [barRescaledU_apply, periodicStep_apply, mul_one]
  split_ifs <;> ring

/-- **Limit 2 (`main.tex:1193`)**: `∂_x v_n ⇀* a θ + b (1 - θ)` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_barRescaledVx_weakStar {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ barRectQ (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦ ∫ p in barRectQ, ψ p * barRescaledVx θ a b n p)
      atTop (𝓝 (∫ p in barRectQ, ψ p * (a * θ + b * (1 - θ)))) := by
  have h := tendsto_setIntegral_prod_mul_periodicStep hθ0 hθ1 measurableSet_Ioo measurableSet_Ioo
    (a := fun _ ↦ a) (b := fun _ ↦ b) (c := fun _ ↦ 1)
    measurable_const measurable_const measurable_const (fun _ _ ↦ one_pos)
    (M := max |a| |b|) (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ le_max_right _ _) hψ
  have hlim : (fun p : ℝ × ℝ ↦ ψ p * (θ * a + (1 - θ) * b)) =
      fun p ↦ ψ p * (a * θ + b * (1 - θ)) := by ext p; ring
  rw [hlim] at h
  refine h.congr fun n ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  simp [barRescaledVx_apply]

/-- **Limit 3 (`main.tex:1195`)**: `v_n → (a θ + b (1 - θ)) x` strongly in `L²(Q)`. -/
theorem tendsto_barRescaledV_L2 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∫ p in barRectQ, (barRescaledV θ a b n p - (a * θ + b * (1 - θ)) * p.2) ^ 2)
      atTop (𝓝 0) := by
  have hvol : (volume barRectQ).toReal = 2 := by
    rw [barRectQ_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hbound : ∀ n : ℕ,
      ‖∫ p in barRectQ, (barRescaledV θ a b n p - (a * θ + b * (1 - θ)) * p.2) ^ 2‖ ≤
        2 * (|a - b| / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hpt : ∀ p : ℝ × ℝ,
        (barRescaledV θ a b n p - (a * θ + b * (1 - θ)) * p.2) ^ 2 ≤
          (|a - b| / ((n : ℝ) + 1)) ^ 2 := by
      intro p
      have h1 := abs_rescaled_periodicPrimitive_sub_le (le_of_lt hθ0) (le_of_lt hθ1)
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) a b p.2
      have heq : barRescaledV θ a b n p - (a * θ + b * (1 - θ)) * p.2 =
          ((n : ℝ) + 1)⁻¹ * periodicPrimitive θ a b (((n : ℝ) + 1) * p.2) -
            (θ * a + (1 - θ) * b) * p.2 := by
        simp only [barRescaledV_apply]; ring
      rw [heq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hnn : 0 ≤ ∫ p in barRectQ, (barRescaledV θ a b n p - (a * θ + b * (1 - θ)) * p.2) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hfin : volume barRectQ < ⊤ := by
      rw [barRectQ_def, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hint_c : IntegrableOn (fun _ : ℝ × ℝ ↦ (|a - b| / ((n : ℝ) + 1)) ^ 2) barRectQ
        volume := integrableOn_const hfin.ne
    calc ∫ p in barRectQ, (barRescaledV θ a b n p - (a * θ + b * (1 - θ)) * p.2) ^ 2
        ≤ ∫ _ in barRectQ, (|a - b| / ((n : ℝ) + 1)) ^ 2 :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint_c (.of_forall hpt)
      _ = 2 * (|a - b| / ((n : ℝ) + 1)) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
  refine squeeze_zero_norm hbound ?_
  have h1 : Tendsto (fun n : ℕ ↦ 2 * (|a - b| * (1 / ((n : ℝ) + 1))) ^ 2)
      atTop (𝓝 (2 * (|a - b| * 0) ^ 2)) :=
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |a - b|).pow 2).const_mul 2
  have hrew : (fun n : ℕ ↦ 2 * (|a - b| / ((n : ℝ) + 1)) ^ 2) =
      fun n : ℕ ↦ 2 * (|a - b| * (1 / ((n : ℝ) + 1))) ^ 2 := by
    ext n; ring
  rw [hrew]
  simpa using h1

/-- **Limit 4 (`main.tex:1202`)**: for any observable `f : ℝ → ℝ` measurable and bounded on
`[a, 2a] ∪ [b, 2b]` (in particular any continuous stress `σ`),
`f(u_n) ⇀* θ f(at) + (1 - θ) f(bt)` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_comp_barRescaledU_weakStar {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b : ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, (∀ t ∈ Ioo (1 : ℝ) 2, |f (a * t)| ≤ M) ∧
      (∀ t ∈ Ioo (1 : ℝ) 2, |f (b * t)| ≤ M))
    {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ barRectQ (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦ ∫ p in barRectQ, ψ p * f (barRescaledU θ a b n p))
      atTop (𝓝 (∫ p in barRectQ, ψ p * (θ * f (a * p.1) + (1 - θ) * f (b * p.1)))) := by
  obtain ⟨M, hMa, hMb⟩ := hf_bdd
  have h := tendsto_setIntegral_prod_mul_periodicStep hθ0 hθ1 measurableSet_Ioo measurableSet_Ioo
    (a := fun t ↦ f (a * t)) (b := fun t ↦ f (b * t)) (c := fun _ ↦ 1)
    (hf_meas.comp (measurable_const.mul measurable_id))
    (hf_meas.comp (measurable_const.mul measurable_id))
    measurable_const (fun _ _ ↦ one_pos) hMa hMb hψ
  refine h.congr fun n ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  simp only [barRescaledU_apply, periodicStep_apply, mul_one]
  split_ifs <;> rfl

/-- Specialized stress weak-$\star$ limit (`main.tex:1202`) for continuous `σ : ℝ → ℝ`:
`σ(u_n) ⇀* θ σ(at) + (1 - θ) σ(bt)` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_sigma_barRescaledU_weakStar {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b : ℝ)
    {sigma : ℝ → ℝ} (hσ : Continuous sigma)
    {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ barRectQ (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦ ∫ p in barRectQ, ψ p * sigma (barRescaledU θ a b n p))
      atTop (𝓝 (∫ p in barRectQ, ψ p * (θ * sigma (a * p.1) + (1 - θ) * sigma (b * p.1)))) := by
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hσ.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hσ.comp (continuous_const.mul continuous_id)).continuousOn
  refine tendsto_comp_barRescaledU_weakStar hθ0 hθ1 a b hσ.measurable
    ⟨max Ma Mb,
      fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hMa t (Ioo_subset_Icc_self ht))
        (le_max_left _ _),
      fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hMb t (Ioo_subset_Icc_self ht))
        (le_max_right _ _)⟩ hψ

/-- Canonical Young measure `ν(t, x) = θ δ_{at} + (1 - θ) δ_{bt}` (`main.tex:1205`). -/
noncomputable def barYoungMeasure (θ a b : ℝ) (p : ℝ × ℝ) : Measure ℝ :=
  twoStateMeasure θ (a * p.1) (b * p.1)

theorem barYoungMeasure_def (θ a b : ℝ) (p : ℝ × ℝ) :
    barYoungMeasure θ a b p = twoStateMeasure θ (a * p.1) (b * p.1) := by
  rfl

/-- `barYoungMeasure θ a b` is a canonical `MeasureTheory.IsYoungMeasure`. -/
theorem isYoungMeasure_barYoungMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : ℝ) :
    IsYoungMeasure (barYoungMeasure θ a b) :=
  isYoungMeasure_twoStateMeasure hθ0 hθ1 (measurable_const.mul measurable_fst)
    (measurable_const.mul measurable_fst)

/-- **Young Measure Characterization**: for every continuous observable `f : ℝ → ℝ` and
`ψ ∈ L¹(Q)`, `∫_Q ψ(p) f(u_n(p)) → ∫_Q ψ(p) ⟨ν_p, f⟩` where
`ν_p = θ δ_{at} + (1 - θ) δ_{bt}`. -/
theorem tendsto_barRescaledU_youngMeasure {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a b : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f)
    {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ barRectQ (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦ ∫ p in barRectQ, ψ p * f (barRescaledU θ a b n p))
      atTop (𝓝 (∫ p in barRectQ, ψ p * youngPairing (barYoungMeasure θ a b p) f)) := by
  have h := tendsto_sigma_barRescaledU_weakStar hθ0 hθ1 a b hf hψ
  have hEq : (∫ p in barRectQ, ψ p * (θ * f (a * p.1) + (1 - θ) * f (b * p.1))) =
      ∫ p in barRectQ, ψ p * youngPairing (barYoungMeasure θ a b p) f := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
    rw [barYoungMeasure_def, youngPairing_twoStateMeasure (le_of_lt hθ0) (le_of_lt hθ1)]
  rwa [hEq] at h

/-! ### 4. Non-Vacuity Witness and Strict Jensen Gap for Section 3.2 -/

/-- Explicit continuous nonmonotone stress `σ` supported on `[2, 3]`, vanishing on `[1, 2]` and
`[3, 6]`, and strictly positive on `(2, 3)`. -/
noncomputable def barWitnessSigma (u : ℝ) : ℝ :=
  if 2 ≤ u ∧ u ≤ 3 then ((u - 2) * (3 - u)) ^ 3 else 0

/-- **Non-Vacuity & Strict Jensen Gap (`main.tex:1202`)**: `barWitnessSigma` is continuous,
nonmonotone, satisfies (`condnonm`) for `a = 1`, `b = 3`, admits weak solutions `(u_n, v_n)` on `Q`,
and exhibits a strict Jensen gap `θ σ(a t) + (1 - θ) σ(b t) ≠ σ((θ a + (1 - θ) b) t)` at
`θ = 1 / 2`, `t = 5 / 4`. -/
theorem exists_bar_nonmonotone_jensen_gap :
    Continuous barWitnessSigma ∧
    BarNonmonotoneCond barWitnessSigma 1 3 ∧
    ¬ Monotone barWitnessSigma ∧
    ((1 / 2 : ℝ) * barWitnessSigma (1 * (5 / 4)) + (1 - 1 / 2) * barWitnessSigma (3 * (5 / 4)) ≠
      barWitnessSigma (((1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 3) * (5 / 4))) ∧
    (∀ n : ℕ, IsViscoBarWeakSolOn (Ioo (-1 : ℝ) 1) 1 barWitnessSigma
      (barRescaledU (1 / 2) 1 3 n) (barRescaledV (1 / 2) 1 3 n) (barRescaledVx (1 / 2) 1 3 n)) := by
  have hcont : Continuous barWitnessSigma := by
    have hEq : barWitnessSigma = fun u ↦ (max ((u - 2) * (3 - u)) 0) ^ 3 := by
      ext u
      dsimp only [barWitnessSigma]
      split_ifs with h
      · rw [max_eq_left (by nlinarith [h.1, h.2])]
      · have hle : (u - 2) * (3 - u) ≤ 0 := by
          rw [not_and_or] at h
          rcases h with h1 | h2
          · nlinarith [not_le.mp h1]
          · nlinarith [not_le.mp h2]
        rw [max_eq_right hle]; norm_num
    rw [hEq]
    exact ((((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).max continuous_const).pow 3)
  have hcond : BarNonmonotoneCond barWitnessSigma 1 3 := by
    intro t ht
    have h1 : barWitnessSigma (t * 1) = 0 := by
      dsimp only [barWitnessSigma]
      split_ifs with h
      · have ht2 : t = 2 := by linarith [ht.2, h.1]
        subst ht2; norm_num
      · rfl
    have h2 : barWitnessSigma (t * 3) = 0 := by
      dsimp only [barWitnessSigma]
      split_ifs with h
      · have ht1 : t = 1 := by linarith [ht.1, h.2]
        subst ht1; norm_num
      · rfl
    rw [h1, h2]
  have hnotmono : ¬ Monotone barWitnessSigma := by
    intro hm
    have hle := hm (show (5 / 2 : ℝ) ≤ 3 by norm_num)
    have hval1 : barWitnessSigma (5 / 2) = 1 / 64 := by
      dsimp only [barWitnessSigma]; norm_num
    have hval2 : barWitnessSigma 3 = 0 := by
      dsimp only [barWitnessSigma]; norm_num
    linarith
  have hjensen :
      (1 / 2 : ℝ) * barWitnessSigma (1 * (5 / 4)) + (1 - 1 / 2) * barWitnessSigma (3 * (5 / 4)) ≠
        barWitnessSigma (((1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 3) * (5 / 4)) := by
    have h1 : barWitnessSigma (1 * (5 / 4)) = 0 := by dsimp [barWitnessSigma]; norm_num
    have h2 : barWitnessSigma (3 * (5 / 4)) = 0 := by dsimp [barWitnessSigma]; norm_num
    have h3 : barWitnessSigma (((1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 3) * (5 / 4)) = 1 / 64 := by
      dsimp [barWitnessSigma]; norm_num
    rw [h1, h2, h3]
    norm_num
  refine ⟨hcont, hcond, hnotmono, hjensen, fun n ↦ ?_⟩
  exact isViscoBarWeakSolOn_rescaled (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    hcond (hcont.comp (continuous_id.mul continuous_const)).continuousOn n

/-! ### 5. Section 3.3: Nonlinear Models Describing Viscoplastic Response -/

/-- Distributional weak solution predicate for the nonlinear viscoplastic system (`viscopl`)
`u_t = v_x`, `v_t = ∂_x (σ(u, v_x))` on `(1, 2) × Ω`. -/
def IsViscoplasticWeakSolOn (Ω : Set ℝ) (sigma : ℝ → ℝ → ℝ)
    (u v vx : ℝ × ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω →
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (u p * deriv (fun t ↦ φ (t, p.2)) p.1 - v p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (v p * deriv (fun t ↦ φ (t, p.2)) p.1 -
        sigma (u p) (vx p) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (v p * deriv (fun x ↦ φ (p.1, x)) p.2 + vx p * φ p) = 0)

/-- Global weak solution predicate for (`viscopl`) on `(1, 2) × ℝ`. -/
def IsViscoplasticWeakSol (sigma : ℝ → ℝ → ℝ) (u v vx : ℝ × ℝ → ℝ) : Prop :=
  IsViscoplasticWeakSolOn Set.univ sigma u v vx

@[simp] theorem isViscoplasticWeakSolOn_iff (Ω : Set ℝ) (sigma : ℝ → ℝ → ℝ)
    (u v vx : ℝ × ℝ → ℝ) :
    IsViscoplasticWeakSolOn Ω sigma u v vx ↔
      ∀ (φ : ℝ × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω →
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (u p * deriv (fun t ↦ φ (t, p.2)) p.1 - v p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (v p * deriv (fun t ↦ φ (t, p.2)) p.1 -
            sigma (u p) (vx p) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (v p * deriv (fun x ↦ φ (p.1, x)) p.2 + vx p * φ p) = 0) := by
  rfl

/-- **Universal Uniform Shear for Viscoplasticity**: `u = κ t`, `v = κ x`, `vx = κ` solves
(`viscopl`) for any `κ : ℝ` and any `σ` continuous along `t ↦ σ(κ t, κ)` on `[1, 2]`. -/
theorem isViscoplasticWeakSolOn_uniformShear {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (sigma : ℝ → ℝ → ℝ) (κ : ℝ)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (κ * t) κ) (Icc 1 2)) :
    IsViscoplasticWeakSolOn Ω sigma (fun p ↦ κ * p.1) (fun p ↦ κ * p.2) (fun _ ↦ κ) := by
  intro φ hφ hsupp hsub
  have h := periodic_kinematics_weak_eq hΩ (θ := 1 / 2) (by norm_num) (by norm_num) one_pos κ κ
    (S := fun p ↦ sigma (κ * p.1) κ) (S₀ := fun t ↦ sigma (κ * t) κ) hσ
    (fun _ _ ↦ rfl) hφ hsupp hsub
  have hp : ∀ y : ℝ, periodicPrimitive (1 / 2) κ κ y = κ * y := by
    intro y
    rw [periodicPrimitive_apply]
    have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    split_ifs <;> [ (conv_rhs => rw [hy]); (conv_rhs => rw [hy]) ] <;> ring
  have hs : ∀ y : ℝ, periodicStep (1 / 2) κ κ y = κ := fun y ↦ by simp [periodicStep_apply]
  simpa only [one_mul, inv_one, hp, hs] using h

/-- Rankine–Hugoniot jump conditions for the viscoplastic system (`viscopl`). -/
def ViscoplasticRH (sigma : ℝ → ℝ → ℝ)
    (s u_minus u_plus v_minus v_plus vx_minus vx_plus : ℝ) : Prop :=
  -s * (u_plus - u_minus) = v_plus - v_minus ∧
  -s * (v_plus - v_minus) = sigma u_plus vx_plus - sigma u_minus vx_minus

@[simp] theorem viscoplasticRH_iff (sigma : ℝ → ℝ → ℝ)
    (s u_minus u_plus v_minus v_plus vx_minus vx_plus : ℝ) :
    ViscoplasticRH sigma s u_minus u_plus v_minus v_plus vx_minus vx_plus ↔
      -s * (u_plus - u_minus) = v_plus - v_minus ∧
      -s * (v_plus - v_minus) = sigma u_plus vx_plus - sigma u_minus vx_minus := by
  rfl

/-- **Stationary Shock Reduction (`sec7bRH`)**: when `v` is continuous (`v_plus = v_minus`) and
`[u] ≠ 0`, the viscoplastic Rankine–Hugoniot conditions reduce to `s = 0` and `[σ(u, v_x)] = 0`. -/
theorem viscoplasticRH_stationary_iff (sigma : ℝ → ℝ → ℝ)
    {s u_minus u_plus v vx_minus vx_plus : ℝ} (hu : u_plus ≠ u_minus) :
    ViscoplasticRH sigma s u_minus u_plus v v vx_minus vx_plus ↔
      s = 0 ∧ sigma u_plus vx_plus = sigma u_minus vx_minus := by
  rw [viscoplasticRH_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [sub_self] at h1 h2
    have hs : s = 0 := by
      rcases mul_eq_zero.mp h1 with hneg | hdiff
      · linarith
      · exact absurd (sub_eq_zero.mp hdiff) hu
    exact ⟨hs, by linarith⟩
  · rintro ⟨rfl, hS⟩
    exact ⟨by ring, by linarith⟩

/-- Viscoplastic stress matching hypothesis (`hypvp`): `σ(τ a, a) = σ(τ b, b)` for `τ ∈ [1, 2]`. -/
def ViscoplasticCond (sigma : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc (1 : ℝ) 2, sigma (t * a) a = sigma (t * b) b

@[simp] theorem viscoplasticCond_iff (sigma : ℝ → ℝ → ℝ) (a b : ℝ) :
    ViscoplasticCond sigma a b ↔ ∀ t ∈ Icc (1 : ℝ) 2, sigma (t * a) a = sigma (t * b) b := by
  rfl

private lemma isViscoplasticWeakSolOn_of_freq {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {c : ℝ} (hc : 0 < c)
    {sigma : ℝ → ℝ → ℝ} {a b : ℝ} (hcond : ViscoplasticCond sigma a b)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (t * a) a) (Icc 1 2)) :
    IsViscoplasticWeakSolOn Ω sigma
      (fun p ↦ periodicStep θ a b (c * p.2) * p.1)
      (fun p ↦ c⁻¹ * periodicPrimitive θ a b (c * p.2))
      (fun p ↦ periodicStep θ a b (c * p.2)) := by
  intro φ hφ hsupp hsub
  have hS_eq : ∀ p ∈ Ioo (1 : ℝ) 2 ×ˢ Ω,
      sigma (periodicStep θ a b (c * p.2) * p.1) (periodicStep θ a b (c * p.2)) =
        sigma (p.1 * a) a := by
    intro p hp
    have htIcc : p.1 ∈ Icc (1 : ℝ) 2 := Ioo_subset_Icc_self hp.1
    rw [periodicStep_apply]
    split_ifs
    · rw [mul_comm a p.1]
    · rw [mul_comm b p.1, ← hcond p.1 htIcc]
  exact periodic_kinematics_weak_eq hΩ hθ0 hθ1 hc a b hσ hS_eq hφ hsupp hsub

/-- **Periodic Viscoplastic Weak Solution**: under (`hypvp`), `(U, V, Vx)` solves (`viscopl`)
weakly on `(1, 2) × ℝ`. -/
theorem isViscoplasticWeakSol_periodic {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {sigma : ℝ → ℝ → ℝ} {a b : ℝ} (hcond : ViscoplasticCond sigma a b)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (t * a) a) (Icc 1 2)) :
    IsViscoplasticWeakSol sigma (barPeriodicU θ a b) (barPeriodicV θ a b)
      (barPeriodicVx θ a b) := by
  simpa [IsViscoplasticWeakSol, barPeriodicU, barPeriodicV, barPeriodicVx] using
    isViscoplasticWeakSolOn_of_freq MeasurableSet.univ hθ0 hθ1 one_pos hcond hσ

/-- **Rescaled Viscoplastic Oscillatory Weak Solution**: under (`hypvp`), `(u_n, v_n, ∂_x v_n)`
solves (`viscopl`) weakly on `Q = (1, 2) × (-1, 1)` for every `n : ℕ` and exhibits sustained
weak-$\star$ / strong `L²` / Young-measure oscillations. -/
theorem isViscoplasticWeakSolOn_rescaled {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {sigma : ℝ → ℝ → ℝ} {a b : ℝ} (hcond : ViscoplasticCond sigma a b)
    (hσ : ContinuousOn (fun t : ℝ ↦ sigma (t * a) a) (Icc 1 2)) (n : ℕ) :
    IsViscoplasticWeakSolOn (Ioo (-1 : ℝ) 1) sigma
      (barRescaledU θ a b n) (barRescaledV θ a b n) (barRescaledVx θ a b n) :=
  isViscoplasticWeakSolOn_of_freq measurableSet_Ioo hθ0 hθ1 (by positivity) hcond hσ

/-! ### 6. Power-Law Viscoplastic Model (`main.tex:1244-1249`) -/

/-- Power-law viscoplastic stress `σ(p, q) = φ(p) q^m`. -/
noncomputable def powerLawStress (φ : ℝ → ℝ) (m p q : ℝ) : ℝ :=
  φ p * q ^ m

@[simp] theorem powerLawStress_apply (φ : ℝ → ℝ) (m p q : ℝ) :
    powerLawStress φ m p q = φ p * q ^ m := by
  rfl

/-- Exact `q`-derivative of `powerLawStress φ m p q` for `q > 0`. -/
theorem hasDerivAt_powerLawStress_q (φ : ℝ → ℝ) {m p q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun q' ↦ powerLawStress φ m p q') (φ p * (m * q ^ (m - 1))) q := by
  simpa [powerLawStress_apply] using
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))).const_mul (φ p)

/-- **Strict Parabolicity (`σ_q > 0`)**: for `m > 0`, `φ(p) > 0`, and `q > 0`, the power-law
viscoplastic stress satisfies `∂_q σ(p, q) > 0`. -/
theorem deriv_powerLawStress_q_pos {φ : ℝ → ℝ} {m p q : ℝ}
    (hm : 0 < m) (hφ : 0 < φ p) (hq : 0 < q) :
    0 < deriv (fun q' ↦ powerLawStress φ m p q') q := by
  rw [(hasDerivAt_powerLawStress_q φ hq).deriv]
  exact mul_pos hφ (mul_pos hm (Real.rpow_pos_of_pos hq (m - 1)))

/-- **Equivalence for Power-Law (`main.tex:1247`)**: for `0 < a`, `0 < b`, `0 < m`,
(`hypvp`) for `σ(p, q) = φ(p) q^m` holds if and only if `φ(τ a) = φ(τ b) (b / a)^m` for all
`τ ∈ [1, 2]`. -/
theorem viscoplasticCond_powerLaw_iff (φ : ℝ → ℝ) {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ViscoplasticCond (powerLawStress φ m) a b ↔
      ∀ t ∈ Icc (1 : ℝ) 2, φ (t * a) = φ (t * b) * (b / a) ^ m := by
  rw [viscoplasticCond_iff]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [powerLawStress_apply]
  rw [Real.div_rpow (le_of_lt hb) (le_of_lt ha)]
  have ha_pow : a ^ m ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha m)
  constructor
  · intro h
    calc φ (t * a) = (φ (t * a) * a ^ m) / a ^ m := by field_simp [ha_pow]
      _ = (φ (t * b) * b ^ m) / a ^ m := by rw [h]
      _ = φ (t * b) * (b ^ m / a ^ m) := by ring
  · intro h
    rw [h]
    field_simp [ha_pow]

/-- Explicit `C¹` strictly positive witness `φ(u)` satisfying `φ(t * 1) = φ(t * 3) * 3^m` on
`[1, 2]` via a cubic Hermite interpolation between `3^m` on `(-∞, 2]` and `1` on `[3, ∞)`. -/
noncomputable def viscoplasticWitnessPhi (m u : ℝ) : ℝ :=
  if u ≤ 2 then (3 : ℝ) ^ m
  else if u ≤ 3 then (3 : ℝ) ^ m + (1 - (3 : ℝ) ^ m) * (3 * (u - 2) ^ 2 - 2 * (u - 2) ^ 3)
  else 1

/-- Explicit `C¹` derivative of `viscoplasticWitnessPhi m`. -/
noncomputable def viscoplasticWitnessPhiDeriv (m u : ℝ) : ℝ :=
  if u ≤ 2 then 0
  else if u ≤ 3 then (1 - (3 : ℝ) ^ m) * (6 * (u - 2) - 6 * (u - 2) ^ 2)
  else 0

private lemma tendsto_nhdsWithin_ne_zero {f : ℝ → ℝ} {L : ℝ}
    (hl : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 L)) (hr : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  have heq : 𝓝[≠] (0 : ℝ) = 𝓝[Iio 0 ∪ Ioi 0] (0 : ℝ) := by
    rw [Set.Iio_union_Ioi]
  rw [heq, nhdsWithin_union]
  exact tendsto_sup.mpr ⟨hl, hr⟩

private lemma hasDerivAt_viscoplasticWitnessPhi (m u : ℝ) :
    HasDerivAt (viscoplasticWitnessPhi m) (viscoplasticWitnessPhiDeriv m u) u := by
  set c : ℝ := (3 : ℝ) ^ m
  have hp : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ ↦ c + (1 - c) * (3 * (s - 2) ^ 2 - 2 * (s - 2) ^ 3))
      ((1 - c) * (6 * (x - 2) - 6 * (x - 2) ^ 2)) x := fun x ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * (s - 2) ^ 2) (3 * (2 * (x - 2) ^ 1 * 1)) x :=
      (hsub.pow 2).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 2) ^ 3) (2 * (3 * (x - 2) ^ 2 * 1)) x :=
      (hsub.pow 3).const_mul (2 : ℝ)
    convert ((h1.sub h2).const_mul (1 - c)).const_add c using 1; ring
  rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
  · have hev : viscoplasticWitnessPhi m =ᶠ[𝓝 u] fun _ ↦ c := by
      filter_upwards [Iio_mem_nhds hlt2] with s hs
      simp [viscoplasticWitnessPhi, c, le_of_lt hs]
    simpa [viscoplasticWitnessPhiDeriv, le_of_lt hlt2] using
      (hasDerivAt_const u c).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hleft : Tendsto (fun t : ℝ ↦
        t⁻¹ • (viscoplasticWitnessPhi m (2 + t) - viscoplasticWitnessPhi m 2))
        (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hle : 2 + t ≤ 2 := by linarith [mem_Iio.mp ht]
      simp [viscoplasticWitnessPhi, hle]
    have hright : Tendsto (fun t : ℝ ↦
        t⁻¹ • (viscoplasticWitnessPhi m (2 + t) - viscoplasticWitnessPhi m 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hp2 := (hasDerivAt_iff_tendsto_slope_zero.mp (hp 2)).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht ↦ ne_of_gt (mem_Ioi.mp ht))
      simp only [sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at hp2
      refine hp2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have h1 : ¬(2 + t ≤ 2) := by linarith [ht.1]
      have h2 : 2 + t ≤ 3 := by linarith [ht.2]
      simp [viscoplasticWitnessPhi, c, h1, h2]
    simpa [viscoplasticWitnessPhiDeriv] using tendsto_nhdsWithin_ne_zero hleft hright
  · rcases lt_trichotomy u 3 with hlt3 | rfl | hgt3
    · have hev : viscoplasticWitnessPhi m =ᶠ[𝓝 u]
          fun s ↦ c + (1 - c) * (3 * (s - 2) ^ 2 - 2 * (s - 2) ^ 3) := by
        filter_upwards [Ioo_mem_nhds hgt2 hlt3] with s hs
        simp [viscoplasticWitnessPhi, c, not_le.mpr hs.1, le_of_lt hs.2]
      simpa [viscoplasticWitnessPhiDeriv, c, not_le.mpr hgt2, le_of_lt hlt3] using
        (hp u).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hleft : Tendsto (fun t : ℝ ↦
          t⁻¹ • (viscoplasticWitnessPhi m (3 + t) - viscoplasticWitnessPhi m 3))
          (𝓝[<] 0) (𝓝 0) := by
        have hp3 := (hasDerivAt_iff_tendsto_slope_zero.mp (hp 3)).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun t ht ↦ ne_of_lt (mem_Iio.mp ht))
        have hval : (1 - c) * (6 * ((3 : ℝ) - 2) - 6 * ((3 : ℝ) - 2) ^ 2) = 0 := by ring
        rw [hval] at hp3
        refine hp3.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
        have h1 : ¬(3 + t ≤ 2) := by linarith [ht.1]
        have h2 : 3 + t ≤ 3 := by linarith [ht.2]
        simp [viscoplasticWitnessPhi, c, h1, h2, show ¬((3 : ℝ) ≤ 2) by norm_num]
      have hright : Tendsto (fun t : ℝ ↦
          t⁻¹ • (viscoplasticWitnessPhi m (3 + t) - viscoplasticWitnessPhi m 3))
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h1 : ¬(3 + t ≤ 2) := by linarith [mem_Ioi.mp ht]
        have h2 : ¬(3 + t ≤ 3) := by linarith [mem_Ioi.mp ht]
        simp only [viscoplasticWitnessPhi, h1, h2, ↓reduceIte,
          show ¬((3 : ℝ) ≤ 2) by norm_num, le_refl]
        ring
      have hval3 : viscoplasticWitnessPhiDeriv m 3 = 0 := by
        simp only [viscoplasticWitnessPhiDeriv, show ¬((3 : ℝ) ≤ 2) by norm_num, le_refl,
          ↓reduceIte]
        ring
      rw [hval3]
      exact tendsto_nhdsWithin_ne_zero hleft hright
    · have hev : viscoplasticWitnessPhi m =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt3] with s hs
        have hs3 : 3 < s := mem_Ioi.mp hs
        simp [viscoplasticWitnessPhi, show ¬(s ≤ 2) by linarith, show ¬(s ≤ 3) by linarith]
      simpa [viscoplasticWitnessPhiDeriv, show ¬(u ≤ 2) by linarith, not_le.mpr hgt3] using
        (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

/-- **Power-Law Viscoplastic Witness (`main.tex:1244-1249`)**: for every `m > 0`,
`viscoplasticWitnessPhi m` is globally `C¹` and strictly positive on `ℝ`, satisfies (`hypvp`)
for `a = 1`, `b = 3` (with `0 < 1 < 2 < 3 < 6`), ensures strict parabolicity `∂_q σ > 0` for
`q > 0`, and admits rescaled oscillatory weak solutions on `Q = (1, 2) × (-1, 1)`. -/
theorem exists_powerLaw_viscoplastic_witness {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ 1 (viscoplasticWitnessPhi m) ∧
    (∀ u : ℝ, 0 < viscoplasticWitnessPhi m u) ∧
    (∀ p q : ℝ, 0 < q → 0 < deriv (fun q' ↦ powerLawStress (viscoplasticWitnessPhi m) m p q') q) ∧
    ViscoplasticCond (powerLawStress (viscoplasticWitnessPhi m) m) 1 3 ∧
    (∀ n : ℕ, IsViscoplasticWeakSolOn (Ioo (-1 : ℝ) 1)
      (powerLawStress (viscoplasticWitnessPhi m) m)
      (barRescaledU (1 / 2) 1 3 n) (barRescaledV (1 / 2) 1 3 n) (barRescaledVx (1 / 2) 1 3 n)) := by
  have hc_pos : 0 < (3 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
  have hC1 : ContDiff ℝ 1 (viscoplasticWitnessPhi m) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_viscoplasticWitnessPhi m u).differentiableAt, ?_⟩
    have hder : deriv (viscoplasticWitnessPhi m) = viscoplasticWitnessPhiDeriv m :=
      funext fun u ↦ (hasDerivAt_viscoplasticWitnessPhi m u).deriv
    rw [hder]
    have hEq : viscoplasticWitnessPhiDeriv m = fun u ↦
        (1 - (3 : ℝ) ^ m) * (6 * (min (max (u - 2) 0) 1) - 6 * (min (max (u - 2) 0) 1) ^ 2) := by
      ext u
      dsimp only [viscoplasticWitnessPhiDeriv]
      split_ifs with h1 h2
      · rw [max_eq_right (by linarith)]; norm_num
      · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; norm_num
    rw [hEq]
    have hc : Continuous (fun u : ℝ ↦ min (max (u - 2) 0) 1) :=
      ((continuous_id.sub continuous_const).max continuous_const).min continuous_const
    exact continuous_const.mul ((continuous_const.mul hc).sub (continuous_const.mul (hc.pow 2)))
  have hpos : ∀ u : ℝ, 0 < viscoplasticWitnessPhi m u := by
    intro u
    dsimp only [viscoplasticWitnessPhi]
    split_ifs with h1 h2
    · exact hc_pos
    · set s : ℝ := u - 2
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by linarith
      have hp0 : 0 ≤ 3 * s ^ 2 - 2 * s ^ 3 := by nlinarith [sq_nonneg s]
      have hp1 : 3 * s ^ 2 - 2 * s ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - s)]
      have hrew : (3 : ℝ) ^ m + (1 - (3 : ℝ) ^ m) * (3 * s ^ 2 - 2 * s ^ 3) =
          (1 - (3 * s ^ 2 - 2 * s ^ 3)) * (3 : ℝ) ^ m + (3 * s ^ 2 - 2 * s ^ 3) * 1 := by ring
      rw [hrew]
      rcases eq_or_lt_of_le hp0 with h0 | h0
      · rw [← h0]; linarith
      · nlinarith
    · exact one_pos
  have hcond : ViscoplasticCond (powerLawStress (viscoplasticWitnessPhi m) m) 1 3 := by
    rw [viscoplasticCond_powerLaw_iff (viscoplasticWitnessPhi m) (by norm_num) (by norm_num)]
    intro t ht
    have h1 : viscoplasticWitnessPhi m (t * 1) = (3 : ℝ) ^ m := by
      dsimp only [viscoplasticWitnessPhi]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht.2]) h
    have h2 : viscoplasticWitnessPhi m (t * 3) = 1 := by
      dsimp only [viscoplasticWitnessPhi]
      by_cases ht1 : t = 1
      · subst ht1
        simp only [show ¬((1 : ℝ) * 3 ≤ 2) by norm_num, show (1 : ℝ) * 3 ≤ 3 by norm_num,
          ↓reduceIte]
        ring
      · have hgt : 1 < t := lt_of_le_of_ne ht.1 (Ne.symm ht1)
        simp only [show ¬(t * 3 ≤ 2) by linarith, show ¬(t * 3 ≤ 3) by linarith, ↓reduceIte]
    rw [h1, h2]
    norm_num
  refine ⟨hC1, hpos, fun p q hq ↦ deriv_powerLawStress_q_pos hm (hpos p) hq, hcond, fun n ↦ ?_⟩
  exact isViscoplasticWeakSolOn_rescaled (by norm_num) (by norm_num) hcond
    ((hC1.continuous.comp (continuous_id.mul continuous_const)).mul continuous_const).continuousOn n

end Papers.arxiv_2404_18457

end
