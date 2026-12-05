module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.VanishingViscosityPassage
public import Papers.arxiv_2412_09590.WitnessesAndErrata

import Mathlib.MeasureTheory.Integral.Prod

/-!
# General $C^1$ Momentum Limit Passage for the Regularized Euler Alignment System

This module completes the vanishing-viscosity passage in the momentum balance (`\eqref{dmvB2}` in
Section 3 of `arXiv:2412.09590`) for general $C^1([0, T] \times \mathbb{T}^d; \mathbb{R}^d)$ test
vector fields under standard Lean axioms:

1. **Initial Young-measure moment integrability
   (`integrable_youngDensity_youngMomentum_of_energy`)**: proves $L^1(\mathbb{T}^d)$ integrability
   of the barycentric density $\langle (\nu_0)_x; s\rangle$ and momentum
   $\langle (\nu_0)_x; s\mathbf{v}\rangle$ from finite initial mechanical energy.
2. **General `IsC1SpaceTime` momentum limit passage (`momentum_equation_passage`)**: upgrades the
   smooth-spatial time-weighted momentum identity `momentum_weighted_eq_of_smoothSpace` to general
   `IsC1SpaceTime T φ` test fields via uniform $C^1$ spatial mollification
   (`exists_smoothSpace_approx_of_isC1SpaceTime`) and recovers the a.e.-$\tau \in (0, T)$
   cumulative momentum equation `\eqref{dmvB2}` with Reynolds concentration defect $r^M$.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2 (`\eqref{dmvB2}`) and
  Section 3 (vanishing-viscosity passage in `\eqref{viscous momentum equation}`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal RealInnerProductSpace ZeroAtInfty

/-! ### 1. Initial Young-measure moment integrability -/

/-- Torus integrability of `youngDensity` and `youngMomentum` for any Young measure `ν₀` on
$\mathbb{T}^d$ with finite total mechanical energy. -/
lemma integrable_youngDensity_youngMomentum_of_energy {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)} (hν₀ : IsYoungMeasure ν₀)
    (hE : (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν₀ x)) ∧
      Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν₀ x) (energyIntegrand γ)) volume) :
    Integrable (fun x : PeriodicTorus d ↦ youngDensity (ν₀ x)) volume ∧
    Integrable (fun x : PeriodicTorus d ↦ youngMomentum (ν₀ x)) volume := by
  have hγ1 : 1 < γ := by linarith
  let C_e : ℝ := max (2 : ℝ) (γ - 1)
  have hdom : Integrable (fun x : PeriodicTorus d ↦
      1 + C_e * youngPairing (ν₀ x) (energyIntegrand γ)) volume :=
    (integrable_const (1 : ℝ)).add (hE.2.const_mul C_e)
  have hEz_mom : ∀ {μ : Measure (StateSpace d)} [IsProbabilityMeasure μ],
      Integrable (energyIntegrand γ) μ →
      Integrable (@stateDensity d) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) μ := fun {μ} _ hEm ↦ by
    have hE' : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ :=
      (hEm.const_mul (max (γ - 1) 2)).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
            (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
          exact stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
    obtain ⟨_, hs, hsv, _⟩ := integrable_state_moments_of_energy hγ hE'
    exact ⟨hs, hsv⟩
  have hρ_sm : StronglyMeasurable (fun x : PeriodicTorus d ↦ youngDensity (ν₀ x)) := by
    simp_rw [youngDensity_def]
    exact hν₀.stronglyMeasurable_youngPairing (continuous_stateDensity d).stronglyMeasurable
  have hρ_int : Integrable (fun x : PeriodicTorus d ↦ youngDensity (ν₀ x)) volume := by
    refine hdom.mono' hρ_sm.aestronglyMeasurable ?_
    filter_upwards [hE.1] with x hxE
    have := hν₀.isProbabilityMeasure x
    obtain ⟨hs, _⟩ := hEz_mom hxE
    have hnn : 0 ≤ youngDensity (ν₀ x) := by
      rw [youngDensity_def, youngPairing_apply]
      exact integral_nonneg fun z ↦ stateDensity_nonneg z
    rw [Real.norm_of_nonneg hnn, youngDensity_def]
    have hpt : ∀ z : StateSpace d,
        stateDensity z ≤ 1 + C_e * energyIntegrand γ z := fun z ↦ by
      have h1 : stateDensity z ≤ 1 + stateDensity z ^ γ :=
        self_le_one_add_rpow (by linarith) (stateDensity_nonneg z)
      have h2 : stateDensity z ^ γ ≤ max (γ - 1) 2 * energyIntegrand γ z :=
        (le_add_of_nonneg_right (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _))).trans
          (stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
      have h3 : max (γ - 1) 2 = C_e := max_comm _ _
      rw [h3] at h2
      linarith
    calc youngPairing (ν₀ x) stateDensity
        ≤ youngPairing (ν₀ x) (fun z ↦ 1 + C_e * energyIntegrand γ z) :=
          youngPairing_mono_ae hs ((integrable_const 1).add (hxE.const_mul C_e))
            (Eventually.of_forall hpt)
      _ = 1 + C_e * youngPairing (ν₀ x) (energyIntegrand γ) := by
          rw [youngPairing_apply, integral_add (integrable_const 1) (hxE.const_mul C_e),
            integral_const, integral_const_mul, probReal_univ, one_smul, youngPairing_apply]
  have hm_sum : StronglyMeasurable fun x : PeriodicTorus d ↦
      ∑ i : Fin d, youngPairing (ν₀ x)
        (fun z ↦ ⟪stateDensity z • stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) •
        EuclideanSpace.single i (1 : ℝ) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin d))
      (by simp [stronglyMeasurable_const]) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact ((hν₀.stronglyMeasurable_youngPairing
      (Continuous.inner (𝕜 := ℝ) ((continuous_stateDensity d).smul (continuous_stateVel d))
        (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
        ).stronglyMeasurable).smul_const (EuclideanSpace.single i (1 : ℝ))).add ih
  have hae_eq : (fun x : PeriodicTorus d ↦
      ∑ i : Fin d, youngPairing (ν₀ x)
        (fun z ↦ ⟪stateDensity z • stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) •
        EuclideanSpace.single i (1 : ℝ)) =ᵐ[volume]
      fun x ↦ youngMomentum (ν₀ x) := by
    filter_upwards [hE.1] with x hxE
    have := hν₀.isProbabilityMeasure x
    obtain ⟨_, hsv⟩ := hEz_mom hxE
    have hcoord : ∀ i : Fin d,
        youngPairing (ν₀ x)
          (fun z ↦ ⟪stateDensity z • stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) =
          youngMomentum (ν₀ x) i := fun i ↦ by
      have hin := inner_youngVecPairing hsv (EuclideanSpace.single i (1 : ℝ))
      rw [youngMomentum_def] at *; simpa [EuclideanSpace.inner_single_right] using hin.symm
    simp_rw [hcoord]
    ext j; simp [Pi.single_apply]
  have hm_int : Integrable (fun x : PeriodicTorus d ↦ youngMomentum (ν₀ x)) volume := by
    refine hdom.mono' (hm_sum.aestronglyMeasurable.congr hae_eq) ?_
    filter_upwards [hE.1] with x hxE
    have := hν₀.isProbabilityMeasure x
    obtain ⟨_, hsv⟩ := hEz_mom hxE
    rw [youngMomentum_def, youngVecPairing_def]
    calc ‖∫ z, stateDensity z • stateVel z ∂(ν₀ x)‖
        ≤ ∫ z, ‖stateDensity z • stateVel z‖ ∂(ν₀ x) := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (1 + C_e * energyIntegrand γ z) ∂(ν₀ x) := by
          refine integral_mono_ae hsv.norm
            ((integrable_const (1 : ℝ)).add (hxE.const_mul C_e)) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg z)]
          have h1 := stateDensity_mul_norm_stateVel_le (by linarith : 1 ≤ γ) z
          have h2 : stateGrowth γ z ≤ 1 + C_e * energyIntegrand γ z :=
            stateGrowth_le_one_add_energyIntegrand hγ1 z
          have h3 : 0 ≤ energyIntegrand γ z := energyIntegrand_nonneg hγ1 z
          have hC : 0 ≤ C_e := by positivity
          nlinarith
      _ = 1 + C_e * youngPairing (ν₀ x) (energyIntegrand γ) := by
          rw [integral_add (integrable_const 1) (hxE.const_mul C_e), integral_const,
            integral_const_mul, probReal_univ, one_smul, youngPairing_apply]
  exact ⟨hρ_int, hm_int⟩

/-! ### 2. Modular approximation lemmas for spatial mollification in the momentum equation -/

private lemma torusPartDeriv_sub_fn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f g : PeriodicTorus d → E} (hf : IsC1Torus f) (hg : IsC1Torus g)
    (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ f z - g z) x = torusPartDeriv j f x - torusPartDeriv j g x := by
  have hd := ((hf.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt.sub
    (hg.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt).fderiv
  have hl : torusLift (fun z ↦ f z - g z) = torusLift f - torusLift g := by
    ext y; rw [Pi.sub_apply, torusLift_def, torusLift_def, torusLift_def]
  rw [torusPartDeriv_def, hl, hd]; simp [torusPartDeriv_def]

private lemma torusConvDeriv_sub_fn {d : ℕ}
    {φ₁ φ₂ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsC1Torus φ₁) (h₂ : IsC1Torus φ₂) (x : PeriodicTorus d)
    (v : EuclideanSpace ℝ (Fin d)) :
    torusConvDeriv (fun y ↦ φ₁ y - φ₂ y) x v =
      torusConvDeriv φ₁ x v - torusConvDeriv φ₂ x v := by
  simp only [torusConvDeriv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartDeriv_sub_fn j h₁ h₂ x, smul_sub]

private lemma torusDiv_sub_fn {d : ℕ}
    {φ₁ φ₂ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsC1Torus φ₁) (h₂ : IsC1Torus φ₂) (x : PeriodicTorus d) :
    torusDiv (fun y ↦ φ₁ y - φ₂ y) x = torusDiv φ₁ x - torusDiv φ₂ x := by
  simp only [torusDiv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [torusPartDeriv_sub_fn i h₁ h₂ x, PiLp.sub_apply]

/-- Linear momentum pairing convergence along a $C^1$-approximating test sequence `φ_seq`. -/
private lemma tendsto_linear_momentum_approx {d : ℕ} {T : ℝ} (hT : 0 < T)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hm_lim_Q : Integrable (fun p : ℝ × PeriodicTorus d ↦ youngMomentum (ν p))
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hν₀_m : Integrable (fun x : PeriodicTorus d ↦ youngMomentum (ν₀ x)) volume)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ)
    {φ_seq : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ_seq_c1 : ∀ n, IsC1SpaceTime T (φ_seq n))
    (hdelta : ∀ δ > 0, ∀ᶠ n in atTop,
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, ‖φ_seq n t x - φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
        ‖spaceTimeDt T (φ_seq n) t x - spaceTimeDt T φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, torusC1Norm (fun x ↦ φ_seq n t x - φ t x) ≤ (1 + (d : ℝ)) * δ))
    {g : ℝ → ℝ} (hg_cont : Continuous g) {Cg : ℝ} (hCg : ∀ t, ‖g t‖ ≤ Cg)
    (G_cc : C_c(ℝ, ℝ)) :
    Tendsto (fun n ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ x, ⟪youngMomentum (ν (τ, x)), φ_seq n τ x⟫) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ τ x⟫)) ∧
    Tendsto (fun n ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ x, ⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫)) ∧
    Tendsto (fun n ↦ ∫ t in Ioo 0 T, G_cc t *
        ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T (φ_seq n) t x⟫) atTop
      (𝓝 (∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫)) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have hCg' : ∀ t, |g t| ≤ max Cg 0 := fun t ↦
    (Real.norm_eq_abs _ ▸ hCg t).trans (le_max_left _ _)
  let BG : ℝ := ‖G_cc.toBoundedContinuousFunction‖
  have hBG_nn : 0 ≤ BG := norm_nonneg _
  have hG_bd : ∀ t, |G_cc t| ≤ BG := fun t ↦ Real.norm_eq_abs _ ▸
    BoundedContinuousFunction.norm_coe_le_norm G_cc.toBoundedContinuousFunction t
  have hK_comp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  have hae_Ioo : ∀ᵐ p ∂μ_Q, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  obtain ⟨B_φ, hB_φ⟩ := (hK_comp.image_of_continuousOn hφ.continuousOn.norm).bddAbove
  obtain ⟨B_dt, hB_dt⟩ :=
    (hK_comp.image_of_continuousOn hφ.continuousOn_spaceTimeDt.norm).bddAbove
  have hφ_mQ : AEStronglyMeasurable (uncurry φ) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hφ.continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hdt_mQ : AEStronglyMeasurable (uncurry (spaceTimeDt T φ)) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hφ.continuousOn_spaceTimeDt.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hφ_bd : ∀ᵐ p ∂μ_Q, ‖φ p.1 p.2‖ ≤ max B_φ 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_φ ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hdt_bd : ∀ᵐ p ∂μ_Q, ‖spaceTimeDt T φ p.1 p.2‖ ≤ max B_dt 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_dt ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hF_end_l : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ⟪youngMomentum (ν p), φ p.1 p.2⟫) μ_Q :=
    (bdd_inner_vec_on_Q hφ_mQ hφ_bd hm_lim_Q).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hF_dt_Q : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫) μ_Q :=
    (bdd_inner_vec_on_Q hdt_mQ hdt_bd hm_lim_Q).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have ht_end : Tendsto (fun n ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ x, ⟪youngMomentum (ν (τ, x)), φ_seq n τ x⟫) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ τ x⟫)) := by
    rw [Metric.tendsto_nhds]
    intro ε_tol hε_tol
    let M_m : ℝ := ∫ p, ‖youngMomentum (ν p)‖ ∂μ_Q
    have hM_nn : 0 ≤ M_m := integral_nonneg fun _ ↦ norm_nonneg _
    let denom : ℝ := max Cg 0 * M_m + 1
    have hden_pos : 0 < denom := by positivity
    let δ : ℝ := ε_tol / (2 * denom)
    have hδ_pos : 0 < δ := div_pos hε_tol (mul_pos zero_lt_two hden_pos)
    filter_upwards [hdelta δ hδ_pos] with n ⟨hnv, _, _⟩
    have hφn_mQ : AEStronglyMeasurable (uncurry (φ_seq n)) μ_Q := by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
      exact ((hφ_seq_c1 n).continuousOn.aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    obtain ⟨Bn, hBn⟩ := (hK_comp.image_of_continuousOn (hφ_seq_c1 n).continuousOn.norm).bddAbove
    have hφn_bd : ∀ᵐ p ∂μ_Q, ‖φ_seq n p.1 p.2‖ ≤ max Bn 0 :=
      hae_Ioo.mono fun p hp ↦
        (hBn ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
    have hi_n : Integrable (fun p : ℝ × PeriodicTorus d ↦
        g p.1 * ⟪youngMomentum (ν p), φ_seq n p.1 p.2⟫) μ_Q :=
      ((bdd_inner_vec_on_Q hφn_mQ hφn_bd hm_lim_Q).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _)).bdd_mul
        (hg_cont.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hCg p.1)
    have hi_0 : Integrable (fun p : ℝ × PeriodicTorus d ↦
        g p.1 * ⟪youngMomentum (ν p), φ p.1 p.2⟫) μ_Q :=
      hF_end_l.bdd_mul (hg_cont.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hCg p.1)
    have h1 : (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ_seq n τ x⟫) =
        ∫ p, g p.1 * ⟪youngMomentum (ν p), φ_seq n p.1 p.2⟫ ∂μ_Q := by
      rw [integral_prod _ hi_n]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ (integral_const_mul _ _).symm)
    have h2 : (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) =
        ∫ p, g p.1 * ⟪youngMomentum (ν p), φ p.1 p.2⟫ ∂μ_Q := by
      rw [integral_prod _ hi_0]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ (integral_const_mul _ _).symm)
    rw [Real.dist_eq, h1, h2, ← integral_sub_fn' hi_n hi_0]
    have hle : |∫ p, (g p.1 * ⟪youngMomentum (ν p), φ_seq n p.1 p.2⟫ -
          g p.1 * ⟪youngMomentum (ν p), φ p.1 p.2⟫) ∂μ_Q| ≤
        (max Cg 0 * δ) * M_m := by
      calc |∫ p, (g p.1 * ⟪youngMomentum (ν p), φ_seq n p.1 p.2⟫ -
              g p.1 * ⟪youngMomentum (ν p), φ p.1 p.2⟫) ∂μ_Q|
          ≤ ∫ p, ‖g p.1 * ⟪youngMomentum (ν p), φ_seq n p.1 p.2⟫ -
              g p.1 * ⟪youngMomentum (ν p), φ p.1 p.2⟫‖ ∂μ_Q :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ p, (max Cg 0 * δ) * ‖youngMomentum (ν p)‖ ∂μ_Q := by
            refine integral_mono_ae (int_sub_fn hi_n hi_0).norm
              (hm_lim_Q.norm.const_mul (max Cg 0 * δ)) (hae_Ioo.mono fun p hp ↦ ?_)
            dsimp only
            rw [← mul_sub, ← inner_sub_right, Real.norm_eq_abs, abs_mul]
            have hcs : |⟪youngMomentum (ν p), φ_seq n p.1 p.2 - φ p.1 p.2⟫| ≤
                ‖youngMomentum (ν p)‖ * δ :=
              (abs_real_inner_le_norm (youngMomentum (ν p))
                (φ_seq n p.1 p.2 - φ p.1 p.2)).trans
                (mul_le_mul_of_nonneg_left (hnv p.1 (Ioo_subset_Icc_self hp) p.2)
                  (norm_nonneg _))
            exact (mul_le_mul (hCg' p.1) hcs (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)
        _ = (max Cg 0 * δ) * M_m := integral_const_mul _ _
    have hlt : (max Cg 0 * δ) * M_m < ε_tol := by
      have hprod : max Cg 0 * M_m < denom := by dsimp only [denom]; linarith
      calc (max Cg 0 * δ) * M_m = (max Cg 0 * M_m) * δ := by ring
        _ ≤ denom * δ := mul_le_mul_of_nonneg_right hprod.le hδ_pos.le
        _ = ε_tol / 2 := by dsimp only [δ]; field_simp [hden_pos.ne']
        _ < ε_tol := by linarith
    exact hle.trans_lt hlt
  have ht_init : Tendsto (fun n ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ x, ⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫)) := by
    have ht0 : Tendsto (fun n ↦ ∫ x, ⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫)) := by
      rw [Metric.tendsto_nhds]
      intro ε_tol hε_tol
      let M0 : ℝ := ∫ x, ‖youngMomentum (ν₀ x)‖
      have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ ↦ norm_nonneg _
      let denom : ℝ := M0 + 1
      have hden_pos : 0 < denom := by positivity
      let δ : ℝ := ε_tol / (2 * denom)
      have hδ_pos : 0 < δ := div_pos hε_tol (mul_pos zero_lt_two hden_pos)
      filter_upwards [hdelta δ hδ_pos] with n ⟨hnv, _, _⟩
      have hi_n : Integrable (fun x ↦ ⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫) volume := by
        have hc := ((hφ_seq_c1 n).isC1Torus ⟨le_rfl, hT.le⟩).continuous
        obtain ⟨B, hB⟩ := (isCompact_univ.image hc.norm).bddAbove
        exact (hν₀_m.norm.const_mul (max B 0)).mono'
          (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd
            |>.comp_aestronglyMeasurable
              (hν₀_m.aestronglyMeasurable.prodMk hc.aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm (youngMomentum (ν₀ x)) (φ_seq n 0 x)).trans
              (mul_le_mul_of_nonneg_left ((hB ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _))
                (norm_nonneg _)) |>.trans_eq (mul_comm _ _))
      have hi_0 : Integrable (fun x ↦ ⟪youngMomentum (ν₀ x), φ 0 x⟫) volume := by
        have hc := (hφ.isC1Torus ⟨le_rfl, hT.le⟩).continuous
        obtain ⟨B, hB⟩ := (isCompact_univ.image hc.norm).bddAbove
        exact (hν₀_m.norm.const_mul (max B 0)).mono'
          (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd
            |>.comp_aestronglyMeasurable
              (hν₀_m.aestronglyMeasurable.prodMk hc.aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm (youngMomentum (ν₀ x)) (φ 0 x)).trans
              (mul_le_mul_of_nonneg_left ((hB ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _))
                (norm_nonneg _)) |>.trans_eq (mul_comm _ _))
      rw [Real.dist_eq, ← integral_sub_fn' hi_n hi_0]
      have hle : |∫ x, (⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫ -
            ⟪youngMomentum (ν₀ x), φ 0 x⟫)| ≤ δ * M0 := by
        calc |∫ x, (⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫ - ⟪youngMomentum (ν₀ x), φ 0 x⟫)|
            ≤ ∫ x, ‖⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫ - ⟪youngMomentum (ν₀ x), φ 0 x⟫‖ :=
              Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          _ ≤ ∫ x, δ * ‖youngMomentum (ν₀ x)‖ := by
              refine integral_mono_ae (int_sub_fn hi_n hi_0).norm (hν₀_m.norm.const_mul δ)
                (Eventually.of_forall fun x ↦ ?_)
              dsimp only; rw [← inner_sub_right, Real.norm_eq_abs]
              exact ((abs_real_inner_le_norm (youngMomentum (ν₀ x))
                (φ_seq n 0 x - φ 0 x)).trans
                (mul_le_mul_of_nonneg_left (hnv 0 ⟨le_rfl, hT.le⟩ x) (norm_nonneg _))).trans_eq
                (mul_comm _ _)
          _ = δ * M0 := integral_const_mul _ _
      have hlt : δ * M0 < ε_tol := by
        have hprod : M0 < denom := by dsimp only [denom]; linarith
        calc δ * M0 = M0 * δ := mul_comm _ _
          _ ≤ denom * δ := mul_le_mul_of_nonneg_right hprod.le hδ_pos.le
          _ = ε_tol / 2 := by dsimp only [δ]; field_simp [hden_pos.ne']
          _ < ε_tol := by linarith
      exact hle.trans_lt hlt
    have hmul := ht0.const_mul (∫ τ in Ioo 0 T, g τ)
    have hrw : ∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫ =
        (∫ τ in Ioo 0 T, g τ) * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫ := by
      rw [integral_mul_const]
    rw [hrw]
    exact hmul.congr fun n ↦ by symm; rw [integral_mul_const]
  have ht_dt : Tendsto (fun n ↦ ∫ t in Ioo 0 T, G_cc t *
        ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T (φ_seq n) t x⟫) atTop
      (𝓝 (∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫)) := by
    rw [Metric.tendsto_nhds]
    intro ε_tol hε_tol
    let M_m : ℝ := ∫ p, ‖youngMomentum (ν p)‖ ∂μ_Q
    have hM_nn : 0 ≤ M_m := integral_nonneg fun _ ↦ norm_nonneg _
    let denom : ℝ := BG * M_m + 1
    have hden_pos : 0 < denom := by positivity
    let δ : ℝ := ε_tol / (2 * denom)
    have hδ_pos : 0 < δ := div_pos hε_tol (mul_pos zero_lt_two hden_pos)
    filter_upwards [hdelta δ hδ_pos] with n ⟨_, hndt, _⟩
    have hdtn_mQ : AEStronglyMeasurable (uncurry (spaceTimeDt T (φ_seq n))) μ_Q := by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
      exact ((hφ_seq_c1 n).continuousOn_spaceTimeDt.aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    obtain ⟨Bn, hBn⟩ :=
      (hK_comp.image_of_continuousOn (hφ_seq_c1 n).continuousOn_spaceTimeDt.norm).bddAbove
    have hdtn_bd : ∀ᵐ p ∂μ_Q, ‖spaceTimeDt T (φ_seq n) p.1 p.2‖ ≤ max Bn 0 :=
      hae_Ioo.mono fun p hp ↦
        (hBn ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
    have hi_n : Integrable (fun p : ℝ × PeriodicTorus d ↦
        G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T (φ_seq n) p.1 p.2⟫) μ_Q :=
      ((bdd_inner_vec_on_Q hdtn_mQ hdtn_bd hm_lim_Q).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _)).bdd_mul
        (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ Real.norm_eq_abs _ ▸ hG_bd p.1)
    have hi_0 : Integrable (fun p : ℝ × PeriodicTorus d ↦
        G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫) μ_Q :=
      hF_dt_Q.bdd_mul (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ Real.norm_eq_abs _ ▸ hG_bd p.1)
    have h1 : (∫ t in Ioo 0 T, G_cc t *
          ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T (φ_seq n) t x⟫) =
        ∫ p, G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T (φ_seq n) p.1 p.2⟫ ∂μ_Q := by
      rw [integral_prod _ hi_n]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    have h2 : (∫ t in Ioo 0 T, G_cc t *
          ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫) =
        ∫ p, G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫ ∂μ_Q := by
      rw [integral_prod _ hi_0]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [Real.dist_eq, h1, h2, ← integral_sub_fn' hi_n hi_0]
    have hle : |∫ p, (G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T (φ_seq n) p.1 p.2⟫ -
          G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫) ∂μ_Q| ≤
        (BG * δ) * M_m := by
      calc |∫ p, (G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T (φ_seq n) p.1 p.2⟫ -
              G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫) ∂μ_Q|
          ≤ ∫ p, ‖G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T (φ_seq n) p.1 p.2⟫ -
              G_cc p.1 * ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫‖ ∂μ_Q :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ p, (BG * δ) * ‖youngMomentum (ν p)‖ ∂μ_Q := by
            refine integral_mono_ae (int_sub_fn hi_n hi_0).norm
              (hm_lim_Q.norm.const_mul (BG * δ)) (hae_Ioo.mono fun p hp ↦ ?_)
            dsimp only
            rw [← mul_sub, ← inner_sub_right, Real.norm_eq_abs, abs_mul]
            have hcs : |⟪youngMomentum (ν p),
                spaceTimeDt T (φ_seq n) p.1 p.2 - spaceTimeDt T φ p.1 p.2⟫| ≤
                ‖youngMomentum (ν p)‖ * δ :=
              (abs_real_inner_le_norm (youngMomentum (ν p))
                (spaceTimeDt T (φ_seq n) p.1 p.2 - spaceTimeDt T φ p.1 p.2)).trans
                (mul_le_mul_of_nonneg_left (hndt p.1 (Ioo_subset_Icc_self hp) p.2)
                  (norm_nonneg _))
            exact (mul_le_mul (hG_bd p.1) hcs (abs_nonneg _) hBG_nn).trans_eq (by ring)
        _ = (BG * δ) * M_m := integral_const_mul _ _
    have hlt : (BG * δ) * M_m < ε_tol := by
      have hprod : BG * M_m < denom := by dsimp only [denom]; linarith
      calc (BG * δ) * M_m = (BG * M_m) * δ := by ring
        _ ≤ denom * δ := mul_le_mul_of_nonneg_right hprod.le hδ_pos.le
        _ = ε_tol / 2 := by dsimp only [δ]; field_simp [hden_pos.ne']
        _ < ε_tol := by linarith
    exact hle.trans_lt hlt
  exact ⟨ht_end, ht_init, ht_dt⟩

/-- Convective, pressure, and Reynolds defect convergence along a $C^1$-approximating sequence. -/
private lemma tendsto_conv_press_defect_approx {d : ℕ} {T lam γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    {φ_sub : ℕ → ℕ} {d_E D_nl D : ℝ → ℝ}
    {rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hdef : ExtractedDefectPackage T lam γ E₀ ρ u ν φ_sub d_E D_nl D rM)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ)
    {φ_seq : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ_seq_c1 : ∀ n, IsC1SpaceTime T (φ_seq n))
    (hdelta : ∀ δ > 0, ∀ᶠ n in atTop,
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, ‖φ_seq n t x - φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
        ‖spaceTimeDt T (φ_seq n) t x - spaceTimeDt T φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, torusC1Norm (fun x ↦ φ_seq n t x - φ t x) ≤ (1 + (d : ℝ)) * δ))
    (G_cc : C_c(ℝ, ℝ)) :
    Tendsto (fun n ↦
        (∫ t in Ioo 0 T, G_cc t * ∫ x,
          (youngPairing (ν (t, x))
            (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_seq n t) x (stateVel z), stateVel z⟫) +
            youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ_seq n t) x)) +
        ∫ t in Ioo 0 T, G_cc t * momentumDefectPairing (rM t) (φ_seq n t)) atTop
      (𝓝 ((∫ t in Ioo 0 T, G_cc t * ∫ x,
          (youngPairing (ν (t, x))
            (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
            youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ t) x)) +
        ∫ t in Ioo 0 T, G_cc t * momentumDefectPairing (rM t) (φ t))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hγ_sub : 0 ≤ γ - 1 := by linarith
  let BG : ℝ := ‖G_cc.toBoundedContinuousFunction‖
  have hBG_nn : 0 ≤ BG := norm_nonneg _
  have hG_bd : ∀ t, |G_cc t| ≤ BG := fun t ↦ Real.norm_eq_abs _ ▸
    BoundedContinuousFunction.norm_coe_le_norm G_cc.toBoundedContinuousFunction t
  have hae_Ioo : ∀ᵐ p ∂μ_Q, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  obtain ⟨_, _, _, _, hae_E_Q⟩ := viscous_limit_density_momentum_integrable hT hγ hE₀ hlim
  obtain ⟨hF_conv_Q, hF_press_Q⟩ := convective_pressure_integrable_Q hT hγ hE₀ hlim hφ
  have hH_def_int : IntegrableOn (fun t ↦ momentumDefectPairing (rM t) (φ t)) (Ioo 0 T) volume :=
    (hdef.reynolds_limit φ hφ).1
  have ht_cp : Tendsto (fun n ↦ ∫ t in Ioo 0 T, G_cc t * ∫ x,
        (youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_seq n t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ_seq n t) x)) atTop
      (𝓝 (∫ t in Ioo 0 T, G_cc t * ∫ x,
        (youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ t) x))) := by
    rw [Metric.tendsto_nhds]
    intro ε_tol hε_tol
    let M_E : ℝ := ∫ p, youngPairing (ν p) (energyIntegrand γ) ∂μ_Q
    have hME_nn : 0 ≤ M_E := integral_nonneg fun p ↦ by
      rw [youngPairing_apply]; exact integral_nonneg (energyIntegrand_nonneg (by linarith))
    let C_cp : ℝ := BG * (1 + (d : ℝ)) * (2 + (d : ℝ) * (γ - 1)) * M_E + 1
    have hC_pos : 0 < C_cp := by positivity
    let δ : ℝ := ε_tol / (2 * C_cp)
    have hδ_pos : 0 < δ := div_pos hε_tol (mul_pos zero_lt_two hC_pos)
    filter_upwards [hdelta δ hδ_pos] with n ⟨_, _, hnc1⟩
    obtain ⟨hcn_Q, hpn_Q⟩ := convective_pressure_integrable_Q hT hγ hE₀ hlim (hφ_seq_c1 n)
    have hi_n : Integrable (fun p : ℝ × PeriodicTorus d ↦ G_cc p.1 *
        (youngPairing (ν p)
          (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) +
          youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ_seq n p.1) p.2)) μ_Q :=
      (int_add_fn hcn_Q hpn_Q).bdd_mul
        (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ Real.norm_eq_abs _ ▸ hG_bd p.1)
    have hi_0 : Integrable (fun p : ℝ × PeriodicTorus d ↦ G_cc p.1 *
        (youngPairing (ν p)
          (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) +
          youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ p.1) p.2)) μ_Q :=
      (int_add_fn hF_conv_Q hF_press_Q).bdd_mul
        (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ Real.norm_eq_abs _ ▸ hG_bd p.1)
    have h1 : (∫ t in Ioo 0 T, G_cc t * ∫ x,
        (youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_seq n t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ_seq n t) x)) =
        ∫ p, G_cc p.1 * (youngPairing (ν p)
          (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) +
          youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ_seq n p.1) p.2) ∂μ_Q := by
      rw [integral_prod _ hi_n]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    have h2 : (∫ t in Ioo 0 T, G_cc t * ∫ x,
        (youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ t) x)) =
        ∫ p, G_cc p.1 * (youngPairing (ν p)
          (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) +
          youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ p.1) p.2) ∂μ_Q := by
      rw [integral_prod _ hi_0]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [Real.dist_eq, h1, h2, ← integral_sub_fn' hi_n hi_0]
    let K_δ : ℝ := BG * (1 + (d : ℝ)) * (2 + (d : ℝ) * (γ - 1)) * δ
    have hle : |∫ p, (G_cc p.1 * (youngPairing (ν p)
          (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) +
          youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ_seq n p.1) p.2) -
        G_cc p.1 * (youngPairing (ν p)
          (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) +
          youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ p.1) p.2)) ∂μ_Q| ≤ K_δ * M_E := by
      calc |∫ p, _ ∂μ_Q|
          ≤ ∫ p, ‖G_cc p.1 * (youngPairing (ν p)
              (fun z ↦ stateDensity z *
                ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) +
              youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ_seq n p.1) p.2) -
            G_cc p.1 * (youngPairing (ν p)
              (fun z ↦ stateDensity z *
                ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) +
              youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ p.1) p.2)‖ ∂μ_Q :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ p, K_δ * youngPairing (ν p) (energyIntegrand γ) ∂μ_Q := by
            refine integral_mono_ae (int_sub_fn hi_n hi_0).norm
              (hlim.energy_integrable_prod.const_mul K_δ)
              ((hae_Ioo.and hae_E_Q).mono fun p ⟨hp, hpE⟩ ↦ ?_)
            dsimp only
            have ht_cc : p.1 ∈ Icc 0 T := Ioo_subset_Icc_self hp
            have hc1_n := (hφ_seq_c1 n).isC1Torus ht_cc
            have hc1_0 := hφ.isC1Torus ht_cc
            have hc1_sub : IsC1Torus (fun x ↦ φ_seq n p.1 x - φ p.1 x) := hc1_n.sub hc1_0
            have hc_cont : ∀ (ψ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
                Continuous (fun z : StateSpace d ↦ torusConvDeriv ψ p.2 (stateVel z)) :=
              fun ψ ↦ by
                simp_rw [torusConvDeriv_def]
                exact Finset.induction_on (Finset.univ : Finset (Fin d)) continuous_const
                  fun j s hj ih ↦ by
                    simp_rw [Finset.sum_insert hj]
                    exact (((EuclideanSpace.proj j).continuous.comp
                      (continuous_stateVel d)).smul continuous_const).add ih
            have hc_int : ∀ {ψ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)},
                IsC1Torus ψ → Integrable (fun z : StateSpace d ↦
                  stateDensity z * ⟪torusConvDeriv ψ p.2 (stateVel z), stateVel z⟫) (ν p) :=
              fun {ψ} hψ ↦ (hpE.const_mul (2 * torusC1Norm ψ)).mono'
                ((continuous_stateDensity d).mul
                  (Continuous.inner (𝕜 := ℝ) (hc_cont ψ)
                    (continuous_stateVel d))).aestronglyMeasurable
                (Eventually.of_forall fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stateDensity_nonneg z)]
                  have hcs : |⟪torusConvDeriv ψ p.2 (stateVel z), stateVel z⟫| ≤
                      torusC1Norm ψ * ‖stateVel z‖ ^ 2 :=
                    ((abs_real_inner_le_norm (torusConvDeriv ψ p.2 (stateVel z))
                      (stateVel z)).trans (mul_le_mul_of_nonneg_right
                        (norm_torusConvDeriv_le hψ p.2 (stateVel z)) (norm_nonneg _))).trans_eq
                      (by ring)
                  have he : stateDensity z * ‖stateVel z‖ ^ 2 ≤ 2 * energyIntegrand γ z := by
                    rw [energyIntegrand_def]
                    linarith [pressurePotential_nonneg (by linarith : 1 < γ) (stateDensity z)]
                  calc stateDensity z * |⟪torusConvDeriv ψ p.2 (stateVel z), stateVel z⟫|
                      ≤ stateDensity z * (torusC1Norm ψ * ‖stateVel z‖ ^ 2) :=
                        mul_le_mul_of_nonneg_left hcs (stateDensity_nonneg z)
                    _ = torusC1Norm ψ * (stateDensity z * ‖stateVel z‖ ^ 2) := by ring
                    _ ≤ torusC1Norm ψ * (2 * energyIntegrand γ z) :=
                        mul_le_mul_of_nonneg_left he (torusC1Norm_nonneg hψ)
                    _ = 2 * torusC1Norm ψ * energyIntegrand γ z := by ring)
            have hconv_diff : |youngPairing (ν p)
                  (fun z ↦ stateDensity z *
                    ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) -
                youngPairing (ν p)
                  (fun z ↦ stateDensity z *
                    ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫)| ≤
                ((1 + (d : ℝ)) * δ * 2) * youngPairing (ν p) (energyIntegrand γ) := by
              rw [youngPairing_apply, youngPairing_apply,
                ← integral_sub_fn' (hc_int hc1_n) (hc_int hc1_0)]
              have heq : (fun z : StateSpace d ↦
                  stateDensity z * ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫ -
                  stateDensity z * ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) =
                fun z ↦ stateDensity z *
                  ⟪torusConvDeriv (fun y ↦ φ_seq n p.1 y - φ p.1 y) p.2 (stateVel z),
                    stateVel z⟫ :=
                funext fun z ↦ by
                  rw [torusConvDeriv_sub_fn hc1_n hc1_0 p.2 (stateVel z), inner_sub_left, mul_sub]
              rw [heq]
              calc |∫ z, stateDensity z *
                      ⟪torusConvDeriv (fun y ↦ φ_seq n p.1 y - φ p.1 y) p.2 (stateVel z),
                        stateVel z⟫ ∂(ν p)|
                  ≤ ∫ z, ‖stateDensity z *
                      ⟪torusConvDeriv (fun y ↦ φ_seq n p.1 y - φ p.1 y) p.2 (stateVel z),
                        stateVel z⟫‖ ∂(ν p) :=
                    Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
                _ ≤ ∫ z, ((1 + (d : ℝ)) * δ * 2) * energyIntegrand γ z ∂(ν p) := by
                    refine integral_mono_ae (hc_int hc1_sub).norm
                      (hpE.const_mul ((1 + (d : ℝ)) * δ * 2)) (Eventually.of_forall fun z ↦ ?_)
                    dsimp only; rw [Real.norm_eq_abs, abs_mul,
                      abs_of_nonneg (stateDensity_nonneg z)]
                    have hcs : |⟪torusConvDeriv (fun y ↦ φ_seq n p.1 y - φ p.1 y) p.2
                        (stateVel z), stateVel z⟫| ≤
                        ((1 + (d : ℝ)) * δ) * ‖stateVel z‖ ^ 2 :=
                      ((abs_real_inner_le_norm _ (stateVel z)).trans
                        (mul_le_mul_of_nonneg_right
                          ((norm_torusConvDeriv_le hc1_sub p.2 (stateVel z)).trans
                            (mul_le_mul_of_nonneg_right (hnc1 p.1 ht_cc) (norm_nonneg _)))
                          (norm_nonneg _))).trans_eq (by ring)
                    have he : stateDensity z * ‖stateVel z‖ ^ 2 ≤ 2 * energyIntegrand γ z := by
                      rw [energyIntegrand_def]
                      linarith [pressurePotential_nonneg (by linarith : 1 < γ) (stateDensity z)]
                    calc stateDensity z *
                          |⟪torusConvDeriv (fun y ↦ φ_seq n p.1 y - φ p.1 y) p.2
                            (stateVel z), stateVel z⟫|
                        ≤ stateDensity z * (((1 + (d : ℝ)) * δ) * ‖stateVel z‖ ^ 2) :=
                          mul_le_mul_of_nonneg_left hcs (stateDensity_nonneg z)
                      _ = ((1 + (d : ℝ)) * δ) * (stateDensity z * ‖stateVel z‖ ^ 2) := by ring
                      _ ≤ ((1 + (d : ℝ)) * δ) * (2 * energyIntegrand γ z) :=
                          mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) hδ_pos.le)
                      _ = ((1 + (d : ℝ)) * δ * 2) * energyIntegrand γ z := by ring
                _ = ((1 + (d : ℝ)) * δ * 2) * youngPairing (ν p) (energyIntegrand γ) := by
                    rw [integral_const_mul, youngPairing_apply]
            have hpress_le : youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) ≤
                (γ - 1) * youngPairing (ν p) (energyIntegrand γ) := by
              have hp_i : Integrable (fun z : StateSpace d ↦ pressure γ (stateDensity z))
                  (ν p) :=
                (hpE.const_mul (γ - 1)).mono'
                  ((continuous_pressure (by linarith : 0 ≤ γ)).comp
                    (continuous_stateDensity d)).aestronglyMeasurable
                  (Eventually.of_forall fun z ↦ by
                    rw [Real.norm_of_nonneg (pressure_nonneg γ (stateDensity z)),
                      energyIntegrand_def, pressurePotential_eq_pressure_div]
                    have h1 : 0 ≤ (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 :=
                      mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z))
                        (sq_nonneg _)
                    have h2 : (γ - 1) * (pressure γ (stateDensity z) / (γ - 1)) =
                        pressure γ (stateDensity z) := mul_div_cancel₀ _ (by linarith)
                    nlinarith)
              rw [← youngPairing_const_mul]
              refine youngPairing_mono_ae hp_i (hpE.const_mul (γ - 1))
                (Eventually.of_forall fun z ↦ ?_)
              dsimp only
              rw [energyIntegrand_def, pressurePotential_eq_pressure_div]
              have h1 : 0 ≤ (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 :=
                mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z)) (sq_nonneg _)
              have h2 : (γ - 1) * (pressure γ (stateDensity z) / (γ - 1)) =
                  pressure γ (stateDensity z) := mul_div_cancel₀ _ (by linarith)
              nlinarith
            have hdiv_diff : |torusDiv (φ_seq n p.1) p.2 - torusDiv (φ p.1) p.2| ≤
                (d : ℝ) * ((1 + (d : ℝ)) * δ) := by
              rw [← torusDiv_sub_fn hc1_n hc1_0 p.2]
              exact (abs_torusDiv_le hc1_sub p.2).trans
                (mul_le_mul_of_nonneg_left (hnc1 p.1 ht_cc) (Nat.cast_nonneg d))
            have hp_nn : 0 ≤ youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) := by
              rw [youngPairing_apply]; exact integral_nonneg fun z ↦ pressure_nonneg γ _
            have hE_nn : 0 ≤ youngPairing (ν p) (energyIntegrand γ) := by
              rw [youngPairing_apply]
              exact integral_nonneg (energyIntegrand_nonneg (by linarith))
            have hsum_le : |(youngPairing (ν p)
                  (fun z ↦ stateDensity z *
                    ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) +
                youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                  torusDiv (φ_seq n p.1) p.2) -
              (youngPairing (ν p)
                  (fun z ↦ stateDensity z *
                    ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) +
                youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                  torusDiv (φ p.1) p.2)| ≤
                ((1 + (d : ℝ)) * (2 + (d : ℝ) * (γ - 1)) * δ) *
                  youngPairing (ν p) (energyIntegrand γ) := by
              have hsplit : (youngPairing (ν p)
                    (fun z ↦ stateDensity z *
                      ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) +
                  youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                    torusDiv (φ_seq n p.1) p.2) -
                (youngPairing (ν p)
                    (fun z ↦ stateDensity z *
                      ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) +
                  youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                    torusDiv (φ p.1) p.2) =
                (youngPairing (ν p)
                    (fun z ↦ stateDensity z *
                      ⟪torusConvDeriv (φ_seq n p.1) p.2 (stateVel z), stateVel z⟫) -
                  youngPairing (ν p)
                    (fun z ↦ stateDensity z *
                      ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫)) +
                youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                  (torusDiv (φ_seq n p.1) p.2 - torusDiv (φ p.1) p.2) := by ring
              rw [hsplit]
              have hp_prod : |youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) *
                  (torusDiv (φ_seq n p.1) p.2 - torusDiv (φ p.1) p.2)| ≤
                  ((γ - 1) * youngPairing (ν p) (energyIntegrand γ)) *
                    ((d : ℝ) * ((1 + (d : ℝ)) * δ)) := by
                rw [abs_mul, abs_of_nonneg hp_nn]
                exact mul_le_mul hpress_le hdiv_diff (abs_nonneg _)
                  (mul_nonneg hγ_sub hE_nn)
              exact ((abs_add_le _ _).trans (add_le_add hconv_diff hp_prod)).trans_eq (by ring)
            rw [← mul_sub, Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hG_bd p.1) hsum_le (abs_nonneg _) hBG_nn).trans_eq
              (by dsimp only [K_δ]; ring)
        _ = K_δ * M_E := integral_const_mul _ _
    have hlt : K_δ * M_E < ε_tol := by
      have hprod : BG * (1 + (d : ℝ)) * (2 + (d : ℝ) * (γ - 1)) * M_E < C_cp := by
        dsimp only [C_cp]; linarith
      calc K_δ * M_E = (BG * (1 + (d : ℝ)) * (2 + (d : ℝ) * (γ - 1)) * M_E) * δ := by
            dsimp only [K_δ]; ring
        _ ≤ C_cp * δ := mul_le_mul_of_nonneg_right hprod.le hδ_pos.le
        _ = ε_tol / 2 := by dsimp only [δ]; field_simp [hC_pos.ne']
        _ < ε_tol := by linarith
    exact hle.trans_lt hlt
  have ht_def : Tendsto (fun n ↦ ∫ t in Ioo 0 T, G_cc t *
        momentumDefectPairing (rM t) (φ_seq n t)) atTop
      (𝓝 (∫ t in Ioo 0 T, G_cc t * momentumDefectPairing (rM t) (φ t))) := by
    rw [Metric.tendsto_nhds]
    intro ε_tol hε_tol
    let C_d : ℝ := BG * ((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * (1 + (d : ℝ)) * T + 1
    have hCd_pos : 0 < C_d := by positivity
    let δ : ℝ := ε_tol / (2 * C_d)
    have hδ_pos : 0 < δ := div_pos hε_tol (mul_pos zero_lt_two hCd_pos)
    filter_upwards [hdelta δ hδ_pos] with n ⟨_, _, hnc1⟩
    have hi_n : Integrable (fun t ↦ G_cc t * momentumDefectPairing (rM t) (φ_seq n t)) μ_T :=
      ((hdef.reynolds_limit (φ_seq n) (hφ_seq_c1 n)).1).bdd_mul
        G_cc.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ Real.norm_eq_abs _ ▸ hG_bd t)
    have hi_0 : Integrable (fun t ↦ G_cc t * momentumDefectPairing (rM t) (φ t)) μ_T :=
      hH_def_int.bdd_mul G_cc.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ Real.norm_eq_abs _ ▸ hG_bd t)
    rw [Real.dist_eq, ← integral_sub_fn' hi_n hi_0]
    let B_δ : ℝ := BG * ((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * ((1 + (d : ℝ)) * δ)
    have hsub_ae := (hdef.reynolds_limit (fun t x ↦ φ_seq n t x - φ t x)
      ((hφ_seq_c1 n).sub hφ)).2.1
    have hle : |∫ t, (G_cc t * momentumDefectPairing (rM t) (φ_seq n t) -
          G_cc t * momentumDefectPairing (rM t) (φ t)) ∂μ_T| ≤ B_δ * T := by
      calc |∫ t, _ ∂μ_T|
          ≤ ∫ t, ‖G_cc t * momentumDefectPairing (rM t) (φ_seq n t) -
              G_cc t * momentumDefectPairing (rM t) (φ t)‖ ∂μ_T :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ _t, B_δ ∂μ_T := by
            refine integral_mono_ae (int_sub_fn hi_n hi_0).norm (integrable_const B_δ) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hdef.D_bdd, hsub_ae]
              with t ht hDt hbd_t
            have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
            rw [← mul_sub, ← momentumDefectPairing_sub' (rM t)
              ((hφ_seq_c1 n).isC1Torus ht_cc) (hφ.isC1Torus ht_cc),
              Real.norm_eq_abs, abs_mul]
            have h1 : |momentumDefectPairing (rM t) (fun x ↦ φ_seq n t x - φ t x)| ≤
                ((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * ((1 + (d : ℝ)) * δ) := by
              have hc1_nn : 0 ≤ torusC1Norm (fun x ↦ φ_seq n t x - φ t x) :=
                torusC1Norm_nonneg (((hφ_seq_c1 n).isC1Torus ht_cc).sub (hφ.isC1Torus ht_cc))
              calc |momentumDefectPairing (rM t) (fun x ↦ φ_seq n t x - φ t x)|
                  ≤ ((d : ℝ) ^ 2 * (γ + 3)) * D t *
                      torusC1Norm (fun x ↦ φ_seq n t x - φ t x) := hbd_t
                _ ≤ ((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * ((1 + (d : ℝ)) * δ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hDt (by positivity))
                      (hnc1 t ht_cc) hc1_nn (by positivity)
            exact (mul_le_mul (hG_bd t) h1 (abs_nonneg _) hBG_nn).trans_eq
              (by dsimp only [B_δ]; ring)
        _ = B_δ * T := by
            rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm]
    have hlt : B_δ * T < ε_tol := by
      have hprod : BG * ((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * (1 + (d : ℝ)) * T < C_d := by
        dsimp only [C_d]; linarith
      calc B_δ * T = (BG * ((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * (1 + (d : ℝ)) * T) * δ := by
            dsimp only [B_δ]; ring
        _ ≤ C_d * δ := mul_le_mul_of_nonneg_right hprod.le hδ_pos.le
        _ = ε_tol / 2 := by dsimp only [δ]; field_simp [hCd_pos.ne']
        _ < ε_tol := by linarith
    exact hle.trans_lt hlt
  exact ht_cp.add ht_def

/-- Nonlocal alignment momentum pairing convergence along a $C^1$-approximating sequence. -/
private lemma tendsto_nonlocal_momentum_approx {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ)
    {φ_seq : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ_seq_c1 : ∀ n, IsC1SpaceTime T (φ_seq n))
    (hdelta : ∀ δ > 0, ∀ᶠ n in atTop,
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, ‖φ_seq n t x - φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
        ‖spaceTimeDt T (φ_seq n) t x - spaceTimeDt T φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, torusC1Norm (fun x ↦ φ_seq n t x - φ t x) ≤ (1 + (d : ℝ)) * δ))
    (G_cc : C_c(ℝ, ℝ)) :
    Tendsto (fun n ↦ ∫ t in Ioo 0 T, G_cc t *
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ_seq n t p.1 - φ_seq n t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2)) atTop
      (𝓝 (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
          periodicFracKernel lam (p.1 - p.2))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hγ_sub : 0 ≤ γ - 1 := by linarith
  let BG : ℝ := ‖G_cc.toBoundedContinuousFunction‖
  have hBG_nn : 0 ≤ BG := norm_nonneg _
  have hG_bd : ∀ t, |G_cc t| ≤ BG := fun t ↦ Real.norm_eq_abs _ ▸
    BoundedContinuousFunction.norm_coe_le_norm G_cc.toBoundedContinuousFunction t
  have hG_m : Measurable (fun t : ℝ ↦ (G_cc t : ℝ)) := G_cc.continuous.measurable
  obtain ⟨hvisc_0_i, _, htend_0⟩ := tendsto_nonlocal_momentum_limit hT hlam0 hlam1 hγ hE₀ hlim
    hnl_int hnl_bd hG_m hG_bd hφ
  let M₂ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  let K_lam : ℝ := ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hK_nn : 0 ≤ K_lam := integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam z)
  have hM₂_nn : 0 ≤ M₂ := by positivity
  let C_nl : ℝ := BG * (1 + (d : ℝ)) * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam) + 1
  have hCnl_pos : 0 < C_nl := by positivity
  rw [Metric.tendsto_nhds]
  intro ε_tol hε_tol
  let δ : ℝ := ε_tol / (2 * C_nl)
  have hδ_pos : 0 < δ := div_pos hε_tol (mul_pos zero_lt_two hCnl_pos)
  filter_upwards [hdelta δ hδ_pos] with n ⟨_, _, hnc1⟩
  let Δφ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun t x ↦ φ_seq n t x - φ t x
  have hΔ_c1 : IsC1SpaceTime T Δφ := (hφ_seq_c1 n).sub hφ
  obtain ⟨hvisc_n_i, _, htend_n⟩ := tendsto_nonlocal_momentum_limit hT hlam0 hlam1 hγ hE₀ hlim
    hnl_int hnl_bd hG_m hG_bd (hφ_seq_c1 n)
  let c_n : ℝ := (1 + (d : ℝ)) * δ
  have hcn_pos : 0 < c_n := mul_pos (by positivity) hδ_pos
  have hvisc_diff_le : ∀ k,
      |(∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ k t p.1 * ρ k t p.2 * ⟪u k t p.1 - u k t p.2, φ_seq n t p.1 - φ_seq n t p.2⟫ *
            periodicFracKernel lam (p.1 - p.2)) -
        (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ k t p.1 * ρ k t p.2 * ⟪u k t p.1 - u k t p.2, φ t p.1 - φ t p.2⟫ *
            periodicFracKernel lam (p.1 - p.2))| ≤
        BG * c_n * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam) := fun k ↦ by
    have hi_nk : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ G_cc q.1 *
        (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ *
          periodicFracKernel lam (q.2.1 - q.2.2))) μ_P := by
      have hi := hvisc_n_i k; rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
      exact hi.bdd_mul (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ Real.norm_eq_abs _ ▸ hG_bd q.1)
    have hi_0k : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ G_cc q.1 *
        (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
          periodicFracKernel lam (q.2.1 - q.2.2))) μ_P := by
      have hi := hvisc_0_i k; rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
      exact hi.bdd_mul (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ Real.norm_eq_abs _ ▸ hG_bd q.1)
    have h1 : (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ⟪u k t p.1 - u k t p.2, φ_seq n t p.1 - φ_seq n t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2)) =
        ∫ q, G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ *
          periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P := by
      rw [integral_prod _ hi_nk]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    have h2 : (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ⟪u k t p.1 - u k t p.2, φ t p.1 - φ t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2)) =
        ∫ q, G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
          periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P := by
      rw [integral_prod _ hi_0k]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [h1, h2, ← integral_sub_fn' hi_nk hi_0k]
    have hdiss_k : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P ∧
        ∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P ≤ 2 * E₀ := by
      have hi := hnl_int k; rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
      have hb := hnl_bd k; rw [volume_restrict_Ioo_prod_univ] at hb
      exact ⟨hi, by linarith⟩
    obtain ⟨hsq_k_on, _, _⟩ := tendsto_nonlocal_density_norm_sub_sq hT hlam0 hlam1 hγ hE₀ hlim
      measurable_zero (B := 0) (fun _ ↦ by simp) hΔ_c1
    have hsq_k_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖Δφ q.1 q.2.1 - Δφ q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
      have hi := hsq_k_on k; rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
    have hsq_k_bd : ∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖Δφ q.1 q.2.1 - Δφ q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P ≤ T * (c_n ^ 2 * M₂ * K_lam) := by
      rw [integral_prod _ hsq_k_P]
      have hG_ae : ∀ᵐ t ∂μ_T, t ∈ G k := ae_mem_of_diff_null (hlim.G_null k)
      calc ∫ t, (∫ p : PeriodicTorus d × PeriodicTorus d,
              ρ k t p.1 * ρ k t p.2 * ‖Δφ t p.1 - Δφ t p.2‖ ^ 2 *
                periodicFracKernel lam (p.1 - p.2)) ∂μ_T
          ≤ ∫ _t, (c_n ^ 2 * M₂ * K_lam) ∂μ_T := by
            refine integral_mono_ae hsq_k_P.integral_prod_left
              (integrable_const (c_n ^ 2 * M₂ * K_lam)) (hG_ae.mono fun t htG ↦ ?_)
            have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self (hlim.G_sub k htG)
            have hsl := hlim.slice_bounds k t htG
            have hle_t := (integral_prod_sq_mul_kernel_le hlam0 hlam1
              (hlim.ρ_nonneg k t ht_cc) hsl.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2.2.1
              (hΔ_c1.isC1Torus ht_cc)).2
            have hc1_nn := torusC1Norm_nonneg (hΔ_c1.isC1Torus ht_cc)
            have hc1_sq : torusC1Norm (Δφ t) ^ 2 ≤ c_n ^ 2 :=
              pow_le_pow_left₀ hc1_nn (hnc1 t ht_cc) 2
            exact hle_t.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1_sq hM₂_nn) hK_nn)
        _ = T * (c_n ^ 2 * M₂ * K_lam) := by
            rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    have hmaj : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        BG * ((c_n / 2) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) +
          (1 / (2 * c_n)) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖Δφ q.1 q.2.1 - Δφ q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2))))
        μ_P :=
      (int_add_fn (hdiss_k.1.const_mul (c_n / 2))
        (hsq_k_P.const_mul (1 / (2 * c_n)))).const_mul BG
    have hae_P_Ioo : ∀ᵐ q ∂μ_P, q.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    calc |∫ q, _ ∂μ_P|
        ≤ ∫ q, ‖G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ *
            periodicFracKernel lam (q.2.1 - q.2.2)) -
          G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
            periodicFracKernel lam (q.2.1 - q.2.2))‖ ∂μ_P :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ q, BG * ((c_n / 2) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) +
          (1 / (2 * c_n)) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖Δφ q.1 q.2.1 - Δφ q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)))
          ∂μ_P := by
          refine integral_mono_ae (int_sub_fn hi_nk hi_0k).norm hmaj
            (hae_P_Ioo.mono fun q hq ↦ ?_)
          have ht_cc : q.1 ∈ Icc 0 T := Ioo_subset_Icc_self hq
          set a_v := u k q.1 q.2.1 - u k q.1 q.2.2
          set b_v := Δφ q.1 q.2.1 - Δφ q.1 q.2.2
          have hin_diff : ⟪a_v, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ -
              ⟪a_v, φ q.1 q.2.1 - φ q.1 q.2.2⟫ = ⟪a_v, b_v⟫ := by
            rw [← inner_sub_right]; congr 1; dsimp only [b_v, Δφ]; abel
          have halg : G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                ⟪a_v, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ *
                periodicFracKernel lam (q.2.1 - q.2.2)) -
              G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                ⟪a_v, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
                periodicFracKernel lam (q.2.1 - q.2.2)) =
              G_cc q.1 * ((ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                periodicFracKernel lam (q.2.1 - q.2.2)) * ⟪a_v, b_v⟫) := by
            calc G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                    ⟪a_v, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ *
                    periodicFracKernel lam (q.2.1 - q.2.2)) -
                  G_cc q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                    ⟪a_v, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
                    periodicFracKernel lam (q.2.1 - q.2.2))
                = G_cc q.1 * ((ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                    periodicFracKernel lam (q.2.1 - q.2.2)) *
                    (⟪a_v, φ_seq n q.1 q.2.1 - φ_seq n q.1 q.2.2⟫ -
                      ⟪a_v, φ q.1 q.2.1 - φ q.1 q.2.2⟫)) := by ring
              _ = G_cc q.1 * ((ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
                    periodicFracKernel lam (q.2.1 - q.2.2)) * ⟪a_v, b_v⟫) := by rw [hin_diff]
          dsimp only
          rw [halg, Real.norm_eq_abs, abs_mul, abs_mul]
          have hρκ_nn : 0 ≤ ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
              periodicFracKernel lam (q.2.1 - q.2.2) :=
            mul_nonneg (mul_nonneg (hlim.ρ_nonneg k q.1 ht_cc q.2.1)
              (hlim.ρ_nonneg k q.1 ht_cc q.2.2)) (periodicFracKernel_nonneg lam _)
          rw [abs_of_nonneg hρκ_nn]
          have h2cn_pos : 0 < 2 * c_n := mul_pos zero_lt_two hcn_pos
          have hcs : |⟪a_v, b_v⟫| ≤ (c_n / 2) * ‖a_v‖ ^ 2 + (1 / (2 * c_n)) * ‖b_v‖ ^ 2 := by
            have h1 := abs_real_inner_le_norm a_v b_v
            have hsq : 0 ≤ (c_n * ‖a_v‖ - ‖b_v‖) ^ 2 / (2 * c_n) :=
              div_nonneg (sq_nonneg _) h2cn_pos.le
            have hexp : ‖a_v‖ * ‖b_v‖ =
                ((c_n / 2) * ‖a_v‖ ^ 2 + (1 / (2 * c_n)) * ‖b_v‖ ^ 2) -
                  (c_n * ‖a_v‖ - ‖b_v‖) ^ 2 / (2 * c_n) := by
              field_simp [hcn_pos.ne']; ring
            linarith
          have hprod := mul_le_mul_of_nonneg_left hcs hρκ_nn
          exact (mul_le_mul (hG_bd q.1) hprod (mul_nonneg hρκ_nn (abs_nonneg _))
            hBG_nn).trans_eq (by dsimp only [a_v, b_v]; ring)
      _ = BG * ((c_n / 2) * (∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P) +
          (1 / (2 * c_n)) * (∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖Δφ q.1 q.2.1 - Δφ q.1 q.2.2‖ ^ 2 *
              periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P)) := by
          rw [integral_const_mul, integral_add_fn' (hdiss_k.1.const_mul _) (hsq_k_P.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ BG * ((c_n / 2) * (2 * E₀) + (1 / (2 * c_n)) * (T * (c_n ^ 2 * M₂ * K_lam))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hdiss_k.2 (div_nonneg hcn_pos.le zero_le_two))
              (mul_le_mul_of_nonneg_left hsq_k_bd
                (div_nonneg zero_le_one (mul_nonneg zero_le_two hcn_pos.le))))
            hBG_nn
      _ = BG * c_n * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam) := by
          have hnz : c_n ≠ 0 := hcn_pos.ne'
          field_simp [hnz]
  have hlim_le : |(∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ_seq n t p.1 - φ_seq n t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2)) -
        (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2))| ≤
        BG * c_n * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam) :=
    le_of_tendsto (htend_n.sub htend_0).abs (Eventually.of_forall hvisc_diff_le)
  rw [Real.dist_eq]
  have hlt : BG * c_n * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam) < ε_tol := by
    have hprod : BG * (1 + (d : ℝ)) * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam) < C_nl := by
      dsimp only [C_nl]; linarith
    calc BG * c_n * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam)
        = (BG * (1 + (d : ℝ)) * (E₀ + (1 / 2 : ℝ) * T * M₂ * K_lam)) * δ := by
            dsimp only [c_n]; ring
      _ ≤ C_nl * δ := mul_le_mul_of_nonneg_right hprod.le hδ_pos.le
      _ = ε_tol / 2 := by dsimp only [δ]; field_simp [hCnl_pos.ne']
      _ < ε_tol := by linarith
  exact hlim_le.trans_lt hlt

/-! ### 3. General `IsC1SpaceTime` momentum limit passage (`\eqref{dmvB2}`) -/

/-- Passage to the vanishing-viscosity limit in the momentum equation (`\eqref{dmvB2}`) for general
`IsC1SpaceTime` test vector fields $\varphi$, upgrading `momentum_weighted_eq_of_smoothSpace` via
spatial mollification and localization in time. -/
theorem momentum_equation_passage {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ε : ℕ → PeriodicTorus d → ℝ}
    {u₀ε : ℕ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    {φ_sub : ℕ → ℕ} {d_E D_nl D : ℝ → ℝ}
    {rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hε_pos : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hinit_le : ∀ k, ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ε k x * ‖u₀ε k x‖ ^ 2 + pressurePotential γ (ρ₀ε k x)) ≤ E₀)
    (hinit_m : ∀ φ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ⟪u₀ε k x, φ x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν₀ x), φ x⟫)))
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m (ρ₀ε k) (u₀ε k) (ρ k) (u k))
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀)
    (hφ_sub : StrictMono φ_sub)
    (hdef : ExtractedDefectPackage T lam γ E₀ ρ u ν φ_sub d_E D_nl D rM)
    (hν₀_m : Integrable (fun x : PeriodicTorus d ↦ youngMomentum (ν₀ x)) volume)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫ x : PeriodicTorus d, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) -
        (∫ x : PeriodicTorus d, ⟪youngMomentum (ν₀ x), φ 0 x⟫) =
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫ +
          youngPairing (ν (t, x))
            (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ t) x)) -
      (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
          periodicFracKernel lam (p.1 - p.2)) +
      ∫ t in Ioo 0 τ, momentumDefectPairing (rM t) (φ t) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨_, _, _, hm_lim_Q, _⟩ :=
    viscous_limit_density_momentum_integrable hT hγ hE₀ hlim
  have hK_comp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B_φ, hB_φ⟩ := (hK_comp.image_of_continuousOn hφ.continuousOn.norm).bddAbove
  obtain ⟨B_dt, hB_dt⟩ :=
    (hK_comp.image_of_continuousOn hφ.continuousOn_spaceTimeDt.norm).bddAbove
  have hφ_mQ : AEStronglyMeasurable (uncurry φ) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hφ.continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hdt_mQ : AEStronglyMeasurable (uncurry (spaceTimeDt T φ)) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hφ.continuousOn_spaceTimeDt.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hae_Ioo : ∀ᵐ p ∂μ_Q, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hφ_bd : ∀ᵐ p ∂μ_Q, ‖φ p.1 p.2‖ ≤ max B_φ 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_φ ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hdt_bd : ∀ᵐ p ∂μ_Q, ‖spaceTimeDt T φ p.1 p.2‖ ≤ max B_dt 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_dt ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hF_end_l : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ⟪youngMomentum (ν p), φ p.1 p.2⟫) μ_Q :=
    (bdd_inner_vec_on_Q hφ_mQ hφ_bd hm_lim_Q).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  let LHS : ℝ → ℝ := fun τ ↦
    (∫ x : PeriodicTorus d, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) -
      (∫ x : PeriodicTorus d, ⟪youngMomentum (ν₀ x), φ 0 x⟫)
  have hLHS_int : IntegrableOn LHS (Ioo 0 T) volume :=
    int_sub_fn hF_end_l.integral_prod_left (integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne)
  have hF_dt_Q : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ⟪youngMomentum (ν p), spaceTimeDt T φ p.1 p.2⟫) μ_Q :=
    (bdd_inner_vec_on_Q hdt_mQ hdt_bd hm_lim_Q).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  obtain ⟨hF_conv_Q, hF_press_Q⟩ := convective_pressure_integrable_Q hT hγ hE₀ hlim hφ
  let H_loc : ℝ → ℝ := fun t ↦ ∫ x : PeriodicTorus d,
    (⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫ +
      youngPairing (ν (t, x))
        (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
      youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) * torusDiv (φ t) x)
  have hH_loc_int : IntegrableOn H_loc (Ioo 0 T) volume :=
    (int_add_fn (int_add_fn hF_dt_Q hF_conv_Q) hF_press_Q).integral_prod_left
  obtain ⟨_, hnl_φ_on, _⟩ := tendsto_nonlocal_momentum_limit hT hlam0 hlam1 hγ hE₀ hlim
    hnl_int hnl_bd measurable_zero (B := 0) (fun _ ↦ by simp) hφ
  have hnl_φ_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
    rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hnl_φ_on; exact hnl_φ_on
  let H_nl : ℝ → ℝ := fun t ↦ ∫ p : PeriodicTorus d × PeriodicTorus d,
    youngPairing (binaryTensorYoungMeasure ν (t, p))
      (fun w ↦ stateDensity w.1 * stateDensity w.2 *
        ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
      periodicFracKernel lam (p.1 - p.2)
  have hH_nl_int : IntegrableOn H_nl (Ioo 0 T) volume := hnl_φ_P.integral_prod_left
  let H_def : ℝ → ℝ := fun t ↦ momentumDefectPairing (rM t) (φ t)
  have hH_def_int : IntegrableOn H_def (Ioo 0 T) volume := (hdef.reynolds_limit φ hφ).1
  obtain ⟨hcum_loc_i, hFub_loc⟩ := integrableOn_cumul_and_fubini hT hH_loc_int
  obtain ⟨hcum_nl_i, hFub_nl⟩ := integrableOn_cumul_and_fubini hT hH_nl_int
  obtain ⟨hcum_def_i, hFub_def⟩ := integrableOn_cumul_and_fubini hT hH_def_int
  let RHS : ℝ → ℝ := fun τ ↦
    (∫ t in Ioo 0 τ, H_loc t) - (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, H_nl t) +
      ∫ t in Ioo 0 τ, H_def t
  have hRHS_int : IntegrableOn RHS (Ioo 0 T) volume :=
    int_add_fn (int_sub_fn hcum_loc_i (hcum_nl_i.const_mul (1 / 2 : ℝ))) hcum_def_i
  refine ae_eq_of_forall_smooth_compactSupport_integral_eq hLHS_int hRHS_int
    fun g hg_cd hg_supp _ ↦ ?_
  have hg_cont : Continuous g := hg_cd.continuous
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨G_cc, hG_cc⟩ := exists_timeTailCc hT hg_cont
  let BG : ℝ := ‖G_cc.toBoundedContinuousFunction‖
  have hG_bd : ∀ t, |G_cc t| ≤ BG := fun t ↦ Real.norm_eq_abs _ ▸
    BoundedContinuousFunction.norm_coe_le_norm G_cc.toBoundedContinuousFunction t
  obtain ⟨φ_seq, hφ_sm, hφ_seq_c1, _, hu_val, hu_dt, hu_pd⟩ :=
    exists_smoothSpace_approx_of_isC1SpaceTime hT.le hφ
  have hdelta : ∀ δ > 0, ∀ᶠ n in atTop,
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, ‖φ_seq n t x - φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
        ‖spaceTimeDt T (φ_seq n) t x - spaceTimeDt T φ t x‖ ≤ δ) ∧
      (∀ t ∈ Icc 0 T, torusC1Norm (fun x ↦ φ_seq n t x - φ t x) ≤ (1 + (d : ℝ)) * δ) := by
    intro δ hδ
    have hv : ∀ᶠ n in atTop,
        ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, ‖φ_seq n t x - φ t x‖ ≤ δ :=
      (Metric.tendstoUniformlyOn_iff.mp hu_val δ hδ).mono fun n hn t ht x ↦ by
        have h0 := hn (t, x) ⟨ht, mem_univ x⟩
        rw [dist_comm, dist_eq_norm] at h0; exact h0.le
    have hdt : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
        ‖spaceTimeDt T (φ_seq n) t x - spaceTimeDt T φ t x‖ ≤ δ :=
      (Metric.tendstoUniformlyOn_iff.mp hu_dt δ hδ).mono fun n hn t ht x ↦ by
        have h0 := hn (t, x) ⟨ht, mem_univ x⟩
        rw [dist_comm, dist_eq_norm] at h0; exact h0.le
    have hpd_all : ∀ᶠ n in atTop, ∀ (j : Fin d), ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
        ‖torusPartDeriv j (φ_seq n t) x - torusPartDeriv j (φ t) x‖ ≤ δ :=
      Filter.eventually_all.mpr fun j ↦
        (Metric.tendstoUniformlyOn_iff.mp (hu_pd j) δ hδ).mono fun n hn t ht x ↦ by
          have h0 := hn (t, x) ⟨ht, mem_univ x⟩
          rw [dist_comm, dist_eq_norm] at h0; exact h0.le
    filter_upwards [hv, hdt, hpd_all] with n hnv hndt hnpd
    refine ⟨hnv, hndt, fun t ht ↦ torusC1Norm_le_of_bounds hδ.le (hnv t ht) fun j x ↦ ?_⟩
    rw [torusPartDeriv_sub_fn j ((hφ_seq_c1 n).isC1Torus ht) (hφ.isC1Torus ht) x]
    exact hnpd j t ht x
  obtain ⟨ht_end, ht_init, ht_dt⟩ := tendsto_linear_momentum_approx hT hm_lim_Q hν₀_m hφ
    hφ_seq_c1 hdelta hg_cont hCg G_cc
  have ht_cpd := tendsto_conv_press_defect_approx hT hγ hE₀ hlim hdef hφ hφ_seq_c1 hdelta G_cc
  have ht_nl := tendsto_nonlocal_momentum_approx hT hlam0 hlam1 hγ hE₀ hlim hnl_int hnl_bd hφ
    hφ_seq_c1 hdelta G_cc
  have heq_n : ∀ n,
      (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ_seq n τ x⟫) -
        (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ_seq n 0 x⟫) =
      (∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T (φ_seq n) t x⟫) +
        ((∫ t in Ioo 0 T, G_cc t * ∫ x,
            (youngPairing (ν (t, x))
              (fun z ↦ stateDensity z *
                ⟪torusConvDeriv (φ_seq n t) x (stateVel z), stateVel z⟫) +
              youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ_seq n t) x)) +
          ∫ t in Ioo 0 T, G_cc t * momentumDefectPairing (rM t) (φ_seq n t)) -
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ_seq n t p.1 - φ_seq n t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2)) := fun n ↦
    momentum_weighted_eq_of_smoothSpace hT hlam0 hlam1 hγ hE₀ hε_pos hε_zero hinit_le hinit_m
      hsol hlim hnl_int hnl_bd hφ_sub hdef (hφ_sm n) hg_cont hg_supp hG_cc
  have hweighted_φ :
      (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) -
        (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫) =
      (∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫) +
        ((∫ t in Ioo 0 T, G_cc t * ∫ x,
            (youngPairing (ν (t, x))
              (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
              youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ t) x)) +
          ∫ t in Ioo 0 T, G_cc t * momentumDefectPairing (rM t) (φ t)) -
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2)) :=
    tendsto_nhds_unique (ht_end.sub ht_init)
      (((ht_dt.add ht_cpd).sub (ht_nl.const_mul (1 / 2 : ℝ))).congr fun n ↦ (heq_n n).symm)
  have hlhs_eq : ∫ τ in Ioo 0 T, g τ * LHS τ =
      (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) -
        (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫) := by
    have h1 : Integrable (fun τ ↦ g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) μ_T :=
      hF_end_l.integral_prod_left.bdd_mul hg_cont.aestronglyMeasurable (Eventually.of_forall hCg)
    have h2 : Integrable (fun τ ↦ g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ 0 x⟫) μ_T :=
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _
    rw [← integral_sub_fn' h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun τ ↦ by dsimp only [LHS]; ring)
  have hloc_split : (∫ t in Ioo 0 T, G_cc t *
        ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫) +
      (∫ t in Ioo 0 T, G_cc t * ∫ x,
        (youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
            torusDiv (φ t) x)) =
      ∫ t in Ioo 0 T, G_cc t * H_loc t := by
    have hdt_ae : ∀ᵐ t ∂μ_T, Integrable (fun x ↦
        ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫) volume :=
      (integrable_prod_iff hF_dt_Q.aestronglyMeasurable).mp hF_dt_Q |>.1
    have hcp_Q := int_add_fn hF_conv_Q hF_press_Q
    have hcp_ae : ∀ᵐ t ∂μ_T, Integrable (fun x ↦
        youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
        youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
          torusDiv (φ t) x) volume :=
      (integrable_prod_iff hcp_Q.aestronglyMeasurable).mp hcp_Q |>.1
    have hi1 : Integrable (fun t ↦ G_cc t *
        ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫) μ_T :=
      hF_dt_Q.integral_prod_left.bdd_mul G_cc.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ Real.norm_eq_abs _ ▸ hG_bd t)
    have hi2 : Integrable (fun t ↦ G_cc t * ∫ x,
        (youngPairing (ν (t, x))
          (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
        youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
          torusDiv (φ t) x)) μ_T :=
      hcp_Q.integral_prod_left.bdd_mul G_cc.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ Real.norm_eq_abs _ ▸ hG_bd t)
    rw [← integral_add_fn' hi1 hi2]
    refine integral_congr_ae ((hdt_ae.and hcp_ae).mono fun t ⟨hdt_t, hcp_t⟩ ↦ ?_)
    dsimp only [H_loc]
    rw [← mul_add, ← integral_add_fn' hdt_t hcp_t]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hrhs_eq : ∫ τ in Ioo 0 T, g τ * RHS τ =
      (∫ t in Ioo 0 T, G_cc t * H_loc t) -
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, G_cc t * H_nl t) +
        ∫ t in Ioo 0 T, G_cc t * H_def t := by
    have hc1 : Integrable (fun τ ↦ g τ * ∫ t in Ioo 0 τ, H_loc t) μ_T :=
      hcum_loc_i.bdd_mul hg_cont.aestronglyMeasurable (Eventually.of_forall hCg)
    have hc2 : Integrable (fun τ ↦ g τ * ((1 / 2 : ℝ) * ∫ t in Ioo 0 τ, H_nl t)) μ_T :=
      (hcum_nl_i.const_mul (1 / 2 : ℝ)).bdd_mul hg_cont.aestronglyMeasurable
        (Eventually.of_forall hCg)
    have hc3 : Integrable (fun τ ↦ g τ * ∫ t in Ioo 0 τ, H_def t) μ_T :=
      hcum_def_i.bdd_mul hg_cont.aestronglyMeasurable (Eventually.of_forall hCg)
    have hsplit : (fun τ ↦ g τ * RHS τ) =
        fun τ ↦ (g τ * ∫ t in Ioo 0 τ, H_loc t) -
          (g τ * ((1 / 2 : ℝ) * ∫ t in Ioo 0 τ, H_nl t)) +
          (g τ * ∫ t in Ioo 0 τ, H_def t) :=
      funext fun τ ↦ by dsimp only [RHS]; ring
    rw [integral_congr_ae (Eventually.of_forall (congrFun hsplit)),
      integral_add_fn' (int_sub_fn hc1 hc2) hc3, integral_sub_fn' hc1 hc2,
      hFub_loc hg_cont hG_cc, hFub_def hg_cont hG_cc]
    have hhalf : ∫ τ in Ioo 0 T, g τ * ((1 / 2 : ℝ) * ∫ t in Ioo 0 τ, H_nl t) =
        (1 / 2 : ℝ) * ∫ τ in Ioo 0 T, g τ * ∫ t in Ioo 0 τ, H_nl t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hhalf, hFub_nl hg_cont hG_cc]
  rw [hlhs_eq, hrhs_eq, hweighted_φ, ← hloc_split]; ring

end Papers.arxiv_2412_09590
