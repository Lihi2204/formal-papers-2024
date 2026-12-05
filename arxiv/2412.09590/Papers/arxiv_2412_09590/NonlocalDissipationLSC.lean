module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.RegFracKernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Nonlocal Alignment Dissipation Lower Semicontinuity

This module proves the Section 3 nonlocal alignment dissipation lower semicontinuity
(`arXiv:2412.09590 (v1)`, `\eqref{today9}`) along a `ViscousYoungCWeakLimit` sequence, valid
uniformly across the full range $\lambda \in (0, 1)$ without requiring a positive lower density
bound, together with space-time integrability of the limit nonlocal dissipation and Bochner-integral
lower semicontinuity under weighted convergence, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».nonlocal_dissipation_lsc`: extended-real weighted lower
  semicontinuity `\eqref{today9}` of the nonlocal alignment dissipation.
- `Papers.«arxiv-2412.09590».nonlocal_dissipation_limit_integrable`: space-time integrability and
  uniform $E_0$ bound on the limit nonlocal alignment dissipation.
- `Papers.«arxiv-2412.09590».nonlocal_dissipation_integral_le_of_tendsto`: real Bochner-integral
  lower semicontinuity for time-weighted nonlocal dissipation.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (`\eqref{today9}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Weighted nonlocal alignment dissipation lower semicontinuity (`\eqref{today9}`) in `ℝ≥0∞`
along a `ViscousYoungCWeakLimit` sequence, valid for every $\lambda \in (0, 1)$ and every bounded
nonnegative measurable time weight $\eta$. -/
theorem nonlocal_dissipation_lsc {d : ℕ} [NeZero d] {T lam γ E₀ B : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (_hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {η : ℝ → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ t, 0 ≤ η t) (hη_le : ∀ t, η t ≤ B) :
    ∫⁻ t, ENNReal.ofReal (η t) *
        (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
          ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)))
        ∂volume.restrict (Ioo 0 T) ≤
      liminf (fun k ↦ ∫⁻ q : ℝ × PeriodicTorus d × PeriodicTorus d,
        ENNReal.ofReal (η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)))
        ∂((volume.restrict (Ioo 0 T)).prod volume)) atTop := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_Q := inferInstance
  have : IsFiniteMeasure μ_P := inferInstance
  have hB0 : 0 ≤ B := (hη_nn 0).trans (hη_le 0)
  obtain ⟨z_mk, hzm, hzae, hzgen⟩ := hlim.young_gen_measurable
  set M_ρ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  set M_m : ℝ := (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀
  have hγ1_nn : 0 ≤ γ - 1 := by linarith
  have hMρ0 : 0 ≤ M_ρ := by positivity
  have hMm0 : 0 ≤ M_m := by positivity
  let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hmom_lim := young_slice_moments_of_energy hγ hE₀ hlim.young_ν hlim.energy_bdd_slice
  have hρ_lim_sm : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦ youngDensity (ν q)) := by
    rw [funext fun q ↦ youngDensity_def (ν q)]
    exact hlim.young_ν.stronglyMeasurable_youngPairing
      (continuous_stateDensity d).stronglyMeasurable
  have hm_ym_sm : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦ youngMomentum (ν q)) := by
    have hm_v : StronglyMeasurable (fun r : (ℝ × PeriodicTorus d) × StateSpace d ↦
        stateDensity r.2 • stateVel r.2) :=
      ((continuous_stateDensity d).smul
        (continuous_stateVel d)).stronglyMeasurable.comp_measurable measurable_snd
    simpa only [youngMomentum_def, youngVecPairing_def, IsYoungMeasure.toKernel_apply] using
      hm_v.integral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
  have hstep_m : ∀ m : ℕ,
      ∫⁻ t, ENNReal.ofReal (η t) *
          (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
            ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
              (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
              regFracKernel m lam (p.1 - p.2))) ∂μ_T ≤
        liminf (fun k ↦ ∫⁻ q : ℝ × PeriodicTorus d × PeriodicTorus d,
          ENNReal.ofReal (η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)))
          ∂μ_P) atTop := by
    intro m
    let K : PeriodicTorus d → ℝ := regFracKernel m lam
    have hK_cont : Continuous K := continuous_regFracKernel m hlam0
    have hK_nn : ∀ z, 0 ≤ K z := regFracKernel_nonneg m lam
    have hK_symm : ∀ z, K (-z) = K z := regFracKernel_neg m lam
    have hK_le_per : ∀ z, K z ≤ periodicFracKernel lam z :=
      regFracKernel_le_periodicFracKernel m hlam0
    obtain ⟨CK, hCK⟩ := (isCompact_range hK_cont).bddAbove
    have hCK0 : 0 ≤ CK := (hK_nn 0).trans (hCK ⟨0, rfl⟩)
    have hK_bd : ∀ z, K z ≤ CK := fun z ↦ hCK ⟨z, rfl⟩
    have hK_abs : ∀ z, |K z| ≤ CK := fun z ↦ by rw [abs_of_nonneg (hK_nn z)]; exact hK_bd z
    have hgood_extract : ∀ {P : ℝ → Prop}, (∀ᵐ t ∂μ_T, P t) →
        ∃ S : Set ℝ, MeasurableSet S ∧ volume (Ioo 0 T \ S) = 0 ∧ ∀ t ∈ S, P t := by
      intro P hP
      have h0 : volume {t : ℝ | t ∈ Ioo 0 T ∧ ¬P t} = 0 := by
        simpa only [ae_iff, not_imp] using (ae_restrict_iff' measurableSet_Ioo).mp hP
      obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null h0
      refine ⟨Ioo 0 T \ N, measurableSet_Ioo.diff hN_m,
        measure_mono_null (fun t ⟨ht1, ht2⟩ ↦ by by_contra hn; exact ht2 ⟨ht1, hn⟩) hN0,
        fun t ⟨ht1, ht2⟩ ↦ by by_contra hp; exact ht2 (hN_sub ⟨ht1, hp⟩)⟩
    obtain ⟨G_lim, hGlim_meas, hGlim_null, hGlim⟩ :=
      hgood_extract (hlim.energy_bdd_slice.and hmom_lim)
    have hGlim_ae : ∀ᵐ t ∂μ_T, t ∈ G_lim := ae_mem_of_diff_null hGlim_null
    let r_raw : ℝ × PeriodicTorus d → ℝ := fun q ↦ ∫ y, K (q.2 - y) * youngDensity (ν (q.1, y))
    let r_lim : ℝ × PeriodicTorus d → ℝ :=
      (G_lim ×ˢ (univ : Set (PeriodicTorus d))).indicator r_raw
    have hr_raw_sm : StronglyMeasurable r_raw := by
      have hm_in : StronglyMeasurable (fun r : (ℝ × PeriodicTorus d) × PeriodicTorus d ↦
          K (r.1.2 - r.2) * youngDensity (ν (r.1.1, r.2))) :=
        ((hK_cont.comp
          ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
          (hρ_lim_sm.comp_measurable
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact hm_in.integral_prod_right'
    have hr_lim_meas : Measurable r_lim :=
      hr_raw_sm.measurable.indicator (hGlim_meas.prod MeasurableSet.univ)
    have hr_lim_nn : ∀ q, 0 ≤ r_lim q := fun q ↦ by
      by_cases hq : q.1 ∈ G_lim
      · dsimp only [r_lim]
        rw [indicator_of_mem (show q ∈ G_lim ×ˢ univ from ⟨hq, mem_univ _⟩)]
        exact integral_nonneg fun y ↦ mul_nonneg (hK_nn _)
          (by rw [youngDensity_def, youngPairing_apply]; exact integral_nonneg stateDensity_nonneg)
      · dsimp only [r_lim]
        rw [indicator_of_notMem (show q ∉ G_lim ×ˢ univ from fun h ↦ hq h.1)]
    have hfl_ρ_G : ∀ t ∈ G_lim, Integrable (fun y ↦ youngDensity (ν (t, y))) volume ∧
        ∫ y, ‖youngDensity (ν (t, y))‖ ≤ M_ρ := fun t ht ↦ by
      obtain ⟨_, hρ_i, hρ_b, _⟩ := hGlim t ht
      refine ⟨hρ_i, (integral_mono hρ_i.norm hρ_i fun y ↦ ?_).trans hρ_b⟩
      rw [Real.norm_of_nonneg]; rw [youngDensity_def, youngPairing_apply]
      exact integral_nonneg stateDensity_nonneg
    have hr_lim_bd : ∀ q, r_lim q ≤ CK * M_ρ := fun q ↦ by
      by_cases hq : q.1 ∈ G_lim
      · dsimp only [r_lim]
        rw [indicator_of_mem (show q ∈ G_lim ×ˢ univ from ⟨hq, mem_univ _⟩)]
        exact (le_abs_self _).trans
          (conv_bound_of_integrable hK_cont hCK0 hK_abs (hfl_ρ_G q.1 hq).1 (hfl_ρ_G q.1 hq).2 q.2).2
      · dsimp only [r_lim]
        rw [indicator_of_notMem (show q ∉ G_lim ×ˢ univ from fun h ↦ hq h.1)]; positivity
    have hf_ρ_G : ∀ k, ∀ t ∈ G k, Integrable (ρ k t) volume ∧ ∫ y, ‖ρ k t y‖ ≤ M_ρ :=
      fun k t htG ↦ by
        obtain ⟨_, _, _, _, hρ_i, hρ_b, _, _, _, _, _, _, _, _⟩ := hlim.slice_bounds k t htG
        refine ⟨hρ_i, ?_⟩
        simpa only [Real.norm_of_nonneg
          (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) _)] using hρ_b
    have hg_kin_G : ∀ k, ∀ t ∈ G k,
        Integrable (fun x ↦ ρ k t x * ‖u k t x‖ ^ 2) volume ∧
        ∫ x, ‖ρ k t x * ‖u k t x‖ ^ 2‖ ≤ 2 * E₀ := fun k t htG ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, hk_i, hk_b, _, _, _, _⟩ := hlim.slice_bounds k t htG
      refine ⟨hk_i, ?_⟩
      simpa only [Real.norm_of_nonneg (mul_nonneg
        (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) _) (sq_nonneg _))] using hk_b
    have hr_unif_ae := ae_tendsto_sup_conv_scalar hMρ0 hK_cont hlim.G_null hf_ρ_G
      (hGlim_ae.mono hfl_ρ_G) hlim.cweak_density
    -- Positive kinetic term LSC
    let η_pos : ℝ × PeriodicTorus d → ℝ := fun q ↦ 2 * η q.1 * r_lim q
    have hη_pos_meas : Measurable η_pos :=
      (measurable_const.mul (hη_meas.comp measurable_fst)).mul hr_lim_meas
    have hη_pos_nn : ∀ q, 0 ≤ η_pos q := fun q ↦
      mul_nonneg (mul_nonneg zero_le_two (hη_nn q.1)) (hr_lim_nn q)
    have hη_pos_bd : ∀ q, η_pos q ≤ 2 * B * (CK * M_ρ) := fun q ↦
      mul_le_mul (mul_le_mul_of_nonneg_left (hη_le q.1) zero_le_two) (hr_lim_bd q)
        (hr_lim_nn q) (by positivity)
    let Φ_kin : StateSpace d → ℝ := fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2
    have hΦ_kin_cont : Continuous Φ_kin :=
      (continuous_stateDensity d).mul ((continuous_stateVel d).norm.pow 2)
    have hΦ_kin_nn : ∀ z, 0 ≤ Φ_kin z := fun z ↦ mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)
    have hPk_int : ∀ k, Integrable (fun q ↦ η_pos q * Φ_kin (z_mk k q)) μ_Q ∧
        ∫ q, η_pos q * Φ_kin (z_mk k q) ∂μ_Q ≤ (2 * B * (CK * M_ρ)) * (T * (2 * E₀)) := fun k ↦ by
      have hmem : ∀ᵐ q ∂μ_Q, q.1 ∈ G k :=
        Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_diff_null (hlim.G_null k))
      have heq_kin : (fun q : ℝ × PeriodicTorus d ↦ Φ_kin (z_mk k q)) =ᵐ[μ_Q]
          fun q ↦ ρ k q.1 q.2 * ‖u k q.1 q.2‖ ^ 2 := by
        filter_upwards [(hzae k).symm, hmem] with q hq hqG
        have hnn := hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self (hlim.G_sub k hqG)) q.2
        dsimp only [Φ_kin]; rw [hq, stateDensity_mkState_of_nonneg hnn, stateVel_mkState]
      have hm_kin : AEStronglyMeasurable (fun q ↦ Φ_kin (z_mk k q)) μ_Q :=
        (hΦ_kin_cont.measurable.comp (hzm k)).aestronglyMeasurable
      have hlint : ∫⁻ q, ‖Φ_kin (z_mk k q)‖ₑ ∂μ_Q ≤ ENNReal.ofReal (T * (2 * E₀)) := by
        rw [lintegral_congr_ae (heq_kin.mono fun _ h ↦ by dsimp only at h; rw [h]),
          lintegral_prod _ (hm_kin.congr heq_kin).eNorm]
        calc ∫⁻ t, (∫⁻ x, ‖ρ k t x * ‖u k t x‖ ^ 2‖ₑ) ∂μ_T
            ≤ ∫⁻ _t, ENNReal.ofReal (2 * E₀) ∂μ_T :=
              lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
                have hk_t := hg_kin_G k t htG
                rw [← ofReal_integral_norm_eq_lintegral_eNorm hk_t.1]
                exact ENNReal.ofReal_le_ofReal hk_t.2)
          _ = ENNReal.ofReal (T * (2 * E₀)) := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * E₀), mul_comm]
      have hkin_q : Integrable (fun q ↦ Φ_kin (z_mk k q)) μ_Q :=
        ⟨hm_kin, hlint.trans_lt ENNReal.ofReal_lt_top⟩
      have hkin_bd : ∫ q, Φ_kin (z_mk k q) ∂μ_Q ≤ T * (2 * E₀) := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
          ofReal_integral_eq_lintegral_ofReal hkin_q
            (Eventually.of_forall fun q ↦ hΦ_kin_nn (z_mk k q))]
        simpa only [Real.eNorm_eq_ofReal (hΦ_kin_nn _)] using hlint
      have hprod_int : Integrable (fun q ↦ η_pos q * Φ_kin (z_mk k q)) μ_Q :=
        hkin_q.bdd_mul (c := 2 * B * (CK * M_ρ)) hη_pos_meas.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_of_nonneg (hη_pos_nn q)]; exact hη_pos_bd q)
      refine ⟨hprod_int, (integral_mono hprod_int (hkin_q.const_mul _) fun q ↦
        mul_le_mul_of_nonneg_right (hη_pos_bd q) (hΦ_kin_nn _)).trans ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hkin_bd (by positivity)
    obtain ⟨hae_kin_ν, hP_lim_int, _⟩ := youngMeasure_integral_le_of_le_of_continuous_nonneg
      hzm hlim.young_ν hzgen hΦ_kin_cont hΦ_kin_nn hη_pos_meas hη_pos_nn hη_pos_bd
      (fun k ↦ (hPk_int k).1) (fun k ↦ (hPk_int k).2)
    have hP_lim_enn : ENNReal.ofReal (∫ q, η_pos q * youngPairing (ν q) Φ_kin ∂μ_Q) ≤
        liminf (fun k ↦ ENNReal.ofReal (∫ q, η_pos q * Φ_kin (z_mk k q) ∂μ_Q)) atTop := by
      have hlsc_pos := youngMeasure_lintegral_le_liminf_of_continuous_nonneg hzm hlim.young_ν hzgen
        hΦ_kin_cont hΦ_kin_nn hη_pos_meas hη_pos_nn hη_pos_bd
      have hlhs_eq : ENNReal.ofReal (∫ q, η_pos q * youngPairing (ν q) Φ_kin ∂μ_Q) =
          ∫⁻ q, ∫⁻ z, ENNReal.ofReal (η_pos q * Φ_kin z) ∂(ν q) ∂μ_Q := by
        rw [ofReal_integral_eq_lintegral_ofReal hP_lim_int
          (Eventually.of_forall fun q ↦ mul_nonneg (hη_pos_nn q) (integral_nonneg hΦ_kin_nn))]
        refine lintegral_congr_ae (hae_kin_ν.mono fun q hq ↦ ?_)
        dsimp only
        rcases hq with h0 | hq_int
        · simp [h0]
        · rw [← ofReal_integral_eq_lintegral_ofReal (hq_int.const_mul (η_pos q))
            (Eventually.of_forall fun z ↦ mul_nonneg (hη_pos_nn q) (hΦ_kin_nn z)),
            integral_const_mul, youngPairing_apply]
      have hrhs_eq : (fun k ↦ ENNReal.ofReal (∫ q, η_pos q * Φ_kin (z_mk k q) ∂μ_Q)) =
          fun k ↦ ∫⁻ q, ENNReal.ofReal (η_pos q * Φ_kin (z_mk k q)) ∂μ_Q :=
        funext fun k ↦ ofReal_integral_eq_lintegral_ofReal (hPk_int k).1
          (Eventually.of_forall fun q ↦ mul_nonneg (hη_pos_nn q) (hΦ_kin_nn _))
      rwa [hlhs_eq, hrhs_eq]
    -- Replacement error `err1` via `tendsto_weighted_conv_diff_zero`
    obtain ⟨herr1_s_int, herr1_tend⟩ := tendsto_weighted_conv_diff_zero (B := 2 * B)
      (η := fun t ↦ 2 * η t) (f_lim := fun t x ↦ youngDensity (ν (t, x)))
      (mul_nonneg zero_le_two hB0) hCK0 (mul_nonneg zero_le_two hE₀) hMρ0 hK_cont hK_abs
      (continuous_mul.measurable.comp (measurable_const.prodMk hη_meas))
      (fun t ↦ mul_nonneg zero_le_two (hη_nn t))
      (fun t ↦ mul_le_mul_of_nonneg_left (hη_le t) zero_le_two)
      hlim.G_meas hlim.G_null hGlim_meas hGlim_null
      (fun k ↦ (continuous_mul.comp_aestronglyMeasurable
        ((hlim.ρ_meas k).prodMk ((hlim.u_meas k).norm.pow 2))).congr
          (Eventually.of_forall fun _ ↦ rfl)) hlim.ρ_meas hρ_lim_sm
      hg_kin_G hf_ρ_G hfl_ρ_G hr_unif_ae
    -- Momentum cross term `Q_k → Q_lim`
    have hQ_coord : ∀ i : Fin d,
        Tendsto (fun k ↦ ∫ t, η t * (∫ x, (ρ k t x * u k t x i) *
          (∫ y, K (x - y) * (ρ k t y * u k t y i))) ∂μ_T) atTop
          (𝓝 (∫ t, η t * (∫ x, youngMomentum (ν (t, x)) i *
            (∫ y, K (x - y) * youngMomentum (ν (t, y)) i)) ∂μ_T)) := fun i ↦ by
      have hf_mi_G : ∀ k, ∀ t ∈ G k,
          Integrable (fun y ↦ ρ k t y * u k t y i) volume ∧
          ∫ y, ‖ρ k t y * u k t y i‖ ≤ M_m := fun k t htG ↦ by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm_i, hm_b⟩ := hlim.slice_bounds k t htG
        have hci : Integrable (fun y ↦ ρ k t y * u k t y i) volume :=
          ((projL i).integrable_comp hm_i).congr
            (Eventually.of_forall fun y ↦ by simp [projL])
        refine ⟨hci, (integral_mono hci.norm hm_i.norm fun y ↦ ?_).trans hm_b⟩
        simpa only [PiLp.smul_apply, smul_eq_mul] using PiLp.norm_apply_le (ρ k t y • u k t y) i
      have hfl_mi_G : ∀ t ∈ G_lim,
          Integrable (fun y ↦ youngMomentum (ν (t, y)) i) volume ∧
          ∫ y, ‖youngMomentum (ν (t, y)) i‖ ≤ M_m := fun t ht ↦ by
        obtain ⟨_, _, _, _, _, _, _, _, _, hm_i, hm_b⟩ := hGlim t ht
        have hci : Integrable (fun y ↦ youngMomentum (ν (t, y)) i) volume :=
          ((projL i).integrable_comp hm_i).congr (Eventually.of_forall fun _ ↦ rfl)
        exact ⟨hci, (integral_mono hci.norm hm_i.norm fun y ↦ PiLp.norm_apply_le _ i).trans hm_b⟩
      have hw_unif := ae_tendsto_sup_conv_scalar hMm0 hK_cont hlim.G_null hf_mi_G
        (hGlim_ae.mono hfl_mi_G) (fun ψ ↦ by
          let Ψ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)) :=
            ⟨fun y ↦ ψ y • EuclideanSpace.single i (1 : ℝ), ψ.continuous.smul continuous_const⟩
          refine (hlim.cweak_momentum Ψ).mono fun t ht ↦ ?_
          have hl : ∀ k, (∫ y, ⟪ρ k t y • u k t y, Ψ y⟫) = ∫ y, (ρ k t y * u k t y i) * ψ y :=
            fun k ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
              change ⟪ρ k t y • u k t y, ψ y • EuclideanSpace.single i (1 : ℝ)⟫ = _
              rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
              dsimp only
              rw [starRingEnd_apply, star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul,
                mul_comm (ψ y)])
          have hr : (∫ y, ⟪youngMomentum (ν (t, y)), Ψ y⟫) =
              ∫ y, youngMomentum (ν (t, y)) i * ψ y :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by
              change ⟪youngMomentum (ν (t, y)), ψ y • EuclideanSpace.single i (1 : ℝ)⟫ = _
              rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
              dsimp only
              rw [starRingEnd_apply, star_trivial, one_mul, mul_comm (ψ y)])
          simpa only [hl, hr] using ht)
      have hfl_i_sm : StronglyMeasurable
          (uncurry fun t x ↦ youngMomentum (ν (t, x)) i) :=
        (projL i).continuous.comp_stronglyMeasurable hm_ym_sm
      have hf_i_m : ∀ k, AEStronglyMeasurable
          (uncurry fun t x ↦ ρ k t x * u k t x i) μ_Q := fun k ↦
        (continuous_mul.comp_aestronglyMeasurable
          ((hlim.ρ_meas k).prodMk ((projL i).continuous.comp_aestronglyMeasurable
            (hlim.u_meas k)))).congr (Eventually.of_forall fun _ ↦ rfl)
      obtain ⟨herr2_int, herr2_tend⟩ := tendsto_weighted_conv_diff_zero
        (f_lim := fun t x ↦ youngMomentum (ν (t, x)) i) hB0 hCK0 hMm0 hMm0
        hK_cont hK_abs hη_meas hη_nn hη_le hlim.G_meas hlim.G_null hGlim_meas hGlim_null
        hf_i_m hf_i_m hfl_i_sm hf_mi_G hf_mi_G hfl_mi_G hw_unif
      let w_raw : ℝ × PeriodicTorus d → ℝ := fun q ↦ ∫ y, K (q.2 - y) * youngMomentum (ν (q.1, y)) i
      let w_lim : ℝ × PeriodicTorus d → ℝ :=
        (G_lim ×ˢ (univ : Set (PeriodicTorus d))).indicator w_raw
      have hw_raw_sm : StronglyMeasurable w_raw := by
        have hm_in : StronglyMeasurable (fun r : (ℝ × PeriodicTorus d) × PeriodicTorus d ↦
            K (r.1.2 - r.2) * youngMomentum (ν (r.1.1, r.2)) i) :=
          ((hK_cont.comp
            ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
            (hfl_i_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact hm_in.integral_prod_right'
      have hw_lim_meas : Measurable w_lim :=
        hw_raw_sm.measurable.indicator (hGlim_meas.prod MeasurableSet.univ)
      have hw_lim_bd : ∀ q, |w_lim q| ≤ CK * M_m := fun q ↦ by
        by_cases hq : q.1 ∈ G_lim
        · dsimp only [w_lim]
          rw [indicator_of_mem (show q ∈ G_lim ×ˢ univ from ⟨hq, mem_univ _⟩)]
          exact (conv_bound_of_integrable hK_cont hCK0 hK_abs
            (hfl_mi_G q.1 hq).1 (hfl_mi_G q.1 hq).2 q.2).2
        · dsimp only [w_lim]
          rw [indicator_of_notMem (show q ∉ G_lim ×ˢ univ from fun h ↦ hq h.1), abs_zero]
          positivity
      let Ψ_w : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
        fun q ↦ (η q.1 * w_lim q) • EuclideanSpace.single i (1 : ℝ)
      have hΨ_meas : Measurable Ψ_w :=
        ((hη_meas.comp measurable_fst).mul hw_lim_meas).smul measurable_const
      have hnorm_single : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single]
      have hΨ_bd : ∀ q, ‖Ψ_w q‖ ≤ B * (CK * M_m) := fun q ↦ by
        dsimp only [Ψ_w]
        rw [norm_smul, hnorm_single, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn q.1)]
        exact mul_le_mul (hη_le q.1) (hw_lim_bd q) (abs_nonneg _) hB0
      have hweak_fixed := hlim.momentum_weak Ψ_w hΨ_meas.aestronglyMeasurable
        ⟨B * (CK * M_m), Eventually.of_forall hΨ_bd⟩
      have hmom_k_q : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d ↦
          ρ k q.1 q.2 • u k q.1 q.2) μ_Q := fun k ↦ by
        have hm_q : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
            ρ k q.1 q.2 • u k q.1 q.2) μ_Q :=
          (continuous_smul.comp_aestronglyMeasurable
            ((hlim.ρ_meas k).prodMk (hlim.u_meas k))).congr (Eventually.of_forall fun _ ↦ rfl)
        refine ⟨hm_q, (?_ : ∫⁻ q, ‖ρ k q.1 q.2 • u k q.1 q.2‖ₑ ∂μ_Q ≤
          ENNReal.ofReal (T * M_m)).trans_lt ENNReal.ofReal_lt_top⟩
        rw [lintegral_prod _ hm_q.eNorm]
        calc ∫⁻ t, (∫⁻ x, ‖ρ k t x • u k t x‖ₑ) ∂μ_T
            ≤ ∫⁻ _t, ENNReal.ofReal M_m ∂μ_T :=
              lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm_i, hm_b⟩ := hlim.slice_bounds k t htG
                rw [← ofReal_integral_norm_eq_lintegral_eNorm hm_i]
                exact ENNReal.ofReal_le_ofReal hm_b)
          _ = ENNReal.ofReal (T * M_m) := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                ← ENNReal.ofReal_mul hMm0, mul_comm]
      have hfixed_prod_k : ∀ k, Integrable (fun q ↦ ⟪Ψ_w q, ρ k q.1 q.2 • u k q.1 q.2⟫) μ_Q :=
        fun k ↦ ((hmom_k_q k).norm.const_mul (B * (CK * M_m))).mono'
          ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
            (hΨ_meas.aestronglyMeasurable.prodMk (hmom_k_q k).aestronglyMeasurable))
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hΨ_bd q) (norm_nonneg _)))
      have hfixed_lhs : ∀ k, (∫ q, ⟪Ψ_w q, ρ k q.1 q.2 • u k q.1 q.2⟫ ∂μ_Q) =
          ∫ t, η t * (∫ x, (ρ k t x * u k t x i) * w_lim (t, x)) ∂μ_T := fun k ↦ by
        rw [integral_prod _ (hfixed_prod_k k)]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        have heq_x : (fun x ↦ ⟪Ψ_w (t, x), ρ k t x • u k t x⟫) =
            fun x ↦ η t * ((ρ k t x * u k t x i) * w_lim (t, x)) := funext fun x ↦ by
          dsimp only [Ψ_w]
          rw [real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
            star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      have hfixed_rhs : (∫ q, ⟪Ψ_w q, youngMomentum (ν q)⟫ ∂μ_Q) =
          ∫ t, η t * (∫ x, youngMomentum (ν (t, x)) i * w_raw (t, x)) ∂μ_T := by
        have hlint : ∫⁻ q, ‖youngMomentum (ν q)‖ₑ ∂μ_Q ≤ ENNReal.ofReal (T * M_m) := by
          rw [lintegral_prod _ hm_ym_sm.aestronglyMeasurable.eNorm]
          calc ∫⁻ t, (∫⁻ x, ‖youngMomentum (ν (t, x))‖ₑ) ∂μ_T
              ≤ ∫⁻ _t, ENNReal.ofReal M_m ∂μ_T :=
                lintegral_mono_ae (hmom_lim.mono fun t ht ↦ by
                  rw [← ofReal_integral_norm_eq_lintegral_eNorm ht.2.2.2.2.2.2.2.2.1]
                  exact ENNReal.ofReal_le_ofReal ht.2.2.2.2.2.2.2.2.2)
            _ = ENNReal.ofReal (T * M_m) := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                  ← ENNReal.ofReal_mul hMm0, mul_comm]
        have hmom_q : Integrable (fun q ↦ youngMomentum (ν q)) μ_Q :=
          ⟨hm_ym_sm.aestronglyMeasurable, hlint.trans_lt ENNReal.ofReal_lt_top⟩
        have hm_prod : Integrable (fun q ↦ ⟪Ψ_w q, youngMomentum (ν q)⟫) μ_Q :=
          (hmom_q.norm.const_mul (B * (CK * M_m))).mono'
            ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
              (hΨ_meas.aestronglyMeasurable.prodMk hmom_q.aestronglyMeasurable))
            (Eventually.of_forall fun q ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hΨ_bd q) (norm_nonneg _)))
        rw [integral_prod _ hm_prod]
        refine integral_congr_ae (hGlim_ae.mono fun t htGl ↦ ?_)
        dsimp only
        have heq_x : (fun x ↦ ⟪Ψ_w (t, x), youngMomentum (ν (t, x))⟫) =
            fun x ↦ η t * (youngMomentum (ν (t, x)) i * w_raw (t, x)) := funext fun x ↦ by
          have hw_eq : w_lim (t, x) = w_raw (t, x) :=
            indicator_of_mem (show (t, x) ∈ G_lim ×ˢ univ from ⟨htGl, mem_univ x⟩) _
          dsimp only [Ψ_w]; rw [hw_eq, real_inner_smul_left, EuclideanSpace.inner_single_left,
            starRingEnd_apply, star_trivial, one_mul]; ring
        rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      have hadd := herr2_tend.add hweak_fixed
      rw [zero_add, hfixed_rhs] at hadd
      refine hadd.congr fun k ↦ ?_
      rw [hfixed_lhs k]
      have hint2 : Integrable
          (fun t ↦ η t * ∫ x, (ρ k t x * u k t x i) * w_lim (t, x)) μ_T :=
        (hfixed_prod_k k).integral_prod_left.congr (Eventually.of_forall fun t ↦ by
          dsimp only
          have heq_x : (fun x ↦ ⟪Ψ_w (t, x), ρ k t x • u k t x⟫) =
              fun x ↦ η t * ((ρ k t x * u k t x i) * w_lim (t, x)) := funext fun x ↦ by
            dsimp only [Ψ_w]
            rw [real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
              star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul]; ring
          rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul])
      rw [← integral_add_fn' (herr2_int k) hint2]
      refine integral_congr_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ ?_)
      have hf_t := hf_mi_G k t htG
      have hw_c : Continuous (fun x ↦ w_lim (t, x)) := by
        by_cases htGl : t ∈ G_lim
        · have heq : (fun x ↦ w_lim (t, x)) = fun x ↦ w_raw (t, x) :=
            funext fun x ↦ indicator_of_mem (show (t, x) ∈ G_lim ×ˢ univ from ⟨htGl, mem_univ x⟩) _
          rw [heq]; exact continuous_torus_conv hK_cont (hfl_mi_G t htGl).1
        · have heq : (fun x ↦ w_lim (t, x)) = fun _ ↦ 0 :=
            funext fun x ↦ indicator_of_notMem
              (show (t, x) ∉ G_lim ×ˢ univ from fun h ↦ htGl h.1) _
          rw [heq]; exact continuous_const
      have hdiff_c : Continuous (fun x ↦
          (∫ y, K (x - y) * (ρ k t y * u k t y i)) - w_lim (t, x)) :=
        (continuous_torus_conv hK_cont hf_t.1).sub hw_c
      have hi_a := (mul_cont_bound_of_integrable hf_t.1 hf_t.2 hdiff_c
        (Bw := 2 * (CK * M_m)) (by positivity) fun x ↦
          ((abs_sub _ _).trans (add_le_add
            (conv_bound_of_integrable hK_cont hCK0 hK_abs hf_t.1 hf_t.2 x).2
            (hw_lim_bd (t, x)))).trans_eq (by ring)).1
      have hi_b := (mul_cont_bound_of_integrable hf_t.1 hf_t.2 hw_c
        (Bw := CK * M_m) (by positivity) fun x ↦ hw_lim_bd (t, x)).1
      dsimp only
      rw [← mul_add, ← integral_add_fn' hi_a hi_b]
      exact congrArg (η t * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    have hQ_tend : Tendsto
        (fun k ↦ 2 * ∑ i : Fin d, ∫ t, η t * (∫ x, (ρ k t x * u k t x i) *
          (∫ y, K (x - y) * (ρ k t y * u k t y i))) ∂μ_T) atTop
        (𝓝 (2 * ∑ i : Fin d, ∫ t, η t * (∫ x, youngMomentum (ν (t, x)) i *
          (∫ y, K (x - y) * youngMomentum (ν (t, y)) i)) ∂μ_T)) :=
      tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun i _ ↦ hQ_coord i)
    -- Combine `I_lim` and `I_k`
    let I_lim : ℝ := ∫ t, η t * (∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        K (p.1 - p.2)) ∂μ_T
    let I_k : ℕ → ℝ := fun k ↦ ∫ t, η t * (∫ p : PeriodicTorus d × PeriodicTorus d,
      ρ k t p.1 * ρ k t p.2 * ‖u k t p.1 - u k t p.2‖ ^ 2 * K (p.1 - p.2)) ∂μ_T
    have hP_eq : ∀ t ∈ G_lim, (∫ x, η_pos (t, x) * youngPairing (ν (t, x)) Φ_kin) =
        2 * η t * (∫ x, youngPairing (ν (t, x)) Φ_kin *
          (∫ y, K (x - y) * youngDensity (ν (t, y)))) := fun t htGl ↦ by
      have heq : (fun x ↦ η_pos (t, x) * youngPairing (ν (t, x)) Φ_kin) =
          fun x ↦ (2 * η t) * (youngPairing (ν (t, x)) Φ_kin *
            (∫ y, K (x - y) * youngDensity (ν (t, y)))) := funext fun x ↦ by
        have hr_eq : r_lim (t, x) = r_raw (t, x) :=
          indicator_of_mem (show (t, x) ∈ G_lim ×ˢ univ from ⟨htGl, mem_univ x⟩) _
        dsimp only [η_pos, r_raw] at hr_eq ⊢; rw [hr_eq]; ring
      rw [integral_congr_ae (Eventually.of_forall (congrFun heq)), integral_const_mul]
    have hP_s_int := hP_lim_int.integral_prod_left.congr (hGlim_ae.mono hP_eq)
    have hQ_s_int : ∀ i : Fin d, Integrable (fun t ↦ η t *
        (∫ x, youngMomentum (ν (t, x)) i *
          (∫ y, K (x - y) * youngMomentum (ν (t, y)) i))) μ_T := fun i ↦ by
      have hfl_i_sm := (projL i).continuous.comp_stronglyMeasurable hm_ym_sm
      have hm_conv : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
          ∫ y, K (q.2 - y) * youngMomentum (ν (q.1, y)) i) :=
        (((hK_cont.comp
          ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
          (hfl_i_sm.comp_measurable
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).integral_prod_right'
      refine Integrable.of_bound
        ((hη_meas.stronglyMeasurable.mul
          (hfl_i_sm.mul hm_conv).integral_prod_right').aestronglyMeasurable)
        (B * (M_m * (CK * M_m))) (hGlim_ae.mono fun t htGl ↦ ?_)
      obtain ⟨_, _, _, _, _, _, _, _, _, hm_i, hm_b⟩ := hGlim t htGl
      have hci : Integrable (fun y ↦ youngMomentum (ν (t, y)) i) volume :=
        ((projL i).integrable_comp hm_i).congr (Eventually.of_forall fun _ ↦ rfl)
      have hci_bd : ∫ y, ‖youngMomentum (ν (t, y)) i‖ ≤ M_m :=
        (integral_mono hci.norm hm_i.norm fun y ↦ PiLp.norm_apply_le _ i).trans hm_b
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn t)]
      exact mul_le_mul (hη_le t)
        (mul_cont_bound_of_integrable hci hci_bd (continuous_torus_conv hK_cont hci)
          (by positivity) fun x ↦
            (conv_bound_of_integrable hK_cont hCK0 hK_abs hci hci_bd x).2).2
        (abs_nonneg _) hB0
    have hQ_sum_int : Integrable (fun t ↦ ∑ i : Fin d, η t *
        (∫ x, youngMomentum (ν (t, x)) i *
          (∫ y, K (x - y) * youngMomentum (ν (t, y)) i))) μ_T := by
      refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]; exact int_add_fn (hQ_s_int i) ih
    have hI_lim_eq : I_lim =
        (∫ q, η_pos q * youngPairing (ν q) Φ_kin ∂μ_Q) -
        2 * ∑ i : Fin d, ∫ t, η t * (∫ x, youngMomentum (ν (t, x)) i *
          (∫ y, K (x - y) * youngMomentum (ν (t, y)) i)) ∂μ_T := by
      rw [integral_prod _ hP_lim_int, integral_congr_ae (hGlim_ae.mono hP_eq),
        ← integral_finsetSum Finset.univ fun i _ ↦ hQ_s_int i,
        ← integral_const_mul 2, ← integral_sub hP_s_int (hQ_sum_int.const_mul 2)]
      refine integral_congr_ae (hGlim_ae.mono fun t htGl ↦ ?_)
      obtain ⟨⟨ht_z, ht_e, _⟩, hρ_i, _, _, _, _, _, _, _, hm_i, _⟩ := hGlim t htGl
      have hid := (integral_prod_limit_regKernel_eq hγ hK_cont hK_symm hlim.young_ν ht_z ht_e
        hρ_i hm_i).2
      dsimp only [Φ_kin]; rw [hid, ← Finset.mul_sum]; ring
    have hI_k_eq : ∀ k, I_k k =
        (∫ q, η_pos q * Φ_kin (z_mk k q) ∂μ_Q) +
        (∫ t, (2 * η t) * (∫ x, (ρ k t x * ‖u k t x‖ ^ 2) *
          ((∫ y, K (x - y) * ρ k t y) - r_lim (t, x))) ∂μ_T) -
        2 * ∑ i : Fin d, ∫ t, η t * (∫ x, (ρ k t x * u k t x i) *
          (∫ y, K (x - y) * (ρ k t y * u k t y i))) ∂μ_T := fun k ↦ by
      have hmem : ∀ᵐ q ∂μ_Q, q.1 ∈ G k :=
        Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_diff_null (hlim.G_null k))
      have heq_kin : (fun q : ℝ × PeriodicTorus d ↦ η_pos q * Φ_kin (z_mk k q)) =ᵐ[μ_Q]
          fun q ↦ η_pos q * (ρ k q.1 q.2 * ‖u k q.1 q.2‖ ^ 2) := by
        filter_upwards [(hzae k).symm, hmem] with q hq hqG
        have hnn := hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self (hlim.G_sub k hqG)) q.2
        dsimp only [Φ_kin]; rw [hq, stateDensity_mkState_of_nonneg hnn, stateVel_mkState]
      have hPk_eq : ∀ᵐ t ∂μ_T, (∫ x, η_pos (t, x) * Φ_kin (z_mk k (t, x))) =
          2 * η t * (∫ x, (ρ k t x * ‖u k t x‖ ^ 2) * r_lim (t, x)) :=
        (Measure.ae_ae_of_ae_prod heq_kin).mono fun t ht_eq ↦ by
          rw [integral_congr_ae ht_eq]
          have heq_x : (fun x ↦ η_pos (t, x) * (ρ k t x * ‖u k t x‖ ^ 2)) =
              fun x ↦ (2 * η t) * ((ρ k t x * ‖u k t x‖ ^ 2) * r_lim (t, x)) :=
            funext fun _ ↦ by dsimp only [η_pos]; ring
          rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      rw [integral_prod _ (hPk_int k).1, integral_congr_ae hPk_eq]
      have hPk_s_int := (hPk_int k).1.integral_prod_left.congr hPk_eq
      have hQk_s_int : ∀ i : Fin d, Integrable (fun t ↦ η t *
          (∫ x, (ρ k t x * u k t x i) * (∫ y, K (x - y) * (ρ k t y * u k t y i)))) μ_T := fun i ↦ by
        have hm_k : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
            ρ k q.1 q.2 * u k q.1 q.2 i) μ_Q :=
          continuous_mul.comp_aestronglyMeasurable ((hlim.ρ_meas k).prodMk
            ((projL i).continuous.comp_aestronglyMeasurable (hlim.u_meas k)))
        let m_mk := hm_k.mk (fun q : ℝ × PeriodicTorus d ↦ ρ k q.1 q.2 * u k q.1 q.2 i)
        have hm_conv_mk : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
            ∫ y, K (q.2 - y) * m_mk (q.1, y)) :=
          (((hK_cont.comp
            ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
            (hm_k.stronglyMeasurable_mk.comp_measurable
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).integral_prod_right'
        have hm_conv : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
            ∫ y, K (q.2 - y) * (ρ k q.1 y * u k q.1 y i)) μ_Q :=
          hm_conv_mk.aestronglyMeasurable.congr
            ((Measure.quasiMeasurePreserving_fst.ae
              (Measure.ae_ae_of_ae_prod hm_k.ae_eq_mk)).mono fun q hq ↦
                integral_congr_ae (hq.mono fun y hy ↦ by
                  dsimp only [m_mk] at hy ⊢; rw [hy]))
        refine Integrable.of_bound
          (continuous_mul.comp_aestronglyMeasurable
            (hη_meas.aestronglyMeasurable.prodMk
              (continuous_mul.comp_aestronglyMeasurable
                (hm_k.prodMk hm_conv)).integral_prod_right'))
          (B * (M_m * (CK * M_m))) ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ ?_)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm_i, hm_b⟩ := hlim.slice_bounds k t htG
        have hci : Integrable (fun y ↦ ρ k t y * u k t y i) volume :=
          ((projL i).integrable_comp hm_i).congr
            (Eventually.of_forall fun y ↦ by simp [projL])
        have hci_bd : ∫ y, ‖ρ k t y * u k t y i‖ ≤ M_m :=
          (integral_mono hci.norm hm_i.norm fun y ↦ by
            simpa only [PiLp.smul_apply, smul_eq_mul] using
              PiLp.norm_apply_le (ρ k t y • u k t y) i).trans hm_b
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn t)]
        exact mul_le_mul (hη_le t)
          (mul_cont_bound_of_integrable hci hci_bd (continuous_torus_conv hK_cont hci)
            (by positivity) fun x ↦
              (conv_bound_of_integrable hK_cont hCK0 hK_abs hci hci_bd x).2).2
          (abs_nonneg _) hB0
      have hQk_sum_int : Integrable (fun t ↦ ∑ i : Fin d, η t *
          (∫ x, (ρ k t x * u k t x i) * (∫ y, K (x - y) * (ρ k t y * u k t y i)))) μ_T := by
        refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
        simp_rw [Finset.sum_insert hi]; exact int_add_fn (hQk_s_int i) ih
      rw [← integral_add_fn' hPk_s_int (herr1_s_int k),
        ← integral_finsetSum Finset.univ fun i _ ↦ hQk_s_int i,
        ← integral_const_mul 2,
        ← integral_sub (int_add_fn hPk_s_int (herr1_s_int k)) (hQk_sum_int.const_mul 2)]
      refine integral_congr_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ ?_)
      obtain ⟨_, _, _, _, hρ_i, _, _, _, hk_i, _, _, _, hm_i, _⟩ := hlim.slice_bounds k t htG
      have hid := (integral_prod_viscous_regKernel_eq hK_cont hK_symm hρ_i hk_i hm_i).2
      have hk_t := hg_kin_G k t htG
      have hf_t := hf_ρ_G k t htG
      have hw_c : Continuous (fun x ↦ r_lim (t, x)) := by
        by_cases htGl : t ∈ G_lim
        · have heq : (fun x ↦ r_lim (t, x)) = fun x ↦ r_raw (t, x) :=
            funext fun x ↦ indicator_of_mem (show (t, x) ∈ G_lim ×ˢ univ from ⟨htGl, mem_univ x⟩) _
          rw [heq]; exact continuous_torus_conv hK_cont (hfl_ρ_G t htGl).1
        · have heq : (fun x ↦ r_lim (t, x)) = fun _ ↦ 0 :=
            funext fun x ↦ indicator_of_notMem
              (show (t, x) ∉ G_lim ×ˢ univ from fun h ↦ htGl h.1) _
          rw [heq]; exact continuous_const
      have ha_int := (mul_cont_bound_of_integrable hk_t.1 hk_t.2 hw_c
        (Bw := CK * M_ρ) (by positivity) fun x ↦
          (abs_of_nonneg (hr_lim_nn (t, x))).trans_le (hr_lim_bd (t, x))).1
      have hdiff_r : Continuous (fun x ↦ (∫ y, K (x - y) * ρ k t y) - r_lim (t, x)) :=
        (continuous_torus_conv hK_cont hf_t.1).sub hw_c
      have hb_int := (mul_cont_bound_of_integrable hk_t.1 hk_t.2 hdiff_r
        (Bw := 2 * (CK * M_ρ)) (by positivity) fun x ↦
          ((abs_sub _ _).trans (add_le_add
            (conv_bound_of_integrable hK_cont hCK0 hK_abs hf_t.1 hf_t.2 x).2
            ((abs_of_nonneg (hr_lim_nn (t, x))).trans_le (hr_lim_bd (t, x))))).trans_eq
            (by ring)).1
      dsimp only
      rw [hid, ← Finset.mul_sum, ← mul_add (2 * η t), ← integral_add_fn' ha_int hb_int]
      have hadd_eq : (∫ x, ((ρ k t x * ‖u k t x‖ ^ 2) * r_lim (t, x) +
          (ρ k t x * ‖u k t x‖ ^ 2) * ((∫ y, K (x - y) * ρ k t y) - r_lim (t, x)))) =
          ∫ x, (ρ k t x * ‖u k t x‖ ^ 2) * (∫ y, K (x - y) * ρ k t y) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hadd_eq]; ring
    have hev_I : ∀ ε > 0, ∀ᶠ k in atTop, I_lim - ε ≤ I_k k := by
      intro ε hε
      let P_lim := ∫ q, η_pos q * youngPairing (ν q) Φ_kin ∂μ_Q
      let P_k : ℕ → ℝ := fun k ↦ ∫ q, η_pos q * Φ_kin (z_mk k q) ∂μ_Q
      have hP_ev : ∀ᶠ k in atTop, P_lim - ε / 3 ≤ P_k k := by
        rcases le_or_gt P_lim (ε / 3) with hle | hgt
        · exact Eventually.of_forall fun k ↦ by
            have : 0 ≤ P_k k :=
              integral_nonneg_of_ae (Eventually.of_forall fun q ↦
                mul_nonneg (hη_pos_nn q) (hΦ_kin_nn (z_mk k q)))
            linarith
        · have hlt_enn : ENNReal.ofReal (P_lim - ε / 3) <
              liminf (fun k ↦ ENNReal.ofReal (P_k k)) atTop :=
            ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le hP_lim_enn
          rw [Filter.liminf_eq, lt_sSup_iff] at hlt_enn
          obtain ⟨a, ha_ev, ha_gt⟩ := hlt_enn
          exact ha_ev.mono fun k hk ↦
            le_of_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp (ha_gt.trans_le hk))
      have herr1_ev : ∀ᶠ k in atTop, -(ε / 3) ≤
          ∫ t, (2 * η t) * (∫ x, (ρ k t x * ‖u k t x‖ ^ 2) *
            ((∫ y, K (x - y) * ρ k t y) - r_lim (t, x))) ∂μ_T :=
        (Metric.tendsto_atTop.mp herr1_tend (ε / 3) (by positivity) |>
          eventually_atTop.mpr).mono fun k hk ↦ by
            rw [Real.dist_eq, sub_zero] at hk; linarith [(abs_lt.mp hk).1]
      have hQ_ev : ∀ᶠ k in atTop,
          2 * ∑ i : Fin d, ∫ t, η t * (∫ x, (ρ k t x * u k t x i) *
            (∫ y, K (x - y) * (ρ k t y * u k t y i))) ∂μ_T ≤
          (2 * ∑ i : Fin d, ∫ t, η t * (∫ x, youngMomentum (ν (t, x)) i *
            (∫ y, K (x - y) * youngMomentum (ν (t, y)) i)) ∂μ_T) + ε / 3 :=
        (Metric.tendsto_atTop.mp hQ_tend (ε / 3) (by positivity) |>
          eventually_atTop.mpr).mono fun k hk ↦ by
            rw [Real.dist_eq] at hk; linarith [(abs_lt.mp hk).2]
      filter_upwards [hP_ev, herr1_ev, hQ_ev] with k h1 h2 h3
      rw [hI_lim_eq, hI_k_eq k]; dsimp only [P_lim, P_k] at h1; linarith
    -- Express `ENNReal.ofReal I_lim` as the iterated `lintegral` and compare with `I_k k`
    have hdv_nn : ∀ t (p : PeriodicTorus d × PeriodicTorus d),
        0 ≤ youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          K (p.1 - p.2) := fun t p ↦
      mul_nonneg (integral_nonneg fun w ↦
        mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
        (hK_nn _)
    have hI_lim_enn_eq :
        ∫⁻ t, ENNReal.ofReal (η t) *
            (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
              ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
                (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
                K (p.1 - p.2))) ∂μ_T = ENNReal.ofReal I_lim := by
      have hslice_int : Integrable (fun t ↦ η t * (∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            K (p.1 - p.2))) μ_T := by
        refine (int_sub_fn hP_s_int (hQ_sum_int.const_mul 2)).congr (hGlim_ae.mono fun t htGl ↦ ?_)
        obtain ⟨⟨ht_z, ht_e, _⟩, hρ_i, _, _, _, _, _, _, _, hm_i, _⟩ := hGlim t htGl
        have hid := (integral_prod_limit_regKernel_eq hγ hK_cont hK_symm hlim.young_ν ht_z ht_e
          hρ_i hm_i).2
        dsimp only [Φ_kin]; rw [hid, ← Finset.mul_sum]; ring
      rw [ofReal_integral_eq_lintegral_ofReal hslice_int
        (Eventually.of_forall fun t ↦ mul_nonneg (hη_nn t) (integral_nonneg (hdv_nn t)))]
      refine lintegral_congr_ae (hGlim_ae.mono fun t htGl ↦ ?_)
      dsimp only
      obtain ⟨⟨ht_z, ht_e, _⟩, hρ_i, _, _, _, _, _, _, _, hm_i, _⟩ := hGlim t htGl
      obtain ⟨hp_int, _⟩ := integral_prod_limit_regKernel_eq hγ hK_cont hK_symm hlim.young_ν
        ht_z ht_e hρ_i hm_i
      rw [ENNReal.ofReal_mul (hη_nn t),
        ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall (hdv_nn t))]
    have hIk_le_per : ∀ k, ENNReal.ofReal (I_k k) ≤
        ∫⁻ q : ℝ × PeriodicTorus d × PeriodicTorus d,
          ENNReal.ofReal (η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)))
          ∂μ_P := fun k ↦ by
      let qmp1 : QuasiMeasurePreserving
          (Prod.map id (Prod.fst : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
        (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst
      let qmp2 : QuasiMeasurePreserving
          (Prod.map id (Prod.snd : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
        (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd
      have hρ1 := (hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1
      have hρ2 := (hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2
      have hu1 := (hlim.u_meas k).comp_quasiMeasurePreserving qmp1
      have hu2 := (hlim.u_meas k).comp_quasiMeasurePreserving qmp2
      have hbase_m := continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable (hρ1.prodMk hρ2)).prodMk
          ((hu1.sub hu2).norm.pow 2))
      have hm_per : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2))) μ_P :=
        continuous_mul.comp_aestronglyMeasurable
          ((hη_meas.comp measurable_fst).aestronglyMeasurable.prodMk
            (continuous_mul.comp_aestronglyMeasurable (hbase_m.prodMk
              (((measurable_periodicFracKernel lam).comp
                ((measurable_fst.sub measurable_snd).comp measurable_snd)).aestronglyMeasurable))))
      rw [lintegral_prod _ hm_per.aemeasurable.ennreal_ofReal]
      have hIk_nn : ∀ t ∈ G k, ∀ p : PeriodicTorus d × PeriodicTorus d,
          0 ≤ ρ k t p.1 * ρ k t p.2 * ‖u k t p.1 - u k t p.2‖ ^ 2 * K (p.1 - p.2) :=
        fun t htG p ↦ mul_nonneg (mul_nonneg (mul_nonneg
          (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) p.1)
          (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) p.2)) (sq_nonneg _))
          (hK_nn _)
      -- `I_k k` integrand is integrable on `μ_T` via the same decomposition as `hI_k_eq`
      have hIk_s_int : Integrable (fun t ↦ η t * (∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ k t p.1 * ρ k t p.2 * ‖u k t p.1 - u k t p.2‖ ^ 2 * K (p.1 - p.2))) μ_T := by
        have hm_K := continuous_mul.comp_aestronglyMeasurable (hbase_m.prodMk
          ((hK_cont.comp ((continuous_fst.sub continuous_snd).comp continuous_snd)
            ).aestronglyMeasurable))
        refine Integrable.of_bound
          (continuous_mul.comp_aestronglyMeasurable
            (hη_meas.aestronglyMeasurable.prodMk hm_K.integral_prod_right'))
          (B * (2 * ((2 * E₀) * (CK * M_ρ)) + 2 * (d : ℝ) * (M_m * (CK * M_m))))
          ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ ?_)
        obtain ⟨_, _, _, _, hρ_i, _, _, _, hk_i, _, _, _, hm_i, hm_b⟩ := hlim.slice_bounds k t htG
        obtain ⟨_, hp_eq⟩ := integral_prod_viscous_regKernel_eq hK_cont hK_symm hρ_i hk_i hm_i
        have hnn_int : 0 ≤ ∫ p : PeriodicTorus d × PeriodicTorus d,
            ρ k t p.1 * ρ k t p.2 * ‖u k t p.1 - u k t p.2‖ ^ 2 * K (p.1 - p.2) :=
          integral_nonneg_of_ae (Eventually.of_forall (hIk_nn t htG))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn t), abs_of_nonneg hnn_int]
        refine mul_le_mul (hη_le t) ?_ hnn_int hB0
        rw [hp_eq]
        have hk_t := hg_kin_G k t htG
        have hf_t := hf_ρ_G k t htG
        have h1_le : (∫ x, (ρ k t x * ‖u k t x‖ ^ 2) * (∫ y, K (x - y) * ρ k t y)) ≤
            (2 * E₀) * (CK * M_ρ) :=
          (le_abs_self _).trans
            (mul_cont_bound_of_integrable hk_t.1 hk_t.2 (continuous_torus_conv hK_cont hf_t.1)
              (Bw := CK * M_ρ) (by positivity) fun x ↦
                (conv_bound_of_integrable hK_cont hCK0 hK_abs hf_t.1 hf_t.2 x).2).2
        have h2_le : -(∑ i : Fin d, ∫ x, (ρ k t x * u k t x i) *
            (∫ y, K (x - y) * (ρ k t y * u k t y i))) ≤ (d : ℝ) * (M_m * (CK * M_m)) := by
          refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          calc ∑ i : Fin d, |∫ x, (ρ k t x * u k t x i) *
                (∫ y, K (x - y) * (ρ k t y * u k t y i))|
              ≤ ∑ _i : Fin d, M_m * (CK * M_m) := Finset.sum_le_sum fun i _ ↦ by
                have hci : Integrable (fun y ↦ ρ k t y * u k t y i) volume :=
                  ((projL i).integrable_comp hm_i).congr
                    (Eventually.of_forall fun y ↦ by simp [projL])
                have hci_bd : ∫ y, ‖ρ k t y * u k t y i‖ ≤ M_m :=
                  (integral_mono hci.norm hm_i.norm fun y ↦ by
                    simpa only [PiLp.smul_apply, smul_eq_mul] using
                      PiLp.norm_apply_le (ρ k t y • u k t y) i).trans hm_b
                exact (mul_cont_bound_of_integrable hci hci_bd
                  (continuous_torus_conv hK_cont hci) (Bw := CK * M_m) (by positivity) fun x ↦
                    (conv_bound_of_integrable hK_cont hCK0 hK_abs hci hci_bd x).2).2
            _ = (d : ℝ) * (M_m * (CK * M_m)) := by simp
        linarith
      rw [ofReal_integral_eq_lintegral_ofReal hIk_s_int
        ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦
          mul_nonneg (hη_nn t) (integral_nonneg_of_ae (Eventually.of_forall (hIk_nn t htG))))]
      refine lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ ?_)
      obtain ⟨_, _, _, _, hρ_i, _, _, _, hk_i, _, _, _, hm_i, _⟩ := hlim.slice_bounds k t htG
      obtain ⟨hp_int, _⟩ := integral_prod_viscous_regKernel_eq hK_cont hK_symm hρ_i hk_i hm_i
      dsimp only
      rw [ENNReal.ofReal_mul (hη_nn t),
        ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall (hIk_nn t htG)),
        ← lintegral_const_mul'' _ hp_int.aemeasurable.ennreal_ofReal]
      refine lintegral_mono fun p ↦ ?_
      rw [← ENNReal.ofReal_mul (hη_nn t)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hK_le_per (p.1 - p.2))
          (mul_nonneg (mul_nonneg
            (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) p.1)
            (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) p.2)) (sq_nonneg _)))
        (hη_nn t))
    rw [hI_lim_enn_eq]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hI_lim_pos : 0 < I_lim := by
      by_contra hnp; push Not at hnp
      rw [ENNReal.ofReal_of_nonpos hnp] at hc; exact not_lt_zero hc
    have hc_top : c < ⊤ := hc.trans_le le_top
    have hc_lt : c.toReal < I_lim := by
      by_contra hge; push Not at hge
      exact hc.not_ge ((ENNReal.ofReal_le_ofReal hge).trans_eq (ENNReal.ofReal_toReal hc_top.ne))
    refine le_liminf_of_le (by isBoundedDefault) ((hev_I ((I_lim - c.toReal) / 2) (by linarith)
      ).mono fun k hk ↦ ?_)
    have h1 : c ≤ ENNReal.ofReal (I_lim - (I_lim - c.toReal) / 2) :=
      (ENNReal.ofReal_toReal hc_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    exact h1.trans ((ENNReal.ofReal_le_ofReal hk).trans (hIk_le_per k))
  -- Monotone convergence `m → ∞`
  have hcont_w : Continuous (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) :=
    (((continuous_stateDensity d).comp continuous_fst).mul
      ((continuous_stateDensity d).comp continuous_snd)).mul
      ((((continuous_stateVel d).comp continuous_fst).sub
        ((continuous_stateVel d).comp continuous_snd)).norm.pow 2)
  have hsm_yp : StronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)) := by
    rw [binaryTensorYoungMeasure_def]
    exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
      hcont_w.stronglyMeasurable
  have hyp_nn : ∀ t (p : PeriodicTorus d × PeriodicTorus d),
      0 ≤ youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) :=
    fun _ _ ↦ integral_nonneg fun w ↦
      mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _)
  have hdiag_ae : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume, p.1 ≠ p.2 :=
    compl_mem_ae_iff.mpr volume_diag_periodicTorus_eq_zero
  have hinner_sup : ∀ t : ℝ,
      (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2))) =
      ⨆ m : ℕ, ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          regFracKernel m lam (p.1 - p.2)) := fun t ↦ by
    have hm_m : ∀ m : ℕ, Measurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          regFracKernel m lam (p.1 - p.2))) := fun m ↦
      ENNReal.measurable_ofReal.comp (continuous_mul.measurable.comp
        ((hsm_yp.measurable.comp (measurable_const.prodMk measurable_id)).prodMk
          ((continuous_regFracKernel m hlam0).measurable.comp
            (measurable_fst.sub measurable_snd))))
    have hmono_m : Monotone (fun (m : ℕ) (p : PeriodicTorus d × PeriodicTorus d) ↦
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          regFracKernel m lam (p.1 - p.2))) := fun _ _ hm p ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (regFracKernel_mono hm lam _)
        (hyp_nn t p))
    rw [← lintegral_iSup hm_m hmono_m]
    refine lintegral_congr_ae (hdiag_ae.mono fun p hp ↦ ?_)
    dsimp only; simp_rw [ENNReal.ofReal_mul (hyp_nn t p)]
    rw [← ENNReal.mul_iSup, iSup_ofReal_regFracKernel_of_ne_zero hlam0 (sub_ne_zero.mpr hp)]
  simp_rw [hinner_sup, ENNReal.mul_iSup]
  have hm_t : ∀ m : ℕ, Measurable (fun t : ℝ ↦
      ENNReal.ofReal (η t) * ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          regFracKernel m lam (p.1 - p.2))) := fun m ↦ by
    have hm_q : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          regFracKernel m lam (q.2.1 - q.2.2))) :=
      ENNReal.measurable_ofReal.comp (continuous_mul.measurable.comp
        (hsm_yp.measurable.prodMk
          (((continuous_regFracKernel m hlam0).comp
            ((continuous_fst.sub continuous_snd).comp continuous_snd)).measurable)))
    exact (ENNReal.measurable_ofReal.comp hη_meas).mul hm_q.lintegral_prod_right'
  have hmono_t : Monotone (fun (m : ℕ) (t : ℝ) ↦
      ENNReal.ofReal (η t) * ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
        ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          regFracKernel m lam (p.1 - p.2))) := fun _ _ hm t ↦
    mul_le_mul_right (lintegral_mono fun p ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (regFracKernel_mono hm lam _)
        (hyp_nn t p))) _
  rw [lintegral_iSup hm_t hmono_t]
  exact iSup_le hstep_m

/-- Space-time integrability and uniform $2 E_0$ bound on the limit nonlocal alignment dissipation
inherited from viscous solutions via `nonlocal_dissipation_lsc`. -/
theorem nonlocal_dissipation_limit_integrable {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ}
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
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀) :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume ∧
    (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀ := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  let F_lim : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ :=
    uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)
  have hF_nn : ∀ q, 0 ≤ F_lim q := fun q ↦
    mul_nonneg (integral_nonneg fun w ↦
      mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
      (periodicFracKernel_nonneg lam _)
  have hcont_w : Continuous (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) :=
    (((continuous_stateDensity d).comp continuous_fst).mul
      ((continuous_stateDensity d).comp continuous_snd)).mul
      ((((continuous_stateVel d).comp continuous_fst).sub
        ((continuous_stateVel d).comp continuous_snd)).norm.pow 2)
  have hF_sm : StronglyMeasurable F_lim := by
    have hyp : StronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)) := by
      rw [binaryTensorYoungMeasure_def]
      exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
        hcont_w.stronglyMeasurable
    exact continuous_mul.comp_stronglyMeasurable (hyp.prodMk
      (((measurable_periodicFracKernel lam).comp
        ((measurable_fst.sub measurable_snd).comp measurable_snd)).stronglyMeasurable))
  have hlsc := nonlocal_dissipation_lsc hT hlam0 hlam1 hγ hE₀ hlim
    (η := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (B := 1) (fun _ ↦ le_rfl)
  simp only [ENNReal.ofReal_one, one_mul] at hlsc
  have hrhs_le : liminf (fun k ↦ ∫⁻ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      ENNReal.ofReal (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P)
      atTop ≤ ENNReal.ofReal (2 * E₀) := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨k, hk⟩ := hb.exists
    have hfk_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
      have h := hnl_int k; rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at h
    have hfk_nn : ∀ᵐ q ∂μ_P, 0 ≤ ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hq
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hq) q.2.1)
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hq) q.2.2)) (sq_nonneg _))
        (periodicFracKernel_nonneg lam _)
    rw [← ofReal_integral_eq_lintegral_ofReal hfk_int hfk_nn] at hk
    have hbd_k : ∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P ≤
        2 * E₀ := by
      have h := hnl_bd k; rw [volume_restrict_Ioo_prod_univ] at h; linarith
    exact hk.trans (ENNReal.ofReal_le_ofReal hbd_k)
  have hlint_le : ∫⁻ q, ‖F_lim q‖ₑ ∂μ_P ≤ ENNReal.ofReal (2 * E₀) := by
    rw [lintegral_prod _ hF_sm.aestronglyMeasurable.eNorm]
    have hl : (∫⁻ t, ∫⁻ p, ‖F_lim (t, p)‖ₑ ∂volume ∂μ_T) =
        ∫⁻ t, ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
          ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) ∂volume ∂μ_T :=
      lintegral_congr fun t ↦ lintegral_congr fun p ↦ Real.eNorm_eq_ofReal (hF_nn (t, p))
    rw [hl]
    exact hlsc.trans hrhs_le
  have hF_int_P : Integrable F_lim μ_P := ⟨hF_sm.aestronglyMeasurable,
    hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hF_intOn : IntegrableOn F_lim (Ioo 0 T ×ˢ univ) volume := by
    rwa [IntegrableOn, volume_restrict_Ioo_prod_univ]
  refine ⟨hF_intOn, ?_⟩
  have h_le2 : ∫ q, F_lim q ∂μ_P ≤ 2 * E₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * E₀),
      ofReal_integral_eq_lintegral_ofReal hF_int_P (Eventually.of_forall hF_nn)]
    simpa only [Real.eNorm_eq_ofReal (hF_nn _)] using hlint_le
  rw [volume_restrict_Ioo_prod_univ]
  exact (mul_le_mul_of_nonneg_left h_le2 (by positivity)).trans_eq (by ring)

/-- Real Bochner-integral lower semicontinuity for the weighted nonlocal dissipation when the
viscous weighted integrals converge to $L$. -/
theorem nonlocal_dissipation_integral_le_of_tendsto {d : ℕ} [NeZero d] {T lam γ E₀ B L : ℝ}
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
    {η : ℝ → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ t, 0 ≤ η t) (hη_le : ∀ t, η t ≤ B)
    (htend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, η t * ((1 / 2 : ℝ) *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ‖u k t p.1 - u k t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2))) atTop (𝓝 L)) :
    ∫ t in Ioo 0 T, η t * ((1 / 2 : ℝ) *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) ≤ L := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have hL_nn : 0 ≤ L := ge_of_tendsto' htend fun k ↦
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      mul_nonneg (hη_nn t) (mul_nonneg (by positivity) (integral_nonneg fun p ↦
        mul_nonneg (mul_nonneg (mul_nonneg
          (hlim.ρ_nonneg k t (Ioo_subset_Icc_self ht) p.1)
          (hlim.ρ_nonneg k t (Ioo_subset_Icc_self ht) p.2)) (sq_nonneg _))
          (periodicFracKernel_nonneg lam _))))
  obtain ⟨hF_lim_on, _⟩ := nonlocal_dissipation_limit_integrable hT hlam0 hlam1 hγ hE₀ hlim
    hnl_int hnl_bd
  have hF_lim_P : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) μ_P := by
    rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hF_lim_on
  have hηF_lim_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2))) μ_P :=
    hF_lim_P.bdd_mul (c := B) (hη_meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_of_nonneg (hη_nn q.1)]; exact hη_le q.1)
  have hlsc := nonlocal_dissipation_lsc hT hlam0 hlam1 hγ hE₀ hlim hη_meas hη_nn hη_le
  have hlhs_eq : ∫⁻ t, ENNReal.ofReal (η t) *
        (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
          ENNReal.ofReal (youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2))) ∂μ_T =
      ENNReal.ofReal (2 * ∫ t in Ioo 0 T, η t * ((1 / 2 : ℝ) *
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2))) := by
    have hnn_p : ∀ t (p : PeriodicTorus d × PeriodicTorus d),
        0 ≤ youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2) := fun _ _ ↦
      mul_nonneg (integral_nonneg fun w ↦
        mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
        (periodicFracKernel_nonneg lam _)
    have hprod_eq : ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P =
        2 * ∫ t in Ioo 0 T, η t * ((1 / 2 : ℝ) *
          ∫ p : PeriodicTorus d × PeriodicTorus d,
            youngPairing (binaryTensorYoungMeasure ν (t, p))
              (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2)) := by
      rw [integral_prod _ hηF_lim_P, ← integral_const_mul 2]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [integral_const_mul]; ring
    rw [← hprod_eq, ofReal_integral_eq_lintegral_ofReal hηF_lim_P
      (Eventually.of_forall fun q ↦ mul_nonneg (hη_nn q.1) (hnn_p q.1 q.2)),
      lintegral_prod _ hηF_lim_P.aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ((integrable_prod_iff hF_lim_P.aestronglyMeasurable).mp
      hF_lim_P |>.1.mono fun t ht_int ↦ ?_)
    dsimp only [uncurry] at ht_int ⊢
    simp_rw [ENNReal.ofReal_mul (hη_nn t)]
    rw [lintegral_const_mul'' _ ht_int.aemeasurable.ennreal_ofReal]
  have hrhs_tend : Tendsto (fun k ↦ ∫⁻ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      ENNReal.ofReal (η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2))) ∂μ_P)
      atTop (𝓝 (ENNReal.ofReal (2 * L))) := by
    have heq_k : ∀ k, ∫⁻ q : ℝ × PeriodicTorus d × PeriodicTorus d,
        ENNReal.ofReal (η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2))) ∂μ_P =
        ENNReal.ofReal (2 * ∫ t in Ioo 0 T, η t * ((1 / 2 : ℝ) *
          ∫ p : PeriodicTorus d × PeriodicTorus d,
            ρ k t p.1 * ρ k t p.2 * ‖u k t p.1 - u k t p.2‖ ^ 2 *
              periodicFracKernel lam (p.1 - p.2))) := fun k ↦ by
      have hfk_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
            periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
        have h := hnl_int k; rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at h
      have hηfk_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
            periodicFracKernel lam (q.2.1 - q.2.2))) μ_P :=
        hfk_P.bdd_mul (c := B) (hη_meas.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by rw [Real.norm_of_nonneg (hη_nn q.1)]; exact hη_le q.1)
      have hnn_k : ∀ᵐ q ∂μ_P, 0 ≤ η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
          ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ioo)] with q hq
        exact mul_nonneg (hη_nn q.1) (mul_nonneg (mul_nonneg (mul_nonneg
          (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hq) q.2.1)
          (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hq) q.2.2)) (sq_nonneg _))
          (periodicFracKernel_nonneg lam _))
      rw [← ofReal_integral_eq_lintegral_ofReal hηfk_P hnn_k]
      congr 1
      rw [integral_prod _ hηfk_P, ← integral_const_mul 2]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [integral_const_mul]; ring
    simp_rw [heq_k]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul htend)
  rw [hlhs_eq, hrhs_tend.liminf_eq] at hlsc
  have h2le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hL_nn)).mp hlsc
  linarith

end Papers.arxiv_2412_09590
