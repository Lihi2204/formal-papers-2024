module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.ItoSDEMomentBounds
public import Papers.arxiv_2410_11022.ItoSDEPerturbation
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.ReturnCollapse
public import Papers.arxiv_2410_11022.ReturnMoments
public import Papers.arxiv_2410_11022.Setting

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Quantitative Wasserstein Decay Rates and Prokhorov Tightness

This module formalizes quantitative continuous-time decay rates and `q = 1 / 2` Prokhorov
tightness for Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in
Continuous-Time Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard Lean
axioms:

1. **Theorem 3.7 (`thm:wassersteinactiongapdecay`)**: quantitative `O(h^{1/2})` Wasserstein decay
   `returnDecayConst` for state-Lipschitz running and terminal rewards (`wassersteinDist` and
   `wpActionGap`).
2. **Theorem 4.6 (`thm:rescaleddsuppreserve2`)**: unconditional `O(h^{1/2 - q})` rate on
   `rescaledSuperiorityDist` and vanishing `W_p` action gap for `q < 1/2`.
3. **Remark B.6 (`proofs.tex:327-333`)**: uniform `L^2` bound for `q = 1/2` rescaled superiority
   laws, Prokhorov tightness `IsTightMeasureSet`, and subsequential weak convergence in
   `ProbabilityMeasure ℝ` as `h ↓ 0`.

## Main declarations

* `Papers.«arxiv-2410.11022».returnDecayConst`,
  `Papers.«arxiv-2410.11022».wassersteinDist_actionReturnDist_le_mul_sqrt`,
  `Papers.«arxiv-2410.11022».wpActionGap_actionReturnDist_le_mul_sqrt`.
* `Papers.«arxiv-2410.11022».wassersteinDist_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow`,
  `Papers.«arxiv-2410.11022».wpActionGap_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow`,
  `Papers.«arxiv-2410.11022».tendsto_wpActionGap_rescaledSuperiorityDist_zero_of_lt_half`.
* `Papers.«arxiv-2410.11022».integral_sq_rescaledSuperiorityDist_half_le`,
  `Papers.«arxiv-2410.11022».isTightMeasureSet_rescaledSuperiorityDist_half`,
  `Papers.«arxiv-2410.11022».exists_subseq_tendsto_rescaledSuperiorityDist_half`.

## Source correspondence

* `sections/distributional-action-gap.tex`: Theorem 3.7
  (`\label{thm:wassersteinactiongapdecay}`).
* `sections/distributional-superiority.tex`: Theorem 4.6
  (`\label{thm:rescaleddsuppreserve2}`).
* `sections/appendix/proofs.tex`: Appendix B.2–B.3 (Theorem 3.7
  lines 180–210, Remark B.6 lines 327–333, and Theorem 4.6 lines 360–367).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

private lemma continuous_of_lipschitz {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y₁ y₂, |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz
  calc |f z - f y| ≤ C * ‖z - y‖ := hf z y
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hz.le hC
    _ < ε := by
        have : C < C + 1 := lt_add_one C
        nlinarith [div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0)]

private lemma integrable_abs_sub_rpow_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω - g ω| ^ p) P := by
  have hsub : MemLp (fun ω ↦ f ω - g ω) (ENNReal.ofReal p) P := hf.sub hg
  refine ⟨((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
    (continuous_abs.comp_aestronglyMeasurable hsub.aestronglyMeasurable)), ?_⟩
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hsub.aestronglyMeasurable).mp
    hsub.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hlt
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hlt
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs]

private lemma integrable_norm_rpow_of_memLp {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin n)} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
  refine ⟨((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
    hf.aestronglyMeasurable.norm), ?_⟩
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable).mp
    hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hlt
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hlt
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ← Real.eNorm_eq_ofReal (norm_nonneg _),
    eNorm_norm]

private lemma rpow_sub_one_mul_self_eq {a p : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) :
    a ^ (p - 1) * a = a ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [mul_zero, Real.zero_rpow hp0.ne']
  · rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]

/-! ### 1. Theorem 3.7 (`thm:wassersteinactiongapdecay`): Quantitative `O(h^{1/2})` Rate -/

section Theorem37

/-- Quantitative `h^{1/2}` Wasserstein return-decay constant `C_{(3.7)}` for Theorem 3.7. -/
def returnDecayConst (n : ℕ) (p C₁ C₂ normX T t C_r C_f γ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (p - 1) * (discountMass T t γ ^ p * C_r ^ p + (γ ^ (T - t)) ^ p * C_f ^ p) *
    alltimeGronwallConst n p C₁ C₂ normX T t 1) ^ (1 / p)

theorem returnDecayConst_def (n : ℕ) (p C₁ C₂ normX T t C_r C_f γ : ℝ) :
    returnDecayConst n p C₁ C₂ normX T t C_r C_f γ =
      ((2 : ℝ) ^ (p - 1) * (discountMass T t γ ^ p * C_r ^ p + (γ ^ (T - t)) ^ p * C_f ^ p) *
        alltimeGronwallConst n p C₁ C₂ normX T t 1) ^ (1 / p) := by
  unfold returnDecayConst
  rfl

theorem returnDecayConst_nonneg {n : ℕ} {p C₁ C₂ normX T t C_r C_f γ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 ≤ normX) (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hγ : 0 < γ) (htT : t ≤ T) :
    0 ≤ returnDecayConst n p C₁ C₂ normX T t C_r C_f γ := by
  rw [returnDecayConst_def]
  have hdm := discountMass_nonneg hγ htT
  have hag := (alltimeGronwallConst_pos (n := n) (p := p) (T := T) (t := t) (H := 1)
    hC₁ hC₂ hx zero_le_one).le
  exact Real.rpow_nonneg (by positivity) _

/-- **Theorem 3.7 (`thm:wassersteinactiongapdecay`, per-action rate)**: for `h ∈ (0, 1]`, `p ≥ 1`,
`t ≤ M.horizon`, and globally state-Lipschitz running/terminal rewards `r, f`,
`W_p(ζ_h^π(t, x, a), η^π(t, x)) ≤ returnDecayConst ... * h^{1/2}`. -/
theorem wassersteinDist_actionReturnDist_le_mul_sqrt
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (htT : t ≤ M.horizon) (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p
        (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod t' ω) t x a)
        (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x) ≤
      returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount * h ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have ⟨_, hγ0, hγ1⟩ := isFiniteHorizonMDP_iff.mp hM
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  have hm_mod : Measurable (trajectoryReturn M X_mod t) :=
    measurable_trajectoryReturn M htT hX_mod hr_meas hf_cont.measurable
  have hm_pi : Measurable (trajectoryReturn M X_pi t) :=
    measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable
  have hmem_mod := memLp_trajectoryReturn_of_lipschitz hB hc M hM htT hCr hCf hC₁ hX_mod
    (hreg.norm_avgDrift_le (hπ.persistentMod h a t))
    (hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hr_meas hr_lip hf_lip hr_int hp
  have hmem_pi := memLp_trajectoryReturn_of_lipschitz hB hc M hM htT hCr hCf hC₁ hX_pi
    (hreg.norm_avgDrift_le hπ) (hreg.norm_avgDiffusion_le hπ) hr_meas hr_lip hf_lip hr_int hp
  have hret_int := integrable_abs_sub_rpow_of_memLp hp0 hmem_mod hmem_pi
  have hm_T := memLp_persistentMod_sub_policy hB hc hreg hπ hX_mod hX_pi htT (p := p)
  have hnorm_T_int := integrable_norm_rpow_of_memLp hp0 hm_T
  have hf_int : Integrable (fun ω ↦
      |M.terminalReward (X_mod M.horizon ω) - M.terminalReward (X_pi M.horizon ω)| ^ p) P := by
    refine (hnorm_T_int.const_mul (C_f ^ p)).mono' ?_ (.of_forall fun ω ↦ ?_)
    · exact ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        ((hf_cont.measurable.comp (hX_mod.measurable_of_ge htT)).sub
          (hf_cont.measurable.comp (hX_pi.measurable_of_ge htT))).norm.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.mul_rpow hCf (norm_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hf_lip _ _) hp0.le
  let ν : Measure ℝ := volume.restrict (Set.Ioc t M.horizon)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let F : ℝ × Ω → ℝ := fun q ↦ M.discount ^ (q.1 - t) *
    |M.reward q.1 (X_mod (max t q.1) q.2) - M.reward q.1 (X_pi (max t q.1) q.2)| ^ p
  have hw_cont : Continuous (fun s : ℝ ↦ M.discount ^ (s - t)) :=
    continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ0.ne'
  have hF_m : Measurable F := by
    have hX₁_m : Measurable (fun q : ℝ × Ω ↦ X_mod (max t q.1) q.2) :=
      hX_mod.measurable_uncurry_max
    have hX₂_m : Measurable (fun q : ℝ × Ω ↦ X_pi (max t q.1) q.2) :=
      hX_pi.measurable_uncurry_max
    have hw_m : Measurable (fun q : ℝ × Ω ↦ M.discount ^ (q.1 - t)) :=
      hw_cont.measurable.comp measurable_fst
    exact hw_m.mul ((continuous_abs.measurable.comp
      ((hr_meas.comp (measurable_fst.prodMk hX₁_m)).sub
        (hr_meas.comp (measurable_fst.prodMk hX₂_m)))).pow_const p)
  let G_p : ℝ := alltimeGronwallConst n p C₁ C₂ ‖x‖ M.horizon t 1 * h ^ (p / 2)
  have hslice_le : ∀ s ∈ Set.Ioc t M.horizon,
      Integrable (fun ω ↦ F (s, ω)) P ∧
      ∫ ω, |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p ∂P ≤ C_r ^ p * G_p := by
    intro s hs
    have hm_s := memLp_persistentMod_sub_policy hB hc hreg hπ hX_mod hX_pi hs.1.le (p := p)
    have hnorm_s := integrable_norm_rpow_of_memLp hp0 hm_s
    have hr_s_m : Measurable (fun ω ↦
        |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p) :=
      (continuous_abs.measurable.comp
        ((hr_meas.comp (measurable_const.prodMk (hX_mod.measurable_of_ge hs.1.le))).sub
          (hr_meas.comp (measurable_const.prodMk
            (hX_pi.measurable_of_ge hs.1.le))))).pow_const p
    have hr_s_int : Integrable (fun ω ↦
        |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p) P := by
      refine (hnorm_s.const_mul (C_r ^ p)).mono' hr_s_m.aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.mul_rpow hCr (norm_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hr_lip s _ _) hp0.le
    have hF_s : (fun ω ↦ F (s, ω)) =
        fun ω ↦ M.discount ^ (s - t) * |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p := by
      ext ω; dsimp only [F]; rw [max_eq_right hs.1.le]
    refine ⟨hF_s ▸ hr_s_int.const_mul _, ?_⟩
    have hgr := integral_norm_persistentMod_sub_policy_rpow_le_Icc hB hc hreg hπ havg hh.1.le hh.2
      hX_mod hX_pi hp ⟨hs.1.le, hs.2⟩
    calc ∫ ω, |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p ∂P
        ≤ ∫ ω, C_r ^ p * ‖X_mod s ω - X_pi s ω‖ ^ p ∂P := by
          refine integral_mono hr_s_int (hnorm_s.const_mul _) fun ω ↦ ?_
          rw [← Real.mul_rpow hCr (norm_nonneg _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hr_lip s _ _) hp0.le
      _ = C_r ^ p * ∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ p ∂P := integral_const_mul _ _
      _ ≤ C_r ^ p * G_p := mul_le_mul_of_nonneg_left hgr (by positivity)
  have hprod_int : Integrable F (ν.prod P) := by
    refine (integrable_prod_iff hF_m.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hslice_le s hs).1
    · have hF_norm_sm : StronglyMeasurable (Function.uncurry fun s ω ↦ ‖F (s, ω)‖) :=
        continuous_norm.comp_stronglyMeasurable hF_m.stronglyMeasurable
      refine Integrable.of_bound hF_norm_sm.integral_prod_right.aestronglyMeasurable
        (C_r ^ p * G_p) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hws : M.discount ^ (s - t) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr hs.1.le)
      have hnn : 0 ≤ ∫ ω, ‖F (s, ω)‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
      have heq_s : ∫ ω, ‖F (s, ω)‖ ∂P = M.discount ^ (s - t) *
          ∫ ω, |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [F]
        rw [max_eq_right hs.1.le, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hγ0.le _) (by positivity))]
      have hGp_nn : 0 ≤ G_p := mul_nonneg (alltimeGronwallConst_pos (n := n) (p := p)
        (T := M.horizon) (t := t) (H := 1) hC₁ hC₂ (norm_nonneg x) zero_le_one).le
        (Real.rpow_nonneg hh.1.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, heq_s]
      exact (mul_le_mul_of_nonneg_left (hslice_le s hs).2 (Real.rpow_nonneg hγ0.le _)).trans
        (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hCr p) hGp_nn) hws)
  have hB4 := integral_rpow_trajectoryReturn_sub_le M hM htT hp hX_mod hX_pi hr_meas
    (fun ω ↦ intervalIntegrable_reward_of_lipschitz hγ0 hγ1 htT hCr hX_mod hr_meas hr_lip hr_int ω)
    (fun ω ↦ intervalIntegrable_reward_of_lipschitz hγ0 hγ1 htT hCr hX_pi hr_meas hr_lip hr_int ω)
    hret_int hf_int hprod_int
  have hw_int : Integrable (fun s : ℝ ↦ M.discount ^ (s - t)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp
      (hw_cont.intervalIntegrable t M.horizon)
  have hdm_eq : ∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) =
      discountMass M.horizon t M.discount := by
    rw [discountMass_def, intervalIntegral.integral_of_le htT]
  have hrew_bd : ∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) *
      ∫ ω, |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p ∂P ≤
      discountMass M.horizon t M.discount * (C_r ^ p * G_p) := by
    have hcongr_lhs : ∫ s in Set.Ioc t M.horizon, M.discount ^ (s - t) *
          ∫ ω, |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p ∂P =
        ∫ s, (∫ ω, F (s, ω) ∂P) ∂ν := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [F]; rw [max_eq_right hs.1.le]
    rw [hcongr_lhs, ← hdm_eq, ← integral_mul_const]
    refine integral_mono_ae hprod_int.integral_prod_left (hw_int.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq_s : (∫ ω, F (s, ω) ∂P) = M.discount ^ (s - t) *
        ∫ ω, |M.reward s (X_mod s ω) - M.reward s (X_pi s ω)| ^ p ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [F]; rw [max_eq_right hs.1.le]
    rw [heq_s]
    exact mul_le_mul_of_nonneg_left (hslice_le s hs).2 (Real.rpow_nonneg hγ0.le _)
  have hterm_bd : ∫ ω, |M.terminalReward (X_mod M.horizon ω) -
      M.terminalReward (X_pi M.horizon ω)| ^ p ∂P ≤ C_f ^ p * G_p := by
    have hgr := integral_norm_persistentMod_sub_policy_rpow_le_Icc hB hc hreg hπ havg hh.1.le hh.2
      hX_mod hX_pi hp ⟨htT, le_rfl⟩
    calc ∫ ω, |M.terminalReward (X_mod M.horizon ω) -
          M.terminalReward (X_pi M.horizon ω)| ^ p ∂P
        ≤ ∫ ω, C_f ^ p * ‖X_mod M.horizon ω - X_pi M.horizon ω‖ ^ p ∂P := by
          refine integral_mono hf_int (hnorm_T_int.const_mul _) fun ω ↦ ?_
          rw [← Real.mul_rpow hCf (norm_nonneg _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hf_lip _ _) hp0.le
      _ = C_f ^ p * ∫ ω, ‖X_mod M.horizon ω - X_pi M.horizon ω‖ ^ p ∂P := integral_const_mul _ _
      _ ≤ C_f ^ p * G_p := mul_le_mul_of_nonneg_left hgr (by positivity)
  have hW_rpow : wassersteinDist p
        (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod t' ω) t x a)
        (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x) ^ p ≤
      ((2 : ℝ) ^ (p - 1) * (discountMass M.horizon t M.discount ^ p * C_r ^ p +
          (M.discount ^ (M.horizon - t)) ^ p * C_f ^ p) *
        alltimeGronwallConst n p C₁ C₂ ‖x‖ M.horizon t 1) * h ^ (p / 2) := by
    have hW_int := wassersteinDist_rpow_le_integral_of_map hp0 hm_mod.aemeasurable
      hm_pi.aemeasurable
      (actionReturnDist_def P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod t' ω) t x a).symm
      (returnDist_def P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x).symm hret_int
    have h1 := mul_le_mul_of_nonneg_left hrew_bd
      (mul_nonneg (Real.rpow_nonneg zero_le_two (p - 1))
        (Real.rpow_nonneg (discountMass_nonneg hγ0 htT) (p - 1)))
    have h2 := mul_le_mul_of_nonneg_left hterm_bd (by positivity :
      0 ≤ (2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p)
    have hdm_pow : discountMass M.horizon t M.discount ^ (p - 1) *
        discountMass M.horizon t M.discount = discountMass M.horizon t M.discount ^ p :=
      rpow_sub_one_mul_self_eq (discountMass_nonneg hγ0 htT) hp
    calc wassersteinDist p _ _ ^ p
        ≤ ∫ ω, |trajectoryReturn M X_mod t ω - trajectoryReturn M X_pi t ω| ^ p ∂P := hW_int
      _ ≤ _ := hB4
      _ ≤ (2 : ℝ) ^ (p - 1) * discountMass M.horizon t M.discount ^ (p - 1) *
            (discountMass M.horizon t M.discount * (C_r ^ p * G_p)) +
          (2 : ℝ) ^ (p - 1) * (M.discount ^ (M.horizon - t)) ^ p * (C_f ^ p * G_p) :=
          add_le_add h1 h2
      _ = ((2 : ℝ) ^ (p - 1) * ((discountMass M.horizon t M.discount ^ (p - 1) *
            discountMass M.horizon t M.discount) * C_r ^ p +
            (M.discount ^ (M.horizon - t)) ^ p * C_f ^ p)) * G_p := by ring
      _ = ((2 : ℝ) ^ (p - 1) * (discountMass M.horizon t M.discount ^ p * C_r ^ p +
            (M.discount ^ (M.horizon - t)) ^ p * C_f ^ p) *
            alltimeGronwallConst n p C₁ C₂ ‖x‖ M.horizon t 1) * h ^ (p / 2) := by
          rw [hdm_pow]; dsimp only [G_p]; ring
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (p - 1) * (discountMass M.horizon t M.discount ^ p * C_r ^ p +
      (M.discount ^ (M.horizon - t)) ^ p * C_f ^ p) *
      alltimeGronwallConst n p C₁ C₂ ‖x‖ M.horizon t 1 := by
    have hdm_nn := discountMass_nonneg hγ0 htT
    have hag_nn := (alltimeGronwallConst_pos (n := n) (p := p) (T := M.horizon) (t := t) (H := 1)
      hC₁ hC₂ (norm_nonneg x) zero_le_one).le
    positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) p) hW_rpow
    (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (wassersteinDist_nonneg _ _ _), mul_one_div_cancel hp0.ne',
    Real.rpow_one, Real.mul_rpow hbase_nn (Real.rpow_nonneg hh.1.le _),
    ← Real.rpow_mul hh.1.le] at hpow
  simpa only [returnDecayConst_def, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne']] using hpow

/-- **Theorem 3.7 (`thm:wassersteinactiongapdecay`, action-gap rate)**:
`wpActionGap p ζ_h^π t x ≤ 2 * returnDecayConst ... * h^{1/2}` for `h ∈ (0, 1]` and `p ≥ 1`. -/
theorem wpActionGap_actionReturnDist_le_mul_sqrt
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (htT : t ≤ M.horizon) (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (X_mod : A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ a, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod a))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    wpActionGap p (fun t' x' a ↦
        actionReturnDist P (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a') s ω) t' x' a) t x ≤
      2 * returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount * h ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have hγ0 : 0 < M.discount := (isFiniteHorizonMDP_iff.mp hM).2.1
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  have hC_nn := returnDecayConst_nonneg (n := n) (p := p) (normX := ‖x‖) hC₁ hC₂ (norm_nonneg x)
    hCr hCf hγ0 htT
  rw [wpActionGap_def, distActionGap_def]
  split_ifs with hA
  · obtain ⟨q, hq⟩ := hA
    refine (Finset.inf'_le _ hq).trans ?_
    have : ∀ a, IsProbabilityMeasure (actionReturnDist P
        (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a') s ω) t x a) := fun a ↦
      isProbabilityMeasure_actionReturnDist P
        (measurable_trajectoryReturn M htT (hX_mod a) hr_meas hf_cont.measurable).aemeasurable
    have : IsProbabilityMeasure (returnDist P
        (fun s _x' ω ↦ trajectoryReturn M X_pi s ω) t x) :=
      isProbabilityMeasure_returnDist P
        (measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable).aemeasurable
    have hmom_mod : ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p)
        (actionReturnDist P (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a') s ω) t x a) :=
      fun a ↦ by
        simpa only [actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
          hB hc M hM htT hCr hCf hC₁ (hX_mod a) (hreg.norm_avgDrift_le (hπ.persistentMod h a t))
          (hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hr_meas hr_lip hf_lip hr_int hp
    have hmom_pi : TauCeti.HasFiniteMoment (ENNReal.ofReal p)
        (returnDist P (fun s _x' ω ↦ trajectoryReturn M X_pi s ω) t x) := by
      simpa only [returnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
        hB hc M hM htT hCr hCf hC₁ hX_pi (hreg.norm_avgDrift_le hπ)
        (hreg.norm_avgDiffusion_le hπ) hr_meas hr_lip hf_lip hr_int hp
    have htri := wassersteinDist_triangle hp (hmom_mod q.1) hmom_pi (hmom_mod q.2)
    rw [wassersteinDist_comm p (returnDist P _ t x) _] at htri
    have h1 := wassersteinDist_actionReturnDist_le_mul_sqrt hB hc M hM hreg hπ havg htT hh q.1
      (hX_mod q.1) hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int hp
    have h2 := wassersteinDist_actionReturnDist_le_mul_sqrt hB hc M hM hreg hπ havg htT hh q.2
      (hX_mod q.2) hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int hp
    simp only [actionReturnDist_def, returnDist_def] at h1 h2 htri ⊢
    linarith
  · exact mul_nonneg (mul_nonneg zero_le_two hC_nn) (Real.rpow_nonneg hh.1.le _)

end Theorem37

/-! ### 2. Theorem 4.6 (`thm:rescaleddsuppreserve2`): Unconditional `O(h^{1/2 - q})` Rate -/

section Theorem46

/-- **Theorem 4.6 (`thm:rescaleddsuppreserve2`, pairwise `W_p` bound)**: unconditionally (without
dispersive monotonicity), for `h ∈ (0, 1]`, `q : ℝ`, and `p ≥ 1`,
`W_p(ψ_{h, q}(ζ_h(a₁), η), ψ_{h, q}(ζ_h(a₂), η)) ≤ 2 * returnDecayConst ... * h^{1/2 - q}`. -/
theorem wassersteinDist_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (htT : t ≤ M.horizon) (hh : h ∈ Set.Ioc (0 : ℝ) 1) (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (a₁ a₂ : A)
    {X_mod₁ X_mod₂ X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod₁ : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a₁ t)) (avgDiffusion σ (persistentMod π h a₁ t)) X_mod₁)
    (hX_mod₂ : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a₂ t)) (avgDiffusion σ (persistentMod π h a₂ t)) X_mod₂)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p
        (rescaledSuperiorityDist h q
          (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod₁ t' ω) t x a₁)
          (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x))
        (rescaledSuperiorityDist h q
          (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod₂ t' ω) t x a₂)
          (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x)) ≤
      2 * returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount * h ^ (1 / 2 - q) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  let ζ₁ := actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod₁ t' ω) t x a₁
  let ζ₂ := actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod₂ t' ω) t x a₂
  let η := returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x
  have : IsProbabilityMeasure ζ₁ := isProbabilityMeasure_actionReturnDist P
    (measurable_trajectoryReturn M htT hX_mod₁ hr_meas hf_cont.measurable).aemeasurable
  have : IsProbabilityMeasure ζ₂ := isProbabilityMeasure_actionReturnDist P
    (measurable_trajectoryReturn M htT hX_mod₂ hr_meas hf_cont.measurable).aemeasurable
  have : IsProbabilityMeasure η := isProbabilityMeasure_returnDist P
    (measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable).aemeasurable
  have hmom₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ζ₁ := by
    simpa only [ζ₁, actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
      hB hc M hM htT hCr hCf hC₁ hX_mod₁ (hreg.norm_avgDrift_le (hπ.persistentMod h a₁ t))
      (hreg.norm_avgDiffusion_le (hπ.persistentMod h a₁ t)) hr_meas hr_lip hf_lip hr_int hp
  have hmom₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ζ₂ := by
    simpa only [ζ₂, actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
      hB hc M hM htT hCr hCf hC₁ hX_mod₂ (hreg.norm_avgDrift_le (hπ.persistentMod h a₂ t))
      (hreg.norm_avgDiffusion_le (hπ.persistentMod h a₂ t)) hr_meas hr_lip hf_lip hr_int hp
  have hmomη : TauCeti.HasFiniteMoment (ENNReal.ofReal p) η := by
    simpa only [η, returnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
      hB hc M hM htT hCr hCf hC₁ hX_pi (hreg.norm_avgDrift_le hπ)
      (hreg.norm_avgDiffusion_le hπ) hr_meas hr_lip hf_lip hr_int hp
  have hadd := wassersteinDist_rescaledSuperiorityDist_le_add hp hh.1 q hmom₁ hmom₂ hmomη
  have h1 := wassersteinDist_actionReturnDist_le_mul_sqrt hB hc M hM hreg hπ havg htT hh a₁
    hX_mod₁ hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int hp
  have h2 := wassersteinDist_actionReturnDist_le_mul_sqrt hB hc M hM hreg hπ havg htT hh a₂
    hX_mod₂ hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int hp
  have hrpow : h ^ (-q) * h ^ (1 / 2 : ℝ) = h ^ (1 / 2 - q) := by
    rw [← Real.rpow_add hh.1]; ring_nf
  calc wassersteinDist p (rescaledSuperiorityDist h q ζ₁ η) (rescaledSuperiorityDist h q ζ₂ η)
      ≤ h ^ (-q) * (wassersteinDist p ζ₁ η + wassersteinDist p ζ₂ η) := hadd
    _ ≤ h ^ (-q) * (returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount *
          h ^ (1 / 2 : ℝ) +
          returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount *
          h ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg hh.1.le _)
    _ = 2 * returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount *
          (h ^ (-q) * h ^ (1 / 2 : ℝ)) := by ring
    _ = 2 * returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount * h ^ (1 / 2 - q) := by
        rw [hrpow]

/-- **Theorem 4.6 (`thm:rescaleddsuppreserve2`, action-gap bound)**: unconditionally,
`wpActionGap p (rescaledSuperiorityDist h q (ζ_h) η) t x ≤ 2 * returnDecayConst ... * h^{1/2-q}`
for all `h ∈ (0, 1]`, `q : ℝ`, and `p ≥ 1`. -/
theorem wpActionGap_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (htT : t ≤ M.horizon) (hh : h ∈ Set.Ioc (0 : ℝ) 1) (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)}
    (X_mod : A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ a, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod a))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (actionReturnDist P (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a') s ω) t' x' a)
        (returnDist P (fun s _x' ω ↦ trajectoryReturn M X_pi s ω) t' x')) t x ≤
      2 * returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount * h ^ (1 / 2 - q) := by
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have hγ0 : 0 < M.discount := (isFiniteHorizonMDP_iff.mp hM).2.1
  have hC_nn := returnDecayConst_nonneg (n := n) (p := p) (normX := ‖x‖) hC₁ hC₂ (norm_nonneg x)
    hCr hCf hγ0 htT
  rw [wpActionGap_def, distActionGap_def]
  split_ifs with hA
  · obtain ⟨r, hr⟩ := hA
    refine (Finset.inf'_le _ hr).trans ?_
    simpa only [actionReturnDist_def, returnDist_def] using
      wassersteinDist_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow hB hc M hM hreg hπ
        havg htT hh q r.1 r.2 (hX_mod r.1) (hX_mod r.2) hX_pi hr_meas hCr hCf hr_lip hf_lip
        hr_int hp
  · exact mul_nonneg (mul_nonneg zero_le_two hC_nn) (Real.rpow_nonneg hh.1.le _)

/-- **Theorem 4.6 (`thm:rescaleddsuppreserve2`, limit at `q < 1/2`)**: for `q < 1/2` and `p ≥ 1`,
`wpActionGap p (rescaledSuperiorityDist h q ...) t x → 0` as `h ↓ 0`. -/
theorem tendsto_wpActionGap_rescaledSuperiorityDist_zero_of_lt_half
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t q : ℝ} (htT : t ≤ M.horizon) (hq : q < 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)}
    (X_mod : A → ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ a, ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod a h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h : ℝ ↦ wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (actionReturnDist P (fun s _x'' a' ω ↦ trajectoryReturn M (X_mod a' h) s ω) t' x' a)
        (returnDist P (fun s _x' ω ↦ trajectoryReturn M X_pi s ω) t' x')) t x)
      (𝓝[>] 0) (𝓝 0) := by
  let C := 2 * returnDecayConst n p C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount
  have ht0 : Tendsto (fun h : ℝ ↦ h ^ (1 / 2 - q)) (𝓝[>] 0) (𝓝 0) := by
    have hpos : 0 < 1 / 2 - q := sub_pos.mpr hq
    have h0 : (0 : ℝ) ^ (1 / 2 - q) = 0 := Real.zero_rpow hpos.ne'
    have ht := (Real.continuousAt_rpow_const 0 (1 / 2 - q)
      (Or.inr hpos.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at ht
  have htC : Tendsto (fun h : ℝ ↦ C * h ^ (1 / 2 - q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ht0.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htC
    (.of_forall fun _ ↦ wpActionGap_nonneg _ _ _ _) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  exact wpActionGap_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow hB hc M hM hreg hπ havg
    htT hh q (fun a ↦ X_mod a h) (fun a ↦ hX_mod a h hh) hX_pi hr_meas hCr hCf hr_lip hf_lip
    hr_int hp

end Theorem46

/-! ### 3. Remark B.6: Uniform `L^2` Bound, Prokhorov Tightness, and Subsequential Weak Limits -/

section RemarkB6

private lemma lintegral_enorm_sq_rescaledSuperiorityDist (h q : ℝ) (ζ η : Measure ℝ) :
    ∫⁻ z : ℝ, ‖z‖ₑ ^ (2 : ℝ) ∂(rescaledSuperiorityDist h q ζ η) =
      TauCeti.wassersteinEDist (ENNReal.ofReal 2)
        (rescaledSuperiorityDist h q ζ η) (Measure.dirac 0) ^ (2 : ℝ) := by
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
  have hne0 : ENNReal.ofReal (2 : ℝ) ≠ 0 := by norm_num
  have hsm : AEStronglyMeasurable (fun z : ℝ ↦ edist z 0)
      (rescaledSuperiorityDist h q ζ η) :=
    (measurable_id.edist measurable_const).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top hsm,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  rw [eDist_eq_eNorm_sub, sub_zero, eNorm_eNorm]

private lemma integrable_sq_and_integral_sq_rescaledSuperiorityDist {h : ℝ} (hh : 0 < h)
    (q : ℝ) {ζ η : Measure ℝ} [IsProbabilityMeasure ζ] [IsProbabilityMeasure η]
    (hζ : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ζ)
    (hη : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) η) :
    Integrable (fun z : ℝ ↦ z ^ 2) (rescaledSuperiorityDist h q ζ η) ∧
      ∫ z : ℝ, z ^ 2 ∂(rescaledSuperiorityDist h q ζ η) =
        (h ^ (-q) * wassersteinDist 2 ζ η) ^ 2 := by
  let ψ := rescaledSuperiorityDist h q ζ η
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hne : TauCeti.wassersteinEDist (ENNReal.ofReal 2) ψ (Measure.dirac 0) ≠ ⊤ := by
    dsimp only [ψ]
    rw [wassersteinEDist_rescaledSuperiorityDist_dirac_zero h12 hh q ζ η]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_ne_top_of_hasFiniteMoment hζ hη)
  have hlin_lt : ∫⁻ z : ℝ, ‖z ^ 2‖ₑ ∂ψ < ⊤ := by
    have heq : (fun z : ℝ ↦ ‖z ^ 2‖ₑ) = fun z : ℝ ↦ ‖z‖ₑ ^ (2 : ℝ) := by
      ext z
      rw [Real.eNorm_eq_ofReal (sq_nonneg z), ← sq_abs z, ← Real.rpow_two |z|,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) (by norm_num), Real.eNorm_eq_ofReal_abs]
    rw [heq, lintegral_enorm_sq_rescaledSuperiorityDist]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne
  have hint : Integrable (fun z : ℝ ↦ z ^ 2) ψ :=
    ⟨(continuous_pow 2).measurable.aestronglyMeasurable, hlin_lt⟩
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ z : ℝ, z ^ 2 ∂ψ) =
      ENNReal.ofReal ((h ^ (-q) * wassersteinDist 2 ζ η) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ sq_nonneg z)]
    have hcongr : ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂ψ =
        ∫⁻ z : ℝ, ‖z‖ₑ ^ (2 : ℝ) ∂ψ := lintegral_congr fun z ↦ by
      rw [← sq_abs z, ← Real.rpow_two |z|,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) (by norm_num), Real.eNorm_eq_ofReal_abs]
    rw [hcongr, lintegral_enorm_sq_rescaledSuperiorityDist,
      wassersteinEDist_rescaledSuperiorityDist_dirac_zero h12 hh q ζ η,
      wassersteinDist_def]
    have hw_ne := wassersteinEDist_ne_top_of_hasFiniteMoment hζ hη
    rw [← ENNReal.ofReal_toReal hw_ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hh.le _)
        ENNReal.toReal_nonneg) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp hof

/-- **Remark B.6 (`proofs.tex:327-333`, uniform second-moment bound)**: at `q = 1/2`, the second
moment of `rescaledSuperiorityDist h (1 / 2) ζ_h η` is uniformly bounded in `h ∈ (0, 1]` by
`returnDecayConst n 2 ... ^ 2`. -/
theorem integral_sq_rescaledSuperiorityDist_half_le
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (htT : t ≤ M.horizon) (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon) :
    ∫ z : ℝ, z ^ 2 ∂(rescaledSuperiorityDist h (1 / 2)
        (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod t' ω) t x a)
        (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x)) ≤
      returnDecayConst n 2 C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  let ζ := actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M X_mod t' ω) t x a
  let η := returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x
  have : IsProbabilityMeasure ζ := isProbabilityMeasure_actionReturnDist P
    (measurable_trajectoryReturn M htT hX_mod hr_meas hf_cont.measurable).aemeasurable
  have : IsProbabilityMeasure η := isProbabilityMeasure_returnDist P
    (measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable).aemeasurable
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hmom_ζ : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ζ := by
    simpa only [ζ, actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
      hB hc M hM htT hCr hCf hC₁ hX_mod (hreg.norm_avgDrift_le (hπ.persistentMod h a t))
      (hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hr_meas hr_lip hf_lip hr_int h12
  have hmom_η : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) η := by
    simpa only [η, returnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
      hB hc M hM htT hCr hCf hC₁ hX_pi (hreg.norm_avgDrift_le hπ)
      (hreg.norm_avgDiffusion_le hπ) hr_meas hr_lip hf_lip hr_int h12
  have heq := (integrable_sq_and_integral_sq_rescaledSuperiorityDist hh.1 (1 / 2) hmom_ζ hmom_η).2
  have hW := wassersteinDist_actionReturnDist_le_mul_sqrt hB hc M hM hreg hπ havg htT hh a
    hX_mod hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int h12
  have hcancel : h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hh.1, neg_add_cancel, Real.rpow_zero]
  have hle : h ^ (-(1 / 2 : ℝ)) * wassersteinDist 2 ζ η ≤
      returnDecayConst n 2 C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount := by
    calc h ^ (-(1 / 2 : ℝ)) * wassersteinDist 2 ζ η
        ≤ h ^ (-(1 / 2 : ℝ)) * (returnDecayConst n 2 C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount *
            h ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hh.1.le _)
      _ = returnDecayConst n 2 C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount *
            (h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ)) := by ring
      _ = returnDecayConst n 2 C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount := by
          rw [hcancel, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hh.1.le _) (wassersteinDist_nonneg _ _ _))
    hle 2

private lemma isTightMeasureSet_of_uniform_sq_bound (S : Set (Measure ℝ)) {B : ℝ}
    (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (hsq : ∀ μ ∈ S, Integrable (fun z : ℝ ↦ z ^ 2) μ ∧ ∫ z : ℝ, z ^ 2 ∂μ ≤ B) :
    IsTightMeasureSet S := by
  rw [MeasureTheory.isTightMeasureSet_iff_tendsto_measure_norm_gt]
  have ht_real : Tendsto (fun r : ℝ ↦ B / r ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero : 2 ≠ 0)).comp tendsto_id)
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul B
  have ht_enn : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (B / r ^ 2)) atTop (𝓝 0) := by
    change Tendsto ((ENNReal.ofReal) ∘ fun r : ℝ ↦ B / r ^ 2) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_enn
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  refine iSup₂_le fun μ hμ ↦ ?_
  have : IsProbabilityMeasure μ := hprob μ hμ
  obtain ⟨hint, hbd⟩ := hsq μ hμ
  have hsub : {z : ℝ | r < ‖z‖} ⊆ {z : ℝ | r ^ 2 ≤ z ^ 2} := fun z hz ↦ by
    have hz_abs : r < |z| := by simpa [Real.norm_eq_abs] using hz
    change r ^ 2 ≤ z ^ 2
    rw [← sq_abs z]
    nlinarith [hr, abs_nonneg z, hz_abs]
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint (r ^ 2)
  have hreal : μ.real {z : ℝ | r < ‖z‖} ≤ B / r ^ 2 := by
    refine (le_div_iff₀' (sq_pos_of_pos hr)).mpr ?_
    calc r ^ 2 * μ.real {z : ℝ | r < ‖z‖}
        ≤ r ^ 2 * μ.real {z : ℝ | r ^ 2 ≤ z ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg r)
      _ ≤ ∫ z : ℝ, z ^ 2 ∂μ := hmk
      _ ≤ B := hbd
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {z : ℝ | r < ‖z‖})]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Remark B.6 (`proofs.tex:327-333`, tightness)**: the family
`{rescaledSuperiorityDist h (1 / 2) (ζ_h^π(t, x, a)) (η^π(t, x)) | h ∈ (0, 1]}` is tight. -/
theorem isTightMeasureSet_rescaledSuperiorityDist_half
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t : ℝ} (htT : t ≤ M.horizon)
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon) :
    IsTightMeasureSet {μ : Measure ℝ | ∃ h ∈ Set.Ioc (0 : ℝ) 1,
      μ = rescaledSuperiorityDist h (1 / 2)
        (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M (X_mod h) t' ω) t x a)
        (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x)} := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  let η := returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x
  have : IsProbabilityMeasure η := isProbabilityMeasure_returnDist P
    (measurable_trajectoryReturn M htT hX_pi hr_meas hf_cont.measurable).aemeasurable
  have hmom_η : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) η := by
    simpa only [η, returnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
      hB hc M hM htT hCr hCf hC₁ hX_pi (hreg.norm_avgDrift_le hπ)
      (hreg.norm_avgDiffusion_le hπ) hr_meas hr_lip hf_lip hr_int (by norm_num)
  refine isTightMeasureSet_of_uniform_sq_bound _
    (B := returnDecayConst n 2 C₁ C₂ ‖x‖ M.horizon t C_r C_f M.discount ^ 2) ?_ ?_
  · rintro μ ⟨h, _, rfl⟩
    infer_instance
  · rintro μ ⟨h, hh, rfl⟩
    let ζ := actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M (X_mod h) t' ω) t x a
    have : IsProbabilityMeasure ζ := isProbabilityMeasure_actionReturnDist P
      (measurable_trajectoryReturn M htT (hX_mod h hh) hr_meas hf_cont.measurable).aemeasurable
    have hmom_ζ : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ζ := by
      simpa only [ζ, actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
        hB hc M hM htT hCr hCf hC₁ (hX_mod h hh)
        (hreg.norm_avgDrift_le (hπ.persistentMod h a t))
        (hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hr_meas hr_lip hf_lip hr_int
        (by norm_num)
    refine ⟨(integrable_sq_and_integral_sq_rescaledSuperiorityDist hh.1 (1 / 2)
        hmom_ζ hmom_η).1, ?_⟩
    exact integral_sq_rescaledSuperiorityDist_half_le hB hc M hM hreg hπ havg htT hh a
      (hX_mod h hh) hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int

/-- **Remark B.6 (`proofs.tex:327-333`, Prokhorov subsequential weak convergence)**: along any
sequence `h_seq k ∈ (0, 1]` with `h_seq k → 0`, there is a strictly monotone subsequence `φ` and a
limiting probability measure `μ_lim : ProbabilityMeasure ℝ` such that
`rescaledSuperiorityDist (h_seq (φ k)) (1 / 2) ... → μ_lim` weakly. -/
theorem exists_subseq_tendsto_rescaledSuperiorityDist_half
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C_r C_f : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t : ℝ} (htT : t ≤ M.horizon)
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f)
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    (h_seq : ℕ → ℝ) (hh_mem : ∀ k, h_seq k ∈ Set.Ioc (0 : ℝ) 1)
    (hh_lim : Tendsto h_seq atTop (𝓝 0)) :
    ∃ (μ_lim : ProbabilityMeasure ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ h_seq (φ k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (rescaledSuperiorityDist (h_seq (φ k)) (1 / 2)
        (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M (X_mod (h_seq (φ k))) t' ω)
          t x a)
        (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x)).toProbabilityMeasure)
        atTop (𝓝 μ_lim) := by
  let ψ : ℝ → ProbabilityMeasure ℝ := fun h ↦
    (rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist P (fun t' _x' _a' ω ↦ trajectoryReturn M (X_mod h) t' ω) t x a)
      (returnDist P (fun t' _x' ω ↦ trajectoryReturn M X_pi t' ω) t x)).toProbabilityMeasure
  let S : Set (ProbabilityMeasure ℝ) := {μ | ∃ h ∈ Set.Ioc (0 : ℝ) 1, μ = ψ h}
  have htight_all := isTightMeasureSet_rescaledSuperiorityDist_half hB hc M hM hreg hπ havg htT a
    X_mod hX_mod hX_pi hr_meas hCr hCf hr_lip hf_lip hr_int
  have htight_S : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S} := by
    refine htight_all.subset ?_
    rintro _ ⟨μ, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, rfl⟩
  have hseq_cpt : IsSeqCompact (closure S) :=
    (isCompact_closure_of_isTightMeasureSet htight_S).isSeqCompact
  have hmem : ∀ k, ψ (h_seq k) ∈ closure S := fun k ↦
    subset_closure ⟨h_seq k, hh_mem k, rfl⟩
  obtain ⟨μ_lim, _, φ, hφ_mono, hφ_tend⟩ := hseq_cpt hmem
  exact ⟨μ_lim, φ, hφ_mono, hh_lim.comp hφ_mono.tendsto_atTop, hφ_tend⟩

end RemarkB6

end Papers.arxiv_2410_11022

end
