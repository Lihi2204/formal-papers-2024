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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.ItoSDEMomentBounds
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.Setting
public import Papers.arxiv_2410_11022.WitnessActionGap

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Return Measurability, Discount Normalization, and `L^p` Moment Bounds

This module formalizes measurability, `MemLp`, `HasFiniteMoment`, discount mass normalization,
and weighted Hölder/Jensen moment bounds for continuous-time MDP trajectory returns in
Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in Continuous-Time
Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Measurability and `L^p` moments of returns**: `measurable_trajectoryReturn`,
   `measurable_infHorizonReturn`, `intervalIntegrable_reward_of_bounded`,
   `memLp_trajectoryReturn_of_bounded`, `hasFiniteMoment_map_trajectoryReturn_of_bounded`,
   `integrableOn_infHorizon_reward_of_bounded`, `memLp_infHorizonReturn_of_bounded`,
   `hasFiniteMoment_map_infHorizonReturn_of_bounded`, and
   `intervalIntegrable_reward_of_lipschitz`.
2. **Discount mass normalization (`discountMass`)**: `discountMass`, `discountMass_one`,
   `discountMass_nonneg`, `discountMass_pos`, and `discountMass_eq_of_ne_one`.
3. **Weighted Hölder/Jensen power inequality and Lipschitz return moments**:
   `integral_mul_abs_rpow_le`, `memLp_trajectoryReturn_of_lipschitz`, and
   `hasFiniteMoment_map_trajectoryReturn_of_lipschitz`.

## Main declarations

* `Papers.«arxiv-2410.11022».measurable_trajectoryReturn`,
  `Papers.«arxiv-2410.11022».measurable_infHorizonReturn`,
  `Papers.«arxiv-2410.11022».memLp_trajectoryReturn_of_bounded`,
  `Papers.«arxiv-2410.11022».hasFiniteMoment_map_trajectoryReturn_of_bounded`,
  `Papers.«arxiv-2410.11022».memLp_infHorizonReturn_of_bounded`,
  `Papers.«arxiv-2410.11022».hasFiniteMoment_map_infHorizonReturn_of_bounded`.
* `Papers.«arxiv-2410.11022».discountMass`,
  `Papers.«arxiv-2410.11022».integral_mul_abs_rpow_le`,
  `Papers.«arxiv-2410.11022».memLp_trajectoryReturn_of_lipschitz`,
  `Papers.«arxiv-2410.11022».hasFiniteMoment_map_trajectoryReturn_of_lipschitz`.

## Source correspondence

* `sections/background.tex`: Eq. `(2.4)` (`\label{eq:randretx}`),
  Eq. `(2.5)` (`\label{eq:randretxa:h}`).
* `sections/appendix/proofs.tex`: `\label{eq:L2inequality}` and
  discount normalization `C_{T,t,\gamma}` (lines 136–142, 167–178).

## Formalization notes

* In `proofs.tex:141`, `C_{T,t,\gamma} := (\gamma^{T-t} - 1)/\log \gamma` divides by `0` at
  `\gamma = 1`; defining `discountMass T t γ = ∫ s in t..T, γ ^ (s - t)` covers all `γ > 0`
  uniformly (`T - t` at `γ = 1` and `(γ^{T-t} - 1)/log γ` for `γ ≠ 1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Measurability and Bounded-Reward `L^p` Moments of Returns -/

section ReturnIntegrability

/-- For any finite-horizon MDP with jointly measurable running reward and measurable terminal
reward, `trajectoryReturn M X t` is measurable in `ω` for `t ≤ M.horizon`. -/
theorem measurable_trajectoryReturn
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (M : ContinuousTimeMDP n A) {t : ℝ} (htT : t ≤ M.horizon)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hf_meas : Measurable M.terminalReward) :
    Measurable (trajectoryReturn M X t) := by
  have hXmax : Measurable (fun p : ℝ × Ω ↦ (p.1, X (max t p.1) p.2)) :=
    measurable_fst.prodMk hX.measurable_uncurry_max
  have hg_sm : StronglyMeasurable
      (Function.uncurry fun s ω ↦ M.discount ^ (s - t) * M.reward s (X (max t s) ω)) :=
    ((measurable_const.pow (measurable_fst.sub_const t)).mul
      (hr_meas.comp hXmax)).stronglyMeasurable
  have hint_m : Measurable (fun ω ↦
      ∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)) := by
    have heq : (fun ω ↦ ∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)) =
        fun ω ↦ ∫ s, M.discount ^ (s - t) * M.reward s (X (max t s) ω)
          ∂(volume.restrict (Set.Ioc t M.horizon)) := by
      ext ω
      rw [intervalIntegral.integral_of_le htT]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [max_eq_right hs.1.le]
    rw [heq]
    exact (StronglyMeasurable.integral_prod_left hg_sm).measurable
  have hterm_m : Measurable (fun ω ↦
      M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω)) :=
    measurable_const.mul (hf_meas.comp (hX.measurable_of_ge htT))
  have heqG : trajectoryReturn M X t = fun ω ↦
      (∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)) +
        M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω) :=
    funext fun ω ↦ trajectoryReturn_def M X t ω
  rw [heqG]
  exact hint_m.add hterm_m

/-- Infinite-horizon return `infHorizonReturn r γ X t` is measurable in `ω` when `r` is jointly
measurable and `X` is a strong Itô SDE solution starting at `t`. -/
theorem measurable_infHorizonReturn
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry r)) :
    Measurable (infHorizonReturn r γ X t) := by
  have hXmax : Measurable (fun p : ℝ × Ω ↦ (p.1, X (max t p.1) p.2)) :=
    measurable_fst.prodMk hX.measurable_uncurry_max
  have hg_sm : StronglyMeasurable
      (Function.uncurry fun s ω ↦ γ ^ (s - t) * r s (X (max t s) ω)) :=
    ((measurable_const.pow (measurable_fst.sub_const t)).mul
      (hr_meas.comp hXmax)).stronglyMeasurable
  have heq : infHorizonReturn r γ X t = fun ω ↦
      ∫ s, γ ^ (s - t) * r s (X (max t s) ω) ∂(volume.restrict (Set.Ioi t)) := by
    ext ω
    rw [infHorizonReturn_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [max_eq_right hs.le]
  rw [heq]
  exact (StronglyMeasurable.integral_prod_left hg_sm).measurable

private lemma measurable_path_eval
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X) (ω : Ω) :
    Measurable (fun s : ℝ ↦ X (max t s) ω) :=
  ((hX.continuousOn ω).comp_continuous (continuous_const.max continuous_id)
    fun _ ↦ le_max_left _ _).measurable

/-- Pathwise `IntervalIntegrable` of discounted bounded jointly measurable rewards on `[t, T]`. -/
theorem intervalIntegrable_reward_of_bounded
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ t T M_r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (htT : t ≤ T) (hM_r : 0 ≤ M_r)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry r))
    (hr_bdd : ∀ s y, |r s y| ≤ M_r) (ω : Ω) :
    IntervalIntegrable (fun s ↦ γ ^ (s - t) * r s (X s ω)) volume t T := by
  have hm : Measurable (fun s : ℝ ↦ γ ^ (s - t) * r s (X (max t s) ω)) :=
    (measurable_const.pow (measurable_id.sub_const t)).mul
      (hr_meas.comp (measurable_id.prodMk (measurable_path_eval hX ω)))
  have hi : IntegrableOn (fun s ↦ γ ^ (s - t) * r s (X (max t s) ω)) (Set.Ioc t T) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable M_r ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hγs : γ ^ (s - t) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr hs.1.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _)]
    exact (mul_le_mul_of_nonneg_left (hr_bdd _ _) (Real.rpow_nonneg hγ0.le _)).trans
      (mul_le_of_le_one_left hM_r hγs)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  exact hi.congr_fun (fun s hs ↦ by dsimp only; rw [max_eq_right hs.1.le]) measurableSet_Ioc

/-- Finite-horizon return is in `L^p(P)` for all `p` under bounded `r` and `f`. -/
theorem memLp_trajectoryReturn_of_bounded
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t M_r M_f : ℝ} (htT : t ≤ M.horizon) (hM_r : 0 ≤ M_r) (hM_f : 0 ≤ M_f)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hf_meas : Measurable M.terminalReward)
    (hr_bdd : ∀ s y, |M.reward s y| ≤ M_r) (hf_bdd : ∀ y, |M.terminalReward y| ≤ M_f)
    (p : ℝ) :
    MemLp (trajectoryReturn M X t) (ENNReal.ofReal p) P := by
  have hm : AEStronglyMeasurable (trajectoryReturn M X t) P :=
    (measurable_trajectoryReturn M htT hX hr_meas hf_meas).aestronglyMeasurable
  have ⟨_, hγ0, hγ1⟩ := isFiniteHorizonMDP_iff.mp hM
  have htop : MemLp (trajectoryReturn M X t) ⊤ P := by
    refine memLp_top_of_bound hm ((M.horizon - t) * M_r + M_f) (.of_forall fun ω ↦ ?_)
    have h1 : |∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)| ≤
        (M.horizon - t) * M_r := by
      have hint := intervalIntegrable_reward_of_bounded hγ0 hγ1 htT hM_r hX hr_meas hr_bdd ω
      refine (intervalIntegral.abs_integral_le_integral_abs htT).trans ?_
      refine (intervalIntegral.integral_mono_on htT hint.abs (intervalIntegrable_const (c := M_r))
        fun s hs ↦ ?_).trans_eq (by simp [smul_eq_mul, mul_comm])
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _)]
      exact (mul_le_mul_of_nonneg_left (hr_bdd _ _) (Real.rpow_nonneg hγ0.le _)).trans
        (mul_le_of_le_one_left hM_r (Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr hs.1)))
    have h2 : |M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω)| ≤ M_f := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _)]
      exact (mul_le_mul_of_nonneg_left (hf_bdd _) (Real.rpow_nonneg hγ0.le _)).trans
        (mul_le_of_le_one_left hM_f (Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr htT)))
    rw [Real.norm_eq_abs, trajectoryReturn_def]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact htop.mono_exponent le_top

/-- Under bounded `r, f`, the mapped return law `P.map (trajectoryReturn M X t)` has finite
`p`-th moment for all `p`. -/
theorem hasFiniteMoment_map_trajectoryReturn_of_bounded
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t M_r M_f : ℝ} (htT : t ≤ M.horizon) (hM_r : 0 ≤ M_r) (hM_f : 0 ≤ M_f)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hf_meas : Measurable M.terminalReward)
    (hr_bdd : ∀ s y, |M.reward s y| ≤ M_r) (hf_bdd : ∀ y, |M.terminalReward y| ≤ M_f)
    (p : ℝ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) (P.map (trajectoryReturn M X t)) := by
  have hm := memLp_trajectoryReturn_of_bounded M hM htT hM_r hM_f hX hr_meas hf_meas hr_bdd hf_bdd p
  have hd : AEStronglyMeasurable (fun y : ℝ ↦ edist (0 : ℝ) y)
      (P.map (trajectoryReturn M X t)) :=
    (measurable_const.edist measurable_id).aestronglyMeasurable
  have hme : AEMeasurable (trajectoryReturn M X t) P :=
    (measurable_trajectoryReturn M htT hX hr_meas hf_meas).aemeasurable
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist hd, memLp_map_measure_iff hd hme]
  exact (memLp_congr_eNorm hm.aestronglyMeasurable (hd.comp_aemeasurable hme)
    (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mp hm

/-- Pathwise `IntegrableOn` on `Set.Ioi t` for discounted bounded measurable rewards when
`0 < γ < 1`. -/
theorem integrableOn_infHorizon_reward_of_bounded
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ t M_r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry r))
    (hr_bdd : ∀ s y, |r s y| ≤ M_r) (ω : Ω) :
    IntegrableOn (fun s ↦ γ ^ (s - t) * r s (X s ω)) (Set.Ioi t) volume := by
  have hm : Measurable (fun s : ℝ ↦ γ ^ (s - t) * r s (X (max t s) ω)) :=
    (measurable_const.pow (measurable_id.sub_const t)).mul
      (hr_meas.comp (measurable_id.prodMk (measurable_path_eval hX ω)))
  have hdom : IntegrableOn (fun s : ℝ ↦ M_r * γ ^ (s - t)) (Set.Ioi t) volume := by
    have heq : (fun s : ℝ ↦ M_r * γ ^ (s - t)) =
        fun s : ℝ ↦ (M_r * γ ^ (-t)) * Real.exp (Real.log γ * s) := by
      ext s
      rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hγ0, mul_assoc, ← Real.exp_add]
      congr 1; ring_nf
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (Real.log_neg hγ0 hγ1) t).const_mul _
  have hi : IntegrableOn (fun s ↦ γ ^ (s - t) * r s (X (max t s) ω)) (Set.Ioi t) volume := by
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hr_bdd _ _) (Real.rpow_nonneg hγ0.le _)
  exact hi.congr_fun (fun s hs ↦ by dsimp only; rw [max_eq_right hs.le]) measurableSet_Ioi

private lemma integral_rpow_sub_Ioi_eq {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∫ s in Set.Ioi t, γ ^ (s - t) = 1 / (-Real.log γ) := by
  have heq : (fun s : ℝ ↦ γ ^ (s - t)) =
      fun s : ℝ ↦ γ ^ (-t) * Real.exp (Real.log γ * s) := by
    ext s
    rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hγ0, ← Real.exp_add]
    congr 1; ring
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (Real.log_neg hγ0 hγ1) t,
    ← Real.rpow_def_of_pos hγ0,
    show γ ^ (-t) * (-γ ^ t / Real.log γ) = (γ ^ (-t) * γ ^ t) / (-Real.log γ) by ring,
    ← Real.rpow_add hγ0, neg_add_cancel, Real.rpow_zero, one_div]

/-- Infinite-horizon return is in `L^p(P)` for all `p` when `0 < γ < 1` and `r` is bounded. -/
theorem memLp_infHorizonReturn_of_bounded
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {γ t M_r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry r))
    (hr_bdd : ∀ s y, |r s y| ≤ M_r) (p : ℝ) :
    MemLp (infHorizonReturn r γ X t) (ENNReal.ofReal p) P := by
  have hm : AEStronglyMeasurable (infHorizonReturn r γ X t) P :=
    (measurable_infHorizonReturn r γ hX hr_meas).aestronglyMeasurable
  have hdom : IntegrableOn (fun s : ℝ ↦ M_r * γ ^ (s - t)) (Set.Ioi t) volume := by
    have heq : (fun s : ℝ ↦ M_r * γ ^ (s - t)) =
        fun s : ℝ ↦ (M_r * γ ^ (-t)) * Real.exp (Real.log γ * s) := by
      ext s
      rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hγ0, mul_assoc, ← Real.exp_add]
      congr 1; ring_nf
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (Real.log_neg hγ0 hγ1) t).const_mul _
  have hint_dom : ∫ s in Set.Ioi t, M_r * γ ^ (s - t) = M_r / (-Real.log γ) := by
    rw [integral_const_mul, integral_rpow_sub_Ioi_eq hγ0 hγ1, mul_one_div]
  have htop : MemLp (infHorizonReturn r γ X t) ⊤ P := by
    refine memLp_top_of_bound hm (M_r / (-Real.log γ)) (.of_forall fun ω ↦ ?_)
    have hi := integrableOn_infHorizon_reward_of_bounded hγ0 hγ1 hX hr_meas hr_bdd ω
    rw [Real.norm_eq_abs, infHorizonReturn_apply]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on hi.abs hdom measurableSet_Ioi fun s _ ↦ ?_).trans_eq hint_dom
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hr_bdd _ _) (Real.rpow_nonneg hγ0.le _)
  exact htop.mono_exponent le_top

/-- Under bounded `r` and `0 < γ < 1`, `P.map (infHorizonReturn r γ X t)` has finite `p`-th
moment for all `p`. -/
theorem hasFiniteMoment_map_infHorizonReturn_of_bounded
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {γ t M_r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry r))
    (hr_bdd : ∀ s y, |r s y| ≤ M_r) (p : ℝ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) (P.map (infHorizonReturn r γ X t)) := by
  have hm := memLp_infHorizonReturn_of_bounded r hγ0 hγ1 hX hr_meas hr_bdd p
  have hd : AEStronglyMeasurable (fun y : ℝ ↦ edist (0 : ℝ) y)
      (P.map (infHorizonReturn r γ X t)) :=
    (measurable_const.edist measurable_id).aestronglyMeasurable
  have hme : AEMeasurable (infHorizonReturn r γ X t) P :=
    (measurable_infHorizonReturn r γ hX hr_meas).aemeasurable
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist hd, memLp_map_measure_iff hd hme]
  exact (memLp_congr_eNorm hm.aestronglyMeasurable (hd.comp_aemeasurable hme)
    (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mp hm

/-- Pathwise `IntervalIntegrable` on `[t, T]` for discounted state-Lipschitz running rewards
when `r · 0` is interval-integrable on `[t, T]`. -/
theorem intervalIntegrable_reward_of_lipschitz
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ t T C_r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (htT : t ≤ T) (hCr : 0 ≤ C_r)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hr_meas : Measurable (Function.uncurry r))
    (hr_lip : ∀ s y₁ y₂, |r s y₁ - r s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ r s 0) volume t T) (ω : Ω) :
    IntervalIntegrable (fun s ↦ γ ^ (s - t) * r s (X s ω)) volume t T := by
  have hcont : ContinuousOn (fun s ↦ ‖X s ω‖) (Set.Icc t T) :=
    ((hX.continuousOn ω).mono Set.Icc_subset_Ici_self).norm
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hm : Measurable (fun s : ℝ ↦ γ ^ (s - t) * r s (X (max t s) ω)) :=
    (measurable_const.pow (measurable_id.sub_const t)).mul
      (hr_meas.comp (measurable_id.prodMk (measurable_path_eval hX ω)))
  have hdom : IntervalIntegrable (fun s : ℝ ↦ |r s 0| + C_r * max R 0) volume t T :=
    hr_int.abs.add intervalIntegrable_const
  have hi : IntegrableOn (fun s ↦ γ ^ (s - t) * r s (X (max t s) ω)) (Set.Ioc t T) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp hdom).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_cc : s ∈ Set.Icc t T := Set.Ioc_subset_Icc_self hs
    have hRs : ‖X s ω‖ ≤ max R 0 := (hR ⟨s, hs_cc, rfl⟩).trans (le_max_left R 0)
    have hlip : |r s (X s ω)| ≤ |r s 0| + C_r * max R 0 := by
      have htri : |r s (X s ω)| ≤ |r s 0| + |r s (X s ω) - r s 0| := by
        simpa [sub_eq_add_neg, add_comm] using abs_add_le (r s 0) (r s (X s ω) - r s 0)
      have h0 : |r s (X s ω) - r s 0| ≤ C_r * ‖X s ω‖ := by simpa using hr_lip s (X s ω) 0
      exact htri.trans (add_le_add le_rfl (h0.trans (mul_le_mul_of_nonneg_left hRs hCr)))
    have hγs : γ ^ (s - t) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr hs.1.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _), max_eq_right hs.1.le]
    exact (mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg hγ0.le _)).trans
      (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (mul_nonneg hCr (le_max_right R 0))) hγs)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  exact hi.congr_fun (fun s hs ↦ by dsimp only; rw [max_eq_right hs.1.le]) measurableSet_Ioc

end ReturnIntegrability

/-! ### 2. Discount Mass Normalization and Weighted Hölder Power Inequality -/

section DiscountMassAndHolder

/-- Discount mass `C_{T, t, γ} := ∫ s in t..T, γ ^ (s - t)` avoiding `0 / 0` at `γ = 1`. -/
def discountMass (T t γ : ℝ) : ℝ := ∫ s in t..T, γ ^ (s - t)

theorem discountMass_def (T t γ : ℝ) :
    discountMass T t γ = ∫ s in t..T, γ ^ (s - t) := by
  unfold discountMass
  rfl

@[simp, grind =] theorem discountMass_one (T t : ℝ) : discountMass T t 1 = T - t := by
  simp [discountMass]

theorem discountMass_nonneg {T t γ : ℝ} (hγ : 0 < γ) (htT : t ≤ T) : 0 ≤ discountMass T t γ :=
  intervalIntegral.integral_nonneg htT fun _ _ ↦ Real.rpow_nonneg hγ.le _

theorem discountMass_pos {T t γ : ℝ} (hγ : 0 < γ) (htT : t < T) : 0 < discountMass T t γ := by
  have hc : Continuous (fun s : ℝ ↦ γ ^ (s - t)) :=
    continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ.ne'
  rw [discountMass_def]
  exact intervalIntegral.integral_pos htT hc.continuousOn (fun _ _ ↦ Real.rpow_nonneg hγ.le _)
    ⟨t, Set.left_mem_Icc.mpr htT.le, by simp⟩

theorem discountMass_eq_of_ne_one {T t γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) :
    discountMass T t γ = (γ ^ (T - t) - 1) / Real.log γ := by
  have hlog : Real.log γ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hγ0 hγ1
  have hint : IntervalIntegrable (fun s : ℝ ↦ γ ^ (s - t)) volume t T :=
    (continuous_const.rpow (continuous_id.sub continuous_const)
      fun _ ↦ Or.inl hγ0.ne').intervalIntegrable t T
  have hderiv : ∀ s ∈ Set.uIcc t T,
      HasDerivAt (fun u : ℝ ↦ γ ^ (u - t) / Real.log γ) (γ ^ (s - t)) s := fun s _ ↦ by
    have h2 := ((((hasDerivAt_id s).sub_const t).const_mul (Real.log γ)).exp).div_const
      (Real.log γ)
    have heq : (fun u : ℝ ↦ Real.exp (Real.log γ * (u - t)) / Real.log γ) =
        fun u : ℝ ↦ γ ^ (u - t) / Real.log γ := by ext u; rw [Real.rpow_def_of_pos hγ0]
    simpa [heq, hlog, ← Real.rpow_def_of_pos hγ0] using h2
  rw [discountMass_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self,
    Real.rpow_zero, ← sub_div]

/-- Weighted Hölder/Jensen power inequality on an arbitrary measure `ν`:
`(∫ s, w s * |g s| ∂ν) ^ p ≤ (∫ s, w s ∂ν) ^ (p - 1) * ∫ s, w s * |g s| ^ p ∂ν` for `1 ≤ p` and
`w ≥ 0`. -/
theorem integral_mul_abs_rpow_le {ν : Measure ℝ} {w g : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hw_nn : ∀ s, 0 ≤ w s) (hw_int : Integrable w ν) (hg_meas : AEStronglyMeasurable g ν)
    (hwg_int : Integrable (fun s ↦ w s * |g s| ^ p) ν) :
    (∫ s, w s * |g s| ∂ν) ^ p ≤ (∫ s, w s ∂ν) ^ (p - 1) * ∫ s, w s * |g s| ^ p ∂ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hp.eq_or_lt with rfl | hplt
  · simp
  have hp_gt : 1 < p := hplt
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_gt
  have h1q : 0 < q := hpq.symm.pos
  have hwg1_int : Integrable (fun s ↦ w s * |g s|) ν := by
    have hmeas : AEStronglyMeasurable (fun s ↦ w s * |g s|) ν :=
      hw_int.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hg_meas)
    refine (hw_int.add hwg_int).mono' hmeas (.of_forall fun s ↦ ?_)
    have habs : |g s| ≤ 1 + |g s| ^ p := by
      rcases le_or_gt |g s| 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right (by positivity))
      · have hle : |g s| ≤ |g s| ^ p := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1.le hp
        exact hle.trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s), abs_abs]
    calc w s * |g s| ≤ w s * (1 + |g s| ^ p) := mul_le_mul_of_nonneg_left habs (hw_nn s)
      _ = w s + w s * |g s| ^ p := by ring
  have hw_m : AEMeasurable (fun s ↦ ENNReal.ofReal (w s)) ν :=
    hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg_m : AEMeasurable (fun s ↦ ‖g s‖ₑ) ν := hg_meas.aemeasurable.eNorm
  have hf_m : AEMeasurable (fun s ↦ ENNReal.ofReal (w s) ^ (1 / p) * ‖g s‖ₑ) ν :=
    (hw_m.pow_const _).mul hg_m
  have hh_m : AEMeasurable (fun s ↦ ENNReal.ofReal (w s) ^ (1 / q)) ν := hw_m.pow_const _
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf_m hh_m
  have hcongr_lhs : (∫⁻ s, (ENNReal.ofReal (w s) ^ (1 / p) * ‖g s‖ₑ) *
      ENNReal.ofReal (w s) ^ (1 / q) ∂ν) =
      ENNReal.ofReal (∫ s, w s * |g s| ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hwg1_int
      (.of_forall fun s ↦ mul_nonneg (hw_nn s) (abs_nonneg _))]
    refine lintegral_congr fun s ↦ ?_
    rw [ENNReal.ofReal_mul (hw_nn s), ← Real.eNorm_eq_ofReal_abs,
      show (ENNReal.ofReal (w s) ^ (1 / p) * ‖g s‖ₑ) * ENNReal.ofReal (w s) ^ (1 / q) =
        (ENNReal.ofReal (w s) ^ (1 / p) * ENNReal.ofReal (w s) ^ (1 / q)) * ‖g s‖ₑ by ring,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    simp only [one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hcongr_1 : (∫⁻ s, (ENNReal.ofReal (w s) ^ (1 / p) * ‖g s‖ₑ) ^ p ∂ν) =
      ENNReal.ofReal (∫ s, w s * |g s| ^ p ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hwg_int
      (.of_forall fun s ↦ mul_nonneg (hw_nn s) (by positivity))]
    refine lintegral_congr fun s ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.ofReal_mul (hw_nn s),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hcongr_2 : (∫⁻ s, (ENNReal.ofReal (w s) ^ (1 / q)) ^ q ∂ν) =
      ENNReal.ofReal (∫ s, w s ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall hw_nn)]
    refine lintegral_congr fun s ↦ ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel h1q.ne', ENNReal.rpow_one]
  have hhol' : (∫⁻ s, (ENNReal.ofReal (w s) ^ (1 / p) * ‖g s‖ₑ) *
      ENNReal.ofReal (w s) ^ (1 / q) ∂ν) ≤
      (∫⁻ s, (ENNReal.ofReal (w s) ^ (1 / p) * ‖g s‖ₑ) ^ p ∂ν) ^ (1 / p) *
        (∫⁻ s, (ENNReal.ofReal (w s) ^ (1 / q)) ^ q ∂ν) ^ (1 / q) := by
    simpa only [Pi.mul_apply] using hhol
  rw [hcongr_lhs, hcongr_1, hcongr_2] at hhol'
  have hpow := ENNReal.rpow_le_rpow hhol' hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  have hqp : 1 / q * p = p - 1 := by
    have : 1 / q = 1 - 1 / p := by rw [one_div, one_div]; linarith [hpq.inv_add_inv_eq_one]
    rw [this]; field_simp [hp0.ne']
  rw [hqp] at hpow
  have hL_nn : 0 ≤ ∫ s, w s * |g s| ∂ν :=
    integral_nonneg fun s ↦ mul_nonneg (hw_nn s) (abs_nonneg _)
  have hW_nn : 0 ≤ ∫ s, w s ∂ν := integral_nonneg hw_nn
  have hR_nn : 0 ≤ ∫ s, w s * |g s| ^ p ∂ν :=
    integral_nonneg fun s ↦ mul_nonneg (hw_nn s) (by positivity)
  rw [ENNReal.ofReal_rpow_of_nonneg hL_nn hp0.le,
    ENNReal.ofReal_rpow_of_nonneg hW_nn (sub_nonneg.mpr hp),
    ← ENNReal.ofReal_mul hR_nn] at hpow
  exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR_nn (Real.rpow_nonneg hW_nn _))).mp
    hpow).trans_eq (mul_comm _ _)

end DiscountMassAndHolder

/-! ### 3. Lipschitz-Reward Finite-Horizon `L^p` Return Moments -/

section LipschitzReturnMoments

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

/-- Under linear-growth SDE solutions, state-Lipschitz `r, f`, and `IntervalIntegrable (r · 0)`,
`trajectoryReturn M X t` belongs to `L^p(P)` for all `p ≥ 1`. -/
theorem memLp_trajectoryReturn_of_lipschitz
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t C_r C_f K : ℝ} (htT : t ≤ M.horizon) (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f) (hK : 0 < K)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hb₀ : ∀ r y, ‖b₀ r y‖ ≤ K * (1 + ‖y‖))
    (hσ₀ : ∀ r y, ‖σ₀ r y‖ ≤ K * (1 + ‖y‖))
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp (trajectoryReturn M X t) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ⟨_, hγ0, hγ1⟩ := isFiniteHorizonMDP_iff.mp hM
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  have hret_m : AEStronglyMeasurable (trajectoryReturn M X t) P :=
    (measurable_trajectoryReturn M htT hX hr_meas hf_cont.measurable).aestronglyMeasurable
  let ν : Measure ℝ := volume.restrict (Set.Ioc t M.horizon)
  let w : ℝ → ℝ := fun s ↦ M.discount ^ (s - t)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ Real.rpow_nonneg hγ0.le _
  have hw_cont : Continuous w :=
    continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ0.ne'
  have hw_int : Integrable w ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp
      (hw_cont.intervalIntegrable t M.horizon)
  let F : Ω → ℝ := fun ω ↦ ∫ s, w s * ‖X (max t s) ω - x‖ ∂ν
  have hXmax_m : Measurable (fun p : ℝ × Ω ↦ X (max t p.1) p.2) := hX.measurable_uncurry_max
  have hF_m : Measurable F := by
    have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦ w s * ‖X (max t s) ω - x‖) :=
      ((hw_cont.measurable.comp measurable_fst).mul
        ((hXmax_m.sub measurable_const).norm)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_left hsm).measurable
  let q : ℝ := max 1 (p / 2)
  have hq : 1 ≤ q := le_max_left 1 (p / 2)
  have hp2q : p ≤ 2 * q := by have : p / 2 ≤ q := le_max_right 1 (p / 2); linarith
  have hXT_lp : MemLp (fun ω ↦ ‖X M.horizon ω - x‖) (ENNReal.ofReal p) P :=
    ((memLp_sub_init_of_linear_growth hB hc hX hK hb₀ hσ₀ hq htT).mono_exponent
      (ENNReal.ofReal_le_ofReal hp2q)).norm
  let C_g : ℝ := actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
    ((max 0 (M.horizon - t)) ^ q + 1) * (max 0 (M.horizon - t)) ^ q *
    Real.exp (actionGronwallConst n q * K ^ (2 * q) *
      ((max 0 (M.horizon - t)) ^ q + 1) * (max 0 (M.horizon - t)) ^ q)
  have hG_bound : ∀ s ∈ Set.Ioc t M.horizon, ∫⁻ ω, ‖X (max t s) ω - x‖ₑ ^ p ∂P ≤
      (ENNReal.ofReal C_g) ^ (p / (2 * q)) := fun s hs ↦ by
    rw [max_eq_right hs.1.le]
    have hm_s :=
      (memLp_sub_init_of_linear_growth hB hc hX hK hb₀ hσ₀ hq hs.1.le).aestronglyMeasurable
    have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ X s ω - x) (μ := P)
      (ENNReal.ofReal_le_ofReal hp2q)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hm_s,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top hm_s,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by positivity)] at hcomp
    have hpow := ENNReal.rpow_le_rpow hcomp hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, div_self hp0.ne', ENNReal.rpow_one] at hpow
    refine hpow.trans (ENNReal.rpow_le_rpow ?_ (by positivity))
    refine (lintegral_enorm_sub_init_rpow_le_of_linear_growth hB hc hX hK hb₀ hσ₀ hq
      hs.1.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1.le
    have hst_m : s - t ≤ max 0 (M.horizon - t) := le_max_of_le_right (sub_le_sub_right hs.2 t)
    have hq_nn : (0 : ℝ) ≤ q := by positivity
    have hrp : (s - t) ^ q ≤ (max 0 (M.horizon - t)) ^ q := Real.rpow_le_rpow hst hst_m hq_nn
    have hAK : 0 ≤ actionGronwallConst n q * K ^ (2 * q) :=
      mul_nonneg (actionGronwallConst_pos hq).le (by positivity)
    have hexp : Real.exp (actionGronwallConst n q * K ^ (2 * q) * ((s - t) ^ q + 1) *
        (s - t) ^ q) ≤ Real.exp (actionGronwallConst n q * K ^ (2 * q) *
        ((max 0 (M.horizon - t)) ^ q + 1) * (max 0 (M.horizon - t)) ^ q) := by
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hrp le_rfl) hAK) hrp
        (Real.rpow_nonneg hst _) (mul_nonneg hAK (add_nonneg (Real.rpow_nonneg (le_max_left 0 _) _)
          zero_le_one))
    have hpre : actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q ≤
        actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        ((max 0 (M.horizon - t)) ^ q + 1) * (max 0 (M.horizon - t)) ^ q := by
      rw [mul_assoc _ ((s - t) ^ q + 1), mul_assoc _ ((max 0 (M.horizon - t)) ^ q + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add hrp le_rfl) hrp
        (Real.rpow_nonneg hst _) (add_nonneg (Real.rpow_nonneg (le_max_left 0 _) _) zero_le_one))
        (by positivity)
    exact mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
  have hF_lp : MemLp F (ENNReal.ofReal p) P := by
    change eLpNorm F (ENNReal.ofReal p) P < ∞
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hF_m.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    have hpt : ∀ ω, ‖F ω‖ₑ ^ p ≤ ENNReal.ofReal (discountMass M.horizon t M.discount ^ (p - 1)) *
        ∫⁻ s, ENNReal.ofReal (w s) * ‖X (max t s) ω - x‖ₑ ^ p ∂ν := fun ω ↦ by
      have hg_c : ContinuousOn (fun s ↦ ‖X (max t s) ω - x‖) (Set.Icc t M.horizon) :=
        (((hX.continuousOn ω).comp (continuous_const.max continuous_id).continuousOn
          fun _ _ ↦ le_max_left _ _).sub continuousOn_const).norm
      have hg_int : Integrable (fun s ↦ w s * ‖X (max t s) ω - x‖ ^ p) ν := by
        have hc_prod : ContinuousOn (fun s ↦ w s * ‖X (max t s) ω - x‖ ^ p)
            (Set.Icc t M.horizon) :=
          hw_cont.continuousOn.mul ((Real.continuous_rpow_const hp0.le).comp_continuousOn hg_c)
        exact (hc_prod.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hhol := integral_mul_abs_rpow_le hp hw_nn hw_int
        ((hg_c.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self)
        (by simpa only [abs_norm] using hg_int)
      have hdm : ∫ s, w s ∂ν = discountMass M.horizon t M.discount := by
        rw [discountMass_def, intervalIntegral.integral_of_le htT]
      have hF_nn : 0 ≤ F ω := integral_nonneg fun s ↦ mul_nonneg (hw_nn s) (norm_nonneg _)
      rw [hdm] at hhol
      have hhol' : F ω ^ p ≤ discountMass M.horizon t M.discount ^ (p - 1) *
          ∫ s, w s * ‖X (max t s) ω - x‖ ^ p ∂ν := by
        simpa only [F, abs_norm] using hhol
      rw [Real.eNorm_eq_ofReal hF_nn, ENNReal.ofReal_rpow_of_nonneg hF_nn hp0.le]
      refine (ENNReal.ofReal_le_ofReal hhol').trans ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (discountMass_nonneg hγ0 htT) _),
        ofReal_integral_eq_lintegral_ofReal hg_int
          (.of_forall fun s ↦ mul_nonneg (hw_nn s) (by positivity))]
      gcongr with s
      rw [ENNReal.ofReal_mul (hw_nn s),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    have hton : ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (w s) * ‖X (max t s) ω - x‖ₑ ^ p ∂ν ∂P =
        ∫⁻ s, ENNReal.ofReal (w s) * ∫⁻ ω, ‖X (max t s) ω - x‖ₑ ^ p ∂P ∂ν := by
      have hm_prod : Measurable (fun q : Ω × ℝ ↦
          ENNReal.ofReal (w q.2) * ‖X (max t q.2) q.1 - x‖ₑ ^ p) :=
        ((hw_cont.measurable.comp measurable_snd).ennreal_ofReal).mul
          (((hXmax_m.comp (measurable_snd.prodMk measurable_fst)).sub
            measurable_const).eNorm.pow_const p)
      rw [lintegral_lintegral_swap hm_prod.aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hle_c : ∫⁻ s, ENNReal.ofReal (w s) * ∫⁻ ω, ‖X (max t s) ω - x‖ₑ ^ p ∂P ∂ν ≤
        ∫⁻ s, ENNReal.ofReal (w s) * (ENNReal.ofReal C_g) ^ (p / (2 * q)) ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_le_mul_of_nonneg_left (hG_bound s hs) zero_le
    have hlt_inner :
        ∫⁻ s, ENNReal.ofReal (w s) * ∫⁻ ω, ‖X (max t s) ω - x‖ₑ ^ p ∂P ∂ν < ⊤ := by
      refine hle_c.trans_lt ?_
      rw [lintegral_mul_const' _ _ (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top).ne]
      exact ENNReal.mul_lt_top (by
        rw [← ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall hw_nn)]
        exact ENNReal.ofReal_lt_top)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    calc
      ∫⁻ ω, ‖F ω‖ₑ ^ p ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (discountMass M.horizon t M.discount ^ (p - 1)) *
            ∫⁻ s, ENNReal.ofReal (w s) * ‖X (max t s) ω - x‖ₑ ^ p ∂ν ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (discountMass M.horizon t M.discount ^ (p - 1)) *
            ∫⁻ s, ENNReal.ofReal (w s) * ∫⁻ ω, ‖X (max t s) ω - x‖ₑ ^ p ∂P ∂ν := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hton]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_inner
  let C_const : ℝ := (∫ s in t..M.horizon, w s * (|M.reward s 0| + C_r * ‖x‖)) +
    M.discount ^ (M.horizon - t) * |M.terminalReward x|
  have hRHS_lp : MemLp (fun ω ↦ C_const + C_r * F ω +
      M.discount ^ (M.horizon - t) * C_f * ‖X M.horizon ω - x‖) (ENNReal.ofReal p) P :=
    ((memLp_const C_const).add (hF_lp.const_mul C_r)).add
      (hXT_lp.const_mul (M.discount ^ (M.horizon - t) * C_f))
  refine hRHS_lp.mono hret_m (.of_forall fun ω ↦ ?_)
  have hint_const : Integrable (fun s ↦ w s * (|M.reward s 0| + C_r * ‖x‖)) ν := by
    have h0_m : Measurable (fun s : ℝ ↦ M.reward s 0) :=
      hr_meas.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ ↦
        (0 : EuclideanSpace ℝ (Fin n)))))
    have hconst_int : Integrable (fun s : ℝ ↦ |M.reward s 0| + C_r * ‖x‖) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp
        (hr_int.abs.add (intervalIntegrable_const (c := C_r * ‖x‖)))
    refine hconst_int.mono' ?_ ?_
    · exact (hw_cont.measurable.mul
        ((continuous_abs.measurable.comp h0_m).add measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hws : w s ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (sub_nonneg.mpr hs.1.le)
      have hnn : 0 ≤ |M.reward s 0| + C_r * ‖x‖ :=
        add_nonneg (abs_nonneg _) (mul_nonneg hCr (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s), abs_of_nonneg hnn]
      exact mul_le_of_le_one_left hnn hws
  have hint_diff : Integrable (fun s ↦ C_r * (w s * ‖X (max t s) ω - x‖)) ν := by
    have hc_prod : ContinuousOn (fun s ↦ C_r * (w s * ‖X (max t s) ω - x‖))
        (Set.Icc t M.horizon) :=
      continuousOn_const.mul (hw_cont.continuousOn.mul
        (((hX.continuousOn ω).comp (continuous_const.max continuous_id).continuousOn
          fun _ _ ↦ le_max_left _ _).sub continuousOn_const).norm)
    exact (hc_prod.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_rew : Integrable (fun s ↦ w s * M.reward s (X s ω)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mp
      (intervalIntegrable_reward_of_lipschitz hγ0 hγ1 htT hCr hX hr_meas hr_lip hr_int ω)
  have hI1 : |∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)| ≤
      (∫ s in t..M.horizon, w s * (|M.reward s 0| + C_r * ‖x‖)) + C_r * F ω := by
    rw [intervalIntegral.integral_of_le htT, intervalIntegral.integral_of_le htT]
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      ∫ s, |w s * M.reward s (X s ω)| ∂ν
        ≤ ∫ s, w s * (|M.reward s 0| + C_r * ‖x‖) + C_r * (w s * ‖X (max t s) ω - x‖) ∂ν := by
          refine integral_mono_ae hint_rew.abs (hint_const.add hint_diff) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [abs_mul, abs_of_nonneg (hw_nn s), max_eq_right hs.1.le]
          have htri_r : |M.reward s (X s ω)| ≤
              |M.reward s 0| + |M.reward s (X s ω) - M.reward s 0| := by
            simpa [sub_eq_add_neg, add_comm] using
              abs_add_le (M.reward s 0) (M.reward s (X s ω) - M.reward s 0)
          have htri_x : ‖X s ω‖ ≤ ‖x‖ + ‖X s ω - x‖ := by
            calc ‖X s ω‖ = ‖x + (X s ω - x)‖ := by rw [add_sub_cancel]
              _ ≤ ‖x‖ + ‖X s ω - x‖ := norm_add_le _ _
          have hr_bd : |M.reward s (X s ω)| ≤
              (|M.reward s 0| + C_r * ‖x‖) + C_r * ‖X s ω - x‖ := by
            have h0 : |M.reward s (X s ω) - M.reward s 0| ≤ C_r * ‖X s ω‖ := by
              simpa using hr_lip s (X s ω) 0
            linarith [mul_le_mul_of_nonneg_left htri_x hCr]
          calc
            w s * |M.reward s (X s ω)| ≤
                w s * ((|M.reward s 0| + C_r * ‖x‖) + C_r * ‖X s ω - x‖) :=
              mul_le_mul_of_nonneg_left hr_bd (hw_nn s)
            _ = w s * (|M.reward s 0| + C_r * ‖x‖) + C_r * (w s * ‖X s ω - x‖) := by ring
      _ = (∫ s, w s * (|M.reward s 0| + C_r * ‖x‖) ∂ν) + C_r * F ω := by
          rw [integral_add hint_const hint_diff, integral_const_mul]
  have hI2 : |M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω)| ≤
      M.discount ^ (M.horizon - t) * |M.terminalReward x| +
        M.discount ^ (M.horizon - t) * C_f * ‖X M.horizon ω - x‖ := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ0.le _)]
    have htf : |M.terminalReward (X M.horizon ω)| ≤ |M.terminalReward x| +
        C_f * ‖X M.horizon ω - x‖ := by
      have htri := abs_add_le (M.terminalReward x)
        (M.terminalReward (X M.horizon ω) - M.terminalReward x)
      have htri' : |M.terminalReward (X M.horizon ω)| ≤
          |M.terminalReward x| + |M.terminalReward (X M.horizon ω) - M.terminalReward x| := by
        simpa [sub_eq_add_neg, add_comm] using htri
      linarith [hf_lip (X M.horizon ω) x]
    calc
      M.discount ^ (M.horizon - t) * |M.terminalReward (X M.horizon ω)|
        ≤ M.discount ^ (M.horizon - t) * (|M.terminalReward x| + C_f * ‖X M.horizon ω - x‖) :=
          mul_le_mul_of_nonneg_left htf (Real.rpow_nonneg hγ0.le _)
      _ = M.discount ^ (M.horizon - t) * |M.terminalReward x| +
            M.discount ^ (M.horizon - t) * C_f * ‖X M.horizon ω - x‖ := by ring
  have hC_nn : 0 ≤ ∫ s in t..M.horizon, w s * (|M.reward s 0| + C_r * ‖x‖) :=
    intervalIntegral.integral_nonneg htT fun s _ ↦
      mul_nonneg (hw_nn s) (add_nonneg (abs_nonneg _) (mul_nonneg hCr (norm_nonneg _)))
  have hF_nn : 0 ≤ F ω := integral_nonneg fun s ↦ mul_nonneg (hw_nn s) (norm_nonneg _)
  have hRHS_nn : 0 ≤ C_const + C_r * F ω +
      M.discount ^ (M.horizon - t) * C_f * ‖X M.horizon ω - x‖ :=
    add_nonneg (add_nonneg (add_nonneg hC_nn (by positivity)) (mul_nonneg hCr hF_nn))
      (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hRHS_nn, trajectoryReturn_def]
  have hadd := abs_add_le (∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω))
    (M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω))
  dsimp only [C_const]
  linarith

/-- Under linear-growth SDE solutions and state-Lipschitz `r, f`, the mapped return law
`P.map (trajectoryReturn M X t)` has finite `p`-th moment for all `p ≥ 1`. -/
theorem hasFiniteMoment_map_trajectoryReturn_of_lipschitz
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t C_r C_f K : ℝ} (htT : t ≤ M.horizon) (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f) (hK : 0 < K)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    (hb₀ : ∀ r y, ‖b₀ r y‖ ≤ K * (1 + ‖y‖))
    (hσ₀ : ∀ r y, ‖σ₀ r y‖ ≤ K * (1 + ‖y‖))
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) (P.map (trajectoryReturn M X t)) := by
  have hm := memLp_trajectoryReturn_of_lipschitz hB hc M hM htT hCr hCf hK hX hb₀ hσ₀ hr_meas
    hr_lip hf_lip hr_int hp
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz _ hCf hf_lip
  have hd : AEStronglyMeasurable (fun y : ℝ ↦ edist (0 : ℝ) y)
      (P.map (trajectoryReturn M X t)) :=
    (measurable_const.edist measurable_id).aestronglyMeasurable
  have hme : AEMeasurable (trajectoryReturn M X t) P :=
    (measurable_trajectoryReturn M htT hX hr_meas hf_cont.measurable).aemeasurable
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist hd, memLp_map_measure_iff hd hme]
  exact (memLp_congr_eNorm hm.aestronglyMeasurable (hd.comp_aemeasurable hme)
    (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mp hm

end LipschitzReturnMoments

end Papers.arxiv_2410_11022
