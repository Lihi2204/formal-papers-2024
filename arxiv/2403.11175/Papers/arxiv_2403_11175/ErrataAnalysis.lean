module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.AnalysisTools
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Clipped Conditional Decoupling Analysis and Sharp Repairs for `arXiv:2403.11175v1`

Formalization in Lean with standard axioms of:

1. **Sharp algebraic repair (`sharp_clipped_decoupling_scalar`)**: for all `0 ≤ H`, `0 ≤ p ≤ 1`,
   `0 ≤ B`, and `p * H ^ 2 + B ≤ M`, `min H (p * H + Real.sqrt B) ≤ Real.sqrt ((4 / 3) * M)`.
2. **Repaired conditional one-episode bound (`one_episode_upper_bound_repaired`)**: the general
   repaired version of
   (`sections/regret_decompose.tex:157-161`) valid for every `σMin` satisfying `H / √d ≤ σMin`
   (or `H ≤ σMin` when `d = 0`), with the sharp factor `√((4 / 3) * d)`.
3. **Uncentered conditional one-episode bound (`one_episode_upper_bound_abs`)**: formalization of
    (`sections/regret_decompose.tex:163`) without
   `AsmpMutualIndependence`, valid for every `σMin` satisfying `H / √d ≤ σMin` (or `H ≤ σMin`
   when `d = 0`) with factor `√(2 * d)`.

The concrete finite counterexample `one_episode_upper_bound_counterexample` (`d = 64`, `H = 25`,
`L = 1`, `S = Fin 2`, `A = Fin 64`, `σMin = 25 / 8`, `stageVar = 0`,
`37433 / 72 < 39200 / 72`) refuting literal  lives in
`Papers/arxiv_2403_11175/ErrataCounterexample.lean`.

## Main declarations

- `Papers.arxiv_2403_11175.sharp_clipped_decoupling_scalar`
- `Papers.arxiv_2403_11175.one_episode_upper_bound_repaired`
- `Papers.arxiv_2403_11175.one_episode_upper_bound_abs`

## Source correspondence

- `sections/regret_decompose.tex` (, lines 157–161;
  , lines 163–164).

## Formalization notes

See `Papers/arxiv_2403_11175/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Sharp Clipped Decoupling Inequality -/

section SharpScalarRepair

/-- Sharp scalar inequality behind the clipped decoupling repair:
if `0 ≤ H`, `0 ≤ p ≤ 1`, `0 ≤ B`, and `p * H ^ 2 + B ≤ M`, then
`min H (p * H + Real.sqrt B) ≤ Real.sqrt ((4 / 3 : ℝ) * M)`. -/
theorem sharp_clipped_decoupling_scalar {H p B M : ℝ}
    (hH : 0 ≤ H) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : 0 ≤ B) (hM : p * H ^ 2 + B ≤ M) :
    min H (p * H + Real.sqrt B) ≤ Real.sqrt ((4 / 3 : ℝ) * M) := by
  set t : ℝ := min H (p * H + Real.sqrt B)
  have ht_nn : 0 ≤ t := le_min hH (add_nonneg (mul_nonneg hp0 hH) (Real.sqrt_nonneg B))
  have ht_le_H : t ≤ H := min_le_left _ _
  have ht_le_sum : t ≤ p * H + Real.sqrt B := min_le_right _ _
  have ht_sq_le : t ^ 2 ≤ (4 / 3 : ℝ) * M := by
    have hM_ge : p * H ^ 2 + B ≤ M := hM
    rcases le_or_gt t (p * H) with htp | hpt
    · have hp_sq : p ^ 2 ≤ p := by nlinarith
      have htsq : t ^ 2 ≤ (p * H) ^ 2 := pow_le_pow_left₀ ht_nn htp 2
      have h1 : (p * H) ^ 2 ≤ p * H ^ 2 := by
        calc (p * H) ^ 2 = p ^ 2 * H ^ 2 := by ring
          _ ≤ p * H ^ 2 := mul_le_mul_of_nonneg_right hp_sq (sq_nonneg H)
      have hph2 : 0 ≤ p * H ^ 2 := mul_nonneg hp0 (sq_nonneg H)
      linarith
    · have hsub_nn : 0 ≤ t - p * H := sub_nonneg.mpr hpt.le
      have hsub_le : t - p * H ≤ Real.sqrt B := by linarith
      have hsub_sq : (t - p * H) ^ 2 ≤ B := by
        calc (t - p * H) ^ 2 ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ hsub_nn hsub_le 2
          _ = B := Real.sq_sqrt hB
      have halg : 3 * t ^ 2 ≤ 4 * (p * H ^ 2 + (t - p * H) ^ 2) := by
        rcases le_or_gt (2 * t) H with h2t | h2t
        · have h1 : 0 ≤ 4 * p * H * (H - 2 * t) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) hH) (sub_nonneg.mpr h2t)
          nlinarith [sq_nonneg (2 * p * H)]
        · have h3t : 0 ≤ 3 * t - H := by linarith
          have hHt : 0 ≤ H - t := sub_nonneg.mpr ht_le_H
          have hprod : 0 ≤ (H - t) * (3 * t - H) := mul_nonneg hHt h3t
          have hid : 4 * (p * H ^ 2 + (t - p * H) ^ 2) - 3 * t ^ 2 =
              (2 * p * H + H - 2 * t) ^ 2 + (H - t) * (3 * t - H) := by ring
          nlinarith [sq_nonneg (2 * p * H + H - 2 * t)]
      linarith
  exact Real.le_sqrt_of_sq_le ht_sq_le

end SharpScalarRepair

/-! ### 2. Repaired Conditional One-Episode Upper Bound -/

section RepairedConditionalBound

private lemma condDistrib_coord_ae_eq_of_augHist
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    condDistrib (θHat ℓ h) (augHistMap s a π Vhat ℓ.castSucc) P =ᵐ[
      P.map (augHistMap s a π Vhat ℓ.castSucc)]
      condDistrib (θStar h) (augHistMap s a π Vhat ℓ.castSucc) P := by
  let H_map := augHistMap s a π Vhat ℓ.castSucc
  have hH : Measurable H_map := measurable_augHistMap hPSRL ℓ.castSucc
  have hθHat_m : Measurable (fun ω j ↦ θHat ℓ j ω) :=
    measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ)
  have hθStar_m : Measurable (fun ω j ↦ θStar j ω) :=
    measurable_pi_iff.mpr hPSRL.measurable_θStar
  have hp_meas : Measurable (fun f : Fin H → EuclideanSpace ℝ (Fin d) ↦ f h) :=
    measurable_pi_apply h
  have h1 := condDistrib_comp (μ := P) hH.aemeasurable hθHat_m.aemeasurable hp_meas
  have h2 := condDistrib_comp (μ := P) hH.aemeasurable hθStar_m.aemeasurable hp_meas
  have h3 := condDistrib_θHat_eq_θStar_augHist hPSRL ℓ
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change condDistrib ((fun f : Fin H → EuclideanSpace ℝ (Fin d) ↦ f h) ∘
      (fun ω j ↦ θHat ℓ j ω)) H_map P x =
    condDistrib ((fun f : Fin H → EuclideanSpace ℝ (Fin d) ↦ f h) ∘
      (fun ω j ↦ θStar j ω)) H_map P x
  rw [hx1, hx2, Kernel.map_apply _ hp_meas, Kernel.map_apply _ hp_meas, hx3]

private lemma identDistrib_θHat_θStar_of_PSRL
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    IdentDistrib (θHat ℓ h) (θStar h) P P := by
  refine ⟨(hPSRL.measurable_θHat ℓ h).aemeasurable, (hPSRL.measurable_θStar h).aemeasurable, ?_⟩
  let H_map := augHistMap s a π Vhat ℓ.castSucc
  have hH : Measurable H_map := measurable_augHistMap hPSRL ℓ.castSucc
  have hcd := condDistrib_coord_ae_eq_of_augHist hPSRL ℓ h
  refine Measure.ext fun u hu ↦ ?_
  rw [Measure.map_apply (hPSRL.measurable_θHat ℓ h) hu,
    Measure.map_apply (hPSRL.measurable_θStar h) hu]
  have hc1 := condDistrib_ae_eq_condExp (μ := P) hH (hPSRL.measurable_θHat ℓ h) hu
  have hc2 := condDistrib_ae_eq_condExp (μ := P) hH (hPSRL.measurable_θStar h) hu
  have hae : P[((θHat ℓ h) ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap H_map inferInstance] =ᵐ[P]
      P[((θStar h) ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap H_map inferInstance] := by
    filter_upwards [hc1, hc2, ae_of_ae_map hH.aemeasurable hcd] with ω h1 h2 h3
    rw [← h1, ← h2, h3]
  have hint : ∫ ω, P[((θHat ℓ h) ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap H_map inferInstance] ω ∂P =
      ∫ ω, P[((θStar h) ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap H_map inferInstance] ω ∂P := integral_congr_ae hae
  rw [integral_condExp hH.comap_le, integral_condExp hH.comap_le] at hint
  simp only [integral_indicator_const _ ((hPSRL.measurable_θHat ℓ h) hu),
    integral_indicator_const _ ((hPSRL.measurable_θStar h) hu),
    smul_eq_mul, mul_one, measureReal_def] at hint
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hint

private lemma measurable_valueCorFeatHist
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    Measurable (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) := by
  have hV_uncurry :
      Measurable (Function.uncurry fun ω s' ↦ evalVal (Vhat ℓ h.castSucc.succ ω) s') := by
    have heq : (Function.uncurry fun ω s' ↦ evalVal (Vhat ℓ h.castSucc.succ ω) s') =
        (fun q : 𝒱 × S ↦ evalVal q.1 q.2) ∘
          (Prod.map (Vhat ℓ h.castSucc.succ) id) := rfl
    rw [heq]
    exact hPSRL.measurable_evalVal.comp ((hPSRL.measurable_Vhat ℓ h.castSucc.succ).prodMap
      measurable_id)
  change Measurable (fun ω ↦ valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω)
  simp_rw [valueCorFeatHist_def]
  exact measurable_valueCorFeat_param ν φ hPSRL.measurable_φ h
    (hPSRL.measurable_s ℓ h.castSucc) (hPSRL.measurable_a ℓ h) hV_uncurry

private lemma norm_valueCorFeatHist_le
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ) (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    ‖valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω‖ ≤ (H : ℝ) := by
  have hV_meas : Measurable (fun s' ↦ evalVal (Vhat ℓ h.castSucc.succ ω) s') :=
    hPSRL.measurable_evalVal.comp (measurable_const.prodMk measurable_id)
  have hV_Icc : ∀ s', evalVal (Vhat ℓ h.castSucc.succ ω) s' ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
    intro s'
    rw [hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω s']
    exact valFun_mem_Icc _ _ _ s'
  exact norm_valueCorFeat_le_of_mem_Icc ν φ hfeat h (s ℓ h.castSucc ω) (a ℓ h ω)
    (Nat.cast_nonneg H) hV_meas hV_Icc

private lemma inner_θHat_valueCorFeatHist_mem_Icc
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) (ω' ω₀ : Ω) :
    ⟪θHat ℓ h ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω₀⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  let V₀ : S → ℝ := fun s' ↦ evalVal (Vhat ℓ h.castSucc.succ ω₀) s'
  have hV₀_meas : Measurable V₀ :=
    hPSRL.measurable_evalVal.comp (measurable_const.prodMk measurable_id)
  have hV₀_Icc : ∀ s', V₀ s' ∈ Set.Icc (0 : ℝ) (H : ℝ) := fun s' ↦ by
    dsimp [V₀]
    rw [hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω₀ s']
    exact valFun_mem_Icc _ _ _ s'
  have hV₀_bdd : ∃ C : ℝ, ∀ s', |V₀ s'| ≤ C :=
    ⟨(H : ℝ), fun s' ↦ abs_le.mpr ⟨by linarith [(hV₀_Icc s').1], (hV₀_Icc s').2⟩⟩
  have hlin := hPSRL.isLinearMixtureKernel_θHat ℓ ω' h (s ℓ h.castSucc ω₀) (a ℓ h ω₀) V₀
    hV₀_meas hV₀_bdd
  rw [valueCorFeatHist_def, ← hlin]
  exact kernelOp_mem_Icc (M_lin (fun j ↦ θHat ℓ j ω')) h (s ℓ h.castSucc ω₀) (a ℓ h ω₀)
    hV₀_Icc

private lemma abs_inner_θHat_sub_condExp_le_ae
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hθHat_int : ∀ ℓ h, Integrable (θHat ℓ h) P) (ℓ : Fin L) (h : Fin H) :
    ∀ᵐ ω ∂P,
      |⟪θHat ℓ h ω - P[θHat ℓ h | augHist s a π Vhat ℓ.castSucc] ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫_ℝ| ≤ (H : ℝ) := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  have hm_le : mFun () ≤ m₀ := hPSRL.augHist_le ℓ.castSucc
  have hpt : ∀ x ∈ Set.range X,
      ∀ᵐ ω ∂P, ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
    rintro x ⟨ω₀, rfl⟩
    have hmem : ∀ ω', ⟪θHat ℓ h ω', X ω₀⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) :=
      fun ω' ↦ inner_θHat_valueCorFeatHist_mem_Icc hPSRL ℓ h ω' ω₀
    have heq : (fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ) = (innerSL ℝ (X ω₀)) ∘ (θHat ℓ h) := by
      ext ω'
      simp [real_inner_comm]
    have hint_in : Integrable (fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ) P := by
      rw [heq]
      exact (innerSL ℝ (X ω₀)).integrable_comp (hθHat_int ℓ h)
    have hcomm : (fun ω ↦ ⟪P[θHat ℓ h | mFun ()] ω, X ω₀⟫_ℝ) =ᵐ[P]
        P[fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ | mFun ()] := by
      rw [heq]
      filter_upwards [(innerSL ℝ (X ω₀)).comp_condExp_comm (m := mFun ()) (hθHat_int ℓ h)] with
        ω hω
      simpa only [Function.comp_apply, innerSL_apply_apply, real_inner_comm] using hω
    have h0 : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ | mFun ()] :=
      condExp_nonneg (Eventually.of_forall fun ω' ↦ (hmem ω').1)
    have hH : P[fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ | mFun ()] ≤ᵐ[P] fun _ ↦ (H : ℝ) := by
      refine (condExp_mono (m := mFun ()) hint_in (integrable_const (H : ℝ))
        (Eventually.of_forall fun ω' ↦ (hmem ω').2)).trans ?_
      rw [condExp_const hm_le (H : ℝ)]
    filter_upwards [hcomm, h0, hH] with ω hc hlo hhi
    rw [hc]
    exact ⟨hlo, hhi⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range X)
  let D : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' D₀
  have hD_count : D.Countable := hD₀_count.image Subtype.val
  have hD_sub : D ⊆ Set.range X := by
    rintro _ ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hrange_sub : Set.range X ⊆ closure D := by
    intro y hy
    have hmem : (⟨y, hy⟩ : Set.range X) ∈ closure D₀ :=
      hD₀_dense.closure_eq ▸ Set.mem_univ _
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨y, hy⟩, hmem, rfl⟩
  have hD_ae : ∀ᵐ ω ∂P, ∀ x ∈ D, ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
    rw [ae_ball_iff hD_count]
    intro x hxD
    exact hpt x (hD_sub hxD)
  filter_upwards [hD_ae] with ω hω
  have hclosed :
      IsClosed {x : EuclideanSpace ℝ (Fin d) |
        ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ)} :=
    isClosed_Icc.preimage (continuous_const.inner continuous_id)
  have hX_mem : X ω ∈
      {x : EuclideanSpace ℝ (Fin d) |
        ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ)} :=
    (hclosed.closure_subset_iff.mpr hω) (hrange_sub ⟨ω, rfl⟩)
  have hhat_mem : ⟪θHat ℓ h ω, X ω⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) :=
    inner_θHat_valueCorFeatHist_mem_Icc hPSRL ℓ h ω ω
  rw [inner_sub_left]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hhat_mem.2, hX_mem.1], by linarith [hX_mem.2, hhat_mem.1]⟩

private lemma inner_θStar_valueCorFeatHist_mem_Icc
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) (ω' ω₀ : Ω) :
    ⟪θStar h ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω₀⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  let V₀ : S → ℝ := fun s' ↦ evalVal (Vhat ℓ h.castSucc.succ ω₀) s'
  have hV₀_meas : Measurable V₀ :=
    hPSRL.measurable_evalVal.comp (measurable_const.prodMk measurable_id)
  have hV₀_Icc : ∀ s', V₀ s' ∈ Set.Icc (0 : ℝ) (H : ℝ) := fun s' ↦ by
    dsimp [V₀]
    rw [hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω₀ s']
    exact valFun_mem_Icc _ _ _ s'
  have hV₀_bdd : ∃ C : ℝ, ∀ s', |V₀ s'| ≤ C :=
    ⟨(H : ℝ), fun s' ↦ abs_le.mpr ⟨by linarith [(hV₀_Icc s').1], (hV₀_Icc s').2⟩⟩
  have hlin := hPSRL.isLinearMixtureKernel_θStar ω' h (s ℓ h.castSucc ω₀) (a ℓ h ω₀) V₀
    hV₀_meas hV₀_bdd
  rw [valueCorFeatHist_def, ← hlin]
  exact kernelOp_mem_Icc (M_lin (fun j ↦ θStar j ω')) h (s ℓ h.castSucc ω₀) (a ℓ h ω₀)
    hV₀_Icc

private lemma abs_inner_θHat_sub_θStar_le_ae
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    ∀ᵐ ω ∂P,
      |⟪θHat ℓ h ω - θStar h ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫_ℝ| ≤ (H : ℝ) := by
  refine Eventually.of_forall fun ω ↦ ?_
  have hhat := inner_θHat_valueCorFeatHist_mem_Icc hPSRL ℓ h ω ω
  have hstar := inner_θStar_valueCorFeatHist_mem_Icc hPSRL ℓ h ω ω
  rw [inner_sub_left]
  exact abs_sub_le_iff.mpr ⟨by linarith [hhat.2, hstar.1], by linarith [hstar.2, hhat.1]⟩

private lemma clipped_decoupling_diff_scalar {H p B M : ℝ}
    (hH : 0 ≤ H) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : 0 ≤ B)
    (hM : 2 * p * H ^ 2 + B ≤ M) :
    min H (p * H + Real.sqrt B) ≤ Real.sqrt M := by
  set t : ℝ := min H (p * H + Real.sqrt B)
  have ht_nn : 0 ≤ t := le_min hH (add_nonneg (mul_nonneg hp0 hH) (Real.sqrt_nonneg B))
  have ht_le_H : t ≤ H := min_le_left _ _
  have ht_le_sum : t ≤ p * H + Real.sqrt B := min_le_right _ _
  have ht_sq_le : t ^ 2 ≤ M := by
    rcases le_or_gt t (p * H) with htp | hpt
    · have hp_sq : p ^ 2 ≤ p := by nlinarith
      have htsq : t ^ 2 ≤ (p * H) ^ 2 := pow_le_pow_left₀ ht_nn htp 2
      have h1 : (p * H) ^ 2 ≤ p * H ^ 2 := by
        calc (p * H) ^ 2 = p ^ 2 * H ^ 2 := by ring
          _ ≤ p * H ^ 2 := mul_le_mul_of_nonneg_right hp_sq (sq_nonneg H)
      have hph2 : 0 ≤ p * H ^ 2 := mul_nonneg hp0 (sq_nonneg H)
      linarith
    · have hsub_nn : 0 ≤ t - p * H := sub_nonneg.mpr hpt.le
      have hsub_le : t - p * H ≤ Real.sqrt B := by linarith
      have hsub_sq : (t - p * H) ^ 2 ≤ B := by
        calc (t - p * H) ^ 2 ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ hsub_nn hsub_le 2
          _ = B := Real.sq_sqrt hB
      have hdiff : 0 ≤ 2 * p * H * (H - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) hH) (sub_nonneg.mpr ht_le_H)
      nlinarith [sq_nonneg (p * H)]
  exact Real.le_sqrt_of_sq_le ht_sq_le

private lemma postCov_quad_props
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (ℓ : Fin L) (h : Fin H) :
    let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
    let Γ := postCov P θStar s a π Vhat ℓ.castSucc h
    let Q : Ω → ℝ := fun ω' ↦ (X ω').ofLp ⬝ᵥ ((Γ ω').mulVec (X ω').ofLp)
    Measurable Q ∧ Integrable Q P ∧ (∀ᵐ ω' ∂P, 0 ≤ Q ω') := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  let Γ := postCov P θStar s a π Vhat ℓ.castSucc h
  let Q : Ω → ℝ := fun ω' ↦ (X ω').ofLp ⬝ᵥ ((Γ ω').mulVec (X ω').ofLp)
  have hm_le : mFun () ≤ m₀ := hPSRL.augHist_le ℓ.castSucc
  have hX_meas : Measurable X := measurable_valueCorFeatHist hPSRL ℓ h
  have hX_bdd : ∀ ω', ‖X ω'‖ ≤ (H : ℝ) := norm_valueCorFeatHist_le hPSRL hfeat ℓ h
  have hΓ_meas : Measurable Γ :=
    (measurable_condCovMatrix P (mFun ()) (θStar h) (θStar h)).mono hm_le le_rfl
  have hΓ_int : ∀ i j : Fin d, Integrable (fun ω' ↦ Γ ω' i j) P := fun i j ↦ by
    change Integrable (fun ω' ↦ condCovMatrix P (mFun ()) (θStar h) (θStar h) ω' i j) P
    simp_rw [condCovMatrix_apply]
    exact integrable_condExp
  have hΓ_psd : ∀ᵐ ω' ∂P, (Γ ω').PosSemidef :=
    posSemidef_condCovMatrix_ae (m := mFun ()) (hθ_lp h)
  have hQ_meas : Measurable Q := by
    have hsum : Q = fun ω' ↦ ∑ i : Fin d, ∑ j : Fin d, X ω' i * (Γ ω' i j * X ω' j) := by
      ext ω'
      simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hX_meas).mul
        (((Matrix.measurable_apply (i := i) (j := j)).comp hΓ_meas).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hX_meas))
  have hQ_int : Integrable Q P := by
    have hsum : Q = fun ω' ↦ ∑ p : Fin d × Fin d, (X ω' p.1 * X ω' p.2) * Γ ω' p.1 p.2 := by
      ext ω'
      simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    refine integrable_finsetSum _ fun p _ ↦ ?_
    refine (hΓ_int p.1 p.2).norm.const_mul ((H : ℝ) ^ 2) |>.mono' ?_ ?_
    · exact ((((EuclideanSpace.proj (𝕜 := ℝ) p.1).measurable.comp hX_meas).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable.comp hX_meas)).mul
        ((Matrix.measurable_apply (i := p.1) (j := p.2)).comp hΓ_meas)).aestronglyMeasurable
    · filter_upwards with ω'
      have hcoord (k : Fin d) : |X ω' k| ≤ (H : ℝ) := by
        have h1 : ‖X ω' k‖ ≤ ‖X ω'‖ := PiLp.norm_apply_le (X ω') k
        exact (Real.norm_eq_abs _ ▸ h1).trans (hX_bdd ω')
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |X ω' p.1| * |X ω' p.2| * |Γ ω' p.1 p.2|
          ≤ (H : ℝ) * (H : ℝ) * |Γ ω' p.1 p.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hcoord p.1) (hcoord p.2) (abs_nonneg _) (Nat.cast_nonneg H))
              (abs_nonneg _)
        _ = (H : ℝ) ^ 2 * ‖Γ ω' p.1 p.2‖ := by rw [sq, Real.norm_eq_abs]
  have hQ_nonneg : ∀ᵐ ω' ∂P, 0 ≤ Q ω' := by
    filter_upwards [hΓ_psd] with ω' hpsd
    simpa only [Q, star_trivial] using hpsd.dotProduct_mulVec_nonneg (X ω').ofLp
  exact ⟨hQ_meas, hQ_int, hQ_nonneg⟩

private lemma clippedStageStdSq_props
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    {σMin : ℝ}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hσ_pos : 0 < σMin) (hσ_lb : (H : ℝ) / Real.sqrt d ≤ σMin)
    (ℓ : Fin L) (h : Fin H) :
    let σ₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h
    Measurable σ₂ ∧ Integrable σ₂ P ∧ (∀ ω', 0 < σ₂ ω') ∧
      (∀ ω', (H : ℝ) ^ 2 / (d : ℝ) ≤ σ₂ ω') := by
  let σ₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h
  have hσ₂_meas : Measurable σ₂ := by
    have hm_st := hPSRL.stageHist_le ℓ h.castSucc
    have hsm : StronglyMeasurable[stageHist s a π Vhat ℓ h.castSucc]
        (P[stageVar P θStar evalVal Vhat π s a ℓ h | stageHist s a π Vhat ℓ h.castSucc]) :=
      stronglyMeasurable_condExp
    exact (hsm.measurable.mono hm_st le_rfl).max measurable_const
  have hσ₂_int : Integrable σ₂ P := by
    have hint_ce : Integrable
        (P[stageVar P θStar evalVal Vhat π s a ℓ h | stageHist s a π Vhat ℓ h.castSucc]) P :=
      integrable_condExp
    refine (hint_ce.norm.add (integrable_const (σMin ^ 2))).mono' hσ₂_meas.aestronglyMeasurable ?_
    filter_upwards with ω'
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [σ₂]
    rw [clippedStageStdSq_def]
    simp only [Pi.add_apply, Real.norm_eq_abs]
    set v : ℝ :=
      P[stageVar P θStar evalVal Vhat π s a ℓ h | stageHist s a π Vhat ℓ h.castSucc] ω'
    have h3 : 0 ≤ σMin ^ 2 := sq_nonneg σMin
    constructor
    · exact le_trans (by linarith [neg_abs_le v, h3]) (le_max_left v (σMin ^ 2))
    · exact max_le (by linarith [le_abs_self v, h3]) (by linarith [abs_nonneg v])
  have hσ₂_pos : ∀ ω', 0 < σ₂ ω' := fun ω' ↦
    lt_of_lt_of_le (sq_pos_of_pos hσ_pos) (le_max_right _ _)
  have hσ₂_lb : ∀ ω', (H : ℝ) ^ 2 / (d : ℝ) ≤ σ₂ ω' := fun ω' ↦ by
    have hdiv : ((H : ℝ) / Real.sqrt d) ^ 2 ≤ σMin ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg H) (Real.sqrt_nonneg d)) hσ_lb 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hdiv
    exact hdiv.trans (le_max_right _ _)
  exact ⟨hσ₂_meas, hσ₂_int, hσ₂_pos, hσ₂_lb⟩

private lemma one_episode_clipped_decoupling_of_bound
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    {σMin c factor : ℝ}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hσ_pos : 0 < σMin) (hd : 0 < d) (hσ_lb : (H : ℝ) / Real.sqrt d ≤ σMin)
    (ℓ : Fin L) (h : Fin H)
    {Δ : Ω → ℝ} (hΔ_nn : ∀ ω', 0 ≤ Δ ω') (hΔ_int : Integrable Δ P)
    (hΔ_le_H : ∀ᵐ ω' ∂P, Δ ω' ≤ (H : ℝ))
    (h_dec : ∀ (E : Set Ω), MeasurableSet E →
      Integrable (fun ω' ↦ (Eᶜ.indicator (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) ω').ofLp ⬝ᵥ
        ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
          (Eᶜ.indicator (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) ω').ofLp)) P →
      ∀ᵐ ω ∂P, P[Eᶜ.indicator Δ | augHist s a π Vhat ℓ.castSucc] ω ^ 2 ≤
        c * (d : ℝ) *
          P[fun ω' ↦ (Eᶜ.indicator (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) ω').ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
              (Eᶜ.indicator (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) ω').ofLp) |
            augHist s a π Vhat ℓ.castSucc] ω)
    (h_scalar : ∀ {p B M : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ B → p * (H : ℝ) ^ 2 + B ≤ M →
      min (H : ℝ) (p * (H : ℝ) + Real.sqrt (c * B)) ≤ Real.sqrt (factor * M)) :
    P[Δ | augHist s a π Vhat ℓ.castSucc] ≤ᵐ[P]
      fun ω ↦ Real.sqrt (factor * (d : ℝ) *
        P[fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω' *
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
          augHist s a π Vhat ℓ.castSucc] ω) := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  let Γ := postCov P θStar s a π Vhat ℓ.castSucc h
  let σ₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h
  let Q : Ω → ℝ := fun ω' ↦ (X ω').ofLp ⬝ᵥ ((Γ ω').mulVec (X ω').ofLp)
  have hm_le : mFun () ≤ m₀ := hPSRL.augHist_le ℓ.castSucc
  obtain ⟨hQ_meas, hQ_int, hQ_nonneg⟩ := postCov_quad_props hPSRL hfeat hθ_lp ℓ h
  obtain ⟨hσ₂_meas, hσ₂_int, hσ₂_pos, hσ₂_lb⟩ :=
    clippedStageStdSq_props hPSRL hσ_pos hσ_lb ℓ h
  let E : Set Ω := {ω' : Ω | σ₂ ω' < Q ω'}
  have hE_meas : MeasurableSet E := measurableSet_lt hσ₂_meas hQ_meas
  let φc : Ω → EuclideanSpace ℝ (Fin d) := Eᶜ.indicator X
  have hφc_quad_eq :
      (fun ω' ↦ (φc ω').ofLp ⬝ᵥ ((Γ ω').mulVec (φc ω').ofLp)) = Eᶜ.indicator Q := by
    ext ω'
    by_cases hω' : ω' ∈ Eᶜ
    · simp [φc, Q, Set.indicator_of_mem hω']
    · simp [φc, Q, Set.indicator_of_notMem hω']
  have hφc_quad_int :
      Integrable (fun ω' ↦ (φc ω').ofLp ⬝ᵥ ((Γ ω').mulVec (φc ω').ofLp)) P := by
    rw [hφc_quad_eq]
    exact hQ_int.indicator hE_meas.compl
  have h_dec' := h_dec E hE_meas hφc_quad_int
  rw [hφc_quad_eq] at h_dec'
  let W : Ω → ℝ := fun ω' ↦ σ₂ ω' * min 1 (Q ω' / σ₂ ω')
  have hW_meas : Measurable W := hσ₂_meas.mul (measurable_const.min (hQ_meas.div hσ₂_meas))
  have hW_bounds : ∀ᵐ ω' ∂P, 0 ≤ W ω' ∧ W ω' ≤ σ₂ ω' := by
    filter_upwards [hQ_nonneg] with ω' hQω
    have hσp := hσ₂_pos ω'
    exact ⟨mul_nonneg hσp.le (le_min zero_le_one (div_nonneg hQω hσp.le)),
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hσp.le).trans_eq (mul_one _)⟩
  have hW_int : Integrable W P := by
    refine hσ₂_int.mono' hW_meas.aestronglyMeasurable ?_
    filter_upwards [hW_bounds] with ω' ⟨hlo, hhi⟩
    rw [Real.norm_of_nonneg hlo]
    exact hhi
  have hEc_Q_eq_W : Eᶜ.indicator Q =ᵐ[P] Eᶜ.indicator W := by
    filter_upwards [hQ_nonneg] with ω' hQω
    by_cases hω' : ω' ∈ Eᶜ
    · have hle : Q ω' ≤ σ₂ ω' := by simpa [E, Set.mem_compl_iff, not_lt] using hω'
      have hσp := hσ₂_pos ω'
      rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω']
      dsimp [W]
      rw [min_eq_right ((div_le_one hσp).mpr hle), mul_div_cancel₀ _ hσp.ne']
    · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω']
  have hE_H2_le_W :
      E.indicator (fun _ ↦ (H : ℝ) ^ 2) ≤ᵐ[P] fun ω' ↦ (d : ℝ) * E.indicator W ω' := by
    refine Eventually.of_forall fun ω' ↦ ?_
    dsimp only
    by_cases hω' : ω' ∈ E
    · have hσp := hσ₂_pos ω'
      rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω']
      dsimp [W]
      rw [min_eq_left ((one_le_div hσp).mpr hω'.le), mul_one]
      exact (div_le_iff₀' (Nat.cast_pos.mpr hd)).mp (hσ₂_lb ω')
    · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω', mul_zero]
  have hEΔ_le : E.indicator Δ ≤ᵐ[P] E.indicator (fun _ ↦ (H : ℝ)) := by
    filter_upwards [hΔ_le_H] with ω' hω'
    exact Set.indicator_le_indicator' (fun _ ↦ hω')
  have hce_Δ_split :
      P[Δ | mFun ()] =ᵐ[P] P[E.indicator Δ | mFun ()] + P[Eᶜ.indicator Δ | mFun ()] := by
    have hsum : Δ = E.indicator Δ + Eᶜ.indicator Δ := by
      ext ω'; by_cases hω' : ω' ∈ E <;> simp [hω']
    conv_lhs => rw [hsum]
    exact condExp_add (hΔ_int.indicator hE_meas) (hΔ_int.indicator hE_meas.compl) (mFun ())
  have hce_EΔ_le :
      P[E.indicator Δ | mFun ()] ≤ᵐ[P]
        fun ω ↦ P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω * (H : ℝ) := by
    have hsm : E.indicator (fun _ ↦ (H : ℝ)) = (H : ℝ) • E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases hω' : ω' ∈ E <;> simp [hω']
    have hm1 := condExp_mono (m := mFun ()) (hΔ_int.indicator hE_meas)
      ((integrable_const (H : ℝ)).indicator hE_meas) hEΔ_le
    rw [hsm] at hm1
    filter_upwards [hm1,
      condExp_smul (μ := P) (H : ℝ) (E.indicator (fun _ ↦ (1 : ℝ))) (mFun ())] with ω h1 h2
    calc P[E.indicator Δ | mFun ()] ω
        ≤ P[(H : ℝ) • E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω := h1
      _ = (H : ℝ) * P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω := h2
      _ = P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω * (H : ℝ) := mul_comm _ _
  have hce_Δ_le_H : P[Δ | mFun ()] ≤ᵐ[P] fun _ ↦ (H : ℝ) := by
    refine (condExp_mono hΔ_int (integrable_const (H : ℝ)) hΔ_le_H).trans ?_
    rw [condExp_const hm_le (H : ℝ)]
  have hce_Δ_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[Δ | mFun ()] :=
    condExp_nonneg (Eventually.of_forall hΔ_nn)
  have hce_EcΔ_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[Eᶜ.indicator Δ | mFun ()] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ hΔ_nn _) ω')
  have hp0 : (0 : Ω → ℝ) ≤ᵐ[P] P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω')
  have hp1 : P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    refine (condExp_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
      (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω' ↦ ?_)).trans ?_
    · by_cases hω' : ω' ∈ E <;> simp [hω']
    · rw [condExp_const hm_le (1 : ℝ)]
  have hce_H2_le :
      (fun ω ↦ P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω * (H : ℝ) ^ 2) ≤ᵐ[P]
        fun ω ↦ (d : ℝ) * P[E.indicator W | mFun ()] ω := by
    have hsm : E.indicator (fun _ ↦ (H : ℝ) ^ 2) =
        ((H : ℝ) ^ 2) • E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases hω' : ω' ∈ E <;> simp [hω']
    have hmono := condExp_mono (m := mFun ()) ((integrable_const ((H : ℝ) ^ 2)).indicator hE_meas)
      ((hW_int.indicator hE_meas).const_mul (d : ℝ)) hE_H2_le_W
    rw [hsm] at hmono
    filter_upwards [hmono,
      condExp_smul (μ := P) ((H : ℝ) ^ 2) (E.indicator (fun _ ↦ (1 : ℝ))) (mFun ()),
      condExp_smul (μ := P) (d : ℝ) (E.indicator W) (mFun ())] with ω h1 h2 h3
    calc P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω * (H : ℝ) ^ 2
        = (H : ℝ) ^ 2 * P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω := mul_comm _ _
      _ = P[(H : ℝ) ^ 2 • E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω := h2.symm
      _ ≤ P[(d : ℝ) • E.indicator W | mFun ()] ω := h1
      _ = (d : ℝ) * P[E.indicator W | mFun ()] ω := h3
  have hce_EcW_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[Eᶜ.indicator W | mFun ()] := by
    refine condExp_nonneg ?_
    filter_upwards [hW_bounds] with ω' ⟨hlo, _⟩
    exact Set.indicator_nonneg (fun _ _ ↦ hlo) ω'
  have hce_W_split :
      P[E.indicator W | mFun ()] + P[Eᶜ.indicator W | mFun ()] =ᵐ[P] P[W | mFun ()] := by
    have hsum : W = E.indicator W + Eᶜ.indicator W := by
      ext ω'; by_cases hω' : ω' ∈ E <;> simp [hω']
    filter_upwards [condExp_add (hW_int.indicator hE_meas) (hW_int.indicator hE_meas.compl)
      (mFun ())] with ω hω
    rw [← hω, ← hsum]
  filter_upwards [h_dec', condExp_congr_ae hEc_Q_eq_W, hce_Δ_split, hce_EΔ_le, hce_Δ_le_H,
    hce_Δ_nn, hce_EcΔ_nn, hp0, hp1, hce_H2_le, hce_EcW_nn, hce_W_split] with
    ω hdec hQW hsplit hEΔ hΔH _hΔ0 _hEc0 hp0ω hp1ω hH2ω hEcW0 hWsplit
  set pω : ℝ := P[E.indicator (fun _ ↦ (1 : ℝ)) | mFun ()] ω
  set Bω : ℝ := (d : ℝ) * P[Eᶜ.indicator W | mFun ()] ω
  have hBω_nn : 0 ≤ Bω := mul_nonneg (Nat.cast_nonneg d) hEcW0
  have hEc_sqrt : P[Eᶜ.indicator Δ | mFun ()] ω ≤ Real.sqrt (c * Bω) := by
    have hsq : P[Eᶜ.indicator Δ | mFun ()] ω ^ 2 ≤ c * Bω := by
      calc P[Eᶜ.indicator Δ | mFun ()] ω ^ 2
          ≤ c * (d : ℝ) * P[Eᶜ.indicator Q | mFun ()] ω := hdec
        _ = c * ((d : ℝ) * P[Eᶜ.indicator W | mFun ()] ω) := by rw [hQW, mul_assoc]
    exact Real.le_sqrt_of_sq_le hsq
  have hΔ_min : P[Δ | mFun ()] ω ≤ min (H : ℝ) (pω * (H : ℝ) + Real.sqrt (c * Bω)) := by
    refine le_min hΔH ?_
    have hsp :
        P[Δ | mFun ()] ω = P[E.indicator Δ | mFun ()] ω + P[Eᶜ.indicator Δ | mFun ()] ω := hsplit
    linarith
  have hM : pω * (H : ℝ) ^ 2 + Bω ≤ (d : ℝ) * P[W | mFun ()] ω := by
    have hsumW :
        P[E.indicator W | mFun ()] ω + P[Eᶜ.indicator W | mFun ()] ω = P[W | mFun ()] ω := hWsplit
    calc pω * (H : ℝ) ^ 2 + Bω
        ≤ (d : ℝ) * P[E.indicator W | mFun ()] ω + (d : ℝ) * P[Eᶜ.indicator W | mFun ()] ω :=
          add_le_add hH2ω le_rfl
      _ = (d : ℝ) * (P[E.indicator W | mFun ()] ω + P[Eᶜ.indicator W | mFun ()] ω) := by ring
      _ = (d : ℝ) * P[W | mFun ()] ω := by rw [hsumW]
  have hsc := h_scalar hp0ω hp1ω hBω_nn hM
  calc P[Δ | mFun ()] ω
      ≤ min (H : ℝ) (pω * (H : ℝ) + Real.sqrt (c * Bω)) := hΔ_min
    _ ≤ Real.sqrt (factor * ((d : ℝ) * P[W | mFun ()] ω)) := hsc
    _ = Real.sqrt (factor * (d : ℝ) * P[W | mFun ()] ω) := by ring_nf

/-- **Repaired conditional one-episode decoupling bound** (,
`sections/regret_decompose.tex:157-161`): under `IsLinearMixturePSRL`, `AsmpFeature`,
square-integrable `θStar`, `0 < σMin`, and `(H : ℝ) / √d ≤ σMin` (or `(H : ℝ) ≤ σMin` when
`d = 0`), the conditional inner-product error satisfies the clipped bound with sharp leading
constant `√((4 / 3) * d)`. -/
theorem one_episode_upper_bound_repaired
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    {σMin : ℝ}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hσ_pos : 0 < σMin)
    (hσ_lb : (d = 0 → (H : ℝ) ≤ σMin) ∧ (0 < d → (H : ℝ) / Real.sqrt d ≤ σMin))
    (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ |⟪θHat ℓ h ω - P[θHat ℓ h | augHist s a π Vhat ℓ.castSucc] ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫_ℝ| | augHist s a π Vhat ℓ.castSucc] ≤ᵐ[P]
      fun ω ↦ Real.sqrt ((4 / 3 : ℝ) * (d : ℝ) *
        P[fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω' *
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
          augHist s a π Vhat ℓ.castSucc] ω) := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let H_map := augHistMap s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  let Δ : Ω → ℝ := fun ω' ↦ |⟪θHat ℓ h ω' - P[θHat ℓ h | mFun ()] ω', X ω'⟫_ℝ|
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : Δ = 0 := by ext ω'; simp [Δ, PiLp.inner_apply]
    filter_upwards [condExp_congr_ae (m := mFun ()) (EventuallyEq.of_eq hzero)] with ω hω
    change P[Δ | mFun ()] ω ≤ _
    rw [hω, condExp_zero]
    simp
  have hm_eq : mFun () = MeasurableSpace.comap H_map inferInstance := augHist_def _ _ _ _ _
  have hH_meas : Measurable H_map := measurable_augHistMap hPSRL ℓ.castSucc
  have hθHat_lp : MemLp (θHat ℓ h) 2 P :=
    ((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ h).memLp_iff).mpr (hθ_lp h)
  have hθHat_int : ∀ ℓ' h', Integrable (θHat ℓ' h') P := fun ℓ' h' ↦
    (((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ' h').memLp_iff).mpr (hθ_lp h')).integrable
      one_le_two
  have hX_lp : MemLp X 2 P :=
    MemLp.of_bound (measurable_valueCorFeatHist hPSRL ℓ h).aestronglyMeasurable (H : ℝ)
      (Eventually.of_forall (norm_valueCorFeatHist_le hPSRL hfeat ℓ h))
  have hΔ_int : Integrable Δ P := by
    have hsub := hθHat_lp.sub (hθHat_lp.condExp (m := mFun ()) one_le_two)
    refine (hsub.norm.integrable_mul hX_lp.norm).mono' ?_ ?_
    · exact (continuous_abs.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable
          (hsub.aestronglyMeasurable.prodMk hX_lp.aestronglyMeasurable)))
    · filter_upwards with ω'
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_real_inner_le_norm _ _
  refine one_episode_clipped_decoupling_of_bound (c := 1) (factor := 4 / 3)
    hPSRL hfeat hθ_lp hσ_pos hd (hσ_lb.2 hd) ℓ h (fun _ ↦ abs_nonneg _) hΔ_int
    (abs_inner_θHat_sub_condExp_le_ae hPSRL hθHat_int ℓ h) ?_ ?_
  · intro E hE_meas hquad_int
    have h_dec := condExp_linear_decoupling_centered hH_meas (hθ_lp h) hθHat_lp
      (hX_lp.indicator hE_meas.compl.nullMeasurableSet)
      (condDistrib_coord_ae_eq_of_augHist hPSRL ℓ h) (hm_eq ▸ hquad_int)
    dsimp only at h_dec
    rw [← hm_eq] at h_dec
    have hφc_lhs_eq :
        (fun ω' ↦ |⟪θHat ℓ h ω' - P[θHat ℓ h | mFun ()] ω', Eᶜ.indicator X ω'⟫_ℝ|) =
          Eᶜ.indicator Δ := by
      ext ω'
      by_cases hω' : ω' ∈ Eᶜ <;> simp [Δ, Set.indicator_of_mem, Set.indicator_of_notMem, hω']
    change ∀ᵐ ω ∂P,
      P[fun ω' ↦ |⟪θHat ℓ h ω' - P[θHat ℓ h | mFun ()] ω', Eᶜ.indicator X ω'⟫_ℝ| |
          mFun ()] ω ^ 2 ≤
        (d : ℝ) * P[fun ω' ↦ (Eᶜ.indicator X ω').ofLp ⬝ᵥ
          ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
            (Eᶜ.indicator X ω').ofLp) | mFun ()] ω at h_dec
    rw [hφc_lhs_eq] at h_dec
    simpa only [one_mul] using h_dec
  · intro p B M hp0 hp1 hB hM
    simpa only [one_mul] using
      sharp_clipped_decoupling_scalar (Nat.cast_nonneg H) hp0 hp1 hB hM

/-- **Uncentered conditional one-episode decoupling bound**
(, `sections/regret_decompose.tex:163`): under
`IsLinearMixturePSRL`, `AsmpFeature`, square-integrable `θStar`, `0 < σMin`, and
`(H : ℝ) / √d ≤ σMin` (or `(H : ℝ) ≤ σMin` when `d = 0`), without requiring
`AsmpMutualIndependence`, the conditional uncentered inner-product error satisfies the clipped
bound with leading constant `√(2 * d)`. -/
theorem one_episode_upper_bound_abs
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    {σMin : ℝ}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hσ_pos : 0 < σMin)
    (hσ_lb : (d = 0 → (H : ℝ) ≤ σMin) ∧ (0 < d → (H : ℝ) / Real.sqrt d ≤ σMin))
    (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ |⟪θHat ℓ h ω - θStar h ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫_ℝ| | augHist s a π Vhat ℓ.castSucc] ≤ᵐ[P]
      fun ω ↦ Real.sqrt (2 * (d : ℝ) *
        P[fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω' *
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
          augHist s a π Vhat ℓ.castSucc] ω) := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let H_map := augHistMap s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  let Δ : Ω → ℝ := fun ω' ↦ |⟪θHat ℓ h ω' - θStar h ω', X ω'⟫_ℝ|
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : Δ = 0 := by ext ω'; simp [Δ, PiLp.inner_apply]
    filter_upwards [condExp_congr_ae (m := mFun ()) (EventuallyEq.of_eq hzero)] with ω hω
    change P[Δ | mFun ()] ω ≤ _
    rw [hω, condExp_zero]
    simp
  have hm_eq : mFun () = MeasurableSpace.comap H_map inferInstance := augHist_def _ _ _ _ _
  have hH_meas : Measurable H_map := measurable_augHistMap hPSRL ℓ.castSucc
  have hθHat_lp : MemLp (θHat ℓ h) 2 P :=
    ((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ h).memLp_iff).mpr (hθ_lp h)
  have hX_lp : MemLp X 2 P :=
    MemLp.of_bound (measurable_valueCorFeatHist hPSRL ℓ h).aestronglyMeasurable (H : ℝ)
      (Eventually.of_forall (norm_valueCorFeatHist_le hPSRL hfeat ℓ h))
  have hΔ_int : Integrable Δ P := by
    have hsub := hθHat_lp.sub (hθ_lp h)
    refine (hsub.norm.integrable_mul hX_lp.norm).mono' ?_ ?_
    · exact (continuous_abs.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable
          (hsub.aestronglyMeasurable.prodMk hX_lp.aestronglyMeasurable)))
    · filter_upwards with ω'
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_real_inner_le_norm _ _
  have h_ind_h : θHat ℓ h ⟂ᵢ[H_map, hH_meas; P] θStar h :=
    (condIndepFun_θHat_θStar_augHist hPSRL ℓ).comp (measurable_pi_apply h) (measurable_pi_apply h)
  refine one_episode_clipped_decoupling_of_bound (c := 2) (factor := 2)
    hPSRL hfeat hθ_lp hσ_pos hd (hσ_lb.2 hd) ℓ h (fun _ ↦ abs_nonneg _) hΔ_int
    (abs_inner_θHat_sub_θStar_le_ae hPSRL ℓ h) ?_ ?_
  · intro E hE_meas hquad_int
    have h_dec := condExp_linear_decoupling_diff hH_meas (hθ_lp h) hθHat_lp
      (hX_lp.indicator hE_meas.compl.nullMeasurableSet) h_ind_h
      (condDistrib_coord_ae_eq_of_augHist hPSRL ℓ h) (hm_eq ▸ hquad_int)
    dsimp only at h_dec
    rw [← hm_eq] at h_dec
    have hφc_lhs_eq :
        (fun ω' ↦ |⟪θHat ℓ h ω' - θStar h ω', Eᶜ.indicator X ω'⟫_ℝ|) = Eᶜ.indicator Δ := by
      ext ω'
      by_cases hω' : ω' ∈ Eᶜ <;> simp [Δ, Set.indicator_of_mem, Set.indicator_of_notMem, hω']
    change ∀ᵐ ω ∂P,
      P[fun ω' ↦ |⟪θHat ℓ h ω' - θStar h ω', Eᶜ.indicator X ω'⟫_ℝ| | mFun ()] ω ^ 2 ≤
        2 * (d : ℝ) * P[fun ω' ↦ (Eᶜ.indicator X ω').ofLp ⬝ᵥ
          ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
            (Eᶜ.indicator X ω').ofLp) | mFun ()] ω at h_dec
    rw [hφc_lhs_eq] at h_dec
    exact h_dec
  · intro p B M hp0 hp1 hB hM
    exact clipped_decoupling_diff_scalar (Nat.cast_nonneg H) hp0 hp1 (mul_nonneg (by norm_num) hB)
      (by linarith)

end RepairedConditionalBound

end Papers.arxiv_2403_11175

end
end
