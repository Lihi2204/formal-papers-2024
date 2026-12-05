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
public import Papers.arxiv_2403_11175.PosteriorVariance
public import Papers.arxiv_2403_11175.AnalysisTools
public import Papers.arxiv_2403_11175.CondIndep
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep
public import Papers.arxiv_2403_11175.PSRLValueDecomp
public import Papers.arxiv_2403_11175.PSRLPosteriorVar
public import Papers.arxiv_2403_11175.VarianceAnalysis

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Prior-Dependent Regret Decomposition for Linear Mixture PSRL (`arXiv:2403.11175v1`)

Lean 4 formalization with standard axioms of the quadratic posterior-covariance bound, horizon-scale
($\sigma_{\min} = H$) one-episode decoupling bound, initial-state estimation-error expectation
identity, unclipped general regret decomposition, and
horizon-scale clipped regret decomposition (, absolute and
value-gap parts) from Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling
reinforcement learning with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.quadForm_postCov_valueCorFeatHist_le_ae`: almost-sure quadratic form
  bound $X_{\ell, h}^\top \boldsymbol{\Gamma}_{\ell, h} X_{\ell, h} \le H^2$.
- `Papers.arxiv_2403_11175.one_episode_upper_bound_horizon`: conditional centered one-episode
  decoupling bound with literal factor $\sqrt{d}$ for $\sigma_{\min} = H$.
- `Papers.arxiv_2403_11175.initial_state_estErr_integral_eq`: initial-state independence
  expectation identity relating $\bar{V}^{\hat{M}_\ell}_{\pi_\ell} - \bar{V}^M_{\pi_\ell}$ and
  $\Delta_{\ell, 0}(s_{\ell, 0})$.
- `Papers.arxiv_2403_11175.prop_regret_decompose_0`: unclipped stage-`h` absolute estimation
  error bound.
- `Papers.arxiv_2403_11175.prop_regret_decompose_abs`: clipped stage-`h` absolute estimation
  error bound ( part 1, $\sigma_{\min} = H$).
- `Papers.arxiv_2403_11175.prop_regret_decompose_val`: clipped Bayesian value-gap decomposition
  ( part 2, $\sigma_{\min} = H$).

## Source correspondence

- `sections/analysis_perspective.tex`:  (lines 248–255).
- `sections/regret_decompose.tex`:  (lines 3–14),
  `\eqref{eq:initial-state-expectation}` (lines 114–122),
   (Choice 1 $\sigma_{\min} = H$, lines 157–176).

## Formalization notes

See `Papers/arxiv_2403_11175/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Local Helpers -/

section LocalHelpers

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

private lemma inner_θStar_valueCorFeatHist_mem_Icc_two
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

private lemma inner_θHat_valueCorFeatHist_mem_Icc_two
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
      fun ω' ↦ inner_θHat_valueCorFeatHist_mem_Icc_two hPSRL ℓ h ω' ω₀
    have heq : (fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ) = (innerSL ℝ (X ω₀)) ∘ (θHat ℓ h) := by
      ext ω'; simp [real_inner_comm]
    have hint_in : Integrable (fun ω' ↦ ⟪θHat ℓ h ω', X ω₀⟫_ℝ) P := by
      rw [heq]; exact (innerSL ℝ (X ω₀)).integrable_comp (hθHat_int ℓ h)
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
    rw [hc]; exact ⟨hlo, hhi⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range X)
  let D : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' D₀
  have hD_count : D.Countable := hD₀_count.image Subtype.val
  have hD_sub : D ⊆ Set.range X := by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hrange_sub : Set.range X ⊆ closure D := by
    intro y hy
    have hmem : (⟨y, hy⟩ : Set.range X) ∈ closure D₀ := hD₀_dense.closure_eq ▸ Set.mem_univ _
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨y, hy⟩, hmem, rfl⟩
  have hD_ae : ∀ᵐ ω ∂P, ∀ x ∈ D, ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
    rw [ae_ball_iff hD_count]; intro x hxD; exact hpt x (hD_sub hxD)
  filter_upwards [hD_ae] with ω hω
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) |
      ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ)} :=
    isClosed_Icc.preimage (continuous_const.inner continuous_id)
  have hX_mem : X ω ∈ {x : EuclideanSpace ℝ (Fin d) |
      ⟪P[θHat ℓ h | mFun ()] ω, x⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ)} :=
    (hclosed.closure_subset_iff.mpr hω) (hrange_sub ⟨ω, rfl⟩)
  have hhat_mem : ⟪θHat ℓ h ω, X ω⟫_ℝ ∈ Set.Icc (0 : ℝ) (H : ℝ) :=
    inner_θHat_valueCorFeatHist_mem_Icc_two hPSRL ℓ h ω ω
  rw [inner_sub_left]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hhat_mem.2, hX_mem.1], by linarith [hX_mem.2, hhat_mem.1]⟩

private lemma abs_inner_θHat_sub_θStar_le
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
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    |⟪θHat ℓ h ω - θStar h ω,
      valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫_ℝ| ≤ (H : ℝ) := by
  have hhat := inner_θHat_valueCorFeatHist_mem_Icc_two hPSRL ℓ h ω ω
  have hstar := inner_θStar_valueCorFeatHist_mem_Icc_two hPSRL ℓ h ω ω
  rw [inner_sub_left]
  exact abs_sub_le_iff.mpr ⟨by linarith [hhat.2, hstar.1], by linarith [hstar.2, hhat.1]⟩

private lemma memLp_coord_eucl {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ} {μ : Measure[m₀] Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (i : Fin d) :
    MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma memLp_dotProduct_const {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}
    {μ : Measure[m₀] Ω} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (v : Fin d → ℝ) :
    MemLp (fun ω ↦ v ⬝ᵥ (X ω).ofLp) 2 μ := by
  have h := (innerSL ℝ (WithLp.toLp 2 v)).comp_memLp' hX
  rwa [show (⇑(innerSL ℝ (WithLp.toLp 2 v)) ∘ X) = fun ω ↦ v ⬝ᵥ (X ω).ofLp from
    funext fun ω ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]] at h

private lemma condExp_sum_smul_local {Ω ι : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [Fintype ι] (c : ι → ℝ) (f : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i, c i * f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i, c i * μ[f i | m] ω := by
  have hsum_fn : (fun ω ↦ ∑ i, c i * f i ω) = ∑ i, (c i • f i) := by
    ext ω; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsum_fn]
  filter_upwards [condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ)
      (fun i _ ↦ (hf i).smul (c i)),
    ae_all_iff.mpr fun i ↦ condExp_smul (c i) (f i) m (μ := μ)] with ω h1 h2
  rw [h1]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

private lemma condVar_dotProduct_ae_eq {Ω : Type*} {m₀ m : MeasurableSpace Ω} {d : ℕ}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (v : Fin d → ℝ) :
    Var[fun ω ↦ v ⬝ᵥ (θ ω).ofLp; μ | m] =ᵐ[μ]
      fun ω ↦ v ⬝ᵥ ((condCovMatrix μ m θ θ ω).mulVec v) := by
  let r : Fin d → Ω → ℝ := fun i ω ↦ θ ω i - μ[fun z ↦ θ z i | m] ω
  have hres (i : Fin d) : MemLp (r i) 2 μ :=
    (memLp_coord_eucl hθ i).sub ((memLp_coord_eucl hθ i).condExp one_le_two)
  have hlin :
      μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m] =ᵐ[μ] fun ω ↦ ∑ i, v i * μ[fun z ↦ θ z i | m] ω := by
    have hsum : (fun ω ↦ v ⬝ᵥ (θ ω).ofLp) = fun ω ↦ ∑ i : Fin d, v i * θ ω i := rfl
    rw [hsum]
    exact condExp_sum_smul_local v (fun i ω ↦ θ ω i)
      fun i ↦ (memLp_coord_eucl hθ i).integrable one_le_two
  have hsq_ae : ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) ^ 2 =ᵐ[μ]
      fun ω ↦ ∑ p : Fin d × Fin d, (v p.1 * v p.2) * (r p.1 ω * r p.2 ω) := by
    filter_upwards [hlin] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω, Fintype.sum_prod_type]
    have hdiff : v ⬝ᵥ (θ ω).ofLp - ∑ i, v i * μ[fun z ↦ θ z i | m] ω = ∑ i, v i * r i ω := by
      simp only [dotProduct, r, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hce_sum := condExp_sum_smul_local (m := m) (fun p : Fin d × Fin d ↦ v p.1 * v p.2)
    (fun p ω ↦ r p.1 ω * r p.2 ω) fun p ↦ (hres p.1).integrable_mul (hres p.2)
  have hsq_eq : ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) *
      ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) =
      ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) ^ 2 := (sq _).symm
  rw [← condCov_self, condCov_def, hsq_eq]
  filter_upwards [condExp_congr_ae hsq_ae, hce_sum] with ω h1 h2
  rw [h1, h2]
  simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [condCovMatrix_apply]
    ring

private lemma condVar_le_of_mem_Icc {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    (hm : m ≤ m₀) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX_lp : MemLp X 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) C) :
    Var[X; μ | m] ≤ᵐ[μ] fun _ ↦ C ^ 2 := by
  have hpyth := condExp_sub_sq_ae_eq (μ := μ) hm hX_lp (memLp_const (0 : ℝ))
    (stronglyMeasurable_const (b := (0 : ℝ))).aestronglyMeasurable
  have hsub0 : (X - fun _ : Ω ↦ (0 : ℝ)) ^ 2 = X ^ 2 := by ext ω; simp
  rw [hsub0] at hpyth
  have hle : X ^ 2 ≤ᵐ[μ] fun _ ↦ C ^ 2 := Eventually.of_forall fun ω ↦
    sq_le_sq' (by linarith [(hbdd ω).1, hC]) (hbdd ω).2
  have hmono := condExp_mono (m := m) hX_lp.integrable_sq (integrable_const (C ^ 2)) hle
  filter_upwards [hpyth, hmono] with ω h1 h2
  rw [condExp_const hm (C ^ 2)] at h2
  have h2' : μ[X ^ 2 | m] ω ≤ C ^ 2 := h2
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, sub_zero] at h1
  have hsq_nn : 0 ≤ μ[X | m] ω ^ 2 := sq_nonneg _
  linarith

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
  have hX_meas : Measurable X :=
    (measurable_valueCorFeatHist hPSRL ℓ h).mono (hPSRL.stageHist_le ℓ h.castSucc) le_rfl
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
      ext ω'; simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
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

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, f ω ∂P
  have h1 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * c * f ω) P := (hf.integrable one_le_two).const_mul (2 * c)
  have h3 : Integrable (fun _ : Ω ↦ c ^ 2) P := integrable_const (c ^ 2)
  have h12 : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P := h1.sub h2
  have hint_sq : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : ∀ ω, (f ω - c) ^ 2 = f ω ^ 2 - 2 * c * f ω + c ^ 2 := fun ω ↦ by ring
  simp_rw [hexp] at hint_sq
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint_sq
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 at hint_sq
  linarith

end LocalHelpers

/-! ### 2. Quadratic Bound and Choice-1 Conditional Decoupling -/

section QuadraticAndHorizonBound

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

/-- Almost-sure bound on the posterior-covariance quadratic form along the value-correlated
feature history: $X_{\ell, h}^\top \boldsymbol{\Gamma}_{\ell, h} X_{\ell, h} \le H^2$ a.s. -/
theorem quadForm_postCov_valueCorFeatHist_le_ae
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) (ℓ : Fin L) (h : Fin H) :
    ∀ᵐ ω ∂P,
      (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
        ((postCov P θStar s a π Vhat ℓ.castSucc h ω).mulVec
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp) ≤ (H : ℝ) ^ 2 := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  have hm_le : mFun () ≤ m₀ := hPSRL.augHist_le ℓ.castSucc
  have hpt : ∀ x ∈ Set.range X,
      ∀ᵐ ω ∂P, x.ofLp ⬝ᵥ ((postCov P θStar s a π Vhat ℓ.castSucc h ω).mulVec x.ofLp) ≤
        (H : ℝ) ^ 2 := by
    rintro x ⟨ω₀, rfl⟩
    have hmem : ∀ ω', (X ω₀).ofLp ⬝ᵥ (θStar h ω').ofLp ∈ Set.Icc (0 : ℝ) (H : ℝ) := fun ω' ↦ by
      have hdot : (X ω₀).ofLp ⬝ᵥ (θStar h ω').ofLp = ⟪θStar h ω', X ω₀⟫_ℝ := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hdot]
      exact inner_θStar_valueCorFeatHist_mem_Icc_two hPSRL ℓ h ω' ω₀
    have hvar_eq := condVar_dotProduct_ae_eq (m := mFun ()) (hθ_lp h) (X ω₀).ofLp
    have hvar_le := condVar_le_of_mem_Icc hm_le (memLp_dotProduct_const (hθ_lp h) (X ω₀).ofLp)
      (Nat.cast_nonneg H) hmem
    filter_upwards [hvar_eq, hvar_le] with ω h1 h2
    dsimp only [mFun] at h1
    rw [postCov_def, ← h1]
    exact h2
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range X)
  let D : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' D₀
  have hD_count : D.Countable := hD₀_count.image Subtype.val
  have hD_sub : D ⊆ Set.range X := by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hrange_sub : Set.range X ⊆ closure D := by
    intro y hy
    have hmem : (⟨y, hy⟩ : Set.range X) ∈ closure D₀ := hD₀_dense.closure_eq ▸ Set.mem_univ _
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨y, hy⟩, hmem, rfl⟩
  have hD_ae : ∀ᵐ ω ∂P, ∀ x ∈ D,
      x.ofLp ⬝ᵥ ((postCov P θStar s a π Vhat ℓ.castSucc h ω).mulVec x.ofLp) ≤
        (H : ℝ) ^ 2 := by
    rw [ae_ball_iff hD_count]; intro x hxD; exact hpt x (hD_sub hxD)
  filter_upwards [hD_ae] with ω hω
  let Γ := postCov P θStar s a π Vhat ℓ.castSucc h ω
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⬝ᵥ (Γ.mulVec x.ofLp)) := by
    have hsum : (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⬝ᵥ (Γ.mulVec x.ofLp)) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, x i * (Γ i j * x j) := by
      ext x; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⬝ᵥ (Γ.mulVec x.ofLp) ≤
      (H : ℝ) ^ 2} :=
    isClosed_Iic.preimage hcont
  exact (hclosed.closure_subset_iff.mpr hω) (hrange_sub ⟨ω, rfl⟩)

private lemma clipped_horizon_quad_ae_eq
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (ℓ : Fin L) (h : Fin H) :
    (fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω' *
      min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
        ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
        clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω')) =ᵐ[P]
    fun ω' ↦ (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.2)
  have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hH_pos
  have hσ := stageVar_clipped_horizon_ae_eq hPSRL ℓ h
  have hQ_le := quadForm_postCov_valueCorFeatHist_le_ae hPSRL hθ_lp ℓ h
  have hQ_nn := (postCov_quad_props hPSRL hfeat hθ_lp ℓ h).2.2
  filter_upwards [hσ, hQ_le, hQ_nn] with ω' hσω' hle _hnn
  rw [hσω']
  rw [min_eq_right ((div_le_one hH2_pos).mpr hle), mul_div_cancel₀ _ hH2_pos.ne']

/-- **Choice-1 ($\sigma_{\min} = H$) conditional one-episode decoupling bound**
(, `sections/regret_decompose.tex:157-176`): when
$\sigma_{\min} = H$, no clipping mismatch occurs and the centered conditional decoupling inequality
holds with literal leading factor $\sqrt{d}$. -/
theorem one_episode_upper_bound_horizon
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ |⟪θHat ℓ h ω - P[θHat ℓ h | augHist s a π Vhat ℓ.castSucc] ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫_ℝ| | augHist s a π Vhat ℓ.castSucc] ≤ᵐ[P]
      fun ω ↦ Real.sqrt ((d : ℝ) *
        P[fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω' *
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ h ω') |
          augHist s a π Vhat ℓ.castSucc] ω) := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let H_map := augHistMap s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ h
  have hH_meas : Measurable H_map := measurable_augHistMap hPSRL ℓ.castSucc
  have hθHat_lp : MemLp (θHat ℓ h) 2 P :=
    ((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ h).memLp_iff).mpr (hθ_lp h)
  have hX_lp : MemLp X 2 P := memLp_valueCorFeatHist hPSRL hfeat ℓ h
  have h_quad_int := (postCov_quad_props hPSRL hfeat hθ_lp ℓ h).2.1
  have hm_eq : mFun () = MeasurableSpace.comap H_map inferInstance := augHist_def _ _ _ _ _
  have hdec := condExp_linear_decoupling_centered hH_meas (hθ_lp h) hθHat_lp hX_lp
    (condDistrib_coord_ae_eq_of_augHist hPSRL ℓ h) (hm_eq ▸ h_quad_int)
  dsimp only at hdec
  rw [← hm_eq] at hdec
  have hce_eq := condExp_congr_ae (m := mFun ()) (clipped_horizon_quad_ae_eq hPSRL hfeat hθ_lp ℓ h)
  filter_upwards [hdec, hce_eq] with ω hω hce
  rw [hce]
  exact Real.le_sqrt_of_sq_le hω

end QuadraticAndHorizonBound

/-! ### 3. Initial-State Independence and Global Regret Decompositions -/

section RegretDecompositions

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

/-- Initial-state independence expectation identity (`\eqref{eq:initial-state-expectation}`,
`sections/regret_decompose.tex:114-122`): for each episode `ℓ`,
$\mathbb{E}[\bar{V}^{\hat{M}_\ell}_{\pi_\ell} - \bar{V}^M_{\pi_\ell}] =
\mathbb{E}[\Delta_{\ell, 0}(s_{\ell, 0})]$. -/
theorem initial_state_estErr_integral_eq
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) :
    ∫ ω, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
        expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P =
      ∫ ω, estErr M_lin evalPol θStar θHat π ℓ 0 ω (s ℓ 0 ω) ∂P := by
  let ValidΘ := {θ : Fin H → EuclideanSpace ℝ (Fin d) // IsLinearMixtureKernel ν φ (M_lin θ) θ}
  let T := (ValidΘ × ValidΘ) × Pol
  let W : Ω → T := fun ω ↦
    ((⟨fun h ↦ θStar h ω, hPSRL.isLinearMixtureKernel_θStar ω⟩,
      ⟨fun h ↦ θHat ℓ h ω, hPSRL.isLinearMixtureKernel_θHat ℓ ω⟩), π ℓ ω)
  let Z : Ω → (Fin H → EuclideanSpace ℝ (Fin d)) ×
      ((i : Fin ℓ.castSucc.1) → (Fin (H + 1) → S) × (Fin H → A)) ×
      ((i : Fin ℓ.castSucc.1) → 𝒰) × 𝒰 :=
    fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω, U ℓ ω)
  let mZFun : Unit → MeasurableSpace Ω := fun _ ↦ MeasurableSpace.comap Z inferInstance
  have hmZ_obs : obsHist s a ℓ.castSucc ≤ mZFun () := by
    rw [obsHist_def]
    have heq : obsHistMap s a ℓ.castSucc = (fun z ↦ z.2.1) ∘ Z := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst.comp measurable_snd).comap_le
  have hmZ_alg : algHist U ℓ.castSucc ≤ mZFun () := by
    rw [algHist_def]
    have heq : algHistMap U ℓ.castSucc = (fun z ↦ z.2.2.1) ∘ Z := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).comap_le
  have hmZ_U : MeasurableSpace.comap (U ℓ) inferInstance ≤ mZFun () := by
    have heq : U ℓ = (fun z ↦ z.2.2.2) ∘ Z := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).comap_le
  have hmZ_θStar : MeasurableSpace.comap (fun ω h ↦ θStar h ω) inferInstance ≤ mZFun () := by
    have heq : (fun ω h ↦ θStar h ω) = (fun z ↦ z.1) ∘ Z := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hθHat_comp (h : Fin H) : Measurable[mZFun ()] (θHat ℓ h) :=
    (hPSRL.measurable_θHat_obs_U ℓ h).mono (sup_le hmZ_obs hmZ_U) le_rfl
  have hmZ_θHat : MeasurableSpace.comap (fun ω h ↦ θHat ℓ h ω) inferInstance ≤ mZFun () := by
    have hmeas : Measurable[mZFun ()] (fun ω h ↦ θHat ℓ h ω) := by
      let : MeasurableSpace Ω := mZFun ()
      exact measurable_pi_iff.mpr hθHat_comp
    exact hmeas.comap_le
  have hW_meas_mZ : Measurable[mZFun ()] W := by
    have h1 : Measurable[mZFun ()] (fun ω ↦ (⟨fun h ↦ θStar h ω,
        hPSRL.isLinearMixtureKernel_θStar ω⟩ : ValidΘ)) := by
      let : MeasurableSpace Ω := mZFun ()
      exact (Measurable.of_comap_le hmZ_θStar).subtype_mk
    have h2 : Measurable[mZFun ()] (fun ω ↦ (⟨fun h ↦ θHat ℓ h ω,
        hPSRL.isLinearMixtureKernel_θHat ℓ ω⟩ : ValidΘ)) := by
      let : MeasurableSpace Ω := mZFun ()
      exact (Measurable.of_comap_le hmZ_θHat).subtype_mk
    have h3 : Measurable[mZFun ()] (π ℓ) :=
      (hPSRL.measurable_π_hist_U ℓ).mono (sup_le (sup_le hmZ_obs hmZ_alg) hmZ_U) le_rfl
    let : MeasurableSpace Ω := mZFun ()
    exact (h1.prodMk h2).prodMk h3
  have hW_meas : Measurable W := by
    have hmZ_le : mZFun () ≤ m₀ := by
      refine Measurable.comap_le ((measurable_pi_iff.mpr hPSRL.measurable_θStar).prodMk ?_)
      refine (Measurable.of_comap_le (hPSRL.obsHist_le ℓ.castSucc)).prodMk ?_
      exact (Measurable.of_comap_le (hPSRL.algHist_le ℓ.castSucc)).prodMk (hPSRL.measurable_U ℓ)
    exact hW_meas_mZ.mono hmZ_le le_rfl
  have h_indep : IndepFun W (s ℓ 0) P :=
    (indep_of_indep_of_le_right (hPSRL.indepFun_s_zero ℓ) hW_meas_mZ.comap_le).symm
  have hmap_joint : P.map (fun ω ↦ (W ω, s ℓ 0 ω)) =
      (P.map W).prod ((M_lin 0).initDist) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable
      (hPSRL.measurable_s ℓ 0).aemeasurable).mp h_indep
    rwa [hPSRL.map_s_zero ℓ 0] at h1
  let G : T × S → ℝ := fun q ↦
    valFun (M_lin q.1.1.2.1) (evalPol q.1.2) 0 q.2 -
      valFun (M_lin q.1.1.1.1) (evalPol q.1.2) 0 q.2
  have hG_meas : Measurable G := by
    have h1 := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin
      hPSRL.reward_eq evalPol hPSRL.measurable_evalPol inferInstance
      (θ := fun t : T ↦ t.1.2.1) (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
      (p := fun t : T ↦ t.2) measurable_snd (fun t ↦ t.1.2.2) 0
    have h2 := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin
      hPSRL.reward_eq evalPol hPSRL.measurable_evalPol inferInstance
      (θ := fun t : T ↦ t.1.1.1) (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
      (p := fun t : T ↦ t.2) measurable_snd (fun t ↦ t.1.1.2) 0
    exact h1.sub h2
  have hG_bdd : ∀ q, |G q| ≤ (H : ℝ) := fun q ↦ by
    have hm1 := valFun_mem_Icc (M_lin q.1.1.2.1) (evalPol q.1.2) 0 q.2
    have hm2 := valFun_mem_Icc (M_lin q.1.1.1.1) (evalPol q.1.2) 0 q.2
    exact abs_sub_le_iff.mpr ⟨by linarith [hm1.2, hm2.1], by linarith [hm2.2, hm1.1]⟩
  have : IsProbabilityMeasure (M_lin 0).initDist := (M_lin 0).isProbabilityMeasure_initDist
  have hG_int_prod : Integrable G ((P.map W).prod ((M_lin 0).initDist)) :=
    Integrable.mono' (integrable_const (H : ℝ)) hG_meas.aestronglyMeasurable
      (Eventually.of_forall hG_bdd)
  have hmap_int : ∫ ω, estErr M_lin evalPol θStar θHat π ℓ 0 ω (s ℓ 0 ω) ∂P =
      ∫ q, G q ∂((P.map W).prod ((M_lin 0).initDist)) := by
    have heq : (fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ 0 ω (s ℓ 0 ω)) =
        fun ω ↦ G (W ω, s ℓ 0 ω) := funext fun ω ↦ by
      simp only [estErr_def, virtualVal_def, G, W]
    rw [heq, ← hmap_joint]
    exact (integral_map (hW_meas.prodMk (hPSRL.measurable_s ℓ 0)).aemeasurable
      hG_meas.aestronglyMeasurable).symm
  have hfub : ∫ q, G q ∂((P.map W).prod ((M_lin 0).initDist)) =
      ∫ t : T, (∫ s₀ : S, G (t, s₀) ∂(M_lin 0).initDist) ∂(P.map W) :=
    integral_prod G hG_int_prod
  have hinner_sm : StronglyMeasurable (fun t : T ↦ ∫ s₀ : S, G (t, s₀) ∂(M_lin 0).initDist) :=
    hG_meas.stronglyMeasurable.integral_prod_right'
  have hpulse : ∫ t : T, (∫ s₀ : S, G (t, s₀) ∂(M_lin 0).initDist) ∂(P.map W) =
      ∫ ω, (∫ s₀ : S, G (W ω, s₀) ∂(M_lin 0).initDist) ∂P :=
    integral_map hW_meas.aemeasurable hinner_sm.aestronglyMeasurable
  have hexp_eq : ∀ ω, ∫ s₀ : S, G (W ω, s₀) ∂(M_lin 0).initDist =
      expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
        expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) := fun ω ↦ by
    have hi1 : Integrable (fun s₀ ↦ valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) 0 s₀)
        (M_lin 0).initDist :=
      Integrable.mono' (integrable_const (H : ℝ)) (measurable_valFun _ _ 0).aestronglyMeasurable
        (Eventually.of_forall fun s₀ ↦ by
          have hm := valFun_mem_Icc (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) 0 s₀
          rw [Real.norm_of_nonneg hm.1]
          exact hm.2)
    have hi2 : Integrable (fun s₀ ↦ valFun (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) 0 s₀)
        (M_lin 0).initDist :=
      Integrable.mono' (integrable_const (H : ℝ)) (measurable_valFun _ _ 0).aestronglyMeasurable
        (Eventually.of_forall fun s₀ ↦ by
          have hm := valFun_mem_Icc (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) 0 s₀
          rw [Real.norm_of_nonneg hm.1]
          exact hm.2)
    rw [expectedVal_def, expectedVal_def,
      hPSRL.initDist_eq (fun h ↦ θHat ℓ h ω) 0, hPSRL.initDist_eq (fun h ↦ θStar h ω) 0]
    exact integral_sub hi1 hi2
  rw [hmap_int, hfub, hpulse]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (hexp_eq ω).symm

private lemma integrable_expectedVal_diff
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) :
    Integrable (fun ω ↦ expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
      expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) P := by
  have h1 : StronglyMeasurable
      (fun ω ↦ expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) := by
    have heq : (fun ω ↦ expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) =
        fun ω ↦ ∫ s₀, valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) 0 s₀
          ∂(M_lin 0).initDist := by
      ext ω; rw [expectedVal_def, hPSRL.initDist_eq _ 0]
    rw [heq]
    have hm := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq
      evalPol hPSRL.measurable_evalPol m₀ (measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ))
      (hPSRL.measurable_π ℓ) (hPSRL.isLinearMixtureKernel_θHat ℓ) 0
    exact hm.stronglyMeasurable.integral_prod_right'
  have h2 : StronglyMeasurable
      (fun ω ↦ expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) := by
    have heq : (fun ω ↦ expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) =
        fun ω ↦ ∫ s₀, valFun (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) 0 s₀
          ∂(M_lin 0).initDist := by
      ext ω; rw [expectedVal_def, hPSRL.initDist_eq _ 0]
    rw [heq]
    have hm := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq
      evalPol hPSRL.measurable_evalPol m₀ (measurable_pi_iff.mpr hPSRL.measurable_θStar)
      (hPSRL.measurable_π ℓ) hPSRL.isLinearMixtureKernel_θStar 0
    exact hm.stronglyMeasurable.integral_prod_right'
  refine Integrable.mono' (integrable_const (H : ℝ)) (h1.sub h2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hm1 := expectedVal_mem_Icc (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))
  have hm2 := expectedVal_mem_Icc (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))
  exact abs_sub_le_iff.mpr ⟨by linarith [hm1.2, hm2.1], by linarith [hm2.2, hm1.1]⟩

private lemma integral_abs_estErr_le_sum_sqrt_quadForm
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (ℓ : Fin L) (h : Fin H) :
    ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P ≤
      ∑ j : Fin H, Real.sqrt (2 * (d : ℝ) *
        ∫ ω, (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
          ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
            (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp) ∂P) := by
  have hdecomp := condExp_abs_estErr_linear_decomp hPSRL ℓ h
  have h1 : ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P ≤
      ∑ j ∈ Finset.Ici h, ∫ ω, |⟪θHat ℓ j ω - θStar j ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ| ∂P := by
    calc ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P
        = ∫ ω, P[fun ω' ↦ |estErr M_lin evalPol θStar θHat π ℓ h.1 ω' (s ℓ h.castSucc ω')| |
            stageHist s a π Vhat ℓ h.castSucc] ω ∂P :=
          (integral_condExp (hPSRL.stageHist_le ℓ h.castSucc)).symm
      _ ≤ ∫ ω, P[fun ω' ↦ ∑ j ∈ Finset.Ici h,
            P[fun ω'' ↦ |⟪θHat ℓ j ω'' - θStar j ω'',
                valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω''⟫_ℝ| |
              stageHist s a π Vhat ℓ j.castSucc] ω' |
            stageHist s a π Vhat ℓ h.castSucc] ω ∂P :=
          integral_mono_ae integrable_condExp integrable_condExp hdecomp
      _ = ∫ ω, ∑ j ∈ Finset.Ici h,
            P[fun ω'' ↦ |⟪θHat ℓ j ω'' - θStar j ω'',
                valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω''⟫_ℝ| |
              stageHist s a π Vhat ℓ j.castSucc] ω ∂P :=
          integral_condExp (hPSRL.stageHist_le ℓ h.castSucc)
      _ = ∑ j ∈ Finset.Ici h, ∫ ω,
            P[fun ω'' ↦ |⟪θHat ℓ j ω'' - θStar j ω'',
                valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω''⟫_ℝ| |
              stageHist s a π Vhat ℓ j.castSucc] ω ∂P :=
          integral_finsetSum _ fun j _ ↦ integrable_condExp
      _ = ∑ j ∈ Finset.Ici h, ∫ ω, |⟪θHat ℓ j ω - θStar j ω,
            valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ| ∂P :=
          Finset.sum_congr rfl fun j _ ↦ integral_condExp (hPSRL.stageHist_le ℓ j.castSucc)
  have hterm : ∀ j : Fin H,
      ∫ ω, |⟪θHat ℓ j ω - θStar j ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ| ∂P ≤
        Real.sqrt (2 * (d : ℝ) *
          ∫ ω, (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp) ∂P) := fun j ↦ by
    let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
    let H_map := augHistMap s a π Vhat ℓ.castSucc
    let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ j
    let Δ : Ω → ℝ := fun ω' ↦ |⟪θHat ℓ j ω' - θStar j ω', X ω'⟫_ℝ|
    have hH_meas : Measurable H_map := measurable_augHistMap hPSRL ℓ.castSucc
    have hm_eq : mFun () = MeasurableSpace.comap H_map inferInstance := augHist_def _ _ _ _ _
    have hθHat_lp : MemLp (θHat ℓ j) 2 P :=
      ((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ j).memLp_iff).mpr (hθ_lp j)
    have hX_lp : MemLp X 2 P := memLp_valueCorFeatHist hPSRL hfeat ℓ j
    have hQ_int := (postCov_quad_props hPSRL hfeat hθ_lp ℓ j).2.1
    have h_ind_j : θHat ℓ j ⟂ᵢ[H_map, hH_meas; P] θStar j :=
      (condIndepFun_θHat_θStar_augHist hPSRL ℓ).comp
        (measurable_pi_apply j) (measurable_pi_apply j)
    have hdec := condExp_linear_decoupling_diff hH_meas (hθ_lp j) hθHat_lp hX_lp h_ind_j
      (condDistrib_coord_ae_eq_of_augHist hPSRL ℓ j) (hm_eq ▸ hQ_int)
    dsimp only at hdec
    rw [← hm_eq] at hdec
    let f : Ω → ℝ := P[Δ | mFun ()]
    have hf_nn : (0 : Ω → ℝ) ≤ᵐ[P] f := condExp_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hf_le_H : f ≤ᵐ[P] fun _ ↦ (H : ℝ) := by
      have hΔ_int : Integrable Δ P := by
        have hsub := hθHat_lp.sub (hθ_lp j)
        refine (hsub.norm.integrable_mul hX_lp.norm).mono' ?_ ?_
        · exact (continuous_abs.comp_aestronglyMeasurable
            (continuous_inner.comp_aestronglyMeasurable
              (hsub.aestronglyMeasurable.prodMk hX_lp.aestronglyMeasurable)))
        · filter_upwards with ω'
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_real_inner_le_norm _ _
      refine (condExp_mono hΔ_int (integrable_const (H : ℝ))
        (Eventually.of_forall (abs_inner_θHat_sub_θStar_le hPSRL ℓ j))).trans ?_
      rw [condExp_const (hPSRL.augHist_le ℓ.castSucc) (H : ℝ)]
    have hf_lp : MemLp f 2 P := by
      refine MemLp.of_bound
        ((stronglyMeasurable_condExp (μ := P) (m := mFun ()) (f := Δ)).mono
          (hPSRL.augHist_le ℓ.castSucc)).aestronglyMeasurable (H : ℝ) ?_
      filter_upwards [hf_nn, hf_le_H] with ω h0 hH
      rw [Real.norm_of_nonneg h0]
      exact hH
    have hsq_le : (∫ ω, f ω ∂P) ^ 2 ≤
        2 * (d : ℝ) * ∫ ω, (X ω).ofLp ⬝ᵥ
          ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec (X ω).ofLp) ∂P := by
      calc (∫ ω, f ω ∂P) ^ 2
          ≤ ∫ ω, f ω ^ 2 ∂P := sq_integral_le_integral_sq hf_lp
        _ ≤ ∫ ω, 2 * (d : ℝ) *
              P[fun ω' ↦ (X ω').ofLp ⬝ᵥ
                ((postCov P θStar s a π Vhat ℓ.castSucc j ω').mulVec (X ω').ofLp) |
                mFun ()] ω ∂P :=
            integral_mono_ae hf_lp.integrable_sq (integrable_condExp.const_mul _) hdec
        _ = 2 * (d : ℝ) * ∫ ω, P[fun ω' ↦ (X ω').ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat ℓ.castSucc j ω').mulVec (X ω').ofLp) |
              mFun ()] ω ∂P := integral_const_mul _ _
        _ = 2 * (d : ℝ) * ∫ ω, (X ω).ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec (X ω).ofLp) ∂P := by
            rw [integral_condExp (hPSRL.augHist_le ℓ.castSucc)]
    have hf_eq : ∫ ω, Δ ω ∂P = ∫ ω, f ω ∂P := (integral_condExp (hPSRL.augHist_le ℓ.castSucc)).symm
    rw [hf_eq]
    exact Real.le_sqrt_of_sq_le hsq_le
  calc ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P
      ≤ ∑ j ∈ Finset.Ici h, ∫ ω, |⟪θHat ℓ j ω - θStar j ω,
          valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ| ∂P := h1
    _ ≤ ∑ j ∈ Finset.Ici h, Real.sqrt (2 * (d : ℝ) *
          ∫ ω, (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp) ∂P) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∑ j : Fin H, Real.sqrt (2 * (d : ℝ) *
          ∫ ω, (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp) ∂P) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Real.sqrt_nonneg _

/-- **General unclipped regret decomposition** (,
`sections/analysis_perspective.tex:248-255`): under `IsLinearMixturePSRL`, `AsmpFeature`, and
square-integrable `θStar`, for any stage `h : Fin H`,
$\mathbb{E}[\sum_{\ell} |\Delta_{\ell, h}(s_{\ell, h})|] \le \sqrt{2 d L H \, \mathbb{E}[
\sum_{\ell, j} X_{\ell, j}^\top \boldsymbol{\Gamma}_{\ell, j} X_{\ell, j}]}$. -/
theorem prop_regret_decompose_0
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (h : Fin H) :
    ∫ ω, ∑ ℓ : Fin L,
        |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P ≤
      Real.sqrt (2 * (d : ℝ) * (L : ℝ) * (H : ℝ) *
        ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H,
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp) ∂P) := by
  let Q : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)
  have hQ_int : ∀ p : Fin L × Fin H, Integrable (Q p.1 p.2) P := fun p ↦
    (postCov_quad_props hPSRL hfeat hθ_lp p.1 p.2).2.1
  have hQ_int_nn : ∀ p : Fin L × Fin H, 0 ≤ ∫ ω, Q p.1 p.2 ω ∂P := fun p ↦
    integral_nonneg_of_ae (postCov_quad_props hPSRL hfeat hθ_lp p.1 p.2).2.2
  have hlhs_sum :
      ∫ ω, ∑ ℓ : Fin L, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P =
        ∑ ℓ : Fin L, ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P :=
    integral_finsetSum _ fun ℓ _ ↦ (integrable_estErr_stage hPSRL ℓ h.1 h.castSucc).abs
  have hsum_le :
      ∑ ℓ : Fin L, ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P ≤
        ∑ p : Fin L × Fin H, 1 * Real.sqrt (2 * (d : ℝ) * ∫ ω, Q p.1 p.2 ω ∂P) := by
    rw [Fintype.sum_prod_type]
    simp_rw [one_mul]
    exact Finset.sum_le_sum fun ℓ _ ↦ integral_abs_estErr_le_sum_sqrt_quadForm
      hPSRL hfeat hθ_lp ℓ h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin H))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ Real.sqrt (2 * (d : ℝ) * ∫ ω, Q p.1 p.2 ω ∂P))
  have hones : (∑ _p : Fin L × Fin H, (1 : ℝ) ^ 2) = (L : ℝ) * (H : ℝ) := by
    simp [Fintype.card_prod]
  have hsq_Q :
      (∑ p : Fin L × Fin H, Real.sqrt (2 * (d : ℝ) * ∫ ω, Q p.1 p.2 ω ∂P) ^ 2) =
        2 * (d : ℝ) * ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, Q ℓ j ω ∂P := by
    have hsqrt_sq : ∀ p : Fin L × Fin H,
        Real.sqrt (2 * (d : ℝ) * ∫ ω, Q p.1 p.2 ω ∂P) ^ 2 =
          2 * (d : ℝ) * ∫ ω, Q p.1 p.2 ω ∂P := fun p ↦
      Real.sq_sqrt (mul_nonneg (by positivity) (hQ_int_nn p))
    simp_rw [hsqrt_sq]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    have hint_inner : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, Q ℓ j ω) P := fun ℓ ↦
      integrable_finsetSum _ fun j _ ↦ hQ_int (ℓ, j)
    rw [integral_finsetSum _ fun ℓ _ ↦ hint_inner ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (integral_finsetSum _ fun j _ ↦ hQ_int (ℓ, j)).symm
  rw [hones, hsq_Q] at hcs
  have hlhs_nn : 0 ≤ ∑ ℓ : Fin L,
      ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P :=
    Finset.sum_nonneg fun ℓ _ ↦ integral_nonneg fun ω ↦ abs_nonneg _
  have hsq_goal :
      (∫ ω, ∑ ℓ : Fin L, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P) ^ 2 ≤
        2 * (d : ℝ) * (L : ℝ) * (H : ℝ) *
          ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, Q ℓ j ω ∂P := by
    rw [hlhs_sum]
    calc (∑ ℓ : Fin L,
          ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P) ^ 2
        ≤ (∑ p : Fin L × Fin H, 1 * Real.sqrt (2 * (d : ℝ) * ∫ ω, Q p.1 p.2 ω ∂P)) ^ 2 :=
          pow_le_pow_left₀ hlhs_nn hsum_le 2
      _ ≤ (L : ℝ) * (H : ℝ) * (2 * (d : ℝ) * ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, Q ℓ j ω ∂P) := hcs
      _ = 2 * (d : ℝ) * (L : ℝ) * (H : ℝ) *
            ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, Q ℓ j ω ∂P := by ring
  exact Real.le_sqrt_of_sq_le hsq_goal

private lemma clipped_horizon_sum_props
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P) :
    (∀ ℓ j, Integrable (clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j) P) ∧
    (∀ ℓ j, Integrable (fun ω ↦ min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)) /
      clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω)) P) := by
  refine ⟨fun ℓ j ↦ ?_, fun ℓ j ↦ ?_⟩
  · exact (integrable_const ((H : ℝ) ^ 2)).congr (stageVar_clipped_horizon_ae_eq hPSRL ℓ j).symm
  · have hQ := postCov_quad_props hPSRL hfeat hθ_lp ℓ j
    have hσ := stageVar_clipped_horizon_ae_eq hPSRL ℓ j
    have hH : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2))
    have hσ_meas : Measurable (clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j) :=
      ((stronglyMeasurable_condExp.measurable.mono (hPSRL.stageHist_le ℓ j.castSucc)
        le_rfl).max measurable_const)
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_const.min (hQ.1.div hσ_meas)).aestronglyMeasurable ?_
    filter_upwards [hσ, hQ.2.2] with ω hσω hQω
    rw [hσω, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hQω hH.le))]
    exact min_le_left _ _

/-- **Horizon-scale ($\sigma_{\min} = H$) clipped absolute regret decomposition**
( part 1, `sections/regret_decompose.tex:7-9`):
for any stage `h : Fin H`,
$\mathbb{E}[\sum_{\ell} |\Delta_{\ell, h}(s_{\ell, h})|] \le \sqrt{2 d \,
\mathbb{E}[\sum_{\ell, j} \bar{\sigma}_{\ell, j}^2] \,
\mathbb{E}[\sum_{\ell, j} (1 \wedge \Vert X_{\ell, j} / \bar{\sigma}_{\ell, j}
\Vert_{\boldsymbol{\Gamma}_{\ell, j}}^2)]}$. -/
theorem prop_regret_decompose_abs
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (h : Fin H) :
    ∫ ω, ∑ ℓ : Fin L,
        |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P ≤
      Real.sqrt (2 * (d : ℝ) *
        (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H,
          clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω ∂P) *
        (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H,
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω) ∂P)) := by
  let Q : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)
  let σ₂ : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω
  let pot : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦ min 1 (Q ℓ j ω / σ₂ ℓ j ω)
  obtain ⟨hσ_int, hpot_int⟩ := clipped_horizon_sum_props hPSRL hfeat hθ_lp
  have hQ_eq_prod : ∀ ℓ j,
      (∫ ω, Q ℓ j ω ∂P) = (∫ ω, σ₂ ℓ j ω ∂P) * (∫ ω, pot ℓ j ω ∂P) := fun ℓ j ↦ by
    have hσ_ae := stageVar_clipped_horizon_ae_eq hPSRL ℓ j
    have hW_ae := clipped_horizon_quad_ae_eq hPSRL hfeat hθ_lp ℓ j
    have hσ_int_eq : (∫ ω, σ₂ ℓ j ω ∂P) = (H : ℝ) ^ 2 := by
      rw [integral_congr_ae hσ_ae, integral_const]; simp
    have hW_int_eq : (∫ ω, Q ℓ j ω ∂P) = (H : ℝ) ^ 2 * ∫ ω, pot ℓ j ω ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hW_ae, hσ_ae] with ω hW hσ
      conv_lhs => dsimp only [Q]; rw [← hW]
      dsimp only [pot, σ₂]
      rw [hσ]
    rw [hσ_int_eq, hW_int_eq]
  have hσ_int_nn : ∀ p : Fin L × Fin H, 0 ≤ ∫ ω, σ₂ p.1 p.2 ω ∂P := fun p ↦ by
    rw [integral_congr_ae (stageVar_clipped_horizon_ae_eq hPSRL p.1 p.2), integral_const]
    simp
  have hpot_int_nn : ∀ p : Fin L × Fin H, 0 ≤ ∫ ω, pot p.1 p.2 ω ∂P := fun p ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [(postCov_quad_props hPSRL hfeat hθ_lp p.1 p.2).2.2,
      stageVar_clipped_horizon_ae_eq hPSRL p.1 p.2] with ω hQ hσ
    change 0 ≤ pot p.1 p.2 ω
    dsimp only [pot, σ₂]
    rw [hσ]
    exact le_min zero_le_one (div_nonneg hQ (sq_nonneg _))
  have hlhs_sum :
      ∫ ω, ∑ ℓ : Fin L, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P =
        ∑ ℓ : Fin L, ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P :=
    integral_finsetSum _ fun ℓ _ ↦ (integrable_estErr_stage hPSRL ℓ h.1 h.castSucc).abs
  let A : Fin L × Fin H → ℝ := fun p ↦ Real.sqrt (∫ ω, σ₂ p.1 p.2 ω ∂P)
  let B : Fin L × Fin H → ℝ := fun p ↦ Real.sqrt (2 * (d : ℝ) * ∫ ω, pot p.1 p.2 ω ∂P)
  have hsum_le :
      ∑ ℓ : Fin L, ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P ≤
        ∑ p : Fin L × Fin H, A p * B p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun ℓ _ ↦ (integral_abs_estErr_le_sum_sqrt_quadForm hPSRL hfeat hθ_lp
      ℓ h).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [A, B]
    rw [hQ_eq_prod ℓ j, ← Real.sqrt_mul (hσ_int_nn (ℓ, j))]
    congr 1; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin H)) A B
  have hsum_A :
      (∑ p : Fin L × Fin H, A p ^ 2) = ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P := by
    have hsq : ∀ p : Fin L × Fin H, A p ^ 2 = ∫ ω, σ₂ p.1 p.2 ω ∂P := fun p ↦
      Real.sq_sqrt (hσ_int_nn p)
    simp_rw [hsq]
    rw [Fintype.sum_prod_type]
    have hint_inner : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, σ₂ ℓ j ω) P := fun ℓ ↦
      integrable_finsetSum _ fun j _ ↦ hσ_int ℓ j
    rw [integral_finsetSum _ fun ℓ _ ↦ hint_inner ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (integral_finsetSum _ fun j _ ↦ hσ_int ℓ j).symm
  have hsum_B : (∑ p : Fin L × Fin H, B p ^ 2) =
      2 * (d : ℝ) * ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P := by
    have hsq : ∀ p : Fin L × Fin H, B p ^ 2 = 2 * (d : ℝ) * ∫ ω, pot p.1 p.2 ω ∂P := fun p ↦
      Real.sq_sqrt (mul_nonneg (by positivity) (hpot_int_nn p))
    simp_rw [hsq]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    have hint_inner : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, pot ℓ j ω) P := fun ℓ ↦
      integrable_finsetSum _ fun j _ ↦ hpot_int ℓ j
    rw [integral_finsetSum _ fun ℓ _ ↦ hint_inner ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (integral_finsetSum _ fun j _ ↦ hpot_int ℓ j).symm
  rw [hsum_A, hsum_B] at hcs
  have hlhs_nn : 0 ≤ ∑ ℓ : Fin L,
      ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P :=
    Finset.sum_nonneg fun ℓ _ ↦ integral_nonneg fun ω ↦ abs_nonneg _
  have hsq_goal :
      (∫ ω, ∑ ℓ : Fin L, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P) ^ 2 ≤
        2 * (d : ℝ) * (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P) *
          (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P) := by
    rw [hlhs_sum]
    calc (∑ ℓ : Fin L,
          ∫ ω, |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| ∂P) ^ 2
        ≤ (∑ p : Fin L × Fin H, A p * B p) ^ 2 := pow_le_pow_left₀ hlhs_nn hsum_le 2
      _ ≤ (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P) *
            (2 * (d : ℝ) * ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P) := hcs
      _ = 2 * (d : ℝ) * (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P) *
            (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P) := by ring
  exact Real.le_sqrt_of_sq_le hsq_goal

/-- **Horizon-scale ($\sigma_{\min} = H$) clipped Bayesian value-gap decomposition**
( part 2, `sections/regret_decompose.tex:12`): under
`IsLinearMixturePSRL`, `AsmpFeature`, `AsmpMutualIndependence`, and square-integrable `θStar`,
$\mathbb{E}[\sum_{\ell} (\bar{V}^{\hat{M}_\ell}_{\pi_\ell} - \bar{V}^M_{\pi_\ell})] \le \sqrt{d \,
\mathbb{E}[\sum_{\ell, j} \bar{\sigma}_{\ell, j}^2] \,
\mathbb{E}[\sum_{\ell, j} (1 \wedge \Vert X_{\ell, j} / \bar{\sigma}_{\ell, j}
\Vert_{\boldsymbol{\Gamma}_{\ell, j}}^2)]}$. -/
theorem prop_regret_decompose_val
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) :
    ∫ ω, ∑ ℓ : Fin L,
        (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
         expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P ≤
      Real.sqrt ((d : ℝ) *
        (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H,
          clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω ∂P) *
        (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H,
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω) ∂P)) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · have hzero : ∀ ω, ∑ ℓ : Fin L,
        (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
          expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) = 0 := fun ω ↦ by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      simp [expectedVal_def, valFun_horizon]
    simp_rw [hzero]
    rw [integral_zero]
    exact Real.sqrt_nonneg _
  let h0 : Fin H := ⟨0, hH⟩
  let Q : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)
  let σ₂ : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω
  let pot : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦ min 1 (Q ℓ j ω / σ₂ ℓ j ω)
  obtain ⟨hσ_int, hpot_int⟩ := clipped_horizon_sum_props hPSRL hfeat hθ_lp
  have hlhs_sum :
      ∫ ω, ∑ ℓ : Fin L, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
          expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P =
        ∑ ℓ : Fin L, ∫ ω, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
          expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P :=
    integral_finsetSum _ fun ℓ _ ↦ integrable_expectedVal_diff hPSRL ℓ
  have h_ep : ∀ ℓ : Fin L,
      ∫ ω, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
          expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P ≤
        ∑ j : Fin H, Real.sqrt ((d : ℝ) *
          ∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P) := fun ℓ ↦ by
    have hinit := initial_state_estErr_integral_eq hPSRL ℓ
    have hdecomp := cor_linear_decompose hPSRL hIndep ℓ h0
      fun j ↦ (hθ_lp j).integrable one_le_two
    have hici : Finset.Ici h0 = Finset.univ := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_univ, iff_true, Fin.le_def, h0]
      exact Nat.zero_le j.1
    have hstage_sum :
        ∫ ω, estErr M_lin evalPol θStar θHat π ℓ 0 ω (s ℓ 0 ω) ∂P =
          ∑ j : Fin H, ∫ ω, ⟪θHat ℓ j ω -
            P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω,
            valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ ∂P := by
      calc ∫ ω, estErr M_lin evalPol θStar θHat π ℓ 0 ω (s ℓ 0 ω) ∂P
          = ∫ ω, P[fun ω' ↦ estErr M_lin evalPol θStar θHat π ℓ h0.1 ω'
                (s ℓ h0.castSucc ω') |
              stageHist s a π Vhat ℓ h0.castSucc] ω ∂P :=
            (integral_condExp (hPSRL.stageHist_le ℓ h0.castSucc)).symm
        _ = ∫ ω, P[fun ω' ↦ ∑ j ∈ Finset.Ici h0,
              P[fun ω'' ↦ ⟪θHat ℓ j ω'' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω'',
                  valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω''⟫_ℝ |
                stageHist s a π Vhat ℓ j.castSucc] ω' |
              stageHist s a π Vhat ℓ h0.castSucc] ω ∂P :=
            integral_congr_ae hdecomp
        _ = ∫ ω, ∑ j ∈ Finset.Ici h0,
              P[fun ω'' ↦ ⟪θHat ℓ j ω'' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω'',
                  valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω''⟫_ℝ |
                stageHist s a π Vhat ℓ j.castSucc] ω ∂P :=
            integral_condExp (hPSRL.stageHist_le ℓ h0.castSucc)
        _ = ∑ j : Fin H, ∫ ω,
              P[fun ω'' ↦ ⟪θHat ℓ j ω'' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω'',
                  valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω''⟫_ℝ |
                stageHist s a π Vhat ℓ j.castSucc] ω ∂P := by
            rw [hici]
            exact integral_finsetSum _ fun j _ ↦ integrable_condExp
        _ = ∑ j : Fin H, ∫ ω, ⟪θHat ℓ j ω -
              P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω,
              valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ ∂P :=
            Finset.sum_congr rfl fun j _ ↦ integral_condExp (hPSRL.stageHist_le ℓ j.castSucc)
    have hterm : ∀ j : Fin H,
        ∫ ω, ⟪θHat ℓ j ω - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω,
            valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫_ℝ ∂P ≤
          Real.sqrt ((d : ℝ) * ∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P) := fun j ↦ by
      let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
      let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ j
      let Δ : Ω → ℝ :=
        fun ω' ↦ |⟪θHat ℓ j ω' - P[θHat ℓ j | mFun ()] ω', X ω'⟫_ℝ|
      have hθHat_lp : MemLp (θHat ℓ j) 2 P :=
        ((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ j).memLp_iff).mpr (hθ_lp j)
      have hθHat_int : ∀ ℓ' j', Integrable (θHat ℓ' j') P := fun ℓ' j' ↦
        (((identDistrib_θHat_θStar_of_PSRL hPSRL ℓ' j').memLp_iff).mpr (hθ_lp j')).integrable
          one_le_two
      have hX_lp : MemLp X 2 P := memLp_valueCorFeatHist hPSRL hfeat ℓ j
      have hΔ_int : Integrable Δ P := by
        have hsub := hθHat_lp.sub (hθHat_lp.condExp (m := mFun ()) one_le_two)
        refine (hsub.norm.integrable_mul hX_lp.norm).mono' ?_ ?_
        · exact (continuous_abs.comp_aestronglyMeasurable
            (continuous_inner.comp_aestronglyMeasurable
              (hsub.aestronglyMeasurable.prodMk hX_lp.aestronglyMeasurable)))
        · filter_upwards with ω'
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_real_inner_le_norm _ _
      have h_signed_int :
          Integrable (fun ω ↦ ⟪θHat ℓ j ω - P[θHat ℓ j | mFun ()] ω, X ω⟫_ℝ) P := by
        have hsub := hθHat_lp.sub (hθHat_lp.condExp (m := mFun ()) one_le_two)
        refine (hsub.norm.integrable_mul hX_lp.norm).mono' ?_ ?_
        · exact (continuous_inner.comp_aestronglyMeasurable
            (hsub.aestronglyMeasurable.prodMk hX_lp.aestronglyMeasurable))
        · filter_upwards with ω'
          rw [Real.norm_eq_abs]
          exact abs_real_inner_le_norm _ _
      have hle_abs :
          ∫ ω, ⟪θHat ℓ j ω - P[θHat ℓ j | mFun ()] ω, X ω⟫_ℝ ∂P ≤
            ∫ ω, Δ ω ∂P :=
        integral_mono h_signed_int hΔ_int fun ω ↦ le_abs_self _
      let f : Ω → ℝ := P[Δ | mFun ()]
      have hf_nn : (0 : Ω → ℝ) ≤ᵐ[P] f :=
        condExp_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      have hf_le_H : f ≤ᵐ[P] fun _ ↦ (H : ℝ) := by
        refine (condExp_mono hΔ_int (integrable_const (H : ℝ))
          (abs_inner_θHat_sub_condExp_le_ae hPSRL hθHat_int ℓ j)).trans ?_
        rw [condExp_const (hPSRL.augHist_le ℓ.castSucc) (H : ℝ)]
      have hf_lp : MemLp f 2 P := by
        refine MemLp.of_bound
          ((stronglyMeasurable_condExp (μ := P) (m := mFun ()) (f := Δ)).mono
            (hPSRL.augHist_le ℓ.castSucc)).aestronglyMeasurable (H : ℝ) ?_
        filter_upwards [hf_nn, hf_le_H] with ω h0 hH_ub
        rw [Real.norm_of_nonneg h0]
        exact hH_ub
      have hH_meas : Measurable (augHistMap s a π Vhat ℓ.castSucc) :=
        measurable_augHistMap hPSRL ℓ.castSucc
      have hm_eq : mFun () = MeasurableSpace.comap (augHistMap s a π Vhat ℓ.castSucc)
          inferInstance := augHist_def _ _ _ _ _
      have hdec := condExp_linear_decoupling_centered hH_meas (hθ_lp j) hθHat_lp hX_lp
        (condDistrib_coord_ae_eq_of_augHist hPSRL ℓ j)
        (hm_eq ▸ (postCov_quad_props hPSRL hfeat hθ_lp ℓ j).2.1)
      dsimp only at hdec
      rw [← hm_eq] at hdec
      have hce_eq :=
        condExp_congr_ae (m := mFun ()) (clipped_horizon_quad_ae_eq hPSRL hfeat hθ_lp ℓ j)
      have hdecW : ∀ᵐ ω ∂P, f ω ^ 2 ≤ (d : ℝ) * P[fun ω' ↦ σ₂ ℓ j ω' * pot ℓ j ω' |
          mFun ()] ω := by
        filter_upwards [hdec, hce_eq] with ω hω hce
        dsimp only [f, Δ, X, σ₂, pot]
        rw [hce]
        exact hω
      have hsq_le : (∫ ω, f ω ∂P) ^ 2 ≤ (d : ℝ) * ∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P := by
        calc (∫ ω, f ω ∂P) ^ 2
            ≤ ∫ ω, f ω ^ 2 ∂P := sq_integral_le_integral_sq hf_lp
          _ ≤ ∫ ω, (d : ℝ) *
                P[fun ω' ↦ σ₂ ℓ j ω' * pot ℓ j ω' | mFun ()] ω ∂P :=
              integral_mono_ae hf_lp.integrable_sq (integrable_condExp.const_mul _) hdecW
          _ = (d : ℝ) * ∫ ω, P[fun ω' ↦ σ₂ ℓ j ω' * pot ℓ j ω' | mFun ()] ω ∂P :=
              integral_const_mul _ _
          _ = (d : ℝ) * ∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P := by
              rw [integral_condExp (hPSRL.augHist_le ℓ.castSucc)]
      calc ∫ ω, ⟪θHat ℓ j ω - P[θHat ℓ j | mFun ()] ω, X ω⟫_ℝ ∂P
          ≤ ∫ ω, Δ ω ∂P := hle_abs
        _ = ∫ ω, f ω ∂P := (integral_condExp (hPSRL.augHist_le ℓ.castSucc)).symm
        _ ≤ Real.sqrt ((d : ℝ) * ∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P) :=
            Real.le_sqrt_of_sq_le hsq_le
    rw [hinit, hstage_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hW_int_eq : ∀ ℓ j,
      (∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P) = (∫ ω, σ₂ ℓ j ω ∂P) * (∫ ω, pot ℓ j ω ∂P) := fun ℓ j ↦ by
    have hσ_ae := stageVar_clipped_horizon_ae_eq hPSRL ℓ j
    have hσ_int_eq : (∫ ω, σ₂ ℓ j ω ∂P) = (H : ℝ) ^ 2 := by
      rw [integral_congr_ae hσ_ae, integral_const]; simp
    have hW_int : (∫ ω, σ₂ ℓ j ω * pot ℓ j ω ∂P) = (H : ℝ) ^ 2 * ∫ ω, pot ℓ j ω ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hσ_ae] with ω hσ
      dsimp only [σ₂]
      rw [hσ]
    rw [hσ_int_eq, hW_int]
  have hσ_int_nn : ∀ p : Fin L × Fin H, 0 ≤ ∫ ω, σ₂ p.1 p.2 ω ∂P := fun p ↦ by
    rw [integral_congr_ae (stageVar_clipped_horizon_ae_eq hPSRL p.1 p.2), integral_const]
    simp
  have hpot_int_nn : ∀ p : Fin L × Fin H, 0 ≤ ∫ ω, pot p.1 p.2 ω ∂P := fun p ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [(postCov_quad_props hPSRL hfeat hθ_lp p.1 p.2).2.2,
      stageVar_clipped_horizon_ae_eq hPSRL p.1 p.2] with ω hQ hσ
    change 0 ≤ pot p.1 p.2 ω
    dsimp only [pot, σ₂]
    rw [hσ]
    exact le_min zero_le_one (div_nonneg hQ (sq_nonneg _))
  let A : Fin L × Fin H → ℝ := fun p ↦ Real.sqrt (∫ ω, σ₂ p.1 p.2 ω ∂P)
  let B : Fin L × Fin H → ℝ := fun p ↦ Real.sqrt ((d : ℝ) * ∫ ω, pot p.1 p.2 ω ∂P)
  have hsum_le :
      ∑ ℓ : Fin L, ∫ ω, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
          expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P ≤
        ∑ p : Fin L × Fin H, A p * B p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun ℓ _ ↦ (h_ep ℓ).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [A, B]
    rw [hW_int_eq ℓ j, ← Real.sqrt_mul (hσ_int_nn (ℓ, j))]
    congr 1; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin H)) A B
  have hsum_A :
      (∑ p : Fin L × Fin H, A p ^ 2) = ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P := by
    have hsq : ∀ p : Fin L × Fin H, A p ^ 2 = ∫ ω, σ₂ p.1 p.2 ω ∂P := fun p ↦
      Real.sq_sqrt (hσ_int_nn p)
    simp_rw [hsq]
    rw [Fintype.sum_prod_type]
    have hint_inner : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, σ₂ ℓ j ω) P := fun ℓ ↦
      integrable_finsetSum _ fun j _ ↦ hσ_int ℓ j
    rw [integral_finsetSum _ fun ℓ _ ↦ hint_inner ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (integral_finsetSum _ fun j _ ↦ hσ_int ℓ j).symm
  have hsum_B : (∑ p : Fin L × Fin H, B p ^ 2) =
      (d : ℝ) * ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P := by
    have hsq : ∀ p : Fin L × Fin H, B p ^ 2 = (d : ℝ) * ∫ ω, pot p.1 p.2 ω ∂P := fun p ↦
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (hpot_int_nn p))
    simp_rw [hsq]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    have hint_inner : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, pot ℓ j ω) P := fun ℓ ↦
      integrable_finsetSum _ fun j _ ↦ hpot_int ℓ j
    rw [integral_finsetSum _ fun ℓ _ ↦ hint_inner ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (integral_finsetSum _ fun j _ ↦ hpot_int ℓ j).symm
  rw [hsum_A, hsum_B] at hcs
  have h_prod_nn : 0 ≤ (d : ℝ) * (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P) *
      (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P) := by
    have h1 : 0 ≤ ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P := by
      have hi : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, σ₂ ℓ j ω) P := fun ℓ ↦
        integrable_finsetSum _ fun j _ ↦ hσ_int ℓ j
      rw [integral_finsetSum _ fun ℓ _ ↦ hi ℓ]
      refine Finset.sum_nonneg fun ℓ _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hσ_int ℓ j]
      exact Finset.sum_nonneg fun j _ ↦ hσ_int_nn (ℓ, j)
    have h2 : 0 ≤ ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P := by
      have hi : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, pot ℓ j ω) P := fun ℓ ↦
        integrable_finsetSum _ fun j _ ↦ hpot_int ℓ j
      rw [integral_finsetSum _ fun ℓ _ ↦ hi ℓ]
      refine Finset.sum_nonneg fun ℓ _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hpot_int ℓ j]
      exact Finset.sum_nonneg fun j _ ↦ hpot_int_nn (ℓ, j)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) h1) h2
  rw [hlhs_sum]
  rcases le_or_gt (∑ ℓ : Fin L, ∫ ω, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω))
      (evalPol (π ℓ ω)) - expectedVal (M_lin (fun h ↦ θStar h ω))
      (evalPol (π ℓ ω))) ∂P) 0 with hneg | hpos
  · exact hneg.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le ?_
    calc (∑ ℓ : Fin L, ∫ ω, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
            expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P) ^ 2
        ≤ (∑ p : Fin L × Fin H, A p * B p) ^ 2 := pow_le_pow_left₀ hpos.le hsum_le 2
      _ ≤ (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P) *
            ((d : ℝ) * ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P) := hcs
      _ = (d : ℝ) * (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P) *
            (∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P) := by ring

end RegretDecompositions

end Papers.arxiv_2403_11175

end
end
