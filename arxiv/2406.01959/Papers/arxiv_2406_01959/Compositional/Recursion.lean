module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Compositional.ProductBounds

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Compositional Ada-STORM: Outer Estimator `v_t - G_t` Recursion

Conditional mini-batch variance reduction for `v₀ - G₀` and weighted/unweighted STORM error
recursions for `v_t - G_t` (`G_t := (dg x_t)† (gradf u_t)`, `arXiv:2406.01959v2`, Appendix C,
`eq. 881-890`).

## Main declarations

* `Papers.arxiv_2406_01959.compositionalStorm_v_weighted_error_sum_le`,
  `Papers.arxiv_2406_01959.compositionalStorm_v_unweighted_error_sum_le`: weighted and unweighted
  `v_t - G_t` STORM error bounds.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_01959

private lemma compositional_integral_le_add₄_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g a b c d : Ω → ℝ} (hg : Integrable g P) (ha : Integrable a P)
    (hb : Integrable b P) (hc : Integrable c P) (hd : Integrable d P)
    (hle : g ≤ᵐ[P] fun ω ↦ a ω + b ω + c ω + d ω) :
    ∫ ω, g ω ∂P ≤ ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P + ∫ ω, d ω ∂P := by
  have hab : Integrable (fun ω ↦ a ω + b ω) P := ha.add hb
  have habc : Integrable (fun ω ↦ a ω + b ω + c ω) P := hab.add hc
  calc ∫ ω, g ω ∂P ≤ ∫ ω, (a ω + b ω + c ω + d ω) ∂P := integral_mono_ae hg (habc.add hd) hle
    _ = ∫ ω, (a ω + b ω + c ω) ∂P + ∫ ω, d ω ∂P := integral_add habc hd
    _ = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P + ∫ ω, d ω ∂P := by
        rw [integral_add hab hc, integral_add ha hb]

private lemma compositional_integral_norm_sub_mean_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : Ω → E} {c : E} (hU_L2 : MemLp U 2 P)
    (hU_mean : ∫ ω, U ω ∂P = c) :
    ∫ ω, ‖U ω - c‖ ^ 2 ∂P ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P := by
  have hce_bot : P[U | ⊥] =ᵐ[P] fun _ ↦ c := by
    rw [condExp_bot' U]
    exact Eventually.of_forall fun _ ↦ by
      rw [hU_mean, measureReal_def, measure_univ, ENNReal.toReal_one, inv_one, one_smul]
  have h1 := integral_mono_ae integrable_condExp integrable_condExp
    (ProbabilityTheory.condExp_norm_sub_condExp_sq_ae_le (bot_le : ⊥ ≤ mΩ)
      hU_L2 stronglyMeasurable_const (memLp_const c) hce_bot)
  rwa [integral_condExp bot_le, integral_condExp bot_le] at h1

private lemma compositional_norm_add₂_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

section OuterRecursion

variable {H₁ H₂ Ξ Ζ Ω : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma compositionalStorm_v_init_sq_le (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν)
    {T : ℕ} (hT : 1 ≤ T) (α : ℝ) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
    (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
    (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν) (hξ0_map : ∀ i, P.map (ξ₀ i) = μ)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P) :
    ∫ ω, ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω -
      (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω)).adjoint
        (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω))‖ ^ 2 ∂P ≤
      2 * prob.C ^ 2 * prob.σ ^ 2 / (adaStormB₀ T : ℝ) := by
  let B₀ := adaStormB₀ T
  have hB₀_pos : 0 < B₀ := adaStormB₀_pos hT
  have hB₀_ne : (B₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB₀_pos.ne'
  have hm₀_le : compositionalU0Sigma ζ_u0 ≤ mΩ := iSup_le fun j ↦ (hζu0_meas j).comap_le
  let mFam := compositionalSigmaFam (Ξ := Ξ) (Ζ := Ζ) ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
  have hmFam_le := compositionalSigmaFam_le hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas
  have hiIndep := compositional_iIndep (Ξ := Ξ) (Ζ := Ζ) hIndep
  let u₀ : Ω → H₂ := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0
  have hu₀_meas : Measurable[compositionalU0Sigma ζ_u0] u₀ := by
    let : MeasurableSpace Ω := compositionalU0Sigma ζ_u0
    have heq : u₀ = fun ω ↦ (B₀ : ℝ)⁻¹ • ∑ j : Fin B₀, prob.gEst prob.x₀ (ζ_u0 j ω) :=
      funext fun ω ↦ compositionalStormU_zero _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [heq]
    exact measurable_const.smul (Finset.measurable_sum Finset.univ fun j _ ↦
      (prob.hGEst_meas prob.x₀).measurable.comp
        (Measurable.of_comap_le (le_iSup (fun r ↦ mΖ.comap (ζ_u0 r)) j)))
  let Zpair : Fin B₀ → Ω → Ξ × Ζ := fun i ω ↦ (ξ₀ i ω, ζ_v0 i ω)
  have hZ_meas : ∀ i, Measurable (Zpair i) := fun i ↦ (hξ0_meas i).prodMk (hζv0_meas i)
  have hZ_map : ∀ i, P.map (Zpair i) = μ.prod ν := fun i ↦ by
    have hindFun : IndepFun (ξ₀ i) (ζ_v0 i) P :=
      indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦
        (Indep_iff _ _ P).1 (hiIndep.indep (i := .xi0 i) (j := .zv0 i) (by simp))
          _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    change P.map (fun ω ↦ (ξ₀ i ω, ζ_v0 i ω)) = μ.prod ν
    rw [hindFun.map_prod_eq_prod_map_map (hξ0_meas i).aemeasurable (hζv0_meas i).aemeasurable,
      hξ0_map i, hζv0_map i]
  let φ : H₂ → Ξ × Ζ → H₁ := fun y p ↦
    (prob.dgEst prob.x₀ p.2).adjoint (prob.gradfEst y p.1) -
      (prob.dg prob.x₀).adjoint (prob.gradf y)
  have hφ_cont : ∀ p : Ξ × Ζ, Continuous (fun y : H₂ ↦ φ y p) := fun p ↦
    (((compositional_hEst_caratheodory prob).1 p).comp
      (continuous_const.prodMk continuous_id)).sub
      ((prob.dg prob.x₀).adjoint.continuous.comp prob.continuous_gradf)
  have hφ_meas : ∀ y : H₂, StronglyMeasurable (φ y) := fun y ↦
    ((compositional_hEst_caratheodory prob).2 (prob.x₀, y)).sub stronglyMeasurable_const
  have hφ_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ_cont hφ_meas
  have hφ_int : ∀ i y, Integrable (fun p ↦ ‖φ y p‖ ^ 2) (P.map (Zpair i)) := fun i y ↦ by
    rw [hZ_map i]
    have hdom : Integrable (fun p : Ξ × Ζ ↦
        2 * ‖(prob.dgEst prob.x₀ p.2).adjoint (prob.gradfEst y p.1)‖ ^ 2 +
          2 * ‖(prob.dg prob.x₀).adjoint (prob.gradf y)‖ ^ 2) (μ.prod ν) :=
      ((compositional_hEst_sq_le prob prob.x₀ y).1.const_mul 2).add (integrable_const _)
    exact hdom.mono' ((hφ_meas y).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [φ]
      simpa only [sub_eq_add_neg, norm_neg] using compositional_norm_add₂_sq_le
        ((prob.dgEst prob.x₀ p.2).adjoint (prob.gradfEst y p.1))
        (-((prob.dg prob.x₀).adjoint (prob.gradf y))))
  have hφ_bd : ∀ i y, ∫ p, ‖φ y p‖ ^ 2 ∂(P.map (Zpair i)) ≤ 2 * prob.C ^ 2 * prob.σ ^ 2 :=
    fun i y ↦ by rw [hZ_map i]; exact compositional_hEst_var_sq_le prob prob.x₀ y
  have hind_Z_m0 : ∀ i, Indep ((mΞ.prod mΖ).comap (Zpair i)) (compositionalU0Sigma ζ_u0) P :=
    fun i ↦ by
    let S : Set (CompositionalOracleIdx B₀) := {.xi0 i, .zv0 i}
    let U : Set (CompositionalOracleIdx B₀) := {k | ∃ r, k = .zu0 r}
    have hdisj : Disjoint S U := by
      rw [Set.disjoint_left]; rintro k (rfl | rfl) ⟨r, hr⟩ <;> cases hr
    have hind := ProbabilityTheory.indep_iSup_of_disjoint hmFam_le hiIndep hdisj
    have hS : (⨆ k ∈ S, mFam k) = (mΞ.prod mΖ).comap (Zpair i) := by
      rw [MeasurableSpace.comap_prodMk]
      refine le_antisymm (iSup₂_le fun k hk ↦ by rcases hk with rfl | rfl; exacts [le_sup_left,
        le_sup_right]) (sup_le
        (le_iSup₂ (f := fun k (_ : k ∈ S) ↦ mFam k) (.xi0 i) (Or.inl rfl))
        (le_iSup₂ (f := fun k (_ : k ∈ S) ↦ mFam k) (.zv0 i) (Or.inr rfl)))
    have hU : (⨆ k ∈ U, mFam k) = compositionalU0Sigma ζ_u0 :=
      le_antisymm (iSup₂_le fun k ⟨r, hr⟩ ↦ hr ▸ le_iSup (fun s ↦ mΖ.comap (ζ_u0 s)) r)
        (iSup_le fun r ↦ le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (.zu0 r) ⟨r, rfl⟩)
    rwa [hS, hU] at hind
  let W : Fin B₀ → Ω → H₁ := fun i ω ↦ φ (u₀ ω) (Zpair i ω)
  have h2c2_nn : 0 ≤ 2 * prob.C ^ 2 * prob.σ ^ 2 := by positivity
  have hW_L2 : ∀ i, MemLp (W i) 2 P := fun i ↦
    memLp_two_comp_prodMk_of_indep hm₀_le hu₀_meas (hZ_meas i) (hind_Z_m0 i) hφ_sm
      (hφ_int i) (hφ_bd i) (fun _ ↦ h2c2_nn) (integrable_const _)
  have hW_var : ∀ i, ∫ ω, ‖W i ω‖ ^ 2 ∂P ≤ 2 * prob.C ^ 2 * prob.σ ^ 2 := fun i ↦ by
    have hce := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep hm₀_le hu₀_meas
      (hZ_meas i) (hind_Z_m0 i) hφ_sm (hφ_int i) (hφ_bd i) (fun _ ↦ h2c2_nn)
      (integrable_const _)
    have h1 :=
      integral_mono_ae (integrable_condExp (m := compositionalU0Sigma ζ_u0)) (integrable_const _)
        hce
    rwa [integral_condExp hm₀_le, integral_const, probReal_univ, one_smul] at h1
  let mi : Fin B₀ → MeasurableSpace Ω := fun i ↦
    compositionalU0Sigma ζ_u0 ⊔ (mΞ.prod mΖ).comap (Zpair i)
  have hmi_le : ∀ i, mi i ≤ mΩ := fun i ↦ sup_le hm₀_le (hZ_meas i).comap_le
  have hWi_sm : ∀ i, StronglyMeasurable[mi i] (W i) := fun i ↦ by
    let : MeasurableSpace Ω := mi i
    exact (hφ_sm.measurable.comp ((hu₀_meas.mono le_sup_left le_rfl).prodMk
      (Measurable.of_comap_le le_sup_right))).stronglyMeasurable
  have hind_Z_mi : ∀ i j : Fin B₀, i ≠ j → Indep ((mΞ.prod mΖ).comap (Zpair j)) (mi i) P := by
    intro i j hij
    let S : Set (CompositionalOracleIdx B₀) := {.xi0 j, .zv0 j}
    let U : Set (CompositionalOracleIdx B₀) :=
      {k | (∃ r, k = .zu0 r) ∨ k = .xi0 i ∨ k = .zv0 i}
    have hdisj : Disjoint S U := by
      rw [Set.disjoint_left]; rintro k (rfl | rfl) (⟨r, hr⟩ | hr | hr)
      · cases hr
      · exact hij (CompositionalOracleIdx.xi0.inj hr).symm
      · cases hr
      · cases hr
      · cases hr
      · exact hij (CompositionalOracleIdx.zv0.inj hr).symm
    have hind := ProbabilityTheory.indep_iSup_of_disjoint hmFam_le hiIndep hdisj
    have hS : (⨆ k ∈ S, mFam k) = (mΞ.prod mΖ).comap (Zpair j) := by
      rw [MeasurableSpace.comap_prodMk]
      refine le_antisymm (iSup₂_le fun k hk ↦ by rcases hk with rfl | rfl; exacts [le_sup_left,
        le_sup_right]) (sup_le
        (le_iSup₂ (f := fun k (_ : k ∈ S) ↦ mFam k) (.xi0 j) (Or.inl rfl))
        (le_iSup₂ (f := fun k (_ : k ∈ S) ↦ mFam k) (.zv0 j) (Or.inr rfl)))
    have hU : (⨆ k ∈ U, mFam k) = mi i := by
      refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (sup_le (iSup_le fun r ↦ ?_) ?_)
      · rcases hk with ⟨r, rfl⟩ | rfl | rfl
        · exact le_sup_of_le_left (le_iSup (fun s ↦ mΖ.comap (ζ_u0 s)) r)
        · exact le_sup_of_le_right (by rw [MeasurableSpace.comap_prodMk]; exact le_sup_left)
        · exact le_sup_of_le_right (by rw [MeasurableSpace.comap_prodMk]; exact le_sup_right)
      · exact le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (.zu0 r) (Or.inl ⟨r, rfl⟩)
      · rw [MeasurableSpace.comap_prodMk]
        exact sup_le (le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (.xi0 i) (Or.inr (Or.inl rfl)))
          (le_iSup₂ (f := fun k (_ : k ∈ U) ↦ mFam k) (.zv0 i) (Or.inr (Or.inr rfl)))
    rwa [hS, hU] at hind
  have hoffdiag : ∀ i j : Fin B₀, i ≠ j → ∫ ω, ⟪W i ω, W j ω⟫ ∂P = 0 := by
    intro i j hij
    have hWj_ce : P[W j | mi i] =ᵐ[P] 0 := by
      filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
        (hmi_le i) (hu₀_meas.mono le_sup_left le_rfl) (hZ_meas j) (hind_Z_mi i j hij)
        hφ_cont hφ_meas ((hW_L2 j).integrable one_le_two)] with ω hω
      rw [hω, Pi.zero_apply, hZ_map j]; dsimp only [φ]
      have hint_h : Integrable (fun p : Ξ × Ζ ↦
          (prob.dgEst prob.x₀ p.2).adjoint (prob.gradfEst (u₀ ω) p.1)) (μ.prod ν) :=
        ((memLp_two_iff_integrable_sq_norm
          ((compositional_hEst_caratheodory prob).2 (prob.x₀, u₀ ω)).aestronglyMeasurable).2
          (compositional_hEst_sq_le prob prob.x₀ (u₀ ω)).1).integrable one_le_two
      rw [integral_sub hint_h (integrable_const _), compositional_hEst_unbiased,
        integral_const, probReal_univ, one_smul, sub_self]
    have hinner_int : Integrable (fun ω ↦ ⟪W i ω, W j ω⟫) P :=
      (hW_L2 i).integrable_inner (hW_L2 j)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ : H₁ →L[ℝ] H₁ →L[ℝ] ℝ)
      (hWi_sm i) hinner_int ((hW_L2 j).integrable one_le_two)
    have hzero : P[fun ω ↦ ⟪W i ω, W j ω⟫ | mi i] =ᵐ[P] 0 := by
      filter_upwards [hpull, hWj_ce] with ω hp hz
      change P[fun ω ↦ ⟪W i ω, W j ω⟫ | mi i] ω = 0
      have hp' : P[fun ω ↦ ⟪W i ω, W j ω⟫ | mi i] ω = ⟪W i ω, P[W j | mi i] ω⟫ := hp
      rw [hp', hz, Pi.zero_apply, inner_zero_right]
    calc ∫ ω, ⟪W i ω, W j ω⟫ ∂P
        = ∫ ω, P[fun ω ↦ ⟪W i ω, W j ω⟫ | mi i] ω ∂P := (integral_condExp (hmi_le i)).symm
      _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae hzero
      _ = 0 := integral_zero Ω ℝ
  have hint_ij : ∀ i j : Fin B₀, Integrable (fun ω ↦ ⟪W i ω, W j ω⟫) P := fun i j ↦
    (hW_L2 i).integrable_inner (hW_L2 j)
  have hnorm_eq : ∀ ω, ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω -
      (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω)).adjoint (prob.gradf (u₀ ω))‖ ^ 2 =
      (B₀ : ℝ)⁻¹ ^ 2 * ∑ i : Fin B₀, ∑ j : Fin B₀, ⟪W i ω, W j ω⟫ := fun ω ↦ by
    have hB₀_ne' : (adaStormB₀ T : ℝ) ≠ 0 := hB₀_ne
    have hv_eq : compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω -
        (prob.dg prob.x₀).adjoint (prob.gradf (u₀ ω)) =
        (B₀ : ℝ)⁻¹ • ∑ i : Fin B₀, W i ω := by
      rw [compositionalStormV_zero]
      dsimp only [W, φ, Zpair, u₀, B₀]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hB₀_ne', one_smul]
    rw [compositionalStormX_zero, hv_eq, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  calc ∫ ω, ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω -
        (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω)).adjoint (prob.gradf (u₀ ω))‖ ^ 2 ∂P
      = ∫ ω, (B₀ : ℝ)⁻¹ ^ 2 * ∑ i : Fin B₀, ∑ j : Fin B₀, ⟪W i ω, W j ω⟫ ∂P :=
        integral_congr_ae (Eventually.of_forall hnorm_eq)
    _ = (B₀ : ℝ)⁻¹ ^ 2 * ∑ i : Fin B₀, ∑ j : Fin B₀, ∫ ω, ⟪W i ω, W j ω⟫ ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
    _ = (B₀ : ℝ)⁻¹ ^ 2 * ∑ i : Fin B₀, ∫ ω, ‖W i ω‖ ^ 2 ∂P := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [real_inner_self_eq_norm_sq]
        · exact fun j _ hji ↦ hoffdiag i j hji.symm
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    _ ≤ (B₀ : ℝ)⁻¹ ^ 2 * ∑ _i : Fin B₀, (2 * prob.C ^ 2 * prob.σ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hW_var i) (sq_nonneg _)
    _ = 2 * prob.C ^ 2 * prob.σ ^ 2 / (B₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hB₀_ne]

private lemma compositionalStorm_v_one_step_condExp
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα : 0 ≤ α) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
    (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
    (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
    (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
    (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P) (t : ℕ) :
    P[fun ω ↦ ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
      (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω)).adjoint
        (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω))‖ ^ 2 |
      compositionalInnerFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas t] ≤ᵐ[P]
    fun ω ↦ (1 - adaStormBeta T) *
        ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)).adjoint
            (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω))‖ ^ 2 +
      4 * prob.C ^ 2 * prob.L ^ 2 *
        ((compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 +
          ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
            compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2) +
      4 * prob.C ^ 2 * prob.σ ^ 2 * (adaStormBeta T) ^ 2 := by
  let 𝒢 := compositionalInnerFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  let G : ℕ → Ω → H₁ := fun k ω ↦ (prob.dg (x k ω)).adjoint (prob.gradf (u k ω))
  let ev : ℕ → Ω → H₁ := fun k ω ↦ v k ω - G k ω
  obtain ⟨hvt_meas, hxt_meas, hut_meas, hxt1_meas, hut1_meas_G, _, _,
      hxt_L2, hut_L2, hxt1_L2, hut1_L2⟩ :=
    compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t t le_rfl
  have hG_cont : Continuous (fun q : H₁ × H₂ ↦ (prob.dg q.1).adjoint (prob.gradf q.2)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.comp
      (prob.continuous_dg.comp continuous_fst)).clm_apply
      (prob.continuous_gradf.comp continuous_snd)
  have hevt_meas : StronglyMeasurable[𝒢 t] (ev t) := by
    let : MeasurableSpace Ω := 𝒢 t
    have hvt_G : Measurable[𝒢 t] (v t) := hvt_meas.mono le_sup_left le_rfl
    have hxt_G : Measurable[𝒢 t] (x t) := hxt_meas.mono le_sup_left le_rfl
    have hut_G : Measurable[𝒢 t] (u t) := hut_meas.mono le_sup_left le_rfl
    exact (hvt_G.sub (hG_cont.measurable.comp (hxt_G.prodMk hut_G))).stronglyMeasurable
  have hevt_L2 : MemLp (ev t) 2 P :=
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t).2.1
  have hind := compositional_indep_xi_zv hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hIndep t
  let Z : Ω → Ξ × Ζ := fun ω ↦ (ξ t ω, ζ_v t ω)
  have hZ_meas : Measurable Z := (hξ_meas t).prodMk (hζv_meas t)
  have hZ_map : P.map Z = μ.prod ν :=
    compositional_map_xi_zv hξ_meas hζv_meas hξ_map hζv_map hIndep t
  let h_est : H₁ × H₂ → Ξ × Ζ → H₁ := fun q p ↦
    (prob.dgEst q.1 p.2).adjoint (prob.gradfEst q.2 p.1)
  let G_det : H₁ × H₂ → H₁ := fun q ↦ (prob.dg q.1).adjoint (prob.gradf q.2)
  let φ₁ : (H₁ × H₂) × (H₁ × H₂) → Ξ × Ζ → H₁ := fun r p ↦
    (h_est r.1 p - h_est r.2 p) - (G_det r.1 - G_det r.2)
  let φ₂ : H₁ × H₂ → Ξ × Ζ → H₁ := fun q p ↦ h_est q p - G_det q
  let X₁ : Ω → (H₁ × H₂) × (H₁ × H₂) := fun ω ↦ ((x (t + 1) ω, u (t + 1) ω), (x t ω, u t ω))
  let X₂ : Ω → H₁ × H₂ := fun ω ↦ (x t ω, u t ω)
  let δ₁ : Ω → H₁ := fun ω ↦ φ₁ (X₁ ω) (Z ω)
  let δ₂ : Ω → H₁ := fun ω ↦ φ₂ (X₂ ω) (Z ω)
  have hX₂_meas : Measurable[𝒢 t] X₂ :=
    (hxt_meas.mono le_sup_left le_rfl).prodMk (hut_meas.mono le_sup_left le_rfl)
  have hX₁_meas : Measurable[𝒢 t] X₁ :=
    ((hxt1_meas.mono le_sup_left le_rfl).prodMk hut1_meas_G).prodMk hX₂_meas
  have hh_cara := compositional_hEst_caratheodory prob
  have hφ₁_cont : ∀ p : Ξ × Ζ, Continuous (fun r : (H₁ × H₂) × (H₁ × H₂) ↦ φ₁ r p) := fun p ↦
    (((hh_cara.1 p).comp continuous_fst).sub ((hh_cara.1 p).comp continuous_snd)).sub
      ((hG_cont.comp continuous_fst).sub (hG_cont.comp continuous_snd))
  have hφ₁_meas : ∀ r : (H₁ × H₂) × (H₁ × H₂), StronglyMeasurable (φ₁ r) := fun r ↦
    ((hh_cara.2 r.1).sub (hh_cara.2 r.2)).sub stronglyMeasurable_const
  have hφ₁_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ₁_cont hφ₁_meas
  have hφ₂_cont : ∀ p : Ξ × Ζ, Continuous (fun q : H₁ × H₂ ↦ φ₂ q p) := fun p ↦
    (hh_cara.1 p).sub hG_cont
  have hφ₂_meas : ∀ q : H₁ × H₂, StronglyMeasurable (φ₂ q) := fun q ↦
    (hh_cara.2 q).sub stronglyMeasurable_const
  have hφ₂_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ₂_cont hφ₂_meas
  have hh_L2 : ∀ q : H₁ × H₂, MemLp (h_est q) 2 (μ.prod ν) := fun q ↦
    (memLp_two_iff_integrable_sq_norm (hh_cara.2 q).aestronglyMeasurable).2
      (compositional_hEst_sq_le prob q.1 q.2).1
  have hφ₁_int : ∀ r, Integrable (fun p ↦ ‖φ₁ r p‖ ^ 2) (P.map Z) := fun r ↦ by
    rw [hZ_map]
    exact (((hh_L2 r.1).sub (hh_L2 r.2)).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  let M₁ : (H₁ × H₂) × (H₁ × H₂) → ℝ := fun r ↦
    2 * prob.C ^ 2 * prob.L ^ 2 * ‖r.1.1 - r.2.1‖ ^ 2 +
      2 * prob.C ^ 2 * prob.L ^ 2 * ‖r.1.2 - r.2.2‖ ^ 2
  have hφ₁_bd : ∀ r, ∫ p, ‖φ₁ r p‖ ^ 2 ∂(P.map Z) ≤ M₁ r := fun r ↦ by
    rw [hZ_map]
    have hmean : ∫ p, (h_est r.1 p - h_est r.2 p) ∂(μ.prod ν) = G_det r.1 - G_det r.2 := by
      rw [integral_sub ((hh_L2 r.1).integrable one_le_two) ((hh_L2 r.2).integrable one_le_two),
        compositional_hEst_unbiased prob r.1.1 r.1.2,
        compositional_hEst_unbiased prob r.2.1 r.2.2]
    exact (compositional_integral_norm_sub_mean_sq_le ((hh_L2 r.1).sub (hh_L2 r.2)) hmean).trans
      (compositional_hEst_smooth_sq_le prob r.1.1 r.2.1 r.1.2 r.2.2)
  have hM₁_int : Integrable (fun ω ↦ M₁ (X₁ ω)) P :=
    (((hxt1_L2.sub hxt_L2).integrable_norm_pow (by norm_num)).const_mul _).add
      (((hut1_L2.sub hut_L2).integrable_norm_pow (by norm_num)).const_mul _)
  have hδ₁_L2 : MemLp δ₁ 2 P := memLp_two_comp_prodMk_of_indep (𝒢.le t) hX₁_meas hZ_meas hind
    hφ₁_sm hφ₁_int hφ₁_bd (fun r ↦ by dsimp only [M₁]; positivity) hM₁_int
  have hφ₂_int : ∀ q, Integrable (fun p ↦ ‖φ₂ q p‖ ^ 2) (P.map Z) := fun q ↦ by
    rw [hZ_map]; exact ((hh_L2 q).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hφ₂_bd : ∀ q, ∫ p, ‖φ₂ q p‖ ^ 2 ∂(P.map Z) ≤ 2 * prob.C ^ 2 * prob.σ ^ 2 := fun q ↦ by
    rw [hZ_map]; exact compositional_hEst_var_sq_le prob q.1 q.2
  have hδ₂_L2 : MemLp δ₂ 2 P := memLp_two_comp_prodMk_of_indep (𝒢.le t) hX₂_meas hZ_meas hind
    hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ by positivity) (integrable_const _)
  have hδ₁_zero : P[δ₁ | 𝒢 t] =ᵐ[P] 0 := by
    filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
      (𝒢.le t) hX₁_meas hZ_meas hind hφ₁_cont hφ₁_meas (hδ₁_L2.integrable one_le_two)] with ω hω
    rw [hω, Pi.zero_apply, hZ_map]; dsimp only [φ₁]
    have h12 : Integrable (fun z ↦ h_est (X₁ ω).1 z - h_est (X₁ ω).2 z) (μ.prod ν) :=
      ((hh_L2 (X₁ ω).1).sub (hh_L2 (X₁ ω).2)).integrable one_le_two
    rw [integral_sub h12 (integrable_const _),
      integral_sub ((hh_L2 (X₁ ω).1).integrable one_le_two)
        ((hh_L2 (X₁ ω).2).integrable one_le_two),
      compositional_hEst_unbiased prob (X₁ ω).1.1 (X₁ ω).1.2,
      compositional_hEst_unbiased prob (X₁ ω).2.1 (X₁ ω).2.2,
      integral_const, probReal_univ, one_smul, sub_self]
  have hδ₂_zero : P[δ₂ | 𝒢 t] =ᵐ[P] 0 := by
    filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
      (𝒢.le t) hX₂_meas hZ_meas hind hφ₂_cont hφ₂_meas (hδ₂_L2.integrable one_le_two)] with ω hω
    rw [hω, Pi.zero_apply, hZ_map]; dsimp only [φ₂]
    rw [integral_sub ((hh_L2 (X₂ ω)).integrable one_le_two) (integrable_const _),
      compositional_hEst_unbiased prob (X₂ ω).1 (X₂ ω).2,
      integral_const, probReal_univ, one_smul, sub_self]
  have hstep : ev (t + 1) =ᵐ[P] fun ω ↦ (1 - β) • ev t ω + δ₁ ω + β • δ₂ ω :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [ev, G, δ₁, δ₂, φ₁, φ₂, h_est, G_det, X₁, X₂, Z, v, x, u, β]
      rw [compositionalStormV_succ]; module
  have hstorm := ProbabilityTheory.condExp_storm_error_sq_le (𝒢.le t)
    (adaStormBeta_pos hT).le (adaStormBeta_le_one hT) hevt_meas hevt_L2 hδ₁_L2 hδ₂_L2
    hδ₁_zero hδ₂_zero hstep
  have hbd₁ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (𝒢.le t) hX₁_meas
    hZ_meas hind hφ₁_sm hφ₁_int hφ₁_bd (fun r ↦ by dsimp only [M₁]; positivity) hM₁_int
  have hbd₂ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (𝒢.le t) hX₂_meas
    hZ_meas hind hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ by positivity) (integrable_const _)
  filter_upwards [hstorm, hbd₁, hbd₂] with ω hst h1 h2
  have hM₁_eq : M₁ (X₁ ω) = 2 * prob.C ^ 2 * prob.L ^ 2 * ((η t ω) ^ 2 * ‖v t ω‖ ^ 2) +
      2 * prob.C ^ 2 * prob.L ^ 2 * ‖u (t + 1) ω - u t ω‖ ^ 2 := by
    dsimp only [M₁, X₁, x, η, v, u]
    rw [compositionalStormX_succ, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _), mul_pow]
  rw [hM₁_eq] at h1
  have h1' := mul_le_mul_of_nonneg_left h1 zero_le_two
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (sq_nonneg β))
  change 2 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | 𝒢 t] ω ≤ _ at h1'
  change 2 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | 𝒢 t] ω ≤
    2 * β ^ 2 * (2 * prob.C ^ 2 * prob.σ ^ 2) at h2'
  dsimp only [ev, G, v, x, u, η, β] at hst h1' h2'
  have hgoal : P[fun ω ↦ ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
    (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω)).adjoint
      (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω))‖ ^ 2 | 𝒢 t] ω ≤
      (1 - adaStormBeta T) *
        ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)).adjoint
            (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω))‖ ^ 2 +
      4 * prob.C ^ 2 * prob.L ^ 2 *
        ((compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 +
          ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
            compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2) +
      4 * prob.C ^ 2 * prob.σ ^ 2 * (adaStormBeta T) ^ 2 := by
    linarith
  exact hgoal

section PublicOuter

variable (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
  {α : ℝ} (hα : 0 ≤ α) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
  {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
  (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
  (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
  (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
  (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
  (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Weighted STORM finite-horizon outer error bound `∑ 𝔼[η_t ‖v_t - G_t‖²]` (eq. 889–890). -/
theorem compositionalStorm_v_weighted_error_sum_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
        ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)).adjoint
            (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω))‖ ^ 2 ∂P ≤
      6 * prob.C ^ 2 * prob.σ ^ 2 +
        (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P +
        (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
              ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                  T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
                compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                  T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P := by
  let 𝒢 := compositionalInnerFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  let ev : ℕ → Ω → H₁ := fun k ω ↦ v k ω - (prob.dg (x k ω)).adjoint (prob.gradf (u k ω))
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hev_L2 : ∀ k, MemLp (ev k) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).2.1
  have hη_nn : ∀ k ω, 0 ≤ η k ω := fun k ω ↦
    compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _
  have hη_bd : ∀ k ω, η k ω ≤ (adaStormM T)⁻¹ := fun k ω ↦
    compositionalStormEta_le_inv hT hα _ _ _ _ _ _ _ _ _ _ _ _
  have hη_int := compositionalStorm_eta_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hη3v_int : ∀ k, Integrable (fun ω ↦ (η k ω) ^ 3 * ‖v k ω‖ ^ 2) P := fun k ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k 3
      (hml k k le_rfl).2.2.2.2.2.2.1
  have hηdu_int : ∀ k, Integrable (fun ω ↦ η k ω * ‖u (k + 1) ω - u k ω‖ ^ 2) P := fun k ↦ by
    simpa only [pow_one, Pi.sub_apply] using compositionalStorm_eta_pow_mul_norm_sq_integrable
      prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map
      hζu_map hζv_map hξ_map hIndep k 1
      ((hml k k le_rfl).2.2.2.2.2.2.2.2.2.2.sub (hml k k le_rfl).2.2.2.2.2.2.2.2.1)
  have hηev_int : ∀ j k, Integrable (fun ω ↦ η j ω * ‖ev k ω‖ ^ 2) P := fun j k ↦ by
    simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα
      hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map
      hζv_map hξ_map hIndep j 1 (hev_L2 k)
  let A_seq : ℕ → ℝ := fun t ↦
    2 * prob.C ^ 2 * prob.L ^ 2 *
      (∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P + ∫ ω, η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P)
  let B_seq : ℕ → ℝ := fun t ↦ 2 * prob.C ^ 2 * prob.σ ^ 2 * ∫ ω, η t ω ∂P
  have hstep : ∀ t < T, ∫ ω, η t ω * ‖ev (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, η t ω * ‖ev t ω‖ ^ 2 ∂P + 2 * A_seq t + 2 * β ^ 2 * B_seq t := fun t _ ↦ by
    have hce := compositionalStorm_v_one_step_condExp prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t
    have hη_G : StronglyMeasurable[𝒢 t] (η t) := by
      have hm_G : Measurable[𝒢 t] (η t) :=
        (hml t t le_rfl).2.2.2.2.2.1.mono (le_sup_left : _ ≤ 𝒢 t) le_rfl
      let : MeasurableSpace Ω := 𝒢 t
      exact hm_G.stronglyMeasurable
    have hpull := condExp_stronglyMeasurable_mul_of_bound (𝒢.le t) hη_G
      ((hev_L2 (t + 1)).integrable_norm_pow (by norm_num)) (adaStormM T)⁻¹
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hη_nn t ω)]; exact hη_bd t ω)
    have hce_mul : P[fun ω ↦ η t ω * ‖ev (t + 1) ω‖ ^ 2 | 𝒢 t] ≤ᵐ[P] fun ω ↦
        (1 - β) * (η t ω * ‖ev t ω‖ ^ 2) +
          4 * prob.C ^ 2 * prob.L ^ 2 * ((η t ω) ^ 3 * ‖v t ω‖ ^ 2) +
          4 * prob.C ^ 2 * prob.L ^ 2 * (η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2) +
          (4 * prob.C ^ 2 * prob.σ ^ 2 * β ^ 2) * η t ω := by
      filter_upwards [hpull, hce] with ω hp hc
      have hp' : P[(fun ω ↦ η t ω * ‖ev (t + 1) ω‖ ^ 2) | 𝒢 t] ω =
          η t ω * P[(fun ω ↦ ‖ev (t + 1) ω‖ ^ 2) | 𝒢 t] ω := hp
      rw [hp']; exact (mul_le_mul_of_nonneg_left hc (hη_nn t ω)).trans_eq (by ring)
    have hint := compositional_integral_le_add₄_ae (integrable_condExp (m := 𝒢 t))
      ((hηev_int t t).const_mul (1 - β))
      ((hη3v_int t).const_mul (4 * prob.C ^ 2 * prob.L ^ 2))
      ((hηdu_int t).const_mul (4 * prob.C ^ 2 * prob.L ^ 2))
      ((hη_int t).const_mul (4 * prob.C ^ 2 * prob.σ ^ 2 * β ^ 2)) hce_mul
    rw [integral_condExp (𝒢.le t), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hint
    dsimp only [A_seq, B_seq]; linarith
  have htel := ProbabilityTheory.integral_storm_weighted_error_sum_le
    (adaStormBeta_pos hT) (T := T) (η := η) (e := ev) (A := A_seq) (B := B_seq)
    (Eventually.of_forall (hη_nn 0)) (fun t _ ↦ Eventually.of_forall (hη_nn t))
    (fun t _ ↦ Eventually.of_forall fun ω ↦
      compositionalStormEta_antitone hT hα prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v ω (Nat.le_succ t))
    (fun t _ ↦ hηev_int t t) (fun t _ ↦ hηev_int t (t + 1)) hstep
  have hinit_le : β⁻¹ * ∫ ω, η 0 ω * ‖ev 0 ω‖ ^ 2 ∂P ≤ 2 * prob.C ^ 2 * prob.σ ^ 2 := by
    have hint0 := integral_mono (hηev_int 0 0)
      ((hev_L2 0).integrable_norm_pow (by norm_num) |>.const_mul (adaStormM T)⁻¹)
      fun ω ↦ mul_le_mul_of_nonneg_right (hη_bd 0 ω) (sq_nonneg _)
    rw [integral_const_mul] at hint0
    have hmul0 := mul_le_mul_of_nonneg_left
      (hint0.trans (mul_le_mul_of_nonneg_left
        (compositionalStorm_v_init_sq_le prob hT α hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
          hξ_meas hζv0_map hξ0_map hIndep) (inv_nonneg.2 (adaStormM_pos hT).le)))
      (inv_nonneg.2 (adaStormBeta_pos hT).le)
    rw [show β⁻¹ * ((adaStormM T)⁻¹ * (2 * prob.C ^ 2 * prob.σ ^ 2 / (adaStormB₀ T : ℝ))) =
      (β⁻¹ * (adaStormM T)⁻¹ / (adaStormB₀ T : ℝ)) * (2 * prob.C ^ 2 * prob.σ ^ 2) by ring] at hmul0
    exact hmul0.trans ((mul_le_mul_of_nonneg_right (adaStormBeta_inv_mul_M_inv_div_B₀_le_one hT)
      (by positivity)).trans_eq (one_mul _))
  have hsum_η : ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P ≤ β⁻¹ := by
    have h1 := integral_mono (integrable_finsetSum _ fun t _ ↦ hη_int t) (integrable_const β⁻¹)
      fun ω ↦ compositional_sum_eta_le_beta_inv hT hα ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v ω
    rwa [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun t _ ↦ hη_int t] at h1
  have hB_bd : 4 * β * prob.C ^ 2 * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P ≤
      4 * prob.C ^ 2 * prob.σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_η
      (mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (adaStormBeta_pos hT).le)
        (sq_nonneg prob.C)) (sq_nonneg prob.σ))
    rwa [show 4 * β * prob.C ^ 2 * prob.σ ^ 2 * β⁻¹ = 4 * prob.C ^ 2 * prob.σ ^ 2 by
      dsimp only [β]; field_simp [(adaStormBeta_pos hT).ne']] at h1
  have hsum_eq : ∑ t ∈ Finset.range T, (2 * β⁻¹ * A_seq t + 2 * β * B_seq t) =
      4 * β * prob.C ^ 2 * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P +
        (4 * prob.C ^ 2 * prob.L ^ 2 / β) *
          ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P +
        (4 * prob.C ^ 2 * prob.L ^ 2 / β) *
          ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [A_seq, B_seq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  dsimp only [η, v, u, x, β, ev] at htel hinit_le hB_bd hsum_eq
  linarith

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Unweighted STORM finite-horizon outer error bound `∑ 𝔼[‖v_t - G_t‖²]`. -/
theorem compositionalStorm_v_unweighted_error_sum_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
        (prob.dg (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)).adjoint
          (prob.gradf (compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω))‖ ^ 2 ∂P ≤
      6 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
        (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P +
        (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
              compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P := by
  let 𝒢 := compositionalInnerFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  let ev : ℕ → Ω → H₁ := fun k ω ↦ v k ω - (prob.dg (x k ω)).adjoint (prob.gradf (u k ω))
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hev_L2 : ∀ k, MemLp (ev k) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).2.1
  have hη2v_int : ∀ k, Integrable (fun ω ↦ (η k ω) ^ 2 * ‖v k ω‖ ^ 2) P := fun k ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k 2
      (hml k k le_rfl).2.2.2.2.2.2.1
  have hdu_int : ∀ k, Integrable (fun ω ↦ ‖u (k + 1) ω - u k ω‖ ^ 2) P := fun k ↦
    ((hml k k le_rfl).2.2.2.2.2.2.2.2.2.2.sub (hml k k le_rfl).2.2.2.2.2.2.2.2.1)
      |>.integrable_norm_pow (by norm_num)
  let A_seq : ℕ → ℝ := fun t ↦
    2 * prob.C ^ 2 * prob.L ^ 2 *
      (∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P + ∫ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P)
  let B_seq : ℕ → ℝ := fun _ ↦ 2 * prob.C ^ 2 * prob.σ ^ 2
  have hstep : ∀ t < T, ∫ ω, ‖ev (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, ‖ev t ω‖ ^ 2 ∂P + 2 * A_seq t + 2 * β ^ 2 * B_seq t := fun t _ ↦ by
    have hce := compositionalStorm_v_one_step_condExp prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t
    have hce' : P[fun ω ↦ ‖ev (t + 1) ω‖ ^ 2 | 𝒢 t] ≤ᵐ[P] fun ω ↦
        (1 - β) * ‖ev t ω‖ ^ 2 +
          4 * prob.C ^ 2 * prob.L ^ 2 * ((η t ω) ^ 2 * ‖v t ω‖ ^ 2) +
          4 * prob.C ^ 2 * prob.L ^ 2 * ‖u (t + 1) ω - u t ω‖ ^ 2 +
          4 * prob.C ^ 2 * prob.σ ^ 2 * β ^ 2 := by
      filter_upwards [hce] with ω hc; exact hc.trans_eq (by ring)
    have hint := compositional_integral_le_add₄_ae (integrable_condExp (m := 𝒢 t))
      (((hev_L2 t).integrable_norm_pow (by norm_num)).const_mul (1 - β))
      ((hη2v_int t).const_mul (4 * prob.C ^ 2 * prob.L ^ 2))
      ((hdu_int t).const_mul (4 * prob.C ^ 2 * prob.L ^ 2))
      (integrable_const (4 * prob.C ^ 2 * prob.σ ^ 2 * β ^ 2)) hce'
    rw [integral_condExp (𝒢.le t), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul] at hint
    dsimp only [A_seq, B_seq]; linarith
  have htel := ProbabilityTheory.integral_storm_error_sum_le
    (adaStormBeta_pos hT) (T := T) (e := ev) (A := A_seq) (B := B_seq) (fun k _ ↦ hev_L2 k) hstep
  have hinit : β⁻¹ * ∫ ω, ‖ev 0 ω‖ ^ 2 ∂P ≤
      2 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (compositionalStorm_v_init_sq_le prob hT α hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
        hξ_meas hζv0_map hξ0_map hIndep) (inv_nonneg.2 (adaStormBeta_pos hT).le)
    rw [show β⁻¹ * (2 * prob.C ^ 2 * prob.σ ^ 2 / (adaStormB₀ T : ℝ)) =
      (2 * prob.C ^ 2 * prob.σ ^ 2) * (β⁻¹ / (adaStormB₀ T : ℝ)) by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (compositional_beta_inv_div_B₀_le hT)
      (by positivity))
  have hsum_B : ∑ _t ∈ Finset.range T, 2 * β * B_seq 0 =
      4 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [B_seq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (T : ℝ) * (2 * β * (2 * prob.C ^ 2 * prob.σ ^ 2)) =
          4 * prob.C ^ 2 * prob.σ ^ 2 * ((T : ℝ) * β) := by ring
      _ = 4 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
          rw [compositional_T_mul_beta hT]
  have hsum_eq : ∑ t ∈ Finset.range T, (2 * β⁻¹ * A_seq t + 2 * β * B_seq t) =
      (4 * prob.C ^ 2 * prob.L ^ 2 / β) *
          ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
        (4 * prob.C ^ 2 * prob.L ^ 2 / β) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P +
        4 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Finset.sum_add_distrib]
    have hBeq : ∑ t ∈ Finset.range T, 2 * β * B_seq t = ∑ _t ∈ Finset.range T, 2 * β * B_seq 0 :=
      rfl
    rw [hBeq, hsum_B, ← Finset.mul_sum]; dsimp only [A_seq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
  dsimp only [η, v, u, x, β, ev] at htel hinit hsum_eq
  linarith

end PublicOuter

end OuterRecursion

end Papers.arxiv_2406_01959

end
