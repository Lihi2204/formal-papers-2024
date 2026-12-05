module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2407_10134.SobolevTools
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Order.Interval

/-!
# Gelfand-Triple Dual Time Derivatives and Strong `L²` Continuity

Derives dual weak time derivatives `∂_t c ∈ L²(0, T; (W^{1,2}(Ω))*)` and strong `L²` continuity
`c ∈ C([0, T]; L²(Ω))` from bounded weak conservation formulations
(`main.tex`, `arXiv:2407.10134`), together with an
integration-by-parts bridge on `TauCeti.EvolutionSpace`.

## Main declarations

* `Papers.«arxiv-2407.10134».evolutionSpace_ibp_of_hasWeakLineDerivOn`:
  endpoint integration-by-parts identity for `TauCeti.EvolutionSpace` trajectories.
* `Papers.«arxiv-2407.10134».hasWeakLineDerivOn_evolution_of_bounded_weak_eq`:
  dual weak time derivative `∂_t c ∈ L²(0, T; (W^{1,2}(Ω))*)` and strong `L²` continuity
  `c ∈ C([0, T]; L²(Ω))` from the bounded weak conservation law.

## Source correspondence (`main.tex`)

* `\label{lemma}`, `\label{continuity}` (lines 256--283) —
  `hasWeakLineDerivOn_evolution_of_bounded_weak_eq`.
* `\label{cut-off}` (lines 185--202) — `evolutionSpace_ibp_of_hasWeakLineDerivOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.PDE
open scoped Distributions ENNReal InnerProductSpace Real

section EvolutionSpaceBridge

private lemma isFiniteMeasure_Ioo_zero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_of_isBounded_evol {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private lemma testFunction_Ioo_exists_Icc {T : ℝ} (hT : 0 < T)
    (η : 𝓓((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ t ∉ Icc a b, (η : ℝ → ℝ) t = 0 := by
  by_cases hne : (tsupport (η : ℝ → ℝ)).Nonempty
  · obtain ⟨a, b, hsub, hIcc⟩ := IsCompact.exists_Icc_between η.hasCompactSupport hne
      η.tsupport_subset
    obtain ⟨t₀, ht₀⟩ := hne
    have hle : a ≤ b := ((hsub ht₀).1.trans (hsub ht₀).2).le
    exact ⟨a, b, (hIcc (left_mem_Icc.mpr hle)).1, hle, (hIcc (right_mem_Icc.mpr hle)).2,
      fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ht (Ioo_subset_Icc_self (hsub hm))⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨T / 3, 2 * T / 3, by linarith, by linarith, by linarith, fun t _ ↦
      image_eq_zero_of_notMem_tsupport (by simp [hne])⟩

private lemma tendsto_integral_mul_inner_of_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {φ : ℝ → ℝ} (hφm : AEStronglyMeasurable φ (volume.restrict (Ioo 0 T)))
    {C : ℝ} (hC : 0 ≤ C) (hφ_bd : ∀ t ∈ Ioo 0 T, |φ t| ≤ C)
    {u : ℕ → H} {u₀ : H} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun j ↦ ∫ t in Ioo 0 T, φ t * ⟪f t, u j⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, φ t * ⟪f t, u₀⟫_ℝ)) := by
  have := isFiniteMeasure_Ioo_zero T
  have hint : ∀ y : H, IntegrableOn (fun t ↦ φ t * ⟪f t, y⟫_ℝ) (Ioo 0 T) volume := fun y ↦ by
    refine (((hf.integrable one_le_two).norm.const_mul (C * ‖y‖)).mono'
      (hφm.mul (((innerSL ℝ y).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ real_inner_comm _ _))) ?_).congr (.of_forall fun _ ↦ rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    calc |φ t| * |⟪f t, y⟫_ℝ|
        ≤ C * (‖f t‖ * ‖y‖) :=
          mul_le_mul (hφ_bd t ht) (abs_real_inner_le_norm _ _) (abs_nonneg _) hC
      _ = C * ‖y‖ * ‖f t‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (∫ t in Ioo 0 T, C * ‖f t‖))
  rw [← integral_sub (hint (u j)) (hint u₀)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t in Ioo 0 T, ‖φ t * ⟪f t, u j⟫_ℝ - φ t * ⟪f t, u₀⟫_ℝ‖
      ≤ ∫ t in Ioo 0 T, C * ‖f t‖ * ‖u j - u₀‖ := by
        refine integral_mono_ae ((hint (u j)).sub (hint u₀)).norm
          (((hf.integrable one_le_two).norm.const_mul C).mul_const _)
          (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
        dsimp only; rw [← mul_sub, ← inner_sub_right, Real.norm_eq_abs, abs_mul]
        calc |φ t| * |⟪f t, u j - u₀⟫_ℝ|
            ≤ C * (‖f t‖ * ‖u j - u₀‖) :=
              mul_le_mul (hφ_bd t ht) (abs_real_inner_le_norm _ _) (abs_nonneg _) hC
          _ = C * ‖f t‖ * ‖u j - u₀‖ := by ring
    _ = (∫ t in Ioo 0 T, C * ‖f t‖) * ‖u j - u₀‖ := integral_mul_const _ _

private lemma testFunction_Ioo_bounds {T : ℝ}
    (η : 𝓓((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ t ∈ Ioo 0 T, |(η : ℝ → ℝ) t| ≤ C₀) ∧
      (∀ t ∈ Ioo 0 T, |deriv (η : ℝ → ℝ) t| ≤ C₁) := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    η.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    ((η.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv le_rfl).continuousOn
  exact ⟨max B₀ 0, max B₁ 0, le_max_right _ _, le_max_right _ _,
    fun t ht ↦ (hB₀ t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _),
    fun t ht ↦ (hB₁ t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)⟩

private lemma weak_eq_separable_w1p {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hm : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ M)
    (hweak : ∀ (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 φ →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) →
      (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value (c t) x * deriv (fun s ↦ φ (x, s)) t) +
      (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          (gradient (fun y ↦ φ (y, t)) x)) = 0)
    (η : 𝓓((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ))
    (v : TauCeti.W1p volume Ω 2) :
    (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t *
      ⟪TauCeti.W1p.value (c t), TauCeti.W1p.value v⟫_ℝ) +
    (∫ t in Ioo 0 T, (η : ℝ → ℝ) t *
      ⟪sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t),
        TauCeti.W1p.gradient v⟫_ℝ) = 0 := by
  have := isFiniteMeasure_of_isBounded_evol hΩ.isBounded
  let J : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t)
  have hc_val : MemLp (fun t ↦ TauCeti.W1p.value (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  have hJ_mem : MemLp J 2 (volume.restrict (Ioo 0 T)) := memLp_sqrtClampedSmulLp hM hc hm
  obtain ⟨C₀, C₁, hC₀, hC₁, hC₀_bd, hC₁_bd⟩ := testFunction_Ioo_bounds η
  have hbounded : ∀ (w : TauCeti.W1p volume Ω 2) {B : ℝ}, 0 ≤ B →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value w x| ≤ B) →
      (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * ⟪TauCeti.W1p.value (c t), TauCeti.W1p.value w⟫_ℝ) +
      (∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪J t, TauCeti.W1p.gradient w⟫_ℝ) = 0 := by
    intro w B hB hw_bd
    obtain ⟨ψ, hψ_cd, hψ_bd, hψ_ae, hψ_grad⟩ :=
      exists_seq_contDiff_bounded_tendsto_W1p hN hΩ w hB hw_bd
    have hΨ_mem : ∀ j, MemLp (ψ j) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      fun j ↦ (hψ_cd j).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        hΩ.isBounded.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
    have hG_mem : ∀ j, MemLp (gradient (ψ j)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun j ↦
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((hψ_cd j).continuous_fderiv one_ne_zero)).continuousOn.memLp_restrict_of_subset_isCompact
        hΩ.isBounded.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
    let Ψ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      fun j ↦ (hΨ_mem j).toLp (ψ j)
    let G : ℕ → Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      fun j ↦ (hG_mem j).toLp (gradient (ψ j))
    have hΨ_tend : Tendsto Ψ atTop (𝓝 (TauCeti.W1p.value w)) := by
      have hsq : Tendsto (fun j ↦ ∫ x in ↑Ω, ‖(Ψ j - TauCeti.W1p.value w) x‖ ^ 2) atTop (𝓝 0) := by
        refine (tendsto_integral_of_dominated_convergence
          (F := fun j x ↦ ‖(Ψ j - TauCeti.W1p.value w :
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) x‖ ^ 2)
          (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (2 * B) ^ 2)
          (fun _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)
          (integrable_const _) (fun j ↦ ?_) ?_).trans_eq (by rw [integral_zero])
        · filter_upwards [Lp.coeFn_sub (Ψ j) (TauCeti.W1p.value w),
            (hΨ_mem j).coeFn_toLp, hw_bd] with x hx h1 hwx
          rw [Real.norm_of_nonneg (sq_nonneg _), hx, Pi.sub_apply, h1, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hψ_bd j x])) 2
        · filter_upwards [hψ_ae, ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (Ψ j) (TauCeti.W1p.value w),
            ae_all_iff.mpr fun j ↦ (hΨ_mem j).coeFn_toLp] with x hlim hx h1
          have h0 : Tendsto (fun j ↦ ‖ψ j x - TauCeti.W1p.value w x‖ ^ 2) atTop (𝓝 0) := by
            simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
              ((hlim.sub_const (TauCeti.W1p.value w x)).norm.pow 2)
          exact h0.congr fun j ↦ by rw [hx j, Pi.sub_apply, h1 j]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
      rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    have hG_tend : Tendsto G atTop (𝓝 (TauCeti.W1p.gradient w)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun j ↦ ‖G j - TauCeti.W1p.gradient w‖ ^ 2) atTop (𝓝 0) := by
        refine hψ_grad.congr fun j ↦ ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (G j) (TauCeti.W1p.gradient w),
          (hG_mem j).coeFn_toLp] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun j ↦
          Real.sqrt_sq (norm_nonneg _)
    obtain ⟨a, b, ha, hab, hb, hη_supp⟩ := testFunction_Ioo_exists_Icc hT η
    have heq_j : ∀ j, (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * ⟪TauCeti.W1p.value (c t), Ψ j⟫_ℝ) +
        (∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪J t, G j⟫_ℝ) = 0 := fun j ↦ by
      have hφ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ η p.2 * ψ j p.1) :=
        ((η.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd).mul
          ((hψ_cd j).comp contDiff_fst)
      have hwj := hweak (fun p ↦ η p.2 * ψ j p.1) hφ ⟨a, b, ha, hab, hb, fun x t ht ↦ by
        simp [hη_supp t ht]⟩
      have h1 : (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * ⟪TauCeti.W1p.value (c t), Ψ j⟫_ℝ) =
          ∫ t in Ioo 0 T, ∫ x in ↑Ω,
            TauCeti.W1p.value (c t) x * deriv (fun s ↦ η s * ψ j x) t := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [L2.inner_def (TauCeti.W1p.value (c t)) (Ψ j), ← integral_const_mul]
        refine integral_congr_ae ((hΨ_mem j).coeFn_toLp.mono fun x hx ↦ ?_)
        have hd : deriv (fun s ↦ η s * ψ j x) t = deriv (η : ℝ → ℝ) t * ψ j x :=
          (((η.contDiff.differentiable (by simp) t).hasDerivAt).mul_const (ψ j x)).deriv
        dsimp only [Ψ]
        simp only [RCLike.inner_apply, conj_trivial, hx, hd]; ring
      have h2 : (∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪J t, G j⟫_ℝ) =
          ∫ t in Ioo 0 T, ∫ x in ↑Ω,
            inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
              (gradient (fun y ↦ η t * ψ j y) x) := by
        refine integral_congr_ae ?_
        filter_upwards [hc_bd] with t hct
        rw [L2.inner_def (J t) (G j), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(hG_mem j).coeFn_toLp, sqrtClampedSmulLp_apply_ae hM hct (m t)]
          with x hGx hJx
        have hg : gradient (fun y ↦ η t * ψ j y) x = η t • gradient (ψ j) x :=
          (InnerProductSpace.toDual ℝ _).injective <| by
            rw [toDual_gradient, map_smul, toDual_gradient]
            exact (((hψ_cd j).differentiable one_ne_zero x).hasFDerivAt.const_smul (η t)).fderiv
        dsimp only [G]
        rw [hg, real_inner_smul_right, hJx, hGx, real_inner_comm]
      rw [h1, h2]; exact hwj
    have ht1 := tendsto_integral_mul_inner_of_tendsto hc_val
      ((η.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv
        le_rfl).aestronglyMeasurable hC₁ hC₁_bd hΨ_tend
    have ht2 := tendsto_integral_mul_inner_of_tendsto hJ_mem η.continuous.aestronglyMeasurable
      hC₀ hC₀_bd hG_tend
    exact tendsto_nhds_unique ((ht1.add ht2).congr heq_j) tendsto_const_nhds
  let vk : ℕ → TauCeti.W1p volume Ω 2 := fun k ↦
    TauCeti.W1p.clamp ENNReal.ofNat_ne_top (neg_nonpos.mpr (Nat.cast_nonneg k))
      (Nat.cast_nonneg k) v
  have hvk : Tendsto vk atTop (𝓝 v) := TauCeti.W1p.tendsto_clamp_nat_atTop ENNReal.ofNat_ne_top v
  have hval_tend : Tendsto (fun k ↦ TauCeti.W1p.value (vk k)) atTop (𝓝 (TauCeti.W1p.value v)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto v |>.comp hvk
  have hgrad_tend : Tendsto (fun k ↦ TauCeti.W1p.gradient (vk k)) atTop
      (𝓝 (TauCeti.W1p.gradient v)) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto v |>.comp hvk
  have heq_k : ∀ k, (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t *
        ⟪TauCeti.W1p.value (c t), TauCeti.W1p.value (vk k)⟫_ℝ) +
      (∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪J t, TauCeti.W1p.gradient (vk k)⟫_ℝ) = 0 := fun k ↦
    hbounded (vk k) (Nat.cast_nonneg k) ((TauCeti.W1p.value_clamp_ae ENNReal.ofNat_ne_top
      (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) v).mono fun x hx ↦ by
      rw [hx, abs_le]
      exact ⟨le_min (le_max_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k]),
        min_le_right _ _⟩)
  have ht1 := tendsto_integral_mul_inner_of_tendsto hc_val
    ((η.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv
      le_rfl).aestronglyMeasurable hC₁ hC₁_bd hval_tend
  have ht2 := tendsto_integral_mul_inner_of_tendsto hJ_mem η.continuous.aestronglyMeasurable
    hC₀ hC₀_bd hgrad_tend
  exact tendsto_nhds_unique ((ht1.add ht2).congr heq_k) tendsto_const_nhds

private lemma memLp_gelfandDual_comp {α E G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ≥0∞} (L : E →L[ℝ] StrongDual ℝ G) {f : α → E} (hf : MemLp f p μ) :
    MemLp (fun x ↦ L (f x)) p μ :=
  (hf.norm.const_mul ‖L‖).of_le (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun x ↦ calc
      ‖L (f x)‖ ≤ ‖L‖ * ‖f x‖ := L.le_opNorm _
      _ = ‖‖L‖ * ‖f x‖‖ :=
          (Real.norm_of_nonneg
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) (norm_nonneg _))).symm)

private lemma hasWeakLineDerivOn_gelfandDual_of_pairing {V H₁ H₂ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (ι₁ : V →L[ℝ] H₁) (ι₂ : V →L[ℝ] H₂) {T : ℝ}
    {u₁ : ℝ → H₁} {u₂ : ℝ → H₂}
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hpair : ∀ (η : 𝓓((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : V),
      (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * ⟪u₁ t, ι₁ v⟫_ℝ) +
      (∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪u₂ t, ι₂ v⟫_ℝ) = 0) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι₁.gelfandDual (u₁ t)) (fun t ↦ ι₂.gelfandDual (u₂ t)) 1 := by
  have := isFiniteMeasure_Ioo_zero T
  have h1_mem : MemLp (fun t ↦ ι₁.gelfandDual (u₁ t)) 2 (volume.restrict (Ioo 0 T)) :=
    memLp_gelfandDual_comp ι₁.gelfandDual hu₁
  have h2_mem : MemLp (fun t ↦ ι₂.gelfandDual (u₂ t)) 2 (volume.restrict (Ioo 0 T)) :=
    memLp_gelfandDual_comp ι₂.gelfandDual hu₂
  have hloc1 : LocallyIntegrableOn (fun t ↦ ι₁.gelfandDual (u₁ t)) (Ioo 0 T) volume :=
    IntegrableOn.locallyIntegrableOn (h1_mem.integrable one_le_two)
  have hloc2 : LocallyIntegrableOn (fun t ↦ ι₂.gelfandDual (u₂ t)) (Ioo 0 T) volume :=
    IntegrableOn.locallyIntegrableOn (h2_mem.integrable one_le_two)
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hloc1, hloc2, fun η ↦ ?_⟩
  have hL1 : IntegrableOn (fun t ↦ lineDeriv ℝ (η : ℝ → ℝ) t 1 • ι₁.gelfandDual (u₁ t))
      (Ioo 0 T) volume :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc1 η 1).integrableOn
  have hL2 : IntegrableOn (fun t ↦ (η : ℝ → ℝ) t • ι₂.gelfandDual (u₂ t)) (Ioo 0 T) volume :=
    (η.integrable_smul hloc2).integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
      (f := fun t ↦ lineDeriv ℝ (η : ℝ → ℝ) t 1 • ι₁.gelfandDual (u₁ t)) (fun t ht ↦ by
        rw [TauCeti.lineDeriv_of_notMem_tsupport (fun hm ↦ ht (η.tsupport_subset hm)),
          zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
      (f := fun t ↦ (η : ℝ → ℝ) t • ι₂.gelfandDual (u₂ t)) (fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (η.tsupport_subset hm)), zero_smul])]
  ext v
  have hev1 : (∫ t in Ioo 0 T, lineDeriv ℝ (η : ℝ → ℝ) t 1 • ι₁.gelfandDual (u₁ t)) v =
      ∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * ⟪u₁ t, ι₁ v⟫_ℝ := by
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hL1
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.gelfandDual_apply] at hcomm
    refine hcomm.symm.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
    have hld : lineDeriv ℝ (η : ℝ → ℝ) t 1 = deriv (η : ℝ → ℝ) t := by
      simp [((η.contDiff.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasLineDerivAt
        1).lineDeriv]
    dsimp only; rw [hld]
  have hev2 : (-∫ t in Ioo 0 T, (η : ℝ → ℝ) t • ι₂.gelfandDual (u₂ t)) v =
      -∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪u₂ t, ι₂ v⟫_ℝ := by
    rw [neg_apply]
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hL2
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.gelfandDual_apply] at hcomm
    rw [hcomm]
  rw [hev1, hev2, add_eq_zero_iff_eq_neg.mp (hpair η v)]

private lemma exists_continuousMap_of_pairing {V H₁ H₂ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (ι₁ : V →L[ℝ] H₁) (ι₂ : V →L[ℝ] H₂) {T : ℝ} (hT : 0 < T)
    {u : ℝ → V} {u₂ : ℝ → H₂}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hpair : ∀ (η : 𝓓((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : V),
      (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * ⟪ι₁ (u t), ι₁ v⟫_ℝ) +
      (∫ t in Ioo 0 T, (η : ℝ → ℝ) t * ⟪u₂ t, ι₂ v⟫_ℝ) = 0) :
    ∃ w : C(Icc 0 T, H₁),
      (fun t ↦ ι₁ (u t)) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ w (projIcc 0 T hT.le t) := by
  have hwd := hasWeakLineDerivOn_gelfandDual_of_pairing ι₁ ι₂ (ι₁.comp_memLp' hu) hu₂ hpair
  obtain ⟨w, hw_cont, hw_ae⟩ :=
    TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual
      (hwd.congr_ae (.of_forall fun _ ↦ rfl)) hu (memLp_gelfandDual_comp ι₂.gelfandDual hu₂)
  refine ⟨⟨fun t ↦ w t, hw_cont.domRestrict⟩, ?_⟩
  filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  change _ = w (projIcc 0 T hT.le t)
  rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]
  exact ht

/-- Integration by parts on `TauCeti.EvolutionSpace ι 0 T` against any weakly differentiable test
curve `Φ ∈ L²(0, T; V)` with `ι ∘ Φ ∈ H¹(0, T; H)`. -/
theorem evolutionSpace_ibp_of_hasWeakLineDerivOn {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    (U : TauCeti.EvolutionSpace ι 0 T)
    {Φ : ℝ → V} {Φ' : ℝ → H} {Φ_cont : C(Icc 0 T, H)}
    (hΦ_mem : MemLp Φ 2 (volume.restrict (Ioo 0 T)))
    (hΦ'_mem : MemLp Φ' 2 (volume.restrict (Ioo 0 T)))
    (hΦ_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι (Φ t)) Φ' 1)
    (hΦ_ae : (fun t ↦ ι (Φ t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ Φ_cont (projIcc 0 T hT.le t))
    {a b c d : ℝ}
    (ha : ⟪TauCeti.EvolutionSpace.toContinuousMap hT U ⟨T, right_mem_Icc.mpr hT.le⟩,
      Φ_cont ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ = a)
    (hb : ⟪TauCeti.EvolutionSpace.toContinuousMap hT U ⟨0, left_mem_Icc.mpr hT.le⟩,
      Φ_cont ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ = b)
    (hc : (∫ t in Ioo 0 T, TauCeti.EvolutionSpace.timeDeriv U t (Φ t)) = c)
    (hd : (∫ t in Ioo 0 T, ⟪Φ' t, ι (TauCeti.EvolutionSpace.value U t)⟫_ℝ) = d) :
    a - b - d - c = 0 := by
  have hΦ'_dual : MemLp (fun t ↦ ι.gelfandDual (Φ' t)) 2 (volume.restrict (Ioo 0 T)) :=
    memLp_gelfandDual_comp ι.gelfandDual hΦ'_mem
  have hp :=
    (TauCeti.EvolutionSpace.hasWeakLineDerivOn U).inner_sub_inner_eq_integral_of_gelfandDual
      (hΦ_wd.clm_comp ι.gelfandDual) (Lp.memLp (TauCeti.EvolutionSpace.value U))
    (Lp.memLp (TauCeti.EvolutionSpace.timeDeriv U)) hΦ_mem hΦ'_dual
    ((TauCeti.EvolutionSpace.toContinuousMap hT U).continuous.comp continuous_projIcc).continuousOn
    (Φ_cont.continuous.comp continuous_projIcc).continuousOn
    (TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT U) hΦ_ae
    (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)
  have hint1 : IntegrableOn (fun r ↦ TauCeti.EvolutionSpace.timeDeriv U r (Φ r))
      (Ioo 0 T) volume :=
    (Lp.memLp (TauCeti.EvolutionSpace.timeDeriv U)).integrable_apply hΦ_mem
  have hint2 : IntegrableOn (fun r ↦ ι.gelfandDual (Φ' r) (TauCeti.EvolutionSpace.value U r))
      (Ioo 0 T) volume :=
    hΦ'_dual.integrable_apply (Lp.memLp (TauCeti.EvolutionSpace.value U))
  simp only [Function.comp_apply, projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le),
    projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le), intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo] at hp
  rw [integral_add hint1 hint2] at hp
  simp only [ContinuousLinearMap.gelfandDual_apply] at hp
  rw [ha, hb, hc, hd] at hp
  linarith

/-- Dual weak time derivative `∂_t c ∈ L²(0, T; (W^{1,2}(Ω))*)` and strong `L²` continuity
`c ∈ C([0, T]; L²(Ω))` for a bounded nonnegative `L²(0, T; W^{1,2}(Ω))` weak solution with
flux `m ∈ L²(0, T; L²(Ω; ℝ^N))`. -/
theorem hasWeakLineDerivOn_evolution_of_bounded_weak_eq {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hm : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ M)
    (hweak : ∀ (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 φ →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) →
      (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value (c t) x * deriv (fun s ↦ φ (x, s)) t) +
      (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          (gradient (fun y ↦ φ (y, t)) x)) = 0) :
    MemLp (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t))) 2
      (volume.restrict (Ioo 0 T)) ∧
    (∀ t, ‖(TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t))‖ ≤ Real.sqrt M * ‖m t‖) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t))) 1 ∧
    ∃ w : C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      (fun t ↦ TauCeti.W1p.value (c t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ w (projIcc 0 T hT.le t) := by
  have hJ_mem := memLp_sqrtClampedSmulLp hM hc hm
  have hc_val : MemLp (fun t ↦ TauCeti.W1p.value (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  have hc'_mem := memLp_gelfandDual_comp
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual hJ_mem
  have hc'_bd : ∀ t, ‖(TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t))‖ ≤ Real.sqrt M * ‖m t‖ := fun t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    calc ‖(TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t)) v‖
        = |⟪sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t),
            TauCeti.W1p.gradient v⟫_ℝ| := by
          simp only [ContinuousLinearMap.gelfandDual_apply, TauCeti.W1p.gradientL_apply]; rfl
      _ ≤ ‖sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t)‖ *
          ‖TauCeti.W1p.gradient v‖ := abs_real_inner_le_norm _ _
      _ ≤ (Real.sqrt M * ‖m t‖) * ‖v‖ :=
          mul_le_mul (norm_sqrtClampedSmulLp_le M hM _ _) (TauCeti.W1p.norm_gradient_le v)
            (norm_nonneg _) (by positivity)
  have hpair : ∀ (η : 𝓓((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : TauCeti.W1p volume Ω 2),
      (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t *
        ⟪(TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (c t),
          (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) v⟫_ℝ) +
      (∫ t in Ioo 0 T, (η : ℝ → ℝ) t *
        ⟪sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t),
          (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) v⟫_ℝ) = 0 := by
    intro η v
    have hsep := weak_eq_separable_w1p hN hΩ hT hM hc hm hc_bd hweak η v
    simp only [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]
    exact hsep
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t))) 1 :=
    hasWeakLineDerivOn_gelfandDual_of_pairing
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      hc_val hJ_mem fun η v ↦ by simpa only [TauCeti.W1p.valueL_apply] using hpair η v
  have hex := exists_continuousMap_of_pairing
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    hT hc hJ_mem hpair
  obtain ⟨w, hw⟩ := hex
  refine ⟨hc'_mem, hc'_bd, hwd, w, ?_⟩
  simpa only [TauCeti.W1p.valueL_apply] using hw

end EvolutionSpaceBridge

end Papers.arxiv_2407_10134
