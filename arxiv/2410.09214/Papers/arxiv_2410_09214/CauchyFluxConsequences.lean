module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxLocalRecovery
public import Papers.arxiv_2410_09214.TraceParallelSlices
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Consequences of the Main Cauchy Flux Equivalence Theorem

This module formalizes Section 9.2 (`\label{sec:flux_consequences}`, Theorems 9.5 and 9.6,
lines 4332–4441) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended
Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`),
under standard Lean axioms.

## Main declarations & source correspondence

- **Theorem 9.5 (`main.tex` lines 4339–4381)**:
  `cauchyFlux_eq_neg_complementCauchyFluxMeasure`.
- **Theorem 9.6 (`\label{eq:flux_conv_global}`, `\label{eq:flux_conv_local}`, lines 4383–4441)**:
  `tendsto_cauchyFlux_parallelSet_frontier`, `exists_tendsto_cauchyFluxMeasure_parallelSet`.

## Formalization notes

- **Theorem 9.5**: The identity $\mathcal{F}_U = -\mathcal{F}_{\overline{U}^{\mathrm{c}}}$
  requires $|\sigma|(\partial U) = 0$ (`σ.variation (frontier U) = 0`) in addition to
  $\mu(\partial U) = 0$, matching the interior–exterior normal-trace jump formula of Remark 2.12.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal MeasureTheory NNReal
  RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ
/-! ### 3. Section 9.2: Consequences of the main theorem (Theorems 9.5 and 9.6) -/

section ConsequencesOfMainTheorem

variable {n : ℕ}

private lemma abs_integral_signedMeasure_sub_le (ν : SignM n) {f g : Euc (Fin n) → ℝ}
    (hf : Continuous f) (hcf : HasCompactSupport f) (hg : Continuous g) (hcg : HasCompactSupport g)
    {C : ℝ} (hC : ∀ x, |f x - g x| ≤ C) :
    |∫ᵛ x, f x ∂[mulRR; ν] - ∫ᵛ x, g x ∂[mulRR; ν]| ≤ max C 0 * ν.variation.real univ := by
  rw [← VectorMeasure.integral_fun_sub (hf.integrable_of_hasCompactSupport hcf)
    (hg.integrable_of_hasCompactSupport hcg), ← Real.norm_eq_abs]
  exact (VectorMeasure.norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((hC x).trans (le_max_left C 0)))).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (le_max_right C 0) (by simp))
      measureReal_nonneg)

private lemma normalTraceC1_union_disjoint (Ω : Set (Euc (Fin n))) (F : VecM n)
    {E₁ E₂ : Set (Euc (Fin n))} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂) {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) :
    normalTraceC1 Ω F (E₁ ∪ E₂) φ = normalTraceC1 Ω F E₁ φ + normalTraceC1 Ω F E₂ φ := by
  have hind_grad : (E₁ ∪ E₂).indicator (gradient φ) =
      E₁.indicator (gradient φ) + E₂.indicator (gradient φ) :=
    Set.indicator_union_of_disjoint hdisj (gradient φ)
  have hind_φ : (E₁ ∪ E₂).indicator φ = E₁.indicator φ + E₂.indicator φ :=
    Set.indicator_union_of_disjoint hdisj φ
  have hgrad_int : F.Integrable (gradient φ) :=
    ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ by_contra fun hx' ↦
          hx (by simp [fderiv_of_notMem_tsupport ℝ hx'])) (isClosed_tsupport φ)))
  have hφ_int : (divMeasure Ω F).Integrable φ :=
    hφ.continuous.integrable_of_hasCompactSupport hcφ
  rw [normalTraceC1_def, normalTraceC1_def, normalTraceC1_def, hind_grad, hind_φ,
    VectorMeasure.integral_add (hgrad_int.indicator hE₁) (hgrad_int.indicator hE₂),
    VectorMeasure.integral_add (hφ_int.indicator hE₁) (hφ_int.indicator hE₂)]
  ring

private lemma normalTraceC1_eq_zero_of_variation_eq_zero (Ω : Set (Euc (Fin n))) (F : VecM n)
    {S : Set (Euc (Fin n))} (hF_S : F.variation S = 0) (hdiv_S : (divMeasure Ω F).variation S = 0)
    (φ : Euc (Fin n) → ℝ) : normalTraceC1 Ω F S φ = 0 := by
  have h1 : ∫ᵛ x, S.indicator (gradient φ) x ∂[innerSL ℝ; F] = 0 := by
    refine VectorMeasure.integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hF_S] with x hx
    simp [hx]
  have h2 : ∫ᵛ x, S.indicator φ x ∂[mulRR; divMeasure Ω F] = 0 := by
    refine VectorMeasure.integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdiv_S] with x hx
    simp [hx]
  rw [normalTraceC1_def, h1, h2]; ring

/-- **Theorem 9.5 (`main.tex` lines 4339–4381)**: if $\mathcal{F}$ is a Cauchy flux, $U \in
\mathcal{O}_\mu$, $\overline{U}^{\mathrm{c}} \in \mathcal{O}_\mu$ (global adapted class), and
$\mu(\partial U) = |\sigma|(\partial U) = 0$, then
$\mathcal{F}_U = -\mathcal{F}_{\overline{U}^{\mathrm{c}}}$ as signed Borel measures and
$\mathcal{F}_U(S) = -\mathcal{F}_{\overline{U}^{\mathrm{c}}}(S)$ for all
Borel $S \subseteq \partial U$. -/
theorem cauchyFlux_eq_neg_complementCauchyFluxMeasure {Ω U : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : U ∈ adaptedOpenClass Ω μ)
    (hUc : (closure U)ᶜ ∈ globalAdaptedOpenClass Ω μ)
    (hμ_fr : μ (frontier U) = 0) (hσ_fr : σ.variation (frontier U) = 0) :
    cauchyFluxMeasure Ω ℱ U = -complementCauchyFluxMeasure Ω ℱ U ∧
    ∀ S, MeasurableSet S → S ⊆ frontier U →
      ℱ U S = -complementCauchyFluxMeasure Ω ℱ U S := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  obtain ⟨hU_open, hUΩ, _⟩ := mem_adaptedOpenClass.mp hU
  let F := constructedFluxField Ω σ μ ℱ
  have hF : IsExtendedDivMeasure Ω F := isExtendedDivMeasure_constructedFluxField hℱ
  have hF_fr : F.variation (frontier U) = 0 := by
    refine nonpos_iff_eq_zero.mp ((variation_constructedFluxField_le hℱ (frontier U)).trans_eq ?_)
    simp [hμ_fr]
  have hdiv_fr : (divMeasure Ω F).variation (frontier U) = 0 := by
    have hdiv_eq : divMeasure Ω F = -σ := by
      rw [← neg_inj, neg_neg]; exact neg_divMeasure_constructedFluxField hℱ
    rw [hdiv_eq, VectorMeasure.variation_neg, hσ_fr]
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hUΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu)
    le_rfl hδ₀
  let E := exhaustionDomain Ω δ
  have hE_open : IsOpen E := isOpen_exhaustionDomain hΩ δ
  have hUE : IsCompactlyContained U E := hsub₀ δ hδ_pos hδ_lt.le
  let W := E \ closure U
  have hW_ad : W ∈ adaptedOpenClass Ω μ := by
    rw [show W = (closure U)ᶜ ∩ E by ext x; simp [W, Set.sdiff_eq]; tauto,
      mem_adaptedOpenClass_iff_global]
    exact ⟨(isCompactlyContained_exhaustionDomain hΩ hδ_pos).mono_left inter_subset_right,
      inter_mem_globalAdaptedOpenClass hUc (mem_strongAdaptedOpenClass_iff_global.mp hE_str).2⟩
  have hE_ad : E ∈ adaptedOpenClass Ω μ :=
    strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hE_str
  have hτU := cauchyFluxMeasure_eq_normalTraceMeasure hℱ hU
  have hτW := cauchyFluxMeasure_eq_normalTraceMeasure hℱ hW_ad
  have hτE := cauchyFluxMeasure_eq_normalTraceMeasure hℱ hE_ad
  have hcomp_eq := (complementCauchyFluxMeasure_eq_restrict hℱ hUΩ hUc hδ_pos hUE hE_str).1
  have hmeas_eq : cauchyFluxMeasure Ω ℱ U = -complementCauchyFluxMeasure Ω ℱ U := by
    refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hE_open
      ((isConcentratedOn_cauchyFluxMeasure Ω ℱ U).mono
        (frontier_subset_closure.trans hUE.closure_subset))
      ((isConcentratedOn_complementCauchyFluxMeasure Ω ℱ U).neg.mono
        (frontier_subset_closure.trans hUE.closure_subset))
      fun φ hφ hcφ hsφ ↦ ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hsφ_Ω : tsupport φ ⊆ Ω := hsφ.trans (exhaustionDomain_subset_self Ω hδ_pos.le)
    have hint_E_zero : ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ E] = 0 := by
      refine VectorMeasure.integral_eq_zero_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ E))] with x hx
      have hxfr : x ∈ frontier E := not_not.mp hx
      exact image_eq_zero_of_notMem_tsupport fun hm ↦
        (hE_open.frontier_eq ▸ hxfr).2 (hsφ hm)
    have hE_part : E = U ∪ frontier U ∪ W := by
      ext x; simp only [W, mem_union, Set.mem_sdiff]
      constructor
      · intro hxE
        by_cases hxU : x ∈ U
        · exact Or.inl (Or.inl hxU)
        · by_cases hxcl : x ∈ closure U
          · exact Or.inl (Or.inr (by rw [hU_open.frontier_eq]; exact ⟨hxcl, hxU⟩))
          · exact Or.inr ⟨hxE, hxcl⟩
      · rintro ((hxU | hxfr) | hxW)
        · exact hUE.subset hxU
        · exact hUE.closure_subset (frontier_subset_closure hxfr)
        · exact hxW.1
    have hd_U_fr : Disjoint U (frontier U) :=
      disjoint_left.mpr fun x hxU hxfr ↦ (hU_open.frontier_eq ▸ hxfr).2 hxU
    have hd_Ufr_W : Disjoint (U ∪ frontier U) W :=
      disjoint_left.mpr fun x hx hxW ↦ hxW.2
        (hx.elim (fun h ↦ subset_closure h) (fun h ↦ frontier_subset_closure h))
    have hnt_sum : normalTraceC1 Ω F E φ = normalTraceC1 Ω F U φ + normalTraceC1 Ω F W φ := by
      conv_lhs => rw [hE_part]
      rw [normalTraceC1_union_disjoint Ω F
          (hU_open.measurableSet.union isClosed_frontier.measurableSet)
          (hE_open.sdiff isClosed_closure).measurableSet hd_Ufr_W hφ1 hcφ,
        normalTraceC1_union_disjoint Ω F hU_open.measurableSet isClosed_frontier.measurableSet
          hd_U_fr hφ1 hcφ,
        normalTraceC1_eq_zero_of_variation_eq_zero Ω F hF_fr hdiv_fr φ, add_zero]
    rw [(hasNormalTraceMeasure_iff.mp hτE).2 φ hφ1 hcφ hsφ_Ω, hint_E_zero,
      (hasNormalTraceMeasure_iff.mp hτU).2 φ hφ1 hcφ hsφ_Ω,
      (hasNormalTraceMeasure_iff.mp hτW).2 φ hφ1 hcφ hsφ_Ω] at hnt_sum
    have hint_res : ∫ᵛ x, φ x ∂[mulRR; (cauchyFluxMeasure Ω ℱ W).restrict E] =
        ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ W] := by
      have h0 : ∫ᵛ x in Eᶜ, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ W] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsφ hm)
      have hadd := VectorMeasure.setIntegral_add_compl (μ := cauchyFluxMeasure Ω ℱ W)
        (B := mulRR) hE_open.measurableSet (hφ.continuous.integrable_of_hasCompactSupport hcφ)
      rwa [h0, add_zero] at hadd
    rw [VectorMeasure.integral_neg_vectorMeasure, hcomp_eq, hint_res]
    linarith
  refine ⟨hmeas_eq, fun S hS hSU ↦ ?_⟩
  rw [← cauchyFluxMeasure_apply hℱ hU hS hSU, hmeas_eq, FunLike.coe_neg, Pi.neg_apply]

/-- **Theorem 9.6 (global part, `\label{eq:flux_conv_global}`, `main.tex` lines 4384–4387 and
4398–4399)**: for any Cauchy flux $\mathcal{F}$ and open $U \Subset \Omega$,
$\lim_{\varepsilon \to 0^+} \mathcal{F}_{U^\varepsilon}(\partial U^\varepsilon) =
\mathcal{F}_U(\partial U)$. -/
theorem tendsto_cauchyFlux_parallelSet_frontier {Ω U : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω) :
    Tendsto (fun ε : ℝ ↦ ℱ (parallelSet U ε) (frontier (parallelSet U ε))) (𝓝[>] 0)
      (𝓝 (ℱ U (frontier U))) := by
  have hbal_U : ℱ U (frontier U) = σ U := hℱ.balance hU hUΩ
  have hev_bal : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ℱ (parallelSet U ε) (frontier (parallelSet U ε)) = σ (parallelSet U ε) :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ε (hε : 0 < ε) ↦
      hℱ.balance (isOpen_parallelSet hU ε) (hUΩ.mono_left (parallelSet_subset_self U hε.le))
  rw [hbal_U]
  refine Tendsto.congr' (hev_bal.mono fun _ h ↦ h.symm) ?_
  let E : ℕ → Set (Euc (Fin n)) := fun k ↦ U \ parallelSet U (1 / ((k : ℝ) + 1))
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    hU.measurableSet.diff (isOpen_parallelSet hU _).measurableSet
  have hE_anti : Antitone E := fun i j hij ↦
    sdiff_subset_sdiff subset_rfl (parallelSet_antitone U
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)))
  have hE_inter : (⋂ k, E k) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hxU : x ∈ U := (mem_iInter.mp hx 0).1
    obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_parallelSet_pos hU ▸ hxU)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    exact (mem_iInter.mp hx k).2 (parallelSet_antitone U hk.le hxr)
  have htend_var_seq : Tendsto (fun k ↦ (σ.variation (E k)).toReal) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top σ.variation (E 0)⟩
    rw [hE_inter, measure_empty] at ht
    exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend_var_seq).2 η hη).exists
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
  have hpart : U = parallelSet U ε ∪ (U \ parallelSet U ε) :=
    (Set.union_sdiff_cancel (parallelSet_subset_self U hε_pos.le)).symm
  have hdiff : σ (parallelSet U ε) - σ U = -σ (U \ parallelSet U ε) := by
    have hadd := σ.of_union disjoint_sdiff_self_right (isOpen_parallelSet hU ε).measurableSet
      (hU.measurableSet.diff (isOpen_parallelSet hU ε).measurableSet)
    rw [← hpart] at hadd; linarith
  rw [Real.dist_eq, hdiff, abs_neg]
  have hsub_Ek : U \ parallelSet U ε ⊆ E k :=
    sdiff_subset_sdiff subset_rfl (parallelSet_antitone U hε_lt.le)
  have htr := ENNReal.toReal_mono (measure_ne_top σ.variation (E k))
    ((σ.eNorm_measure_le_variation (U \ parallelSet U ε)).trans
      (measure_mono hsub_Ek))
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  exact htr.trans_lt hk

/-- **Theorem 9.6 (local weak-* part, `\label{eq:flux_conv_local}`, `main.tex` lines 4388–4441)**:
for any Cauchy flux $\mathcal{F}$ and $U \in \mathcal{O}_\mu$, there exists a sequence $t_k \to
0^+$ such that $U^{t_k} \in \widetilde{\mathcal{O}}_\mu \subseteq \mathcal{O}_\mu$ for every $k$,
$|\mathcal{F}_{U^{t_k}}|(\mathbb{R}^n)$ is uniformly bounded, and $\mathcal{F}_{U^{t_k}}
\xrightharpoonup{*} \mathcal{F}_U$ as signed Radon measures on $\Omega$. -/
theorem exists_tendsto_cauchyFluxMeasure_parallelSet {Ω U : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : U ∈ adaptedOpenClass Ω μ) :
    ∃ (t : ℕ → ℝ) (M : ℝ≥0∞),
      StrictAnti t ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ M < ⊤ ∧
      (∀ k, parallelSet U (t k) ∈ strongAdaptedOpenClass Ω μ ∧
        parallelSet U (t k) ∈ adaptedOpenClass Ω μ ∧
        (cauchyFluxMeasure Ω ℱ (parallelSet U (t k))).variation univ ≤ M) ∧
      ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        Tendsto (fun k ↦ ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))])
          atTop (𝓝 (∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ U])) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  obtain ⟨hU_open, hUΩ, hU_lim⟩ := mem_adaptedOpenClass.mp hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_anti : StrictAnti t := fun i j hij ↦
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
    have hpar_eq (r : ℝ) : parallelSet U r = U := by
      by_cases hne : U.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have huniv : U = univ := eq_univ_of_forall fun y ↦ by rw [Subsingleton.elim y x]; exact hx
        simp [huniv]
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    have hU_str : U ∈ strongAdaptedOpenClass Ω μ := by
      refine mem_strongAdaptedOpenClass.mpr ⟨hU_open, hUΩ, ?_⟩
      rw [collarLimSup_eq_limsup_sdiff_parallelSet]
      simp [hpar_eq]
    refine ⟨t, (cauchyFluxMeasure Ω ℱ U).variation univ, ht_anti, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), measure_lt_top _ _,
      fun k ↦ by rw [hpar_eq]; exact ⟨hU_str, hU, le_rfl⟩,
      fun φ _ _ _ ↦ by simp_rw [hpar_eq]; exact tendsto_const_nhds⟩
  · by_cases hU_emp : U = ∅
    · subst hU_emp
      let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have ht_anti : StrictAnti t := fun i j hij ↦
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
      have hemp_str : (∅ : Set (Euc (Fin n))) ∈ strongAdaptedOpenClass Ω μ :=
        mem_strongAdaptedOpenClass_iff_global.mpr
          ⟨isCompactlyContained_empty Ω, empty_mem_globalStrongAdaptedOpenClass Ω μ⟩
      have hflux_emp : cauchyFluxMeasure Ω ℱ ∅ = 0 := by
        ext B hB
        exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.empty.compl).mp
          (by simpa using isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ ∅))
          B (by simp) hB
      refine ⟨t, 0, ht_anti, fun _ ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), ENNReal.zero_lt_top,
        fun k ↦ by simp [hemp_str, hU, hflux_emp],
        fun _ _ _ _ ↦ by simp [parallelSet_empty]⟩
    · have hU_ne : U.Nonempty := nonempty_iff_ne_empty.mpr hU_emp
      have hU_univ : U ≠ univ := fun huniv ↦ by
        obtain ⟨R, hR⟩ := hUΩ.isCompact_closure.isBounded.subset_closedBall 0
        have hz : (max R 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ closure U := by
          rw [huniv]; simp
        have hle := mem_closedBall_zero_iff.mp (hR hz)
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)] at hle
        linarith [le_max_left R 0]
      let F := constructedFluxField Ω σ μ ℱ
      have hF : IsExtendedDivMeasure Ω F := isExtendedDivMeasure_constructedFluxField hℱ
      obtain ⟨τSing, μAc, μSing, _, _, hτ_sing, _, _, hfin, hmeas, hconc, _, hset, hint⟩ :=
        exists_nonneg_levelSetDisintegration_decomp hU_open hU_ne hU_univ (μ.restrict U)
          (isMeasureConcentratedOn_restrict_self μ hU_open.measurableSet)
      have hae_dis := ae_tendstoWeakStarOn_parallelSet_of_disintegration hΩ
        hℱ.isMeasureConcentratedOn_mu hU_open hU_ne hU_univ hτ_sing hfin hmeas hconc hset hint
      obtain ⟨N_tr, ν_tr, _, _, hN_tr0, hν_tr_mem, hν_tr_lim⟩ :=
        exists_normalTraceMeasure_parallelSet Ω₀ hF hU_open hUΩ
      let L : ℝ≥0∞ := collarLimInf μ U
      have hL_lt : L < ⊤ := hU_lim
      let M : ℝ≥0∞ := 2 * (L + 1)
      have hM_lt : M < ⊤ := ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤)
        (ENNReal.add_lt_top.mpr ⟨hL_lt, ENNReal.one_lt_top⟩)
      have hex_step (b : ℝ) (hb : 0 < b) :
          ∃ s ∈ Ioo 0 b, parallelSet U s ∈ strongAdaptedOpenClass Ω μ ∧
            IsCollarWeakStarLimit Ω μ (parallelSet U s) (μAc s) ∧
            μAc s univ ≤ M ∧ s ∈ Ioi (0 : ℝ) \ N_tr := by
        have hlt_L : Filter.liminf
            (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ closure (parallelSet U ε)))
            (𝓝[>] 0) < L + 1 := by
          rw [← collarLimInf_eq_liminf_sdiff_closure_parallelSet]
          exact ENNReal.lt_add_right hL_lt.ne one_ne_zero
        have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_L
        obtain ⟨ε, hε_lt_L, hε_Ioo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hb)).exists
        have hε_pos : 0 < ε := hε_Ioo.1
        let B_ε := U \ closure (parallelSet U ε)
        have hBε_m : MeasurableSet B_ε := (hU_open.sdiff isClosed_closure).measurableSet
        have hlint_le : ∫⁻ s in Ioo 0 ε, μAc s univ ∂volume ≤ ENNReal.ofReal ε * (L + 1) := by
          have heq_on : ∀ s ∈ Ioo 0 ε, μAc s univ = μAc s B_ε := fun s hs ↦ by
            have hsub_lvl : {x ∈ U | frontierDist U x = s} ⊆ B_ε := fun x ⟨hxU, hxd⟩ ↦
              ⟨hxU, fun hxcl ↦ by
                have hge :=
                  closure_parallelSet_subset_setOf_frontierDist_ge hU_open hU_ne hU_univ hε_pos hxcl
                linarith [hge.2, hxd, hs.2]⟩
            have h0 : μAc s B_εᶜ = 0 :=
              measure_mono_null (compl_subset_compl.mpr hsub_lvl)
                (isMeasureConcentratedOn_iff.mp (hconc s hs.1).1)
            rw [← Set.union_compl_self B_ε, measure_union disjoint_compl_right hBε_m.compl,
              h0, add_zero]
          calc ∫⁻ s in Ioo 0 ε, μAc s univ ∂volume
              = ∫⁻ s in Ioo 0 ε, μAc s B_ε ∂volume := setLIntegral_congr_fun measurableSet_Ioo
                heq_on
            _ ≤ ∫⁻ s in Ioi 0, μAc s B_ε ∂volume :=
                lintegral_mono_set fun _ (h : _ ∈ Ioo 0 ε) ↦ h.1
            _ ≤ (μ.restrict U) B_ε := le_self_add.trans_eq (hset B_ε hBε_m).symm
            _ = μ B_ε := by
                rw [Measure.restrict_apply hBε_m, inter_eq_left.mpr sdiff_subset]
            _ ≤ ENNReal.ofReal ε * (L + 1) := by
                have hmul : ENNReal.ofReal ε * (ENNReal.ofReal ε⁻¹ * μ B_ε) ≤
                    ENNReal.ofReal ε * (L + 1) :=
                  mul_le_mul_of_nonneg_left hε_lt_L.le zero_le
                rwa [← mul_assoc, ← ENNReal.ofReal_mul hε_pos.le, mul_inv_cancel₀ hε_pos.ne',
                  ENNReal.ofReal_one, one_mul] at hmul
        let Good : Set ℝ := {s ∈ Ioo 0 ε | parallelSet U s ∈ strongAdaptedOpenClass Ω μ ∧
          IsCollarWeakStarLimit Ω μ (parallelSet U s) (μAc s) ∧
          μAc s univ ≤ M ∧ s ∈ Ioi (0 : ℝ) \ N_tr}
        have hGood_ne : Good.Nonempty := by
          by_contra hGood_emp
          rw [not_nonempty_iff_eq_empty] at hGood_emp
          have hae_gt : ∀ᵐ s ∂(volume.restrict (Ioo 0 ε)), M ≤ μAc s univ := by
            have hae_dis_Ioo : ∀ᵐ s ∂(volume.restrict (Ioo 0 ε)),
                parallelSet U s ∈ strongAdaptedOpenClass Ω μ ∧
                  IsCollarWeakStarLimit Ω μ (parallelSet U s) (μAc s) := by
              have h1 := ae_restrict_of_ae_restrict_of_subset
                (fun _ (h : _ ∈ Ioo 0 ε) ↦ h.1) hae_dis
              filter_upwards [h1] with s hs
              have hp := hs.2.2.2.2.2.2.2.2.2.2.2 hUΩ
              exact ⟨hp.1, (hp.2 (μAc s)).mpr rfl⟩
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_dis_Ioo,
              ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hN_tr0)] with s hsI ⟨hstr, hcol⟩
                hsN
            by_contra! hlt_M
            have hsG : s ∈ Good := ⟨hsI, hstr, hcol, hlt_M.le, hsI.1, hsN⟩
            rw [hGood_emp] at hsG; exact hsG
          have hlint_ge : ENNReal.ofReal ε * M ≤ ∫⁻ s in Ioo 0 ε, μAc s univ ∂volume := by
            calc ENNReal.ofReal ε * M
                = ∫⁻ _ in Ioo (0 : ℝ) ε, M ∂volume := by
                  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
              _ ≤ ∫⁻ s in Ioo 0 ε, μAc s univ ∂volume := lintegral_mono_ae hae_gt
          have hbad_le : ENNReal.ofReal ε * (2 * (L + 1)) ≤ ENNReal.ofReal ε * (L + 1) :=
            hlint_ge.trans hlint_le
          have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε_pos).ne'
          have h2_le_1 : 2 * (L + 1) ≤ 1 * (L + 1) := by
            rwa [one_mul, ← ENNReal.mul_le_mul_iff_right hε0 ENNReal.ofReal_ne_top]
          have hL1_ne0 : L + 1 ≠ 0 := by simp
          have hL1_top : L + 1 ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hL_lt, ENNReal.one_lt_top⟩).ne
          have h21 : (2 : ℝ≥0∞) ≤ 1 :=
            (ENNReal.mul_le_mul_iff_left hL1_ne0 hL1_top).mp h2_le_1
          exact absurd h21 (by norm_num)
        obtain ⟨s, hsI, hs_rest⟩ := hGood_ne
        exact ⟨s, ⟨hsI.1, hsI.2.trans hε_Ioo.2⟩, hs_rest⟩
      classical
      let stepFn : ℝ → ℝ := fun b ↦
        if hb : 0 < b then (hex_step (min b (b / 2)) (lt_min hb (half_pos hb))).choose else 1
      let t : ℕ → ℝ := fun k ↦
        Nat.rec (stepFn 1) (fun m prev ↦ stepFn (min prev (1 / ((m : ℝ) + 2)))) k
      have hstep_spec {b : ℝ} (hb : 0 < b) :
          stepFn b ∈ Ioo 0 (min b (b / 2)) ∧
            parallelSet U (stepFn b) ∈ strongAdaptedOpenClass Ω μ ∧
            IsCollarWeakStarLimit Ω μ (parallelSet U (stepFn b)) (μAc (stepFn b)) ∧
            μAc (stepFn b) univ ≤ M ∧ stepFn b ∈ Ioi (0 : ℝ) \ N_tr := by
        dsimp only [stepFn]; rw [dite_eq_left hb]
        exact (hex_step (min b (b / 2)) (lt_min hb (half_pos hb))).choose_spec
      have ht_all : ∀ k : ℕ, 0 < t k ∧ t k < 1 / ((k : ℝ) + 1) ∧
          parallelSet U (t k) ∈ strongAdaptedOpenClass Ω μ ∧
          IsCollarWeakStarLimit Ω μ (parallelSet U (t k)) (μAc (t k)) ∧
          μAc (t k) univ ≤ M ∧ t k ∈ Ioi (0 : ℝ) \ N_tr := by
        intro k; induction k with
        | zero =>
          have h0 := hstep_spec zero_lt_one
          refine ⟨h0.1.1, ?_, h0.2⟩
          have : min (1 : ℝ) (1 / 2) ≤ 1 / (((0 : ℕ) : ℝ) + 1) := by norm_num
          exact h0.1.2.trans_le this
        | succ m ih =>
          have hm_pos : 0 < min (t m) (1 / ((m : ℝ) + 2)) := lt_min ih.1 (by positivity)
          have hm := hstep_spec hm_pos
          refine ⟨hm.1.1, ?_, hm.2⟩
          calc t (m + 1) < min (min (t m) (1 / ((m : ℝ) + 2))) _ := hm.1.2
            _ ≤ min (t m) (1 / ((m : ℝ) + 2)) := min_le_left _ _
            _ ≤ 1 / ((m : ℝ) + 2) := min_le_right _ _
            _ = 1 / (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
      have ht_succ (k : ℕ) : t (k + 1) < t k := by
        have hm_pos : 0 < min (t k) (1 / ((k : ℝ) + 2)) := lt_min (ht_all k).1 (by positivity)
        calc t (k + 1) < min (min (t k) (1 / ((k : ℝ) + 2))) _ := (hstep_spec hm_pos).1.2
          _ ≤ min (t k) (1 / ((k : ℝ) + 2)) := min_le_left _ _
          _ ≤ t k := min_le_left _ _
      have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt ht_succ
      have ht_lim : Tendsto t atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ (ht_all k).1.le) (fun k ↦ (ht_all k).2.1.le)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have ht_nhds : Tendsto t atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
          (Eventually.of_forall fun k ↦ mem_Ioi.mpr (ht_all k).1)
      have hvar_k (k : ℕ) :
          (cauchyFluxMeasure Ω ℱ (parallelSet U (t k))).variation univ ≤ M := by
        have hstr := (ht_all k).2.2.1
        have had := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hstr
        exact (variation_cauchyFluxMeasure_le hℱ had (ht_all k).2.2.2.1 univ).trans
          (ht_all k).2.2.2.2.1
      refine ⟨t, M, ht_anti, fun k ↦ (ht_all k).1, ht_lim, hM_lt,
        fun k ↦ ⟨(ht_all k).2.2.1,
          strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (ht_all k).2.2.1, hvar_k k⟩,
        fun φ hφ hcφ hsφ ↦ ?_⟩
      have hτU_nt := cauchyFluxMeasure_eq_normalTraceMeasure hℱ hU
      have hsmooth_lim : ∀ ψ : 𝓓(Ω₀, ℝ),
          Tendsto (fun k ↦ ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x
            ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))])
            atTop (𝓝 (∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U])) := by
        intro ψ
        have hψ1 : ContDiff ℝ 1 (ψ : Euc (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
        let hlip := isBoundedLipschitzOn_of_contDiff_hasCompactSupport Ω hψ1 ψ.hasCompactSupport
        let u := w1pTopOfBoundedLipschitz Ω₀ hlip
        have ht_u := hν_tr_lim t ht_nhds (fun k ↦ (ht_all k).2.2.2.2.2) u
        have hrhs_eq : normalTraceW1Infty Ω₀ F U u =
            ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U] := by
          rw [normalTraceW1Infty_eq_normalTraceC1 Ω₀ hF hU_open.measurableSet hψ1
            ψ.hasCompactSupport ψ.tsupport_subset]
          exact (hasNormalTraceMeasure_iff.mp hτU_nt).2 ψ hψ1 ψ.hasCompactSupport ψ.tsupport_subset
        rw [hrhs_eq] at ht_u
        refine ht_u.congr fun k ↦ ?_
        have htk_mem := hν_tr_mem (t k) (ht_all k).2.2.2.2.2
        have htk_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (ht_all k).2.2.1
        have hτk_eq : cauchyFluxMeasure Ω ℱ (parallelSet U (t k)) = ν_tr (t k) :=
          (cauchyFluxMeasure_eq_normalTraceMeasure hℱ htk_ad).unique hΩ htk_mem.2.1
        rw [← hτk_eq]
        refine VectorMeasure.integral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp
          (isConcentratedOn_iff.mp
            (isConcentratedOn_cauchyFluxMeasure Ω ℱ (parallelSet U (t k))))] with x hx
        have hxfr : x ∈ frontier (parallelSet U (t k)) := not_not.mp hx
        exact w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω₀ hlip
          ((hUΩ.mono_left (parallelSet_subset_self U (ht_all k).1.le)).closure_subset
            (frontier_subset_closure hxfr))
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ_φ, hδ_φ, hδ_φΩ⟩ := hcφ.isCompact.exists_cthickening_subset_open hΩ hsφ
      let C_tot : ℝ := 3 * (M.toReal + (cauchyFluxMeasure Ω ℱ U).variation.real univ + 1)
      have hC_pos : 0 < C_tot := by
        dsimp [C_tot]
        linarith [ENNReal.toReal_nonneg (a := M),
          @measureReal_nonneg _ _ (cauchyFluxMeasure Ω ℱ U).variation univ]
      obtain ⟨ψ, -, hψ_dist⟩ := hφ.exists_testFunction_dist_le (Ω := Ω₀) hcφ.isCompact subset_rfl
        hδ_φ hδ_φΩ (div_pos hη hC_pos)
      filter_upwards [(Metric.tendsto_nhds.mp (hsmooth_lim ψ)) (η / 3) (by positivity)] with k hk
      rw [Real.dist_eq] at hk ⊢
      have herr_k : |∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
          ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))]| ≤
          η / 3 := by
        have h1 := abs_integral_signedMeasure_sub_le
          (cauchyFluxMeasure Ω ℱ (parallelSet U (t k))) hφ hcφ ψ.continuous ψ.hasCompactSupport
          (C := η / C_tot) fun x ↦ by rw [abs_sub_comm, ← Real.dist_eq]; exact hψ_dist x
        rw [max_eq_left (div_pos hη hC_pos).le] at h1
        have hvar_tr : (cauchyFluxMeasure Ω ℱ (parallelSet U (t k))).variation.real univ ≤
            M.toReal := ENNReal.toReal_mono hM_lt.ne (hvar_k k)
        calc |∫ᵛ x, φ x ∂[mulRR; _] - ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; _]|
            ≤ (η / C_tot) * M.toReal :=
              h1.trans (mul_le_mul_of_nonneg_left hvar_tr (div_pos hη hC_pos).le)
          _ = (3 * M.toReal / C_tot) * (η / 3) := by ring
          _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right ((div_le_one hC_pos).mpr (by
              dsimp [C_tot]
              linarith [@measureReal_nonneg _ _ (cauchyFluxMeasure Ω ℱ U).variation univ]))
              (by positivity)
          _ = η / 3 := one_mul _
      have herr_U : |∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U] -
          ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ U]| ≤ η / 3 := by
        have h1 := abs_integral_signedMeasure_sub_le (cauchyFluxMeasure Ω ℱ U)
          ψ.continuous ψ.hasCompactSupport hφ hcφ (C := η / C_tot) fun x ↦ by
            rw [← Real.dist_eq]; exact hψ_dist x
        rw [max_eq_left (div_pos hη hC_pos).le] at h1
        calc |∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; _] - ∫ᵛ x, φ x ∂[mulRR; _]|
            ≤ (η / C_tot) * (cauchyFluxMeasure Ω ℱ U).variation.real univ := h1
          _ = (3 * (cauchyFluxMeasure Ω ℱ U).variation.real univ / C_tot) * (η / 3) := by ring
          _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right ((div_le_one hC_pos).mpr (by
              dsimp [C_tot]; linarith [ENNReal.toReal_nonneg (a := M)])) (by positivity)
          _ = η / 3 := one_mul _
      have htri : |∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
            ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ U]| ≤
          |∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
              ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))]| +
          |∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
              ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U]| +
          |∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U] -
              ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ U]| := by
        have hsplit : ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
              ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ U] =
            (∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
              ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))]) +
            (∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ (parallelSet U (t k))] -
              ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U]) +
            (∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; cauchyFluxMeasure Ω ℱ U] -
              ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure Ω ℱ U]) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith

end ConsequencesOfMainTheorem

end Papers.arxiv_2410_09214
