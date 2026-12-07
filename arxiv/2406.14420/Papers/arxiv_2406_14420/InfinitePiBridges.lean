module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v3), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2406_14420.MiniBatchBridges
public import Papers.arxiv_2406_14420.Regularity

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Infinite Product Space Bridges and VFL Affine-Embedding Smoothness Helpers

Conditional expectation and second-moment conditioning lemmas on `Measure.infinitePi`, Borel
measurability and $L^2(\mathbb{P})$ regularity for mini-batch surrogate gradients under uniform
bounded centered-sample bounds, `Measure.infinitePi` verification of the EF-VFL stochastic
trajectory hypotheses, and smoothness/bounded-derivative bridges for affine-embedding VFL models
(`arXiv:2406.14420v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».InfinitePiSeed`,
  `Papers.«arxiv-2406.14420».infinitePiMeasure`,
  `Papers.«arxiv-2406.14420».infinitePiInitComp`,
  `Papers.«arxiv-2406.14420».infinitePiMiniBatch`,
  `Papers.«arxiv-2406.14420».infinitePiStepComp`: per-round product seed `(S, ξ)` coupling a
  mini-batch `Finset (Fin N)` with per-block compressor randomness, infinite product probability
  measure, and coordinate extractors.
* `Papers.«arxiv-2406.14420».measurable_miniBatchSurrogateGrad`,
  `Papers.«arxiv-2406.14420».memLp_miniBatchSurrogateGrad_of_norm_sub_le`: Borel measurability
  and $L^2(\mathbb{P})$ regularity of `miniBatchSurrogateGrad`.
* `Papers.«arxiv-2406.14420».infinitePi_initComp_contractive`,
  `Papers.«arxiv-2406.14420».infinitePi_miniBatch_unbiased_and_var`,
  `Papers.«arxiv-2406.14420».infinitePi_stepComp_meas_and_contractive`: `Measure.infinitePi`
  verification of initial contractivity, unbiased bounded-variance mini-batch updates, and
  conditional post-step compression contractivity.
* `Papers.«arxiv-2406.14420».hasLipschitzGrad_exactGrad_of_const_deriv`,
  `Papers.«arxiv-2406.14420».hasBoundedTensorDeriv_of_const_lin`,
  `Papers.«arxiv-2406.14420».hasLipschitzGrad_fusionObj`: smoothness and bounded-tensor-derivative
  bridges for VFL objectives with affine embeddings.

## Source correspondence

* `training_method.tex:84-118`, `convergence_guarantees.tex:8-43`, `proof.tex:57-66`:
  `InfinitePiSeed`, `infinitePiMeasure`, `infinitePiInitComp`, `infinitePiMiniBatch`,
  `infinitePiStepComp`, `measurable_miniBatchSurrogateGrad`,
  `memLp_miniBatchSurrogateGrad_of_norm_sub_le`, `infinitePi_initComp_contractive`,
  `infinitePi_miniBatch_unbiased_and_var`, `infinitePi_stepComp_meas_and_contractive`.
* `setup.tex:57-99`: `hasLipschitzGrad_exactGrad_of_const_deriv`,
  `hasBoundedTensorDeriv_of_const_lin`, `hasLipschitzGrad_fusionObj`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

/-! ### Product probability measures, conditioning, and mini-batch measurability -/

section InfinitePiMeasurability

private lemma measurePreserving_integral_comp {α β E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hmap := hf.map_eq; rw [← hmap] at hg ⊢; exact (integral_map hf.aemeasurable hg).symm

private lemma measurePreserving_integrable_of_comp {α β E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν)
    (hgf : Integrable (fun x ↦ g (f x)) μ) : Integrable g ν := by
  have hmap := hf.map_eq
  exact hmap ▸ (integrable_map_measure (by rwa [hmap] : AEStronglyMeasurable g (Measure.map f μ))
    hf.aemeasurable).mpr hgf

private lemma condExp_ae_le_of_forall_setIntegral_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (h𝒢 : 𝒢 ≤ mΩ) [IsProbabilityMeasure ℙ]
    {f g : Ω → ℝ} (hf : Integrable f ℙ) (hg_sm : StronglyMeasurable[𝒢] g) (hg : Integrable g ℙ)
    (hset : ∀ A : Set Ω, MeasurableSet[𝒢] A → ∫ ω in A, f ω ∂ℙ ≤ ∫ ω in A, g ω ∂ℙ) :
    ℙ[f | 𝒢] ≤ᵐ[ℙ] g := by
  let h : Ω → ℝ := ℙ[f | 𝒢]
  have hdiff_sm : StronglyMeasurable[𝒢] (g - h) := hg_sm.sub stronglyMeasurable_condExp
  have hnonneg_trim : 0 ≤ᵐ[ℙ.trim h𝒢] g - h := by
    refine ae_nonneg_of_forall_setIntegral_nonneg
      (Integrable.trim h𝒢 (hg.sub integrable_condExp) hdiff_sm) fun A hA _ ↦ ?_
    rw [restrict_trim h𝒢 ℙ hA, ← integral_trim h𝒢 hdiff_sm, Pi.sub_def,
      integral_sub hg.integrableOn integrable_condExp.integrableOn, sub_nonneg]
    exact (setIntegral_condExp h𝒢 hf hA).trans_le (hset A hA)
  have hzero_sm : StronglyMeasurable[𝒢] (fun _ : Ω ↦ (0 : ℝ)) := by
    let _ := 𝒢; exact stronglyMeasurable_const
  have hS : MeasurableSet[𝒢] {ω | ¬ (0 ≤ (g - h) ω)} :=
    (hzero_sm.measurableSet_le hdiff_sm).compl
  have hnull : ℙ {ω | ¬ (0 ≤ (g - h) ω)} = 0 := (trim_measurableSet_eq h𝒢 hS).symm ▸ hnonneg_trim
  change ℙ {ω | ¬ (h ω ≤ g ω)} = 0
  rwa [show {ω | ¬ (h ω ≤ g ω)} = {ω | ¬ (0 ≤ (g - h) ω)} from by ext ω; simp [sub_nonneg]]

private lemma measurePreserving_restrict_prod_eval {ι Ξ : Type*}
    [MeasurableSpace Ξ] (μ : ι → Measure Ξ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {j : ι} (hj : j ∉ s) :
    MeasurePreserving (fun ω : ι → Ξ ↦ (s.restrict ω, ω j))
      (Measure.infinitePi μ) ((Measure.pi fun i : s ↦ μ i).prod (μ j)) := by
  classical
  have hdj : Disjoint s {j} := Finset.disjoint_singleton_right.mpr hj
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ Ξ) hdj
  have hdef : (default : ({j} : Finset ι)).1 = j :=
    Finset.mem_singleton.mp (default : ({j} : Finset ι)).2
  have huniq : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : ({j} : Finset ι) ↦ Ξ))
      (Measure.pi fun i : ({j} : Finset ι) ↦ μ i) (μ j) :=
    hdef ▸ measurePreserving_piUnique (fun i : ({j} : Finset ι) ↦ μ i)
  have hcomp : (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({j} : Finset ι) ↦ Ξ))) ∘
      e.symm ∘ (s ∪ {j}).restrict = fun ω : ι → Ξ ↦ (s.restrict ω, ω j) := by
    ext ω : 1
    have he : e (s.restrict ω, fun _ : ({j} : Finset ι) ↦ ω j) = (s ∪ {j}).restrict ω := by
      ext ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with his | hij
      · exact Equiv.piFinsetUnion_left (fun _ : ι ↦ Ξ) hdj his hi
      · rw [Finset.mem_singleton] at hij; subst hij
        exact Equiv.piFinsetUnion_right (fun _ : ι ↦ Ξ) hdj (Finset.mem_singleton_self i) hi
    simp only [Function.comp_apply, Prod.map_apply, id_eq, MeasurableEquiv.piUnique_apply,
      e.symm_apply_eq.mpr he.symm]
  rw [← hcomp]
  exact ((MeasurePreserving.id _).prod huniq).comp
    ((measurePreserving_piFinsetUnion hdj μ).symm.comp
      ⟨(s ∪ {j}).measurable_restrict, Measure.infinitePi_map_restrict μ⟩)

private lemma setIntegral_preimage_restrict_prod_eval {ι Ξ E : Type*}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ι → Measure Ξ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {j : ι} (hj : j ∉ s) {B : Set (s → Ξ)} (hB : MeasurableSet B)
    {g : (s → Ξ) × Ξ → E}
    (hg : AEStronglyMeasurable g ((Measure.pi fun i : s ↦ μ i).prod (μ j))) :
    ∫ ω in s.restrict ⁻¹' B, g (s.restrict ω, ω j) ∂(Measure.infinitePi μ) =
      ∫ p in B ×ˢ (Set.univ : Set Ξ), g p ∂((Measure.pi fun i : s ↦ μ i).prod (μ j)) := by
  have hpre : (s.restrict ⁻¹' B : Set (ι → Ξ)) =
      (fun ω : ι → Ξ ↦ (s.restrict ω, ω j)) ⁻¹' (B ×ˢ Set.univ) := by ext ω; simp
  rw [← integral_indicator (hB.preimage s.measurable_restrict),
    ← integral_indicator (hB.prod MeasurableSet.univ), hpre]
  exact measurePreserving_integral_comp
    (measurePreserving_restrict_prod_eval μ s hj) (hg.indicator (hB.prod MeasurableSet.univ))

private lemma isContractiveCompressor_comp_measurePreserving {Ξ Ξ₀ H : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ξ₀] {μ : Measure Ξ} {ν : Measure Ξ₀}
    [NormedAddCommGroup H] [MeasurableSpace H]
    {C : Ξ₀ → H → H} {p : Ξ → Ξ₀} {α : ℝ} (hp : MeasurePreserving p μ ν)
    (hC : Optimization.IsContractiveCompressor C ν α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) :
    Optimization.IsContractiveCompressor (fun s u ↦ C (p s) u) μ α ∧
      StronglyMeasurable (Function.uncurry (fun s u ↦ C (p s) u)) := by
  refine ⟨Optimization.isContractiveCompressor_iff.mpr
      ⟨fun u ↦ (hC.memLp_apply u).comp_measurePreserving hp, fun u ↦ ?_⟩,
    hC_meas.comp_measurable (hp.measurable.prodMap measurable_id)⟩
  have hsm : StronglyMeasurable (fun y ↦ ‖C y u - u‖ ^ 2) :=
    ((hC_meas.comp_measurable (measurable_id.prodMk measurable_const)).sub
      stronglyMeasurable_const).norm.pow 2
  rw [measurePreserving_integral_comp hp hsm.aestronglyMeasurable]
  exact hC.integral_norm_sub_sq_le u

private lemma measurable_eval_piFinset {Ξ : Type*} [MeasurableSpace Ξ]
    {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    Measurable[Filtration.piFinset (X := fun _ : ℕ ↦ Ξ) s] (fun ω : ℕ → Ξ ↦ ω i) :=
  (measurable_pi_apply (⟨i, hi⟩ : ↥s)).comp (@comap_measurable (ℕ → Ξ) (↥s → Ξ) _ s.restrict)

private lemma stronglyMeasurable_toLp_pi {Ω ι : Type*} [Finite ι]
    (𝒢 : MeasurableSpace Ω) {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, Ω → X i} (hf : ∀ i, StronglyMeasurable[𝒢] (f i)) :
    StronglyMeasurable[𝒢] (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) := by
  let _ := Fintype.ofFinite ι; let _ := 𝒢
  exact Measurable.stronglyMeasurable <| (WithLp.measurable_toLp 2 (∀ i, X i)).comp
    (measurable_pi_iff.mpr fun i ↦ (hf i).measurable)

private lemma memLp_two_toLp_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
    {ℙ : Measure[mΩ] Ω} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, Ω → X i} (hf_sm : ∀ i, StronglyMeasurable[mΩ] (f i))
    (hf_mem : ∀ i, MemLp (f i) 2 ℙ) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) 2 ℙ := by
  rw [memLp_two_iff_integrable_sq_norm (stronglyMeasurable_toLp_pi mΩ hf_sm).aestronglyMeasurable,
    show (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ f i ω : PiLp 2 X)‖ ^ 2) = fun ω ↦ ∑ i : ι, ‖f i ω‖ ^ 2
      from funext fun ω ↦ PiLp.norm_sq_eq_of_L2 X _]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (hf_sm i).aestronglyMeasurable).mp (hf_mem i)

private lemma stronglyMeasurable_finitePiece {Ω₀ Y ι : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (𝒢 : MeasurableSpace Ω₀) {q : Ω₀ → ι} (hq : Measurable[𝒢] q)
    {f : ι → Ω₀ → Y} (hf : ∀ a : ι, StronglyMeasurable[𝒢] (f a)) :
    StronglyMeasurable[𝒢] (fun ω ↦ f (q ω) ω) := by
  classical
  let _ := Fintype.ofFinite ι; let _ := 𝒢
  rw [show (fun ω ↦ f (q ω) ω) =
      fun ω ↦ ∑ a : ι, Set.indicator (q ⁻¹' {a}) (fun _ ↦ (1 : ℝ)) ω • f a ω from by
    ext ω; rw [Finset.sum_eq_single (q ω)]
    · simp
    · intro a _ ha; simp [Set.indicator_of_notMem, ha.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    (stronglyMeasurable_const.indicator (hq (measurableSet_singleton a))).smul (hf a)

private lemma infinitePi_condExp_eq_and_sq_le {Ξ ι A V : Type*} [MeasurableSpace Ξ]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [CompleteSpace V]
    {μ : ℕ → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure ι}
    {j : ℕ} {s : Finset ℕ} (hj : j ∉ s) {p : Ξ → ι} (hp : MeasurePreserving p (μ j) ν)
    {𝒢 : MeasurableSpace (ℕ → Ξ)} (h𝒢s : 𝒢 ≤ Filtration.piFinset s)
    {z : (ℕ → Ξ) → A} (hz_sm : StronglyMeasurable[𝒢] z)
    {f : ι → A → V} (hf_meas : ∀ a : ι, Measurable (f a))
    {g : A → V} (hg_meas : Measurable g)
    (hf_mem : MemLp (fun ω ↦ f (p (ω j)) (z ω)) 2 (Measure.infinitePi μ))
    (hg_mem : MemLp (fun ω ↦ g (z ω)) 2 (Measure.infinitePi μ))
    (h_unb : ∀ a0 : A, ∫ a, f a a0 ∂ν = g a0)
    {bound : ℝ} (h_var : ∀ a0 : A, ∫ a, ‖f a a0 - g a0‖ ^ 2 ∂ν ≤ bound) :
    (Measure.infinitePi μ)[fun ω ↦ f (p (ω j)) (z ω) | 𝒢] =ᵐ[Measure.infinitePi μ]
        (fun ω ↦ g (z ω)) ∧
      (Measure.infinitePi μ)[fun ω ↦ ‖f (p (ω j)) (z ω) - g (z ω)‖ ^ 2 | 𝒢] ≤ᵐ[
          Measure.infinitePi μ] (fun _ ↦ bound) := by
  have hs_le : Filtration.piFinset (X := fun _ : ℕ ↦ Ξ) s ≤ MeasurableSpace.pi :=
    Filtration.le _ s
  obtain ⟨z₀, hz₀_sm, hz₀_eq⟩ :=
    (hz_sm.mono h𝒢s : StronglyMeasurable[MeasurableSpace.pi.comap s.restrict]
      z).exists_eq_measurable_comp
  have hg_sm : StronglyMeasurable[𝒢] (fun ω ↦ g (z ω)) :=
    hg_meas.stronglyMeasurable.comp_measurable hz_sm.measurable
  have hf_int := hf_mem.integrable one_le_two
  have hg_int := hg_mem.integrable one_le_two
  have hsq_int : Integrable (fun ω ↦ ‖f (p (ω j)) (z ω) - g (z ω)‖ ^ 2) (Measure.infinitePi μ) :=
    (memLp_two_iff_integrable_sq_norm (hf_mem.sub hg_mem).aestronglyMeasurable).mp
      (hf_mem.sub hg_mem)
  have hrhs_int : Integrable (fun _ : ℕ → Ξ ↦ bound) (Measure.infinitePi μ) := integrable_const _
  have hmp := measurePreserving_restrict_prod_eval μ s hj
  let P_prod := (Measure.pi fun i : s ↦ μ i).prod (μ j)
  let F : (↥s → Ξ) × Ξ → V := fun q ↦ f (p q.2) (z₀ q.1)
  let D : (↥s → Ξ) × Ξ → V := fun q ↦ g (z₀ q.1)
  have hF_sm : StronglyMeasurable F :=
    stronglyMeasurable_finitePiece inferInstance (hp.measurable.comp measurable_snd) fun a ↦
      (hf_meas a).stronglyMeasurable.comp_measurable (hz₀_sm.measurable.comp measurable_fst)
  have hD_sm : StronglyMeasurable D :=
    hg_meas.stronglyMeasurable.comp_measurable (hz₀_sm.measurable.comp measurable_fst)
  have hz_pt : ∀ ω, z₀ (s.restrict ω) = z ω := fun ω ↦ (congr_fun hz₀_eq ω).symm
  have hF_comp : (fun ω : ℕ → Ξ ↦ F (s.restrict ω, ω j)) = fun ω ↦ f (p (ω j)) (z ω) :=
    funext fun ω ↦ by dsimp only [F]; rw [hz_pt ω]
  have hD_comp : (fun ω : ℕ → Ξ ↦ D (s.restrict ω, ω j)) = fun ω ↦ g (z ω) :=
    funext fun ω ↦ by dsimp only [D]; rw [hz_pt ω]
  have hF_int : Integrable F P_prod := measurePreserving_integrable_of_comp hmp
    hF_sm.aestronglyMeasurable (by simpa only [hF_comp] using hf_int)
  have hD_int : Integrable D P_prod := measurePreserving_integrable_of_comp hmp
    hD_sm.aestronglyMeasurable (by simpa only [hD_comp] using hg_int)
  have hFV_sm : StronglyMeasurable (fun q ↦ ‖F q - D q‖ ^ 2) := (hF_sm.sub hD_sm).norm.pow 2
  have hFV_comp : (fun ω : ℕ → Ξ ↦ ‖F (s.restrict ω, ω j) - D (s.restrict ω, ω j)‖ ^ 2) =
      fun ω ↦ ‖f (p (ω j)) (z ω) - g (z ω)‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [F, D]; rw [hz_pt ω]
  have hFV_int : Integrable (fun q ↦ ‖F q - D q‖ ^ 2) P_prod := measurePreserving_integrable_of_comp
    hmp hFV_sm.aestronglyMeasurable (by simpa only [hFV_comp] using hsq_int)
  have hunb_pi : (Measure.infinitePi μ)[fun ω ↦ f (p (ω j)) (z ω) | Filtration.piFinset s] =ᵐ[
      Measure.infinitePi μ] fun ω ↦ g (z ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hs_le hf_int (fun _ _ _ ↦ hg_int.integrableOn)
      (fun A hA _ ↦ ?_) (hg_sm.mono h𝒢s).aestronglyMeasurable).symm
    obtain ⟨B_set, hB_set, rfl⟩ := hA
    rw [← hD_comp, ← hF_comp,
      setIntegral_preimage_restrict_prod_eval μ s hj hB_set hD_sm.aestronglyMeasurable,
      setIntegral_preimage_restrict_prod_eval μ s hj hB_set hF_sm.aestronglyMeasurable,
      setIntegral_prod D hD_int.integrableOn, setIntegral_prod F hF_int.integrableOn]
    refine setIntegral_congr_fun hB_set fun y _ ↦ ?_
    simp only [D, integral_const, Measure.restrict_univ, probReal_univ, one_smul]
    change _ = ∫ ξ, f (p ξ) (z₀ y) ∂(μ j)
    rw [measurePreserving_integral_comp hp (g := fun a : ι ↦ f a (z₀ y))
      StronglyMeasurable.of_discrete.aestronglyMeasurable, h_unb (z₀ y)]
  have hvar_pi : (Measure.infinitePi μ)[fun ω ↦ ‖f (p (ω j)) (z ω) - g (z ω)‖ ^ 2 |
      Filtration.piFinset s] ≤ᵐ[Measure.infinitePi μ] fun _ ↦ bound := by
    refine condExp_ae_le_of_forall_setIntegral_le hs_le hsq_int stronglyMeasurable_const hrhs_int
      fun A hA ↦ ?_
    obtain ⟨B_set, hB_set, rfl⟩ := hA
    let C : (↥s → Ξ) × Ξ → ℝ := fun _ ↦ bound
    have hC_eq : ∫ ω in s.restrict ⁻¹' B_set, bound ∂(Measure.infinitePi μ) =
        ∫ _y in B_set, bound ∂(Measure.pi fun i : s ↦ μ i) := by
      rw [setIntegral_preimage_restrict_prod_eval μ s hj hB_set
        (stronglyMeasurable_const : StronglyMeasurable C).aestronglyMeasurable,
        setIntegral_prod C (integrable_const _).integrableOn]
      exact setIntegral_congr_fun hB_set fun _ _ ↦ by
        simp [C, integral_const, Measure.restrict_univ, probReal_univ]
    rw [← hFV_comp,
      setIntegral_preimage_restrict_prod_eval μ s hj hB_set hFV_sm.aestronglyMeasurable,
      setIntegral_prod _ hFV_int.integrableOn, hC_eq]
    simp_rw [setIntegral_univ]
    refine setIntegral_mono_on hFV_int.integral_prod_left.integrableOn
      (integrable_const _).integrableOn hB_set fun y _ ↦ ?_
    change ∫ ξ, ‖f (p ξ) (z₀ y) - g (z₀ y)‖ ^ 2 ∂(μ j) ≤ bound
    rw [measurePreserving_integral_comp hp (g := fun a : ι ↦ ‖f a (z₀ y) - g (z₀ y)‖ ^ 2)
      StronglyMeasurable.of_discrete.aestronglyMeasurable]
    exact h_var (z₀ y)
  refine ⟨(condExp_condExp_of_le h𝒢s hs_le).symm.trans ((condExp_congr_ae hunb_pi).trans
      (Eventually.of_forall (congr_fun
        (condExp_of_stronglyMeasurable (h𝒢s.trans hs_le) hg_sm hg_int)))), ?_⟩
  have hce := condExp_of_stronglyMeasurable (h𝒢s.trans hs_le)
    (stronglyMeasurable_const : StronglyMeasurable[𝒢] fun _ ↦ bound) hrhs_int
  exact (condExp_condExp_of_le h𝒢s hs_le).symm.trans_le
    (hce ▸ condExp_mono integrable_condExp hrhs_int hvar_pi)

/-- Borel measurability of `miniBatchSurrogateGrad dh h grad_φ S` as a function on
`ParamSpace K d × JointEmbed K N E` when `dh` is state-independent and `h`, `grad_φ` are
continuous. -/
theorem measurable_miniBatchSurrogateGrad {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (hdh_const : ∀ k n x y, dh k n x = dh k n y)
    (hh_cont : ∀ k n, Continuous (h k n)) (hgrad_cont : ∀ n, Continuous (grad_φ n))
    (S : Finset (Fin N)) :
    Measurable (fun z : ParamSpace K d × JointEmbed K N E ↦
      miniBatchSurrogateGrad dh h grad_φ S z.1 z.2) := by
  refine Continuous.measurable ?_; simp_rw [miniBatchSurrogateGrad_def]
  refine (PiLp.continuous_toLp 2 (fun k ↦ ParamBlock (d k))).comp
    (continuous_pi fun k ↦ Continuous.const_smul (continuous_finsetSum S fun n _ ↦ ?_)
      (S.card : ℝ)⁻¹)
  rw [show (fun z : ParamSpace K d × JointEmbed K N E ↦ (dh k n (z.1 k)).adjoint
      (grad_φ n (sampleRow (surrogateInput (blockMap h) z.2 z.1 k) n) k)) =
      fun z ↦ (dh k n 0).adjoint
        (grad_φ n (sampleRow (surrogateInput (blockMap h) z.2 z.1 k) n) k) from
      funext fun z ↦ by rw [hdh_const k n (z.1 k) 0]]
  refine (dh k n 0).adjoint.continuous.comp ((PiLp.proj (𝕜 := ℝ) 2 _ k).continuous.comp
    ((hgrad_cont n).comp ?_))
  simp_rw [sampleRow_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_))
  by_cases hjk : j = k
  · subst hjk
    rw [show (fun z : ParamSpace K d × JointEmbed K N E ↦
        surrogateInput (blockMap h) z.2 z.1 j j (n, m)) = fun z ↦ h j n (z.1 j) m from
      funext fun z ↦ by simp]
    exact (PiLp.proj (𝕜 := ℝ) 2 _ m).continuous.comp
      ((hh_cont j n).comp ((PiLp.proj (𝕜 := ℝ) 2 _ j).continuous.comp continuous_fst))
  · rw [show (fun z : ParamSpace K d × JointEmbed K N E ↦
        surrogateInput (blockMap h) z.2 z.1 k j (n, m)) = fun z ↦ z.2 j (n, m) from
      funext fun z ↦ by simp [surrogateInput_ne _ _ _ hjk]]
    exact (PiLp.proj (𝕜 := ℝ) 2 _ (n, m)).continuous.comp
      ((PiLp.proj (𝕜 := ℝ) 2 _ j).continuous.comp continuous_snd)

/-- $L^2(\mathbb{P})$ regularity of `miniBatchSurrogateGrad` whenever `surrogateGrad` is in
$L^2(\mathbb{P})$ and every per-sample centered surrogate gradient has norm at most `σ`. -/
theorem memLp_miniBatchSurrogateGrad_of_norm_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ] {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E) {σ : ℝ} (hσ : 0 ≤ σ)
    (hVar_unif : ∀ (x' : ParamSpace K d) (G' : JointEmbed K N E) (n : Fin N),
      ‖(WithLp.toLp 2 fun k : Fin (K + 1) ↦ (dh k n (x' k)).adjoint
          (grad_φ n (sampleRow (surrogateInput (blockMap h) G' x' k) n) k) : ParamSpace K d) -
        surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x' G'‖ ≤ σ)
    {S : Ω → Finset (Fin N)} {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hgHat_sm : StronglyMeasurable[mΩ]
      (fun ω ↦ miniBatchSurrogateGrad dh h grad_φ (S ω) (x ω) (G ω)))
    (hgDet_mem : MemLp
      (fun ω ↦ surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) (x ω) (G ω))
      2 ℙ) :
    MemLp (fun ω ↦ miniBatchSurrogateGrad dh h grad_φ (S ω) (x ω) (G ω)) 2 ℙ := by
  refine (hgDet_mem.norm.add (memLp_const σ)).of_le hgHat_sm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hσ)]
  by_cases hS : (S ω).Nonempty
  · let v : Fin N → ParamSpace K d := fun n ↦ WithLp.toLp 2 fun k ↦ (dh k n (x ω k)).adjoint
      (grad_φ n (sampleRow (surrogateInput (blockMap h) (G ω) (x ω) k) n) k)
    let gDet := surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) (x ω) (G ω)
    rw [miniBatchSurrogateGrad_eq_sampleAvg]
    have hcard_pos : (0 : ℝ) < (S ω).card := Nat.cast_pos.mpr hS.card_pos
    calc ‖((S ω).card : ℝ)⁻¹ • ∑ n ∈ S ω, v n‖
      _ = ((S ω).card : ℝ)⁻¹ * ‖∑ n ∈ S ω, v n‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ((S ω).card : ℝ)⁻¹ * ∑ n ∈ S ω, ‖v n‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((S ω).card : ℝ)⁻¹ * ∑ _n ∈ S ω, (‖gDet‖ + σ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
          have htri := norm_add_le gDet (v n - gDet)
          rw [show gDet + (v n - gDet) = v n by abel] at htri; linarith [hVar_unif (x ω) (G ω) n]
      _ = ‖gDet‖ + σ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,
      show miniBatchSurrogateGrad dh h grad_φ ∅ (x ω) (G ω) = 0 from PiLp.ext fun _ ↦ by simp,
      norm_zero]
    linarith [norm_nonneg
      (surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) (x ω) (G ω))]

end InfinitePiMeasurability

/-! ### EF-VFL trajectory assumptions on `Measure.infinitePi` -/

section InfinitePiTrajectory

/-- Per-round product seed `(S, ξ)` coupling a mini-batch `S : Finset (Fin N)` with per-block
compressor randomness `ξ k : Ξ k`. -/
abbrev InfinitePiSeed (N K : ℕ) (Ξ : Fin (K + 1) → Type*) : Type _ :=
  Finset (Fin N) × (∀ k : Fin (K + 1), Ξ k)

/-- Product probability measure on `ℕ → InfinitePiSeed N K Ξ` with i.i.d. uniform mini-batches
and independent per-block compressor seeds. -/
noncomputable def infinitePiMeasure
    {K N B : ℕ} (hBN : B ≤ N) {Ξ : Fin (K + 1) → Type*} [∀ k, MeasurableSpace (Ξ k)]
    (μ_comp : ∀ k : Fin (K + 1), Measure (Ξ k)) : Measure (ℕ → InfinitePiSeed N K Ξ) :=
  Measure.infinitePi fun _ ↦
    (Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)).prod
      (Measure.pi μ_comp)

theorem infinitePiMeasure_def
    {K N B : ℕ} (hBN : B ≤ N) {Ξ : Fin (K + 1) → Type*} [∀ k, MeasurableSpace (Ξ k)]
    (μ_comp : ∀ k : Fin (K + 1), Measure (Ξ k)) :
    infinitePiMeasure hBN μ_comp = Measure.infinitePi fun _ ↦
      (Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)).prod
        (Measure.pi μ_comp) := by rfl

/-- Initial compressor extracted from round-`0` seed `(ω 0).2 k` on the product space. -/
def infinitePiInitComp
    {K N : ℕ} {E : Fin (K + 1) → ℕ} {Ξ : Fin (K + 1) → Type*}
    (C : ∀ k : Fin (K + 1), Ξ k → BlockEmbed N (E k) → BlockEmbed N (E k))
    (k : Fin (K + 1)) (ω : ℕ → InfinitePiSeed N K Ξ) (u : BlockEmbed N (E k)) :
    BlockEmbed N (E k) :=
  C k ((ω 0).2 k) u

@[simp, grind =]
theorem infinitePiInitComp_apply
    {K N : ℕ} {E : Fin (K + 1) → ℕ} {Ξ : Fin (K + 1) → Type*}
    (C : ∀ k : Fin (K + 1), Ξ k → BlockEmbed N (E k) → BlockEmbed N (E k))
    (k : Fin (K + 1)) (ω : ℕ → InfinitePiSeed N K Ξ) (u : BlockEmbed N (E k)) :
    infinitePiInitComp C k ω u = C k ((ω 0).2 k) u := by rfl

/-- Stochastic mini-batch surrogate update at round `t` extracted from odd coordinate
`(ω (2 * t + 1)).1`. -/
noncomputable def infinitePiMiniBatch
    {K N : ℕ} {d E : Fin (K + 1) → ℕ} {Ξ : Fin (K + 1) → Type*}
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (t : ℕ) (ω : ℕ → InfinitePiSeed N K Ξ) (x : ParamSpace K d) (G : JointEmbed K N E) :
    ParamSpace K d :=
  miniBatchSurrogateGrad dh h grad_φ (ω (2 * t + 1)).1 x G

@[simp, grind =]
theorem infinitePiMiniBatch_apply
    {K N : ℕ} {d E : Fin (K + 1) → ℕ} {Ξ : Fin (K + 1) → Type*}
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (t : ℕ) (ω : ℕ → InfinitePiSeed N K Ξ) (x : ParamSpace K d) (G : JointEmbed K N E) :
    infinitePiMiniBatch h dh grad_φ t ω x G =
      miniBatchSurrogateGrad dh h grad_φ (ω (2 * t + 1)).1 x G := by rfl

/-- Post-step compressor at round `t` extracted from even coordinate `(ω (2 * t + 2)).2 k`. -/
def infinitePiStepComp
    {K N : ℕ} {E : Fin (K + 1) → ℕ} {Ξ : Fin (K + 1) → Type*}
    (C : ∀ k : Fin (K + 1), Ξ k → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) (k : Fin (K + 1)) (ω : ℕ → InfinitePiSeed N K Ξ) (u : BlockEmbed N (E k)) :
    BlockEmbed N (E k) :=
  C k ((ω (2 * t + 2)).2 k) u

@[simp, grind =]
theorem infinitePiStepComp_apply
    {K N : ℕ} {E : Fin (K + 1) → ℕ} {Ξ : Fin (K + 1) → Type*}
    (C : ∀ k : Fin (K + 1), Ξ k → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) (k : Fin (K + 1)) (ω : ℕ → InfinitePiSeed N K Ξ) (u : BlockEmbed N (E k)) :
    infinitePiStepComp C t k ω u = C k ((ω (2 * t + 2)).2 k) u := by rfl

/-- Initial compressor regularity and `α`-contractivity on `infinitePiMeasure`. -/
theorem infinitePi_initComp_contractive
    {K N B : ℕ} (hBN : B ≤ N) {d E : Fin (K + 1) → ℕ}
    {Ξ : Fin (K + 1) → Type*} [∀ k, MeasurableSpace (Ξ k)]
    (μ_comp : ∀ k : Fin (K + 1), Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ_comp k)]
    (C : ∀ k : Fin (K + 1), Ξ k → BlockEmbed N (E k) → BlockEmbed N (E k)) {α : ℝ}
    (hC : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (C k) (μ_comp k) α)
    (hC_meas : ∀ k : Fin (K + 1), StronglyMeasurable (Function.uncurry (C k)))
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)) (x₀ : ParamSpace K d) :
    IsProbabilityMeasure (infinitePiMeasure hBN μ_comp) ∧
      (∀ k, StronglyMeasurable (fun ω ↦ infinitePiInitComp C k ω (H k (x₀ k)))) ∧
      (∀ k, Optimization.IsContractiveCompressor
        (infinitePiInitComp C k) (infinitePiMeasure hBN μ_comp) α) := by
  let ν : Measure (InfinitePiSeed N K Ξ) :=
    (Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)).prod
      (Measure.pi μ_comp)
  have : IsProbabilityMeasure
      (Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) :=
    Optimization.instIsProbabilityMeasureRandKMeasure _
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hℙ_prob : IsProbabilityMeasure (infinitePiMeasure hBN μ_comp) := by
    rw [infinitePiMeasure_def]; infer_instance
  have hStepC (k : Fin (K + 1)) :=
    isContractiveCompressor_comp_measurePreserving (C := C k)
      ((measurePreserving_eval μ_comp k).comp (measurePreserving_snd
        (μ := Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm))
        (ν := Measure.pi μ_comp)))
      (hC k) (hC_meas k)
  have hInit_all (k : Fin (K + 1)) := isContractiveCompressor_comp_measurePreserving
    (C := fun s : InfinitePiSeed N K Ξ ↦ C k (s.2 k))
    (measurePreserving_eval_infinitePi (fun _ ↦ ν) 0) (hStepC k).1 (hStepC k).2
  refine ⟨hℙ_prob, fun k ↦ (hInit_all k).2.comp_measurable (measurable_id.prodMk measurable_const),
    fun k ↦ (hInit_all k).1⟩

section InfinitePiShared

variable {K N B : ℕ} (hB : 1 ≤ B) (hBN : B ≤ N) {d E : Fin (K + 1) → ℕ}
  {Ξ : Fin (K + 1) → Type*} [∀ k, MeasurableSpace (Ξ k)]
  (μ_comp : ∀ k : Fin (K + 1), Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ_comp k)]
  (C : ∀ k : Fin (K + 1), Ξ k → BlockEmbed N (E k) → BlockEmbed N (E k)) {α : ℝ}
  (hC : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (C k) (μ_comp k) α)
  (hC_meas : ∀ k : Fin (K + 1), StronglyMeasurable (Function.uncurry (C k)))
  (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
  (dh : ∀ k : Fin (K + 1),
    Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
  (φ : Fin N → SampleEmbed K E → ℝ) (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
  {L H_bound σ : ℝ}
  (hΦ : TauCeti.HasLipschitzGrad L (fusionObj φ) (fusionGrad grad_φ))
  (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (blockMap h k) (blockDeriv dh k) H_bound)
  (hσ : 0 ≤ σ)
  (hBatch_meas : ∀ S : Finset (Fin N),
    Measurable (fun z : ParamSpace K d × JointEmbed K N E ↦
      miniBatchSurrogateGrad dh h grad_φ S z.1 z.2))
  (hVar_unif : ∀ (x' : ParamSpace K d) (G' : JointEmbed K N E) (n : Fin N),
    ‖(WithLp.toLp 2 fun k : Fin (K + 1) ↦ (dh k n (x' k)).adjoint
        (grad_φ n (sampleRow (surrogateInput (blockMap h) G' x' k) n) k) : ParamSpace K d) -
      surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x' G'‖ ≤ σ)
  (x₀ : ParamSpace K d) (η : ℝ)

include hB hBN μ_comp C hC hC_meas h dh φ grad_φ hΦ hH hσ hBatch_meas hVar_unif x₀ η

private lemma infinitePi_traj_core :
    let ℙ := infinitePiMeasure hBN μ_comp
    let initComp := infinitePiInitComp C
    let gTilde := infinitePiMiniBatch h dh grad_φ
    let stepComp := infinitePiStepComp C
    let H := blockMap h; let DH := blockDeriv dh; let grad_Φ := fusionGrad grad_φ
    (∀ t : ℕ, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
        (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
        (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) ∧
      HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
        (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
        (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B) ∧
      (∀ t : ℕ, ∀ k, StronglyMeasurable (fun ω ↦
          stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
            efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)) ∧
        Optimization.IsCondContractiveCompressor
          (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) := by
  rw [infinitePiMeasure_def]
  intro ℙ initComp gTilde stepComp H DH grad_Φ
  let ν : Measure (InfinitePiSeed N K Ξ) :=
    (Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)).prod
      (Measure.pi μ_comp)
  have : IsProbabilityMeasure
      (Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) :=
    Optimization.instIsProbabilityMeasureRandKMeasure _
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hℙ_prob : IsProbabilityMeasure ℙ := inferInstance
  have hStepC (k : Fin (K + 1)) :
      Optimization.IsContractiveCompressor
        (fun s₀ : InfinitePiSeed N K Ξ ↦ C k (s₀.2 k)) ν α ∧
      StronglyMeasurable (Function.uncurry fun s₀ : InfinitePiSeed N K Ξ ↦ C k (s₀.2 k)) :=
    isContractiveCompressor_comp_measurePreserving (C := C k)
      ((measurePreserving_eval μ_comp k).comp (measurePreserving_snd
        (μ := Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm))
        (ν := Measure.pi μ_comp)))
      (hC k) (hC_meas k)
  have hInit := infinitePi_initComp_contractive hBN μ_comp C hC hC_meas (blockMap h) x₀
  have hInit_meas : ∀ k, StronglyMeasurable (fun ω ↦ initComp k ω (H k (x₀ k))) := hInit.2.1
  have hInit_comp : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α := hInit.2.2
  have hStep_all (t : ℕ) (k : Fin (K + 1)) (s : Finset ℕ) (hs : 2 * t + 2 ∉ s) :=
    Optimization.IsContractiveCompressor.isCondContractiveCompressor_infinitePi
      (μ := fun _ : ℕ ↦ ν) (C := fun s₀ : InfinitePiSeed N K Ξ ↦ C k (s₀.2 k))
      (j := 2 * t + 2) (hStepC k).1 (hStepC k).2 s hs
  let x := efvflParam H x₀ η initComp gTilde stepComp
  let G := efvflSurrogate H x₀ η initComp gTilde stepComp
  let 𝔽 := Filtration.piFinset (X := fun _ : ℕ ↦ InfinitePiSeed N K Ξ)
  let prP (k : Fin (K + 1)) := PiLp.proj (𝕜 := ℝ) 2 (fun j ↦ ParamBlock (d j)) k
  let prB (k : Fin (K + 1)) := PiLp.proj (𝕜 := ℝ) 2 (fun j ↦ BlockEmbed N (E j)) k
  have sm_gTilde (t : ℕ) (hxt : StronglyMeasurable[𝔽 (Finset.range (2 * t + 1))] (x t))
      (hGt : StronglyMeasurable[𝔽 (Finset.range (2 * t + 1))] (G t)) :
      StronglyMeasurable[𝔽 (Finset.range (2 * t + 2))] (fun ω ↦ gTilde t ω (x t ω) (G t ω)) := by
    have hle := 𝔽.mono (Finset.range_mono (show 2 * t + 1 ≤ 2 * t + 2 by omega))
    exact stronglyMeasurable_finitePiece (𝔽 (Finset.range (2 * t + 2)))
      (measurable_fst.comp (measurable_eval_piFinset (Finset.mem_range.mpr (by omega))))
      fun S ↦ (hBatch_meas S).stronglyMeasurable.comp_measurable
        ((hxt.mono hle).measurable.prodMk (hGt.mono hle).measurable)
  have htraj : ∀ t : ℕ,
      StronglyMeasurable[𝔽 (Finset.range (2 * t + 1))] (x t) ∧ MemLp (x t) 2 ℙ ∧
        StronglyMeasurable[𝔽 (Finset.range (2 * t + 1))] (G t) ∧ MemLp (G t) 2 ℙ := by
    intro t; induction t with
    | zero =>
      have hx0_eq : x 0 = fun _ ↦ x₀ := funext (efvflParam_zero H x₀ η initComp gTilde stepComp)
      have hG0_comp (k : Fin (K + 1)) :
          (fun ω ↦ G 0 ω k) = fun ω ↦ initComp k ω (H k (x₀ k)) :=
        funext fun ω ↦ efvflSurrogate_zero_apply H x₀ η initComp gTilde stepComp ω k
      have hG0_sm : StronglyMeasurable[𝔽 (Finset.range 1)] (G 0) :=
        stronglyMeasurable_toLp_pi _ fun k ↦ by
          rw [hG0_comp k]
          exact (hC_meas k).comp_measurable (((measurable_pi_apply k).comp (measurable_snd.comp
            (measurable_eval_piFinset (Finset.mem_range.mpr (by omega))))).prodMk
              measurable_const)
      exact ⟨by rw [hx0_eq]; exact @stronglyMeasurable_const _ _ (𝔽 (Finset.range 1)) _ x₀,
        by rw [hx0_eq]; exact memLp_const x₀, hG0_sm,
        memLp_two_toLp_pi (fun k ↦ by rw [hG0_comp k]; exact hInit_meas k)
          (fun k ↦ by rw [hG0_comp k]; exact (hInit_comp k).memLp_apply (H k (x₀ k)))⟩
    | succ t ih =>
      rcases ih with ⟨hx_t_sm, hx_mem, hG_t_sm, hG_mem⟩
      have h_t_le_post := 𝔽.mono (Finset.range_mono (show 2 * t + 1 ≤ 2 * t + 2 by omega))
      have h_post_le_next :=
        𝔽.mono (Finset.range_mono (show 2 * t + 2 ≤ 2 * (t + 1) + 1 by omega))
      have hgHat_sm_post := sm_gTilde t hx_t_sm hG_t_sm
      have hgDet_mem : MemLp (fun ω ↦ surrogateGrad H DH grad_Φ (x t ω) (G t ω)) 2 ℙ :=
        memLp_surrogateGrad_comp hΦ hH (hx_t_sm.mono (Filtration.le _ _)) hx_mem
          (hG_t_sm.mono (Filtration.le _ _)) hG_mem
      have hgHat_mem := memLp_miniBatchSurrogateGrad_of_norm_sub_le dh h grad_φ hσ hVar_unif
        (hgHat_sm_post.mono (Filtration.le _ _)) hgDet_mem
      have hx_succ : x (t + 1) = fun ω ↦ x t ω - η • gTilde t ω (x t ω) (G t ω) :=
        funext (efvflParam_succ H x₀ η initComp gTilde stepComp t)
      have hx_next_sm_post : StronglyMeasurable[𝔽 (Finset.range (2 * t + 2))] (x (t + 1)) := by
        rw [hx_succ]; exact (hx_t_sm.mono h_t_le_post).sub (hgHat_sm_post.const_smul η)
      have hx_next_mem : MemLp (x (t + 1)) 2 ℙ := by
        rw [hx_succ]; exact hx_mem.sub (hgHat_mem.const_smul η)
      have hG_succ (k : Fin (K + 1)) : (fun ω ↦ G (t + 1) ω k) =
          fun ω ↦ G t ω k + stepComp t k ω (H k (x (t + 1) ω k) - G t ω k) :=
        funext fun ω ↦ by rw [efvflSurrogate_succ_apply, ef21Update_apply]
      have hG_next_sm : StronglyMeasurable[𝔽 (Finset.range (2 * (t + 1) + 1))] (G (t + 1)) := by
        refine stronglyMeasurable_toLp_pi _ fun k ↦ ?_; rw [hG_succ k]
        have hGtk_sm := (prB k).continuous.comp_stronglyMeasurable
          (hG_t_sm.mono (h_t_le_post.trans h_post_le_next))
        have hxnk_sm := (prP k).continuous.comp_stronglyMeasurable
          (hx_next_sm_post.mono h_post_le_next)
        exact hGtk_sm.add ((hC_meas k).comp_measurable
          (((measurable_pi_apply k).comp (measurable_snd.comp
            (measurable_eval_piFinset (Finset.mem_range.mpr (by omega))))).prodMk
              ((hH k).continuous.comp_stronglyMeasurable hxnk_sm |>.sub hGtk_sm).measurable))
      have hG_next_mem : MemLp (G (t + 1)) 2 ℙ := by
        refine memLp_two_toLp_pi (fun k ↦ (prB k).continuous.comp_stronglyMeasurable
            (hG_next_sm.mono (Filtration.le _ _))) fun k ↦ ?_
        have hGtk_mem := hG_mem.continuousLinearMap_comp (prB k)
        have hdiff_sm := ((hH k).continuous.comp_stronglyMeasurable
          ((prP k).continuous.comp_stronglyMeasurable hx_next_sm_post)).sub
          ((prB k).continuous.comp_stronglyMeasurable (hG_t_sm.mono h_t_le_post))
        have hcomp_mem := (hStep_all t k _ Finset.notMem_range_self).memLp_comp hdiff_sm
          (((hH k).memLp_two_comp ((prP k).continuous.comp_stronglyMeasurable
            (hx_next_sm_post.mono (Filtration.le _ _)))
            (hx_next_mem.continuousLinearMap_comp (prP k))).sub hGtk_mem)
        rw [hG_succ k]; exact hGtk_mem.add hcomp_mem
      exact ⟨hx_next_sm_post.mono h_post_le_next, hx_next_mem, hG_next_sm, hG_next_mem⟩
  have hSigma_le (t : ℕ) : efvflSigma H x₀ η initComp gTilde stepComp t ≤
      𝔽 (Finset.range (2 * t + 1)) := by
    rw [efvflSigma_def]; refine iSup₂_le fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hmono := 𝔽.mono (Finset.range_mono (show 2 * s + 1 ≤ 2 * t + 1 by omega))
    exact sup_le ((htraj s).1.mono hmono).measurable.comap_le
      ((htraj s).2.2.1.mono hmono).measurable.comap_le
  have hPost_le (t : ℕ) : efvflPostStepSigma H x₀ η initComp gTilde stepComp t ≤
      𝔽 (Finset.range (2 * t + 2)) := by
    rw [efvflPostStepSigma_def]
    have h_le := 𝔽.mono (Finset.range_mono (show 2 * t + 1 ≤ 2 * t + 2 by omega))
    have hx_post : StronglyMeasurable[𝔽 (Finset.range (2 * t + 2))] (x (t + 1)) := by
      rw [show x (t + 1) = fun ω ↦ x t ω - η • gTilde t ω (x t ω) (G t ω) from
        funext (efvflParam_succ H x₀ η initComp gTilde stepComp t)]
      exact ((htraj t).1.mono h_le).sub ((sm_gTilde t (htraj t).1 (htraj t).2.2.1).const_smul η)
    exact sup_le ((hSigma_le t).trans h_le) hx_post.measurable.comap_le
  refine ⟨fun t ↦ ?_, fun t k ↦ ⟨?_, ?_⟩⟩
  · have hz_sm :=
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp (t := t) le_rfl).prodMk
        (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp (t := t) le_rfl)
    have hgDet_meas : Measurable (fun z : ParamSpace K d × JointEmbed K N E ↦
        surrogateGrad H DH grad_Φ z.1 z.2) := by
      rw [show (fun z : ParamSpace K d × JointEmbed K N E ↦ surrogateGrad H DH grad_Φ z.1 z.2) =
        fun z ↦ miniBatchSurrogateGrad dh h grad_φ Finset.univ z.1 z.2 from
        funext fun z ↦ (miniBatchSurrogateGrad_univ dh h grad_φ z.1 z.2).symm]
      exact hBatch_meas Finset.univ
    have hgHat_sm := (sm_gTilde t (htraj t).1 (htraj t).2.2.1).mono (Filtration.le _ _)
    have hgDet_mem : MemLp (fun ω ↦ surrogateGrad H DH grad_Φ (x t ω) (G t ω)) 2 ℙ :=
      memLp_surrogateGrad_comp hΦ hH ((htraj t).1.mono (Filtration.le _ _))
        (htraj t).2.1 ((htraj t).2.2.1.mono (Filtration.le _ _)) (htraj t).2.2.2
    have hgHat_mem := memLp_miniBatchSurrogateGrad_of_norm_sub_le dh h grad_φ hσ hVar_unif
      hgHat_sm hgDet_mem
    have hcore := infinitePi_condExp_eq_and_sq_le Finset.notMem_range_self
      (measurePreserving_fst : MeasurePreserving (fun s : InfinitePiSeed N K Ξ ↦ s.1) ν _)
      (hSigma_le t) hz_sm hBatch_meas hgDet_meas hgHat_mem hgDet_mem
      (fun z0 ↦ integral_miniBatchSurrogateGrad_randKMeasure dh h grad_φ hB hBN z0.1 z0.2)
      (fun z0 ↦ integral_norm_miniBatchSurrogateGrad_sub_sq_le dh h grad_φ hB hBN z0.1 z0.2
        (hVar_unif z0.1 z0.2))
    exact ⟨isUnbiasedUpdate_iff.mpr ⟨hgHat_sm, hgHat_mem, hcore.1⟩,
      hasBoundedUpdateVar_iff.mpr ⟨hσ, hB, hcore.2⟩⟩
  · exact (hC_meas k).comp_measurable
      (((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply (2 * t + 2)))).prodMk
        (((hH k).continuous.comp_stronglyMeasurable ((prP k).continuous.comp_stronglyMeasurable
          ((htraj (t + 1)).1.mono (Filtration.le _ _)))).sub
          ((prB k).continuous.comp_stronglyMeasurable
            ((htraj t).2.2.1.mono (Filtration.le _ _)))).measurable)
  · exact isCondContractiveCompressor_mono_measurableSpace (hPost_le t)
      (Filtration.le _ _) (hStep_all t k _ Finset.notMem_range_self)

/-- Unbiasedness and $O(\sigma^2 / B)$ bounded conditional variance on `infinitePiMeasure`
for `infinitePiMiniBatch`. -/
theorem infinitePi_miniBatch_unbiased_and_var :
    let ℙ := infinitePiMeasure hBN μ_comp
    let initComp := infinitePiInitComp C
    let gTilde := infinitePiMiniBatch h dh grad_φ
    let stepComp := infinitePiStepComp C
    let H := blockMap h; let DH := blockDeriv dh; let grad_Φ := fusionGrad grad_φ
    ∀ t : ℕ,
      IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
          (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
          (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) ∧
        HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
          (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
          (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B :=
  (infinitePi_traj_core hB hBN μ_comp C hC hC_meas h dh φ grad_φ
    hΦ hH hσ hBatch_meas hVar_unif x₀ η).1

/-- Post-step compressor strong measurability and conditional `α`-contractivity on
`infinitePiMeasure` for `infinitePiStepComp`. -/
theorem infinitePi_stepComp_meas_and_contractive :
    let ℙ := infinitePiMeasure hBN μ_comp
    let initComp := infinitePiInitComp C
    let gTilde := infinitePiMiniBatch h dh grad_φ
    let stepComp := infinitePiStepComp C
    let H := blockMap h
    ∀ t : ℕ, ∀ k : Fin (K + 1),
      StronglyMeasurable (fun ω ↦
          stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
            efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)) ∧
        Optimization.IsCondContractiveCompressor
          (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α :=
  (infinitePi_traj_core hB hBN μ_comp C hC hC_meas h dh φ grad_φ
    hΦ hH hσ hBatch_meas hVar_unif x₀ η).2

end InfinitePiShared

end InfinitePiTrajectory

/-! ### VFL smoothness and constant-Jacobian bridges -/

section VflSmoothnessBridges

/-- When every block derivative `DH k` is state-independent and bounded by `H_bound` and
`Φ` is `L_Φ`-smooth, the composite VFL objective `f = Φ ∘ jointMap H` is
`L_Φ * H_bound ^ 2`-smooth with gradient `exactGrad H DH grad_Φ`. -/
theorem hasLipschitzGrad_exactGrad_of_const_deriv {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    {f : ParamSpace K d → ℝ} {Φ : JointEmbed K N E → ℝ}
    {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound : ℝ} (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hDH_const : ∀ k x y, DH k x = DH k y) (hf_eq : f = fun x ↦ Φ (jointMap H x)) :
    TauCeti.HasLipschitzGrad (L_Φ * H_bound ^ 2) f (exactGrad H DH grad_Φ) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  have hHb_nn : 0 ≤ H_bound := (hH 0).nonneg
  refine ⟨mul_nonneg hΦ.nonneg (sq_nonneg H_bound),
    fun x ↦ hf_eq ▸ hasFDerivAt_comp_jointMap_of_smooth hΦ hH x, fun x y ↦ ?_⟩
  have hJ_sq : ‖jointMap H x - jointMap H y‖ ^ 2 ≤ (H_bound * ‖x - y‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2 (fun k ↦ BlockEmbed N (E k)),
      PiLp.norm_sq_eq_of_L2 (fun k ↦ ParamBlock (d k)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [PiLp.sub_apply, jointMap_apply, ← mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) ((hH k).norm_sub_le (x k) (y k)) 2
  have hJ : ‖jointMap H x - jointMap H y‖ ≤ H_bound * ‖x - y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hHb_nn (norm_nonneg _))).mp hJ_sq
  have hE_sq : ‖exactGrad H DH grad_Φ x - exactGrad H DH grad_Φ y‖ ^ 2 ≤
      (H_bound * ‖grad_Φ (jointMap H x) - grad_Φ (jointMap H y)‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2 (fun k ↦ ParamBlock (d k)),
      PiLp.norm_sq_eq_of_L2 (fun k ↦ BlockEmbed N (E k)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiff : exactGrad H DH grad_Φ x k - exactGrad H DH grad_Φ y k =
        (DH k (x k)).adjoint (grad_Φ (jointMap H x) k - grad_Φ (jointMap H y) k) := by
      rw [exactGrad_apply, exactGrad_apply, hDH_const k (y k) (x k), map_sub]
    rw [PiLp.sub_apply, hdiff, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hH k).norm_adjoint_apply_le (x k) _) 2
  have hE : ‖exactGrad H DH grad_Φ x - exactGrad H DH grad_Φ y‖ ≤
      H_bound * ‖grad_Φ (jointMap H x) - grad_Φ (jointMap H y)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hHb_nn (norm_nonneg _))).mp hE_sq
  exact hE.trans (calc H_bound * ‖grad_Φ (jointMap H x) - grad_Φ (jointMap H y)‖
    _ ≤ H_bound * (L_Φ * ‖jointMap H x - jointMap H y‖) :=
        mul_le_mul_of_nonneg_left (hΦ.lipschitz _ _) hHb_nn
    _ ≤ H_bound * (L_Φ * (H_bound * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hΦ.nonneg) hHb_nn
    _ = (L_Φ * H_bound ^ 2) * ‖x - y‖ := by ring)

/-- Bounded tensor derivative verification for an affine/linear block embedding
`h k n x = hLin n x` with Frobenius norm squared at most `H_bound ^ 2`. -/
theorem hasBoundedTensorDeriv_of_const_lin {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (k : Fin (K + 1))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (hLin : Fin N → ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k)))
    (hh_eq : ∀ n x, h k n x = hLin n x) (hdh_eq : ∀ n x, dh k n x = hLin n)
    {H_bound : ℝ} (hHb_pos : 0 < H_bound)
    (hfrob : ∑ ij : Fin N × Fin (E k), ∑ m : Fin (d k),
      (hLin ij.1 (EuclideanSpace.single m 1) ij.2) ^ 2 ≤ H_bound ^ 2) :
    HasBoundedTensorDeriv (blockMap h k) (blockDeriv dh k) H_bound := by
  rw [hasBoundedTensorDeriv_iff]
  refine ⟨hHb_pos, fun x ↦ hasFDerivAt_blockMap fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [show h k n = hLin n from funext (hh_eq n), hdh_eq n x]; exact (hLin n).hasFDerivAt
  · have hsq : tensorFrobNorm (blockDeriv dh k x) ^ 2 ≤ H_bound ^ 2 := by
      rw [tensorFrobNorm_sq]; simpa [blockDeriv_apply, hdh_eq] using hfrob
    exact (sq_le_sq₀ (tensorFrobNorm_nonneg _) hHb_pos.le).mp hsq

/-- When every sample loss `φ n` is `L_φ`-smooth with gradient `grad_φ n`, the average fusion
objective `fusionObj φ` is `(L_φ / N)`-smooth with gradient `fusionGrad grad_φ`. -/
theorem hasLipschitzGrad_fusionObj {K N : ℕ} {E : Fin (K + 1) → ℕ}
    {φ : Fin N → SampleEmbed K E → ℝ} {grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E}
    {L_φ : ℝ} (hN : 1 ≤ N) (hφ : ∀ n : Fin N, TauCeti.HasLipschitzGrad L_φ (φ n) (grad_φ n)) :
    TauCeti.HasLipschitzGrad (L_φ / N) (fusionObj φ) (fusionGrad grad_φ) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  have hLnn : 0 ≤ L_φ := (hφ ⟨0, hN⟩).nonneg
  refine ⟨div_nonneg hLnn (Nat.cast_nonneg N),
    fun Z ↦ hasFDerivAt_fusionObj fun n ↦ (hφ n).hasFDerivAt (sampleRow Z n), fun Z W ↦ ?_⟩
  have hnorm_je (U : JointEmbed K N E) : ‖U‖ ^ 2 = ∑ n : Fin N, ‖sampleRow U n‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ BlockEmbed N (E k))]
    conv_rhs => arg 2; ext n; rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ EuclideanSpace ℝ (Fin (E k)))]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, sampleRow_apply_apply]
  have hL : ‖fusionGrad grad_φ Z - fusionGrad grad_φ W‖ ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ n : Fin N, ‖grad_φ n (sampleRow Z n) - grad_φ n (sampleRow W n)‖ ^ 2 := by
    rw [hnorm_je, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrow : sampleRow (fusionGrad grad_φ Z - fusionGrad grad_φ W) n =
        (N : ℝ)⁻¹ • (grad_φ n (sampleRow Z n) - grad_φ n (sampleRow W n)) := by
      ext k j; simp only [sampleRow_apply_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        fusionGrad_apply_apply]; ring
    rw [hrow, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hR : ‖Z - W‖ ^ 2 = ∑ n : Fin N, ‖sampleRow Z n - sampleRow W n‖ ^ 2 := by
    rw [hnorm_je]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrow : sampleRow (Z - W) n = sampleRow Z n - sampleRow W n := by
      ext k j; simp [sampleRow_apply_apply]
    rw [hrow]
  have hsq : ‖fusionGrad grad_φ Z - fusionGrad grad_φ W‖ ^ 2 ≤ ((L_φ / N) * ‖Z - W‖) ^ 2 := by
    rw [hL, div_eq_inv_mul, mul_pow, mul_pow, hR, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
    simpa only [← mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) ((hφ n).lipschitz (sampleRow Z n) (sampleRow W n)) 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hLnn (Nat.cast_nonneg N))
    (norm_nonneg _))).mp hsq

end VflSmoothnessBridges

end Papers.arxiv_2406_14420
