module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.OptimalTransportAsymptotics

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Consistency and Moment CLT for the Stratified Optimal-Transport Bootstrap

This module establishes unconditional almost-sure convergence and conditional stratified-bootstrap
consistency and CLT results needed for `\label{prop:bootW}` in Polina Arsenteva, Mohamed Amine
Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear regression between variables that are
never jointly observed: application in in vivo experiments"*, `arXiv:2403.00140v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.ae_tendsto_empOtMoments`,
  `Papers.arxiv_2403_00140.ae_tendsto_sSup_otEmpiricalLoss`,
  `Papers.arxiv_2403_00140.ae_tendsto_otEstimator`: unconditional `Ps`-almost-sure convergence of
  stacked empirical moments, uniform empirical loss convergence over compact `Θ`, and strong
  consistency of optimal-transport estimators `θHat n ω → joinParam β (Var[ε; P])`.
- `Papers.arxiv_2403_00140.ae_tendsto_prob_empOtMomentsStar`,
  `Papers.arxiv_2403_00140.ae_tendsto_prob_sSup_otEmpiricalLossStar`,
  `Papers.arxiv_2403_00140.ae_tendsto_prob_otEstimatorStar`: conditional stratified-bootstrap
  consistency in probability of stacked bootstrap moments, uniform empirical bootstrap loss, and
  bootstrap optimal-transport estimators `θHatStar n p` for `Ps`-almost every sample path `ω`.
- `Papers.arxiv_2403_00140.ae_tendstoInDistribution_bootstrap_empOtMoments`: almost-sure
  conditional bootstrap multivariate Gaussian CLT for the stacked moments `empOtMoments` into
  `multivariateGaussian 0 (otMomentInputCov P X Y G)`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{prop:bootW}` (`Vivo_LR_11-24.tex:332-338, 815-893`): unconditional strong consistency and
  conditional bootstrap consistency and stacked-moment bootstrap CLT prerequisites.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section BootstrapOTConsistencySection

private lemma map_bootstrapSampleLaw_pi' {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → β} (hg : Measurable g) (x : Fin (n + 1) → α) :
    (bootstrapSampleLaw (Fin (n + 1)) x).map (fun y j ↦ g (y j)) =
      bootstrapSampleLaw (Fin (n + 1)) (g ∘ x) := by
  rw [bootstrapSampleLaw_eq_pi, bootstrapSampleLaw_eq_pi,
    Measure.pi_map_pi fun _ : Fin (n + 1) ↦ hg.aemeasurable]
  congr 1; funext j
  exact congrArg ProbabilityMeasure.toMeasure
    (TauCeti.Probability.map_empiricalMeasureOfFintype hg x)

private lemma neZero_of_group_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℕ} (G : Ω → Fin K) : NeZero K :=
  ⟨fun hK ↦ by
    subst hK
    exact zero_ne_one (by
      rw [← measure_univ (μ := P), Set.univ_eq_empty_iff.mpr ⟨fun ω ↦ Fin.elim0 (G ω)⟩,
        measure_empty])⟩

private lemma minSampleSize_succ_tendsto (K : ℕ) [NeZero K] :
    Tendsto (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1))
      atTop atTop := by
  rw [show (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1)) =
      fun m ↦ m + 1 from funext fun m ↦ by rw [minSampleSize_def, Finset.inf'_const, min_self]]
  exact tendsto_add_atTop_nat 1

private lemma tendsto_sum_zero' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [zero_add] using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_otStackMeanX' {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanX z k := by
  rw [show (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanX z k) =
      fun z ↦ WithLp.toLp 2 fun r : Fin d ↦ z (Sum.inl ⟨k, Sum.inl r⟩) from
    funext fun z ↦ otStackMeanX_def z k]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inl r⟩ : OtMomentIdx d K)).continuous)

private lemma continuous_otStackMeanY' {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanY z k := by
  rw [show (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanY z k) =
      fun z ↦ z (Sum.inr ⟨k, (0 : OtYIdx)⟩) from funext fun z ↦ otStackMeanY_def z k]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (0 : OtYIdx)⟩ : OtMomentIdx d K)).continuous

private lemma continuous_otStackVarY' {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackVarY z k := by
  simp_rw [otStackVarY_apply, otStackMeanY_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (1 : OtYIdx)⟩ : OtMomentIdx d K)).continuous.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (0 : OtYIdx)⟩ : OtMomentIdx d K)).continuous.pow
      2)

private lemma continuous_otStackStdY' {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackStdY z k := by
  simp_rw [otStackStdY_def]
  exact (continuous_otStackVarY' k).sqrt

private lemma continuous_otStackCovX' {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackCovX z k := by
  refine continuous_matrix fun r c ↦ ?_
  simp_rw [otStackCovX_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ)
    (Sum.inl ⟨k, Sum.inr (r, c)⟩ : OtMomentIdx d K)).continuous.sub
    (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp (continuous_otStackMeanX' k)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (continuous_otStackMeanX' k)))

private lemma continuous_otLoss_moments' {d K : ℕ} (π : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    Continuous (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → ℝ) ×
        (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      otLoss π p.1 p.2.1 p.2.2.1 p.2.2.2 θ) := by
  simp_rw [otLoss_apply]
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
  have hμX : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ p.1 k :=
    (continuous_apply k).comp continuous_fst
  have hμY : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ p.2.1 k :=
    (continuous_apply k).comp (continuous_fst.comp continuous_snd)
  have hσY : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ p.2.2.1 k :=
    (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hΓX : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      quadFormSymm (p.2.2.2 k) (slopeVec (paramBeta θ)) := by
    have hq : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦
        quadFormSymm A (slopeVec (paramBeta θ)) := by
      simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact continuous_const.inner (Matrix.continuous_toEuclideanCLM.clm_apply continuous_const)
    exact hq.comp ((continuous_apply k).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  exact (((hμY.sub continuous_const).sub (continuous_const.inner hμX)).pow 2).add
    ((hσY.sub (hΓX.add continuous_const).sqrt).pow 2)

private lemma tendsto_sSup_otLoss_moments {d K : ℕ} (π : Fin K → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ : IsCompact Θ)
    (m₀ : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → ℝ) ×
      (Fin K → Matrix (Fin d) (Fin d) ℝ)) :
    Tendsto (fun m : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → ℝ) ×
        (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      sSup ((fun θ ↦ |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ -
        otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ|) '' Θ)) (𝓝 m₀) (𝓝 0) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · simp
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΘ.isBounded
  let B := fun m : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → ℝ) ×
      (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
    otHolderModulus π m.1 m.2.1 m.2.2.1 m.2.2.2 R
  let M : ℝ := |B m₀| + 1
  have hM : 0 < M := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := (ε / (4 * M)) ^ 2
  have hδ_pos : 0 < δ := pow_pos (by positivity) 2
  have hM_δ : M * δ ^ (1 / 2 : ℝ) = ε / 4 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    field_simp [hM.ne']
  obtain ⟨t, ht⟩ := hΘ.elim_finite_subcover (fun x : Θ ↦ Metric.ball (x : EuclideanSpace _ _) δ)
    (fun _ ↦ Metric.isOpen_ball) fun θ hθ ↦
      Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self hδ_pos⟩
  have hev_B : ∀ᶠ m in 𝓝 m₀, |B m| < M :=
    ((continuous_otHolderModulus π R).continuousAt.abs.tendsto).eventually
      (gt_mem_nhds (by linarith : |B m₀| < M))
  have hev_pts : ∀ᶠ m in 𝓝 m₀, ∀ x ∈ t,
      |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x - otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 x| < ε / 3 :=
    (Finset.eventually_all t).mpr fun x _ ↦ by
      have hcont := (continuous_otLoss_moments' π x.1).continuousAt (x := m₀)
      simpa only [Real.dist_eq] using
        hcont.tendsto.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hev_B, hev_pts] with m hmB hm_pts
  have hpt (θ : EuclideanSpace ℝ (Fin (d + 2))) (hθ : θ ∈ Θ) :
      |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ - otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ| ≤
        5 * ε / 6 := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hθ)
    obtain ⟨hx_mem, hdist⟩ := Set.mem_iUnion.mp hx
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have hrpow : ‖θ - x.1‖ ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hdist.le (by norm_num)
    have hqm : |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ -
        otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x| ≤ ε / 4 := by
      calc |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ - otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x|
          ≤ B m * ‖θ - x.1‖ ^ (1 / 2 : ℝ) :=
            abs_otLoss_sub_otLoss_le π _ _ _ _ hR hθ x.2
        _ ≤ |B m| * ‖θ - x.1‖ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ M * δ ^ (1 / 2 : ℝ) :=
            mul_le_mul hmB.le hrpow (Real.rpow_nonneg (norm_nonneg _) _) hM.le
        _ = ε / 4 := hM_δ
    have hqm₀ : |otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 x -
        otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ| ≤ ε / 4 := by
      rw [abs_sub_comm]
      calc |otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ - otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 x|
          ≤ B m₀ * ‖θ - x.1‖ ^ (1 / 2 : ℝ) :=
            abs_otLoss_sub_otLoss_le π _ _ _ _ hR hθ x.2
        _ ≤ |B m₀| * ‖θ - x.1‖ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ M * δ ^ (1 / 2 : ℝ) :=
            mul_le_mul (by linarith : |B m₀| ≤ M) hrpow (Real.rpow_nonneg (norm_nonneg _) _) hM.le
        _ = ε / 4 := hM_δ
    have hx_pt := hm_pts x hx_mem
    have htri : |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ - otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ| ≤
        |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ - otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x| +
          |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x - otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 x| +
          |otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 x - otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ| :=
      by linarith [abs_sub_le (otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ)
          (otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x) (otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ),
        abs_sub_le (otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 x)
          (otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 x) (otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ)]
    linarith
  have hsup_le : sSup ((fun θ ↦ |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ -
      otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ|) '' Θ) ≤ 5 * ε / 6 :=
    csSup_le (hΘ_ne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hpt θ hθ)
  have hsup_nn : 0 ≤ sSup ((fun θ ↦ |otLoss π m.1 m.2.1 m.2.2.1 m.2.2.2 θ -
      otLoss π m₀.1 m₀.2.1 m₀.2.2.1 m₀.2.2.2 θ|) '' Θ) :=
    Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

private lemma identDistrib_comp_sample {Ωs α E : Type*} [MeasurableSpace Ωs]
    [MeasurableSpace α] [MeasurableSpace E] {Ps : Measure Ωs} {ν : Measure α}
    {Z : ℕ → Ωs → α} (hZm : ∀ i, Measurable (Z i)) (hZlaw : ∀ i, HasLaw (Z i) ν Ps)
    {f : α → E} (hf : Measurable f) (i : ℕ) :
    IdentDistrib (fun ω ↦ f (Z i ω)) (fun ω ↦ f (Z 0 ω)) Ps Ps :=
  ⟨(hf.comp (hZm i)).aemeasurable, (hf.comp (hZm 0)).aemeasurable, by
    change Ps.map (f ∘ Z i) = Ps.map (f ∘ Z 0)
    rw [← Measure.map_map hf (hZm i), ← Measure.map_map hf (hZm 0),
      (hZlaw i).map_eq, (hZlaw 0).map_eq]⟩

private lemma memLp_comp_sample {Ω Ωs α E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    [MeasurableSpace α] [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [SecondCountableTopology E]
    {μ : Measure Ω} {Ps : Measure Ωs} {W : Ω → α} (hWm : Measurable W)
    {Z : Ωs → α} (hZm : Measurable Z) (hZlaw : HasLaw Z (μ.map W) Ps)
    {f : α → E} (hf : Measurable f) (hfW : MemLp (fun ω ↦ f (W ω)) 2 μ) :
    MemLp (fun ω ↦ f (Z ω)) 2 Ps := by
  have hmap : Ps.map (fun ω ↦ f (Z ω)) = (μ.map W).map f := by
    change Ps.map (f ∘ Z) = _; rw [← Measure.map_map hf hZm, hZlaw.map_eq]
  have hm1 : MemLp id 2 ((μ.map W).map f) := by
    rw [Measure.map_map hf hWm]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hf.comp hWm).aemeasurable).mpr hfW
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (hf.comp hZm).aemeasurable).mp (hmap.symm ▸ hm1)

private lemma integral_comp_sample_eq {Ω Ωs α E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    [MeasurableSpace α] [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {Ps : Measure Ωs} {W : Ω → α} (hWm : Measurable W)
    {Z : Ωs → α} (hZm : Measurable Z) (hZlaw : HasLaw Z (μ.map W) Ps)
    {f : α → E} (hf : Measurable f) :
    ∫ ω, f (Z ω) ∂Ps = ∫ ω', f (W ω') ∂μ := by
  rw [← integral_map hZm.aemeasurable hf.aestronglyMeasurable, hZlaw.map_eq,
    integral_map hWm.aemeasurable hf.aestronglyMeasurable]

private lemma measurable_finiteMean_comp {n : ℕ} {α E : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] {f : α → E} (hf : Measurable f) :
    Measurable fun x : Fin (n + 1) → α ↦ TauCeti.finiteMean ℝ (fun i ↦ f (x i)) := by
  rw [show (fun x : Fin (n + 1) → α ↦ TauCeti.finiteMean ℝ (fun i ↦ f (x i))) =
      fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), f (x i) from
    funext fun x ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦
    hf.comp (measurable_pi_apply i)).const_smul ((n + 1 : ℕ) : ℝ)⁻¹

/-- Unconditional `Ps`-almost-sure convergence of the stacked empirical moments
`empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)` to
`popOtMoments P X Y G`. -/
theorem ae_tendsto_empOtMoments {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) :
    ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω)) atTop (𝓝 (popOtMoments P X Y G)) := by
  have hmodel := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have haeX : ∀ᵐ ω ∂Ps, ∀ k : Fin K,
      Tendsto (fun n ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω)))
        atTop (𝓝 (∫ ω', otXFeat (X ω') ∂(P[|G ⁻¹' {k}]))) := by
    rw [ae_all_iff]; intro k
    have hprob := isProbabilityMeasure_cond_group h k
    have hint_Ps : Integrable (fun ω ↦ otXFeat (Xs k 0 ω)) Ps :=
      (memLp_comp_sample hmodel.1 (hs.1 k 0) (hs.2.2.2.2.2.2.2.1 k 0) measurable_otXFeat
        (memLp_otXFeat_cond h hX4 k)).integrable one_le_two
    have hint_eq := integral_comp_sample_eq hmodel.1 (hs.1 k 0) (hs.2.2.2.2.2.2.2.1 k 0)
      measurable_otXFeat
    filter_upwards [ae_tendsto_finiteMean hint_Ps
      (fun i j hij ↦ ((hs.2.2.2.2.2.1 k).indepFun hij).comp measurable_otXFeat measurable_otXFeat)
      (identDistrib_comp_sample (hs.1 k) (hs.2.2.2.2.2.2.2.1 k) measurable_otXFeat)] with ω hω
    exact hint_eq ▸ hω
  have haeY : ∀ᵐ ω ∂Ps, ∀ k : Fin K,
      Tendsto (fun n ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω)))
        atTop (𝓝 (∫ ω', otYFeat (Y ω') ∂(P[|G ⁻¹' {k}]))) := by
    rw [ae_all_iff]; intro k
    have hprob := isProbabilityMeasure_cond_group h k
    have hint_Ps : Integrable (fun ω ↦ otYFeat (Ys k 0 ω)) Ps :=
      (memLp_comp_sample hmodel.2.1 (hs.2.1 k 0) (hs.2.2.2.2.2.2.2.2 k 0) measurable_otYFeat
        (memLp_otYFeat_cond h hY4 k)).integrable one_le_two
    have hint_eq := integral_comp_sample_eq hmodel.2.1 (hs.2.1 k 0) (hs.2.2.2.2.2.2.2.2 k 0)
      measurable_otYFeat
    filter_upwards [ae_tendsto_finiteMean hint_Ps
      (fun i j hij ↦
        ((hs.2.2.2.2.2.2.1 k).indepFun hij).comp measurable_otYFeat measurable_otYFeat)
      (identDistrib_comp_sample (hs.2.1 k) (hs.2.2.2.2.2.2.2.2 k) measurable_otYFeat)] with ω hω
    exact hint_eq ▸ hω
  filter_upwards [haeX, haeY] with ω hωX hωY
  simp_rw [empOtMoments_def, popOtMoments_def, prefixX_apply, prefixY_apply]
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun s ↦ ?_)
  rcases s with ⟨k, a⟩ | ⟨k, j⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousAt.tendsto.comp (hωX k)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp (hωY k)

/-- Unconditional `Ps`-almost-sure uniform convergence of `otEmpiricalLoss` to `otLoss` over any
compact parameter set `Θ`. -/
theorem ae_tendsto_sSup_otEmpiricalLoss {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) (π : Fin K → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ : IsCompact Θ) :
    ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ sSup ((fun θ ↦ |otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) θ -
      otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G) θ|) '' Θ))
      atTop (𝓝 0) := by
  have : NeZero K := neZero_of_group_prob P G
  have hmin := minSampleSize_succ_tendsto K
  have hX_int : Integrable X P := hX.integrable one_le_two
  filter_upwards [ae_tendsto_sampleGroupMeanX h hX_int hsamp hmin,
    ae_tendsto_sampleGroupMeanY h hX_int hsamp hmin,
    ae_tendsto_sampleGroupStdY h hX hsamp hmin,
    ae_tendsto_sampleGroupCovX h hX hsamp hmin] with ω hμX hμY hσY hΓX
  have hprod : Tendsto (fun n ↦ (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω),
      sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω),
      sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω),
      sampleGroupCovX (prefixX Xs (fun _ ↦ n + 1) ω))) atTop
      (𝓝 (condMeanX P X G, condMeanY P Y G, condStdY P Y G, condCovX P X G)) := by
    rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact hμX.prodMk (hμY.prodMk (hσY.prodMk hΓX))
  simpa only [Function.comp_def, otEmpiricalLoss_apply] using
    (tendsto_sSup_otLoss_moments π hΘ _).comp hprod

/-- Unconditional `Ps`-almost-sure convergence of any sequence of optimal-transport estimators
`θHat n ω` to `joinParam β (Var[ε; P])`. -/
theorem ae_tendsto_otEstimator {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_mem : joinParam β (Var[ε; P]) ∈ Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) :
    ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 (joinParam β (Var[ε; P]))) := by
  let θ₀ := joinParam β (Var[ε; P])
  let Q₀ := otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G)
  have hQ₀_cont : ContinuousOn Q₀ Θ := (continuous_otLoss π _ _ _ _).continuousOn
  have huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ := fun θ hθ hne ↦ by
    have h0 : Q₀ θ₀ = 0 := ot_ident_zero h hX π
    have hnn : 0 ≤ Q₀ θ := otLoss_nonneg (fun k ↦ (hπ k).le) _ _ _ _ θ
    have hne0 : Q₀ θ ≠ 0 := fun hz ↦ hne ((otLoss_eq_zero_iff h hX hRank hπ (hΘ_sub hθ)).mp hz)
    exact h0.symm ▸ lt_of_le_of_ne hnn hne0.symm
  filter_upwards [ae_all_iff.mpr hEst,
    ae_tendsto_sSup_otEmpiricalLoss h hX hsamp π hΘ_compact] with ω hω_est hω_sup
  rw [Metric.tendsto_nhds]; intro δ hδ
  let K_set : Set (EuclideanSpace ℝ (Fin (d + 2))) := Θ \ Metric.ball θ₀ δ
  have hK_comp : IsCompact K_set := hΘ_compact.diff Metric.isOpen_ball
  rcases K_set.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine Eventually.of_forall fun n ↦ ?_
    have hmem : θHat n ω ∈ Metric.ball θ₀ δ := by
      by_contra hnot
      have hbad : θHat n ω ∈ K_set := ⟨(isOtEstimator_iff.mp (hω_est n)).1, hnot⟩
      rw [hK_empty] at hbad; exact hbad
    simpa [dist_eq_norm] using hmem
  · obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := hK_comp.exists_isMinOn hK_ne (hQ₀_cont.mono Set.sdiff_subset)
    have hθ₁_ne : θ₁ ≠ θ₀ := fun heq ↦
      hθ₁_mem.2 (heq ▸ Metric.mem_ball_self hδ)
    have hgap : 0 < (Q₀ θ₁ - Q₀ θ₀) / 2 :=
      half_pos (sub_pos.mpr (huniq θ₁ hθ₁_mem.1 hθ₁_ne))
    have hsup_bdd (n : ℕ) : BddAbove ((fun θ ↦ |otEmpiricalLoss π
        (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) θ - Q₀ θ|) '' Θ) :=
      (hΘ_compact.image_of_continuousOn
        (((continuous_otEmpiricalLoss π _ _).continuousOn.sub hQ₀_cont).abs)).bddAbove
    filter_upwards [hω_sup.eventually (gt_mem_nhds hgap)] with n hn_sup
    have hω_n := isOtEstimator_iff.mp (hω_est n)
    have hsup_nn : 0 ≤ sSup ((fun θ ↦ |otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) θ - Q₀ θ|) '' Θ) :=
      Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact abs_nonneg _)
    have hn_sup' : sSup ((fun θ ↦ |otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) θ - Q₀ θ|) '' Θ) < (Q₀ θ₁ - Q₀ θ₀) / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn] using hn_sup
    have h0_le : |otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) θ₀ - Q₀ θ₀| < (Q₀ θ₁ - Q₀ θ₀) / 2 :=
      (le_csSup (hsup_bdd n) ⟨θ₀, hΘ_mem, rfl⟩).trans_lt hn_sup'
    have hhat_le : |otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω) - Q₀ (θHat n ω)| < (Q₀ θ₁ - Q₀ θ₀) / 2 :=
      (le_csSup (hsup_bdd n) ⟨θHat n ω, hω_n.1, rfl⟩).trans_lt hn_sup'
    have hQ_lt : Q₀ (θHat n ω) < Q₀ θ₁ := by
      have h1 := (abs_lt.mp h0_le).2
      have h2 := (abs_lt.mp hhat_le).1
      have hmin := hω_n.2 θ₀ hΘ_mem
      linarith
    have hmem_ball : θHat n ω ∈ Metric.ball θ₀ δ := by
      by_contra hnot
      exact not_le_of_gt hQ_lt (hθ₁_min ⟨hω_n.1, hnot⟩)
    simpa [dist_eq_norm] using hmem_ball

/-- Conditional bootstrap consistency in probability for the stacked empirical moments
`empOtMoments p.1 p.2` under `stratifiedBootstrapSampleLaw`. -/
theorem ae_tendsto_prob_empOtMomentsStar
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) :
    ∀ᵐ ω ∂Ps, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω)).real
        {p | δ ≤ ‖empOtMoments p.1 p.2 - popOtMoments P X Y G‖}) atTop (𝓝 0) := by
  have : NeZero K := neZero_of_group_prob P G
  have hmodel := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have haeX : ∀ᵐ ω ∂Ps, ∀ k : Fin K, ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Xs k i.1 ω)).real
        {x | c ≤ ‖TauCeti.finiteMean ℝ (fun i ↦ otXFeat (x i)) -
          ∫ ω', otXFeat (X ω') ∂(P[|G ⁻¹' {k}])‖}) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro k
    have hprob := isProbabilityMeasure_cond_group h k
    have hint_Ps : Integrable (fun ω ↦ otXFeat (Xs k 0 ω)) Ps :=
      (memLp_comp_sample hmodel.1 (hs.1 k 0) (hs.2.2.2.2.2.2.2.1 k 0) measurable_otXFeat
        (memLp_otXFeat_cond h hX4 k)).integrable one_le_two
    have hint_eq := integral_comp_sample_eq hmodel.1 (hs.1 k 0) (hs.2.2.2.2.2.2.2.1 k 0)
      measurable_otXFeat
    filter_upwards [ae_tendsto_bootstrapSampleLaw_finiteMean hint_Ps
      (fun i j hij ↦ ((hs.2.2.2.2.2.1 k).indepFun hij).comp measurable_otXFeat measurable_otXFeat)
      (identDistrib_comp_sample (hs.1 k) (hs.2.2.2.2.2.2.2.1 k) measurable_otXFeat)]
      with ω hω c hc
    rw [← hint_eq]
    refine (hω c hc).congr fun n ↦ ?_
    let x_n : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ Xs k i.1 ω
    have hpi := map_bootstrapSampleLaw_pi' measurable_otXFeat x_n
    have hcont_emp : Continuous (TauCeti.finiteMean ℝ :
        (Fin (n + 1) → EuclideanSpace ℝ (OtXIdx d)) → EuclideanSpace ℝ (OtXIdx d)) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ (OtXIdx d)) → _) =
          fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
        funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
      fun_prop
    have hm_set : MeasurableSet {y : Fin (n + 1) → EuclideanSpace ℝ (OtXIdx d) |
        c ≤ ‖TauCeti.finiteMean ℝ y - ∫ ω', (otXFeat ∘ Xs k 0) ω' ∂Ps‖} :=
      (isClosed_le continuous_const (hcont_emp.sub continuous_const).norm).measurableSet
    have hpi_m : Measurable (fun (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) j ↦ otXFeat (x j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_otXFeat.comp (measurable_pi_apply j)
    have hcomp : (fun i : Fin (n + 1) ↦ (otXFeat ∘ Xs k i.1) ω) = otXFeat ∘ x_n := rfl
    simp only [Measure.real]; congr 1
    rw [hcomp, ← hpi, Measure.map_apply hpi_m hm_set]; rfl
  have haeY : ∀ᵐ ω ∂Ps, ∀ k : Fin K, ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω)).real
        {y | c ≤ ‖TauCeti.finiteMean ℝ (fun i ↦ otYFeat (y i)) -
          ∫ ω', otYFeat (Y ω') ∂(P[|G ⁻¹' {k}])‖}) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro k
    have hprob := isProbabilityMeasure_cond_group h k
    have hint_Ps : Integrable (fun ω ↦ otYFeat (Ys k 0 ω)) Ps :=
      (memLp_comp_sample hmodel.2.1 (hs.2.1 k 0) (hs.2.2.2.2.2.2.2.2 k 0) measurable_otYFeat
        (memLp_otYFeat_cond h hY4 k)).integrable one_le_two
    have hint_eq := integral_comp_sample_eq hmodel.2.1 (hs.2.1 k 0) (hs.2.2.2.2.2.2.2.2 k 0)
      measurable_otYFeat
    filter_upwards [ae_tendsto_bootstrapSampleLaw_finiteMean hint_Ps
      (fun i j hij ↦
        ((hs.2.2.2.2.2.2.1 k).indepFun hij).comp measurable_otYFeat measurable_otYFeat)
      (identDistrib_comp_sample (hs.2.1 k) (hs.2.2.2.2.2.2.2.2 k) measurable_otYFeat)]
      with ω hω c hc
    rw [← hint_eq]
    refine (hω c hc).congr fun n ↦ ?_
    let y_n : Fin (n + 1) → ℝ := fun i ↦ Ys k i.1 ω
    have hpi := map_bootstrapSampleLaw_pi' measurable_otYFeat y_n
    have hcont_emp : Continuous (TauCeti.finiteMean ℝ :
        (Fin (n + 1) → EuclideanSpace ℝ OtYIdx) → EuclideanSpace ℝ OtYIdx) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ OtYIdx) → _) =
          fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
        funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
      fun_prop
    have hm_set : MeasurableSet {y : Fin (n + 1) → EuclideanSpace ℝ OtYIdx |
        c ≤ ‖TauCeti.finiteMean ℝ y - ∫ ω', (otYFeat ∘ Ys k 0) ω' ∂Ps‖} :=
      (isClosed_le continuous_const (hcont_emp.sub continuous_const).norm).measurableSet
    have hpi_m : Measurable (fun (y : Fin (n + 1) → ℝ) j ↦ otYFeat (y j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_otYFeat.comp (measurable_pi_apply j)
    have hcomp : (fun i : Fin (n + 1) ↦ (otYFeat ∘ Ys k i.1) ω) = otYFeat ∘ y_n := rfl
    simp only [Measure.real]; congr 1
    rw [hcomp, ← hpi, Measure.map_apply hpi_m hm_set]; rfl
  filter_upwards [haeX, haeY] with ω hωX hωY δ hδ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_one : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  let c : ℝ := δ / (2 * (K : ℝ))
  have hc_pos : 0 < c := by positivity
  let EX (n : ℕ) (k : Fin K) : Set (((k' : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k' : Fin K) → Fin (n + 1) → ℝ)) :=
    {p | c ≤ ‖TauCeti.finiteMean ℝ (fun i ↦ otXFeat (p.1 k i)) -
      ∫ ω', otXFeat (X ω') ∂(P[|G ⁻¹' {k}])‖}
  let EY (n : ℕ) (k : Fin K) : Set (((k' : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k' : Fin K) → Fin (n + 1) → ℝ)) :=
    {p | c ≤ ‖TauCeti.finiteMean ℝ (fun i ↦ otYFeat (p.2 k i)) -
      ∫ ω', otYFeat (Y ω') ∂(P[|G ⁻¹' {k}])‖}
  have hsub (n : ℕ) :
      {p : ((k' : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
          ((k' : Fin K) → Fin (n + 1) → ℝ) |
        δ ≤ ‖empOtMoments p.1 p.2 - popOtMoments P X Y G‖} ⊆
      (⋃ k : Fin K, EX n k) ∪ (⋃ k : Fin K, EY n k) := fun p hp ↦ by
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, EX, EY] at hp ⊢
    by_contra! hlt
    have hnorm_sq : ‖empOtMoments p.1 p.2 - popOtMoments P X Y G‖ ^ 2 < δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
      have hX_sq (k : Fin K) :
          ∑ s : OtXIdx d, ‖(empOtMoments p.1 p.2 - popOtMoments P X Y G)
            (Sum.inl ⟨k, s⟩)‖ ^ 2 < c ^ 2 := by
        have heq : ∑ s : OtXIdx d, ‖(empOtMoments p.1 p.2 - popOtMoments P X Y G)
            (Sum.inl ⟨k, s⟩)‖ ^ 2 =
            ‖TauCeti.finiteMean ℝ (fun i ↦ otXFeat (p.1 k i)) -
              ∫ ω', otXFeat (X ω') ∂(P[|G ⁻¹' {k}])‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [empOtMoments_def, popOtMoments_def]
        rw [heq]
        exact pow_lt_pow_left₀ (hlt.1 k) (norm_nonneg _) two_ne_zero
      have hY_sq (k : Fin K) :
          ∑ j : OtYIdx, ‖(empOtMoments p.1 p.2 - popOtMoments P X Y G)
            (Sum.inr ⟨k, j⟩)‖ ^ 2 < c ^ 2 := by
        have heq : ∑ j : OtYIdx, ‖(empOtMoments p.1 p.2 - popOtMoments P X Y G)
            (Sum.inr ⟨k, j⟩)‖ ^ 2 =
            ‖TauCeti.finiteMean ℝ (fun i ↦ otYFeat (p.2 k i)) -
              ∫ ω', otYFeat (Y ω') ∂(P[|G ⁻¹' {k}])‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [empOtMoments_def, popOtMoments_def]
        rw [heq]
        exact pow_lt_pow_left₀ (hlt.2 k) (norm_nonneg _) two_ne_zero
      have hsum_X : ∑ k : Fin K, ∑ s : OtXIdx d,
          ‖(empOtMoments p.1 p.2 - popOtMoments P X Y G) (Sum.inl ⟨k, s⟩)‖ ^ 2 <
          (K : ℝ) * c ^ 2 := by
        calc ∑ k : Fin K, ∑ s : OtXIdx d, _
            < ∑ _k : Fin K, c ^ 2 := Finset.sum_lt_sum (fun k _ ↦ (hX_sq k).le)
              ⟨0, Finset.mem_univ _, hX_sq 0⟩
          _ = (K : ℝ) * c ^ 2 := by simp
      have hsum_Y : ∑ k : Fin K, ∑ j : OtYIdx,
          ‖(empOtMoments p.1 p.2 - popOtMoments P X Y G) (Sum.inr ⟨k, j⟩)‖ ^ 2 <
          (K : ℝ) * c ^ 2 := by
        calc ∑ k : Fin K, ∑ j : OtYIdx, _
            < ∑ _k : Fin K, c ^ 2 := Finset.sum_lt_sum (fun k _ ↦ (hY_sq k).le)
              ⟨0, Finset.mem_univ _, hY_sq 0⟩
          _ = (K : ℝ) * c ^ 2 := by simp
      have hc_le : 2 * (K : ℝ) * c ^ 2 ≤ δ ^ 2 := by
        dsimp only [c]
        have heq : 2 * (K : ℝ) * (δ / (2 * (K : ℝ))) ^ 2 = δ ^ 2 / (2 * (K : ℝ)) := by
          field_simp [hK_pos.ne']
        rw [heq]
        exact div_le_self (sq_nonneg δ) (by linarith)
      linarith
    exact not_le_of_gt hnorm_sq (pow_le_pow_left₀ hδ.le hp 2)
  have hEX_lim (k : Fin K) :
      Tendsto (fun n ↦ (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).real (EX n k)) atTop (𝓝 0) := by
    refine (hωX k c hc_pos).congr fun n ↦ ?_
    let x_n := prefixX Xs (fun _ ↦ n + 1) ω
    let y_n := prefixY Ys (fun _ ↦ n + 1) ω
    let S : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
      {x | c ≤ ‖TauCeti.finiteMean ℝ (fun i ↦ otXFeat (x i)) -
        ∫ ω', otXFeat (X ω') ∂(P[|G ⁻¹' {k}])‖}
    have hm_emp := measurable_finiteMean_comp (n := n) (measurable_otXFeat (d := d))
    have hm_set : MeasurableSet S := measurableSet_le measurable_const (hm_emp.sub_const _).norm
    have hEX_eq : EX n k = (Function.eval k ⁻¹' S) ×ˢ Set.univ := by ext p; simp [EX, S]
    rw [stratifiedBootstrapSampleLaw_def, hEX_eq, Measure.real, Measure.real, Measure.prod_prod,
      measure_univ, mul_one, ← Measure.map_apply (measurable_pi_apply k) hm_set,
      (MeasureTheory.measurePreserving_eval _ k).map_eq]
    rw [show prefixX Xs (fun _ ↦ n + 1) ω k = fun i ↦ Xs k i.1 ω from
      funext fun i ↦ prefixX_apply _ _ _ _ _]
  have hEY_lim (k : Fin K) :
      Tendsto (fun n ↦ (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).real (EY n k)) atTop (𝓝 0) := by
    refine (hωY k c hc_pos).congr fun n ↦ ?_
    let x_n := prefixX Xs (fun _ ↦ n + 1) ω
    let y_n := prefixY Ys (fun _ ↦ n + 1) ω
    let S : Set (Fin (n + 1) → ℝ) :=
      {y | c ≤ ‖TauCeti.finiteMean ℝ (fun i ↦ otYFeat (y i)) -
        ∫ ω', otYFeat (Y ω') ∂(P[|G ⁻¹' {k}])‖}
    have hm_emp := measurable_finiteMean_comp (n := n) measurable_otYFeat
    have hm_set : MeasurableSet S := measurableSet_le measurable_const (hm_emp.sub_const _).norm
    have hEY_eq : EY n k = Set.univ ×ˢ (Function.eval k ⁻¹' S) := by ext p; simp [EY, S]
    rw [stratifiedBootstrapSampleLaw_def, hEY_eq, Measure.real, Measure.real, Measure.prod_prod,
      measure_univ, one_mul, ← Measure.map_apply (measurable_pi_apply k) hm_set,
      (MeasureTheory.measurePreserving_eval _ k).map_eq]
    rw [show prefixY Ys (fun _ ↦ n + 1) ω k = fun i ↦ Ys k i.1 ω from
      funext fun i ↦ prefixY_apply _ _ _ _ _]
  have hsum : Tendsto (fun n ↦ (∑ k : Fin K, (stratifiedBootstrapSampleLaw
        (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)).real (EX n k)) +
      (∑ k : Fin K, (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).real (EY n k))) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_sum_zero' Finset.univ fun k _ ↦ hEX_lim k).add
        (tendsto_sum_zero' Finset.univ fun k _ ↦ hEY_lim k)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  exact (measureReal_mono (hsub n)).trans <|
    (measureReal_union_le _ _).trans <|
      add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)

/-- Conditional bootstrap uniform convergence in probability of `otEmpiricalLoss π p.1 p.2` to the
population objective `otLoss` over any compact parameter set `Θ`. -/
theorem ae_tendsto_prob_sSup_otEmpiricalLossStar
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) (π : Fin K → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ : IsCompact Θ) :
    ∀ᵐ ω ∂Ps, ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω)).real
        {p | η ≤ sSup ((fun θ ↦ |otEmpiricalLoss π p.1 p.2 θ -
          otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G) θ|) ''
          Θ)}) atTop (𝓝 0) := by
  let momentsOf (z : EuclideanSpace ℝ (OtMomentIdx d K)) :=
    (otStackMeanX z, otStackMeanY z, otStackStdY z, otStackCovX z)
  have hcont_m : Continuous momentsOf :=
    (continuous_pi fun k ↦ continuous_otStackMeanX' k).prodMk
      ((continuous_pi fun k ↦ continuous_otStackMeanY' k).prodMk
        ((continuous_pi fun k ↦ continuous_otStackStdY' k).prodMk
          (continuous_pi fun k ↦ continuous_otStackCovX' k)))
  have hm_pop : momentsOf (popOtMoments P X Y G) =
      (condMeanX P X G, condMeanY P Y G, condStdY P Y G, condCovX P X G) := by
    refine Prod.ext (funext (otStackMeanX_popOtMoments h hX4)) ?_
    refine Prod.ext (funext (otStackMeanY_popOtMoments h hY4)) ?_
    exact Prod.ext (funext (otStackStdY_popOtMoments h hY4))
      (funext (otStackCovX_popOtMoments h hX4))
  have htend_z : Tendsto (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      sSup ((fun θ ↦ |otLoss π (otStackMeanX z) (otStackMeanY z) (otStackStdY z)
          (otStackCovX z) θ -
        otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G) θ|) ''
        Θ)) (𝓝 (popOtMoments P X Y G)) (𝓝 0) := by
    have hcomp := (tendsto_sSup_otLoss_moments π hΘ (momentsOf (popOtMoments P X Y G))).comp
      hcont_m.continuousAt.tendsto
    simpa only [Function.comp_def, hm_pop] using hcomp
  filter_upwards [ae_tendsto_prob_empOtMomentsStar h hX4 hY4 hsamp] with ω hω η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend_z η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) (hω δ hδ_pos)
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hlt
  have hsup_lt := hδ (by simpa only [dist_eq_norm] using hlt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg (by
    rintro _ ⟨θ, _, rfl⟩; exact abs_nonneg _))] at hsup_lt
  have hm_emp : otStackMeanX (empOtMoments p.1 p.2) = sampleGroupMeanX p.1 ∧
      otStackMeanY (empOtMoments p.1 p.2) = sampleGroupMeanY p.2 ∧
      otStackStdY (empOtMoments p.1 p.2) = sampleGroupStdY p.2 ∧
      otStackCovX (empOtMoments p.1 p.2) = sampleGroupCovX p.1 :=
    ⟨funext (otStackMeanX_empOtMoments p.1 p.2), funext (otStackMeanY_empOtMoments p.1 p.2),
      funext (otStackStdY_empOtMoments p.1 p.2), funext (otStackCovX_empOtMoments p.1 p.2)⟩
  simp only [otEmpiricalLoss_apply, ← hm_emp.1, ← hm_emp.2.1, ← hm_emp.2.2.1, ← hm_emp.2.2.2]
    at hp
  linarith

/-- Conditional bootstrap consistency in probability for any `Ps`-a.s. / `PStar`-a.s.
optimal-transport estimator pair `θHatStar n p → joinParam β (Var[ε; P])`. -/
theorem ae_tendsto_prob_otEstimatorStar
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_mem : joinParam β (Var[ε; P]) ∈ Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p)) :
    ∀ᵐ ω ∂Ps, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω)).real
        {p | δ ≤ ‖θHatStar n p - joinParam β (Var[ε; P])‖}) atTop (𝓝 0) := by
  classical
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  let θ₀ := joinParam β (Var[ε; P])
  let Q₀ := otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G)
  have huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ := fun θ hθ hne ↦ by
    have h0 : Q₀ θ₀ = 0 := ot_ident_zero h hX2 π
    have hnn : 0 ≤ Q₀ θ := otLoss_nonneg (fun k ↦ (hπ k).le) _ _ _ _ θ
    have hne0 : Q₀ θ ≠ 0 := fun hz ↦ hne ((otLoss_eq_zero_iff h hX2 hRank hπ (hΘ_sub hθ)).mp hz)
    exact h0.symm ▸ lt_of_le_of_ne hnn hne0.symm
  let θStarMod (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) : EuclideanSpace ℝ (Fin (d + 2)) :=
    if IsOtEstimator Θ π p.1 p.2 (θHatStar n p) then θHatStar n p
    else Classical.choose (exists_isOtEstimator hΘ_compact ⟨θ₀, hΘ_mem⟩ π p.1 p.2)
  have hmod_est (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) : IsOtEstimator Θ π p.1 p.2 (θStarMod n p) := by
    dsimp only [θStarMod]
    split_ifs with hp
    · exact hp
    · exact Classical.choose_spec (exists_isOtEstimator hΘ_compact ⟨θ₀, hΘ_mem⟩ π p.1 p.2)
  filter_upwards [ae_all_iff.mpr hEstStar,
    ae_tendsto_prob_sSup_otEmpiricalLossStar h hX4 hY4 hsamp π hΘ_compact] with ω hω_estS hω_sup
  intro δ hδ
  have hnm := the_newey_macfadden_2_min
    (Q := fun (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) ↦ otEmpiricalLoss π p.1 p.2)
    hΘ_compact hΘ_mem (continuous_otLoss π _ _ _ _).continuousOn
    huniq (Eventually.of_forall fun n p ↦ (continuous_otEmpiricalLoss π p.1 p.2).continuousOn)
    hω_sup (Eventually.of_forall fun n p ↦ isOtEstimator_iff.mp (hmod_est n p)) hδ
  refine hnm.congr fun n ↦ ?_
  let P_b := stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
    (prefixY Ys (fun _ ↦ n + 1) ω)
  have hae_eq : θStarMod n =ᵐ[P_b] θHatStar n := by
    filter_upwards [hω_estS n] with p hp
    dsimp only [θStarMod]
    split_ifs; rfl
  have h1 : P_b {p | δ ≤ ‖θStarMod n p - θ₀‖} ≤ P_b {p | δ ≤ ‖θHatStar n p - θ₀‖} := by
    have hsub : {p | δ ≤ ‖θStarMod n p - θ₀‖} ⊆
        {p | δ ≤ ‖θHatStar n p - θ₀‖} ∪ {p | θStarMod n p ≠ θHatStar n p} := fun p hp ↦ by
      by_cases heq : θStarMod n p = θHatStar n p
      · left; simp only [Set.mem_ofPred_eq] at hp ⊢; rwa [← heq]
      · right; exact heq
    calc P_b {p | δ ≤ ‖θStarMod n p - θ₀‖}
        ≤ P_b ({p | δ ≤ ‖θHatStar n p - θ₀‖} ∪ {p | θStarMod n p ≠ θHatStar n p}) :=
          measure_mono hsub
      _ ≤ P_b {p | δ ≤ ‖θHatStar n p - θ₀‖} + P_b {p | θStarMod n p ≠ θHatStar n p} :=
          measure_union_le _ _
      _ = P_b {p | δ ≤ ‖θHatStar n p - θ₀‖} := by rw [ae_iff.mp hae_eq, add_zero]
  have h2 : P_b {p | δ ≤ ‖θHatStar n p - θ₀‖} ≤ P_b {p | δ ≤ ‖θStarMod n p - θ₀‖} := by
    have hsub : {p | δ ≤ ‖θHatStar n p - θ₀‖} ⊆
        {p | δ ≤ ‖θStarMod n p - θ₀‖} ∪ {p | θStarMod n p ≠ θHatStar n p} := fun p hp ↦ by
      by_cases heq : θStarMod n p = θHatStar n p
      · left; simp only [Set.mem_ofPred_eq] at hp ⊢; rwa [heq]
      · right; exact heq
    calc P_b {p | δ ≤ ‖θHatStar n p - θ₀‖}
        ≤ P_b ({p | δ ≤ ‖θStarMod n p - θ₀‖} ∪ {p | θStarMod n p ≠ θHatStar n p}) :=
          measure_mono hsub
      _ ≤ P_b {p | δ ≤ ‖θStarMod n p - θ₀‖} + P_b {p | θStarMod n p ≠ θHatStar n p} :=
          measure_union_le _ _
      _ = P_b {p | δ ≤ ‖θStarMod n p - θ₀‖} := by rw [ae_iff.mp hae_eq, add_zero]
  simp only [Measure.real]
  exact congrArg ENNReal.toReal (le_antisymm h1 h2)

/-- Conditional multivariate bootstrap CLT for the stacked moments `empOtMoments`: for
`Ps`-almost every sample path `ω`, `√(n + 1) • (empOtMoments p.1 p.2 - empOtMoments x_n y_n)`
under `stratifiedBootstrapSampleLaw` converges in distribution to
`multivariateGaussian 0 (otMomentInputCov P X Y G)`. -/
theorem ae_tendstoInDistribution_bootstrap_empOtMoments
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {Z : Ω' → EuclideanSpace ℝ (OtMomentIdx d K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (otMomentInputCov P X Y G)) P') :
    ∀ᵐ ω ∂Ps, TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        (empOtMoments p.1 p.2 -
          empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)))
      atTop Z
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω))
      P' := by
  have hmodel := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let covX (k : Fin K) : Matrix (OtXIdx d) (OtXIdx d) ℝ :=
    TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otXFeat (X ω))
  let covY (k : Fin K) : Matrix OtYIdx OtYIdx ℝ :=
    TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otYFeat (Y ω))
  have hcovX_psd (k : Fin K) : (covX k).PosSemidef := by
    have := isProbabilityMeasure_cond_group h k
    exact posSemidef_covMatrix_map (memLp_otXFeat_cond h hX4 k)
  have hcovY_psd (k : Fin K) : (covY k).PosSemidef := by
    have := isProbabilityMeasure_cond_group h k
    exact posSemidef_covMatrix_map (memLp_otYFeat_cond h hY4 k)
  have hLpX (k : Fin K) : MemLp (fun ω ↦ otXFeat (Xs k 0 ω)) 2 Ps := by
    have := isProbabilityMeasure_cond_group h k
    exact memLp_comp_sample hmodel.1 (hs.1 k 0) (hs.2.2.2.2.2.2.2.1 k 0) measurable_otXFeat
      (memLp_otXFeat_cond h hX4 k)
  have hLpY (k : Fin K) : MemLp (fun ω ↦ otYFeat (Ys k 0 ω)) 2 Ps := by
    have := isProbabilityMeasure_cond_group h k
    exact memLp_comp_sample hmodel.2.1 (hs.2.1 k 0) (hs.2.2.2.2.2.2.2.2 k 0) measurable_otYFeat
      (memLp_otYFeat_cond h hY4 k)
  have hcovX_eq (k : Fin K) :
      TauCeti.covMatrix (Ps.map fun ω ↦ otXFeat (Xs k 0 ω)) = covX k := by
    dsimp only [covX]
    change TauCeti.covMatrix (Ps.map (otXFeat ∘ Xs k 0)) =
      TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map (otXFeat ∘ X))
    rw [← Measure.map_map measurable_otXFeat (hs.1 k 0),
      ← Measure.map_map measurable_otXFeat hmodel.1, (hs.2.2.2.2.2.2.2.1 k 0).map_eq]
  have hcovY_eq (k : Fin K) :
      TauCeti.covMatrix (Ps.map fun ω ↦ otYFeat (Ys k 0 ω)) = covY k := by
    dsimp only [covY]
    change TauCeti.covMatrix (Ps.map (otYFeat ∘ Ys k 0)) =
      TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map (otYFeat ∘ Y))
    rw [← Measure.map_map measurable_otYFeat (hs.2.1 k 0),
      ← Measure.map_map measurable_otYFeat hmodel.2.1, (hs.2.2.2.2.2.2.2.2 k 0).map_eq]
  have haeX : ∀ᵐ ω ∂Ps, ∀ k : Fin K, TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦ √((n : ℝ) + 1) •
        (TauCeti.finiteMean ℝ (fun i ↦ otXFeat (x i)) -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω))))
      atTop (id : EuclideanSpace ℝ (OtXIdx d) → _)
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Xs k i.1 ω))
      (multivariateGaussian 0 (covX k)) := by
    rw [ae_all_iff]; intro k
    have hbm := ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian
      (P' := multivariateGaussian 0 (covX k)) (Z := id)
      ((hs.2.2.2.2.2.1 k).comp (fun _ ↦ otXFeat) (fun _ ↦ measurable_otXFeat))
      (identDistrib_comp_sample (hs.1 k) (hs.2.2.2.2.2.2.2.1 k) measurable_otXFeat)
      (hLpX k) (hcovX_eq k ▸ HasLaw.id (μ := multivariateGaussian 0 (covX k)))
    filter_upwards [hbm] with ω hω
    let x_n (n : ℕ) : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ Xs k i.1 ω
    have haemeas_n (n : ℕ) : AEMeasurable (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦
        √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ (fun i ↦ otXFeat (x i)) -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω))))
        (bootstrapSampleLaw (Fin (n + 1)) (x_n n)) := by
      exact (((measurable_finiteMean_comp measurable_otXFeat).sub_const _).const_smul
        (√((n : ℝ) + 1))).aemeasurable
    have hmap_law (n : ℕ) :
        (bootstrapSampleLaw (Fin (n + 1)) (x_n n)).map
          (fun x ↦ √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ (fun i ↦ otXFeat (x i)) -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω)))) =
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω))).map
          (fun y ↦ √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω)))) := by
      have hpi := map_bootstrapSampleLaw_pi' measurable_otXFeat (x_n n)
      have hcont_emp : Continuous (TauCeti.finiteMean ℝ :
          (Fin (n + 1) → EuclideanSpace ℝ (OtXIdx d)) → EuclideanSpace ℝ (OtXIdx d)) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ (OtXIdx d)) → _) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
          funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
        fun_prop
      have hm1 : Measurable (fun y : Fin (n + 1) → EuclideanSpace ℝ (OtXIdx d) ↦
          √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (otXFeat ∘ x_n n))) :=
        ((hcont_emp.sub continuous_const).const_smul (√((n : ℝ) + 1))).measurable
      have hpi_m : Measurable
          (fun (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) j ↦ otXFeat (x j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_otXFeat.comp (measurable_pi_apply j)
      rw [show (fun i : Fin (n + 1) ↦ otXFeat (Xs k i.1 ω)) = otXFeat ∘ x_n n from rfl,
        ← hpi, Measure.map_map hm1 hpi_m]
      rfl
    refine ⟨haemeas_n, aemeasurable_id, ?_⟩
    exact hω.tendsto.congr fun n ↦ Subtype.ext (hmap_law n).symm
  have haeY : ∀ᵐ ω ∂Ps, ∀ k : Fin K, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦ √((n : ℝ) + 1) •
        (TauCeti.finiteMean ℝ (fun i ↦ otYFeat (y i)) -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω))))
      atTop (id : EuclideanSpace ℝ OtYIdx → _)
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω))
      (multivariateGaussian 0 (covY k)) := by
    rw [ae_all_iff]; intro k
    have hbm := ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian
      (P' := multivariateGaussian 0 (covY k)) (Z := id)
      ((hs.2.2.2.2.2.2.1 k).comp (fun _ ↦ otYFeat) (fun _ ↦ measurable_otYFeat))
      (identDistrib_comp_sample (hs.2.1 k) (hs.2.2.2.2.2.2.2.2 k) measurable_otYFeat)
      (hLpY k) (hcovY_eq k ▸ HasLaw.id (μ := multivariateGaussian 0 (covY k)))
    filter_upwards [hbm] with ω hω
    let y_n (n : ℕ) : Fin (n + 1) → ℝ := fun i ↦ Ys k i.1 ω
    have haemeas_n (n : ℕ) : AEMeasurable (fun y : Fin (n + 1) → ℝ ↦
        √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ (fun i ↦ otYFeat (y i)) -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω))))
        (bootstrapSampleLaw (Fin (n + 1)) (y_n n)) := by
      exact (((measurable_finiteMean_comp measurable_otYFeat).sub_const _).const_smul
        (√((n : ℝ) + 1))).aemeasurable
    have hmap_law (n : ℕ) :
        (bootstrapSampleLaw (Fin (n + 1)) (y_n n)).map
          (fun y ↦ √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ (fun i ↦ otYFeat (y i)) -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω)))) =
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω))).map
          (fun y ↦ √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω)))) := by
      have hpi := map_bootstrapSampleLaw_pi' measurable_otYFeat (y_n n)
      have hcont_emp : Continuous (TauCeti.finiteMean ℝ :
          (Fin (n + 1) → EuclideanSpace ℝ OtYIdx) → EuclideanSpace ℝ OtYIdx) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ OtYIdx) → _) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
          funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
        fun_prop
      have hm1 : Measurable (fun y : Fin (n + 1) → EuclideanSpace ℝ OtYIdx ↦
          √((n : ℝ) + 1) • (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (otYFeat ∘ y_n n))) :=
        ((hcont_emp.sub continuous_const).const_smul (√((n : ℝ) + 1))).measurable
      have hpi_m : Measurable (fun (y : Fin (n + 1) → ℝ) j ↦ otYFeat (y j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_otYFeat.comp (measurable_pi_apply j)
      rw [show (fun i : Fin (n + 1) ↦ otYFeat (Ys k i.1 ω)) = otYFeat ∘ y_n n from rfl,
        ← hpi, Measure.map_map hm1 hpi_m]
      rfl
    refine ⟨haemeas_n, aemeasurable_id, ?_⟩
    exact hω.tendsto.congr fun n ↦ Subtype.ext (hmap_law n).symm
  filter_upwards [haeX, haeY] with ω hωX hωY
  let SX := Matrix.blockDiagonal' covX
  let SY := Matrix.blockDiagonal' covY
  have hSX_psd : SX.PosSemidef := posSemidef_blockDiagonal' hcovX_psd
  have hSY_psd : SY.PosSemidef := posSemidef_blockDiagonal' hcovY_psd
  have h0X : (WithLp.toLp 2 fun p : Σ _ : Fin K, OtXIdx d ↦
      (0 : EuclideanSpace ℝ (OtXIdx d)) p.2) = 0 := by ext p; rfl
  have h0Y : (WithLp.toLp 2 fun p : Σ _ : Fin K, OtYIdx ↦
      (0 : EuclideanSpace ℝ OtYIdx) p.2) = 0 := by ext p; rfl
  have h0_elim : (WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Σ _ : Fin K, OtXIdx d)).ofLp
      (0 : EuclideanSpace ℝ (Σ _ : Fin K, OtYIdx)).ofLp) :
      EuclideanSpace ℝ (OtMomentIdx d K)) = 0 := by ext (p | q) <;> rfl
  have hpiX := tendstoInDistribution_pi_multivariateGaussian hcovX_psd hωX
    (fun k ↦ HasLaw.id (μ := multivariateGaussian 0 (covX k)))
    (by rw [h0X]; exact HasLaw.id (μ := multivariateGaussian 0 SX))
  have hpiY := tendstoInDistribution_pi_multivariateGaussian hcovY_psd hωY
    (fun k ↦ HasLaw.id (μ := multivariateGaussian 0 (covY k)))
    (by rw [h0Y]; exact HasLaw.id (μ := multivariateGaussian 0 SY))
  have hS₀_eq : Matrix.fromBlocks SX 0 0 SY = otMomentInputCov P X Y G := by
    rw [otMomentInputCov_def]
  have hprod := tendstoInDistribution_prod_multivariateGaussian hSX_psd hSY_psd hpiX hpiY
    (HasLaw.id (μ := multivariateGaussian 0 SX)) (HasLaw.id (μ := multivariateGaussian 0 SY))
    (by rwa [h0_elim, hS₀_eq])
  have hprefix_eq (n : ℕ) :
      (Measure.pi fun k : Fin K ↦
          bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Xs k i.1 ω)).prod
        (Measure.pi fun k : Fin K ↦
          bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω)) =
      stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) := by
    rw [stratifiedBootstrapSampleLaw_def, prefixX_def, prefixY_def]
  have hcomp_eq :
      (fun (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
          ((k : Fin K) → Fin (n + 1) → ℝ)) ↦
        WithLp.toLp 2 (Sum.elim
          (WithLp.toLp 2 fun q : Σ _ : Fin K, OtXIdx d ↦ (√((n : ℝ) + 1) •
            (TauCeti.finiteMean ℝ (fun i ↦ otXFeat (p.1 q.1 i)) -
              TauCeti.finiteMean ℝ
                (fun i : Fin (n + 1) ↦ otXFeat (Xs q.1 i.1 ω)))) q.2).ofLp
          (WithLp.toLp 2 fun q : Σ _ : Fin K, OtYIdx ↦ (√((n : ℝ) + 1) •
            (TauCeti.finiteMean ℝ (fun i ↦ otYFeat (p.2 q.1 i)) -
              TauCeti.finiteMean ℝ
                (fun i : Fin (n + 1) ↦ otYFeat (Ys q.1 i.1 ω)))) q.2).ofLp)) =
      fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        (empOtMoments p.1 p.2 -
          empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)) := by
    ext n p s
    rcases s with ⟨k, a⟩ | ⟨k, j⟩ <;>
      simp [empOtMoments_def, prefixX_apply, prefixY_apply]
  simp_rw [hprefix_eq, hcomp_eq] at hprod
  exact hprod

end BootstrapOTConsistencySection

end Papers.arxiv_2403_00140

