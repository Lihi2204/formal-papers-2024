module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ParabolicBridge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Globally Lipschitz `m`-Compartment Neumann Parabolic System Solver

This module constructs the weighted `BoundedContinuousFunction (Icc 0 b) (Fin m → L²(𝒰))` Picard
contraction solver for homogeneous Neumann `m`-compartment reaction-diffusion systems on smooth
bounded 2D domains `𝒰 ⊂ ℝ²` with globally Lipschitz reaction fields, proving finite-horizon `[0, b]`
and global `[0, ∞)` strong existence and uniqueness for `arXiv:2405.15532v1` under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».exists_strongReactionDiffusion_of_lipschitz`,
  `eqOn_of_isStrongReactionDiffusionSolution_of_lipschitz`: finite-horizon strong existence and
  uniqueness on `[0, b]`.
- `Papers.«arxiv-2405.15532».existsUnique_globalStrongReactionDiffusion_of_lipschitz`: global
  `[0, ∞)` strong existence and uniqueness.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 3 (`\label{S3}`, Theorem 1), Section 7.1 (Theorem 5).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_local (b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma memLp_finset_sum_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ S, f i x) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact MemLp.zero
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_reaction_of_lipschitz {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j, |y j - z j|)
    (i : Fin m) : Continuous (fun y ↦ F y i) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K * m)) fun y z ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  calc |F y i - F z i|
      ≤ K * ∑ j : Fin m, |y j - z j| := hLip y z i
    _ ≤ K * ∑ _ : Fin m, ‖y - z‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y - z) j) hK
    _ = (K * m) * ‖y - z‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma memLp_nemytskiiSpatial {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (v : Fin m → SpatialL2 𝒰) (i : Fin m) :
    MemLp (fun x ↦ F (fun j ↦ (v j : EuclideanSpace ℝ (Fin 2) → ℝ) x) i) 2
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have := isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have hmeas_vec : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun j : Fin m ↦ v j x) μ :=
    aemeasurable_pi_iff.mpr fun j ↦ (Lp.aestronglyMeasurable (v j)).aemeasurable
  have hmeas : AEStronglyMeasurable
      (fun x ↦ F (fun j ↦ (v j : EuclideanSpace ℝ (Fin 2) → ℝ) x) i) μ :=
    ((continuous_reaction_of_lipschitz hK hLip i).measurable.comp_aemeasurable
      hmeas_vec).aestronglyMeasurable
  refine ((memLp_const |F 0 i|).add
    ((memLp_finset_sum_local Finset.univ fun j _ ↦ (Lp.memLp (v j)).norm).const_mul K)).mono'
      hmeas (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have h1 := hLip (fun j ↦ v j x) 0 i; simp only [Pi.zero_apply, sub_zero] at h1
  have h2 : |F (fun j ↦ v j x) i| ≤ |F 0 i| + |F (fun j ↦ v j x) i - F 0 i| := by
    simpa using abs_add_le (F 0 i) (F (fun j ↦ v j x) i - F 0 i)
  linarith

private noncomputable def nemytskiiSpatial {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (v : Fin m → SpatialL2 𝒰) (i : Fin m) : SpatialL2 𝒰 :=
  (memLp_nemytskiiSpatial h𝒰 hK hLip v i).toLp
    (fun x ↦ F (fun j ↦ (v j : EuclideanSpace ℝ (Fin 2) → ℝ) x) i)

private lemma coeFn_nemytskiiSpatial {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (v : Fin m → SpatialL2 𝒰) (i : Fin m) :
    (nemytskiiSpatial h𝒰 hK hLip v i : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ F (fun j ↦ (v j : EuclideanSpace ℝ (Fin 2) → ℝ) x) i :=
  (memLp_nemytskiiSpatial h𝒰 hK hLip v i).coeFn_toLp

private lemma norm_nemytskiiSpatial_sub_le {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (v₁ v₂ : Fin m → SpatialL2 𝒰) (i : Fin m) :
    ‖nemytskiiSpatial h𝒰 hK hLip v₁ i - nemytskiiSpatial h𝒰 hK hLip v₂ i‖ ≤
      K * ∑ j : Fin m, ‖v₁ j - v₂ j‖ := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hw_mem : ∀ j : Fin m, MemLp (fun x ↦ |(v₁ j - v₂ j : SpatialL2 𝒰) x|) 2 μ :=
    fun j ↦ (Lp.memLp (v₁ j - v₂ j)).norm
  let w : Fin m → SpatialL2 𝒰 := fun j ↦ (hw_mem j).toLp _
  have hw_norm : ∀ j : Fin m, ‖w j‖ ≤ ‖v₁ j - v₂ j‖ := fun j ↦
    Lp.norm_le_norm_of_ae_le ((hw_mem j).coeFn_toLp.mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  let W : SpatialL2 𝒰 := K • ∑ j : Fin m, w j
  have hW_ae : (W : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
      fun x ↦ K * ∑ j : Fin m, |(v₁ j : _ → ℝ) x - (v₂ j : _ → ℝ) x| := by
    have hsum_ae : ((∑ j : Fin m, w j : SpatialL2 𝒰) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
        fun x ↦ ∑ j : Fin m, |(v₁ j : _ → ℝ) x - (v₂ j : _ → ℝ) x| := by
      have h1 : ∀ S : Finset (Fin m),
          ((∑ j ∈ S, w j : SpatialL2 𝒰) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
            fun x ↦ ∑ j ∈ S, (w j : _ → ℝ) x := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by rw [hx, Pi.zero_apply]; simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (w a) (∑ j ∈ s, w j), ih] with x hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      filter_upwards [h1 Finset.univ, ae_all_iff.mpr fun j ↦ (hw_mem j).coeFn_toLp,
        ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (v₁ j) (v₂ j)] with x hx1 hx2 hx3
      rw [hx1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hx2 j, hx3 j, Pi.sub_apply]
    filter_upwards [Lp.coeFn_smul K (∑ j : Fin m, w j), hsum_ae] with x hx1 hx2
    dsimp only [W]; rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  have hle_W : ‖nemytskiiSpatial h𝒰 hK hLip v₁ i - nemytskiiSpatial h𝒰 hK hLip v₂ i‖ ≤ ‖W‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (nemytskiiSpatial h𝒰 hK hLip v₁ i)
        (nemytskiiSpatial h𝒰 hK hLip v₂ i), coeFn_nemytskiiSpatial h𝒰 hK hLip v₁ i,
      coeFn_nemytskiiSpatial h𝒰 hK hLip v₂ i, hW_ae] with x hsub h1 h2 hW1
    rw [hsub, Pi.sub_apply, h1, h2, hW1, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hLip (fun j ↦ v₁ j x) (fun j ↦ v₂ j x) i).trans (le_abs_self _)
  calc ‖nemytskiiSpatial h𝒰 hK hLip v₁ i - nemytskiiSpatial h𝒰 hK hLip v₂ i‖
      ≤ ‖W‖ := hle_W
    _ = K * ‖∑ j : Fin m, w j‖ := by rw [norm_smul K _, Real.norm_of_nonneg hK]
    _ ≤ K * ∑ j : Fin m, ‖w j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hK
    _ ≤ K * ∑ j : Fin m, ‖v₁ j - v₂ j‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hw_norm j) hK

private lemma continuous_nemytskiiSpatial {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (i : Fin m) : Continuous (fun v : Fin m → SpatialL2 𝒰 ↦ nemytskiiSpatial h𝒰 hK hLip v i) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K * m)) fun v₁ v₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  calc ‖nemytskiiSpatial h𝒰 hK hLip v₁ i - nemytskiiSpatial h𝒰 hK hLip v₂ i‖
      ≤ K * ∑ j : Fin m, ‖v₁ j - v₂ j‖ := norm_nemytskiiSpatial_sub_le h𝒰 hK hLip v₁ v₂ i
    _ ≤ K * ∑ _ : Fin m, ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm (v₁ - v₂) j) hK
    _ = (K * m) * ‖v₁ - v₂‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_value_sub_sq_le_of_linear_diff {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {u₀ : W1p volume 𝒰 2}
    {h₁ h₂ u'₁ u'₂ : ℝ → SpatialL2 𝒰} {u₁ u₂ : ℝ → W1p volume 𝒰 2}
    (hsol₁ : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ u₀ (fun s ↦ d⁻¹ • h₁ s) u₁ u'₁)
    (hsol₂ : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ u₀ (fun s ↦ d⁻¹ • h₂ s) u₂ u'₂)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖W1p.value (u₁ t - u₂ t)‖ ^ 2 ≤
      2 * ∫ s in (0 : ℝ)..t, ⟪h₁ s - h₂ s, W1p.value (u₁ s - u₂ s)⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_local b
  let δu : ℝ → W1p volume 𝒰 2 := fun s ↦ u₁ s - u₂ s
  let δu' : ℝ → SpatialL2 𝒰 := fun s ↦ u'₁ s - u'₂ s
  let δh : ℝ → SpatialL2 𝒰 := fun s ↦ h₁ s - h₂ s
  rcases isLinearNeumannParabolicSolution_iff.mp hsol₁ with ⟨hc₁, h0₁, hm₁, hftc₁, hpde₁⟩
  rcases isLinearNeumannParabolicSolution_iff.mp hsol₂ with ⟨hc₂, h0₂, hm₂, hftc₂, hpde₂⟩
  have hv0 : W1p.value (0 : W1p volume 𝒰 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have hδ_sol : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ 0 (fun s ↦ d⁻¹ • δh s) δu δu' := by
    refine isLinearNeumannParabolicSolution_iff.mpr
      ⟨hc₁.sub hc₂, by simp [δu, h0₁, h0₂], hm₁.sub hm₂, fun s hs ↦ ?_, ?_⟩
    · have hi₁ : IntervalIntegrable u'₁ volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
          (IntegrableOn.mono_set (hm₁.integrable one_le_two) (Ioo_subset_Ioo_right hs.2))
      have hi₂ : IntervalIntegrable u'₂ volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
          (IntegrableOn.mono_set (hm₂.integrable one_le_two) (Ioo_subset_Ioo_right hs.2))
      have hvsub : W1p.value (δu s) = W1p.value (u₁ s) - W1p.value (u₂ s) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      rw [hvsub, hv0, zero_add, hftc₁ s hs, hftc₂ s hs, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi₁ hi₂]
    · filter_upwards [hpde₁, hpde₂] with s hs₁ hs₂ v
      have hgv : W1p.gradient (δu s) = W1p.gradient (u₁ s) - W1p.gradient (u₂ s) := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
      dsimp only [δu', δh]
      rw [smul_sub, inner_sub_left, inner_sub_left, hgv, inner_sub_left]; linarith [hs₁ v, hs₂ v]
  have hen := linearNeumannParabolic_l2_energy_identity hb.le hδ_sol ht
  rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hen
  have hgrad_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖W1p.gradient (δu s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
  have hin_eq : ∫ s in (0 : ℝ)..t, ⟪d⁻¹ • δh s, W1p.value (δu s)⟫_ℝ =
      d⁻¹ * ∫ s in (0 : ℝ)..t, ⟪δh s, W1p.value (δu s)⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ by
      rw [inner_smul_left, conj_trivial])
  rw [hin_eq] at hen
  have hm := congrArg ((2 * d) * ·) hen; field_simp [hd.ne'] at hm; nlinarith

private lemma exists_fixedPoint_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (Ψ : E → E) (hΨ : ∀ z₁ z₂, ‖Ψ z₁ - Ψ z₂‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖) :
    ∃ zStar : E, Ψ zStar = zStar ∧ ∀ z, Ψ z = z → z = zStar := by
  have hΨ_contr : ContractingWith (1 / 4 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    exact hΨ z₁ z₂
  exact ⟨hΨ_contr.fixedPoint Ψ, hΨ_contr.fixedPoint_isFixedPt, fun _ ↦ hΨ_contr.fixedPoint_unique⟩

private abbrev WeightedPicardSpace (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (b : ℝ) (m : ℕ) : Type :=
  BoundedContinuousFunction (Icc (0 : ℝ) b) (Fin m → SpatialL2 𝒰)

private lemma norm_weightedPicard_sub_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b d K lam : ℝ} {m : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hK : 0 ≤ K) (hlam_eq : lam = 4 * (K * (m : ℝ) + 1))
    {u₀ : Fin m → W1p volume 𝒰 2}
    {h₁ h₂ u'₁ u'₂ : Fin m → ℝ → SpatialL2 𝒰} {u₁ u₂ : Fin m → ℝ → W1p volume 𝒰 2}
    {z₁ z₂ w₁ w₂ : WeightedPicardSpace 𝒰 b m}
    (hh₁ : ∀ i, Continuous (h₁ i)) (hh₂ : ∀ i, Continuous (h₂ i))
    (hsol₁ : ∀ i, IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun s ↦ d⁻¹ • h₁ i s)
      (u₁ i) (u'₁ i))
    (hsol₂ : ∀ i, IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun s ↦ d⁻¹ • h₂ i s)
      (u₂ i) (u'₂ i))
    (hh_bd : ∀ (i : Fin m) (s : ℝ), s ∈ Icc 0 b →
      ‖h₁ i s - h₂ i s‖ ≤ K * (m : ℝ) * (Real.exp (lam * s) * ‖z₁ - z₂‖))
    (hw₁ : ∀ t i, w₁ t i = Real.exp (-lam * (t : ℝ)) • W1p.value (u₁ i (t : ℝ)))
    (hw₂ : ∀ t i, w₂ t i = Real.exp (-lam * (t : ℝ)) • W1p.value (u₂ i (t : ℝ))) :
    ‖w₁ - w₂‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  let D := ‖z₁ - z₂‖; let M := ‖w₁ - w₂‖; have hM_nn : 0 ≤ M := norm_nonneg _
  have hM_le_B : M ≤ Real.sqrt ((1 / 4 : ℝ) * D * M) := by
    refine (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun t ↦ ?_
    refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.mpr fun i ↦ Real.le_sqrt_of_sq_le ?_
    let δu : ℝ → W1p volume 𝒰 2 := fun s ↦ u₁ i s - u₂ i s
    let δh : ℝ → SpatialL2 𝒰 := fun s ↦ h₁ i s - h₂ i s
    have hc₁ := (isLinearNeumannParabolicSolution_iff.mp (hsol₁ i)).1
    have hc₂ := (isLinearNeumannParabolicSolution_iff.mp (hsol₂ i)).1
    have hval_sq_le := norm_value_sub_sq_le_of_linear_diff hb hd (hsol₁ i) (hsol₂ i) t.2
    have hδu_cont : ContinuousOn (fun s ↦ W1p.value (δu s)) (Icc 0 (t : ℝ)) :=
      (((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        (hc₁.sub hc₂)).congr fun s _ ↦ (W1p.valueL_apply (δu s)).symm).mono
        (Icc_subset_Icc_right t.2.2)
    have hint_lhs : IntervalIntegrable (fun s ↦ ⟪δh s, W1p.value (δu s)⟫_ℝ) volume 0 (t : ℝ) :=
      (((hh₁ i).sub (hh₂ i)).continuousOn.inner hδu_cont).intervalIntegrable_of_Icc t.2.1
    have hint_rhs : IntervalIntegrable
        (fun s ↦ (K * (m : ℝ) * D * M) * Real.exp (2 * lam * s)) volume 0 (t : ℝ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 (t : ℝ)
    have hint_le : ∫ s in (0 : ℝ)..(t : ℝ), ⟪δh s, W1p.value (δu s)⟫_ℝ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (K * (m : ℝ) * D * M) * Real.exp (2 * lam * s) := by
      refine intervalIntegral.integral_mono_on t.2.1 hint_lhs hint_rhs fun s hs ↦ ?_
      have hs_b : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans t.2.2⟩
      have hδu_bd : ‖W1p.value (δu s)‖ ≤ Real.exp (lam * s) * M := by
        have hvsub : W1p.value (δu s) = Real.exp (lam * s) • ((w₁ - w₂) ⟨s, hs_b⟩ i) := by
          have h1 : W1p.value (δu s) = W1p.value (u₁ i s) - W1p.value (u₂ i s) := by
            rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
          have h2 : (w₁ - w₂) ⟨s, hs_b⟩ i = Real.exp (-lam * s) • W1p.value (δu s) := by
            rw [sub_apply, Pi.sub_apply, hw₁, hw₂, ← smul_sub, h1]
          rw [h2, smul_smul, ← Real.exp_add, show lam * s + -lam * s = 0 by ring,
            Real.exp_zero, one_smul]
        rw [hvsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm ((w₁ - w₂) ⟨s, hs_b⟩) i).trans
          (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) ⟨s, hs_b⟩)) (Real.exp_pos _).le
      calc ⟪δh s, W1p.value (δu s)⟫_ℝ
          ≤ ‖δh s‖ * ‖W1p.value (δu s)‖ := real_inner_le_norm _ _
        _ ≤ (K * (m : ℝ) * (Real.exp (lam * s) * D)) * (Real.exp (lam * s) * M) :=
            mul_le_mul (hh_bd i s hs_b) hδu_bd (norm_nonneg _) (by positivity)
        _ = (K * (m : ℝ) * D * M) * Real.exp (2 * lam * s) := by
            rw [show (K * (m : ℝ) * (Real.exp (lam * s) * D)) * (Real.exp (lam * s) * M) =
              (K * (m : ℝ) * D * M) * (Real.exp (lam * s) * Real.exp (lam * s)) by ring,
              ← Real.exp_add]
            ring_nf
    have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * lam * s) =
        (Real.exp (2 * lam * (t : ℝ)) - 1) / (2 * lam) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ Real.exp (2 * lam * s) / (2 * lam))
        (f' := fun s ↦ Real.exp (2 * lam * s))
        (fun s _ ↦ by
          have hd1 : HasDerivAt (fun r : ℝ ↦ 2 * lam * r) (2 * lam * 1) s :=
            (hasDerivAt_id' s).const_mul (2 * lam)
          rw [mul_one] at hd1
          exact (hd1.exp.div_const (2 * lam)).congr_deriv
            (mul_div_cancel_right₀ _ (by positivity)))
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable 0 (t : ℝ))
      rw [hftc, mul_zero, Real.exp_zero, sub_div]
    rw [intervalIntegral.integral_const_mul, hexp_int] at hint_le
    have hval_bd : ‖W1p.value (δu t)‖ ^ 2 ≤
        (1 / 4 : ℝ) * D * M * Real.exp (2 * lam * (t : ℝ)) := by
      have h1 : (Real.exp (2 * lam * (t : ℝ)) - 1) / (2 * lam) ≤
          Real.exp (2 * lam * (t : ℝ)) / (2 * lam) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * ((K * (m : ℝ) * D * M) * (Real.exp (2 * lam * (t : ℝ)) / (2 * lam))) =
          ((K * (m : ℝ)) / lam) * (D * M * Real.exp (2 * lam * (t : ℝ))) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      have hkm_le : (K * (m : ℝ)) / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ hlam_pos, hlam_eq]; linarith
      calc ‖W1p.value (δu t)‖ ^ 2
          ≤ 2 * ((K * (m : ℝ) * D * M) * ((Real.exp (2 * lam * (t : ℝ)) - 1) / (2 * lam))) :=
            hval_sq_le.trans (mul_le_mul_of_nonneg_left hint_le zero_le_two)
        _ ≤ 2 * ((K * (m : ℝ) * D * M) * (Real.exp (2 * lam * (t : ℝ)) / (2 * lam))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) zero_le_two
        _ = ((K * (m : ℝ)) / lam) * (D * M * Real.exp (2 * lam * (t : ℝ))) := h2
        _ ≤ (1 / 4 : ℝ) * (D * M * Real.exp (2 * lam * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hkm_le (by positivity)
        _ = (1 / 4 : ℝ) * D * M * Real.exp (2 * lam * (t : ℝ)) := by ring
    have hpsi_eq : ‖(w₁ - w₂) t i‖ ^ 2 =
        Real.exp (-2 * lam * (t : ℝ)) * ‖W1p.value (δu t)‖ ^ 2 := by
      have hvsub : W1p.value (δu t) = W1p.value (u₁ i t) - W1p.value (u₂ i t) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      have happ : (w₁ - w₂) t i = Real.exp (-lam * (t : ℝ)) • W1p.value (δu t) := by
        rw [sub_apply, Pi.sub_apply, hw₁, hw₂, ← smul_sub, hvsub]
      rw [happ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      congr 1; ring_nf
    rw [hpsi_eq]
    calc Real.exp (-2 * lam * (t : ℝ)) * ‖W1p.value (δu t)‖ ^ 2
        ≤ Real.exp (-2 * lam * (t : ℝ)) *
            ((1 / 4 : ℝ) * D * M * Real.exp (2 * lam * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hval_bd (Real.exp_pos _).le
      _ = (1 / 4 : ℝ) * D * M *
            (Real.exp (-2 * lam * (t : ℝ)) * Real.exp (2 * lam * (t : ℝ))) := by ring
      _ = (1 / 4 : ℝ) * D * M := by
          rw [← Real.exp_add, show -2 * lam * (t : ℝ) + 2 * lam * (t : ℝ) = 0 by ring,
            Real.exp_zero, mul_one]
  have hsq_M : M ^ 2 ≤ (1 / 4 : ℝ) * D * M := by
    have h1 : M ^ 2 ≤ Real.sqrt ((1 / 4 : ℝ) * D * M) ^ 2 := pow_le_pow_left₀ hM_nn hM_le_B 2
    have hD_nn : 0 ≤ D := norm_nonneg _
    rwa [Real.sq_sqrt (by positivity)] at h1
  change M ≤ (1 / 4 : ℝ) * D
  by_cases hM0 : M = 0
  · rw [hM0]; positivity
  · nlinarith [lt_of_le_of_ne hM_nn (Ne.symm hM0)]

private lemma exists_weightedNemytskii_family
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b K lam : ℝ} (hb : 0 < b) (hK : 0 ≤ K) {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hLip : ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|) :
    ∃ hOf : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → SpatialL2 𝒰,
      (∀ z i, Continuous (hOf z i)) ∧ (∀ z i, MemLp (hOf z i) 2 (volume.restrict (Ioo 0 b))) ∧
      (∀ z₁ z₂ (i : Fin m) (s : ℝ), s ∈ Icc 0 b →
        ‖hOf z₁ i s - hOf z₂ i s‖ ≤ K * (m : ℝ) * (Real.exp (lam * s) * ‖z₁ - z₂‖)) ∧
      (∀ z (u : Fin m → ℝ → W1p volume 𝒰 2),
        (∀ t : Icc (0 : ℝ) b, ∀ j, z t j = Real.exp (-lam * (t : ℝ)) • W1p.value (u j (t : ℝ))) →
        ∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo 0 b),
          (hOf z i t : EuclideanSpace ℝ (Fin 2) → ℝ)
            =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            fun x ↦ F (fun j ↦ (W1p.value (u j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i) := by
  have := isFiniteMeasure_restrict_Ioo_local b
  let vOf : WeightedPicardSpace 𝒰 b m → ℝ → Fin m → SpatialL2 𝒰 :=
    fun z t ↦ Real.exp (lam * t) • z (Set.projIcc 0 b hb.le t)
  have hvOf_cont : ∀ z, Continuous (vOf z) := fun z ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (z.continuous.comp continuous_projIcc)
  let hOf : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → SpatialL2 𝒰 :=
    fun z i t ↦ nemytskiiSpatial h𝒰 hK hLip (vOf z t) i
  have hhOf_cont : ∀ z (i : Fin m), Continuous (hOf z i) := fun z i ↦
    (continuous_nemytskiiSpatial h𝒰 hK hLip i).comp (hvOf_cont z)
  refine ⟨hOf, hhOf_cont, fun z i ↦ (hhOf_cont z i).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2, fun z₁ z₂ i s hs ↦ ?_, fun z u hz i ↦ ?_⟩
  · have hv_diff : ∀ j : Fin m, ‖vOf z₁ s j - vOf z₂ s j‖ ≤ Real.exp (lam * s) * ‖z₁ - z₂‖ :=
      fun j ↦ by
        have heq : vOf z₁ s j - vOf z₂ s j = Real.exp (lam * s) • ((z₁ - z₂) ⟨s, hs⟩ j) := by
          dsimp only [vOf]; rw [Set.projIcc_of_mem hb.le hs, sub_apply, Pi.sub_apply,
            Pi.smul_apply, Pi.smul_apply, smul_sub]
        rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm ((z₁ - z₂) ⟨s, hs⟩) j).trans
          (BoundedContinuousFunction.norm_coe_le_norm (z₁ - z₂) ⟨s, hs⟩)) (Real.exp_pos _).le
    calc ‖hOf z₁ i s - hOf z₂ i s‖
        ≤ K * ∑ j : Fin m, ‖vOf z₁ s j - vOf z₂ s j‖ :=
          norm_nemytskiiSpatial_sub_le h𝒰 hK hLip (vOf z₁ s) (vOf z₂ s) i
      _ ≤ K * ∑ _ : Fin m, (Real.exp (lam * s) * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hv_diff j) hK
      _ = K * (m : ℝ) * (Real.exp (lam * s) * ‖z₁ - z₂‖) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hv_eq : vOf z t = fun j ↦ W1p.value (u j t) := by
      funext j; dsimp only [vOf]; rw [Set.projIcc_of_mem hb.le (Ioo_subset_Icc_self ht),
        Pi.smul_apply, hz ⟨t, Ioo_subset_Icc_self ht⟩ j, smul_smul, ← Real.exp_add,
        show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_smul]
    dsimp only [hOf]; rw [hv_eq]
    exact coeFn_nemytskiiSpatial h𝒰 hK hLip (fun j ↦ W1p.value (u j t)) i

private lemma exists_weightedCurve_of_continuousOn {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b lam : ℝ} {m : ℕ} (u : Fin m → ℝ → W1p volume 𝒰 2) (huc : ∀ i, ContinuousOn (u i) (Icc 0 b)) :
    ∃ w : WeightedPicardSpace 𝒰 b m,
      ∀ t i, w t i = Real.exp (-lam * (t : ℝ)) • W1p.value (u i (t : ℝ)) := by
  refine ⟨BoundedContinuousFunction.mkOfCompact ⟨fun t i ↦ Real.exp (-lam * (t : ℝ)) •
    W1p.value (u i (t : ℝ)), continuous_pi fun i ↦ ?_⟩, fun _ _ ↦ rfl⟩
  have hu_cont : ContinuousOn (fun s ↦ W1p.value (u i s)) (Icc 0 b) :=
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      (huc i)).congr fun s _ ↦ (W1p.valueL_apply (u i s)).symm
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
    (continuousOn_iff_continuous_domRestrict.mp hu_cont)

private lemma exists_weightedPicard_fixedPoint {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d K lam : ℝ} (hb : 0 < b) (hd : 0 < d) (hK : 0 ≤ K) {m : ℕ}
    (hlam_eq : lam = 4 * (K * (m : ℝ) + 1)) (u₀ : Fin m → W1p volume 𝒰 2)
    (hOf : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → SpatialL2 𝒰)
    (hhOf_cont : ∀ z i, Continuous (hOf z i))
    (hhOf_mem : ∀ z i, MemLp (hOf z i) 2 (volume.restrict (Ioo 0 b)))
    (hhOf_lip : ∀ z₁ z₂ (i : Fin m) (s : ℝ), s ∈ Icc 0 b →
      ‖hOf z₁ i s - hOf z₂ i s‖ ≤ K * (m : ℝ) * (Real.exp (lam * s) * ‖z₁ - z₂‖)) :
    ∃ (uOf : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → W1p volume 𝒰 2)
      (u'Of : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → SpatialL2 𝒰)
      (Ψ : WeightedPicardSpace 𝒰 b m → WeightedPicardSpace 𝒰 b m)
      (zStar : WeightedPicardSpace 𝒰 b m),
      (∀ z i, IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun t ↦ d⁻¹ • hOf z i t)
        (uOf z i) (u'Of z i)) ∧
      (∀ z t i, Ψ z t i = Real.exp (-lam * (t : ℝ)) • W1p.value (uOf z i (t : ℝ))) ∧
      Ψ zStar = zStar ∧ ∀ z, Ψ z = z → z = zStar := by
  have hlin_ex : ∀ z (i : Fin m), ∃ (u : ℝ → W1p volume 𝒰 2) (u' : ℝ → SpatialL2 𝒰),
      IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun t ↦ d⁻¹ • hOf z i t) u u' := fun z i ↦ by
    obtain ⟨u, u', hsol, _, _⟩ := existsUnique_linearNeumannParabolic_H1H_C0V
      (by decide : 1 ≤ 2) h𝒰 hb (inv_pos.mpr hd) (u₀ i) ((hhOf_mem z i).const_smul d⁻¹)
    exact ⟨u, u', hsol⟩
  choose uOf u'Of huOf_sol using hlin_ex
  choose Ψ hΨ_app using fun z ↦ exists_weightedCurve_of_continuousOn (lam := lam) (uOf z)
    (fun i ↦ (isLinearNeumannParabolicSolution_iff.mp (huOf_sol z i)).1)
  obtain ⟨zStar, hzStar, hzStar_uniq⟩ := exists_fixedPoint_of_norm_sub_le Ψ fun z₁ z₂ ↦
    norm_weightedPicard_sub_le hb hd hK hlam_eq (hhOf_cont z₁) (hhOf_cont z₂)
      (huOf_sol z₁) (huOf_sol z₂) (hhOf_lip z₁ z₂) (hΨ_app z₁) (hΨ_app z₂)
  exact ⟨uOf, u'Of, Ψ, zStar, huOf_sol, hΨ_app, hzStar, hzStar_uniq⟩

private lemma eqOn_of_strong_and_weightedPicard {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d lam : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    {u₀ : Fin m → W1p volume 𝒰 2}
    {hOf : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → SpatialL2 𝒰}
    (hhOf_ae : ∀ z (u : Fin m → ℝ → W1p volume 𝒰 2),
      (∀ t : Icc (0 : ℝ) b, ∀ j, z t j = Real.exp (-lam * (t : ℝ)) • W1p.value (u j (t : ℝ))) →
      ∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo 0 b),
        (hOf z i t : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ F (fun j ↦ (W1p.value (u j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i)
    {uOf : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → W1p volume 𝒰 2}
    {u'Of : WeightedPicardSpace 𝒰 b m → Fin m → ℝ → SpatialL2 𝒰}
    {Ψ : WeightedPicardSpace 𝒰 b m → WeightedPicardSpace 𝒰 b m}
    {zStar : WeightedPicardSpace 𝒰 b m}
    (huOf_sol : ∀ z i, IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun t ↦ d⁻¹ • hOf z i t)
      (uOf z i) (u'Of z i))
    (hΨ_app : ∀ z t i, Ψ z t i = Real.exp (-lam * (t : ℝ)) • W1p.value (uOf z i (t : ℝ)))
    (hzStar_uniq : ∀ z, Ψ z = z → z = zStar)
    {U_sp' : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm' : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl' v_dt' : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (hstrong₁ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp' U_tm' u₁ u_cyl' v_dt') :
    ∀ i : Fin m, EqOn (u₁ i) (uOf zStar i) (Icc 0 b) := by
  obtain ⟨h₁, u₁', _, hsol₁, hF₁, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb hd hstrong₁
  obtain ⟨z₁, hz₁_app⟩ := exists_weightedCurve_of_continuousOn (lam := lam) u₁
    fun i ↦ (isLinearNeumannParabolicSolution_iff.mp (hsol₁ i)).1
  have hh₁_eq : ∀ i : Fin m, h₁ i =ᵐ[volume.restrict (Ioo 0 b)] hOf z₁ i := fun i ↦ by
    filter_upwards [hF₁ i, hhOf_ae z₁ u₁ hz₁_app i] with t ht_F ht_2
    exact Lp.ext (ht_F.trans ht_2.symm)
  have hu₁_eq_uOf : ∀ i : Fin m, EqOn (u₁ i) (uOf z₁ i) (Icc 0 b) := fun i ↦ by
    rcases isLinearNeumannParabolicSolution_iff.mp (hsol₁ i) with ⟨hc, h0, hm, hftc, hpde⟩
    exact (eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution hb.le (inv_pos.mpr hd)
      (isLinearNeumannParabolicSolution_iff.mpr ⟨hc, h0, hm, hftc, by
        filter_upwards [hpde, hh₁_eq i] with t ht_pde ht_h v; rw [← ht_h]; exact ht_pde v⟩)
      (huOf_sol z₁ i)).1
  have hz₁_eq : z₁ = zStar := hzStar_uniq z₁ (BoundedContinuousFunction.ext fun t ↦
    funext fun i ↦ by rw [hΨ_app, hz₁_app, hu₁_eq_uOf i t.2])
  intro i t ht; rw [hu₁_eq_uOf i ht, hz₁_eq]

/-- Finite-horizon strong existence for the homogeneous Neumann `m`-compartment
reaction-diffusion system on `[0, b] × 𝒰` with globally Lipschitz reaction `F`. -/
theorem exists_strongReactionDiffusion_of_lipschitz
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ} (F : (Fin m → ℝ) → Fin m → ℝ)
    (hLip_ex : ∃ K : ℝ, 0 ≤ K ∧
      ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (u₀ : Fin m → W1p volume 𝒰 2) :
    ∃ (U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
      (U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)) (u : Fin m → ℝ → W1p volume 𝒰 2)
      (u_cyl v_dt : Fin m → Lp ℝ 2
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
      IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt := by
  obtain ⟨K, hK, hLip⟩ := hLip_ex
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℝ, lam = 4 * (K * (m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨hOf, hhOf_cont, hhOf_mem, hhOf_lip, hhOf_ae⟩ :=
    exists_weightedNemytskii_family (lam := lam) h𝒰 hb hK hLip
  obtain ⟨uOf, u'Of, Ψ, zStar, huOf_sol, hΨ_app, hzStar, _⟩ :=
    exists_weightedPicard_fixedPoint h𝒰 hb hd hK hlam_eq u₀ hOf hhOf_cont hhOf_mem hhOf_lip
  have hF_zStar := hhOf_ae zStar (uOf zStar) fun t j ↦ by
    have h := hΨ_app zStar t j; rwa [hzStar] at h
  obtain ⟨U_sp, U_tm, u_cyl, v_dt, hstrong, _, _⟩ :=
    exists_isStrongReactionDiffusionSolution_of_linear h𝒰 hb hd F u₀
      (hhOf_mem zStar) (huOf_sol zStar) hF_zStar
  exact ⟨U_sp, U_tm, uOf zStar, u_cyl, v_dt, hstrong⟩

/-- Finite-horizon trajectory uniqueness on `Icc 0 b` for the homogeneous Neumann `m`-compartment
reaction-diffusion system with globally Lipschitz reaction `F`. -/
theorem eqOn_of_isStrongReactionDiffusionSolution_of_lipschitz
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hLip_ex : ∃ K : ℝ, 0 ≤ K ∧
      ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp₁ U_sp₂ : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm₁ U_tm₂ : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl₁ v_dt₁ u_cyl₂ v_dt₂ : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (h₁ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp₁ U_tm₁ u₁ u_cyl₁ v_dt₁)
    (h₂ : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp₂ U_tm₂ u₂ u_cyl₂ v_dt₂) :
    ∀ i : Fin m, EqOn (u₁ i) (u₂ i) (Icc 0 b) := by
  obtain ⟨K, hK, hLip⟩ := hLip_ex
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℝ, lam = 4 * (K * (m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨hOf, hhOf_cont, hhOf_mem, hhOf_lip, hhOf_ae⟩ :=
    exists_weightedNemytskii_family (lam := lam) h𝒰 hb hK hLip
  obtain ⟨uOf, u'Of, Ψ, zStar, huOf_sol, hΨ_app, _, hzStar_uniq⟩ :=
    exists_weightedPicard_fixedPoint h𝒰 hb hd hK hlam_eq u₀ hOf hhOf_cont hhOf_mem hhOf_lip
  have heq₁ := eqOn_of_strong_and_weightedPicard h𝒰 hb hd hhOf_ae huOf_sol hΨ_app hzStar_uniq h₁
  have heq₂ := eqOn_of_strong_and_weightedPicard h𝒰 hb hd hhOf_ae huOf_sol hΨ_app hzStar_uniq h₂
  exact fun i t ht ↦ (heq₁ i ht).trans (heq₂ i ht).symm

private lemma isStrongReactionDiffusionSolution_congr_eqOn
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b d : ℝ} {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (hb : 0 < b) (hstrong : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u₁ u_cyl v_dt)
    (heq : ∀ i : Fin m, EqOn (u₁ i) (u₂ i) (Icc 0 b)) :
    IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u₂ u_cyl v_dt := by
  rcases isStrongReactionDiffusionSolution_iff.mp hstrong with
    ⟨hc0, hsp, htm, hcyl, hvdt, htr, hftc, hneum, hpde⟩
  refine isStrongReactionDiffusionSolution_iff.mpr ⟨fun i ↦ ⟨(hc0 i).1.congr fun t ht ↦
    (heq i ht).symm, (heq i ⟨le_rfl, hb.le⟩).symm.trans (hc0 i).2⟩, ?_, ?_, ?_, hvdt, htr, ?_,
    hneum, ?_⟩
  · intro i; filter_upwards [hsp i, ae_restrict_mem measurableSet_Ioo] with t ht1 ht
    rw [ht1, heq i (Ioo_subset_Icc_self ht)]
  · intro i; filter_upwards [htm i, ae_restrict_mem measurableSet_Ioo] with t ht1 ht
    rw [ht1, heq i (Ioo_subset_Icc_self ht)]
  · intro i; filter_upwards [hcyl i, ae_restrict_mem measurableSet_Ioo] with t ht1 ht
    rwa [← heq i (Ioo_subset_Icc_self ht)]
  · intro i t ht; rw [← heq i ht, hftc i t ht]
  · intro i; filter_upwards [hpde i, ae_restrict_mem measurableSet_Ioo] with t ht1 ht
    refine ht1.trans (.of_forall fun x ↦ ?_)
    have hfun : (fun j ↦ (W1p.value (u₁ j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        fun j ↦ (W1p.value (u₂ j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
      funext fun j ↦ by rw [heq j (Ioo_subset_Icc_self ht)]
    dsimp only; rw [hfun]

private lemma exists_isStrongReactionDiffusionSolution_mono
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b B d : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hd : 0 < d) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) B))}
    {U_tm : Fin m → BochnerW1p B 2 (SpatialL2 𝒰)} {u : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) B)}
    (hstrong : IsStrongReactionDiffusionSolution 𝒰 B m d F u₀ U_sp U_tm u u_cyl v_dt) :
    ∃ (U_sp' : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
      (U_tm' : Fin m → BochnerW1p b 2 (SpatialL2 𝒰))
      (u_cyl' v_dt' : Fin m → Lp ℝ 2
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
      IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp' U_tm' u u_cyl' v_dt' := by
  obtain ⟨h, u', hh, hsol, hF, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 (hb.trans_le hbB) hd hstrong
  have hsub_oo : Ioo (0 : ℝ) b ⊆ Ioo 0 B := Ioo_subset_Ioo_right hbB
  have hsub_cc : Icc (0 : ℝ) b ⊆ Icc 0 B := Icc_subset_Icc_right hbB
  have hh_b : ∀ i : Fin m, MemLp (h i) 2 (volume.restrict (Ioo 0 b)) :=
    fun i ↦ (hh i).mono_measure (Measure.restrict_mono hsub_oo le_rfl)
  have hsol_b : ∀ i : Fin m,
      IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun t ↦ d⁻¹ • h i t) (u i) (u' i) :=
    fun i ↦ by
      rcases isLinearNeumannParabolicSolution_iff.mp (hsol i) with ⟨hc, h0, hm, hftc, hpde⟩
      exact isLinearNeumannParabolicSolution_iff.mpr ⟨hc.mono hsub_cc, h0,
        hm.mono_measure (Measure.restrict_mono hsub_oo le_rfl), fun t ht ↦ hftc t (hsub_cc ht),
        ae_restrict_of_ae_restrict_of_subset hsub_oo hpde⟩
  have hF_b := fun i ↦ ae_restrict_of_ae_restrict_of_subset hsub_oo (hF i)
  obtain ⟨U_sp', U_tm', u_cyl', v_dt', hs_b, _, _⟩ :=
    exists_isStrongReactionDiffusionSolution_of_linear h𝒰 hb hd F u₀ hh_b hsol_b hF_b
  exact ⟨U_sp', U_tm', u_cyl', v_dt', hs_b⟩

/-- Global-in-time `[0, ∞)` strong existence and uniqueness for the homogeneous Neumann
`m`-compartment reaction-diffusion system with globally Lipschitz reaction `F`. -/
theorem existsUnique_globalStrongReactionDiffusion_of_lipschitz
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {d : ℝ} (hd : 0 < d) {m : ℕ} (F : (Fin m → ℝ) → Fin m → ℝ)
    (hLip : ∃ K : ℝ, 0 ≤ K ∧
      ∀ (y z : Fin m → ℝ) (i : Fin m), |F y i - F z i| ≤ K * ∑ j : Fin m, |y j - z j|)
    (u₀ : Fin m → W1p volume 𝒰 2) :
    ∃ u : Fin m → ℝ → W1p volume 𝒰 2,
      IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ u ∧
      ∀ v : Fin m → ℝ → W1p volume 𝒰 2,
        IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ v →
        ∀ i : Fin m, EqOn (v i) (u i) (Ici 0) := by
  have hloc := fun n : ℕ ↦ exists_strongReactionDiffusion_of_lipschitz h𝒰
    (b := (n : ℝ) + 1) (by positivity) hd F hLip u₀
  choose U_spn U_tmn un u_cyln v_dtn hstrongn using hloc
  have hcompat : ∀ {n k : ℕ}, n ≤ k → ∀ i : Fin m, EqOn (un k i) (un n i) (Icc 0 ((n : ℝ) + 1)) :=
    fun {n k} hnk ↦ by
      have hle : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnk 1
      obtain ⟨U_sp', U_tm', u_cyl', v_dt', hs'⟩ :=
        exists_isStrongReactionDiffusionSolution_mono h𝒰 (by positivity) hle hd (hstrongn k)
      exact eqOn_of_isStrongReactionDiffusionSolution_of_lipschitz h𝒰 (by positivity) hd hLip
        hs' (hstrongn n)
  let u : Fin m → ℝ → W1p volume 𝒰 2 := fun i t ↦ if 0 ≤ t then un ⌈t⌉₊ i t else u₀ i
  have hu_eq_un : ∀ (N : ℕ) (i : Fin m), EqOn (un N i) (u i) (Icc 0 ((N : ℝ) + 1)) :=
    fun N i t ht ↦ by
      dsimp only [u]; simp only [ht.1, ↓reduceIte]
      rcases le_or_gt ⌈t⌉₊ N with hle | hgt
      · exact hcompat hle i ⟨ht.1, (Nat.le_ceil t).trans (by linarith)⟩
      · exact (hcompat (le_of_lt hgt) i ht).symm
  have hu_global : IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ u := by
    rw [isGlobalStrongReactionDiffusionSolution_iff]; intro b hb
    let N : ℕ := ⌈b⌉₊
    have hbN : b ≤ (N : ℝ) + 1 := (Nat.le_ceil b).trans (by linarith)
    obtain ⟨U_sp', U_tm', u_cyl', v_dt', hs_b⟩ :=
      exists_isStrongReactionDiffusionSolution_mono h𝒰 hb hbN hd (hstrongn N)
    exact ⟨U_sp', U_tm', u_cyl', v_dt', isStrongReactionDiffusionSolution_congr_eqOn hb hs_b
      fun i ↦ (hu_eq_un N i).mono (Icc_subset_Icc_right hbN)⟩
  refine ⟨u, hu_global, fun v hv i t ht ↦ ?_⟩
  have hb_pos : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  obtain ⟨U_sp₁, U_tm₁, u_cyl₁, v_dt₁, hs₁⟩ :=
    isGlobalStrongReactionDiffusionSolution_iff.mp hv (t + 1) hb_pos
  obtain ⟨U_sp₂, U_tm₂, u_cyl₂, v_dt₂, hs₂⟩ :=
    isGlobalStrongReactionDiffusionSolution_iff.mp hu_global (t + 1) hb_pos
  exact eqOn_of_isStrongReactionDiffusionSolution_of_lipschitz h𝒰 hb_pos hd hLip hs₁ hs₂ i
    ⟨ht, by linarith⟩

end Papers.arxiv_2405_15532
