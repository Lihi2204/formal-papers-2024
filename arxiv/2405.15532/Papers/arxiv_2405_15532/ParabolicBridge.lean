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

public import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
public import Papers.arxiv_2405_15532.ParabolicElliptic

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 2D Neumann Parabolic Regularity Bridge, Energy Identity, and Homogeneous ODE Lift

This module establishes the bidirectional bridge between componentwise
`IsLinearNeumannParabolicSolution` families and `IsStrongReactionDiffusionSolution` (with
`L²(0, b; H²_N(𝒰))` spatial regularity, `BochnerW1p b 2 (L²(𝒰))` time regularity, and the exact
parabolic `L²`-square energy identity), witness uniqueness on `Icc 0 b`, and spatially homogeneous
`C¹` ODE and stationary equilibrium lifts for `arXiv:2405.15532v1`, proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».exists_isStrongReactionDiffusionSolution_of_linear`,
  `exists_linear_of_isStrongReactionDiffusionSolution`,
  `eq_of_isStrongReactionDiffusionSolution_of_eqOn`: bidirectional parabolic regularity bridge,
  parabolic `L²`-square energy identity, and witness uniqueness.
- `Papers.«arxiv-2405.15532».isGlobalStrongReactionDiffusionSolution_of_hasDerivAt`,
  `isGlobalStrongReactionDiffusionSolution_const`: spatially homogeneous `C¹` ODE and equilibrium
  trajectory lifts.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 3 (`\label{S3}`, Theorems 1 and 2), Section 5 (`\label{S5}`), Section 7.1 (Theorem 5).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE PaperLib.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma inner_spatialL2_eq_integral {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (w z : SpatialL2 𝒰) :
    ⟪w, z⟫_ℝ = ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), w x * z x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm])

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

private lemma exists_cylLp_of_bochnerLp
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (b : ℝ) (U : Lp (SpatialL2 𝒰) 2 (volume.restrict (Ioo (0 : ℝ) b))) :
    ∃ f : Lp ℝ 2 (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        (U t : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x, t) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let ν := volume.restrict (Ioo (0 : ℝ) b)
  let Q := parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b
  have := isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have := isFiniteMeasure_restrict_Ioo_local b
  have hsf_mem : ∀ s : Lp.simpleFunc (SpatialL2 𝒰) 2 ν,
      MemLp (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (Lp.simpleFunc.toSimpleFunc s z.2 : EuclideanSpace ℝ (Fin 2) → ℝ) z.1) 2 Q := by
    intro s
    let sf := Lp.simpleFunc.toSimpleFunc s
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (sf z.2 : _ → ℝ) z.1) =
        fun z ↦ ∑ v ∈ sf.range,
          (v : _ → ℝ) z.1 • (sf ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) z.2 := by
      funext z
      rw [Finset.sum_eq_single (sf z.2)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr rfl), smul_eq_mul, mul_one]
      · intro v _ hv
        rw [Set.indicator_of_notMem (by simp [hv.symm]), smul_zero]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self sf z.2) hnot
    rw [heq]
    refine memLp_finset_sum_local sf.range fun v _ ↦ ?_
    dsimp only [Q]
    rw [MemLp, parabolicCylinderMeasure_def,
      eLpNorm_prod_smul (Lp.aestronglyMeasurable v)
        (aestronglyMeasurable_const.indicator (sf.measurableSet_fiber v))]
    have hg_mem : MemLp ((sf ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ))) 2 ν :=
      (memLp_const (1 : ℝ)).indicator (sf.measurableSet_fiber v).nullMeasurableSet
    exact ENNReal.mul_lt_top (Lp.memLp v).eLpNorm_lt_top hg_mem.eLpNorm_lt_top
  let liftSF : Lp.simpleFunc (SpatialL2 𝒰) 2 ν → Lp ℝ 2 Q :=
    fun s ↦ (hsf_mem s).toLp _
  have hnorm_sub : ∀ s₁ s₂ : Lp.simpleFunc (SpatialL2 𝒰) 2 ν,
      ‖liftSF s₁ - liftSF s₂‖ = ‖(s₁ : Lp (SpatialL2 𝒰) 2 ν) - (s₂ : Lp (SpatialL2 𝒰) 2 ν)‖ := by
    intro s₁ s₂
    let sf₁ := Lp.simpleFunc.toSimpleFunc s₁
    let sf₂ := Lp.simpleFunc.toSimpleFunc s₂
    let sLp₁ : Lp (SpatialL2 𝒰) 2 ν := s₁
    let sLp₂ : Lp (SpatialL2 𝒰) 2 ν := s₂
    let d : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun z ↦ (sf₁ z.2 : _ → ℝ) z.1 - (sf₂ z.2 : _ → ℝ) z.1
    have hsq : ‖liftSF s₁ - liftSF s₂‖ ^ 2 = ‖sLp₁ - sLp₂‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (liftSF s₁ - liftSF s₂),
        ← Lp.integral_norm_sq_eq_norm_sq (sLp₁ - sLp₂)]
      have hd_int : Integrable (fun z ↦ d z ^ 2) Q := ((hsf_mem s₁).sub (hsf_mem s₂)).integrable_sq
      have hlhs : ∫ z, ‖(liftSF s₁ - liftSF s₂) z‖ ^ 2 ∂Q = ∫ z, d z ^ 2 ∂Q :=
        integral_congr_ae (((Lp.coeFn_sub (liftSF s₁) (liftSF s₂)).and
          ((hsf_mem s₁).coeFn_toLp.and (hsf_mem s₂).coeFn_toLp)).mono fun z ⟨hsub, h1, h2⟩ ↦ by
            dsimp only [liftSF, d, sf₁, sf₂] at hsub h1 h2 ⊢
            rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs])
      rw [hlhs]
      dsimp only [Q] at hd_int ⊢
      rw [parabolicCylinderMeasure_def] at hd_int ⊢
      rw [integral_prod_symm _ hd_int]
      refine integral_congr_ae ?_
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun s₁,
        Lp.simpleFunc.toSimpleFunc_eq_toFun s₂,
        Lp.coeFn_sub sLp₁ sLp₂] with t ht1 ht2 htsub
      rw [htsub, Pi.sub_apply]
      change ∫ x, d (x, t) ^ 2 ∂μ = ‖sLp₁ t - sLp₂ t‖ ^ 2
      rw [← ht1, ← ht2, ← Lp.integral_norm_sq_eq_norm_sq (sf₁ t - sf₂ t)]
      exact integral_congr_ae ((Lp.coeFn_sub (sf₁ t) (sf₂ t)).mono fun x hx ↦ by
        dsimp only [d]; rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs])
    change ‖liftSF s₁ - liftSF s₂‖ = ‖sLp₁ - sLp₂‖
    nlinarith [norm_nonneg (liftSF s₁ - liftSF s₂), norm_nonneg (sLp₁ - sLp₂)]
  have hdense := Lp.simpleFunc.dense (E := SpatialL2 𝒰) (p := 2) (μ := ν) ENNReal.ofNat_ne_top
  have hmem_cl : U ∈ closure (Lp.simpleFunc (SpatialL2 𝒰) 2 ν : Set (Lp (SpatialL2 𝒰) 2 ν)) := by
    rw [hdense.closure_eq]; exact mem_univ U
  have hex_seq : ∀ n : ℕ, ∃ s : Lp.simpleFunc (SpatialL2 𝒰) 2 ν,
      dist U (s : Lp (SpatialL2 𝒰) 2 ν) < 1 / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      Metric.mem_closure_iff.mp hmem_cl (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨⟨y, hy_mem⟩, hy_dist⟩
  choose seq hseq using hex_seq
  have htend_U : Tendsto (fun n ↦ (seq n : Lp (SpatialL2 𝒰) 2 ν)) atTop (𝓝 U) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]; refine (hseq n).trans ((div_lt_iff₀ (by positivity)).mpr ?_)
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
    nlinarith
  have hcauchy : CauchySeq (fun n ↦ liftSF (seq n)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend_U.cauchySeq ε hε
    exact ⟨N, fun n hn k hk ↦ by rw [dist_eq_norm, hnorm_sub, ← dist_eq_norm]; exact hN n hn k hk⟩
  obtain ⟨f, hf_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, ?_⟩
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hf_tend).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (htend_U.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hconv_Q : ∀ᵐ z ∂Q, Tendsto (fun j ↦
      (Lp.simpleFunc.toSimpleFunc (seq (ns (ms j))) z.2 : _ → ℝ) z.1) atTop (𝓝 (f z)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ (hsf_mem (seq k)).coeFn_toLp] with z hz hto
    exact (hz.comp hms.tendsto_atTop).congr fun j ↦ hto (ns (ms j))
  have hslice_Q : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Tendsto (fun j ↦
      (Lp.simpleFunc.toSimpleFunc (seq (ns (ms j))) t : _ → ℝ) x) atTop (𝓝 (f (x, t))) :=
    Measure.ae_ae_of_ae_prod <| (measurePreserving_swap_parabolicCylinderMeasure
      (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b).quasiMeasurePreserving.ae hconv_Q
  filter_upwards [hslice_Q, hms_ae,
    ae_all_iff.mpr fun k ↦ Lp.simpleFunc.toSimpleFunc_eq_toFun (seq k)] with t ht_Q ht_U ht_sf
  obtain ⟨ls, hls, hls_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ht_U.congr fun j ↦ (ht_sf (ns (ms j))).symm)).exists_seq_tendsto_ae
  filter_upwards [ht_Q, hls_ae] with x hx_f hx_U
  exact tendsto_nhds_unique hx_U (hx_f.comp hls.tendsto_atTop)

/-- Lifts a componentwise `IsLinearNeumannParabolicSolution` family on a smooth bounded 2D domain
into a full `IsStrongReactionDiffusionSolution` with `L²(0, b; H²_N(𝒰))` spatial regularity,
`BochnerW1p b 2 (L²(𝒰))` time regularity, and the exact parabolic `L²`-square energy identity. -/
theorem exists_isStrongReactionDiffusionSolution_of_linear
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ}
    (F : (Fin m → ℝ) → Fin m → ℝ) (u₀ : Fin m → W1p volume 𝒰 2)
    {h u' : Fin m → ℝ → SpatialL2 𝒰} {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hh : ∀ i : Fin m, MemLp (h i) 2 (volume.restrict (Ioo 0 b)))
    (hsol : ∀ i : Fin m,
      IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun t ↦ d⁻¹ • h i t) (u i) (u' i))
    (hF : ∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (h i t : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ F (fun j ↦ (W1p.value (u j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i) :
    ∃ (U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
      (U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰))
      (u_cyl v_dt : Fin m → Lp ℝ 2
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
      IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt ∧
      (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t = u' i t) ∧
      ∀ i : Fin m, ∀ t ∈ Icc 0 b,
        (∫ s in (0 : ℝ)..t, ‖u' i s‖ ^ 2) +
          d ^ 2 * (∫ s in (0 : ℝ)..t, ‖wkpWeakLaplacian (U_sp i s)‖ ^ 2) +
          d * ‖W1p.gradient (u i t)‖ ^ 2 =
        d * ‖W1p.gradient (u₀ i)‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖h i s‖ ^ 2 := by
  let ν := volume.restrict (Ioo (0 : ℝ) b)
  have := isFiniteMeasure_restrict_Ioo_local b
  obtain ⟨R, hR_first, hR_pde, hR_neum⟩ := exists_neumannEllipticLift_dim2 h𝒰
  have hboch : ∀ i : Fin m, ∃ U_tm : BochnerW1p b 2 (SpatialL2 𝒰),
      bochnerW1pHasTraceZero U_tm (W1p.value (u₀ i)) ∧
      (∀ᵐ t ∂ν, (bochnerW1pValue U_tm : ℝ → SpatialL2 𝒰) t = W1p.value (u i t)) ∧
      (∀ᵐ t ∂ν, (bochnerW1pDeriv U_tm : ℝ → SpatialL2 𝒰) t = u' i t) := fun i ↦ by
    obtain ⟨U_tm, _, htr, hval, hder, _⟩ :=
      exists_bochnerW1p_of_isLinearNeumannParabolicSolution hb (hsol i)
    exact ⟨U_tm, htr, hval, hder⟩
  choose U_tm htr hUtm_val hUtm_der using hboch
  let g : Fin m → ℝ → SpatialL2 𝒰 :=
    fun i t ↦ W1p.value (u i t) + d⁻¹ • (h i t - u' i t)
  have hg_mem : ∀ i : Fin m, MemLp (g i) 2 ν := fun i ↦ by
    rcases isLinearNeumannParabolicSolution_iff.mp (hsol i) with ⟨hu_cont, _, hu'_mem, _, _⟩
    have hval_cont : ContinuousOn (fun t ↦ W1p.value (u i t)) (Icc 0 b) :=
      ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        hu_cont).congr fun t _ ↦ (W1p.valueL_apply (u i t)).symm
    have hval_mem : MemLp (fun t ↦ W1p.value (u i t)) 2 ν :=
      hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    exact hval_mem.add (((hh i).sub hu'_mem).const_smul d⁻¹)
  have hUsp_mem : ∀ i : Fin m, MemLp (fun t ↦ R (g i t)) 2 ν :=
    fun i ↦ R.comp_memLp' (hg_mem i)
  let U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 ν := fun i ↦ (hUsp_mem i).toLp (fun t ↦ R (g i t))
  have hu_res : ∀ i : Fin m, ∀ᵐ t ∂ν, u i t = neumannResolventMap 𝒰 (g i t) := fun i ↦ by
    filter_upwards [(isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.2.2.2] with t hpde
    refine eq_neumannResolventMap_of_weak 𝒰 fun v ↦ ?_
    rw [← inner_spatialL2_eq_integral, ← inner_spatialL2_eq_integral, ← L2.inner_def]
    have hpv := hpde v
    dsimp only [g]
    rw [inner_add_left, inner_smul_left, inner_sub_left]
    rw [inner_smul_left] at hpv
    simp only [conj_trivial] at hpv ⊢
    linarith
  have hUsp_first : ∀ i : Fin m, ∀ᵐ t ∂ν, Wkp.firstOrder 1 (U_sp i t) = u i t := fun i ↦ by
    filter_upwards [(hUsp_mem i).coeFn_toLp, hu_res i] with t ht1 ht2
    rw [ht1, hR_first (g i t), ← ht2]
  have hlap_ae : ∀ i : Fin m, ∀ᵐ t ∂ν,
      d • wkpWeakLaplacian (U_sp i t) = u' i t - h i t := fun i ↦ by
    filter_upwards [(hUsp_mem i).coeFn_toLp, hUsp_first i] with t ht_sp ht_first
    have ht_sp' : U_sp i t = R (g i t) := ht_sp
    have hpde := hR_pde (g i t)
    have hval2 : Wkp.value 2 (U_sp i t) = W1p.value (u i t) := by
      rw [← Wkp.value_firstOrder 1 (U_sp i t), ht_first]
    rw [← ht_sp'] at hpde
    have h1 : wkpWeakLaplacian (U_sp i t) = d⁻¹ • (u' i t - h i t) := by
      have h2 : W1p.value (u i t) - g i t = d⁻¹ • (u' i t - h i t) := by
        dsimp only [g]; rw [smul_sub, smul_sub]; abel
      calc wkpWeakLaplacian (U_sp i t)
          = W1p.value (u i t) - (Wkp.value 2 (U_sp i t) - wkpWeakLaplacian (U_sp i t)) := by
            rw [hval2]; abel
        _ = W1p.value (u i t) - g i t := by rw [hpde]
        _ = d⁻¹ • (u' i t - h i t) := h2
    rw [h1, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  choose u_cyl hu_cyl using fun i ↦ exists_cylLp_of_bochnerLp h𝒰 b (bochnerW1pValue (U_tm i))
  choose v_dt hv_dt using fun i ↦ exists_cylLp_of_bochnerLp h𝒰 b (bochnerW1pDeriv (U_tm i))
  refine ⟨U_sp, U_tm, u_cyl, v_dt, ?_, hUtm_der, ?_⟩
  · rw [isStrongReactionDiffusionSolution_iff]
    refine ⟨fun i ↦ ⟨(isLinearNeumannParabolicSolution_iff.mp (hsol i)).1,
        (isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.1⟩,
      hUsp_first, hUtm_val, ?_, hv_dt, htr, ?_, ?_, ?_⟩
    · intro i
      filter_upwards [hUtm_val i, hu_cyl i] with t h1 h2
      rw [← h1]; exact h2
    · intro i t ht
      have hftc := (isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.2.2.1 t ht
      rw [hftc]; congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
          (hUtm_der i)).mono fun s hs ↦ hs.symm)
    · simp_rw [isInNeumannDomain_iff]
      rw [ae_all_iff]
      intro i
      filter_upwards [(hUsp_mem i).coeFn_toLp] with t ht
      rw [ht]; exact hR_neum (g i t)
    · intro i
      filter_upwards [hUtm_der i, hlap_ae i, hF i] with t hder hlap hFi
      have heq_h : (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t +
          neumannDiffusionOp 𝒰 m d (fun j ↦ U_sp j t) i = h i t := by
        rw [neumannDiffusionOp_apply, hder, hlap]; abel
      rw [heq_h]; exact hFi
  · intro i t ht
    rcases isLinearNeumannParabolicSolution_iff.mp (hsol i) with ⟨_, _, hu'_mem, _, _⟩
    have hh_smul : MemLp (fun s ↦ d⁻¹ • h i s) 2 (volume.restrict (Ioo 0 b)) :=
      (hh i).const_smul d⁻¹
    have hgrad_id := linearNeumannParabolic_gradient_energy_identity (by decide : 1 ≤ 2) h𝒰 hb
      (inv_pos.mpr hd) hh_smul (hsol i) ht
    have hinner_eq : ∫ s in (0 : ℝ)..t, ⟪d⁻¹ • h i s, u' i s⟫_ℝ =
        d⁻¹ * ∫ s in (0 : ℝ)..t, ⟪h i s, u' i s⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ by
        rw [inner_smul_left, conj_trivial])
    rw [hinner_eq] at hgrad_id
    have hgrad_scaled : 2 * (∫ s in (0 : ℝ)..t, ‖u' i s‖ ^ 2) + d * ‖W1p.gradient (u i t)‖ ^ 2 =
        d * ‖W1p.gradient (u₀ i)‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, ⟪h i s, u' i s⟫_ℝ := by
      have hm := congrArg ((2 * d) * ·) hgrad_id
      have hd0 : d ≠ 0 := hd.ne'
      field_simp [hd0] at hm
      linarith
    have hint_t :
        ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo 0 b) volume → IntervalIntegrable f volume 0 t :=
      fun hf ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (hf.mono_set (Ioo_subset_Ioo_right ht.2))
    have hi_h : IntervalIntegrable (fun s ↦ ‖h i s‖ ^ 2) volume 0 t :=
      hint_t (hh i).norm.integrable_sq
    have hi_u' : IntervalIntegrable (fun s ↦ ‖u' i s‖ ^ 2) volume 0 t :=
      hint_t hu'_mem.norm.integrable_sq
    have hi_in : IntervalIntegrable (fun s ↦ 2 * ⟪h i s, u' i s⟫_ℝ) volume 0 t :=
      hint_t (((hh i).integrable_inner hu'_mem).const_mul 2)
    have hlap_sq : d ^ 2 * (∫ s in (0 : ℝ)..t, ‖wkpWeakLaplacian (U_sp i s)‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, (‖h i s‖ ^ 2 - 2 * ⟪h i s, u' i s⟫_ℝ + ‖u' i s‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right ht.2) (hlap_ae i)] with s hs
      have hns : ‖d • wkpWeakLaplacian (U_sp i s)‖ ^ 2 =
          d ^ 2 * ‖wkpWeakLaplacian (U_sp i s)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← hns, hs, norm_sub_rev, norm_sub_sq_real]
    rw [intervalIntegral.integral_add (hi_h.sub hi_in) hi_u',
      intervalIntegral.integral_sub hi_h hi_in, intervalIntegral.integral_const_mul] at hlap_sq
    linarith

/-- Converse parabolic regularity bridge: extracts the componentwise linear Neumann parabolic
solutions and `L²(0, b; L²(𝒰))` reaction forcings from any `IsStrongReactionDiffusionSolution`. -/
theorem exists_linear_of_isStrongReactionDiffusionSolution
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {m : ℕ}
    {F : (Fin m → ℝ) → Fin m → ℝ} {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)}
    {u : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (hstrong : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt) :
    ∃ h u' : Fin m → ℝ → SpatialL2 𝒰,
      (∀ i : Fin m, MemLp (h i) 2 (volume.restrict (Ioo (0 : ℝ) b))) ∧
      (∀ i : Fin m,
        IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i) (fun t ↦ d⁻¹ • h i t) (u i) (u' i)) ∧
      (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        (h i t : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ F (fun j ↦ (W1p.value (u j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i) ∧
      ∀ i : Fin m, ∀ t : ℝ, u' i t = (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t := by
  let _ := hb
  rcases isStrongReactionDiffusionSolution_iff.mp hstrong with
    ⟨hu_cont0, hUsp_first, _, _, _, _, hftc, hneum, hpde⟩
  let u' : Fin m → ℝ → SpatialL2 𝒰 := fun i t ↦ (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t
  let h : Fin m → ℝ → SpatialL2 𝒰 :=
    fun i t ↦ u' i t + neumannDiffusionOp 𝒰 m d (fun j ↦ U_sp j t) i
  have hh_mem : ∀ i : Fin m, MemLp (h i) 2 (volume.restrict (Ioo (0 : ℝ) b)) := fun i ↦ by
    have hu'_mem : MemLp (u' i) 2 (volume.restrict (Ioo (0 : ℝ) b)) :=
      Lp.memLp (bochnerW1pDeriv (U_tm i))
    have hlap_comp : MemLp (⇑(wkpWeakLaplacianL 𝒰 2) ∘ ⇑(U_sp i)) 2
        (volume.restrict (Ioo (0 : ℝ) b)) :=
      (wkpWeakLaplacianL 𝒰 2).comp_memLp' (Lp.memLp (U_sp i))
    have hlap_eq : (⇑(wkpWeakLaplacianL 𝒰 2) ∘ ⇑(U_sp i)) =
        fun t ↦ wkpWeakLaplacian (U_sp i t) :=
      funext fun t ↦ wkpWeakLaplacianL_apply (U_sp i t)
    rw [hlap_eq] at hlap_comp
    have heq : h i = fun t ↦ u' i t - d • wkpWeakLaplacian (U_sp i t) := by
      funext t; simp [h, sub_eq_add_neg]
    rw [heq]
    exact hu'_mem.sub (hlap_comp.const_smul d)
  refine ⟨h, u', hh_mem, fun i ↦ ?_, hpde, fun _ _ ↦ rfl⟩
  rw [isLinearNeumannParabolicSolution_iff]
  refine ⟨(hu_cont0 i).1, (hu_cont0 i).2, Lp.memLp (bochnerW1pDeriv (U_tm i)), hftc i, ?_⟩
  filter_upwards [hUsp_first i, hneum] with t ht_first ht_neum v
  have hgreen := neumannCompatibleW2p_inner_gradient_eq_dim2 h𝒰
    (isInNeumannDomain_iff.mp ht_neum i) v
  rw [ht_first] at hgreen
  rw [hgreen]
  dsimp only [h]
  rw [neumannDiffusionOp_apply, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hd.ne', one_smul,
    inner_add_left, inner_smul_left, inner_neg_left, conj_trivial]

/-- Component uniqueness of strong solution witnesses: any two strong solutions whose `H¹(𝒰)`
trajectories agree on `Icc 0 b` have identical `(U_sp, U_tm, u_cyl, v_dt)` classes. -/
theorem eq_of_isStrongReactionDiffusionSolution_of_eqOn
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b d₁ d₂ : ℝ} {m : ℕ}
    {F₁ F₂ : (Fin m → ℝ) → Fin m → ℝ} {u₀₁ u₀₂ : Fin m → W1p volume 𝒰 2}
    {U_sp₁ U_sp₂ : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm₁ U_tm₂ : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl₁ v_dt₁ u_cyl₂ v_dt₂ : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (h₁ : IsStrongReactionDiffusionSolution 𝒰 b m d₁ F₁ u₀₁ U_sp₁ U_tm₁ u₁ u_cyl₁ v_dt₁)
    (h₂ : IsStrongReactionDiffusionSolution 𝒰 b m d₂ F₂ u₀₂ U_sp₂ U_tm₂ u₂ u_cyl₂ v_dt₂)
    (heq : ∀ i : Fin m, EqOn (u₁ i) (u₂ i) (Icc 0 b)) :
    U_sp₁ = U_sp₂ ∧ U_tm₁ = U_tm₂ ∧ u_cyl₁ = u_cyl₂ ∧ v_dt₁ = v_dt₂ := by
  rcases isStrongReactionDiffusionSolution_iff.mp h₁ with ⟨_, hsp₁, htm₁, hcyl₁, hvdt₁, _, _, _, _⟩
  rcases isStrongReactionDiffusionSolution_iff.mp h₂ with ⟨_, hsp₂, htm₂, hcyl₂, hvdt₂, _, _, _, _⟩
  have hsp : U_sp₁ = U_sp₂ := funext fun i ↦ Lp.ext <| by
    filter_upwards [hsp₁ i, hsp₂ i, ae_restrict_mem measurableSet_Ioo] with t ht₁ ht₂ ht
    exact Wkp.ext 2 (by
      rw [← Wkp.value_firstOrder 1, ← Wkp.value_firstOrder 1, ht₁, ht₂,
        heq i (Ioo_subset_Icc_self ht)])
  have htm : U_tm₁ = U_tm₂ := funext fun i ↦ by
    have hval : bochnerW1pValue (U_tm₁ i) = bochnerW1pValue (U_tm₂ i) := Lp.ext <| by
      filter_upwards [htm₁ i, htm₂ i, ae_restrict_mem measurableSet_Ioo] with t ht₁ ht₂ ht
      rw [ht₁, ht₂, heq i (Ioo_subset_Icc_self ht)]
    rw [bochnerW1pValue_def, bochnerW1pValue_def] at hval; exact TauCeti.WeakDerivStep.ext hval
  have hcyl : u_cyl₁ = u_cyl₂ := funext fun i ↦ Lp.ext <| ae_eq_parabolicCylinderMeasure_of_slice_ae
    (Lp.aestronglyMeasurable (u_cyl₁ i)) (Lp.aestronglyMeasurable (u_cyl₂ i)) <| by
      filter_upwards [hcyl₁ i, hcyl₂ i, ae_restrict_mem measurableSet_Ioo] with t ht₁ ht₂ ht
      exact ht₁.symm.trans (by rw [heq i (Ioo_subset_Icc_self ht)]; exact ht₂)
  have hvdt : v_dt₁ = v_dt₂ := funext fun i ↦ Lp.ext <| ae_eq_parabolicCylinderMeasure_of_slice_ae
    (Lp.aestronglyMeasurable (v_dt₁ i)) (Lp.aestronglyMeasurable (v_dt₂ i)) <| by
      filter_upwards [hvdt₁ i, hvdt₂ i] with t ht₁ ht₂; rw [htm] at ht₁; exact ht₁.symm.trans ht₂
  exact ⟨hsp, htm, hcyl, hvdt⟩

private lemma w1p_const_eq_smul_one {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))] (c : ℝ) :
    (W1p.const c : W1p volume 𝒰 2) = c • (W1p.const 1 : W1p volume 𝒰 2) := by
  refine W1p.ext_value (Lp.ext ?_)
  have hsmul : W1p.value (c • (W1p.const 1 : W1p volume 𝒰 2)) =
      c • W1p.value (W1p.const 1 : W1p volume 𝒰 2) := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  rw [W1p.value_const, hsmul, W1p.value_const]
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c,
    Lp.coeFn_smul c (Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, Function.const_apply, smul_eq_mul, mul_one]

/-- Every non-negative-time `C¹` solution `y : ℝ → Fin m → ℝ` of the spatially homogeneous ODE
`y'(t) = F(y(t))` lifts to a `IsGlobalStrongReactionDiffusionSolution` `u i t = W1p.const (y t i)`
with initial state `fun i ↦ Wkp.firstOrder 1 (wkpConst h𝒰.isBounded 2 (y₀ i))`. -/
theorem isGlobalStrongReactionDiffusionSolution_of_hasDerivAt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {d : ℝ} (hd : 0 < d)
    {m : ℕ} (F : (Fin m → ℝ) → Fin m → ℝ) (y₀ : Fin m → ℝ) (y : ℝ → Fin m → ℝ) (hy0 : y 0 = y₀)
    (hy_cont : ∀ i : Fin m, Continuous (fun t ↦ y t i))
    (hF_cont : ∀ i : Fin m, ContinuousOn (fun t ↦ F (y t) i) (Ici 0))
    (hy_deriv : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin m, HasDerivAt (fun s ↦ y s i) (F (y t) i) t) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    IsGlobalStrongReactionDiffusionSolution 𝒰 m d F
      (fun i ↦ Wkp.firstOrder 1 (wkpConst h𝒰.isBounded 2 (y₀ i)))
      (fun i t ↦ W1p.const (y t i)) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let oneL2 : SpatialL2 𝒰 := Lp.const 2 μ 1
  have hu0_eq : ∀ i : Fin m,
      Wkp.firstOrder 1 (wkpConst h𝒰.isBounded 2 (y₀ i)) = W1p.const (y₀ i) := fun i ↦
    W1p.ext_value (Lp.ext <| by
      rw [Wkp.value_firstOrder 1, W1p.value_const]
      exact (wkpConst_value_ae h𝒰.isBounded 2 (y₀ i)).trans (Lp.coeFn_const 2 μ (y₀ i)).symm)
  rw [isGlobalStrongReactionDiffusionSolution_iff]; intro b hb
  let h : Fin m → ℝ → SpatialL2 𝒰 := fun i t ↦ F (y t) i • oneL2
  have hh_cont : ∀ i : Fin m, ContinuousOn (h i) (Icc 0 b) :=
    fun i ↦ ((hF_cont i).mono Icc_subset_Ici_self).smul continuousOn_const
  have hh_mem : ∀ i : Fin m, MemLp (h i) 2 (volume.restrict (Ioo 0 b)) := fun i ↦
    (hh_cont i).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hsol : ∀ i : Fin m, IsLinearNeumannParabolicSolution 𝒰 b d⁻¹
      (Wkp.firstOrder 1 (wkpConst h𝒰.isBounded 2 (y₀ i)))
      (fun t ↦ d⁻¹ • h i t) (fun t ↦ W1p.const (y t i)) (h i) := fun i ↦ by
    refine isLinearNeumannParabolicSolution_iff.mpr ⟨?_, by rw [hu0_eq i, hy0], hh_mem i, ?_, ?_⟩
    · rw [show (fun t ↦ (W1p.const (y t i) : W1p volume 𝒰 2)) =
        fun t ↦ y t i • (W1p.const 1 : W1p volume 𝒰 2) from funext fun t ↦
          w1p_const_eq_smul_one (y t i)]
      exact ((hy_cont i).smul continuous_const).continuousOn
    · intro t ht
      have hftc_scalar : ∫ s in (0 : ℝ)..t, F (y s) i = y t i - y₀ i := by
        rw [← congrFun hy0 i]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ y s i) (fun s hs ↦ ?_)
          (((hF_cont i).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
        rw [uIcc_of_le ht.1] at hs; exact hy_deriv s hs.1 i
      have hint_vec : ∫ s in (0 : ℝ)..t, h i s = (y t i - y₀ i) • oneL2 := by
        change ∫ s in (0 : ℝ)..t, F (y s) i • oneL2 = _
        rw [intervalIntegral.integral_smul_const, hftc_scalar]
      have hval_smul : ∀ c : ℝ, W1p.value (W1p.const c : W1p volume 𝒰 2) = c • oneL2 := fun c ↦ by
        rw [w1p_const_eq_smul_one c, ← W1p.valueL_apply, map_smul, W1p.valueL_apply,
          W1p.value_const]
      rw [hu0_eq i, hint_vec, hval_smul (y t i), hval_smul (y₀ i), sub_smul, add_sub_cancel]
    · exact .of_forall fun t v ↦ by
        rw [W1p.gradient_const, inner_zero_left, add_zero, real_inner_smul_left (h i t)]
  have hF_ae : ∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (h i t : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
        fun x ↦ F (fun j ↦ (W1p.value (W1p.const (y t j) : W1p volume 𝒰 2) : _ → ℝ) x) i :=
    fun i ↦ .of_forall fun t ↦ by
      have hj_ae : ∀ᵐ x ∂μ, ∀ j : Fin m,
          (W1p.value (W1p.const (y t j) : W1p volume 𝒰 2) : _ → ℝ) x = y t j := by
        rw [ae_all_iff]; intro j; rw [W1p.value_const]; exact Lp.coeFn_const 2 μ (y t j)
      have hh_ae : (h i t : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun _ ↦ F (y t) i := by
        filter_upwards [Lp.coeFn_smul (F (y t) i) oneL2, Lp.coeFn_const 2 μ (1 : ℝ)] with x hx1 hx2
        dsimp only [h] at hx1 ⊢
        rw [hx1, Pi.smul_apply, hx2, Function.const_apply, smul_eq_mul, mul_one]
      filter_upwards [hh_ae, hj_ae] with x hx1 hx2
      rw [hx1, show (fun j ↦ (W1p.value (W1p.const (y t j) : W1p volume 𝒰 2) : _ → ℝ) x) = y t
        from funext hx2]
  obtain ⟨U_sp, U_tm, u_cyl, v_dt, hstrong, _, _⟩ :=
    exists_isStrongReactionDiffusionSolution_of_linear h𝒰 hb hd F _ hh_mem hsol hF_ae
  exact ⟨U_sp, U_tm, u_cyl, v_dt, hstrong⟩

/-- Any spatially homogeneous equilibrium `eqPt` (`F eqPt = 0`) defines a constant stationary
`IsGlobalStrongReactionDiffusionSolution`. -/
theorem isGlobalStrongReactionDiffusionSolution_const {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) {d : ℝ} (hd : 0 < d) {m : ℕ}
    (F : (Fin m → ℝ) → Fin m → ℝ) (eqPt : Fin m → ℝ) (heqPt : F eqPt = 0) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    IsGlobalStrongReactionDiffusionSolution 𝒰 m d F
      (fun i ↦ Wkp.firstOrder 1 (wkpConst h𝒰.isBounded 2 (eqPt i)))
      (fun i _ ↦ W1p.const (eqPt i)) :=
  isGlobalStrongReactionDiffusionSolution_of_hasDerivAt h𝒰 hd F eqPt (fun _ ↦ eqPt) rfl
    (fun _ ↦ continuous_const) (fun _ ↦ continuousOn_const) fun t _ i ↦ by
      rw [heqPt, Pi.zero_apply]; exact hasDerivAt_const t (eqPt i)

end Papers.arxiv_2405_15532
