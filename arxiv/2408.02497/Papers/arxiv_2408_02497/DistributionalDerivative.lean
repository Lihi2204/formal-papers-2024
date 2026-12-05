module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan-Esteban Suarez Cardona, Shashank
   Reddy, Michael Hecht, "Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial
   Differential Equations with Finite Shock-Type Discontinuities", arXiv:2408.02497 (v1),
   https://arxiv.org/abs/2408.02497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02497/README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
public import TauCeti.Analysis.Distribution.SmulLeft
public import Papers.arxiv_2408_02497.PolynomialHSM
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Hybrid Surrogate Models: Bounded Variation Membership and Distributional Derivatives

This module establishes bounded-variation and jump-space membership for hypergraph Heaviside
functions, multivariate polynomials, and Hybrid Surrogate Models on $\mathcal{B} = \Omega \times
(0, T)$, proves the 1D temporal and 2D space-time distributional derivative formulas for $H_s$,
and develops the canonical BV directional-derivative pairing against smooth test profiles via
polar decomposition and smooth compact-exhaustion cutoffs.

## Main declarations

* `Papers.arxiv_2408_02497.heavisideShock_memBV`, `heavisideSum_memBV`, `contDiff_memBV`,
  `evalPoly_memBV`: membership in `TauCeti.MemBV` on $\mathcal{B}$ for $C^1$ shock Heaviside
  functions, multi-shock linear combinations, $C^1$ functions, and multivariate polynomials.
* `Papers.arxiv_2408_02497.hsmSpace_subset_memJumpSpaceWith`, `hsmEval_memJumpSpace`:
  inclusion $\Psi_\theta(\mathcal{B}) \subseteq M_l(\mathcal{B}) \subseteq BV(\mathcal{B})$.
* `Papers.arxiv_2408_02497.heavisideTimeDist`, `lineDeriv_heavisideTimeDist_apply`,
  `lineDeriv_heavisideTimeDist_eq_neg_delta`: temporal slice distribution $F_x \in
  \mathcal{D}'((0, T))$ and its distributional derivative $-\delta_{s(x)}$.
* `Papers.arxiv_2408_02497.heavisideDist`, `lineDeriv_time_heavisideDist_apply`,
  `lineDeriv_space_heavisideDist_apply`, `lineDeriv_space_heavisideDist_eq_neg_smulLeft`,
  `lineDeriv_transport_heavisideDist_apply`: space-time Heaviside distribution and the relation
  $\partial_x H_s = -(\partial_x s)\,\partial_t H_s$.
* `Papers.arxiv_2408_02497.bvLineDerivPairing`, `bvLineDerivPairing_testFunction`,
  `bvLineDerivPairing_add`, `bvLineDerivPairing_smul`, `bvLineDerivPairing_contDiff`,
  `bvLineDerivPairing_heavisideShock_transport`: canonical BV directional-derivative pairing
  against smooth functions and its linearity, integration-by-parts, and Rankine–Hugoniot jump
  evaluation.

## Source correspondence

* `Main.tex`, lines 200–210 (`BV(\mathcal{B})` and
  $M_l(\mathcal{B})$ membership of $H_{s_i}$).
* `Main.tex`, lines 260–268 (`\label{def:HSM_space}`,
  $\Psi_\theta(\mathcal{B}) \subseteq M_l(\mathcal{B})$).
* `Main.tex`, lines 270–302.

## Formalization Notes

* With $H_s(x, t) = \mathbf{1}_{\{t \le s(x)\}}$ in `\eqref{eq:HS}`, `Lemma 1(i)` (`\label{L1}`,
  line 281) omits the minus sign in $F'[\phi(x, \cdot)] = -\phi(x, s(x))$ and $\partial_t H_s =
  -\delta_{s(x)}$, which the authors restore on line 299.
* `Lemma 1(ii)` (`\label{L2}`, line 286) omits the minus sign in $\partial_x H_s =
  -(\partial_x s)\,\partial_t H_s$; moreover, the identity holds for every $s \in
  C^1([-1, 1]; [0, T])$ without requiring $s$ to be invertible.
-/

public section

namespace Papers.arxiv_2408_02497

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff RealInnerProductSpace

/-! ### Measure-preserving coordinate splittings and shock regularity helpers -/

private lemma norm_euclideanSingle_one {k : ℕ} (j : Fin k) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).1 j

private lemma volume_openCube_lt_top (d : ℕ) :
    volume (openCube d : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
  lt_of_le_of_lt (measure_mono (openCube_subset_closedCube d))
    (isCompact_closedCube d).measure_lt_top

private lemma volume_spaceTimeBox_lt_top (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (spaceTimeBox d T : Set (EuclideanSpace ℝ (Fin (d + 1)))) < ⊤ :=
  lt_of_le_of_lt (measure_mono (spaceTimeBox_subset_closedSpaceTimeBox d T))
    (isCompact_closedSpaceTimeBox d hT).measure_lt_top

private noncomputable def spaceTimeMeasEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := spaceTimePoint p.1 p.2
  invFun z := (spaceProj d z, timeProj d z)
  left_inv p := by simp
  right_inv z := by simp
  measurable_toFun := continuous_spaceTimePoint.measurable
  measurable_invFun :=
    (spaceProj d).continuous.measurable.prodMk (timeProj d).continuous.measurable

private lemma measurePreserving_spaceTimeMeasEquiv (d : ℕ) :
    MeasurePreserving (spaceTimeMeasEquiv d) volume volume := by
  have hswap : MeasurePreserving Prod.swap
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hprod : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (WithLp.ofLp p.1, p.2))
      volume ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin d)).prod (MeasurePreserving.id (volume : Measure ℝ))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)))
      (volume : Measure (Fin (d + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ))
        (Fin.last d)).symm
  convert ((PiLp.volume_preserving_toLp (Fin (d + 1))).comp h2).comp (hswap.comp hprod) using 1
  ext ⟨x, t⟩ j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
    simp [spaceTimeMeasEquiv, MeasurableEquiv.piFinSuccAbove]

private lemma point1D_eq_smul (r : ℝ) :
    point1D r = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp [point1D_def]

private lemma contDiff_point1D {n : WithTop ℕ∞} : ContDiff ℝ n point1D := by
  rw [show point1D = fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
    funext point1D_eq_smul]
  exact contDiff_id.smul contDiff_const

private lemma point1D_mem_openCube {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    point1D x ∈ (openCube 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [SetLike.mem_coe, mem_openCube_iff]
  intro i; fin_cases i; simpa using hx

private noncomputable def point1DMeasEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) where
  toFun := point1D
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp [point1D_def]
  measurable_toFun := (contDiff_point1D (n := 0)).continuous.measurable
  measurable_invFun :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable

private lemma measurePreserving_point1DMeasEquiv :
    MeasurePreserving point1DMeasEquiv volume volume :=
  (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).symm point1DMeasEquiv.symm

private lemma setIntegral_openCube_one (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in (openCube 1 : Set (EuclideanSpace ℝ (Fin 1))), g x =
      ∫ r in Ioo (-1 : ℝ) 1, g (point1D r) := by
  have hpre : point1DMeasEquiv ⁻¹' (openCube 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      Ioo (-1 : ℝ) 1 := by
    ext r
    change point1D r ∈ openCube 1 ↔ r ∈ Ioo (-1 : ℝ) 1
    simp [mem_openCube_iff, Fin.forall_fin_one]
  rw [← hpre]
  exact (measurePreserving_point1DMeasEquiv.setIntegral_preimage_emb
    point1DMeasEquiv.measurableEmbedding g (openCube 1 : Set _)).symm

private def piSplitAtMeasEquiv {d : ℕ} (i : Fin d) :
    (Fin d → ℝ) ≃ᵐ ℝ × ({j : Fin d // j ≠ i} → ℝ) where
  toEquiv := Equiv.piSplitAt i (fun _ : Fin d ↦ ℝ)
  measurable_toFun :=
    (measurable_pi_apply i).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [Equiv.piSplitAt] using measurable_fst
    · let idx : {k : Fin d // k ≠ i} := ⟨j, hj⟩
      have hm : Measurable (fun p : ℝ × ({k : Fin d // k ≠ i} → ℝ) ↦ p.2 idx) :=
        (measurable_pi_apply idx).comp measurable_snd
      convert hm using 1
      ext p; simp [Equiv.piSplitAt, hj, idx]

private noncomputable def sliceCoordEquiv {d : ℕ} (i : Fin d) :
    ℝ × ({j : Fin d // j ≠ i} → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (piSplitAtMeasEquiv i).symm.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ))

private lemma sliceCoordEquiv_apply_self {d : ℕ} (i : Fin d)
    (p : ℝ × ({j : Fin d // j ≠ i} → ℝ)) : sliceCoordEquiv i p i = p.1 := by
  simp [sliceCoordEquiv, piSplitAtMeasEquiv, Equiv.piSplitAt]

private lemma sliceCoordEquiv_apply_ne {d : ℕ} (i : Fin d)
    (p : ℝ × ({j : Fin d // j ≠ i} → ℝ)) {j : Fin d} (hj : j ≠ i) :
    sliceCoordEquiv i p j = p.2 ⟨j, hj⟩ := by
  simp [sliceCoordEquiv, piSplitAtMeasEquiv, Equiv.piSplitAt, hj]

private lemma sliceCoordEquiv_add_left {d : ℕ} (i : Fin d) (r u : ℝ)
    (y : {j : Fin d // j ≠ i} → ℝ) :
    sliceCoordEquiv i (r + u, y) =
      sliceCoordEquiv i (r, y) + u • EuclideanSpace.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [sliceCoordEquiv_apply_self]
  · simp [sliceCoordEquiv_apply_ne i _ hj, hj]

private lemma measurePreserving_sliceCoordEquiv {d : ℕ} (i : Fin d) :
    MeasurePreserving (sliceCoordEquiv i) volume volume := by
  have he : MeasurePreserving (piSplitAtMeasEquiv i)
      (volume : Measure (Fin d → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ({j : Fin d // j ≠ i} → ℝ))) := by
    change MeasurePreserving (Equiv.piSplitAt i fun _ : Fin d ↦ ℝ) _ _
    simpa [volume_pi] using
      TauCeti.measurePreserving_piSplitAt (fun _ : Fin d ↦ (volume : Measure ℝ)) i
  rw [← MeasureTheory.Measure.volume_eq_prod] at he
  convert (PiLp.volume_preserving_toLp (Fin d)).comp (he.symm (piSplitAtMeasEquiv i)) using 1
  ext p; rfl

private lemma uniqueDiffOn_closedCube (d : ℕ) : UniqueDiffOn ℝ (closedCube d) := by
  have hconv : Convex ℝ (closedCube d) := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_closedCube_iff]
    exact fun i ↦ convex_Icc (-1 : ℝ) 1 (mem_closedCube_iff.mp hx i)
      (mem_closedCube_iff.mp hy i) ha hb hab
  refine uniqueDiffOn_convex hconv ⟨0, interior_maximal (openCube_subset_closedCube d)
    (openCube d).isOpen ?_⟩
  rw [SetLike.mem_coe, mem_openCube_iff]
  exact fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma differentiableAt_of_isShockSurface {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openCube d) :
    DifferentiableAt ℝ s x := by
  rw [isShockSurface_iff] at hs
  have hmem : closedCube d ∈ 𝓝 x :=
    Filter.mem_of_superset ((openCube d).isOpen.mem_nhds hx) (openCube_subset_closedCube d)
  exact (hs.1.contDiffAt hmem).differentiableAt one_ne_zero

private lemma continuousOn_fderiv_of_isShockSurface {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s) :
    ContinuousOn (fderiv ℝ s) (openCube d) := by
  rw [isShockSurface_iff] at hs
  exact (hs.1.mono (openCube_subset_closedCube d)).continuousOn_fderiv_of_isOpen
    (openCube d).isOpen le_rfl

private lemma exists_norm_fderiv_le_of_isShockSurface {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ openCube d, ‖fderiv ℝ s x‖ ≤ M := by
  rw [isShockSurface_iff] at hs
  obtain ⟨M, hM⟩ := (isCompact_closedCube d).exists_bound_of_continuousOn
    (hs.1.continuousOn_fderivWithin (uniqueDiffOn_closedCube d) le_rfl)
  refine ⟨max M 0, le_max_right M 0, fun x hx ↦ ?_⟩
  have hmem : closedCube d ∈ 𝓝 x :=
    Filter.mem_of_superset ((openCube d).isOpen.mem_nhds hx) (openCube_subset_closedCube d)
  rw [← fderivWithin_of_mem_nhds hmem]
  exact (hM x (openCube_subset_closedCube d hx)).trans (le_max_left M 0)

private lemma measurableSet_subDomainMinus_of_isShockSurface {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s) :
    MeasurableSet (subDomainMinus d T s) := by
  rw [isShockSurface_iff] at hs
  have hcl_fun : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
      timeProj d z - s (spaceProj d z)) (closedSpaceTimeBox d T) :=
    (timeProj d).continuous.continuousOn.sub
      (hs.1.continuousOn.comp (spaceProj d).continuous.continuousOn fun _ hz ↦
        (mem_closedSpaceTimeBox_iff.mp hz).1)
  have hcl : IsClosed ({z ∈ closedSpaceTimeBox d T |
      timeProj d z - s (spaceProj d z) ∈ Iic (0 : ℝ)}) :=
    hcl_fun.preimage_isClosed_of_isClosed (isClosed_closedSpaceTimeBox d T) isClosed_Iic
  have heq : subDomainMinus d T s = (spaceTimeBox d T : Set _) ∩
      {z ∈ closedSpaceTimeBox d T | timeProj d z - s (spaceProj d z) ∈ Iic (0 : ℝ)} := by
    ext z
    simp only [mem_subDomainMinus_iff, mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq, mem_Iic,
      sub_nonpos]
    exact ⟨fun ⟨hz, hle⟩ ↦ ⟨hz, spaceTimeBox_subset_closedSpaceTimeBox d T hz, hle⟩,
      fun ⟨hz, _, hle⟩ ↦ ⟨hz, hle⟩⟩
  rw [heq]
  exact (spaceTimeBox d T).isOpen.measurableSet.inter hcl.measurableSet

private lemma eqOn_indicator_subDomainMinus_heavisideShock {d : ℕ} (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    EqOn ((subDomainMinus d T s).indicator 1) (heavisideShock s) (spaceTimeBox d T) := by
  intro z hz
  by_cases hle : timeProj d z ≤ s (spaceProj d z)
  · simp [mem_subDomainMinus_iff.mpr ⟨hz, hle⟩, heavisideShock_of_le hle]
  · have hm : z ∉ subDomainMinus d T s := fun h ↦ hle (mem_subDomainMinus_iff.mp h).2
    simp [hm, heavisideShock_of_gt (lt_of_not_ge hle)]

/-! ### Space-time integration-by-parts identities on `heavisideShock` -/

private lemma integral_mul_heavisideShock_eq_setIntegral_intervalIntegral {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hf_cont : Continuous f)
    (hf_cpt : HasCompactSupport f) (hf_ts : tsupport f ⊆ spaceTimeBox d T) :
    ∫ z, f z * heavisideShock s z =
      ∫ x in (openCube d : Set _), ∫ t in (0 : ℝ)..s x, f (spaceTimePoint x t) := by
  have hS_meas : MeasurableSet (subDomainMinus d T s) :=
    measurableSet_subDomainMinus_of_isShockSurface hs
  have hind_eq : (fun z ↦ f z * heavisideShock s z) = (subDomainMinus d T s).indicator f := by
    ext z
    by_cases hz : z ∈ spaceTimeBox d T
    · rw [← eqOn_indicator_subDomainMinus_heavisideShock T s hz]
      by_cases hm : z ∈ subDomainMinus d T s <;> simp [hm]
    · have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hf_ts h)
      have hm : z ∉ subDomainMinus d T s := fun h ↦ hz (mem_subDomainMinus_iff.mp h).1
      simp [hfz, hm]
  rw [hind_eq]
  have hf_int : Integrable ((subDomainMinus d T s).indicator f) volume :=
    (hf_cont.integrable_of_hasCompactSupport hf_cpt).indicator hS_meas
  have hcomp_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (subDomainMinus d T s).indicator f (spaceTimePoint p.1 p.2)) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (measurePreserving_spaceTimeMeasEquiv d).integrable_comp_of_integrable hf_int
  rw [← (measurePreserving_spaceTimeMeasEquiv d).integral_comp'
    ((subDomainMinus d T s).indicator f)]
  change ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      (subDomainMinus d T s).indicator f (spaceTimePoint p.1 p.2) = _
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hcomp_int,
    ← MeasureTheory.integral_indicator (openCube d).isOpen.measurableSet]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ (openCube d : Set _)
  · simp only [indicator_of_mem hx]
    have hsx : s x ∈ Icc 0 T :=
      (isShockSurface_iff.mp hs).2 (openCube_subset_closedCube d hx)
    rw [intervalIntegral.integral_of_le hsx.1,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ s x := by rw [ae_iff]; simp
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with t ht
    by_cases hle0 : t ≤ 0
    · have hm1 : spaceTimePoint x t ∉ subDomainMinus d T s := fun h ↦
        not_lt_of_ge hle0
          (spaceTimePoint_mem_spaceTimeBox_iff.mp (mem_subDomainMinus_iff.mp h).1).2.1
      have hm2 : t ∉ Ioc 0 (s x) := fun h ↦ not_lt_of_ge hle0 h.1
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
    · push Not at hle0
      by_cases hles : t ≤ s x
      · have hlt_T : t < T := lt_of_lt_of_le (lt_of_le_of_ne hles ht) hsx.2
        have hbox : spaceTimePoint x t ∈ spaceTimeBox d T :=
          spaceTimePoint_mem_spaceTimeBox_iff.mpr ⟨hx, hle0, hlt_T⟩
        have hm1 : spaceTimePoint x t ∈ subDomainMinus d T s :=
          mem_subDomainMinus_iff.mpr ⟨hbox, by simpa using hles⟩
        have hm2 : t ∈ Ioc 0 (s x) := ⟨hle0, hles⟩
        rw [indicator_of_mem hm1, indicator_of_mem hm2]
      · push Not at hles
        have hm1 : spaceTimePoint x t ∉ subDomainMinus d T s := fun h ↦
          not_lt_of_ge (by simpa using (mem_subDomainMinus_iff.mp h).2) hles
        have hm2 : t ∉ Ioc 0 (s x) := fun h ↦ not_lt_of_ge h.2 hles
        rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
  · rw [indicator_of_notMem hx]
    have h0 : (fun t : ℝ ↦ (subDomainMinus d T s).indicator f (spaceTimePoint x t)) = 0 := by
      ext t
      exact indicator_of_notMem (fun h ↦
        hx (spaceTimePoint_mem_spaceTimeBox_iff.mp (mem_subDomainMinus_iff.mp h).1).1) f
    simp [h0]

private lemma integral_lineDeriv_last_mul_heavisideShock {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s)
    (ψ : 𝓓(spaceTimeBox d T, ℝ)) :
    ∫ z, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z
        (EuclideanSpace.single (Fin.last d) 1) * heavisideShock s z =
      ∫ x in (openCube d : Set _), ψ (spaceTimePoint x (s x)) := by
  let ψ' : 𝓓(spaceTimeBox d T, ℝ) :=
    TestFunction.lineDerivCLM ℝ (EuclideanSpace.single (Fin.last d) 1) ψ
  have hψ'_eq : ∀ z, (ψ' : _ → ℝ) z =
      lineDeriv ℝ (ψ : _ → ℝ) z (EuclideanSpace.single (Fin.last d) 1) :=
    fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  simp_rw [← hψ'_eq]
  rw [integral_mul_heavisideShock_eq_setIntegral_intervalIntegral hs ψ'.continuous
    ψ'.hasCompactSupport ψ'.tsupport_subset]
  refine MeasureTheory.setIntegral_congr_fun (openCube d).isOpen.measurableSet fun x _ ↦ ?_
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (s x),
      HasDerivAt (fun τ ↦ (ψ : _ → ℝ) (spaceTimePoint x τ)) (ψ' (spaceTimePoint x t)) t := by
    intro t _
    have hpt : HasDerivAt (fun τ : ℝ ↦ spaceTimePoint x τ)
        (EuclideanSpace.single (Fin.last d) 1) t := by
      have heq : (fun τ : ℝ ↦ spaceTimePoint x τ) =
          fun τ : ℝ ↦ spaceTimePoint x 0 + τ • EuclideanSpace.single (Fin.last d) 1 := by
        ext τ j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (Fin.last d) (1 : ℝ))).const_add (spaceTimePoint x 0)
    have hdiff : DifferentiableAt ℝ (ψ : _ → ℝ) (spaceTimePoint x t) :=
      ψ.contDiff.contDiffAt.differentiableAt (by simp)
    rw [hψ'_eq, hdiff.lineDeriv_eq_fderiv]
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hpt
  have hint : IntervalIntegrable (fun τ ↦ ψ' (spaceTimePoint x τ)) volume 0 (s x) :=
    (ψ'.continuous.comp (continuous_spaceTimePoint.comp
      (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (s x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hψ0 : (ψ : _ → ℝ) (spaceTimePoint x 0) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (by simp : spaceTimePoint x 0 ∉ spaceTimeBox d T)
      (ψ.tsupport_subset h)
  simp [hψ0]

private lemma continuousOn_intervalIntegral_shock {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg_cont : Continuous g)
    (hg_cpt : HasCompactSupport g) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..s x, g (spaceTimePoint x t)) (openCube d) := by
  obtain ⟨B, hB⟩ := hg_cpt.exists_bound_of_continuous hg_cont
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hs_cont : ContinuousAt s x₀ :=
    ((isShockSurface_iff.mp hs).1.contDiffAt
      (Filter.mem_of_superset ((openCube d).isOpen.mem_nhds hx₀)
        (openCube_subset_closedCube d))).continuousAt
  have h1 : ContinuousAt (fun x ↦ ∫ t in (0 : ℝ)..s x₀, g (spaceTimePoint x t)) x₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ max B 0)
      (Filter.Eventually.of_forall fun _ ↦ (hg_cont.comp (continuous_spaceTimePoint.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun t _ ↦
        (hB (spaceTimePoint x t)).trans (le_max_left B 0))
      intervalIntegrable_const ?_
    exact Filter.Eventually.of_forall fun t _ ↦ hg_cont.continuousAt.comp
      (continuous_spaceTimePoint.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
  have h2 : Tendsto (fun x ↦ ∫ t in s x₀..s x, g (spaceTimePoint x t)) (𝓝 x₀) (𝓝 0) := by
    refine squeeze_zero_norm
      (fun x ↦ intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
        (hB (spaceTimePoint x t)).trans (le_max_left B 0)) ?_
    have ht0 : Tendsto (fun x ↦ max B 0 * ‖s x - s x₀‖) (𝓝 x₀) (𝓝 (max B 0 * ‖s x₀ - s x₀‖)) :=
      ((hs_cont.sub (continuousAt_const (y := s x₀))).norm.const_mul (max B 0)).tendsto
    simpa [Real.norm_eq_abs] using ht0
  have heq : (fun x ↦ ∫ t in (0 : ℝ)..s x, g (spaceTimePoint x t)) =
      fun x ↦ (∫ t in (0 : ℝ)..s x₀, g (spaceTimePoint x t)) +
        ∫ t in s x₀..s x, g (spaceTimePoint x t) := by
    ext x
    have hi : ∀ a b, IntervalIntegrable (fun t ↦ g (spaceTimePoint x t)) volume a b := fun a b ↦
      (hg_cont.comp (continuous_spaceTimePoint.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable a b
    exact (intervalIntegral.integral_add_adjacent_intervals (hi 0 (s x₀)) (hi (s x₀) (s x))).symm
  rw [heq, ContinuousAt]
  simpa using h1.tendsto.add h2

private lemma hasDerivAt_intervalIntegral_shock {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s) (i : Fin d)
    (ψ : 𝓓(spaceTimeBox d T, ℝ)) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ openCube d) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ t in (0 : ℝ)..s (x₀ + u • EuclideanSpace.single i 1),
        (ψ : _ → ℝ) (spaceTimePoint (x₀ + u • EuclideanSpace.single i 1) t))
      ((∫ t in (0 : ℝ)..s x₀,
          lineDeriv ℝ (ψ : _ → ℝ) (spaceTimePoint x₀ t) (EuclideanSpace.single i.castSucc 1)) +
        ψ (spaceTimePoint x₀ (s x₀)) * lineDeriv ℝ s x₀ (EuclideanSpace.single i 1)) 0 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let eic : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i.castSucc 1
  let ψ' : 𝓓(spaceTimeBox d T, ℝ) := TestFunction.lineDerivCLM ℝ eic ψ
  have hψ'_eq : ∀ z, (ψ' : _ → ℝ) z = lineDeriv ℝ (ψ : _ → ℝ) z eic :=
    fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  let F : ℝ → ℝ → ℝ := fun t u ↦ (ψ : _ → ℝ) (spaceTimePoint (x₀ + u • ei) t)
  let Ft : ℝ → ℝ → ℝ := fun t u ↦ (ψ' : _ → ℝ) (spaceTimePoint (x₀ + u • ei) t)
  have hpt_cont : Continuous (fun p : ℝ × ℝ ↦ spaceTimePoint (x₀ + p.2 • ei) p.1) :=
    continuous_spaceTimePoint.comp
      ((continuous_const.add (continuous_snd.smul continuous_const)).prodMk continuous_fst)
  have hF_cont : Continuous (Function.uncurry F) := ψ.continuous.comp hpt_cont
  have hFt_cont : Continuous (Function.uncurry Ft) := ψ'.continuous.comp hpt_cont
  have hslice_deriv : ∀ t u : ℝ, HasDerivAt (fun r ↦ F t r) (Ft t u) u := by
    intro t u
    have hpt : HasDerivAt (fun r : ℝ ↦ spaceTimePoint (x₀ + r • ei) t) eic u := by
      have heq : (fun r : ℝ ↦ spaceTimePoint (x₀ + r • ei) t) =
          fun r : ℝ ↦ spaceTimePoint x₀ t + r • eic := by
        ext r j
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [ei, eic, Fin.castSucc_inj]
      rw [heq]
      simpa using ((hasDerivAt_id u).smul_const eic).const_add (spaceTimePoint x₀ t)
    have hdiff : DifferentiableAt ℝ (ψ : _ → ℝ) (spaceTimePoint (x₀ + u • ei) t) :=
      ψ.contDiff.contDiffAt.differentiableAt (by simp)
    change HasDerivAt (fun r ↦ (ψ : _ → ℝ) (spaceTimePoint (x₀ + r • ei) t))
      ((ψ' : _ → ℝ) (spaceTimePoint (x₀ + u • ei) t)) u
    rw [hψ'_eq, hdiff.lineDeriv_eq_fderiv]
    exact hdiff.hasFDerivAt.comp_hasDerivAt u hpt
  have hs_diff : DifferentiableAt ℝ s x₀ := differentiableAt_of_isShockSurface hs hx₀
  have hs_line : HasDerivAt (fun u : ℝ ↦ s (x₀ + u • ei)) (lineDeriv ℝ s x₀ ei) 0 := by
    rw [hs_diff.lineDeriv_eq_fderiv]
    have hlin : HasDerivAt (fun u : ℝ ↦ x₀ + u • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x₀
    have hs_at : HasFDerivAt s (fderiv ℝ s x₀) (x₀ + (0 : ℝ) • ei) := by
      simpa using hs_diff.hasFDerivAt
    exact hs_at.comp_hasDerivAt 0 hlin
  have hs_mem : ∀ᶠ u : ℝ in 𝓝 0, s (x₀ + u • ei) ∈ Icc 0 (max T 1) := by
    have hc : Continuous (fun u : ℝ ↦ x₀ + u • ei) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : ∀ᶠ u : ℝ in 𝓝 0, x₀ + u • ei ∈ (openCube d : Set _) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using (openCube d).isOpen.mem_nhds hx₀)
    refine hnhds.mono fun u hu ↦ ?_
    have hst := (isShockSurface_iff.mp hs).2 (openCube_subset_closedCube d hu)
    exact ⟨hst.1, hst.2.trans (le_max_left T 1)⟩
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := 0) (B := max T 1) (δ := 1) (a := 0) (t₀ := 0) zero_lt_one
    hF_cont.continuousOn hFt_cont.continuousOn (fun t _ u _ ↦ hslice_deriv t u)
    ⟨le_rfl, zero_le_one.trans (le_max_right T 1)⟩ hs_mem hs_line
  simpa [F, Ft, hψ'_eq, ei, eic, add_comm] using hleib

private lemma integral_lineDeriv_castSucc_mul_heavisideShock {d : ℕ} {T : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : IsShockSurface d T s) (i : Fin d)
    (ψ : 𝓓(spaceTimeBox d T, ℝ)) :
    ∫ z, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z
        (EuclideanSpace.single i.castSucc 1) * heavisideShock s z =
      -∫ x in (openCube d : Set _),
        ψ (spaceTimePoint x (s x)) * lineDeriv ℝ s x (EuclideanSpace.single i 1) := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let eic : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i.castSucc 1
  let ψ' : 𝓓(spaceTimeBox d T, ℝ) := TestFunction.lineDerivCLM ℝ eic ψ
  have hψ'_eq : ∀ z, (ψ' : _ → ℝ) z =
      lineDeriv ℝ (ψ : _ → ℝ) z (EuclideanSpace.single i.castSucc 1) :=
    fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  simp_rw [← hψ'_eq]
  rw [integral_mul_heavisideShock_eq_setIntegral_intervalIntegral hs ψ'.continuous
    ψ'.hasCompactSupport ψ'.tsupport_subset]
  let K : Set (EuclideanSpace ℝ (Fin d)) := spaceProj d '' tsupport (ψ : _ → ℝ)
  have hK_cpt : IsCompact K := ψ.hasCompactSupport.image (spaceProj d).continuous
  have hK_sub : K ⊆ openCube d := by
    rintro _ ⟨z, hz, rfl⟩; exact (mem_spaceTimeBox_iff.mp (ψ.tsupport_subset hz)).1
  have hψ_zero_K : ∀ x ∉ K, ∀ t : ℝ, (ψ : _ → ℝ) (spaceTimePoint x t) = 0 := fun x hx t ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx ⟨spaceTimePoint x t, h, spaceProj_spaceTimePoint x t⟩
  have hψ'_zero_K : ∀ x ∉ K, ∀ t : ℝ, (ψ' : _ → ℝ) (spaceTimePoint x t) = 0 := by
    intro x hx t
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hx ?_
    have hts : tsupport (ψ' : _ → ℝ) ⊆ tsupport (ψ : _ → ℝ) := by
      refine closure_minimal (fun z hz ↦ by_contra fun hz_not ↦ hz ?_) (isClosed_tsupport _)
      have heq : (ψ : _ → ℝ) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz_not)
          fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
      have hf0 : HasFDerivAt (ψ : _ → ℝ) (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) z :=
        (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq heq
      rw [hψ'_eq z, hf0.differentiableAt.lineDeriv_eq_fderiv, hf0.fderiv]
      simp
    exact ⟨spaceTimePoint x t, hts h, spaceProj_spaceTimePoint x t⟩
  let G₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (openCube d : Set _).indicator
      (fun y ↦ ∫ t in (0 : ℝ)..s y, (ψ : _ → ℝ) (spaceTimePoint y t)) x
  let D₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (openCube d : Set _).indicator
      (fun y ↦ ∫ t in (0 : ℝ)..s y, (ψ' : _ → ℝ) (spaceTimePoint y t)) x
  let D₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (openCube d : Set _).indicator
      (fun y ↦ (ψ : _ → ℝ) (spaceTimePoint y (s y)) * lineDeriv ℝ s y ei) x
  have hG₀_zero_K : ∀ x ∉ K, G₀ x = 0 := fun x hx ↦ by
    by_cases hxo : x ∈ (openCube d : Set _) <;> simp [G₀, hxo, hψ_zero_K x hx]
  have hD₁_zero_K : ∀ x ∉ K, D₁ x = 0 := fun x hx ↦ by
    by_cases hxo : x ∈ (openCube d : Set _) <;> simp [D₁, hxo, hψ'_zero_K x hx]
  have hD₂_zero_K : ∀ x ∉ K, D₂ x = 0 := fun x hx ↦ by
    by_cases hxo : x ∈ (openCube d : Set _) <;> simp [D₂, hxo, hψ_zero_K x hx]
  have hD₁_cont : Continuous D₁ := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hxo : x ∈ (openCube d : Set _)
    · exact ((continuousOn_intervalIntegral_shock hs ψ'.continuous
        ψ'.hasCompactSupport).continuousAt ((openCube d).isOpen.mem_nhds hxo)).congr
        (Filter.eventually_of_mem ((openCube d).isOpen.mem_nhds hxo) fun y hy ↦ by simp [D₁, hy])
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem
        (hK_cpt.isClosed.isOpen_compl.mem_nhds (fun h ↦ hxo (hK_sub h)))
        fun y hy ↦ (hD₁_zero_K y hy).symm)
  have hD₂_cont : Continuous D₂ := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hxo : x ∈ (openCube d : Set _)
    · have hs_co : ContinuousOn s (openCube d) :=
        (isShockSurface_iff.mp hs).1.continuousOn.mono (openCube_subset_closedCube d)
      have hld_co : ContinuousOn (fun y ↦ lineDeriv ℝ s y ei) (openCube d) :=
        ((ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn
          (continuousOn_fderiv_of_isShockSurface hs)).congr fun _ hy ↦
            (differentiableAt_of_isShockSurface hs hy).lineDeriv_eq_fderiv
      have hψs_co : ContinuousOn (fun y ↦ (ψ : _ → ℝ) (spaceTimePoint y (s y))) (openCube d) :=
        ψ.continuous.comp_continuousOn (continuous_spaceTimePoint.comp_continuousOn
          (continuousOn_id.prodMk hs_co))
      exact ((hψs_co.mul hld_co).continuousAt ((openCube d).isOpen.mem_nhds hxo)).congr
        (Filter.eventually_of_mem ((openCube d).isOpen.mem_nhds hxo) fun y hy ↦ by simp [D₂, hy])
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem
        (hK_cpt.isClosed.isOpen_compl.mem_nhds (fun h ↦ hxo (hK_sub h)))
        fun y hy ↦ (hD₂_zero_K y hy).symm)
  have hD₁_int : Integrable D₁ volume := hD₁_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦
      by_contra fun hxK ↦ hx (hD₁_zero_K x hxK))
  have hD₂_int : Integrable D₂ volume := hD₂_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦
      by_contra fun hxK ↦ hx (hD₂_zero_K x hxK))
  have hderiv_all : ∀ x₀ : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun u : ℝ ↦ G₀ (x₀ + u • ei)) (D₁ x₀ + D₂ x₀) 0 := by
    intro x₀
    have hc : Continuous (fun u : ℝ ↦ x₀ + u • ei) :=
      continuous_const.add (continuous_id.smul continuous_const)
    by_cases hx₀ : x₀ ∈ (openCube d : Set _)
    · have hnhds : ∀ᶠ u : ℝ in 𝓝 0, x₀ + u • ei ∈ (openCube d : Set _) :=
        hc.continuousAt.preimage_mem_nhds (by simpa using (openCube d).isOpen.mem_nhds hx₀)
      simp only [D₁, D₂, indicator_of_mem hx₀, hψ'_eq]
      exact (hasDerivAt_intervalIntegral_shock hs i ψ hx₀).congr_of_eventuallyEq
        (hnhds.mono fun _ hu ↦ by simp [G₀, hu, ei])
    · have hxK : x₀ ∈ Kᶜ := fun h ↦ hx₀ (hK_sub h)
      have hnhds : ∀ᶠ u : ℝ in 𝓝 0, x₀ + u • ei ∈ Kᶜ :=
        hc.continuousAt.preimage_mem_nhds
          (by simpa using hK_cpt.isClosed.isOpen_compl.mem_nhds hxK)
      rw [hD₁_zero_K x₀ hxK, hD₂_zero_K x₀ hxK, add_zero]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hnhds.mono fun _ hu ↦ hG₀_zero_K _ hu)
  have hint_zero : ∫ x, (D₁ x + D₂ x) = 0 := by
    let D : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ D₁ x + D₂ x
    have hcomp_int :
        Integrable (fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) ↦ D (sliceCoordEquiv i p))
          (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (measurePreserving_sliceCoordEquiv i).integrable_comp_of_integrable
        (hD₁_int.add hD₂_int)
    change ∫ x, D x = 0
    rw [← (measurePreserving_sliceCoordEquiv i).integral_comp' D,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hcomp_int]
    have hy0 : ∀ y : {j : Fin d // j ≠ i} → ℝ,
        (∫ r : ℝ, D (sliceCoordEquiv i (r, y))) = 0 := by
      intro y
      have hae_eq : (Ioc (-1 : ℝ) 1).indicator (fun r ↦ D (sliceCoordEquiv i (r, y))) =
          fun r ↦ D (sliceCoordEquiv i (r, y)) := by
        ext r
        by_cases hr : r ∈ Ioc (-1 : ℝ) 1
        · simp [hr]
        · have hnot : sliceCoordEquiv i (r, y) ∉ (openCube d : Set _) := fun hm ↦ by
            have hi_mem := mem_openCube_iff.mp hm i
            rw [sliceCoordEquiv_apply_self] at hi_mem
            exact hr ⟨hi_mem.1, hi_mem.2.le⟩
          simp [hr, D, D₁, D₂, hnot]
      rw [← hae_eq, MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hd_r : ∀ r ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun τ ↦ G₀ (sliceCoordEquiv i (τ, y)))
            (D (sliceCoordEquiv i (r, y))) r := fun r _ ↦ by
        have hcomp := (hderiv_all (sliceCoordEquiv i (r, y))).comp_of_eq r
          (by simpa using (hasDerivAt_id r).sub_const r : HasDerivAt (fun τ : ℝ ↦ τ - r) 1 r)
          (sub_self r).symm
        have hfun : ((fun u ↦ G₀ (sliceCoordEquiv i (r, y) + u • ei)) ∘ fun τ : ℝ ↦ τ - r) =
            fun τ ↦ G₀ (sliceCoordEquiv i (τ, y)) := by
          ext τ; dsimp [ei]; rw [← sliceCoordEquiv_add_left]; congr 3; ring
        simpa [D, hfun] using hcomp
      have hc_sl : Continuous (fun τ : ℝ ↦ sliceCoordEquiv i (τ, y)) := by
        rw [show (fun τ : ℝ ↦ sliceCoordEquiv i (τ, y)) =
            fun τ : ℝ ↦ sliceCoordEquiv i (0, y) + τ • ei from
          funext fun τ ↦ by simpa [ei] using sliceCoordEquiv_add_left i 0 τ y]
        exact continuous_const.add (continuous_id.smul continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_r
        (((hD₁_cont.add hD₂_cont).comp hc_sl).intervalIntegrable (-1) 1)]
      have h1_not : sliceCoordEquiv i (1, y) ∉ (openCube d : Set _) := fun hm ↦ by
        have h := mem_openCube_iff.mp hm i; rw [sliceCoordEquiv_apply_self] at h; linarith [h.2]
      have hm1_not : sliceCoordEquiv i (-1, y) ∉ (openCube d : Set _) := fun hm ↦ by
        have h := mem_openCube_iff.mp hm i; rw [sliceCoordEquiv_apply_self] at h; linarith [h.1]
      simp [G₀, h1_not, hm1_not]
    simp [hy0]
  rw [MeasureTheory.integral_add hD₁_int hD₂_int] at hint_zero
  simp only [D₁, D₂,
    MeasureTheory.integral_indicator (openCube d).isOpen.measurableSet] at hint_zero
  linarith

/-! ### 1. Bounded variation and jump-space membership -/

/-- Every hypergraph Heaviside shock function associated to a $C^1$ shock surface $s :
\overline{\Omega} \to [0, T]$ has bounded variation on the space-time cylinder $\mathcal{B}$. -/
theorem heavisideShock_memBV {d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 < T) (hs : IsShockSurface d T s) :
    TauCeti.MemBV volume (spaceTimeBox d T) (heavisideShock s) := by
  rw [TauCeti.memBV_iff]
  constructor
  · have hmeas : MeasurableSet (subDomainMinus d T s) :=
      measurableSet_subDomainMinus_of_isShockSurface hs
    have hind : IntegrableOn
        ((subDomainMinus d T s).indicator (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 : ℝ)))
        (spaceTimeBox d T) volume :=
      Measure.integrableOn_of_bounded (volume_spaceTimeBox_lt_top d hT.le).ne
        (measurable_const.indicator hmeas).aestronglyMeasurable (M := 1)
        (Filter.Eventually.of_forall fun z ↦ by
          by_cases hm : z ∈ subDomainMinus d T s <;> simp [hm])
    exact hind.congr_fun (eqOn_indicator_subDomainMinus_heavisideShock T s)
      (spaceTimeBox d T).isOpen.measurableSet
  · obtain ⟨M, _, hM⟩ := exists_norm_fderiv_le_of_isShockSurface hs
    let V : ℝ := volume.real (openCube d : Set (EuclideanSpace ℝ (Fin d)))
    refine lt_of_le_of_lt
      ((TauCeti.totalVariationOn_le_iff (c := ENNReal.ofReal ((1 + d * M) * V))).mpr ?_)
      ENNReal.ofReal_lt_top
    intro φ hφ
    refine ENNReal.ofReal_le_ofReal ?_
    let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
    let φj : Fin (d + 1) → 𝓓(spaceTimeBox d T, ℝ) := fun j ↦
      TestFunction.postcompCLM
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) φ
    have hφj_apply : ∀ j z, (φj j : _ → ℝ) z = φ z j := fun _ _ ↦ by
      simp [φj, TestFunction.postcompCLM_apply]
    have hterm_int : ∀ j : Fin (d + 1), Integrable (fun z ↦
        lineDeriv ℝ (φj j : _ → ℝ) z (EuclideanSpace.single j 1) *
          heavisideShock s z) volume := by
      intro j
      let ψ' : 𝓓(spaceTimeBox d T, ℝ) :=
        TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) (φj j)
      have hψ'_eq : ∀ z, lineDeriv ℝ (φj j : _ → ℝ) z (EuclideanSpace.single j 1) = ψ' z :=
        fun _ ↦ (TestFunction.lineDerivCLM_apply_of_le le_top).symm
      simp_rw [hψ'_eq]
      have hind_eq : (fun z ↦ (ψ' : _ → ℝ) z * heavisideShock s z) =
          (subDomainMinus d T s).indicator ψ' := by
        ext z
        by_cases hz : z ∈ spaceTimeBox d T
        · rw [← eqOn_indicator_subDomainMinus_heavisideShock T s hz]
          by_cases hm : z ∈ subDomainMinus d T s <;> simp [hm]
        · have hz0 : (ψ' : _ → ℝ) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hz (ψ'.tsupport_subset h)
          have hm : z ∉ subDomainMinus d T s := fun h ↦ hz (mem_subDomainMinus_iff.mp h).1
          simp [hz0, hm]
      rw [hind_eq]
      exact (ψ'.continuous.integrable_of_hasCompactSupport ψ'.hasCompactSupport).indicator
        (measurableSet_subDomainMinus_of_isShockSurface hs)
    have hsum_eq : (∫ z, TestFunction.divergenceCLM φ z * heavisideShock s z) =
        ∑ j : Fin (d + 1), ∫ z,
          lineDeriv ℝ (φj j : _ → ℝ) z (EuclideanSpace.single j 1) * heavisideShock s z := by
      have hcongr : (fun z ↦ TestFunction.divergenceCLM φ z * heavisideShock s z) =
          fun z ↦ ∑ j : Fin (d + 1),
            lineDeriv ℝ (φj j : _ → ℝ) z (EuclideanSpace.single j 1) * heavisideShock s z := by
        ext z
        rw [TestFunction.divergenceCLM_apply_eq_sum b φ z, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [b, ← funext (hφj_apply j)]
      rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    rw [hsum_eq, Fin.sum_univ_castSucc]
    have hlast_le : ∫ z, lineDeriv ℝ (φj (Fin.last d) : _ → ℝ) z
          (EuclideanSpace.single (Fin.last d) 1) * heavisideShock s z ≤ V := by
      rw [integral_lineDeriv_last_mul_heavisideShock hs (φj (Fin.last d))]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := 1)
        (volume_openCube_lt_top d) fun x _ ↦ ?_).trans (by simp [V])
      rw [hφj_apply]
      exact (PiLp.norm_apply_le (φ (spaceTimePoint x (s x))) (Fin.last d)).trans
        (hφ (spaceTimePoint x (s x)))
    have hcast_le : ∀ i : Fin d, ∫ z, lineDeriv ℝ (φj i.castSucc : _ → ℝ) z
          (EuclideanSpace.single i.castSucc 1) * heavisideShock s z ≤ M * V := by
      intro i
      rw [integral_lineDeriv_castSucc_mul_heavisideShock hs i (φj i.castSucc)]
      refine (le_abs_self _).trans ?_
      rw [abs_neg, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := M)
        (volume_openCube_lt_top d) fun x hx ↦ ?_).trans (by simp [V])
      rw [norm_mul, hφj_apply]
      have h1 : ‖φ (spaceTimePoint x (s x)) i.castSucc‖ ≤ 1 :=
        (PiLp.norm_apply_le (φ (spaceTimePoint x (s x))) i.castSucc).trans
          (hφ (spaceTimePoint x (s x)))
      have h2 : ‖lineDeriv ℝ s x (EuclideanSpace.single i 1)‖ ≤ M := by
        rw [(differentiableAt_of_isShockSurface hs hx).lineDeriv_eq_fderiv]
        calc
          ‖fderiv ℝ s x (EuclideanSpace.single i 1)‖ ≤
              ‖fderiv ℝ s x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ s x).le_opNorm _
          _ ≤ M := by rw [norm_euclideanSingle_one, mul_one]; exact hM x hx
      simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    have hsum_cast : ∑ i : Fin d, ∫ z, lineDeriv ℝ (φj i.castSucc : _ → ℝ) z
          (EuclideanSpace.single i.castSucc 1) * heavisideShock s z ≤ d * (M * V) :=
      (Finset.sum_le_sum fun i _ ↦ hcast_le i).trans (by simp)
    linarith

/-- Every finite linear combination $\mathfrak{h}^T H_{\mathbb{S}}$ of $C^1$ hypergraph Heaviside
functions has bounded variation on $\mathcal{B}$. -/
theorem heavisideSum_memBV {d l : ℕ} {T : ℝ} {S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 < T) (hS : ∀ i, IsShockSurface d T (S i)) (h : Fin l → ℝ) :
    TauCeti.MemBV volume (spaceTimeBox d T) (heavisideSum S h) := by
  have hsum : heavisideSum S h = ∑ i : Fin l, h i • heavisideShock (S i) := by
    ext z; simp [heavisideSum_apply]
  rw [hsum]
  have hall : ∀ s : Finset (Fin l),
      TauCeti.MemBV volume (spaceTimeBox d T) (∑ i ∈ s, h i • heavisideShock (S i)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [TauCeti.MemBV.zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((heavisideShock_memBV hT (hS a)).smul (h a)).add ih
  exact hall Finset.univ

/-- Every $C^1$ function on $\mathbb{R}^{d+1}$ has bounded variation on the bounded cylinder
$\mathcal{B}$. -/
theorem contDiff_memBV {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hf : ContDiff ℝ 1 f) :
    TauCeti.MemBV volume (spaceTimeBox d T) f := by
  rw [TauCeti.memBV_iff]
  have hcpt : IsCompact (closedSpaceTimeBox d T) := isCompact_closedSpaceTimeBox d hT.le
  constructor
  · obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine Measure.integrableOn_of_bounded (volume_spaceTimeBox_lt_top d hT.le).ne
      hf.continuous.aestronglyMeasurable (M := B) ?_
    exact (ae_restrict_mem (spaceTimeBox d T).isOpen.measurableSet).mono fun z hz ↦
      hB z (spaceTimeBox_subset_closedSpaceTimeBox d T hz)
  · rw [hf.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
      (hf.continuous_fderiv one_ne_zero).continuousOn
    calc
      ∫⁻ z in spaceTimeBox d T, ‖fderiv ℝ f z‖ₑ ∂volume ≤
          ∫⁻ _z in spaceTimeBox d T, ENNReal.ofReal M ∂volume := by
        refine setLIntegral_mono' (spaceTimeBox d T).isOpen.measurableSet fun z hz ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM z (spaceTimeBox_subset_closedSpaceTimeBox d T hz))
      _ = ENNReal.ofReal M *
          volume (spaceTimeBox d T : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_spaceTimeBox_lt_top d hT.le)

/-- Every multivariate polynomial $P \in \mathbb{R}[X_0, \dots, X_d]$ induces a function of
bounded variation on $\mathcal{B}$. -/
theorem evalPoly_memBV {d : ℕ} {T : ℝ} (hT : 0 < T) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    TauCeti.MemBV volume (spaceTimeBox d T) (evalPoly P) :=
  contDiff_memBV hT (contDiff_evalPoly P)

/-- Every Hybrid Surrogate Model $\psi \in \Psi_\theta(\mathcal{B})$ with $C^1$ shock surfaces
$\mathbb{S}$ belongs to $M_l(\mathcal{B})$ with jump surfaces $\mathbb{S}$. -/
theorem hsmSpace_subset_memJumpSpaceWith {n d l : ℕ} {T : ℝ}
    {S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ} {h : Fin l → ℝ}
    (hT : 0 < T) (hS : ∀ i, IsShockSurface d T (S i))
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hψ : ψ ∈ hsmSpace n d S h) :
    MemJumpSpaceWith d T S ψ := by
  rw [mem_hsmSpace_iff] at hψ
  obtain ⟨Q, _, rfl⟩ := hψ
  rw [memJumpSpaceWith_iff]
  exact ⟨(evalPoly_memBV hT Q).add (heavisideSum_memBV hT hS h), evalPoly Q, h,
    (contDiff_evalPoly Q (k := 0)).continuous.continuousOn, fun _ _ ↦ rfl⟩

/-- Every parameterized Hybrid Surrogate Model $\psi_\theta$ whose polynomial shock surfaces map
$\overline{\Omega}$ into $[0, T]$ belongs to the jump space $M_l(\mathcal{B})$. -/
theorem hsmEval_memJumpSpace {n m d l : ℕ} {T : ℝ} (hT : 0 < T)
    (θ : HSMCoefficients n m d l)
    (hS : ∀ i, MapsTo (hsmShocks θ i) (closedCube d) (Icc 0 T)) :
    MemJumpSpace d T l (hsmEval θ) := by
  rw [memJumpSpace_iff]
  have hShock : ∀ i, IsShockSurface d T (hsmShocks θ i) := fun i ↦ by
    have hsc : hsmShocks θ i = polyShock (θ.shockCoeffs i) := funext (hsmShocks_apply θ i)
    rw [isShockSurface_iff, hsc]
    exact ⟨(contDiff_polyShock (θ.shockCoeffs i)).contDiffOn, hsc ▸ hS i⟩
  exact ⟨hsmShocks θ, hShock,
    hsmSpace_subset_memJumpSpaceWith hT hShock (hsmEval_mem_hsmSpace θ)⟩

/-! ### 2. Distributional derivatives of temporal slices and 2D space-time Heaviside jumps -/

/-- Scalar 1D shock profile $x \mapsto s(x)$ for a 1D Euclidean shock parametrization
$s : \mathbb{R}^1 \to \mathbb{R}$. -/
noncomputable def shock1DProfile (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) : ℝ :=
  s (point1D x)

theorem shock1DProfile_def (s : EuclideanSpace ℝ (Fin 1) → ℝ) :
    shock1DProfile s = fun x ↦ s (point1D x) := by
  rfl

@[simp]
theorem shock1DProfile_apply (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    shock1DProfile s x = s (point1D x) := by
  rfl

/-- Spatial derivative $\partial_x s(x)$ of the 1D shock profile `shock1DProfile s`. -/
noncomputable def shock1DDeriv (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) : ℝ :=
  deriv (shock1DProfile s) x

theorem shock1DDeriv_def (s : EuclideanSpace ℝ (Fin 1) → ℝ) :
    shock1DDeriv s = deriv (shock1DProfile s) := by
  rfl

theorem shock1DDeriv_apply (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    shock1DDeriv s x = deriv (shock1DProfile s) x := by
  rfl

private lemma shock1DDeriv_eq_lineDeriv {T : ℝ} {s : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : IsShockSurface 1 T s) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    shock1DDeriv s x = lineDeriv ℝ s (point1D x) (EuclideanSpace.single 0 1) := by
  have hs_diff : DifferentiableAt ℝ s (point1D x) :=
    differentiableAt_of_isShockSurface hs (point1D_mem_openCube hx)
  have hp_deriv : HasDerivAt point1D (EuclideanSpace.single 0 1) x := by
    rw [show point1D = fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
      funext point1D_eq_smul]
    simpa using (hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcomp : HasDerivAt (shock1DProfile s)
      (fderiv ℝ s (point1D x) (EuclideanSpace.single 0 1)) x :=
    hs_diff.hasFDerivAt.comp_hasDerivAt x hp_deriv
  rw [shock1DDeriv_apply, hcomp.deriv, hs_diff.lineDeriv_eq_fderiv]

private lemma continuousOn_shock1DProfile {T : ℝ} {s : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : IsShockSurface 1 T s) : ContinuousOn (shock1DProfile s) (Ioo (-1 : ℝ) 1) :=
  ((isShockSurface_iff.mp hs).1.mono (openCube_subset_closedCube 1)).continuousOn.comp
    (contDiff_point1D (n := 0)).continuous.continuousOn fun _ hx ↦ point1D_mem_openCube hx

private lemma continuousOn_shock1DGraph {T : ℝ} {s : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : IsShockSurface 1 T s) :
    ContinuousOn (fun x ↦ spaceTime1D x (shock1DProfile s x)) (Ioo (-1 : ℝ) 1) := by
  rw [show (fun x ↦ spaceTime1D x (shock1DProfile s x)) =
      fun x ↦ spaceTimePoint (point1D x) (shock1DProfile s x) from
    funext fun x ↦ spaceTime1D_def x (shock1DProfile s x)]
  exact continuous_spaceTimePoint.comp_continuousOn
    ((contDiff_point1D (n := 0)).continuous.continuousOn.prodMk (continuousOn_shock1DProfile hs))

private lemma continuousOn_shock1DDeriv {T : ℝ} {s : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : IsShockSurface 1 T s) : ContinuousOn (shock1DDeriv s) (Ioo (-1 : ℝ) 1) := by
  have hfd_co : ContinuousOn
      (fun x ↦ fderiv ℝ s (point1D x) (EuclideanSpace.single 0 1)) (Ioo (-1 : ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).continuous
      |>.comp_continuousOn ((continuousOn_fderiv_of_isShockSurface hs).comp
        (contDiff_point1D (n := 0)).continuous.continuousOn fun _ hx ↦ point1D_mem_openCube hx)
  refine hfd_co.congr fun x hx ↦ ?_
  rw [shock1DDeriv_eq_lineDeriv hs hx,
    (differentiableAt_of_isShockSurface hs (point1D_mem_openCube hx)).lineDeriv_eq_fderiv]

private lemma norm_shock1DDeriv_le {T M : ℝ} {s : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : IsShockSurface 1 T s) (hM : ∀ y ∈ openCube 1, ‖fderiv ℝ s y‖ ≤ M)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ‖shock1DDeriv s x‖ ≤ M := by
  have hxc : point1D x ∈ openCube 1 := point1D_mem_openCube hx
  rw [shock1DDeriv_eq_lineDeriv hs hx,
    (differentiableAt_of_isShockSurface hs hxc).lineDeriv_eq_fderiv]
  calc
    ‖fderiv ℝ s (point1D x) (EuclideanSpace.single 0 1)‖ ≤
        ‖fderiv ℝ s (point1D x)‖ * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ :=
      (fderiv ℝ s (point1D x)).le_opNorm _
    _ ≤ M := by rw [norm_euclideanSingle_one, mul_one]; exact hM (point1D x) hxc

/-- Temporal slice distribution $F_x \in \mathcal{D}'((0, T))$ associated to $t \mapsto
H_s(x, t)$ at spatial coordinate $x \in \mathbb{R}$. -/
noncomputable def heavisideTimeDist (T : ℝ) (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    𝓓'(timeOpen T, ℝ) :=
  Distribution.ofFun (timeOpen T) (fun t ↦ heavisideShock s (spaceTime1D x t)) volume ⊤

theorem heavisideTimeDist_def (T : ℝ) (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    heavisideTimeDist T s x =
      Distribution.ofFun (timeOpen T) (fun t ↦ heavisideShock s (spaceTime1D x t)) volume ⊤ := by
  rfl

private lemma integrableOn_heavisideShock_slice {T : ℝ} (hT : 0 < T)
    (s : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    IntegrableOn (fun t ↦ heavisideShock s (spaceTime1D x t)) (timeOpen T) volume := by
  have hm : Measurable (fun t : ℝ ↦ heavisideShock s (spaceTime1D x t)) := by
    have heq : (fun t : ℝ ↦ heavisideShock s (spaceTime1D x t)) =
        (Iic (shock1DProfile s x)).indicator 1 := by
      ext t
      by_cases hle : t ≤ shock1DProfile s x
      · have hle' : timeProj 1 (spaceTime1D x t) ≤ s (spaceProj 1 (spaceTime1D x t)) := by
          simpa using hle
        rw [heavisideShock_of_le hle', indicator_of_mem hle, Pi.one_apply]
      · have hgt' : s (spaceProj 1 (spaceTime1D x t)) < timeProj 1 (spaceTime1D x t) := by
          simpa using lt_of_not_ge hle
        rw [heavisideShock_of_gt hgt', indicator_of_notMem hle]
    rw [heq]
    exact measurable_const.indicator measurableSet_Iic
  have hfin : volume (timeOpen T : Set ℝ) ≠ ⊤ := by
    have hsub : (timeOpen T : Set ℝ) ⊆ Metric.closedBall (0 : ℝ) T := fun t ht ↦ by
      have ht' := mem_timeOpen_iff.mp ht
      simpa [Real.dist_eq] using abs_le.mpr ⟨(neg_lt_zero.mpr hT).le.trans ht'.1.le, ht'.2.le⟩
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  refine Measure.integrableOn_of_bounded hfin hm.aestronglyMeasurable (M := 1) ?_
  exact Filter.Eventually.of_forall fun t ↦
    (Real.norm_eq_abs _).trans_le (abs_heavisideShock_le_one s (spaceTime1D x t))

/-- Integral pairing formula for `heavisideTimeDist T s x` against any test function
$\phi \in \mathcal{D}((0, T))$. -/
theorem heavisideTimeDist_apply {T : ℝ} (hT : 0 < T) (s : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : ℝ) (φ : 𝓓(timeOpen T, ℝ)) :
    heavisideTimeDist T s x φ = ∫ t in Set.Ioo 0 T, heavisideShock s (spaceTime1D x t) * φ t := by
  rw [heavisideTimeDist_def,
    Distribution.ofFun_apply (integrableOn_heavisideShock_slice hT s x).locallyIntegrableOn,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioo 0 T
  · simp [ht, mul_comm]
  · have hφ0 : (φ : ℝ → ℝ) t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ ht (mem_timeOpen_iff.mp (φ.tsupport_subset h))
    simp [ht, hφ0]

/-- The temporal distributional derivative of $t \mapsto H_s(x, t)$ on $(0, T)$ evaluates any
test function $\phi \in \mathcal{D}((0, T))$ to $-\phi(s(x))$. -/
theorem lineDeriv_heavisideTimeDist_apply {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (φ : 𝓓(timeOpen T, ℝ)) :
    Distribution.lineDerivCLM (1 : ℝ) (heavisideTimeDist T s x) φ =
      -φ (shock1DProfile s x) := by
  rw [Distribution.lineDerivCLM_apply, heavisideTimeDist_apply hT]
  let φ' : 𝓓(timeOpen T, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  have hφ'_eq : ∀ t : ℝ, (φ' : ℝ → ℝ) t = deriv (φ : ℝ → ℝ) t := fun t ↦ by
    have hd : DifferentiableAt ℝ (φ : ℝ → ℝ) t := φ.contDiff.contDiffAt.differentiableAt (by simp)
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, hd.lineDeriv_eq_fderiv,
      fderiv_apply_one_eq_deriv]
  have hsx : shock1DProfile s x ∈ Icc 0 T :=
    (isShockSurface_iff.mp hs).2 (openCube_subset_closedCube 1 (point1D_mem_openCube hx))
  have hint_eq : (∫ t in Ioo 0 T, heavisideShock s (spaceTime1D x t) * φ' t) =
      ∫ t in (0 : ℝ)..shock1DProfile s x, deriv (φ : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_of_le hsx.1,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ shock1DProfile s x := by rw [ae_iff]; simp
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with t ht
    by_cases hle0 : t ≤ 0
    · rw [indicator_of_notMem (fun h : t ∈ Ioo 0 T ↦ not_lt_of_ge hle0 h.1),
        indicator_of_notMem (fun h : t ∈ Ioc 0 _ ↦ not_lt_of_ge hle0 h.1)]
    · push Not at hle0
      by_cases hles : t ≤ shock1DProfile s x
      · have hm1 : t ∈ Ioo 0 T := ⟨hle0, lt_of_lt_of_le (lt_of_le_of_ne hles ht) hsx.2⟩
        have hm2 : t ∈ Ioc 0 (shock1DProfile s x) := ⟨hle0, hles⟩
        have hle' : timeProj 1 (spaceTime1D x t) ≤ s (spaceProj 1 (spaceTime1D x t)) := by
          simpa using hles
        rw [indicator_of_mem hm1, indicator_of_mem hm2, heavisideShock_of_le hle',
          one_mul, hφ'_eq]
      · push Not at hles
        have hgt' : s (spaceProj 1 (spaceTime1D x t)) < timeProj 1 (spaceTime1D x t) := by
          simpa using hles
        rw [indicator_of_notMem (fun h : t ∈ Ioc 0 _ ↦ not_lt_of_ge h.2 hles)]
        by_cases hm1 : t ∈ Ioo 0 T <;> simp [hm1, heavisideShock_of_gt hgt']
  change -(∫ t in Ioo 0 T, heavisideShock s (spaceTime1D x t) * φ' t) = _
  rw [hint_eq]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (shock1DProfile s x),
      HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t :=
    fun t _ ↦ (φ.contDiff.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hcont_d : IntervalIntegrable (deriv (φ : ℝ → ℝ)) volume 0 (shock1DProfile s x) :=
    (show Continuous (deriv (φ : ℝ → ℝ)) by simpa [funext hφ'_eq] using φ'.continuous)
      |>.intervalIntegrable 0 (shock1DProfile s x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d]
  have hφ0 : (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      (by simp [mem_timeOpen_iff] : (0 : ℝ) ∉ timeOpen T) (φ.tsupport_subset h)
  simp [hφ0]

/-- In $\mathcal{D}'((0, T))$, the temporal distributional derivative of $H_s(x, \cdot)$ equals
$-\delta_{s(x)}$ for every $x \in (-1, 1)$. -/
theorem lineDeriv_heavisideTimeDist_eq_neg_delta {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Distribution.lineDerivCLM (1 : ℝ) (heavisideTimeDist T s x) : 𝓓'(timeOpen T, ℝ)) =
      -Distribution.delta (shock1DProfile s x) := by
  ext φ
  rw [lineDeriv_heavisideTimeDist_apply hT hs hx φ, neg_apply, Distribution.delta_apply]

/-- Space-time distribution on $\mathcal{B} = \Omega \times (0, T)$ induced by the hypergraph
Heaviside function $H_s$. -/
noncomputable def heavisideDist (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    𝓓'(spaceTimeBox d T, ℝ) :=
  Distribution.ofFun (spaceTimeBox d T) (heavisideShock s) volume ⊤

theorem heavisideDist_def (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    heavisideDist d T s =
      Distribution.ofFun (spaceTimeBox d T) (heavisideShock s) volume ⊤ := by rfl

/-- Temporal distributional derivative $\partial_t H_s$ on $\mathcal{B} = (-1, 1) \times (0, T)$
evaluated against a space-time test function $\Phi \in \mathcal{D}(\mathcal{B})$. -/
theorem lineDeriv_time_heavisideDist_apply {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s)
    (Φ : 𝓓(spaceTimeBox 1 T, ℝ)) :
    Distribution.lineDerivCLM eTime1D (heavisideDist 1 T s) Φ =
      -∫ x in Set.Ioo (-1 : ℝ) 1, Φ (spaceTime1D x (shock1DProfile s x)) := by
  rw [heavisideDist_def, Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply (heavisideShock_memBV hT hs).integrableOn.locallyIntegrableOn]
  have heq : (∫ z, (TestFunction.lineDerivCLM ℝ eTime1D Φ : 𝓓(spaceTimeBox 1 T, ℝ)) z •
        heavisideShock s z) =
      ∫ z, lineDeriv ℝ (Φ : _ → ℝ) z (EuclideanSpace.single (Fin.last 1) 1) *
        heavisideShock s z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul, eTime1D_def]; rfl
  rw [heq, integral_lineDeriv_last_mul_heavisideShock hs Φ, setIntegral_openCube_one]
  congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    rw [spaceTime1D_def, shock1DProfile_apply]

/-- Spatial distributional derivative $\partial_x H_s$ on $\mathcal{B} = (-1, 1) \times (0, T)$
evaluated against a space-time test function $\Phi \in \mathcal{D}(\mathcal{B})$. -/
theorem lineDeriv_space_heavisideDist_apply {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s)
    (Φ : 𝓓(spaceTimeBox 1 T, ℝ)) :
    Distribution.lineDerivCLM eSpace1D (heavisideDist 1 T s) Φ =
      ∫ x in Set.Ioo (-1 : ℝ) 1,
        shock1DDeriv s x * Φ (spaceTime1D x (shock1DProfile s x)) := by
  rw [heavisideDist_def, Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply (heavisideShock_memBV hT hs).integrableOn.locallyIntegrableOn]
  have heq : (∫ z, (TestFunction.lineDerivCLM ℝ eSpace1D Φ : 𝓓(spaceTimeBox 1 T, ℝ)) z •
        heavisideShock s z) =
      ∫ z, lineDeriv ℝ (Φ : _ → ℝ) z (EuclideanSpace.single (0 : Fin 1).castSucc 1) *
        heavisideShock s z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul, eSpace1D_def]; rfl
  rw [heq, integral_lineDeriv_castSucc_mul_heavisideShock hs 0 Φ, neg_neg,
    setIntegral_openCube_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [shock1DDeriv_eq_lineDeriv hs hx, spaceTime1D_def, shock1DProfile_apply, mul_comm]

/-- Space-time lift $(x, t) \mapsto \partial_x s(x)$ of the 1D shock derivative on
$\mathbb{R}^2$. -/
noncomputable def shockSpaceTimeDeriv (s : EuclideanSpace ℝ (Fin 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  shock1DDeriv s (z 0)

theorem shockSpaceTimeDeriv_def (s : EuclideanSpace ℝ (Fin 1) → ℝ) :
    shockSpaceTimeDeriv s = fun z ↦ shock1DDeriv s (z 0) := by rfl

@[simp]
theorem shockSpaceTimeDeriv_apply (s : EuclideanSpace ℝ (Fin 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    shockSpaceTimeDeriv s z = shock1DDeriv s (z 0) := by
  rfl

/-- When $s : \mathbb{R}^1 \to \mathbb{R}$ is $C^\infty$, its lifted spatial derivative
`shockSpaceTimeDeriv s` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_shockSpaceTimeDeriv {s : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) s) :
    ContDiff ℝ (⊤ : ℕ∞) (shockSpaceTimeDeriv s) := by
  have hprof : ContDiff ℝ (⊤ : ℕ∞) (shock1DProfile s) := by
    rw [shock1DProfile_def]; exact hs.comp contDiff_point1D
  have hder : ContDiff ℝ (⊤ : ℕ∞) (shock1DDeriv s) := by
    have happ : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ fderiv ℝ (shock1DProfile s) x 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_infty_iff_fderiv.mp hprof).2
    have heq : shock1DDeriv s = fun x : ℝ ↦ fderiv ℝ (shock1DProfile s) x 1 := by
      ext x; rw [shock1DDeriv_apply, ← fderiv_apply_one_eq_deriv]
    rwa [heq]
  rw [shockSpaceTimeDeriv_def]
  exact hder.comp (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- In $\mathcal{D}'(\mathcal{B})$ for a smooth shock $s$, the spatial and temporal distributional
derivatives satisfy $\partial_x H_s = -(\partial_x s)\,\partial_t H_s$. -/
theorem lineDeriv_space_heavisideDist_eq_neg_smulLeft {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s)
    (hs_smooth : ContDiff ℝ (⊤ : ℕ∞) s) :
    Distribution.lineDerivCLM eSpace1D (heavisideDist 1 T s) =
      -Distribution.smulLeftCLM (contDiff_shockSpaceTimeDeriv hs_smooth)
        (Distribution.lineDerivCLM eTime1D (heavisideDist 1 T s)) := by
  ext Φ
  rw [lineDeriv_space_heavisideDist_apply hT hs Φ, neg_apply,
    Distribution.smulLeftCLM_apply, lineDeriv_time_heavisideDist_apply hT hs, neg_neg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [TestFunction.smulLeftCLM_apply, smul_eq_mul, shockSpaceTimeDeriv_apply, spaceTime1D_zero]

private lemma integrableOn_Ioo_of_continuousOn_bounded {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (-1 : ℝ) 1)) {B : ℝ} (hB : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖f x‖ ≤ B) :
    IntegrableOn f (Ioo (-1 : ℝ) 1) volume := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  exact (memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Ioo) B
    ((ae_restrict_mem measurableSet_Ioo).mono hB)).integrable le_top

/-- For any $C^1$ shock $s$ and constant transport velocity $v \in \mathbb{R}$, the transport
directional derivative $(\partial_t + v\,\partial_x) H_s$ against
$\Phi \in \mathcal{D}(\mathcal{B})$ is given by the Rankine–Hugoniot line integral
$-\int_{-1}^1 (1 - v\,\partial_x s(x)) \Phi(x, s(x))\,dx$. -/
theorem lineDeriv_transport_heavisideDist_apply {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s)
    (v : ℝ) (Φ : 𝓓(spaceTimeBox 1 T, ℝ)) :
    Distribution.lineDerivCLM (spaceTime1D v 1) (heavisideDist 1 T s) Φ =
      -∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 - v * shock1DDeriv s x) * Φ (spaceTime1D x (shock1DProfile s x)) := by
  have hv_eq : spaceTime1D v 1 = v • eSpace1D + eTime1D := by
    ext j; fin_cases j <;> simp [eSpace1D_def, eTime1D_def]
  simp only [hv_eq, Distribution.lineDerivCLM_add, Distribution.lineDerivCLM_smul, add_apply,
    smul_apply, smul_eq_mul, lineDeriv_space_heavisideDist_apply hT hs Φ,
    lineDeriv_time_heavisideDist_apply hT hs Φ]
  obtain ⟨B, hB⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  obtain ⟨M, hM0, hM⟩ := exists_norm_fderiv_le_of_isShockSurface hs
  have hΦ_co : ContinuousOn (fun x ↦ (Φ : _ → ℝ) (spaceTime1D x (shock1DProfile s x)))
      (Ioo (-1 : ℝ) 1) := Φ.continuous.comp_continuousOn (continuousOn_shock1DGraph hs)
  have hi1 : IntegrableOn (fun x ↦ Φ (spaceTime1D x (shock1DProfile s x))) (Ioo (-1 : ℝ) 1)
      volume := integrableOn_Ioo_of_continuousOn_bounded hΦ_co fun _ _ ↦ hB _
  have hi2 : IntegrableOn
      (fun x ↦ v * (shock1DDeriv s x * Φ (spaceTime1D x (shock1DProfile s x))))
      (Ioo (-1 : ℝ) 1) volume := by
    refine (integrableOn_Ioo_of_continuousOn_bounded
      ((continuousOn_shock1DDeriv hs).mul hΦ_co) (B := M * max B 0) fun x hx ↦ ?_).const_mul v
    dsimp only [Pi.mul_apply]; rw [norm_mul]
    exact mul_le_mul (norm_shock1DDeriv_le hs hM hx) ((hB _).trans (le_max_left B 0))
      (norm_nonneg _) hM0
  have hcongr : (fun x ↦ (1 - v * shock1DDeriv s x) * Φ (spaceTime1D x (shock1DProfile s x))) =
      fun x ↦ Φ (spaceTime1D x (shock1DProfile s x)) -
        v * (shock1DDeriv s x * Φ (spaceTime1D x (shock1DProfile s x))) := by
    ext x; ring
  rw [hcongr, MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul]
  ring

/-! ### 3. Canonical BV directional-derivative pairing against smooth profiles -/

/-- Canonical pairing $\int_{\mathcal{B}} \psi\,\langle w, \sigma_u \rangle\,d|Du|$ of the
measure-valued directional derivative $\langle w, Du \rangle$ of a bounded-variation function $u$
against a test profile $\psi$ on $\mathcal{B}$. -/
noncomputable def bvLineDerivPairing (d : ℕ) (T : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1)))
    (u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  ∫ z : spaceTimeBox d T,
    ψ z * @inner ℝ _ _ w (TauCeti.polarDensity volume (spaceTimeBox d T) u z)
    ∂TauCeti.variationMeasure volume (spaceTimeBox d T) u

theorem bvLineDerivPairing_def (d : ℕ) (T : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1)))
    (u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    bvLineDerivPairing d T w u ψ =
      ∫ z : spaceTimeBox d T,
        ψ z * @inner ℝ _ _ w (TauCeti.polarDensity volume (spaceTimeBox d T) u z)
        ∂TauCeti.variationMeasure volume (spaceTimeBox d T) u := by
  rfl

private lemma memBV_hfin {d : ℕ} {T : ℝ} {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : TauCeti.MemBV volume (spaceTimeBox d T) u) :
    ∀ K, IsCompact K → K ⊆ (spaceTimeBox d T : Set (EuclideanSpace ℝ (Fin (d + 1)))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin (d + 1))),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
          TauCeti.totalVariationOn volume U u ≠ ⊤ := by
  intro K _ hK
  exact ⟨spaceTimeBox d T, hK, hu.totalVariationOn_lt_top.ne⟩

/-- On compactly supported smooth test functions $\phi \in \mathcal{D}(\mathcal{B})$, the BV
directional-derivative pairing coincides with the distributional directional derivative
$(\partial_w u)[\phi]$. -/
theorem bvLineDerivPairing_testFunction {d : ℕ} {T : ℝ}
    (w : EuclideanSpace ℝ (Fin (d + 1)))
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : TauCeti.MemBV volume (spaceTimeBox d T) u)
    (φ : 𝓓(spaceTimeBox d T, ℝ)) :
    bvLineDerivPairing d T w u φ =
      Distribution.lineDerivCLM w (Distribution.ofFun (spaceTimeBox d T) u volume ⊤) φ := by
  have hloc : LocallyIntegrableOn u (spaceTimeBox d T) volume :=
    hu.integrableOn.locallyIntegrableOn
  rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hloc]
  have heq : (∫ z, (TestFunction.lineDerivCLM ℝ w φ : 𝓓(spaceTimeBox d T, ℝ)) z • u z) =
      ∫ z, lineDeriv ℝ (φ : _ → ℝ) z w * u z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul]
  rw [heq, TauCeti.integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hloc
    (memBV_hfin hu) φ w, neg_neg, bvLineDerivPairing_def]

private lemma exists_cutoff_testFunction_seq (d : ℕ) (T : ℝ)
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ φ : ℕ → 𝓓(spaceTimeBox d T, ℝ),
      (∀ k, ∀ z : EuclideanSpace ℝ (Fin (d + 1)), ‖(φ k : _ → ℝ) z‖ ≤ ‖ψ z‖) ∧
        ∀ z : spaceTimeBox d T, ∀ᶠ k in atTop, (φ k : _ → ℝ) z = ψ z := by
  have _ : LocallyCompactSpace (spaceTimeBox d T) := (spaceTimeBox d T).isOpen.locallyCompactSpace
  let K : CompactExhaustion (spaceTimeBox d T) := CompactExhaustion.choice (spaceTimeBox d T)
  choose χ hχ_smooth hχ_range hχ_one hχ_cpt hχ_ts using K.exists_contDiff_cutoff
  let χTest : ℕ → 𝓓(spaceTimeBox d T, ℝ) := fun k ↦
    ⟨χ k, hχ_smooth k, hχ_cpt k, (hχ_ts k).trans (Subtype.coe_image_subset _ _)⟩
  let φ : ℕ → 𝓓(spaceTimeBox d T, ℝ) := fun k ↦ TestFunction.smulLeftCLM hψ (χTest k)
  refine ⟨φ, fun k z ↦ ?_, fun z ↦ ?_⟩
  · have hrange : χ k z ∈ Icc (0 : ℝ) 1 := hχ_range k (mem_range_self z)
    have habs : ‖χ k z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hrange.1]; exact hrange.2
    simp only [φ, χTest, TestFunction.smulLeftCLM_apply, TestFunction.coe_mk, smul_eq_mul,
      norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) habs
  · refine Filter.eventually_atTop.mpr ⟨K.find z, fun k hk ↦ ?_⟩
    have hχ1 : χ k z = 1 := interior_subset (hχ_one k ⟨z, K.subset hk (K.mem_find z), rfl⟩)
    simp [φ, χTest, TestFunction.smulLeftCLM_apply, hχ1]

private lemma tendsto_bvLineDerivPairing_of_cutoff {d : ℕ} {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin (d + 1)))
    {u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : TauCeti.MemBV volume (spaceTimeBox d T) u)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {φ : ℕ → 𝓓(spaceTimeBox d T, ℝ)}
    (hφ_le : ∀ k z, ‖(φ k : _ → ℝ) z‖ ≤ ‖ψ z‖)
    (hφ_ev : ∀ z : spaceTimeBox d T, ∀ᶠ k in atTop, (φ k : _ → ℝ) z = ψ z) :
    Tendsto (fun k ↦ bvLineDerivPairing d T w u (φ k)) atTop
      (𝓝 (bvLineDerivPairing d T w u ψ)) := by
  let μ := TauCeti.variationMeasure volume (spaceTimeBox d T) u
  have hloc : LocallyIntegrableOn u (spaceTimeBox d T) volume :=
    hu.integrableOn.locallyIntegrableOn
  have _ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [TauCeti.variationMeasure_univ hloc (memBV_hfin hu)]
    exact hu.totalVariationOn_lt_top
  obtain ⟨C, hC⟩ := (isCompact_closedSpaceTimeBox d hT.le).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hae_norm : ∀ᵐ z : spaceTimeBox d T ∂μ,
      ‖TauCeti.polarDensity volume (spaceTimeBox d T) u z‖ = 1 :=
    TauCeti.ae_norm_polarDensity_eq_one hloc (memBV_hfin hu)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (bound := fun _ : spaceTimeBox d T ↦ max C 0 * ‖w‖)
    (fun k ↦ ?_) (integrable_const _) (fun k ↦ ?_) ?_
  · have hm_φ : Measurable (fun z : spaceTimeBox d T ↦ (φ k : _ → ℝ) z) :=
      (φ k).continuous.measurable.comp measurable_subtype_coe
    have hm_in : Measurable (fun z : spaceTimeBox d T ↦
        @inner ℝ _ _ w (TauCeti.polarDensity volume (spaceTimeBox d T) u z)) :=
      (continuous_const.inner continuous_id).measurable.comp TauCeti.measurable_polarDensity
    exact (hm_φ.mul hm_in).aestronglyMeasurable
  · filter_upwards [hae_norm] with z hz_norm
    rw [norm_mul]
    have h1 : ‖(φ k : _ → ℝ) z‖ ≤ max C 0 :=
      (hφ_le k z).trans ((hC z (spaceTimeBox_subset_closedSpaceTimeBox d T z.2)).trans
        (le_max_left C 0))
    have h2 : ‖@inner ℝ _ _ w (TauCeti.polarDensity volume (spaceTimeBox d T) u z)‖ ≤ ‖w‖ :=
      (norm_inner_le_norm _ _).trans_eq (by rw [hz_norm, mul_one])
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right C 0)
  · exact Filter.Eventually.of_forall fun z ↦ tendsto_const_nhds.congr'
      ((hφ_ev z).mono fun _ hk ↦ by dsimp only; rw [hk])

/-- Additivity of `bvLineDerivPairing` in the BV argument against any smooth test profile
$\psi \in C^\infty(\mathbb{R}^{d+1})$. -/
theorem bvLineDerivPairing_add {d : ℕ} {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin (d + 1)))
    {u₁ u₂ ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu₁ : TauCeti.MemBV volume (spaceTimeBox d T) u₁)
    (hu₂ : TauCeti.MemBV volume (spaceTimeBox d T) u₂)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    bvLineDerivPairing d T w (u₁ + u₂) ψ =
      bvLineDerivPairing d T w u₁ ψ + bvLineDerivPairing d T w u₂ ψ := by
  obtain ⟨φ, hφ_le, hφ_ev⟩ := exists_cutoff_testFunction_seq d T hψ
  have ht₁₂ := tendsto_bvLineDerivPairing_of_cutoff hT w (hu₁.add hu₂) hψ hφ_le hφ_ev
  have ht₁ := tendsto_bvLineDerivPairing_of_cutoff hT w hu₁ hψ hφ_le hφ_ev
  have ht₂ := tendsto_bvLineDerivPairing_of_cutoff hT w hu₂ hψ hφ_le hφ_ev
  have heq : (fun k ↦ bvLineDerivPairing d T w (u₁ + u₂) (φ k)) =
      fun k ↦ bvLineDerivPairing d T w u₁ (φ k) + bvLineDerivPairing d T w u₂ (φ k) := by
    ext k
    rw [bvLineDerivPairing_testFunction w (hu₁.add hu₂) (φ k),
      Distribution.ofFun_add hu₁.integrableOn.locallyIntegrableOn
        hu₂.integrableOn.locallyIntegrableOn,
      map_add, add_apply,
      ← bvLineDerivPairing_testFunction w hu₁ (φ k),
      ← bvLineDerivPairing_testFunction w hu₂ (φ k)]
  rw [heq] at ht₁₂
  exact tendsto_nhds_unique ht₁₂ (ht₁.add ht₂)

/-- Scalar homogeneity of `bvLineDerivPairing` in the BV argument against any smooth test profile
$\psi \in C^\infty(\mathbb{R}^{d+1})$. -/
theorem bvLineDerivPairing_smul {d : ℕ} {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ)
    {u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : TauCeti.MemBV volume (spaceTimeBox d T) u)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    bvLineDerivPairing d T w (c • u) ψ = c * bvLineDerivPairing d T w u ψ := by
  obtain ⟨φ, hφ_le, hφ_ev⟩ := exists_cutoff_testFunction_seq d T hψ
  have htc := tendsto_bvLineDerivPairing_of_cutoff hT w (hu.smul c) hψ hφ_le hφ_ev
  have htu := tendsto_bvLineDerivPairing_of_cutoff hT w hu hψ hφ_le hφ_ev
  have heq : (fun k ↦ bvLineDerivPairing d T w (c • u) (φ k)) =
      fun k ↦ c * bvLineDerivPairing d T w u (φ k) := by
    ext k
    rw [bvLineDerivPairing_testFunction w (hu.smul c) (φ k), Distribution.ofFun_smul,
      map_smul, smul_apply, smul_eq_mul, ← bvLineDerivPairing_testFunction w hu (φ k)]
  rw [heq] at htc
  exact tendsto_nhds_unique htc (htu.const_mul c)

/-- Pointwise scalar-multiplication form of `bvLineDerivPairing_smul`. -/
theorem bvLineDerivPairing_const_mul {d : ℕ} {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ)
    {u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : TauCeti.MemBV volume (spaceTimeBox d T) u)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    bvLineDerivPairing d T w (fun z ↦ c * u z) ψ = c * bvLineDerivPairing d T w u ψ :=
  bvLineDerivPairing_smul hT w c hu hψ

/-- For a smooth function $Q \in C^\infty(\mathbb{R}^{d+1})$, `bvLineDerivPairing` reduces to the
classical Lebesgue integral $\int_{\mathcal{B}} (\partial_w Q)\,\psi\,dz$. -/
theorem bvLineDerivPairing_contDiff {d : ℕ} {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin (d + 1)))
    {Q ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    bvLineDerivPairing d T w Q ψ =
      ∫ z in spaceTimeBox d T, lineDeriv ℝ Q z w * ψ z := by
  have hQ_bv : TauCeti.MemBV volume (spaceTimeBox d T) Q :=
    contDiff_memBV hT (hQ.of_le (by simp))
  obtain ⟨φ, hφ_le, hφ_ev⟩ := exists_cutoff_testFunction_seq d T hψ
  have ht_lhs := tendsto_bvLineDerivPairing_of_cutoff hT w hQ_bv hψ hφ_le hφ_ev
  have hk_eq : ∀ k : ℕ, bvLineDerivPairing d T w Q (φ k) =
      ∫ z in spaceTimeBox d T, lineDeriv ℝ Q z w * (φ k : _ → ℝ) z := by
    intro k
    rw [bvLineDerivPairing_testFunction w hQ_bv (φ k), Distribution.lineDerivCLM_apply,
      Distribution.ofFun_apply hQ_bv.integrableOn.locallyIntegrableOn]
    let φ' : 𝓓(spaceTimeBox d T, ℝ) := TestFunction.lineDerivCLM ℝ w (φ k)
    have hφ'_eq : ∀ z, (φ' : _ → ℝ) z = fderiv ℝ (φ k : _ → ℝ) z w := fun z ↦ by
      rw [TestFunction.lineDerivCLM_apply_of_le le_top,
        ((φ k).contDiff.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv]
    have hQ_ld : ∀ z, lineDeriv ℝ Q z w = fderiv ℝ Q z w :=
      fun z ↦ (hQ.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv
    have hf'g : Integrable (fun z ↦ fderiv ℝ (φ k : _ → ℝ) z w * Q z) volume := by
      have hi : Integrable (fun z ↦ (φ' : _ → ℝ) z * Q z) volume :=
        (φ'.continuous.mul hQ.continuous).integrable_of_hasCompactSupport
          φ'.hasCompactSupport.mul_right
      exact hi.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hφ'_eq])
    have hfg' : Integrable (fun z ↦ (φ k : _ → ℝ) z * fderiv ℝ Q z w) volume :=
      ((φ k).continuous.mul ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        (hQ.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport
        (φ k).hasCompactSupport.mul_right
    have hfg : Integrable (fun z ↦ (φ k : _ → ℝ) z * Q z) volume :=
      ((φ k).continuous.mul hQ.continuous).integrable_of_hasCompactSupport
        (φ k).hasCompactSupport.mul_right
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
      (fun z _ ↦ (φ k).contDiff.contDiffAt.differentiableAt (by simp))
      (fun z _ ↦ hQ.contDiffAt.differentiableAt (by simp))
    have hrew1 : (∫ z, (TestFunction.lineDerivCLM ℝ w (φ k) : 𝓓(spaceTimeBox d T, ℝ)) z • Q z) =
        ∫ z, fderiv ℝ (φ k : _ → ℝ) z w * Q z := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      change (φ' : _ → ℝ) z * Q z = _; rw [hφ'_eq]
    rw [hrew1, ← hibp, ← MeasureTheory.integral_indicator (spaceTimeBox d T).isOpen.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ (spaceTimeBox d T : Set _)
    · simp [hz, hQ_ld z, mul_comm]
    · have h0 : (φ k : _ → ℝ) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hz ((φ k).tsupport_subset h)
      simp [hz, h0]
  simp_rw [hk_eq] at ht_lhs
  have hcont_dQ : Continuous (fun z ↦ lineDeriv ℝ Q z w) := by
    rw [show (fun z ↦ lineDeriv ℝ Q z w) = fun z ↦ fderiv ℝ Q z w from
      funext fun z ↦ (hQ.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv]
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hQ.continuous_fderiv (by simp))
  obtain ⟨B, hB⟩ := (isCompact_closedSpaceTimeBox d hT.le).exists_bound_of_continuousOn
    (hcont_dQ.norm.mul hψ.continuous.norm).continuousOn
  have _ : IsFiniteMeasure (volume.restrict (spaceTimeBox d T : Set _)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_spaceTimeBox_lt_top d hT.le⟩
  have ht_rhs : Tendsto
      (fun k ↦ ∫ z in spaceTimeBox d T, lineDeriv ℝ Q z w * (φ k : _ → ℝ) z) atTop
      (𝓝 (∫ z in spaceTimeBox d T, lineDeriv ℝ Q z w * ψ z)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun _ ↦ max B 0)
      (fun k ↦ (hcont_dQ.mul (φ k).continuous).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ?_) ?_
    · refine (ae_restrict_mem (spaceTimeBox d T).isOpen.measurableSet).mono fun z hz ↦ ?_
      rw [norm_mul]
      calc
        ‖lineDeriv ℝ Q z w‖ * ‖(φ k : _ → ℝ) z‖ ≤ ‖lineDeriv ℝ Q z w‖ * ‖ψ z‖ :=
          mul_le_mul_of_nonneg_left (hφ_le k z) (norm_nonneg _)
        _ ≤ max B 0 := by
          simpa using (hB z (spaceTimeBox_subset_closedSpaceTimeBox d T hz)).trans
            (le_max_left B 0)
    · refine (ae_restrict_mem (spaceTimeBox d T).isOpen.measurableSet).mono fun z hz ↦ ?_
      refine tendsto_const_nhds.congr' ((hφ_ev ⟨z, hz⟩).mono fun k hk ↦ ?_)
      dsimp only at hk ⊢; rw [hk]
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-- Rankine–Hugoniot jump evaluation of `bvLineDerivPairing` for the transport direction
$(v, 1)$ on a $C^1$ Heaviside shock $H_s$ against any smooth profile
$\psi \in C^\infty(\mathbb{R}^2)$, integrating over the interior-shock locus
$\{x \in (-1, 1) : s(x) \in (0, T)\}$. -/
theorem bvLineDerivPairing_heavisideShock_transport {T : ℝ} (hT : 0 < T)
    {s : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T s) (v : ℝ)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    bvLineDerivPairing 1 T (spaceTime1D v 1) (heavisideShock s) ψ =
      -∫ x in {x ∈ Set.Ioo (-1 : ℝ) 1 | shock1DProfile s x ∈ Set.Ioo 0 T},
        (1 - v * shock1DDeriv s x) * ψ (spaceTime1D x (shock1DProfile s x)) := by
  have hs_bv : TauCeti.MemBV volume (spaceTimeBox 1 T) (heavisideShock s) :=
    heavisideShock_memBV hT hs
  obtain ⟨φ, hφ_le, hφ_ev⟩ := exists_cutoff_testFunction_seq 1 T hψ
  have ht_lhs := tendsto_bvLineDerivPairing_of_cutoff hT (spaceTime1D v 1) hs_bv hψ hφ_le hφ_ev
  have hk_eq : ∀ k : ℕ, bvLineDerivPairing 1 T (spaceTime1D v 1) (heavisideShock s) (φ k) =
      -∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 - v * shock1DDeriv s x) * (φ k : _ → ℝ) (spaceTime1D x (shock1DProfile s x)) := by
    intro k
    rw [bvLineDerivPairing_testFunction (spaceTime1D v 1) hs_bv (φ k),
      ← heavisideDist_def, lineDeriv_transport_heavisideDist_apply hT hs v (φ k)]
  simp_rw [hk_eq] at ht_lhs
  let A : Set ℝ := {x ∈ Set.Ioo (-1 : ℝ) 1 | shock1DProfile s x ∈ Set.Ioo 0 T}
  have hA_meas : MeasurableSet A :=
    ((continuousOn_shock1DProfile hs).isOpen_inter_preimage isOpen_Ioo isOpen_Ioo).measurableSet
  obtain ⟨M, _, hM⟩ := exists_norm_fderiv_le_of_isShockSurface hs
  obtain ⟨C, hC⟩ := (isCompact_closedSpaceTimeBox 1 hT.le).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have _ : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have ht_int : Tendsto
      (fun k ↦ ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 - v * shock1DDeriv s x) * (φ k : _ → ℝ) (spaceTime1D x (shock1DProfile s x))) atTop
      (𝓝 (∫ x in Set.Ioo (-1 : ℝ) 1,
        A.indicator (fun x ↦ (1 - v * shock1DDeriv s x) *
          ψ (spaceTime1D x (shock1DProfile s x))) x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ ↦ (1 + |v| * M) * max C 0)
      (fun k ↦ ((continuousOn_const.sub
          (continuousOn_const.mul (continuousOn_shock1DDeriv hs))).mul
        ((φ k).continuous.comp_continuousOn (continuousOn_shock1DGraph hs))).aestronglyMeasurable
        measurableSet_Ioo)
      (integrable_const _) (fun k ↦ ?_) ?_
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      have hfac_le : ‖1 - v * shock1DDeriv s x‖ ≤ 1 + |v| * M := by
        calc
          ‖1 - v * shock1DDeriv s x‖ ≤ ‖(1 : ℝ)‖ + ‖v * shock1DDeriv s x‖ := norm_sub_le _ _
          _ = 1 + |v| * ‖shock1DDeriv s x‖ := by rw [norm_one, norm_mul, Real.norm_eq_abs]
          _ ≤ 1 + |v| * M := add_le_add_right
            (mul_le_mul_of_nonneg_left (norm_shock1DDeriv_le hs hM hx) (abs_nonneg v)) 1
      have hpt_cl : spaceTime1D x (shock1DProfile s x) ∈ closedSpaceTimeBox 1 T := by
        rw [spaceTime1D_def, spaceTimePoint_mem_closedSpaceTimeBox_iff]
        exact ⟨openCube_subset_closedCube 1 (point1D_mem_openCube hx),
          (isShockSurface_iff.mp hs).2 (openCube_subset_closedCube 1 (point1D_mem_openCube hx))⟩
      rw [norm_mul]
      exact mul_le_mul hfac_le ((hφ_le k _).trans ((hC _ hpt_cl).trans (le_max_left C 0)))
        (norm_nonneg _) (by positivity)
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      by_cases hxA : x ∈ A
      · have hz_box : spaceTime1D x (shock1DProfile s x) ∈ spaceTimeBox 1 T := by
          rw [spaceTime1D_def, spaceTimePoint_mem_spaceTimeBox_iff]
          exact ⟨point1D_mem_openCube hx, hxA.2⟩
        simp only [indicator_of_mem hxA]
        refine tendsto_const_nhds.congr' ((hφ_ev ⟨_, hz_box⟩).mono fun k hk ↦ ?_)
        dsimp only at hk ⊢; rw [hk]
      · have hz_not : spaceTime1D x (shock1DProfile s x) ∉ (spaceTimeBox 1 T : Set _) :=
          fun hm ↦ hxA ⟨hx, (spaceTimePoint_mem_spaceTimeBox_iff.mp
            ((spaceTime1D_def x (shock1DProfile s x)) ▸ hm)).2⟩
        simp only [indicator_of_notMem hxA]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        have h0 : (φ k : _ → ℝ) (spaceTime1D x (shock1DProfile s x)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hz_not ((φ k).tsupport_subset h)
        dsimp only; rw [h0, mul_zero]
  have hA_sub : A ⊆ Set.Ioo (-1 : ℝ) 1 := fun _ hx ↦ hx.1
  have hind_set : (∫ x in Set.Ioo (-1 : ℝ) 1,
        A.indicator (fun x ↦ (1 - v * shock1DDeriv s x) *
          ψ (spaceTime1D x (shock1DProfile s x))) x) =
      ∫ x in A, (1 - v * shock1DDeriv s x) * ψ (spaceTime1D x (shock1DProfile s x)) := by
    rw [MeasureTheory.setIntegral_indicator hA_meas, Set.inter_eq_self_of_subset_right hA_sub]
  rw [hind_set] at ht_int
  exact tendsto_nhds_unique ht_lhs ht_int.neg

end Papers.arxiv_2408_02497

end
