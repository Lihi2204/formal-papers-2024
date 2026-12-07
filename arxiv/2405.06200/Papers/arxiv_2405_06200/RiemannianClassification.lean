module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Pop, Iuliana Teodorescu, Razvan
   Teodorescu, "Restricted isometric compression of sparse datasets into low-dimensional
   varieties", arXiv:2405.06200 (v1), https://arxiv.org/abs/2405.06200. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PositiveSpaceForm
public import PaperLib.Geometry.Riemannian.SpaceForm
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2405_06200.RiemannianProjection
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
import TauCeti.Topology.Covering.Homeomorph

/-!
# Space-Form Classification and Gaussian Compression Moments

Formalizes the sharp repaired space-form classification theorem replacing Theorem 2.3 and the
Gaussian random-matrix covariance trace moments from Remark 2.4 of Vasile Pop, Iuliana Teodorescu,
and Razvan Teodorescu, *"Restricted isometric compression of sparse datasets into low-dimensional
varieties"* (`arXiv:2405.06200v1`).

## Main declarations

- `Papers.arxiv_2405_06200.spaceForm_classification_of_simplyConnected`:
  sharp repaired Cartan–Ambrose–Hicks space-form classification theorem for complete, simply
  connected, boundaryless, smooth `m`-dimensional Riemannian manifolds (`m ≥ 2`) of constant
  sectional curvature `c : ℝ`, establishing global Riemannian isometries to the dilated round
  `m`-sphere (`c > 0`), Euclidean space `ℝ^m` (`c = 0`), and hyperbolic `m`-space (`c < 0`).
- `Papers.arxiv_2405_06200.transpose_mul_self_specialOrthogonalGroup_mul`,
  `Papers.arxiv_2405_06200.exists_iid_stdGaussian_matrix`,
  `Papers.arxiv_2405_06200.integral_transpose_mul_self_apply`,
  `Papers.arxiv_2405_06200.integral_normalizedSampleCov_apply`,
  `Papers.arxiv_2405_06200.integral_norm_sq_mulVec`,
  `Papers.arxiv_2405_06200.integral_trace_normalizedSampleCov`,
  `Papers.arxiv_2405_06200.integral_trace_sq_transpose_mul_self`,
  `Papers.arxiv_2405_06200.integral_trace_sq_normalizedSampleCov`,
  `Papers.arxiv_2405_06200.integral_div_card_trace_sq_normalizedSampleCov_sub_marchenkoPastur`,
  `Papers.arxiv_2405_06200.tendsto_marchenkoPastur_secondMoment_gap_zero`:
  `SO(m)` left-multiplication invariance of `Aᵀ A`, existence of product probability spaces
  realizing i.i.d. `𝒩(0, 1)` compression matrices, entrywise expectation, quadratic-form
  expectation, first and second trace moments of `Aᵀ A` and `(1 / m) Aᵀ A`, exact `1 / m`
  finite-sample comparison with the Marchenko–Pastur second moment, and convergence of that gap to
  `0` as `m → ∞` (`Remark 2.4`).

## Source correspondence

- `main.tex` (`arXiv:2405.06200v1`, compiled body before
  `\end{document}`):
  - Theorem 2.3 (`main.tex:664–710`): `spaceForm_classification_of_simplyConnected` (sharp
    repaired three-geometry classification under completeness, simple connectedness, and constant
    sectional curvature `c : ℝ`; see `Papers.arxiv_2405_06200.not_theorem2_3_claim` in
    `Papers.arxiv_2405_06200.RiemannianProjection` for the counterexample refutation), and
    `transpose_mul_self_specialOrthogonalGroup_mul` (`main.tex:709`, `SO(m)` invariance of `Aᵀ A`).
  - Remark 2.4 (`main.tex:712–714`): `exists_iid_stdGaussian_matrix`,
    `integral_transpose_mul_self_apply`, `integral_normalizedSampleCov_apply`,
    `integral_norm_sq_mulVec`, `integral_trace_normalizedSampleCov`,
    `integral_trace_sq_transpose_mul_self`, `integral_trace_sq_normalizedSampleCov`,
    `integral_div_card_trace_sq_normalizedSampleCov_sub_marchenkoPastur`,
    `tendsto_marchenkoPastur_secondMoment_gap_zero`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Theorem 2.3 (`main.tex:664–710`).
-/

public section

open Bundle CovariantDerivative Function Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold Matrix
open scoped NNReal Real Topology

namespace Papers.arxiv_2405_06200

section ClassificationHelpers

private noncomputable def withMetricRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = g.toRiemannianMetric) :
    TauCeti.RiemannianIsometry I I (TauCeti.WithMetric g) M where
  toDiffeomorph := TauCeti.WithMetric.diffeomorph g ∞
  inner_mfderiv' x v w := by
    rw [show ⇑(TauCeti.WithMetric.diffeomorph g ∞) = TauCeti.WithMetric.ofWithMetric from
      TauCeti.WithMetric.coe_diffeomorph ∞, TauCeti.WithMetric.inner_def]
    have h1 : inner ℝ (mfderiv I I TauCeti.WithMetric.ofWithMetric x v)
        (mfderiv I I TauCeti.WithMetric.ofWithMetric x w) =
        RiemannianBundle.g.inner x.ofWithMetric (mfderiv I I TauCeti.WithMetric.ofWithMetric x v)
          (mfderiv I I TauCeti.WithMetric.ofWithMetric x w) := rfl
    rw [h1, hg]; rfl

private lemma norm_eq_of_heq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {p q : M} (hpq : p = q) {v : TangentSpace I p} {w : TangentSpace I q} (hvw : HEq v w) :
    ‖v‖ = ‖w‖ := by cases hpq; exact congrArg norm (eq_of_heq hvw)

private lemma starProjection_singleton_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V ≃ₗᵢ[ℝ] W) (v w : V) :
    (ℝ ∙ L v).starProjection (L w) = L ((ℝ ∙ v).starProjection w) := by
  rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    L.inner_map_map, L.norm_map, map_smul]

private lemma isNormalDomain_univ_of_forall_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] (p : M)
    (hball : ∀ {r : ℝ}, 0 < r → TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r)) :
    TauCeti.Manifold.IsNormalDomain I M p Set.univ := by
  refine ⟨isOpen_univ, mem_univ _, convex_univ.starConvex (mem_univ _),
    by rw [TauCeti.Manifold.expDomain_eq_univ_of_completeSpace], fun v _ w _ hvw ↦ ?_,
    fun ⟨v, _⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_gt (max ‖v‖ ‖w‖)
    exact (hball (lt_of_le_of_lt (le_trans (norm_nonneg v) (le_max_left _ _)) hr)).injOn
      (mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hr))
      (mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hr)) hvw
  · obtain ⟨r, hr⟩ := exists_gt ‖v‖
    exact (hball (lt_of_le_of_lt (norm_nonneg v) hr)).isLocalDiffeomorphOn
      ⟨v, mem_ball_zero_iff.2 hr⟩

private lemma isNormalDomain_ball_of_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : TauCeti.RiemannianIsometry I J M N) {p : M} {r : ℝ}
    (hU : TauCeti.Manifold.IsNormalDomain J N (Φ p) (Metric.ball 0 r)) :
    TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r) := by
  have hr : 0 < r := by simpa [mem_ball_zero_iff] using hU.zero_mem
  have hmaps : MapsTo (mfderiv I J Φ p) (Metric.ball (0 : TangentSpace I p) r)
      (Metric.ball (0 : TangentSpace J (Φ p)) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, Φ.norm_mfderiv]; exact mem_ball_zero_iff.1 hv
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr),
    fun v hv ↦ Φ.mfderiv_mem_expDomain_iff.1 (hU.subset_expDomain (hmaps hv)),
    fun v hv w hw hvw ↦ Φ.mfderiv_injective p (hU.injOn (hmaps hv) (hmaps hw) (by
      rw [Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv, hvw])),
    fun ⟨v, hv⟩ ↦ ?_⟩
  let dΦ := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
  have hdΦ_apply (w : TangentSpace I p) : dΦ w = mfderiv I J Φ p w :=
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) w
  have hcomp : TauCeti.Manifold.riemannianExp I M p =
      Φ.symm ∘ (TauCeti.Manifold.riemannianExp J N (Φ p) ∘ dΦ) := by
    funext w
    simp only [Function.comp_apply, hdΦ_apply, Φ.riemannianExp_mfderiv, Φ.symm_apply_apply]
  have hld1 :
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J (Φ p)) ∞ dΦ v := by
    have h := dΦ.toDiffeomorph.isLocalDiffeomorph v
    rwa [ContinuousLinearEquiv.coe_toDiffeomorph] at h
  have hld2 := hU.isLocalDiffeomorphOn ⟨dΦ v, by rw [hdΦ_apply]; exact hmaps hv⟩
  have hld3 := Φ.symm.toDiffeomorph.isLocalDiffeomorph
    (TauCeti.Manifold.riemannianExp J N (Φ p) (dΦ v))
  rw [hcomp]
  exact IsLocalDiffeomorphAt.comp
    (hf := IsLocalDiffeomorphAt.comp (hf := hld1) (hg := hld2)) (hg := hld3)

end ClassificationHelpers

/-! ### 1. Sharp Repaired Space-Form Classification Theorem -/

section SpaceFormClassification

private lemma isLocalRiemannianIsometry_riemannianExp_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f)
    (p : M) {v : TangentSpace I p} (hv : v ∈ TauCeti.Manifold.expDomain I M p) :
    mfderiv I J f p v ∈ TauCeti.Manifold.expDomain J N (f p) ∧
    f (TauCeti.Manifold.riemannianExp I M p v) =
      TauCeti.Manifold.riemannianExp J N (f p) (mfderiv I J f p v) := by
  set γ := TauCeti.Manifold.maximalGeodesic I M p v
  set s := TauCeti.Manifold.geodesicInterval I M p v
  have hγ := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p v
  have h0s : (0 : ℝ) ∈ s := TauCeti.Manifold.zero_mem_geodesicInterval
  have h1s : (1 : ℝ) ∈ s := TauCeti.Manifold.mem_expDomain_iff.1 hv
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.mp TauCeti.Manifold.isOpen_geodesicInterval 0 h0s
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp TauCeti.Manifold.isOpen_geodesicInterval 1 h1s
  set a : ℝ := -(ε₀ / 2); set b : ℝ := 1 + ε₁ / 2
  have has : a ∈ s := hb₀ (by simp [a, abs_of_pos hε₀]; linarith)
  have hbs : b ∈ s := hb₁ (by simp [b, abs_of_pos hε₁]; linarith)
  have hab_sub : Ioo a b ⊆ s :=
    Ioo_subset_Icc_self.trans (TauCeti.Manifold.ordConnected_geodesicInterval.out has hbs)
  have h0ab : (0 : ℝ) ∈ Ioo a b := ⟨by simp [a]; linarith, by simp [b]; linarith⟩
  have h1ab : (1 : ℝ) ∈ Ioo a b := ⟨by simp [a]; linarith, by simp [b]; linarith⟩
  have hγ_ab := hγ.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo a b) hab_sub
  have hfrom : TauCeti.Manifold.IsGeodesicCurveOnFrom J (f ∘ γ) (Ioo a b)
      (f p) (mfderiv I J f p v) := by
    refine ⟨hf.isGeodesicCurveOn_comp hγ_ab, h0ab, ?_⟩
    have hinitial : TotalSpace.mk' E (γ 0) (TauCeti.Manifold.curveVelocityWithin I γ (Ioo a b) 0) =
        TotalSpace.mk' E p v := by
      rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0ab),
        ← TauCeti.Manifold.curveVelocityWithin_of_mem_nhds
          (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds h0s)]
      exact hγ.initial_eq
    have hlift := TauCeti.Manifold.tangentMap_curveVelocityLiftWithin
      (hf.mdifferentiableAt (γ 0)) (hγ_ab.mdifferentiableOn 0 h0ab)
      (hγ_ab.uniqueDiffOn 0 h0ab).uniqueMDiffWithinAt
    calc TotalSpace.mk' F ((f ∘ γ) 0) (TauCeti.Manifold.curveVelocityWithin J (f ∘ γ) (Ioo a b) 0)
        = TauCeti.Manifold.curveVelocityLiftWithin J (f ∘ γ) (Ioo a b) 0 :=
          (TauCeti.Manifold.curveVelocityLiftWithin_apply (I := J) (f ∘ γ) (Ioo a b) 0).symm
      _ = tangentMap I J f (TauCeti.Manifold.curveVelocityLiftWithin I γ (Ioo a b) 0) :=
          hlift.symm
      _ = tangentMap I J f (TotalSpace.mk' E p v) := by
          simpa only [TauCeti.Manifold.curveVelocityLiftWithin_apply] using
            congrArg (tangentMap I J f) hinitial
      _ = TotalSpace.mk' F (f p) (mfderiv I J f p v) :=
          TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
  refine ⟨TauCeti.Manifold.mem_expDomain_iff.2 (hfrom.subset_geodesicInterval h1ab), ?_⟩
  simpa only [TauCeti.Manifold.riemannianExp_def, Function.comp_apply] using
    (hfrom.eqOn_maximalGeodesic h1ab).symm

section NonposCurvatureCovering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]

omit [IsRiemannianManifold I M] in
private lemma isLocalRiemannianIsometry_expCompLinearCompExpSymm
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {c : ℝ}
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) c)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (p₀ : M) (q₀ : N)
    (hM_univ : TauCeti.Manifold.expDomain I M p₀ = Set.univ)
    (hN_univ : TauCeti.Manifold.expDomain J N q₀ = Set.univ)
    (hN_norm : TauCeti.Manifold.IsNormalDomain J N q₀ Set.univ)
    (L : TangentSpace J q₀ ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    let hN_ld := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr hN_norm.isLocalDiffeomorphOn
    let hN_bij : Bijective (TauCeti.Manifold.riemannianExp J N q₀) :=
      ⟨injOn_univ.mp hN_norm.injOn, fun y ↦
        (TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hN_univ y).imp fun _ h ↦ h.1⟩
    let φ_N := hN_ld.diffeomorphOfBijective hN_bij
    TauCeti.IsLocalRiemannianIsometry J I
      (fun x : N ↦ TauCeti.Manifold.riemannianExp I M p₀ (L (φ_N.symm x))) := by
  intro hN_ld hN_bij φ_N
  set f : N → M := fun x ↦ TauCeti.Manifold.riemannianExp I M p₀ (L (φ_N.symm x))
  have hexpM_sm := contMDiffOn_univ.mp
    (hM_univ ▸ TauCeti.Manifold.contMDiffOn_riemannianExp (I := I) (M := M) p₀)
  have hf_sm : ContMDiff J I ∞ f := hexpM_sm.comp
    ((L : TangentSpace J q₀ →L[ℝ] TangentSpace I p₀).contMDiff.comp φ_N.symm.contMDiff)
  have hinner : ∀ (x : N) (u₁ u₂ : TangentSpace J x),
      inner ℝ (mfderiv J I f x u₁) (mfderiv J I f x u₂) = inner ℝ u₁ u₂ := by
    intro x u₁ u₂; set v := φ_N.symm x
    let dφ_symm : TangentSpace J x →L[ℝ] TangentSpace J q₀ :=
      mfderiv J 𝓘(ℝ, TangentSpace J q₀) φ_N.symm x
    have hd_symm := φ_N.symm.contMDiff.mdifferentiableAt (x := x) (by norm_num)
    have hd_L := ContinuousLinearEquiv.mdifferentiableAt
      (L : TangentSpace J q₀ ≃L[ℝ] TangentSpace I p₀) (x := v)
    have hd_expM := (hexpM_sm (L v)).mdifferentiableAt (by norm_num)
    have hd_expN := ((contMDiffOn_univ.mp (hN_univ ▸ TauCeti.Manifold.contMDiffOn_riemannianExp
      (I := J) (M := N) q₀)) v).mdifferentiableAt (by norm_num)
    have hdf (u : TangentSpace J x) : mfderiv J I f x u =
        mfderiv 𝓘(ℝ, TangentSpace I p₀) I (TauCeti.Manifold.riemannianExp I M p₀) (L v)
          (L (dφ_symm u)) := by
      have h1 := mfderiv_comp_apply x hd_expM (hd_L.comp x hd_symm) u
      have h2 := mfderiv_comp_apply x hd_L hd_symm u
      rw [ContinuousLinearEquiv.mfderiv_eq (L : TangentSpace J q₀ ≃L[ℝ] TangentSpace I p₀)] at h2
      exact h1.trans (congrArg _ h2)
    have hk_id : (TauCeti.Manifold.riemannianExp J N q₀ ∘ φ_N.symm) = id := by
      ext y; rw [Function.comp_apply,
        ← IsLocalDiffeomorph.coe_diffeomorphOfBijective hN_ld hN_bij, φ_N.apply_symm_apply, id_eq]
    have hdk (u : TangentSpace J x) :
        mfderiv J J (TauCeti.Manifold.riemannianExp J N q₀ ∘ φ_N.symm) x u =
          mfderiv 𝓘(ℝ, TangentSpace J q₀) J (TauCeti.Manifold.riemannianExp J N q₀) v
            (dφ_symm u) :=
      mfderiv_comp_apply x hd_expN hd_symm u
    rw [hdf u₁, hdf u₂]
    have hcurvM := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (hM_univ ▸ mem_univ (L v)) (fun t _ ↦ hKM.hasSectionalCurvatureAt _)
      (L (dφ_symm u₁)) (L (dφ_symm u₂))
    have hcurvN := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (hN_univ ▸ mem_univ v) (fun t _ ↦ hKN.hasSectionalCurvatureAt _)
      (dφ_symm u₁) (dφ_symm u₂)
    rw [hcurvM, L.norm_map, starProjection_singleton_linearIsometryEquiv,
      starProjection_singleton_linearIsometryEquiv, ← map_sub, ← map_sub,
      L.inner_map_map, L.inner_map_map, ← hcurvN, ← hdk u₁, ← hdk u₂, hk_id]
    simp only [mfderiv_id, ContinuousLinearMap.coe_id', id_eq]
    have hvx : TauCeti.Manifold.riemannianExp J N q₀ v = x := congrFun hk_id x
    generalize TauCeti.Manifold.riemannianExp J N q₀ v = y at hvx ⊢
    subst hvx; rfl
  refine ⟨hf_sm, fun x ↦ ?_, hinner⟩
  have hinj : Injective (mfderiv J I f x) := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hnu : ‖mfderiv J I f x u‖ = ‖u‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner x u u]
    rw [hu, norm_zero] at hnu; exact norm_eq_zero.1 hnu.symm
  have hfin : Module.finrank ℝ (TangentSpace J x) = Module.finrank ℝ (TangentSpace I (f x)) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hdim]
  exact ⟨(LinearMap.linearEquivOfInjective
    (mfderiv J I f x).toLinearMap hinj hfin).toContinuousLinearEquiv, rfl⟩

private lemma exists_preimage_of_mem_normalBall [CompleteSpace N]
    {f : N → M} (hf : TauCeti.IsLocalRiemannianIsometry J I f)
    {q : M} {r : ℝ} (hr : 0 < r)
    (hqnorm : TauCeti.Manifold.IsNormalDomain I M q (Metric.ball 0 r))
    (y : N) (hy : dist (f y) q < r / 2) :
    ∃ p : N, f p = q ∧ dist p y < r / 2 := by
  have hqhalf := hqnorm.ball (Metric.ball_subset_ball (by linarith)) (half_pos hr)
  have hfy_mem : f y ∈ TauCeti.Manifold.riemannianExp I M q '' Metric.ball 0 (r / 2) := by
    rw [hqnorm.image_riemannianExp_ball (Metric.ball_subset_ball (by linarith)),
      Metric.mem_eball', edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).2 hy
  obtain ⟨u, hu, huq⟩ := hfy_mem
  have hu_norm : ‖u‖ < r / 2 := mem_ball_zero_iff.mp hu
  set γ := TauCeti.Manifold.maximalGeodesic I M q u
  set s := TauCeti.Manifold.geodesicInterval I M q u
  have hγ := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic q u
  have h0s : (0 : ℝ) ∈ s := TauCeti.Manifold.zero_mem_geodesicInterval
  have h1s : (1 : ℝ) ∈ s := TauCeti.Manifold.mem_expDomain_iff.1 (hqhalf.subset_expDomain hu)
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp TauCeti.Manifold.isOpen_geodesicInterval 0 h0s
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp TauCeti.Manifold.isOpen_geodesicInterval 1 h1s
  set a : ℝ := -(ε₀ / 2); set b : ℝ := 1 + ε₁ / 2
  have has : a ∈ s := hball₀ (by simp [a, abs_of_pos hε₀]; linarith)
  have hbs : b ∈ s := hball₁ (by simp [b, abs_of_pos hε₁]; linarith)
  have hab_sub : Ioo a b ⊆ s :=
    Ioo_subset_Icc_self.trans (TauCeti.Manifold.ordConnected_geodesicInterval.out has hbs)
  set c_rev : ℝ → M := γ ∘ fun t : ℝ ↦ (-1 : ℝ) * t + 1
  set U_rev := Ioo (1 - b) (1 - a)
  have hrev_geo : TauCeti.Manifold.IsGeodesicCurveOn I c_rev U_rev :=
    hγ.isGeodesicCurveOn.comp_affine (-1) 1 (uniqueDiffOn_Ioo _ _) fun t ht ↦ by
      rcases ht with ⟨ht1, ht2⟩; dsimp only [U_rev, a, b] at ht1 ht2
      exact hab_sub ⟨show -(ε₀ / 2) < (-1 : ℝ) * t + 1 by linarith,
        show (-1 : ℝ) * t + 1 < 1 + ε₁ / 2 by linarith⟩
  have h0_rev : (0 : ℝ) ∈ U_rev :=
    ⟨by dsimp only [U_rev, b]; linarith, by dsimp only [U_rev, a]; linarith⟩
  have h1_rev : (1 : ℝ) ∈ U_rev :=
    ⟨by dsimp only [U_rev, b]; linarith, by dsimp only [U_rev, a]; linarith⟩
  have hrev_0 : c_rev 0 = f y := by
    dsimp only [c_rev, Function.comp_apply, γ]
    rw [show (-1 : ℝ) * 0 + 1 = 1 by ring, ← TauCeti.Manifold.riemannianExp_def]; exact huq
  set u_rev0 := TauCeti.Manifold.curveVelocity I c_rev 0
  set u_y : TangentSpace I (f y) := hrev_0 ▸ u_rev0
  have hu_y_norm : ‖u_y‖ < r / 2 := by
    have hspeed := hrev_geo.norm_curveVelocityWithin_eq isPreconnected_Ioo h0_rev h1_rev
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0_rev),
      TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h1_rev)] at hspeed
    have hd1 : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) * t + 1) (-1) 1 := by
      simpa using (hasDerivAt_const_mul (-1 : ℝ) (x := 1)).add_const 1
    have hγ0_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ ((-1 : ℝ) * 1 + 1) := by
      simpa only [neg_mul, one_mul, neg_add_cancel] using
        (hγ.isGeodesicCurveOn.mdifferentiableOn 0 h0s).mdifferentiableAt
          (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds h0s)
    have hvel1_norm : ‖TauCeti.Manifold.curveVelocity I c_rev 1‖ =
        ‖TauCeti.Manifold.curveVelocity I γ 0‖ := by
      have h1 := congrArg norm (TauCeti.Manifold.curveVelocity_comp hd1 hγ0_md)
      rw [norm_smul, norm_neg, norm_one, one_mul] at h1
      have hpt : γ ((-1 : ℝ) * 1 + 1) = γ 0 := congrArg γ (by ring)
      have hvel_heq : HEq (TauCeti.Manifold.curveVelocity I γ ((-1 : ℝ) * 1 + 1))
          (TauCeti.Manifold.curveVelocity I γ 0) := by
        rw [show ((-1 : ℝ) * 1 + 1 : ℝ) = 0 by ring]
      exact h1.trans (norm_eq_of_heq hpt hvel_heq)
    have hnorm0 : ‖TauCeti.Manifold.curveVelocity I γ 0‖ = ‖u‖ :=
      norm_eq_of_heq hγ.base_eq ((heq_of_eq (TauCeti.Manifold.curveVelocityWithin_of_mem_nhds
        (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds h0s)).symm).trans hγ.velocity_heq)
    have hnorm_cast : ‖u_y‖ = ‖u_rev0‖ := norm_eq_of_heq hrev_0.symm (by
      generalize hc0 : c_rev 0 = z at hrev_0 u_rev0 ⊢; subst hrev_0; rfl)
    rw [hnorm_cast]; change ‖TauCeti.Manifold.curveVelocity I c_rev 0‖ < r / 2
    rw [hspeed, hvel1_norm, hnorm0]; exact hu_norm
  obtain ⟨e_y, he_y⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv y
  set v_y := e_y.symm u_y
  have hv_y_dom : v_y ∈ TauCeti.Manifold.expDomain J N y := by
    rw [TauCeti.Manifold.expDomain_eq_univ_of_completeSpace y]; exact mem_univ _
  refine ⟨TauCeti.Manifold.riemannianExp J N y v_y, ?_, ?_⟩
  · rw [(isLocalRiemannianIsometry_riemannianExp_comp hf y hv_y_dom).2,
      show mfderiv J I f y v_y = u_y by rw [← he_y v_y, e_y.apply_symm_apply]]
    have hrev_from : TauCeti.Manifold.IsGeodesicCurveOnFrom I c_rev U_rev (f y) u_y := by
      refine ⟨hrev_geo, h0_rev, ?_⟩
      rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0_rev)]
      change TotalSpace.mk' E (c_rev 0) u_rev0 = TotalSpace.mk' E (f y) (hrev_0 ▸ u_rev0)
      generalize hc0 : c_rev 0 = z at hrev_0 u_rev0 ⊢; subst hrev_0; rfl
    have h1 : TauCeti.Manifold.maximalGeodesic I M (f y) u_y 1 = c_rev 1 :=
      hrev_from.eqOn_maximalGeodesic h1_rev
    have h2 : c_rev 1 = q := by
      dsimp only [c_rev, Function.comp_apply, γ]
      rw [show (-1 : ℝ) * 1 + 1 = 0 by ring]; exact TauCeti.Manifold.maximalGeodesic_zero q u
    rw [TauCeti.Manifold.riemannianExp_def, h1]; exact h2
  · rw [dist_comm]
    exact (TauCeti.Manifold.dist_riemannianExp_le y v_y).trans_lt
      (by simpa only [v_y, e_y.symm.norm_map] using hu_y_norm)

private lemma isCoveringMap_of_isLocalRiemannianIsometry_complete
    [CompleteSpace N] [ConnectedSpace M] [Nonempty N]
    {f : N → M} (hf : TauCeti.IsLocalRiemannianIsometry J I f) :
    IsCoveringMap f := by
  have hlocDiffeo : IsLocalDiffeomorph J I ∞ f :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) hf.isInvertible_mfderiv
  have hopenCov : IsOpenMap f := hlocDiffeo.isLocalHomeomorph.isOpenMap
  have hsurj : Surjective f := by
    rw [← range_eq_univ]
    refine IsClopen.eq_univ ⟨?_, hopenCov.isOpen_range⟩ (range_nonempty f)
    rw [← closure_subset_iff_isClosed]; intro q hq
    obtain ⟨r, hr, hqnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) q
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hq (r / 2) (half_pos hr)
    rw [dist_comm] at hy
    exact (exists_preimage_of_mem_normalBall hf hr hqnorm y hy).imp fun _ h ↦ h.1
  intro q
  obtain ⟨r, hr, hqnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) q
  have hqhalf := hqnorm.ball (Metric.ball_subset_ball (by linarith)) (half_pos hr)
  set V : Set M := Metric.ball q (r / 2)
  have hV_eq : V = TauCeti.Manifold.riemannianExp I M q '' Metric.ball 0 (r / 2) := by
    rw [hqnorm.image_riemannianExp_ball (Metric.ball_subset_ball (by linarith))]
    ext y; simp only [V, Metric.mem_ball, Metric.mem_eball', edist_dist]; rw [dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).symm
  have _ : Nonempty (f ⁻¹' {q}) := by obtain ⟨p, hp⟩ := hsurj q; exact ⟨⟨p, hp⟩⟩
  have _ : Nonempty (M → N) := ⟨fun _ ↦ Classical.arbitrary N⟩
  have _ : DiscreteTopology (f ⁻¹' {q}) :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun p _ ↦ by
      obtain ⟨e, he1, he2⟩ := hlocDiffeo.isLocalHomeomorph p; exact ⟨e, he1, he2.symm⟩).1
  set U : (f ⁻¹' {q}) → Set N := fun p ↦ Metric.ball p.1 (r / 2)
  have hU_eq (p : N) : Metric.ball p (r / 2) =
      TauCeti.Manifold.riemannianExp J N p '' Metric.ball 0 (r / 2) := by
    ext y; constructor
    · intro hy
      obtain ⟨v, hv_exp, hv_norm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
        (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := J) (M := N) p) y
      exact ⟨v, by rw [mem_ball_zero_iff, hv_norm, dist_comm]; exact hy, hv_exp⟩
    · rintro ⟨v, hv, rfl⟩; rw [Metric.mem_ball, dist_comm]
      exact (TauCeti.Manifold.dist_riemannianExp_le p v).trans_lt (mem_ball_zero_iff.mp hv)
  have hU_im_inj : ∀ p : f ⁻¹' {q}, f '' U p = V ∧ (U p).InjOn f := by
    rintro ⟨p, hp⟩; have hp' : f p = q := hp; subst hp'
    obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv p
    have hcomp (v : TangentSpace J p) : f (TauCeti.Manifold.riemannianExp J N p v) =
        TauCeti.Manifold.riemannianExp I M (f p) (mfderiv J I f p v) :=
      (isLocalRiemannianIsometry_riemannianExp_comp hf p
        (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := J) (M := N) p ▸ mem_univ v)).2
    constructor
    · change f '' Metric.ball p (r / 2) = V
      rw [hU_eq p, Set.image_image, hV_eq]; ext y; constructor
      · rintro ⟨v, hv, rfl⟩; dsimp only; rw [hcomp v]
        exact ⟨e v, by rw [mem_ball_zero_iff, e.norm_map]; exact mem_ball_zero_iff.mp hv,
          by rw [he v]⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨e.symm w,
          (by rw [mem_ball_zero_iff, e.symm.norm_map]; exact mem_ball_zero_iff.mp hw), ?_⟩
        dsimp only; rw [hcomp (e.symm w), ← he, e.apply_symm_apply]
    · intro y₁ hy₁ y₂ hy₂ hEq
      change y₁ ∈ Metric.ball p (r / 2) at hy₁; change y₂ ∈ Metric.ball p (r / 2) at hy₂
      rw [hU_eq p] at hy₁ hy₂; obtain ⟨v₁, hv₁, rfl⟩ := hy₁; obtain ⟨v₂, hv₂, rfl⟩ := hy₂
      rw [hcomp v₁, hcomp v₂] at hEq
      have h1 : mfderiv J I f p v₁ ∈ Metric.ball 0 (r / 2) := by
        rw [← he v₁, mem_ball_zero_iff, e.norm_map]; exact mem_ball_zero_iff.mp hv₁
      have h2 : mfderiv J I f p v₂ ∈ Metric.ball 0 (r / 2) := by
        rw [← he v₂, mem_ball_zero_iff, e.norm_map]; exact mem_ball_zero_iff.mp hv₂
      rw [hf.mfderiv_injective p (hqhalf.injOn h1 h2 hEq)]
  have hdisj : Pairwise (Disjoint on U) := by
    rintro ⟨p₁_val, hp₁⟩ ⟨p₂_val, hp₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂; apply hne
    have hp₁' : f p₁_val = q := hp₁; have hp₂' : f p₂_val = q := hp₂; subst hp₁'
    have hdist : dist p₁_val p₂_val < r := by
      have htri := dist_triangle p₁_val y p₂_val; rw [dist_comm y p₂_val] at htri
      linarith [Metric.mem_ball'.mp hy₁, Metric.mem_ball'.mp hy₂]
    obtain ⟨v, hv_exp, hv_norm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
      (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := J) (M := N) p₁_val) p₂_val
    have hcomp := (isLocalRiemannianIsometry_riemannianExp_comp hf p₁_val
      (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := J) (M := N) p₁_val ▸ mem_univ v)).2
    rw [hv_exp, hp₂'] at hcomp
    obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv p₁_val
    have hdv_mem : mfderiv J I f p₁_val v ∈ Metric.ball 0 r := by
      rw [← he v, mem_ball_zero_iff, e.norm_map, hv_norm]; exact hdist
    have hdv0 := hqnorm.injOn hdv_mem (Metric.mem_ball_self hr)
      (by rw [← hcomp, TauCeti.Manifold.riemannianExp_zero])
    have hp_eq : p₁_val = p₂_val := by
      rw [← hv_exp, hf.mfderiv_injective p₁_val (hdv0.trans (map_zero _).symm),
        TauCeti.Manifold.riemannianExp_zero]
    ext1; exact hp_eq
  refine IsEvenlyCovered.of_trivialization (t := Metric.isOpen_ball.trivializationDiscrete U V
    (fun p W hWV ↦ ⟨fun hW ↦ (hW.preimage hf.contMDiff.continuous).inter Metric.isOpen_ball,
      fun hW ↦ by
        rw [← (show f '' (f ⁻¹' W ∩ U p) = W by
          rw [Set.image_preimage_inter, (hU_im_inj p).1, Set.inter_eq_left.mpr hWV])]
        exact hopenCov _ hW⟩)
    (fun p ↦ (hU_im_inj p).2)
    (fun p ↦ by rw [← (hU_im_inj p).1]; exact Set.surjOn_image f (U p)) hdisj fun y hy ↦ by
      obtain ⟨p, hpq, hpy⟩ :=
        exists_preimage_of_mem_normalBall hf hr hqnorm y (Metric.mem_ball.mp hy)
      rw [dist_comm] at hpy
      exact Set.mem_iUnion.mpr ⟨⟨p, hpq⟩, Metric.mem_ball.mpr hpy⟩)
    (Metric.mem_ball_self (half_pos hr))

private lemma exists_riemannianIsometry_of_nonpos_const_curvature
    [SimplyConnectedSpace M] [CompleteSpace M]
    [SimplyConnectedSpace N] [CompleteSpace N]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {c : ℝ}
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) c)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (q₀ : N) (hN_norm : TauCeti.Manifold.IsNormalDomain J N q₀ Set.univ) :
    Nonempty (TauCeti.RiemannianIsometry J I N M) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  let L := linearIsometryEquivOfFinrankEq (show Module.finrank ℝ (TangentSpace J q₀) =
      Module.finrank ℝ (TangentSpace I p₀) by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hdim])
  let hN_ld := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr hN_norm.isLocalDiffeomorphOn
  let hN_bij : Bijective (TauCeti.Manifold.riemannianExp J N q₀) :=
    ⟨injOn_univ.mp hN_norm.injOn, fun y ↦
      (TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
        (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := J) (M := N) q₀) y).imp
        fun _ h ↦ h.1⟩
  let φ_N := hN_ld.diffeomorphOfBijective hN_bij
  let f : N → M := fun x ↦ TauCeti.Manifold.riemannianExp I M p₀ (L (φ_N.symm x))
  have hf_loc := isLocalRiemannianIsometry_expCompLinearCompExpSymm hdim hKM hKN p₀ q₀
    (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace p₀)
    (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace q₀) hN_norm L
  have hfq₀ : f q₀ = p₀ := by
    have h0 : φ_N.symm q₀ = 0 := φ_N.injective (by
      change φ_N (φ_N.symm q₀) = φ_N 0
      rw [φ_N.apply_symm_apply, IsLocalDiffeomorph.coe_diffeomorphOfBijective hN_ld hN_bij,
        TauCeti.Manifold.riemannianExp_zero])
    simp only [f, h0, map_zero, TauCeti.Manifold.riemannianExp_zero]
  have _ : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have _ : LocallyPathConnectedSpace N := J.locallyPathConnectedSpace_of_chartedSpace N
  obtain ⟨h, -, hh⟩ := IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
    (isCoveringMap_of_isLocalRiemannianIsometry_complete hf_loc)
    (Homeomorph.refl M).isCoveringMap hfq₀ rfl
  have hbij : Bijective f := by
    rw [show f = h from funext fun x ↦ (congrFun hh x).symm]; exact h.bijective
  have hld := TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf_loc.contMDiff (by simp)
    hf_loc.isInvertible_mfderiv
  let φ := hld.diffeomorphOfBijective hbij
  refine ⟨⟨φ, fun x v w ↦ ?_⟩⟩
  rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective hld hbij]; exact hf_loc.inner_mfderiv x v w

end NonposCurvatureCovering

private noncomputable def unitSphereRescaleDiffeomorph
    (m : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hc : 0 < c)
    (Φ : TauCeti.RiemannianIsometry (𝓡 m) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₘ⟮𝓡 m, I⟯
      TauCeti.WithMetric ((Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).rescale
        (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) :=
  ((TauCeti.WithMetric.diffeomorph (TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)
    (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc))) ∞).symm.trans
    Φ.toDiffeomorph).trans (TauCeti.WithMetric.diffeomorph
      ((Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).rescale
        (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) ∞).symm

private lemma unitSphereRescaleDiffeomorph_inner
    (m : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hc : 0 < c)
    (Φ : TauCeti.RiemannianIsometry (𝓡 m) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (v w : TangentSpace (𝓡 m) z) :
    c * inner ℝ
      (mfderiv (𝓡 m) I
        (TauCeti.WithMetric.ofWithMetric ∘ unitSphereRescaleDiffeomorph m hc Φ) z v)
      (mfderiv (𝓡 m) I
        (TauCeti.WithMetric.ofWithMetric ∘ unitSphereRescaleDiffeomorph m hc Φ) z w) =
    inner ℝ v w := by
  have hr : 0 < 1 / Real.sqrt c := one_div_pos.mpr (Real.sqrt_pos.mpr hc)
  let gS := TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (1 / Real.sqrt c) hr
  let d₁ := (TauCeti.WithMetric.diffeomorph gS ∞).symm
  have hcomp_eq :
      (TauCeti.WithMetric.ofWithMetric ∘ unitSphereRescaleDiffeomorph m hc Φ) =
        Φ.toDiffeomorph ∘ d₁ := by
    ext x
    simp only [unitSphereRescaleDiffeomorph, d₁, Diffeomorph.coe_trans, Function.comp_apply,
      TauCeti.WithMetric.coe_diffeomorph_symm]; rfl
  rw [hcomp_eq]
  have hd1 := d₁.contMDiff.mdifferentiableAt (x := z) (by norm_num)
  have hd2 := Φ.toDiffeomorph.contMDiff.mdifferentiableAt (x := d₁ z) (by norm_num)
  rw [mfderiv_comp_apply z hd2 hd1 v, mfderiv_comp_apply z hd2 hd1 w]
  dsimp only [d₁]; rw [TauCeti.WithMetric.coe_diffeomorph_symm]
  set z₀ := TauCeti.WithMetric.toWithMetric gS z
  set u₁ := mfderiv (𝓡 m) (𝓡 m) (TauCeti.WithMetric.toWithMetric gS) z v
  set u₂ := mfderiv (𝓡 m) (𝓡 m) (TauCeti.WithMetric.toWithMetric gS) z w
  have hΦ : inner ℝ (mfderiv (𝓡 m) I Φ z₀ u₁) (mfderiv (𝓡 m) I Φ z₀ u₂) =
      inner ℝ v w / c := by
    rw [Φ.inner_mfderiv]; dsimp only [z₀, u₁, u₂]
    rw [TauCeti.WithMetric.inner_def (I := 𝓡 m) (g := gS),
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (I := 𝓡 m) (g := gS),
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (I := 𝓡 m) (g := gS),
      TauCeti.sphereRoundMetricOfRadius_inner hr]
    have hrc : (1 / Real.sqrt c) ^ 2 = c⁻¹ := by rw [one_div, inv_pow, Real.sq_sqrt hc.le]
    rw [hrc, div_eq_inv_mul]
  change c * inner ℝ (mfderiv (𝓡 m) I Φ z₀ u₁) (mfderiv (𝓡 m) I Φ z₀ u₂) = inner ℝ v w
  rw [hΦ, mul_div_cancel₀ _ hc.ne']

/-- **Sharp repaired space-form classification theorem**: every complete, simply connected,
boundaryless, smooth `m`-dimensional Riemannian manifold (`m ≥ 2`) of constant sectional curvature
`c : ℝ` is globally isometric to the dilated `m`-sphere (`c > 0`), `ℝ^m` (`c = 0`), or hyperbolic
`m`-space (`c < 0`). -/
theorem spaceForm_classification_of_simplyConnected {m : ℕ} (hm : 2 ≤ m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = m) {c : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) c) :
    (∀ hc : 0 < c,
      Nonempty (TauCeti.RiemannianIsometry (𝓡 m) I
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)
          (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M) ∧
      Nonempty (TauCeti.RiemannianIsometry (𝓡 m) I
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
        (TauCeti.WithMetric ((Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).rescale
          (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))))) ∧
    (c = 0 → Nonempty (TauCeti.RiemannianIsometry (𝓡 m) I (EuclideanSpace ℝ (Fin m)) M)) ∧
    (∀ hc : c < 0, Nonempty (TauCeti.RiemannianIsometry
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (m - 1)) × ℝ)) I
      (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric (m - 1) hc)) M)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hd : 1 ≤ d := by omega
  refine ⟨fun hc ↦ ?_, fun hc0 ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨Φ⟩ := TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius hd hdim hc hK
    let ψ := unitSphereRescaleDiffeomorph (d + 1) hc Φ
    refine ⟨⟨Φ⟩, ⟨{ toDiffeomorph := ψ, inner_mfderiv' := fun z v w ↦ ?_ }⟩⟩
    rw [TauCeti.WithMetric.inner_def, ContMDiffRiemannianMetric.rescale_inner,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    have hcomp (u : TangentSpace (𝓡 (d + 1)) z) :
        mfderiv I I TauCeti.WithMetric.ofWithMetric (ψ z)
          (mfderiv (𝓡 (d + 1)) I ψ z u) =
        mfderiv (𝓡 (d + 1)) I (TauCeti.WithMetric.ofWithMetric ∘ ψ) z u :=
      (mfderiv_comp_apply z ((TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiableAt
        (x := ψ z) one_ne_zero) (ψ.contMDiff.mdifferentiableAt (x := z) (by norm_num)) u).symm
    rw [hcomp v, hcomp w]
    exact unitSphereRescaleDiffeomorph_inner (d + 1) hc Φ z v w
  · subst hc0
    exact exists_riemannianIsometry_of_nonpos_const_curvature (by simp [hdim]) hK
      (TauCeti.hasConstantSectionalCurvature_euclideanSpace d) 0
      (isNormalDomain_univ_of_forall_ball (0 : EuclideanSpace ℝ (Fin (d + 1))) fun hr0 ↦
        TauCeti.Manifold.isNormalDomain_ball_model_space (0 : EuclideanSpace ℝ (Fin (d + 1))) hr0)
  · change Nonempty (TauCeti.RiemannianIsometry 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) I
      (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hc)) M)
    set F_hyp := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ); set J_hyp := 𝓘(ℝ, F_hyp)
    set g_hyp := TauCeti.hyperbolicModelMetric d hc; set N := TauCeti.WithMetric g_hyp
    have _ : T3Space N := (TauCeti.WithMetric.homeomorph g_hyp).isEmbedding.t3Space
    have _ : PreconnectedSpace N := DenseRange.preconnectedSpace
      (TauCeti.WithMetric.homeomorph g_hyp).symm.surjective.denseRange
      (TauCeti.WithMetric.homeomorph g_hyp).symm.continuous
    let _ : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric J_hyp N
    let _ : RiemannianBundle (fun x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace J_hyp x) := ⟨g_hyp.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle J_hyp ∞ F_hyp
        (fun x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦ TangentSpace J_hyp x) :=
      Bundle.instIsContMDiffRiemannianBundle g_hyp
    let _ : IsContinuousRiemannianBundle F_hyp
        (fun x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦ TangentSpace J_hyp x) :=
      Bundle.instIsContinuousRiemannianBundle g_hyp.toContinuousRiemannianMetric
    let Φ_hyp := withMetricRiemannianIsometry g_hyp rfl
    have _ : CompleteSpace N := by
      let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
        TauCeti.MetricSpace.ofRiemannianMetric J_hyp
          (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      exact (IsometryClass.toIsometryEquiv Φ_hyp).completeSpace_iff.2
        (TauCeti.completeSpace_hyperbolicModel d hc)
    set q₀ : N := TauCeti.WithMetric.toWithMetric g_hyp
      (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)))
    have _ : SimplyConnectedSpace N :=
      (TauCeti.WithMetric.homeomorph g_hyp).toHomotopyEquiv.simplyConnectedSpace
    have hΦq₀ : Φ_hyp q₀ = TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)) := by
      change (TauCeti.WithMetric.diffeomorph g_hyp ∞) q₀ = _
      rw [TauCeti.WithMetric.coe_diffeomorph]
    have hdimF : Module.finrank ℝ F_hyp = d + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
        Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    exact exists_riemannianIsometry_of_nonpos_const_curvature (by rw [hdimF, hdim]) hK
      ((Φ_hyp.hasConstantSectionalCurvature_iff c).1
        (TauCeti.hasConstantSectionalCurvature_hyperbolicModel d hc)) q₀
      (isNormalDomain_univ_of_forall_ball q₀ fun hr0 ↦
        isNormalDomain_ball_of_riemannianIsometry Φ_hyp
          (hΦq₀ ▸ TauCeti.isNormalDomain_ball_hyperbolicModel d hc hr0))

end SpaceFormClassification

/-! ### 2. Gaussian Compression Matrices and Marchenko–Pastur Trace Moments (`Remark 2.4`) -/

section GaussianRandomMatrices

private lemma integrable_pow_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (p : ℕ) :
    Integrable (fun x ↦ X x ^ p) P := by
  by_cases hp : p = 0
  · subst hp; have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure; simp
  have hint := (hX.memLp (memLp_id_gaussianReal (p : ℝ≥0))).integrable_norm_rpow
    (by positivity) ENNReal.coe_ne_top
  simp only [ENNReal.coe_toReal, NNReal.coe_natCast, Real.norm_eq_abs] at hint
  exact ⟨(hX.aemeasurable.pow_const p).aestronglyMeasurable,
    by simpa [HasFiniteIntegral, Real.rpow_natCast] using hint.2⟩

private lemma integral_sq_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ x, X x ^ 2 ∂P = 1 := by
  rw [show ∫ x, X x ^ 2 ∂P = ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 from
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)],
    TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma integral_zero_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ x, X x ∂P = 0 := by
  rw [show ∫ x, X x ∂P = ∫ y : ℝ, y ∂gaussianReal 0 1 from
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)], integral_id_gaussianReal]

private lemma integral_pow_four_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ x, X x ^ 4 ∂P = 3 := by
  rw [show ∫ x, X x ^ 4 ∂P = ∫ y : ℝ, (y - 0) ^ 4 ∂gaussianReal 0 1 from
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]; simp,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal]; norm_num

private lemma integrable_four_prod_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ X₄ : Ω → ℝ}
    (h₁ : HasLaw X₁ (gaussianReal 0 1) P) (h₂ : HasLaw X₂ (gaussianReal 0 1) P)
    (h₃ : HasLaw X₃ (gaussianReal 0 1) P) (h₄ : HasLaw X₄ (gaussianReal 0 1) P) :
    Integrable (fun x ↦ X₁ x * X₂ x * X₃ x * X₄ x) P := by
  have hint : Integrable (fun x ↦ X₁ x ^ 4 + X₂ x ^ 4 + X₃ x ^ 4 + X₄ x ^ 4) P :=
    (((integrable_pow_of_hasLaw_stdGaussian h₁ 4).add
      (integrable_pow_of_hasLaw_stdGaussian h₂ 4)).add
      (integrable_pow_of_hasLaw_stdGaussian h₃ 4)).add
      (integrable_pow_of_hasLaw_stdGaussian h₄ 4)
  refine hint.mono' ((((h₁.aemeasurable.mul h₂.aemeasurable).mul h₃.aemeasurable).mul
    h₄.aemeasurable).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : 2 * |X₁ x * X₂ x * (X₃ x * X₄ x)| ≤ (X₁ x * X₂ x) ^ 2 + (X₃ x * X₄ x) ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|X₁ x * X₂ x| - |X₃ x * X₄ x|),
      sq_abs (X₁ x * X₂ x), sq_abs (X₃ x * X₄ x)]
  have h2 : 2 * (X₁ x * X₂ x) ^ 2 ≤ X₁ x ^ 4 + X₂ x ^ 4 := by
    nlinarith [sq_nonneg (X₁ x ^ 2 - X₂ x ^ 2)]
  have h3 : 2 * (X₃ x * X₄ x) ^ 2 ≤ X₃ x ^ 4 + X₄ x ^ 4 := by
    nlinarith [sq_nonneg (X₃ x ^ 2 - X₄ x ^ 2)]
  have h4 : 0 ≤ X₁ x ^ 4 + X₂ x ^ 4 + X₃ x ^ 4 + X₄ x ^ 4 := by positivity
  linarith [show |X₁ x * X₂ x * X₃ x * X₄ x| = |X₁ x * X₂ x * (X₃ x * X₄ x)| by ring_nf]

private lemma integrable_entry_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (k₁ k₂ : Fin m) (i j : Fin N) : Integrable (fun x ↦ A x k₁ i * A x k₂ j) P := by
  by_cases h : k₁ = k₂ ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [← sq] using integrable_pow_of_hasLaw_stdGaussian (hLaw k₁ i) 2
  · have hne : (k₁, i) ≠ (k₂, j) := fun heq ↦ h ⟨Prod.ext_iff.1 heq |>.1, Prod.ext_iff.1 heq |>.2⟩
    exact (hIndep.indepFun hne).integrable_mul
      ((integrable_pow_of_hasLaw_stdGaussian (hLaw k₁ i) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _))
      ((integrable_pow_of_hasLaw_stdGaussian (hLaw k₂ j) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _))

private lemma integral_four_entry_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (i j : Fin N) (k₁ k₂ : Fin m) :
    (∫ x, A x k₁ i * A x k₁ j * A x k₂ i * A x k₂ j ∂P) =
      (if i = j then if k₁ = k₂ then (3 : ℝ) else 1 else if k₁ = k₂ then 1 else 0) := by
  by_cases hij : i = j
  · subst hij; by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte]
      rw [show (fun x ↦ A x k₁ i * A x k₁ i * A x k₁ i * A x k₁ i) = fun x ↦ A x k₁ i ^ 4 from
        by ext x; ring]
      exact integral_pow_four_of_hasLaw_stdGaussian (hLaw k₁ i)
    · simp only [↓reduceIte, hk]
      rw [show (fun x ↦ A x k₁ i * A x k₁ i * A x k₂ i * A x k₂ i) =
          fun x ↦ (A x k₁ i) ^ 2 * (A x k₂ i) ^ 2 from by ext x; ring,
        (hIndep.indepFun (i := (k₁, i)) (j := (k₂, i)) (by simp [hk])).integral_fun_comp_mul_comp
          (hLaw k₁ i).aemeasurable (hLaw k₂ i).aemeasurable
          (continuous_pow 2).aestronglyMeasurable (continuous_pow 2).aestronglyMeasurable,
        integral_sq_of_hasLaw_stdGaussian (hLaw k₁ i),
        integral_sq_of_hasLaw_stdGaussian (hLaw k₂ i), mul_one]
  · by_cases hk : k₁ = k₂
    · subst hk; simp only [hij, ↓reduceIte]
      rw [show (fun x ↦ A x k₁ i * A x k₁ j * A x k₁ i * A x k₁ j) =
          fun x ↦ (A x k₁ i) ^ 2 * (A x k₁ j) ^ 2 from by ext x; ring,
        (hIndep.indepFun (i := (k₁, i)) (j := (k₁, j)) (by simp [hij])).integral_fun_comp_mul_comp
          (hLaw k₁ i).aemeasurable (hLaw k₁ j).aemeasurable
          (continuous_pow 2).aestronglyMeasurable (continuous_pow 2).aestronglyMeasurable,
        integral_sq_of_hasLaw_stdGaussian (hLaw k₁ i),
        integral_sq_of_hasLaw_stdGaussian (hLaw k₁ j), mul_one]
    · simp only [hij, ↓reduceIte, hk]
      let idx : Fin 4 → Fin m × Fin N := ![(k₁, i), (k₁, j), (k₂, i), (k₂, j)]
      have hidx_inj : Injective idx := fun a b hab ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        interval_cases a <;> interval_cases b <;> simp_all [idx]
      rw [show (fun x ↦ A x k₁ i * A x k₁ j * A x k₂ i * A x k₂ j) =
          fun x ↦ ∏ t : Fin 4, id (A x (idx t).1 (idx t).2) from
          by ext x; simp [idx, Fin.prod_univ_four],
        (hIndep.precomp hidx_inj).integral_fun_prod_comp
          (fun t ↦ (hLaw (idx t).1 (idx t).2).aemeasurable) (fun _ ↦ aestronglyMeasurable_id)]
      simp [Fin.prod_univ_four, idx, integral_zero_of_hasLaw_stdGaussian (hLaw k₁ i)]

/-- For an `m × N` real random matrix `A` with independent `𝒩(0, 1)` entries, the unnormalized
Gram matrix `Aᵀ A` has entrywise expectation `𝔼[(Aᵀ A) i j] = m * δ_{ij}`. -/
theorem integral_transpose_mul_self_apply
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (i j : Fin N) : ∫ x, ((A x)ᵀ * A x) i j ∂P = if i = j then (m : ℝ) else 0 := by
  have hentry (x : Ω) : ((A x)ᵀ * A x) i j = ∑ k : Fin m, A x k i * A x k j := by
    simp [Matrix.mul_apply]
  simp_rw [hentry]
  rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_entry_mul A hLaw hIndep k k i j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hterm (k : Fin m) : ∫ x, A x k i * A x k i ∂P = 1 := by
      simpa only [← sq] using integral_sq_of_hasLaw_stdGaussian (hLaw k i)
    simp [hterm]
  · simp only [hij, ↓reduceIte]
    have hterm (k : Fin m) : ∫ x, A x k i * A x k j ∂P = 0 := by
      have hind := hIndep.indepFun (i := (k, i)) (j := (k, j)) (by simp [hij])
      rw [hind.integral_fun_mul_eq_mul_integral
        (hLaw k i).aemeasurable.aestronglyMeasurable
        (hLaw k j).aemeasurable.aestronglyMeasurable,
        integral_zero_of_hasLaw_stdGaussian (hLaw k i), zero_mul]
    simp [hterm]

/-- For an `m × N` real random matrix `A` with independent `𝒩(0, 1)` entries (`m > 0`), the
normalized sample covariance matrix `(1 / m) Aᵀ A` has entrywise expectation `δ_{ij}`. -/
theorem integral_normalizedSampleCov_apply
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (hm : 0 < m) (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (i j : Fin N) :
    ∫ x, ((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) i j ∂P = if i = j then 1 else 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul,
    integral_transpose_mul_self_apply A hLaw hIndep i j]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
  · exact mul_zero _

/-- Quadratic-form expectation identity: for any deterministic vector `v : Fin N → ℝ`,
`𝔼[‖A v‖²] = m * ‖v‖²`. -/
theorem integral_norm_sq_mulVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (v : Fin N → ℝ) :
    ∫ x, ∑ k : Fin m, (∑ j : Fin N, A x k j * v j) ^ 2 ∂P = (m : ℝ) * ∑ j : Fin N, v j ^ 2 := by
  have hexp (x : Ω) : (∑ k : Fin m, (∑ j : Fin N, A x k j * v j) ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, v i * v j * ((A x)ᵀ * A x) i j := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simp_rw [hexp]
  have hint_entry (i j : Fin N) : Integrable (fun x ↦ ((A x)ᵀ * A x) i j) P := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum Finset.univ fun k _ ↦ integrable_entry_mul A hLaw hIndep k k i j
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint_entry i j).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_entry _ j).const_mul _,
    integral_const_mul, integral_transpose_mul_self_apply A hLaw hIndep]
  simp [Finset.mul_sum, sq, mul_comm]

/-- First trace-moment identity: for `m > 0`, `𝔼[Tr((1 / m) Aᵀ A)] = N`. -/
theorem integral_trace_normalizedSampleCov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (hm : 0 < m) (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P) :
    ∫ x, Matrix.trace ((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) ∂P = (N : ℝ) := by
  have htr (x : Ω) : Matrix.trace ((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) =
      ∑ i : Fin N, ((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) i i := by simp [Matrix.trace]
  simp_rw [htr]
  have hint (i : Fin N) : Integrable (fun x ↦ ((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) i i) P := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    exact (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_entry_mul A hLaw hIndep k k i i).const_mul _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [integral_normalizedSampleCov_apply hm A hLaw hIndep]; simp

/-- Second trace-moment identity for `Aᵀ A`: `𝔼[Tr((Aᵀ A)^2)] = m * N * (m + N + 1)`. -/
theorem integral_trace_sq_transpose_mul_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P) :
    ∫ x, Matrix.trace (((A x)ᵀ * A x) ^ 2) ∂P =
      (m : ℝ) * (N : ℝ) * ((m : ℝ) + (N : ℝ) + 1) := by
  have hexp (x : Ω) : Matrix.trace (((A x)ᵀ * A x) ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        A x k₁ i * A x k₁ j * A x k₂ i * A x k₂ j := by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_; ring
  simp_rw [hexp]
  have hint (i j : Fin N) (k₁ k₂ : Fin m) :
      Integrable (fun x ↦ A x k₁ i * A x k₁ j * A x k₂ i * A x k₂ j) P :=
    integrable_four_prod_of_hasLaw_stdGaussian (hLaw k₁ i) (hLaw k₁ j) (hLaw k₂ i) (hLaw k₂ j)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
      hint i j k₁ k₂]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      integrable_finsetSum Finset.univ fun k₂ _ ↦ hint _ j k₁ k₂,
    integral_finsetSum Finset.univ fun k₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
      hint _ _ k₁ k₂,
    integral_finsetSum Finset.univ fun k₂ _ ↦ hint _ _ _ k₂, integral_four_entry_prod A hLaw hIndep]
  have hsum_k (i j : Fin N) :
      (∑ k₁ : Fin m, ∑ k₂ : Fin m,
        (if i = j then if k₁ = k₂ then (3 : ℝ) else 1 else if k₁ = k₂ then 1 else 0)) =
        if i = j then (m : ℝ) * (m : ℝ) + 2 * (m : ℝ) else (m : ℝ) := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsplit (k₁ : Fin m) : (∑ k₂ : Fin m, (if k₁ = k₂ then (3 : ℝ) else 1)) =
          (∑ k₂ : Fin m, ((1 : ℝ) + if k₁ = k₂ then 2 else 0)) :=
        Finset.sum_congr rfl fun k₂ _ ↦ by split_ifs <;> norm_num
      simp_rw [hsplit, Finset.sum_add_distrib]; simp [mul_comm]
    · simp [hij]
  simp_rw [hsum_k]
  have hsplit_j (i : Fin N) :
      (∑ j : Fin N, (if i = j then (m : ℝ) * (m : ℝ) + 2 * (m : ℝ) else (m : ℝ))) =
        (∑ j : Fin N, ((m : ℝ) + if i = j then (m : ℝ) * (m : ℝ) + (m : ℝ) else 0)) :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  simp_rw [hsplit_j, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Second trace-moment identity for `(1 / m) Aᵀ A` (`m > 0`):
`𝔼[Tr(((1 / m) Aᵀ A)^2)] = N + N^2 / m + N / m`. -/
theorem integral_trace_sq_normalizedSampleCov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (hm : 0 < m) (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P) :
    ∫ x, Matrix.trace (((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) ^ 2) ∂P =
      (N : ℝ) + (N : ℝ) ^ 2 / (m : ℝ) + (N : ℝ) / (m : ℝ) := by
  have hexp (x : Ω) : Matrix.trace (((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) ^ 2) =
      ((m : ℝ) ^ 2)⁻¹ * Matrix.trace (((A x)ᵀ * A x) ^ 2) := by
    simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  simp_rw [hexp, integral_const_mul, integral_trace_sq_transpose_mul_self A hLaw hIndep]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]

/-- Exact finite-sample comparison with the Marchenko–Pastur second moment: for `m, N > 0` and
aspect ratio `y = N / m`, `(1 / N) 𝔼[Tr(((1 / m) Aᵀ A)^2)] - ∫ t^2 d(marchenkoPastur y) = 1 / m`. -/
theorem integral_div_card_trace_sq_normalizedSampleCov_sub_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P) :
    let y : ℝ≥0 := ⟨(N : ℝ) / (m : ℝ), by positivity⟩
    (N : ℝ)⁻¹ * (∫ x, Matrix.trace (((m : ℝ)⁻¹ • ((A x)ᵀ * A x)) ^ 2) ∂P) -
        (∫ t, t ^ 2 ∂TauCeti.Probability.marchenkoPastur y) = (m : ℝ)⁻¹ := by
  intro y
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm2_mp : ∫ t, t ^ 2 ∂TauCeti.Probability.marchenkoPastur y = 1 + (y : ℝ) := by
    rw [TauCeti.Probability.integral_pow_succ_marchenkoPastur_eq_sum_range y 1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
  rw [integral_trace_sq_normalizedSampleCov hm A hLaw hIndep, hm2_mp]
  have hy_val : (y : ℝ) = (N : ℝ) / (m : ℝ) := rfl
  rw [hy_val]; field_simp [hm0]; ring

/-- Left multiplication of `A : Matrix (Fin m) (Fin N) ℝ` by any special orthogonal matrix
`Q ∈ SO(m)` leaves the sample Gram matrix `Aᵀ A` invariant: `(Q * A)ᵀ * (Q * A) = Aᵀ * A`. -/
theorem transpose_mul_self_specialOrthogonalGroup_mul {m N : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin N) ℝ) :
    (Q * A)ᵀ * (Q * A) = Aᵀ * A := by
  have horth : Qᵀ * Q = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  calc (Q * A)ᵀ * (Q * A)
      = Aᵀ * Qᵀ * (Q * A) := by rw [Matrix.transpose_mul]
    _ = Aᵀ * (Qᵀ * Q) * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * A := by rw [horth]
    _ = Aᵀ * A := by rw [Matrix.mul_one]

/-- Non-vacuity of the i.i.d. standard Gaussian compression ensemble: for every `m, N : ℕ`, the
product measure `Measure.pi (fun _ : Fin m × Fin N ↦ gaussianReal 0 1)` carries an `m × N` real
random matrix with independent `𝒩(0, 1)` entries. -/
theorem exists_iid_stdGaussian_matrix (m N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : Ω → Matrix (Fin m) (Fin N) ℝ),
      (∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P) ∧
      iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P := by
  let μ : Fin m × Fin N → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P : Measure (Fin m × Fin N → ℝ) := Measure.pi μ
  let A : (Fin m × Fin N → ℝ) → Matrix (Fin m) (Fin N) ℝ := fun z k i ↦ z (k, i)
  refine ⟨Fin m × Fin N → ℝ, inferInstance, P, inferInstance, A, fun k i ↦ ?_, ?_⟩
  · have hmp := MeasureTheory.measurePreserving_eval μ (k, i)
    exact { aemeasurable := hmp.aemeasurable, map_eq := hmp.map_eq }
  · exact ProbabilityTheory.iIndepFun_pi (μ := μ) (X := fun _ t ↦ t)
      (fun _ ↦ aemeasurable_id)

/-- Large-`m` convergence of the second trace-moment gap to the Marchenko–Pastur law: for any
sequence of ambient dimensions `N : ℕ → ℕ` (`N m > 0` for `m ≥ 1`) and i.i.d. `𝒩(0, 1)`
compression matrices `A m : Ω m → Matrix (Fin m) (Fin (N m)) ℝ`, the difference
`(1 / N m) 𝔼[Tr(((1 / m) A_mᵀ A_m)^2)] - ∫ t^2 d(marchenkoPastur (N m / m))` converges to `0` as
`m → ∞`. -/
theorem tendsto_marchenkoPastur_secondMoment_gap_zero
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (P : ∀ m, Measure (Ω m))
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ m → 0 < N m)
    (A : ∀ m, Ω m → Matrix (Fin m) (Fin (N m)) ℝ)
    (hLaw : ∀ m k i, HasLaw (fun x ↦ A m x k i) (gaussianReal 0 1) (P m))
    (hIndep : ∀ m, iIndepFun (fun p : Fin m × Fin (N m) ↦ fun x ↦ A m x p.1 p.2) (P m)) :
    Filter.Tendsto
      (fun m : ℕ ↦
        let y : ℝ≥0 := ⟨(N m : ℝ) / (m : ℝ), by positivity⟩
        (N m : ℝ)⁻¹ * (∫ x, Matrix.trace (((m : ℝ)⁻¹ • ((A m x)ᵀ * A m x)) ^ 2) ∂P m) -
          (∫ t, t ^ 2 ∂TauCeti.Probability.marchenkoPastur y))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (integral_div_card_trace_sq_normalizedSampleCov_sub_marchenkoPastur
    hm (hN m hm) (A m) (hLaw m) (hIndep m)).symm

end GaussianRandomMatrices

end Papers.arxiv_2405_06200
