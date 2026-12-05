module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.RadialParametrization
public import PaperLib.Geometry.AffineDifferentialGeometry.Centroaffine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix

/-!
# Centroaffine Metric, Conormal Duality, and Gauss Curvature Nondegeneracy

Formalizes the crucial-pair centroaffine immersion structure, conormal `1`-forms, second- and
first-derivative formulas for the centroaffine metric tensor $G_{\alpha\beta}$, copolar invariance
$G_{\alpha\beta} = \overline{G}_{\alpha\beta}$, the Section 4 `radialParam` bridge,
and equivalence between positive Euclidean Gauss curvature, nondegeneracy of $G_{\alpha\beta}$, and
injectivity of $DX^*$ from Section 5 (`\label{sec5}`, lines 365–379) of Rolf Schneider,
*"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`).

## Main declarations

- `eventually_isCrucialPair_crucialDualMap`,
  `eventually_isCrucialPair_radialParam_copolarParam`, `inner_crucial_fderiv_eq_zero`,
  `isCentroaffineAt_of_crucialPair`, `conormal_eq_neg_inner_crucial`.
- `centroaffineMetric_eq_inner_sndFDeriv`, `centroaffineMetric_eq_neg_inner_fderiv`,
  `centroaffineMetric_copolar_eq`.
- `metricMatrix`, `dMetricMatrix`, `metricMatrix_isSymm`, `dMetricMatrix_isSymm`,
  `metricMatrix_eq_norm_smul_secondFundFormMatrix`, `abs_det_metricMatrix_eq_mul_gaussCurvature`,
  `det_metricMatrix_ne_zero_iff_injective_fderiv_dual`,
  `gaussCurvature_pos_iff_injective_fderiv_dual`, `det_metricMatrix_ne_zero`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- Crucial-pair parametrizations and positive Gauss curvature setup (lines 365–371):
  `eventually_isCrucialPair_crucialDualMap`,
  `eventually_isCrucialPair_radialParam_copolarParam`, `inner_crucial_fderiv_eq_zero`,
  `isCentroaffineAt_of_crucialPair`, `conormal_eq_neg_inner_crucial`,
  `abs_det_metricMatrix_eq_mul_gaussCurvature`,
  `det_metricMatrix_ne_zero_iff_injective_fderiv_dual`,
  `gaussCurvature_pos_iff_injective_fderiv_dual`, `det_metricMatrix_ne_zero`.
- Centroaffine metric formulas and `\label{5.1}` (lines 372–379):
  `centroaffineMetric_eq_inner_sndFDeriv`, `centroaffineMetric_eq_neg_inner_fderiv`,
  `centroaffineMetric_copolar_eq`, `metricMatrix`, `dMetricMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Matrix Module Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Openness of immersion differentials -/

section OpenImmersionHelpers

private lemma eventually_injective_fderiv {W F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : W → F} {p : W} (hf : ContDiffAt ℝ 2 f p) (hinj : Injective (fderiv ℝ f p)) :
    ∀ᶠ q in 𝓝 p, Injective (fderiv ℝ f q) := by
  let b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  have hli_iff : ∀ q : W,
      Injective (fderiv ℝ f q) ↔ LinearIndependent ℝ (fun i ↦ fderiv ℝ f q (b i)) := by
    intro q
    refine ⟨fun hq ↦ b.linearIndependent.map' (fderiv ℝ f q : W →ₗ[ℝ] F)
      (LinearMap.ker_eq_bot.mpr hq), fun hli ↦ (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_⟩
    have hsum : ∑ i, b.repr w i • fderiv ℝ f q (b i) = 0 := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr, hw]
    have hcoord := Fintype.linearIndependent_iff.mp hli (b.repr w) hsum
    rw [← b.sum_repr w]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoord i, zero_smul]
  have hDf_cont : ContinuousAt (fderiv ℝ f) p := (hf.fderiv_right (m := 1) le_rfl).continuousAt
  have hgram_cont : ContinuousAt (fun q ↦ Matrix.gram ℝ (fun i ↦ fderiv ℝ f q (b i))) p := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    exact (hDf_cont.clm_apply continuousAt_const).inner (hDf_cont.clm_apply continuousAt_const)
  have hdet_cont : ContinuousAt (fun q ↦ (Matrix.gram ℝ (fun i ↦ fderiv ℝ f q (b i))).det) p :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hgram_cont
  have hdet_ne : (Matrix.gram ℝ (fun i ↦ fderiv ℝ f p (b i))).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr ((hli_iff p).mp hinj)
  exact (hdet_cont.eventually_ne hdet_ne).mono fun q hq ↦
    (hli_iff q).mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hq)

/-! ### Crucial-pair centroaffine bridge -/

/-- Along any parametrization `X : V → E` mapping a neighborhood of `p` into `innerFrontier C K`,
`(X q, crucialDualMap K (X q))` is a crucial pair of `K` on a neighborhood of `p`. -/
theorem eventually_isCrucialPair_crucialDualMap {V E : Type*} [TopologicalSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty) {K : Set E}
    (hK : IsCPseudoCone C K) {X : V → E} {p : V}
    (hX_mem : ∀ᶠ q in 𝓝 p, X q ∈ innerFrontier C K) :
    ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (crucialDualMap K (X q)) :=
  hX_mem.mono fun _ hq ↦ isCrucialPair_crucialDualMap hint hK hq

/-- **Section 4 to Section 5 radial parametrization bridge**: for any local $C^2$ radial setup
`U : V → E` around `p`, `(radialParam K U q, copolarParam K U q)` is a crucial pair of `K` near
`p`. -/
theorem eventually_isCrucialPair_radialParam_copolarParam {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p)) :
    ∀ᶠ q in 𝓝 p, IsCrucialPair K (radialParam K U q) (copolarParam K U q) :=
  (localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2).2.2.2.2.2.2.2.2.1.mono
    fun _ hq ↦ hq.1

/-- Along a crucial pair `(X, XStar)` near `p`, `XStar p` is orthogonal to `fderiv ℝ X p v`,
and symmetrically `X p` is orthogonal to `fderiv ℝ XStar p v`. -/
theorem inner_crucial_fderiv_eq_zero {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hX_diff : DifferentiableAt ℝ X p) (hXStar_diff : DifferentiableAt ℝ XStar p) (v : V) :
    ⟪XStar p, fderiv ℝ X p v⟫ = 0 ∧ ⟪X p, fderiv ℝ XStar p v⟫ = 0 := by
  have hp_p := hp.self_of_nhds
  constructor
  · have hmax : IsLocalMax (fun q ↦ ⟪XStar p, X q⟫) p := hp.mono fun q hq ↦ by
      have hle := hp_p.2.2 (X q) (hK.isClosed.closure_eq ▸ frontier_subset_closure hq.1)
      rw [inner_sub_left, real_inner_comm (XStar p) (X q), real_inner_comm (XStar p) (X p)] at hle
      linarith
    have hc := ((InnerProductSpace.toDual ℝ E (XStar p)).hasFDerivAt.comp p
      hX_diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun q ↦ ⟪XStar p, X q⟫) p = _ at hc
    have hfd := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) hc
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] at hfd
    rw [← hfd, congrArg (fun L : V →L[ℝ] ℝ ↦ L v) hmax.fderiv_eq_zero, zero_apply]
  · have hp_star : ∀ᶠ q in 𝓝 p, IsCrucialPair (copolar K) (XStar q) (X q) :=
      hp.mono fun _ hq ↦ isCrucialPair_copolar_of_isCrucialPair hsal hK hq
    have hp_star_p := hp_star.self_of_nhds
    have hmax : IsLocalMax (fun q ↦ ⟪X p, XStar q⟫) p := hp_star.mono fun q hq ↦ by
      have hle := hp_star_p.2.2 (XStar q)
        ((isClosed_copolar K).closure_eq ▸ frontier_subset_closure hq.1)
      rw [inner_sub_left, real_inner_comm (X p) (XStar q), real_inner_comm (X p) (XStar p)] at hle
      linarith
    have hc := ((InnerProductSpace.toDual ℝ E (X p)).hasFDerivAt.comp p
      hXStar_diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun q ↦ ⟪X p, XStar q⟫) p = _ at hc
    have hfd := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) hc
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] at hfd
    rw [← hfd, congrArg (fun L : V →L[ℝ] ℝ ↦ L v) hmax.fderiv_eq_zero, zero_apply]

private lemma isCentroaffineAt_primal_of_crucialPair {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) :
    ∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt X q := by
  have hX_inj_ev := eventually_injective_fderiv hXC2 hX_inj
  have hX_diff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ X q :=
    (hXC2.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hXStar_diff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ XStar q :=
    (hXStarC1.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero
  filter_upwards [eventually_eventually_nhds.mpr hp, hX_inj_ev, hX_diff_ev, hXStar_diff_ev] with
    q hq hq_inj hqX hqXStar
  rw [TauCeti.Centroaffine.isCentroaffineAt_iff,
    TauCeti.isTransversalAt_iff_of_finrank_eq_add_one hdim]
  refine ⟨hq_inj, fun ⟨v, hv⟩ ↦ ?_⟩
  have horth := (inner_crucial_fderiv_eq_zero hsal hK hq hqX hqXStar v).1
  have hinner := congrArg (fun z ↦ ⟪XStar q, z⟫) hv
  change ⟪XStar q, fderiv ℝ X q v⟫ = ⟪XStar q, TauCeti.Centroaffine.posNormal X q⟫ at hinner
  rw [TauCeti.Centroaffine.posNormal_apply, inner_neg_right, real_inner_comm (X q) (XStar q),
    hq.self_of_nhds.2.1, horth] at hinner
  norm_num at hinner

private lemma conormal_primal_eq_neg_inner_crucial {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (z : E) :
    TauCeti.Centroaffine.conormal X p z = -⟪XStar p, z⟫ := by
  have hcX := (isCentroaffineAt_primal_of_crucialPair hdim hsal hK hp hXC2 hXStarC1
    hX_inj).self_of_nhds
  have horth := inner_crucial_fderiv_eq_zero hsal hK hp
    (hXC2.differentiableAt (by norm_num)) (hXStarC1.differentiableAt one_ne_zero)
  have hz := congrArg (fun w ↦ ⟪XStar p, w⟫) (hcX.fderiv_tangentialProj_add_conormal_smul z)
  rw [inner_add_right, (horth _).1, zero_add, real_inner_smul_right,
    real_inner_comm (X p) (XStar p), hp.self_of_nhds.2.1] at hz
  linarith

/-- When `(X, XStar)` is a $C^3$ crucial pair near `p` with injective differentials at `p` in
codimension one, both `X` and `XStar` are centroaffine immersions on a neighborhood of `p`. -/
theorem isCentroaffineAt_of_crucialPair {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p)) :
    (∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt X q) ∧
      (∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt XStar q) := by
  refine ⟨isCentroaffineAt_primal_of_crucialPair hdim hsal hK hp
    (hXC3.of_le (by norm_num)) (hXStarC3.of_le (by norm_num)) hX_inj, ?_⟩
  have hXStar_inj_ev := eventually_injective_fderiv (hXStarC3.of_le (by norm_num)) hXStar_inj
  have hX_diff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ X q :=
    (hXC3.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hXStar_diff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ XStar q :=
    (hXStarC3.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  filter_upwards [eventually_eventually_nhds.mpr hp, hXStar_inj_ev, hXStar_diff_ev, hX_diff_ev] with
    q hq hq_inj hqXStar hqX
  rw [TauCeti.Centroaffine.isCentroaffineAt_iff,
    TauCeti.isTransversalAt_iff_of_finrank_eq_add_one hdim]
  refine ⟨hq_inj, fun ⟨v, hv⟩ ↦ ?_⟩
  have horth := (inner_crucial_fderiv_eq_zero hsal hK hq hqX hqXStar v).2
  have hinner := congrArg (fun z ↦ ⟪X q, z⟫) hv
  change ⟪X q, fderiv ℝ XStar q v⟫ = ⟪X q, TauCeti.Centroaffine.posNormal XStar q⟫ at hinner
  rw [TauCeti.Centroaffine.posNormal_apply, inner_neg_right,
    hq.self_of_nhds.2.1, horth] at hinner
  norm_num at hinner

/-- Openness of $C^3$ crucial-pair immersion hypotheses on a neighborhood of `p`. -/
lemma eventually_crucial_bridge {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p)) :
    ∀ᶠ q in 𝓝 p, (∀ᶠ r in 𝓝 q, IsCrucialPair K (X r) (XStar r)) ∧
      ContDiffAt ℝ 3 X q ∧ ContDiffAt ℝ 3 XStar q ∧
      Injective (fderiv ℝ X q) ∧ Injective (fderiv ℝ XStar q) := by
  have hp_open := eventually_eventually_nhds.mpr hp
  have hX_ev := hXC3.eventually (by simp)
  have hXStar_ev := hXStarC3.eventually (by simp)
  have hX_inj_ev := eventually_injective_fderiv (hXC3.of_le (by norm_num)) hX_inj
  have hXStar_inj_ev := eventually_injective_fderiv (hXStarC3.of_le (by norm_num)) hXStar_inj
  filter_upwards [hp_open, hX_ev, hXStar_ev, hX_inj_ev, hXStar_inj_ev] with q h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Along a crucial pair `(X, XStar)`, the centroaffine conormal `1`-forms of `X` and `XStar` are
`z ↦ -⟪XStar p, z⟫` and `z ↦ -⟪X p, z⟫`. -/
theorem conormal_eq_neg_inner_crucial {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p)) (z : E) :
    TauCeti.Centroaffine.conormal X p z = -⟪XStar p, z⟫ ∧
      TauCeti.Centroaffine.conormal XStar p z = -⟪X p, z⟫ := by
  obtain ⟨_, hcXStar_ev⟩ :=
    isCentroaffineAt_of_crucialPair hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj
  have horth := inner_crucial_fderiv_eq_zero hsal hK hp
    (hXC3.differentiableAt (by norm_num)) (hXStarC3.differentiableAt (by norm_num))
  refine ⟨conormal_primal_eq_neg_inner_crucial hdim hsal hK hp
    (hXC3.of_le (by norm_num)) (hXStarC3.of_le (by norm_num)) hX_inj z, ?_⟩
  have hz := congrArg (fun w ↦ ⟪X p, w⟫)
    (hcXStar_ev.self_of_nhds.fderiv_tangentialProj_add_conormal_smul z)
  rw [inner_add_right, (horth _).2, zero_add, real_inner_smul_right, hp.self_of_nhds.2.1] at hz
  linarith

private lemma metric_primal_eq_inner_and_neg_inner_fderiv {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (v w : V) :
    TauCeti.Centroaffine.metric X p v w = ⟪XStar p, fderiv ℝ (fderiv ℝ X) p v w⟫ ∧
      TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p v, fderiv ℝ X p w⟫ ∧
      TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p w, fderiv ℝ X p v⟫ := by
  have hcn := conormal_primal_eq_neg_inner_crucial hdim hsal hK hp hXC2 hXStarC1 hX_inj
    (fderiv ℝ (fderiv ℝ X) p v w)
  have hsnd : TauCeti.Centroaffine.metric X p v w = ⟪XStar p, fderiv ℝ (fderiv ℝ X) p v w⟫ := by
    rw [TauCeti.Centroaffine.metric_apply, TauCeti.affineFundamentalForm_apply,
      ← neg_neg (TauCeti.conormalForm X (TauCeti.Centroaffine.posNormal X) p _),
      ← TauCeti.Centroaffine.conormal_apply, hcn, neg_neg]
  have hcX_ev := isCentroaffineAt_primal_of_crucialPair hdim hsal hK hp hXC2 hXStarC1 hX_inj
  let L : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hcn_ev : TauCeti.Centroaffine.conormal X =ᶠ[𝓝 p] fun q ↦ -(L (XStar q)) := by
    filter_upwards [eventually_eventually_nhds.mpr hp, hXC2.eventually (by simp),
      hXStarC1.eventually (by simp), eventually_injective_fderiv hXC2 hX_inj] with
      q hq1 hq2 hq3 hq4
    exact ContinuousLinearMap.ext fun z ↦
      conormal_primal_eq_neg_inner_crucial hdim hsal hK hq1 hq2 hq3 hq4 z
  have hcomp : HasFDerivAt (fun q ↦ -(L (XStar q))) (-(L.comp (fderiv ℝ XStar p))) p :=
    (L.hasFDerivAt.comp p (hXStarC1.differentiableAt one_ne_zero).hasFDerivAt).neg
  have h1 : TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p v, fderiv ℝ X p w⟫ := by
    rw [← TauCeti.Centroaffine.fderiv_conormal_apply_fderiv hcX_ev hXC2 v w,
      hcn_ev.fderiv_eq, hcomp.fderiv]
    simp [L, InnerProductSpace.toDual_apply_apply]
  refine ⟨hsnd, h1, (TauCeti.Centroaffine.metric_symm hXC2 v w).trans ?_⟩
  rw [← TauCeti.Centroaffine.fderiv_conormal_apply_fderiv hcX_ev hXC2 w v,
    hcn_ev.fderiv_eq, hcomp.fderiv]
  simp [L, InnerProductSpace.toDual_apply_apply]

/-- Second-derivative formula for the centroaffine metric of `X`:
`TauCeti.Centroaffine.metric X p v w = ⟪XStar p, fderiv ℝ (fderiv ℝ X) p v w⟫`. -/
theorem centroaffineMetric_eq_inner_sndFDeriv {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (v w : V) :
    TauCeti.Centroaffine.metric X p v w = ⟪XStar p, fderiv ℝ (fderiv ℝ X) p v w⟫ :=
  (metric_primal_eq_inner_and_neg_inner_fderiv hdim hsal hK hp
    (hXC3.of_le (by norm_num)) (hXStarC3.of_le (by norm_num)) hX_inj v w).1

/-- First-derivative pairing formulas for the centroaffine metric of `X`:
`TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p v, fderiv ℝ X p w⟫` and
`-⟪fderiv ℝ XStar p w, fderiv ℝ X p v⟫`. -/
theorem centroaffineMetric_eq_neg_inner_fderiv {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (v w : V) :
    TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p v, fderiv ℝ X p w⟫ ∧
      TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p w, fderiv ℝ X p v⟫ :=
  (metric_primal_eq_inner_and_neg_inner_fderiv hdim hsal hK hp
    (hXC3.of_le (by norm_num)) (hXStarC3.of_le (by norm_num)) hX_inj v w).2

/-- **Copolar invariance of the centroaffine metric**: along a $C^3$ crucial pair `(X, XStar)`,
the centroaffine metrics of `X` and `XStar` coincide:
`TauCeti.Centroaffine.metric X p = TauCeti.Centroaffine.metric XStar p`. -/
theorem centroaffineMetric_copolar_eq {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {X XStar : V → E} {p : V} (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p)) :
    TauCeti.Centroaffine.metric X p = TauCeti.Centroaffine.metric XStar p := by
  have h1 := centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hp hXC3 hXStarC3 hX_inj
  have hp_star : ∀ᶠ q in 𝓝 p, IsCrucialPair (copolar K) (XStar q) (X q) :=
    hp.mono fun _ hq ↦ isCrucialPair_copolar_of_isCrucialPair hsal hK hq
  have h2 := centroaffineMetric_eq_neg_inner_fderiv hdim
    (salient_polarCone_of_interior_nonempty hint) (isCPseudoCone_copolar hsal hK)
    hp_star hXStarC3 hXC3 hXStar_inj
  ext v w
  rw [(h1 v w).1, (h2 v w).2, real_inner_comm]

/-! ### Coordinate metric matrices and Gauss curvature nondegeneracy -/

/-- Coordinate matrix `G_{αβ} = metric X p (bV α) (bV β)` of the centroaffine metric in a basis
`bV`. -/
@[expose] noncomputable def metricMatrix {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α β ↦ TauCeti.Centroaffine.metric X p (bV α) (bV β)

/-- Definitional unfolding of `metricMatrix`. -/
theorem metricMatrix_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) :
    metricMatrix bV X p = Matrix.of fun α β ↦ TauCeti.Centroaffine.metric X p (bV α) (bV β) :=
  rfl

/-- Pointwise coordinate evaluation of `metricMatrix`. -/
@[simp, grind =] theorem metricMatrix_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (α β : Fin m) :
    metricMatrix bV X p α β = TauCeti.Centroaffine.metric X p (bV α) (bV β) :=
  rfl

/-- Coordinate derivatives `∂_γ G_{αβ}` of the centroaffine metric matrix in a basis `bV`. -/
@[expose] noncomputable def dMetricMatrix {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (γ : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α β ↦
    fderiv ℝ (fun q ↦ TauCeti.Centroaffine.metric X q (bV α) (bV β)) p (bV γ)

/-- Definitional unfolding of `dMetricMatrix`. -/
theorem dMetricMatrix_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (γ : Fin m) :
    dMetricMatrix bV X p γ = Matrix.of fun α β ↦
      fderiv ℝ (fun q ↦ TauCeti.Centroaffine.metric X q (bV α) (bV β)) p (bV γ) :=
  rfl

/-- Pointwise coordinate evaluation of `dMetricMatrix`. -/
@[simp, grind =] theorem dMetricMatrix_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (γ α β : Fin m) :
    dMetricMatrix bV X p γ α β =
      fderiv ℝ (fun q ↦ TauCeti.Centroaffine.metric X q (bV α) (bV β)) p (bV γ) :=
  rfl

/-- Symmetry of `metricMatrix bV X p` when `X` is $C^2$ at `p`. -/
lemma metricMatrix_isSymm {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {X : V → E} {p : V}
    (hXC2 : ContDiffAt ℝ 2 X p) (bV : Module.Basis (Fin m) ℝ V) :
    (metricMatrix bV X p).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, metricMatrix_apply]
  exact TauCeti.Centroaffine.metric_symm hXC2 (bV β) (bV α)

/-- Symmetry of `dMetricMatrix bV X p γ` when `X` is $C^3$ at `p`. -/
lemma dMetricMatrix_isSymm {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {X : V → E} {p : V}
    (hXC3 : ContDiffAt ℝ 3 X p) (bV : Module.Basis (Fin m) ℝ V) (γ : Fin m) :
    (dMetricMatrix bV X p γ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, dMetricMatrix_apply]
  have hXC2 : ContDiffAt ℝ 2 X p := hXC3.of_le (by norm_num)
  have hev : (fun q ↦ TauCeti.Centroaffine.metric X q (bV β) (bV α)) =ᶠ[𝓝 p]
      fun q ↦ TauCeti.Centroaffine.metric X q (bV α) (bV β) :=
    (hXC2.eventually (by simp)).mono fun _ hq ↦ TauCeti.Centroaffine.metric_symm hq (bV β) (bV α)
  rw [hev.fderiv_eq]

/-- **Relation between `metricMatrix` and Euclidean `secondFundFormMatrix`**: along a crucial pair
`(X, XStar)` near `p` with outer unit normal `N q := ‖XStar q‖⁻¹ • XStar q`,
`metricMatrix bV X p = ‖XStar p‖ • secondFundFormMatrix bV X N p`. -/
theorem metricMatrix_eq_norm_smul_secondFundFormMatrix {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (bV : Module.Basis (Fin m) ℝ V) :
    let N : V → E := fun q ↦ ‖XStar q‖⁻¹ • XStar q
    metricMatrix bV X p = ‖XStar p‖ • secondFundFormMatrix bV X N p := by
  intro N
  have hxStar_ne : XStar p ≠ 0 := hp.self_of_nhds.ne_zero.2
  have hN_diff : DifferentiableAt ℝ N p :=
    ((((hXStarC1.differentiableAt one_ne_zero).norm ℝ hxStar_ne).inv
      (norm_ne_zero_iff.mpr hxStar_ne)).smul (hXStarC1.differentiableAt one_ne_zero))
  have horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hp, hXC2.eventually (by simp),
      hXStarC1.eventually (by simp)] with q hq hqX hqXS v
    have h0 := (inner_crucial_fderiv_eq_zero hsal hK hq
      (hqX.differentiableAt (by norm_num)) (hqXS.differentiableAt one_ne_zero) v).1
    dsimp only [N]; rw [real_inner_smul_left, h0, mul_zero]
  ext α β
  rw [metricMatrix_apply,
    (metric_primal_eq_inner_and_neg_inner_fderiv hdim hsal hK hp hXC2 hXStarC1 hX_inj
      (bV α) (bV β)).1,
    Matrix.smul_apply, secondFundFormMatrix_apply,
    inner_fderiv_normal_eq_neg_inner_second_fderiv hXC2 hN_diff horth_ev (bV α) (bV β)]
  dsimp only [N]
  rw [real_inner_smul_left, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxStar_ne), one_mul]

/-- **Determinant identity linking `metricMatrix` and Euclidean `gaussCurvature`**:
`|(metricMatrix bV X p).det| = ‖XStar p‖ ^ m * gaussCurvature X N p *
  (firstFundFormMatrix bV X p).det`
for `N q := ‖XStar q‖⁻¹ • XStar q`. -/
theorem abs_det_metricMatrix_eq_mul_gaussCurvature {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (bV : Module.Basis (Fin m) ℝ V) :
    let N : V → E := fun q ↦ ‖XStar q‖⁻¹ • XStar q
    |(metricMatrix bV X p).det| =
      ‖XStar p‖ ^ m * gaussCurvature X N p * (firstFundFormMatrix bV X p).det := by
  intro N
  have hxStar_ne : XStar p ≠ 0 := hp.self_of_nhds.ne_zero.2
  have hN_diff : DifferentiableAt ℝ N p :=
    ((((hXStarC1.differentiableAt one_ne_zero).norm ℝ hxStar_ne).inv
      (norm_ne_zero_iff.mpr hxStar_ne)).smul (hXStarC1.differentiableAt one_ne_zero))
  have horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hp, hXC2.eventually (by simp),
      hXStarC1.eventually (by simp)] with q hq hqX hqXS v
    have h0 := (inner_crucial_fderiv_eq_zero hsal hK hq
      (hqX.differentiableAt (by norm_num)) (hqXS.differentiableAt one_ne_zero) v).1
    dsimp only [N]; rw [real_inner_smul_left, h0, mul_zero]
  have hli : LinearIndependent ℝ (fun α : Fin m ↦ fderiv ℝ X p (bV α)) :=
    bV.linearIndependent.map' (fderiv ℝ X p : V →ₗ[ℝ] E) (LinearMap.ker_eq_bot.mpr hX_inj)
  have hgram : firstFundFormMatrix bV X p = Matrix.gram ℝ (fun α ↦ fderiv ℝ X p (bV α)) := by
    ext α β; simp [firstFundFormMatrix_apply, Matrix.gram_apply]
  have hg_ne : (firstFundFormMatrix bV X p).det ≠ 0 :=
    hgram ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  have hg_nonneg : 0 ≤ (firstFundFormMatrix bV X p).det := by
    simpa [hgram] using Matrix.re_det_gram_nonneg (𝕜 := ℝ) (fun α : Fin m ↦ fderiv ℝ X p (bV α))
  have hg_pos : 0 < (firstFundFormMatrix bV X p).det := lt_of_le_of_ne hg_nonneg hg_ne.symm
  rw [metricMatrix_eq_norm_smul_secondFundFormMatrix hdim hsal hK hp hXC2 hXStarC1 hX_inj bV,
    Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_norm,
    gaussCurvature_eq_abs_signedGaussCurvature bV hX_inj hXC2 hN_diff horth_ev,
    signedGaussCurvature_def, abs_div, abs_of_pos hg_pos, mul_assoc, div_mul_cancel₀ _ hg_ne]

/-- **Nondegeneracy of `metricMatrix` iff `fderiv ℝ XStar p` is injective**: along a crucial pair
`(X, XStar)` near `p` with `fderiv ℝ X p` injective in codimension one,
`(metricMatrix bV X p).det ≠ 0 ↔ Injective (fderiv ℝ XStar p)`. -/
theorem det_metricMatrix_ne_zero_iff_injective_fderiv_dual {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (bV : Module.Basis (Fin m) ℝ V) :
    (metricMatrix bV X p).det ≠ 0 ↔ Injective (fderiv ℝ XStar p) := by
  have hmet : ∀ v w : V,
      TauCeti.Centroaffine.metric X p v w = -⟪fderiv ℝ XStar p v, fderiv ℝ X p w⟫ := fun v w ↦
    (metric_primal_eq_inner_and_neg_inner_fderiv hdim hsal hK hp hXC2 hXStarC1 hX_inj v w).2.1
  have hvecMul : ∀ v : V, ∀ β : Fin m,
      ((bV.repr v : Fin m → ℝ) ᵥ* metricMatrix bV X p) β =
        -⟪fderiv ℝ XStar p v, fderiv ℝ X p (bV β)⟫ := fun v β ↦ by
    rw [Matrix.vecMul, dotProduct]
    conv_rhs => rw [← bV.sum_repr v, map_sum, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [metricMatrix_apply, hmet, map_smul, real_inner_smul_left]; ring
  constructor
  · intro hdet
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hu : (bV.repr v : Fin m → ℝ) ᵥ* metricMatrix bV X p = 0 := by
      ext β; rw [Pi.zero_apply, hvecMul v β, hv, inner_zero_left, neg_zero]
    have hinv : metricMatrix bV X p * (metricMatrix bV X p)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    have hrepr0 : (bV.repr v : Fin m → ℝ) = 0 := by
      calc (bV.repr v : Fin m → ℝ)
          = (bV.repr v : Fin m → ℝ) ᵥ* (metricMatrix bV X p * (metricMatrix bV X p)⁻¹) := by
            rw [hinv, Matrix.vecMul_one]
        _ = ((bV.repr v : Fin m → ℝ) ᵥ* metricMatrix bV X p) ᵥ* (metricMatrix bV X p)⁻¹ :=
            (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hu, Matrix.zero_vecMul]
    rw [← bV.sum_repr v]
    exact Finset.sum_eq_zero fun α _ ↦ by
      have hα := congrFun hrepr0 α; simp only [Pi.zero_apply] at hα; rw [hα, zero_smul]
  · intro hXStar_inj hdet0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have horth := inner_crucial_fderiv_eq_zero hsal hK hp
      (hXC2.differentiableAt (by norm_num)) (hXStarC1.differentiableAt one_ne_zero)
    have hxStar_ne : XStar p ≠ 0 := hp.self_of_nhds.ne_zero.2
    let u : Fin (m + 1) → E := Fin.cons (XStar p) (fun α ↦ fderiv ℝ X p (bV α))
    have hu_li : LinearIndependent ℝ u := by
      refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
      rw [Fin.sum_univ_succ] at ha
      have ha0 : a 0 = 0 := by
        have h1 := congrArg (fun z ↦ ⟪XStar p, z⟫) ha
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, inner_sum,
          Finset.sum_eq_zero fun α _ ↦ by
            simp only [u, Fin.cons_succ]
            rw [real_inner_smul_right, (horth (bV α)).1, mul_zero],
          add_zero] at h1
        simp only [u, Fin.cons_zero, real_inner_self_eq_norm_sq] at h1
        exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hxStar_ne))
      have htail : fderiv ℝ X p (∑ α : Fin m, a (Fin.succ α) • bV α) = 0 := by
        rw [map_sum]; simp_rw [map_smul]; rw [ha0, zero_smul, zero_add] at ha; exact ha
      have hlin := Fintype.linearIndependent_iff.mp bV.linearIndependent (fun α ↦ a (Fin.succ α))
        ((injective_iff_map_eq_zero _).mp hX_inj _ htail)
      intro i; refine Fin.cases ha0 hlin i
    have hdimE : Module.finrank ℝ E = m + 1 := by
      rw [hdim, Module.finrank_eq_card_basis bV, Fintype.card_fin]
    let bu : Module.Basis (Fin (m + 1)) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hu_li (by simp [hdimE])
    let v : V := ∑ α : Fin m, c α • bV α
    have hrepr_v : (bV.repr v : Fin m → ℝ) = c := by
      ext α; simp [v, Finsupp.single_apply]
    set w : E := fderiv ℝ XStar p v
    set c₀ : ℝ := bu.repr w 0
    have hw_orth : ∀ α : Fin m, ⟪w, fderiv ℝ X p (bV α)⟫ = 0 := fun α ↦ by
      have hβ := congrFun hc0 α
      rw [Pi.zero_apply, ← hrepr_v, hvecMul v α, neg_eq_zero] at hβ; exact hβ
    have hw_exp : w = c₀ • XStar p +
        ∑ α : Fin m, bu.repr w (Fin.succ α) • fderiv ℝ X p (bV α) := by
      have hs := bu.sum_repr w; rw [Fin.sum_univ_succ] at hs
      simpa [bu, coe_basisOfLinearIndependentOfCardEqFinrank, u, c₀] using hs.symm
    let v₀ : V := ∑ α : Fin m, bu.repr w (Fin.succ α) • bV α
    have hw_sub : w - c₀ • XStar p = fderiv ℝ X p v₀ := by
      conv_lhs => lhs; rw [hw_exp]
      rw [add_sub_cancel_left]; simp [v₀, map_sum, map_smul]
    have hv₀_zero : fderiv ℝ X p v₀ = 0 := by
      have hnorm0 : ⟪w - c₀ • XStar p, fderiv ℝ X p v₀⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, (horth v₀).1, mul_zero, sub_zero]
        dsimp only [v₀]; rw [map_sum, inner_sum]
        exact Finset.sum_eq_zero fun α _ ↦ by rw [map_smul, real_inner_smul_right, hw_orth α,
          mul_zero]
      rw [hw_sub, real_inner_self_eq_norm_sq] at hnorm0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hw_col : w = c₀ • XStar p := sub_eq_zero.mp (hw_sub.trans hv₀_zero)
    have hbu0 : c₀ = 0 := by
      have hxp := (horth v).2
      change ⟪X p, w⟫ = 0 at hxp
      rw [hw_col, real_inner_smul_right, hp.self_of_nhds.2.1] at hxp; linarith
    have hv_zero : v = 0 := (injective_iff_map_eq_zero _).mp hXStar_inj v
      (by change w = 0; rw [hw_col, hbu0, zero_smul])
    apply hc_ne; rw [← hrepr_v, hv_zero]; simp

/-- **Positive Euclidean Gauss curvature iff `fderiv ℝ XStar p` is injective**: for
`N q := ‖XStar q‖⁻¹ • XStar q`, `0 < gaussCurvature X N p ↔ Injective (fderiv ℝ XStar p)`. -/
theorem gaussCurvature_pos_iff_injective_fderiv_dual {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC2 : ContDiffAt ℝ 2 X p) (hXStarC1 : ContDiffAt ℝ 1 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (bV : Module.Basis (Fin m) ℝ V) :
    0 < gaussCurvature X (fun q ↦ ‖XStar q‖⁻¹ • XStar q) p ↔ Injective (fderiv ℝ XStar p) := by
  rw [← det_metricMatrix_ne_zero_iff_injective_fderiv_dual hdim hsal hK hp hXC2 hXStarC1 hX_inj bV,
    ← abs_pos, abs_det_metricMatrix_eq_mul_gaussCurvature hdim hsal hK hp hXC2 hXStarC1 hX_inj bV]
  have hxStar_pos : 0 < ‖XStar p‖ ^ m :=
    pow_pos (norm_pos_iff.mpr hp.self_of_nhds.ne_zero.2) m
  have hli : LinearIndependent ℝ (fun α : Fin m ↦ fderiv ℝ X p (bV α)) :=
    bV.linearIndependent.map' (fderiv ℝ X p : V →ₗ[ℝ] E) (LinearMap.ker_eq_bot.mpr hX_inj)
  have hgram : firstFundFormMatrix bV X p = Matrix.gram ℝ (fun α ↦ fderiv ℝ X p (bV α)) := by
    ext α β; simp [firstFundFormMatrix_apply, Matrix.gram_apply]
  have hg_ne : (firstFundFormMatrix bV X p).det ≠ 0 :=
    hgram ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  have hg_nonneg : 0 ≤ (firstFundFormMatrix bV X p).det := by
    simpa [hgram] using Matrix.re_det_gram_nonneg (𝕜 := ℝ) (fun α : Fin m ↦ fderiv ℝ X p (bV α))
  have hg_pos : 0 < (firstFundFormMatrix bV X p).det := lt_of_le_of_ne hg_nonneg hg_ne.symm
  exact ⟨fun h ↦ mul_pos (mul_pos hxStar_pos h) hg_pos, fun h ↦ by
    by_contra hle; push Not at hle
    have h0 : gaussCurvature X (fun q ↦ ‖XStar q‖⁻¹ • XStar q) p = 0 :=
      le_antisymm hle (abs_nonneg _)
    rw [h0, mul_zero, zero_mul] at h; exact lt_irrefl 0 h⟩

/-- **Nondegeneracy of `metricMatrix`**: under the Section 5 hypotheses, `metricMatrix bV X p`
has nonzero determinant. -/
theorem det_metricMatrix_ne_zero {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {X XStar : V → E} {p : V}
    (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
    (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p))
    (bV : Module.Basis (Fin m) ℝ V) :
    (metricMatrix bV X p).det ≠ 0 :=
  (det_metricMatrix_ne_zero_iff_injective_fderiv_dual hdim hsal hK hp
    (hXC3.of_le (by norm_num)) (hXStarC3.of_le (by norm_num)) hX_inj bV).mpr hXStar_inj

end OpenImmersionHelpers

end Papers.arxiv_2407_17320
