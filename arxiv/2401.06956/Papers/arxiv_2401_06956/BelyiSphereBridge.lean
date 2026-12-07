module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wei, Yingyi Wu, Bin Xu, "A note on
   Rational Maps with three branching points on the Riemann sphere", arXiv:2401.06956,
   https://arxiv.org/abs/2401.06956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06956.Defs
public import TauCeti.GroupTheory.Perm.Partition

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
import PaperLib.Topology.Covering.Permanence
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Classification
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.Basic
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.PuncturedNeighborhoodComponents
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.Comp
import TauCeti.Topology.Covering.Finite
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange
import TauCeti.Topology.Homotopy.Monodromy.Basic
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Belyi-to-Riemann-Sphere Realization Bridge

Proves that any connected permutation triple `T` of degree `k` whose algebraic orbifold coverings
are trivial (`HasTrivialOrbifoldCoverings T`) is realized by a degree-`k` rational map on the
Riemann sphere `OnePoint ℂ` branched only over `{0, 1, ∞}` with exact fiber partitions equal to
the full cycle types of `T.σ0`, `T.σ1`, and `T.σinf`.

## Main declarations

- `Papers.«arxiv-2401.06956».exists_rationalMap_of_hasTrivialOrbifoldCoverings`: realizes a
  connected permutation triple with trivial orbifold coverings by a finite holomorphic map
  `OnePoint ℂ → OnePoint ℂ` branched over `{0, 1, ∞}` with matching fiber partitions.

## Source correspondence

Corresponds to the Riemann existence / uniformization step used in Section 3 of `arXiv:2401.06956v9`
(`main.tex`), turning an admissible monodromy permutation triple
whose associated compact Riemann surface is simply connected into a rational map on the Riemann
sphere.
-/

@[expose] public section

namespace Papers.arxiv_2401_06956

open Equiv Function Metric OnePoint Set Topology TopologicalSpace
open TauCeti TauCeti.ThricePuncturedSphere
open scoped ContDiff Manifold

/-! ### Helper Lemmas on Covering Maps and Biholomorphic Precomposition -/

private lemma isDiscrete_preimage_of_isCoveringMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {q : E → X} (hq : IsCoveringMap q) {S : Set X} (hS : IsDiscrete S) :
    IsDiscrete (q ⁻¹' S) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen] at hS ⊢
  intro e he
  obtain ⟨V, hVo, hVS⟩ := hS (q e) he
  obtain ⟨φ, heφ, hφq⟩ := hq.isLocalHomeomorph e
  refine ⟨φ.source ∩ q ⁻¹' V, φ.open_source.inter (hVo.preimage hq.continuous), ?_⟩
  ext e'
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨he'φ, he'V⟩, he'S⟩
    have hqe' : q e' = q e := by
      have hmem : q e' ∈ V ∩ S := ⟨he'V, he'S⟩
      rw [hVS, mem_singleton_iff] at hmem
      exact hmem
    have hφeq : φ e' = φ e := by simpa [hφq] using hqe'
    exact φ.injOn he'φ heφ hφeq
  · rintro rfl
    have hqeV : q e' ∈ V := by
      have : q e' ∈ V ∩ S := by rw [hVS]; exact mem_singleton _
      exact this.1
    exact ⟨⟨heφ, hqeV⟩, he⟩

private noncomputable def biholomorphToFiniteHolomorphicMap {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) X :=
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable
    (f := e)
    ((e.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero)
    ⟨((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ), fun h ↦
      OnePoint.coe_ne_infty (0 : ℂ) (e.injective h)⟩

private lemma coe_biholomorphToFiniteHolomorphicMap {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    ⇑(biholomorphToFiniteHolomorphicMap e) = ⇑e :=
  TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _

private lemma localMultiplicity_biholomorphToFiniteHolomorphicMap {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (p : OnePoint ℂ) :
    TauCeti.RiemannSurface.localMultiplicity (biholomorphToFiniteHolomorphicMap e) p = 1 := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  rw [TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
    (Filter.Eventually.of_forall (biholomorphToFiniteHolomorphicMap e).holomorphic)]
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  rw [coe_biholomorphToFiniteHolomorphicMap]
  exact e.injective.injOn

private lemma degree_biholomorphToFiniteHolomorphicMap {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [PreconnectedSpace X]
    (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    TauCeti.RiemannSurface.degree (biholomorphToFiniteHolomorphicMap e) = 1 := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  rw [TauCeti.RiemannSurface.degree_eq_fiber_sum (biholomorphToFiniteHolomorphicMap e) (e ∞)]
  have hfib : ((biholomorphToFiniteHolomorphicMap e).finite_fiber (e ∞)).toFinset =
      {(∞ : OnePoint ℂ)} := by
    ext p
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton, coe_biholomorphToFiniteHolomorphicMap]
    exact ⟨fun h ↦ e.injective h, fun h ↦ by rw [h]⟩
  rw [hfib, Finset.sum_singleton, localMultiplicity_biholomorphToFiniteHolomorphicMap]

private lemma branchValues_biholomorphToFiniteHolomorphicMap {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (biholomorphToFiniteHolomorphicMap e).branchValues = ∅ := by
  ext y
  simp [TauCeti.RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff,
    localMultiplicity_biholomorphToFiniteHolomorphicMap]

private lemma fiberPartition_comp_biholomorph {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [PreconnectedSpace X]
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X (OnePoint ℂ))
    (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (y : OnePoint ℂ) :
    fiberPartition (f.comp (biholomorphToFiniteHolomorphicMap e)) y = fiberPartition f y := by
  classical
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  let e_hom := biholomorphToFiniteHolomorphicMap e
  rw [fiberPartition_def, fiberPartition_def]
  have hmap : ((f.comp e_hom).finite_fiber y).toFinset.image e_hom =
      (f.finite_fiber y).toFinset := by
    ext x
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply, e_hom,
      coe_biholomorphToFiniteHolomorphicMap]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hx; exact ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩
  have hinj : Function.Injective e_hom := by
    rw [show ⇑e_hom = ⇑e from coe_biholomorphToFiniteHolomorphicMap e]
    exact e.injective
  rw [← hmap, Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  change TauCeti.RiemannSurface.localMultiplicity (f.comp e_hom) p =
    TauCeti.RiemannSurface.localMultiplicity f (e_hom p)
  rw [TauCeti.RiemannSurface.localMultiplicity_comp,
    localMultiplicity_biholomorphToFiniteHolomorphicMap, mul_one]

/-! ### Peripheral Cycle Powers and Simple Connectivity of the Filled Cover -/

/-- If a covering map `q : E → FilledCover p` restricts over `E₀ = q ⁻¹' range incl` to a
covering `r₀ : E₀ → X₀` with composite `p₀ = p ∘ r₀`, then any power `g ^ m` of a peripheral loop
element `g` (transported from a local loop `δ` in `q_punc.neighborhood` along `α`) that fixes
`r₀ y` in the fiber of `p` also fixes `y` in the fiber of `p₀`. -/
private lemma monodromy_pow_eq_self_of_puncture
    {X₀ E : Type*} [TopologicalSpace X₀] [TopologicalSpace E]
    {p : X₀ → ThricePuncturedSphere} (hp : IsCoveringMap p)
    (hfin : Finite (p ⁻¹' {basePt}))
    {q : E → FilledCover p} (hq : IsCoveringMap q)
    {r₀ : (q ⁻¹' range (PunctureFilling.incl (FilledCover.chart p))) → X₀}
    (hr₀ : IsCoveringMap r₀)
    (hcomm : q ∘ (Subtype.val : (q ⁻¹' range (PunctureFilling.incl (FilledCover.chart p))) → E) =
      PunctureFilling.incl (FilledCover.chart p) ∘ r₀)
    (hp₀ : IsCoveringMap (p ∘ r₀))
    (q_punc : Puncture) {y_loc : ThricePuncturedSphere} (hy_loc : y_loc ∈ q_punc.neighborhood)
    (α : Path basePt y_loc)
    (δ : Path (⟨y_loc, hy_loc⟩ : q_punc.neighborhood) ⟨y_loc, hy_loc⟩)
    (g : FundamentalGroup ThricePuncturedSphere basePt)
    (hg : (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨y_loc, hy_loc⟩
        (FundamentalGroup.fromPath (.mk δ))) = g)
    (y : (p ∘ r₀) ⁻¹' {basePt}) {m : ℕ}
    (hfix : hp.monodromy (g ^ m).toPath ⟨r₀ y.1, y.2⟩ = ⟨r₀ y.1, y.2⟩) :
    hp₀.monodromy (g ^ m).toPath y = y := by
  let incl := PunctureFilling.incl (FilledCover.chart p)
  let c_loc : FundamentalGroup q_punc.neighborhood ⟨y_loc, hy_loc⟩ :=
    FundamentalGroup.fromPath (.mk δ)
  let i_nbhd : C(q_punc.neighborhood, ThricePuncturedSphere) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let c_amb : FundamentalGroup ThricePuncturedSphere y_loc :=
    FundamentalGroup.map i_nbhd ⟨y_loc, hy_loc⟩ c_loc
  have hgm : (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (c_amb ^ m) = g ^ m := by
    rw [map_pow, hg]
  -- Basepoint-change along `α` reduces the claim to the local basepoint `y_loc`.
  rw [← hgm] at hfix ⊢
  rw [← hp₀.monodromy_eq_self_iff_fundamentalGroupMulEquivOfPath_symm_apply α y (c_amb ^ m)]
  have hfix1 : hp.monodromy (c_amb ^ m).toPath (hp.monodromy (.mk α) ⟨r₀ y.1, y.2⟩) =
      hp.monodromy (.mk α) ⟨r₀ y.1, y.2⟩ :=
    (hp.monodromy_eq_self_iff_fundamentalGroupMulEquivOfPath_symm_apply α ⟨r₀ y.1, y.2⟩
      (c_amb ^ m)).mpr hfix
  set y₁ : (p ∘ r₀) ⁻¹' {y_loc} := hp₀.monodromy (.mk α) y
  set x₁ : p ⁻¹' {y_loc} := hp.monodromy (.mk α) ⟨r₀ y.1, y.2⟩
  have hr₀y₁ : r₀ y₁.1 = x₁.1 := by
    let r₀C : C(_, X₀) := ⟨r₀, hr₀.continuous⟩
    have hfm := hp₀.fiberMap_monodromy hp r₀C rfl (.mk α) y
    have h1 := Function.fiberMap_apply_coe (f := r₀C) rfl y_loc y₁
    have h2 : Function.fiberMap (f := r₀C) rfl basePt y = ⟨r₀ y.1, y.2⟩ :=
      Subtype.ext (Function.fiberMap_apply_coe (f := r₀C) rfl basePt y)
    rw [h2] at hfm
    exact h1.symm.trans (congrArg Subtype.val hfm)
  -- Lift `c_loc ^ m` to a loop `γ_nbhd` inside `p ⁻¹' q_punc.neighborhood` based at `x₁'`.
  have hx₁p : p x₁.1 = y_loc := x₁.2
  let x₁' : p ⁻¹' q_punc.neighborhood := ⟨x₁.1, by rw [mem_preimage, hx₁p]; exact hy_loc⟩
  let p_nbhd : p ⁻¹' q_punc.neighborhood → q_punc.neighborhood :=
    q_punc.neighborhood.restrictPreimage p
  have hp_nbhd : IsCoveringMap p_nbhd := hp.restrictPreimage q_punc.neighborhood
  have hx₁p_sub : p_nbhd x₁' = ⟨y_loc, hy_loc⟩ := Subtype.ext hx₁p
  let x₁_sub : p_nbhd ⁻¹' {⟨y_loc, hy_loc⟩} := ⟨x₁', hx₁p_sub⟩
  have hfix_nbhd : hp_nbhd.monodromy (c_loc ^ m).toPath x₁_sub = x₁_sub := by
    have hcoe := hp_nbhd.coe_monodromy_mapOfEq hp
      (g := ⟨Subtype.val, continuous_subtype_val⟩) (f := i_nbhd) rfl rfl (c_loc ^ m) x₁_sub x₁ rfl
    have hmap : FundamentalGroup.mapOfEq i_nbhd rfl (c_loc ^ m) = c_amb ^ m := by
      rw [map_pow]
      congr 1
      apply CategoryTheory.End.ext
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    rw [hmap] at hcoe
    have hval : ((hp_nbhd.monodromy (c_loc ^ m).toPath x₁_sub : p ⁻¹' q_punc.neighborhood) : X₀) =
        x₁.1 := by
      have h1 : (hp.monodromy (c_amb ^ m).toPath x₁ : X₀) = x₁.1 := congrArg Subtype.val hfix1
      exact hcoe.symm.trans h1
    exact Subtype.ext (Subtype.ext hval)
  obtain ⟨β, hβ⟩ := (hp_nbhd.monodromy_eq_self_iff_mem_range x₁_sub (c_loc ^ m)).mp hfix_nbhd
  obtain ⟨γ_nbhd, hγ_nbhd⟩ := Quotient.exists_rep β.toPath
  have hβ_eq : FundamentalGroup.fromPath (.mk γ_nbhd) = β := by
    apply CategoryTheory.End.ext
    exact hγ_nbhd
  -- Every point of `γ_nbhd` lies in the same connected component of `p ⁻¹' q_punc.neighborhood`,
  -- hence in the range of the filling chart `FilledCover.chart p i`.
  let i : FilledPoint p := (FilledPoint.sigmaEquiv p).symm ⟨q_punc, ConnectedComponents.mk x₁'⟩
  have hi_sig : FilledPoint.sigmaEquiv p i = ⟨q_punc, ConnectedComponents.mk x₁'⟩ :=
    (FilledPoint.sigmaEquiv p).apply_symm_apply _
  let γ_X₀ : Path x₁.1 x₁.1 := γ_nbhd.map continuous_subtype_val
  have hγ_range : ∀ t : unitInterval, γ_X₀ t ∈ range (FilledCover.chart p i) := by
    intro t
    rw [FilledCover.range_chart hp hfin i]
    have hconn_t : ConnectedComponents.mk (γ_nbhd t) = ConnectedComponents.mk x₁' := by
      have hpre : IsPreconnected (range (ConnectedComponents.mk ∘ γ_nbhd)) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image _
          (ConnectedComponents.continuous_coe.comp γ_nbhd.continuous).continuousOn
      have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre
      have h0 : ConnectedComponents.mk (γ_nbhd 0) = ConnectedComponents.mk x₁' := by
        rw [γ_nbhd.source]
      exact (hsub ⟨t, rfl⟩ ⟨0, rfl⟩).trans h0
    rw [hi_sig]
    exact ⟨(γ_nbhd t).2, hconn_t⟩
  -- Factor `incl ∘ γ_X₀` through the convex (hence simply connected) unit disc `ball (0 : ℂ) 1`.
  let e_chart := (FilledCover.isOpenEmbedding_chart hp hfin i).isEmbedding.toHomeomorph
  have he_chart_symm : ∀ (z : X₀) (hz : z ∈ range (FilledCover.chart p i)),
      FilledCover.chart p i (e_chart.symm ⟨z, hz⟩) = z := fun z hz ↦
    congrArg Subtype.val (e_chart.apply_symm_apply ⟨z, hz⟩)
  let γ_pdisc : Path (e_chart.symm ⟨x₁.1, by simpa [γ_X₀] using hγ_range 0⟩)
      (e_chart.symm ⟨x₁.1, by simpa [γ_X₀] using hγ_range 0⟩) :=
    { toFun := fun t ↦ e_chart.symm ⟨γ_X₀ t, hγ_range t⟩
      continuous_toFun := e_chart.symm.continuous.comp (γ_X₀.continuous.subtype_mk hγ_range)
      source' := by congr 1; exact Subtype.ext γ_X₀.source
      target' := by congr 1; exact Subtype.ext γ_X₀.target }
  let γ_disc : Path (Set.inclusion sdiff_subset (e_chart.symm ⟨x₁.1,
      by simpa [γ_X₀] using hγ_range 0⟩))
      (Set.inclusion sdiff_subset (e_chart.symm ⟨x₁.1, by simpa [γ_X₀] using hγ_range 0⟩)) :=
    γ_pdisc.map (continuous_inclusion sdiff_subset)
  have hdisc_sc : SimplyConnectedSpace (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    infer_instance
  have hhom_disc : Path.Homotopic γ_disc (Path.refl _) :=
    SimplyConnectedSpace.paths_homotopic γ_disc (Path.refl _)
  have hhom_PX :
      Path.Homotopic (γ_X₀.map (PunctureFilling.continuous_incl (φ := FilledCover.chart p)))
        (Path.refl (incl x₁.1)) := by
    obtain ⟨H⟩ := hhom_disc.map ⟨PunctureFilling.disc (FilledCover.chart p) i,
      PunctureFilling.continuous_disc i⟩
    have hpt : PunctureFilling.disc (FilledCover.chart p) i
        (Set.inclusion sdiff_subset (e_chart.symm ⟨x₁.1, by simpa [γ_X₀] using hγ_range 0⟩)) =
        incl x₁.1 := by
      rw [PunctureFilling.disc_inclusion, he_chart_symm]
    have hpt_all : ∀ t : unitInterval,
        (γ_disc.map (PunctureFilling.continuous_disc (φ := FilledCover.chart p) i)) t =
          incl (γ_X₀ t) := fun t ↦ by
      change PunctureFilling.disc (FilledCover.chart p) i
        (Set.inclusion sdiff_subset (e_chart.symm ⟨γ_X₀ t, hγ_range t⟩)) = incl (γ_X₀ t)
      rw [PunctureFilling.disc_inclusion, he_chart_symm]
    refine ⟨{ toContinuousMap := H.toContinuousMap
              map_zero_left := fun t ↦ (H.map_zero_left t).trans (hpt_all t)
              map_one_left := fun t ↦ (H.map_one_left t).trans hpt
              prop' := fun s t ht ↦ (H.prop' s t ht).trans (hpt_all t) }⟩
  -- Identify the image of `γ_X₀` in `π₁(ThricePuncturedSphere, y_loc)` with `c_amb ^ m`.
  let β_X₀ : FundamentalGroup X₀ x₁.1 := FundamentalGroup.fromPath (.mk γ_X₀)
  have hβ_X₀_p : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx₁p β_X₀ = c_amb ^ m := by
    have h1 : FundamentalGroup.map i_nbhd ⟨y_loc, hy_loc⟩
        (FundamentalGroup.mapOfEq ⟨p_nbhd, hp_nbhd.continuous⟩ hx₁p_sub β) = c_amb ^ m := by
      have h1' := congrArg (FundamentalGroup.map i_nbhd ⟨y_loc, hy_loc⟩) hβ
      rw [map_pow] at h1'
      exact h1'
    refine Eq.trans ?_ h1
    rw [← hβ_eq]
    apply CategoryTheory.End.ext
    change ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx₁p
        (FundamentalGroup.fromPath (.mk γ_X₀))).asHom) =
      ((FundamentalGroup.map i_nbhd ⟨y_loc, hy_loc⟩
        (FundamentalGroup.mapOfEq ⟨p_nbhd, hp_nbhd.continuous⟩ hx₁p_sub
          (FundamentalGroup.fromPath (.mk γ_nbhd)))).asHom)
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    change ((Path.Homotopic.Quotient.mk γ_X₀).map ⟨p, hp.continuous⟩).cast hx₁p.symm hx₁p.symm =
      (((Path.Homotopic.Quotient.mk γ_nbhd).map ⟨p_nbhd, hp_nbhd.continuous⟩).cast
        hx₁p_sub.symm hx₁p_sub.symm).map i_nbhd
    rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    rfl
  -- Identify the image of `γ_X₀` in `π₁(FilledCover p, incl x₁.1)` with `1`.
  have hβ_X₀_incl : FundamentalGroup.mapOfEq ⟨incl, PunctureFilling.continuous_incl⟩ rfl β_X₀ =
      1 := by
    apply CategoryTheory.End.ext
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    change (Path.Homotopic.Quotient.mk γ_X₀).map ⟨incl, PunctureFilling.continuous_incl⟩ =
      Path.Homotopic.Quotient.refl (incl x₁.1)
    rw [← Path.Homotopic.Quotient.mk_map]
    exact Quotient.sound hhom_PX
  -- Compare monodromy of `β_X₀` along `r₀` with monodromy along `p₀` and `q`.
  let y₁_r : r₀ ⁻¹' {x₁.1} := ⟨y₁.1, hr₀y₁⟩
  let y₁_q : q ⁻¹' {incl x₁.1} := ⟨y₁.1.1, by
    change q y₁.1.1 = incl x₁.1
    have hc := congrFun hcomm y₁.1
    simp only [Function.comp_apply] at hc
    rw [hc, hr₀y₁]⟩
  have hstep1 : (hp₀.monodromy (c_amb ^ m).toPath y₁ :
      (q ⁻¹' range (PunctureFilling.incl (FilledCover.chart p)))) =
      (hr₀.monodromy β_X₀.toPath y₁_r :
        (q ⁻¹' range (PunctureFilling.incl (FilledCover.chart p)))) := by
    rw [← hβ_X₀_p]
    exact hr₀.coe_monodromy_mapOfEq hp₀ (g := ContinuousMap.id _) (f := ⟨p, hp.continuous⟩)
      rfl hx₁p β_X₀ y₁_r y₁ rfl
  have hstep2 : (hq.monodromy (1 : FundamentalGroup (FilledCover p) (incl x₁.1)).toPath y₁_q : E) =
      ((hr₀.monodromy β_X₀.toPath y₁_r :
        (q ⁻¹' range (PunctureFilling.incl (FilledCover.chart p)))) : E) := by
    rw [← hβ_X₀_incl]
    exact hr₀.coe_monodromy_mapOfEq hq
      (g := ⟨Subtype.val, continuous_subtype_val⟩)
      (f := ⟨incl, PunctureFilling.continuous_incl⟩)
      hcomm rfl β_X₀ y₁_r y₁_q rfl
  have hstep3 : (hq.monodromy (1 : FundamentalGroup (FilledCover p) (incl x₁.1)).toPath y₁_q : E) =
      y₁.1.1 := by
    change (hq.monodromy (Path.Homotopic.Quotient.refl (incl x₁.1)) y₁_q : E) = y₁.1.1
    rw [IsCoveringMap.monodromy_refl]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  have heq : ((hp₀.monodromy (c_amb ^ m).toPath y₁ :
      (q ⁻¹' range (PunctureFilling.incl (FilledCover.chart p)))) : E) = y₁.1.1 := by
    rw [hstep1, ← hstep2, hstep3]
  exact heq

/-- If a connected fiber-numbered cover `c` of `ThricePuncturedSphere` has monodromy triple `T`
satisfying `HasTrivialOrbifoldCoverings T`, then its filled cover `FilledCover ⇑c.cover.proj` is
covering-simply-connected (`TopologicalSpace.IsSimplyConnectedSpace`). -/
private lemma isSimplyConnectedSpace_filledCover {k : ℕ}
    (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt k)
    (htriv : HasTrivialOrbifoldCoverings (c.cover.isCoveringMap_proj.monodromyTriple c.ν)) :
    TopologicalSpace.IsSimplyConnectedSpace (FilledCover ⇑c.cover.proj) := by
  let X₀ : Type := (c.cover : TopCat)
  let p : X₀ → ThricePuncturedSphere := ⇑c.cover.proj
  have hp : IsCoveringMap p := c.cover.isCoveringMap_proj
  have hfin : Finite (p ⁻¹' {basePt}) := Finite.of_equiv _ c.ν.symm
  let : ChartedSpace ℂ (FilledCover p) := FilledCover.chartedSpace hp hfin
  have : ConnectedSpace (FilledCover p) := PunctureFilling.connectedSpace
  have : PathConnectedSpace (FilledCover p) :=
    ModelWithCorners.pathConnectedSpace 𝓘(ℂ) (FilledCover p)
  rw [TopologicalSpace.isSimplyConnectedSpace_iff]
  refine ⟨inferInstance, pathConnectedSpace_iff_univ.mp inferInstance,
    fun E _ hEne hEpc q hq ↦ ?_⟩
  have : PathConnectedSpace E := pathConnectedSpace_iff_univ.mpr hEpc
  have : ConnectedSpace E := inferInstance
  -- Pull back the complex charted structure along `q` to show `E₀ = q ⁻¹' range incl` is
  -- path-connected by removing the closed discrete set `Z = q ⁻¹' range center`.
  let : ChartedSpace ℂ E := hq.isLocalHomeomorph.chartedSpaceComap (H := ℂ)
  let incl := PunctureFilling.incl (FilledCover.chart p)
  let U₀ : Set (FilledCover p) := range incl
  let E₀ : Set E := q ⁻¹' U₀
  let Z : Set E := q ⁻¹' range (PunctureFilling.center (FilledCover.chart p))
  have hZ_compl : Zᶜ = E₀ := by
    simp only [Z, E₀, U₀, incl, ← preimage_compl, PunctureFilling.compl_range_center]
  have hZ_closed : IsClosed Z :=
    PunctureFilling.isClosed_range_center.preimage hq.continuous
  have hZ_disc : IsDiscrete Z :=
    isDiscrete_preimage_of_isCoveringMap hq PunctureFilling.isDiscrete_range_center
  have hE₀_pc : IsPathConnected E₀ := by
    rw [← hZ_compl]
    exact TauCeti.isPathConnected_compl_of_isDiscrete_of_one_lt_rank (E := ℂ)
      (by simp [Complex.rank_real_complex]) hZ_closed hZ_disc
  have : PathConnectedSpace E₀ := isPathConnected_iff_pathConnectedSpace.mp hE₀_pc
  -- Form the composite covering map `p₀ : E₀ → ThricePuncturedSphere` through `X₀ = c.cover`.
  let e_incl : X₀ ≃ₜ U₀ :=
    (PunctureFilling.isOpenEmbedding_incl
      (fun i ↦ (FilledCover.isOpenEmbedding_chart hp hfin i).continuous)).isEmbedding.toHomeomorph
  have he_incl_symm : ∀ u : U₀, incl (e_incl.symm u) = u.1 := fun u ↦
    congrArg Subtype.val (e_incl.apply_symm_apply u)
  let q₀ : E₀ → U₀ := U₀.restrictPreimage q
  have hq₀ : IsCoveringMap q₀ := hq.restrictPreimage U₀
  let r₀ : E₀ → X₀ := e_incl.symm ∘ q₀
  have hr₀ : IsCoveringMap r₀ := hq₀.homeomorph_comp e_incl.symm
  have hcomm : q ∘ (Subtype.val : E₀ → E) = incl ∘ r₀ := by
    funext e
    change q e.1 = incl (e_incl.symm (q₀ e))
    rw [he_incl_symm]
    rfl
  have hfin_all : ∀ z : ThricePuncturedSphere, (p ⁻¹' {z}).Finite := fun z ↦ by
    have := TauCeti.finite_fiber_of_finite_fiber hp hfin z
    exact Set.toFinite _
  let p₀ : E₀ → ThricePuncturedSphere := p ∘ r₀
  have hp₀ : IsCoveringMap p₀ := hp.comp hr₀ hfin_all
  -- Package the monodromy action of `π₁(ℂ \ {0, 1}, 1/2)` on `F = p₀ ⁻¹' {basePt}`.
  let T := hp.monodromyTriple c.ν
  let F : Type := ↥(p₀ ⁻¹' {basePt})
  let γ₀ : Equiv.Perm F := hp₀.monodromyPerm basePt periph0
  let γ₁ : Equiv.Perm F := hp₀.monodromyPerm basePt periph1
  let π : F → Fin k := fun y ↦ c.ν ⟨r₀ y.1, y.2⟩
  have hFne : Nonempty F := ((hp₀.pathConnectedSpace_iff basePt).mp inferInstance).1
  have hFtrans :
      MulAction.IsPretransitive (Subgroup.closure ({γ₀, γ₁} : Set (Equiv.Perm F))) F := by
    have hrange : Subgroup.closure ({γ₀, γ₁} : Set (Equiv.Perm F)) =
        (hp₀.monodromyPerm basePt).range := by
      rw [MonoidHom.range_eq_map, ← closure_periph0_periph1, MonoidHom.map_closure]
      congr 1
      ext σ
      simp [γ₀, γ₁]
    refine ⟨fun y₁ y₂ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hp₀.exists_monodromy_eq y₁ y₂
    refine ⟨⟨hp₀.monodromyPerm basePt g, hrange ▸ ⟨g, rfl⟩⟩, ?_⟩
    exact hg
  have hequiv : ∀ (g : FundamentalGroup ThricePuncturedSphere basePt) (y : F),
      π (hp₀.monodromyPerm basePt g y) =
        c.ν.permCongr (hp.monodromyPerm basePt g) (π y) := by
    intro g y
    let r₀C : C(E₀, X₀) := ⟨r₀, hr₀.continuous⟩
    have hfm := hp₀.fiberMap_monodromy hp r₀C rfl g.toPath y
    have h1 : Function.fiberMap (f := r₀C) rfl basePt (hp₀.monodromyPerm basePt g y) =
        ⟨r₀ (hp₀.monodromyPerm basePt g y).1, (hp₀.monodromyPerm basePt g y).2⟩ :=
      Subtype.ext (Function.fiberMap_apply_coe (f := r₀C) rfl basePt _)
    have h2 : Function.fiberMap (f := r₀C) rfl basePt y = ⟨r₀ y.1, y.2⟩ :=
      Subtype.ext (Function.fiberMap_apply_coe (f := r₀C) rfl basePt _)
    change c.ν ⟨r₀ (hp₀.monodromyPerm basePt g y).1, (hp₀.monodromyPerm basePt g y).2⟩ = _
    rw [← h1, show hp₀.monodromyPerm basePt g y = hp₀.monodromy g.toPath y from rfl, hfm, h2,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have hπ0 : ∀ y, π (γ₀ y) = T.σ0 (π y) := fun y ↦ by
    dsimp only [T, γ₀]
    rw [IsCoveringMap.monodromyTriple_σ0]
    exact hequiv periph0 y
  have hπ1 : ∀ y, π (γ₁ y) = T.σ1 (π y) := fun y ↦ by
    dsimp only [T, γ₁]
    rw [IsCoveringMap.monodromyTriple_σ1]
    exact hequiv periph1 y
  -- Helper: if `σ` is the `ν`-conjugated monodromy of `g`, then `g ^ minimalPeriod σ (π y)` fixes
  -- `⟨r₀ y.1, y.2⟩` under `hp.monodromy`.
  have hfix_base : ∀ (g : FundamentalGroup ThricePuncturedSphere basePt) (y : F),
      let σ := c.ν.permCongr (hp.monodromyPerm basePt g)
      hp.monodromy (g ^ Function.minimalPeriod σ (π y)).toPath ⟨r₀ y.1, y.2⟩ = ⟨r₀ y.1, y.2⟩ := by
    intro g y σ
    have hiter : (σ ^ Function.minimalPeriod σ (π y)) (π y) = π y := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    have hpow : σ ^ Function.minimalPeriod σ (π y) =
        c.ν.permCongr (hp.monodromyPerm basePt (g ^ Function.minimalPeriod σ (π y))) := by
      change (c.ν.permCongrHom (hp.monodromyPerm basePt g)) ^ Function.minimalPeriod σ (π y) =
        c.ν.permCongrHom (hp.monodromyPerm basePt (g ^ Function.minimalPeriod σ (π y)))
      rw [map_pow, map_pow]
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hiter
    exact c.ν.injective hiter
  have hper0 : ∀ y, (γ₀ ^ Function.minimalPeriod T.σ0 (π y)) y = y := by
    intro y
    dsimp only [γ₀]
    rw [← map_pow, IsCoveringMap.coe_monodromyPerm]
    have hfix : hp.monodromy (periph0 ^ Function.minimalPeriod T.σ0 (π y)).toPath
        ⟨r₀ y.1, y.2⟩ = ⟨r₀ y.1, y.2⟩ := by
      simpa [T, IsCoveringMap.monodromyTriple_σ0] using hfix_base periph0 y
    exact monodromy_pow_eq_self_of_puncture hp hfin hq hr₀ hcomm hp₀ .zero
      zeroBasePt.2 αZero δZero periph0 transport_δZero_eq_periph0 y hfix
  have hper1 : ∀ y, (γ₁ ^ Function.minimalPeriod T.σ1 (π y)) y = y := by
    intro y
    dsimp only [γ₁]
    rw [← map_pow, IsCoveringMap.coe_monodromyPerm]
    have hfix : hp.monodromy (periph1 ^ Function.minimalPeriod T.σ1 (π y)).toPath
        ⟨r₀ y.1, y.2⟩ = ⟨r₀ y.1, y.2⟩ := by
      simpa [T, IsCoveringMap.monodromyTriple_σ1] using hfix_base periph1 y
    exact monodromy_pow_eq_self_of_puncture hp hfin hq hr₀ hcomm hp₀ .one
      oneBasePt.2 αOne δOne periph1 transport_δOne_eq_periph1 y hfix
  have hperInf : ∀ y, (((γ₁ * γ₀)⁻¹) ^ Function.minimalPeriod T.σinf (π y)) y = y := by
    intro y
    have hγinf : (γ₁ * γ₀)⁻¹ = hp₀.monodromyPerm basePt periphInf := by
      rw [periphInf_def, map_inv, map_mul]
    rw [hγinf, ← map_pow, IsCoveringMap.coe_monodromyPerm]
    have hfix : hp.monodromy (periphInf ^ Function.minimalPeriod T.σinf (π y)).toPath
        ⟨r₀ y.1, y.2⟩ = ⟨r₀ y.1, y.2⟩ := by
      simpa [T, IsCoveringMap.monodromyTriple_σinf] using hfix_base periphInf y
    exact monodromy_pow_eq_self_of_puncture hp hfin hq hr₀ hcomm hp₀ .inf
      infBasePt.2 αPlus δInf periphInf transport_δInf_eq_periphInf y hfix
  -- Apply triviality of orbifold coverings to get bijectivity of `π`, hence unique fiber of `q`.
  have hπ_bij : Function.Bijective π :=
    htriv F γ₀ γ₁ π hFne hFtrans hπ0 hπ1 hper0 hper1 hperInf
  obtain ⟨y₀⟩ := hFne
  let x_base : FilledCover p := q y₀.1.1
  have hx_base_eq : x_base = incl (r₀ y₀.1) := congrFun hcomm y₀.1
  have hfib_sub : Subsingleton (q ⁻¹' {x_base}) := by
    constructor
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    have he₁U : e₁ ∈ E₀ := by
      rw [mem_preimage, he₁, hx_base_eq]; exact mem_range_self _
    have he₂U : e₂ ∈ E₀ := by
      rw [mem_preimage, he₂, hx_base_eq]; exact mem_range_self _
    have hr₁ : r₀ ⟨e₁, he₁U⟩ = r₀ y₀.1 :=
      PunctureFilling.incl_injective (φ := FilledCover.chart p) <| by
        have hc := congrFun hcomm ⟨e₁, he₁U⟩
        simpa only [Function.comp_apply, hx_base_eq] using hc.symm.trans he₁
    have hr₂ : r₀ ⟨e₂, he₂U⟩ = r₀ y₀.1 :=
      PunctureFilling.incl_injective (φ := FilledCover.chart p) <| by
        have hc := congrFun hcomm ⟨e₂, he₂U⟩
        simpa only [Function.comp_apply, hx_base_eq] using hc.symm.trans he₂
    let f₁ : F := ⟨⟨e₁, he₁U⟩, by change p (r₀ ⟨e₁, he₁U⟩) = basePt; rw [hr₁]; exact y₀.2⟩
    let f₂ : F := ⟨⟨e₂, he₂U⟩, by change p (r₀ ⟨e₂, he₂U⟩) = basePt; rw [hr₂]; exact y₀.2⟩
    have hπeq : π f₁ = π f₂ := by
      dsimp only [π, f₁, f₂]
      congr 1
      exact Subtype.ext (hr₁.trans hr₂.symm)
    have hf12 : f₁ = f₂ := hπ_bij.1 hπeq
    exact Subtype.ext (congrArg (fun f : F ↦ f.1.1) hf12)
  have hbij : Function.Bijective q := by
    constructor
    · intro e₁ e₂ hqeq
      let equiv := coveringFiberEquiv hq (.mk (PathConnectedSpace.somePath x_base (q e₁)))
      have : Subsingleton (q ⁻¹' {q e₁}) := equiv.symm.injective.subsingleton
      exact congrArg Subtype.val (Subsingleton.elim (⟨e₁, rfl⟩ : q ⁻¹' {q e₁}) ⟨e₂, hqeq.symm⟩)
    · intro x
      let equiv := coveringFiberEquiv hq (.mk (PathConnectedSpace.somePath x_base x))
      exact ⟨(equiv ⟨y₀.1.1, rfl⟩).1, (equiv ⟨y₀.1.1, rfl⟩).2⟩
  exact ⟨hq.continuous, hq.isOpenMap, hbij⟩

/-! ### Main Theorem -/

/-- Any connected permutation triple `T` of degree `k` with `HasTrivialOrbifoldCoverings T` is
realized by a degree-`k` rational map (finite holomorphic map `OnePoint ℂ → OnePoint ℂ`) branched
only over `{0, 1, ∞}` with exact fiber partitions `fullCycleType T.σ0`, `fullCycleType T.σ1`,
and `fullCycleType T.σinf` over `0`, `1`, and `∞`. -/
theorem exists_rationalMap_of_hasTrivialOrbifoldCoverings
    {k : ℕ} (T : TauCeti.PermutationTriple k)
    (hconn : T.IsConnected) (htriv : HasTrivialOrbifoldCoverings T) :
    ∃ g : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ),
      TauCeti.RiemannSurface.degree g = k ∧
      g.branchValues ⊆ {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} ∧
      fiberPartition g ((0 : ℂ) : OnePoint ℂ) = Equiv.Perm.fullCycleType T.σ0 ∧
      fiberPartition g ((1 : ℂ) : OnePoint ℂ) = Equiv.Perm.fullCycleType T.σ1 ∧
      fiberPartition g (∞ : OnePoint ℂ) = Equiv.Perm.fullCycleType T.σinf := by
  -- Step 1: Realize `T` as the monodromy triple of a connected cover `C` and its filled Belyi pair.
  let cls := ConnectedFiberNumberedCoverClass.tripleEquiv.symm ⟨T, hconn⟩
  obtain ⟨c, hc_cls⟩ := ConnectedFiberNumberedCoverClass.mk_surjective cls
  have hcT : c.cover.isCoveringMap_proj.monodromyTriple c.ν = T := by
    have h1 : (ConnectedFiberNumberedCoverClass.mk c).triple = ⟨T, hconn⟩ := by
      rw [hc_cls]
      exact ConnectedFiberNumberedCoverClass.triple_tripleEquiv_symm ⟨T, hconn⟩
    rw [ConnectedFiberNumberedCoverClass.triple_mk] at h1
    rw [← ConnectedFiberNumberedCover.coe_connectedTriple]
    exact congrArg Subtype.val h1
  let C : ConnectedCover (X := TopCat.of ThricePuncturedSphere) basePt k := ⟨c.cover, ⟨c.ν⟩⟩
  let P : AnalyticBelyiPair.{0} := C.toAnalyticBelyiPair
  -- Step 2: Establish `SecondCountableTopology P.X` via `IsCoveringMap.secondCountableTopology`.
  have hp : IsCoveringMap ⇑c.cover.proj := c.cover.isCoveringMap_proj
  have hfin : Finite (⇑c.cover.proj ⁻¹' {basePt}) := Finite.of_equiv _ c.ν.symm
  have : SecondCountableTopology (c.cover : TopCat) :=
    hp.secondCountableTopology fun z ↦ by
      have := TauCeti.finite_fiber_of_finite_fiber hp hfin z
      infer_instance
  have : SecondCountableTopology P.X := FilledCover.secondCountableTopology hp hfin
  -- Step 3: Show `P.X` is covering-simply-connected using `htriv`.
  have hsc : TopologicalSpace.IsSimplyConnectedSpace P.X :=
    isSimplyConnectedSpace_filledCover c (hcT.symm ▸ htriv)
  -- Step 4: Uniformize `P.X` onto `OnePoint ℂ` and transport `P.β` to a rational map `g`.
  obtain ⟨e⟩ := (Complex.compactSpace_iff_biholomorph_riemannSphere P.X hsc).mp P.instCompactSpace
  let e_inv := biholomorphToFiniteHolomorphicMap e.symm
  let g : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) := P.β.comp e_inv
  -- Relate the monodromy triple of `P` to `T` to compute the three ramification partitions.
  obtain ⟨νP₀⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  let νP : P.restrict ⁻¹' {basePt} ≃ Fin k := νP₀.trans (finCongr C.degree_toAnalyticBelyiPair)
  have hcycle : (P.isCoveringMap_restrict.monodromyTriple νP).cycleData = T.cycleData := by
    rw [← hcT]
    exact PermutationTriple.cycleData_eq_of_equivalent <|
      PermutationTriple.IsoClass.mk_eq_mk_iff.1 <|
        C.isoClass_monodromyTriple_toAnalyticBelyiPair νP c.ν
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · have : IsManifold 𝓘(ℂ) 1 P.X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    rw [TauCeti.RiemannSurface.degree_comp, degree_biholomorphToFiniteHolomorphicMap, mul_one,
      C.degree_toAnalyticBelyiPair]
  · rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_comp,
      branchValues_biholomorphToFiniteHolomorphicMap, Set.image_empty, Set.empty_union]
    exact P.branchValues_subset
  · rw [fiberPartition_comp_biholomorph, fiberPartition_def, P.map_localMultiplicity_fiber_zero νP,
      Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
      ← PermutationTriple.cycleData_σ0, ← PermutationTriple.cycleData_σ0, hcycle]
  · rw [fiberPartition_comp_biholomorph, fiberPartition_def, P.map_localMultiplicity_fiber_one νP,
      Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
      ← PermutationTriple.cycleData_σ1, ← PermutationTriple.cycleData_σ1, hcycle]
  · rw [fiberPartition_comp_biholomorph, fiberPartition_def, P.map_localMultiplicity_fiber_inf νP,
      Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
      ← PermutationTriple.cycleData_σinf, ← PermutationTriple.cycleData_σinf, hcycle]

end Papers.arxiv_2401_06956
