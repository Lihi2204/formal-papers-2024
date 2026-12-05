module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.FundamentalGroupoid

import TauCeti.Topology.MetricSpace.Lebesgue
import TauCeti.Topology.Homotopy.Path
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Analysis.Real.Cardinality

/-!
# The Seifert--Van Kampen Theorem for Fundamental Groupoids of Limit Spaces

Lebesgue's number lemma for convergence systems on convergence spaces, the groupoid Seifert--van
Kampen theorem expressing the fundamental groupoid `Π(X)` of a limit space as the colimit in
`Grpd` over any intersection-closed convergence system `𝒪`, and the van Kampen proof that the
fundamental groupoid `Π(SeqReal)` of the sequential real line is discrete for Chapter 4 of
`arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.exists_lebesgue_number_isConvergenceCover_nonempty`,
  `Preconvergence.IsConvergence.exists_lebesgue_number_isConvergenceCover`,
  `ConvergenceSpace.exists_lebesgue_number_isConvergenceCover_nonempty`,
  `ConvergenceSpace.exists_lebesgue_number_isConvergenceCover`: Lebesgue number lemma for
  continuous maps from compact metric spaces into convergence spaces with convergence covers.
- `Papers.arxiv_2412_11011.ConvergenceSpace.Path.codRestrict`, `Path.subpath`,
  `FundamentalGroupoid.subspaceInclusion`, `FundamentalGroupoid.vanKampenDiagram`,
  `FundamentalGroupoid.vanKampenCocone`, `FundamentalGroupoid.vanKampenIsColimit`: subspace
  path corestriction and affine subpaths, the inclusion-poset groupoid diagram `Π|_𝒪`, the
  canonical cocone to `Π(X)`, and the universal colimit property of `Π(X)`.
- `Papers.arxiv_2412_11011.Topology.SeqReal.countablePointCover`,
  `isConvergenceCover_countablePointCover`, `inter_mem_countablePointCover`,
  `countableSubspaceFundamentalGroupoidIsoDiscrete`, `discreteSeqRealCocone`,
  `isColimitDiscreteSeqRealCocone`, `seqRealFundamentalGroupoidIsoDiscreteOfVanKampen`:
  discreteness of `Π(SeqReal)` proved via the Seifert--van Kampen theorem on the cover by
  countable subsets containing a basepoint `x₀`.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`, Chapter 4, lines
  2078--2208):
  - `TCC-Arxiv.tex:2085-2091`: Lemma (Lebesgue) for convergence systems (where "is contained in
    some `C ∈ 𝒞`" means `H '' A ⊆ C` for `A ⊆ K` and `C ⊆ Z`, with `[Nonempty K]` covering
    `A = ∅` via centeredness).
  - `TCC-Arxiv.tex:2093-2197`: Theorem (Seifert--van Kampen, groupoid version for limit spaces).
  - `TCC-Arxiv.tex:2199-2208`: Example proving discreteness of `Π(SeqReal)` from Seifert--van
    Kampen (noting that `TCC-Arxiv.tex:2205` writes `(N ∪ M) ∪ {x₀}` where `(N ∩ M) ∪ {x₀}` is
    meant in `(N ∪ {x₀}) ∩ (M ∪ {x₀}) = (N ∩ M) ∪ {x₀}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter unitInterval

attribute [local instance] ConvergenceSpace.subspace

/-! ### Lebesgue Number Lemma for Convergence Systems -/

section LebesgueLemma

namespace Preconvergence

/-- Lebesgue number lemma for nonempty subsets: given a continuous map `H : K → Z` from a
compact metric space `K` into `(Z, LZ)` and a convergence cover `𝒞` of `LZ`, there exists
`δ > 0` such that every nonempty `A ⊆ K` with `Metric.diam A < δ` maps into some `C ∈ 𝒞`. -/
theorem exists_lebesgue_number_isConvergenceCover_nonempty
    {K : Type*} [MetricSpace K] [CompactSpace K] {Z : Type*} {LZ : Preconvergence Z} {H : K → Z}
    (hH : IsContinuous (ofTopologicalSpace K) LZ H) {𝒞 : Set (Set Z)}
    (h𝒞 : LZ.isConvergenceCover 𝒞) :
    ∃ δ > 0, ∀ A : Set K, A.Nonempty → Metric.diam A < δ → ∃ C ∈ 𝒞, H '' A ⊆ C := by
  have hnhds : ∀ x ∈ (Set.univ : Set K), ∃ C : ↥𝒞, H ⁻¹' C.1 ∈ 𝓝 x := fun x _ ↦ by
    have hx : (ofTopologicalSpace K).ConvergesFilter (𝓝 x) x :=
      (convergesFilter_ofTopologicalSpace_iff (𝓝 x) x).mpr le_rfl
    obtain ⟨C, hC, hmem⟩ := h𝒞 (H x) (Filter.map H (𝓝 x)) (hH hx)
    exact ⟨⟨C, hC⟩, Filter.mem_map.mp hmem⟩
  obtain ⟨δ, hδ, hball⟩ :=
    TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds isCompact_univ hnhds
  refine ⟨δ, hδ, fun A ⟨x, hxA⟩ hdiam ↦ ?_⟩
  obtain ⟨⟨C, hC⟩, hCball⟩ := hball x (Set.mem_univ x)
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨y, hyA, rfl⟩
  have hbnd : Bornology.IsBounded A := isCompact_univ.isBounded.subset (Set.subset_univ A)
  exact hCball (Metric.mem_ball.mpr ((Metric.dist_le_diam_of_mem hbnd hyA hxA).trans_lt hdiam))

/-- Lebesgue number lemma for convergence spaces: if `K` is a nonempty compact metric space,
`LZ` is a convergence on `Z`, `H : K → Z` is continuous, and `𝒞` is a convergence cover of `LZ`,
then there exists `δ > 0` such that every `A ⊆ K` with `Metric.diam A < δ` maps into some
`C ∈ 𝒞`. -/
theorem IsConvergence.exists_lebesgue_number_isConvergenceCover
    {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {Z : Type*} {LZ : Preconvergence Z} (hLZ : LZ.IsConvergence) {H : K → Z}
    (hH : IsContinuous (ofTopologicalSpace K) LZ H) {𝒞 : Set (Set Z)}
    (h𝒞 : LZ.isConvergenceCover 𝒞) :
    ∃ δ > 0, ∀ A : Set K, Metric.diam A < δ → ∃ C ∈ 𝒞, H '' A ⊆ C := by
  obtain ⟨δ, hδ, hne⟩ := exists_lebesgue_number_isConvergenceCover_nonempty hH h𝒞
  refine ⟨δ, hδ, fun A hdiam ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · obtain ⟨k₀⟩ := ‹Nonempty K›
    obtain ⟨C, hC, _⟩ := h𝒞 (H k₀) (pure (H k₀)) (isCentered_iff_forall_pure.mp hLZ.1 (H k₀))
    exact ⟨C, hC, by simp⟩
  · exact hne A hA hdiam

end Preconvergence

namespace ConvergenceSpace

open _root_.ConvergenceSpace

/-- Lebesgue number lemma for nonempty subsets of a compact metric space mapping continuously
into a `ConvergenceSpace Z` equipped with a convergence cover `𝒞`. -/
theorem exists_lebesgue_number_isConvergenceCover_nonempty
    {K : Type*} [MetricSpace K] [CompactSpace K] {Z : Type*} [ConvergenceSpace Z] {H : K → Z}
    (hH : @_root_.ConvergenceSpace.IsContinuous K Z (ofTopologicalSpace K) _ H)
    {𝒞 : Set (Set Z)} (h𝒞 : isConvergenceCover 𝒞) :
    ∃ δ > 0, ∀ A : Set K, A.Nonempty → Metric.diam A < δ → ∃ C ∈ 𝒞, H '' A ⊆ C := by
  let _ : ConvergenceSpace K := ofTopologicalSpace K
  have hH' : Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace K)
      (Preconvergence.ofConvergenceSpace Z) H := by
    rwa [← Preconvergence.ofConvergenceSpace_ofTopologicalSpace,
      Preconvergence.isContinuous_ofConvergenceSpace_iff]
  exact Preconvergence.exists_lebesgue_number_isConvergenceCover_nonempty hH' h𝒞

/-- Lebesgue number lemma for a nonempty compact metric space `K` mapping continuously into a
`ConvergenceSpace Z` equipped with a convergence cover `𝒞`. -/
theorem exists_lebesgue_number_isConvergenceCover
    {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {Z : Type*} [ConvergenceSpace Z] {H : K → Z}
    (hH : @_root_.ConvergenceSpace.IsContinuous K Z (ofTopologicalSpace K) _ H)
    {𝒞 : Set (Set Z)} (h𝒞 : isConvergenceCover 𝒞) :
    ∃ δ > 0, ∀ A : Set K, Metric.diam A < δ → ∃ C ∈ 𝒞, H '' A ⊆ C := by
  let _ : ConvergenceSpace K := ofTopologicalSpace K
  have hH' : Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace K)
      (Preconvergence.ofConvergenceSpace Z) H := by
    rwa [← Preconvergence.ofConvergenceSpace_ofTopologicalSpace,
      Preconvergence.isContinuous_ofConvergenceSpace_iff]
  have hLZ := (Preconvergence.isLimit_ofConvergenceSpace Z).1
  exact hLZ.exists_lebesgue_number_isConvergenceCover hH' h𝒞

end ConvergenceSpace

end LebesgueLemma

/-! ### Groupoid Seifert--Van Kampen Theorem for Limit Spaces -/

section VanKampen

universe u

namespace ConvergenceSpace

open _root_.ConvergenceSpace _root_.CategoryTheory

namespace Path

/-- Corestriction of a path `P : Path x.1 y.1` whose image lies in `U : Set X` to a path in
`(↥U, ConvergenceSpace.subspace U)`. -/
@[expose] def codRestrict {X : Type u} [ConvergenceSpace X] {U : Set X} {x y : ↥U}
    (P : Path x.1 y.1) (hP : ∀ t : unitInterval, P t ∈ U) :
    @Path ↥U (ConvergenceSpace.subspace U) x y :=
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  { toContinuousMap := ⟨fun t ↦ ⟨P t, hP t⟩,
      (ConvergenceSpace.isContinuous_subspace_iff U (fun t : unitInterval ↦ ⟨P t, hP t⟩)).mpr
        P.isContinuous⟩
    source' := Subtype.ext P.apply_zero
    target' := Subtype.ext P.apply_one }

theorem codRestrict_def {X : Type u} [ConvergenceSpace X] {U : Set X} {x y : ↥U}
    (P : Path x.1 y.1) (hP : ∀ t : unitInterval, P t ∈ U) :
    ⇑(P.codRestrict hP) = fun t ↦ (⟨P t, hP t⟩ : ↥U) := rfl

@[simp, grind =] theorem codRestrict_val_apply {X : Type u} [ConvergenceSpace X] {U : Set X}
    {x y : ↥U} (P : Path x.1 y.1) (hP : ∀ t : unitInterval, P t ∈ U) (t : unitInterval) :
    (P.codRestrict hP t).1 = P t := rfl

/-- Affine subpath of `γ : Path x y` between parameters `a, b : unitInterval`, precomposing `γ`
with `Set.Icc.convexComb a b`. -/
@[expose] noncomputable def subpath {X : Type u} [ConvergenceSpace X] {x y : X}
    (γ : Path x y) (a b : unitInterval) : Path (γ a) (γ b) :=
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  { toContinuousMap := γ.toContinuousMap.comp
      ⟨Set.Icc.convexComb a b,
        (isContinuous_ofTopologicalSpace_iff (Set.Icc.convexComb a b)).mpr
          (Set.Icc.continuous_convexComb a b)⟩
    source' := congrArg γ (Set.Icc.convexComb_zero a b)
    target' := congrArg γ (Set.Icc.convexComb_one a b) }

theorem subpath_def {X : Type u} [ConvergenceSpace X] {x y : X}
    (γ : Path x y) (a b : unitInterval) :
    ⇑(γ.subpath a b) = fun t ↦ γ (Set.Icc.convexComb a b t) := rfl

@[simp, grind =] theorem subpath_apply {X : Type u} [ConvergenceSpace X] {x y : X}
    (γ : Path x y) (a b t : unitInterval) :
    γ.subpath a b t = γ (Set.Icc.convexComb a b t) := rfl

theorem subpath_apply_mem {X : Type u} [ConvergenceSpace X] {x y : X} {γ : Path x y} {U : Set X}
    {lo hi : unitInterval} (hγ : ∀ t ∈ Set.Icc lo hi, γ t ∈ U) {a b : unitInterval}
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (t : unitInterval) :
    γ.subpath a b t ∈ U := by
  refine hγ (Set.Icc.convexComb a b t) ⟨?_, ?_⟩
  · change (lo : ℝ) ≤ (Set.Icc.convexComb a b t : ℝ)
    rw [Set.Icc.coe_convexComb]
    have ha1 : (lo : ℝ) ≤ a := ha.1; have hb1 : (lo : ℝ) ≤ b := hb.1
    nlinarith [t.2.1, t.2.2]
  · change (Set.Icc.convexComb a b t : ℝ) ≤ hi
    rw [Set.Icc.coe_convexComb]
    have ha2 : (a : ℝ) ≤ hi := ha.2; have hb2 : (b : ℝ) ≤ hi := hb.2
    nlinarith [t.2.1, t.2.2]

end Path

namespace FundamentalGroupoid

/-- Continuous subspace inclusion `(↥U, subspace U) → (↥V, subspace V)` induced by `U ⊆ V`. -/
@[expose] def subspaceInclusion {X : Type u} [ConvergenceSpace X] {U V : Set X} (hUV : U ⊆ V) :
    @_root_.ConvergenceSpace.ContinuousMap ↥U ↥V
      (ConvergenceSpace.subspace U) (ConvergenceSpace.subspace V) :=
  ⟨fun x ↦ ⟨x.1, hUV x.2⟩,
    (ConvergenceSpace.isContinuous_subspace_iff V (fun x : ↥U ↦ ⟨x.1, hUV x.2⟩)).mpr
      (ConvergenceSpace.isContinuous_subtype_val U)⟩

theorem subspaceInclusion_def {X : Type u} [ConvergenceSpace X] {U V : Set X} (hUV : U ⊆ V) :
    ⇑(subspaceInclusion hUV) = fun x ↦ ⟨x.1, hUV x.2⟩ := rfl

@[simp, grind =] theorem subspaceInclusion_apply {X : Type u} [ConvergenceSpace X] {U V : Set X}
    (hUV : U ⊆ V) (x : ↥U) : subspaceInclusion hUV x = ⟨x.1, hUV x.2⟩ := rfl

/-- Continuous ambient inclusion `(↥U, subspace U) → X` induced by `Subtype.val`. -/
@[expose] def subtypeInclusion {X : Type u} [ConvergenceSpace X] (U : Set X) :
    @_root_.ConvergenceSpace.ContinuousMap ↥U X (ConvergenceSpace.subspace U) _ :=
  ⟨Subtype.val, ConvergenceSpace.isContinuous_subtype_val U⟩

@[simp, grind =] theorem subtypeInclusion_apply {X : Type u} [ConvergenceSpace X]
    (U : Set X) (x : ↥U) : subtypeInclusion U x = x.1 := rfl

/-- Inclusion diagram `↥𝒪 ⥤ ConvCat.{u}` of a subset family `𝒪` on `X`. -/
@[expose] def coverDiagram (X : Type u) [ConvergenceSpace X] (𝒪 : Set (Set X)) :
    ↥𝒪 ⥤ ConvCat.{u} where
  obj U := @ConvCat.of ↥U.1 (ConvergenceSpace.subspace U.1)
  map f := subspaceInclusion f.le

/-- Canonical cocone on `coverDiagram X 𝒪` in `ConvCat.{u}` with vertex `X`. -/
@[expose] def coverCocone (X : Type u) [ConvergenceSpace X] (𝒪 : Set (Set X)) :
    Limits.Cocone (coverDiagram X 𝒪) where
  pt := ConvCat.of X
  ι := { app := fun U ↦ subtypeInclusion U.1 }

/-- The diagram `Π|_𝒪 : ↥𝒪 ⥤ Grpd.{u, u}` sending `U ∈ 𝒪` to `Π(U)` and inclusions `U ⊆ V` to
induced groupoid functors `Π(U) ⥤ Π(V)`. -/
@[expose] noncomputable def vanKampenDiagram (X : Type u) [ConvergenceSpace X]
    (𝒪 : Set (Set X)) : ↥𝒪 ⥤ Grpd.{u, u} :=
  coverDiagram X 𝒪 ⋙ fundamentalGroupoidFunctor

@[simp, grind =] theorem vanKampenDiagram_obj (X : Type u) [ConvergenceSpace X]
    (𝒪 : Set (Set X)) (U : ↥𝒪) :
    (vanKampenDiagram X 𝒪).obj U =
      @Grpd.of (FundamentalGroupoid ↥U.1)
        (@instGroupoid ↥U.1 (ConvergenceSpace.subspace U.1)) := rfl

@[simp, grind =] theorem vanKampenDiagram_map (X : Type u) [ConvergenceSpace X]
    (𝒪 : Set (Set X)) {U V : ↥𝒪} (f : U ⟶ V) :
    (vanKampenDiagram X 𝒪).map f =
      @map ↥U.1 ↥V.1 (ConvergenceSpace.subspace U.1) (ConvergenceSpace.subspace V.1)
        (subspaceInclusion f.le) := rfl

/-- The canonical cocone on `vanKampenDiagram X 𝒪` with vertex `Π(X)` and legs induced by
`Subtype.val : ↥U → X`. -/
@[expose] noncomputable def vanKampenCocone (X : Type u) [ConvergenceSpace X]
    (𝒪 : Set (Set X)) : Limits.Cocone (vanKampenDiagram X 𝒪) :=
  fundamentalGroupoidFunctor.mapCocone (coverCocone X 𝒪)

@[simp, grind =] theorem vanKampenCocone_pt (X : Type u) [ConvergenceSpace X]
    (𝒪 : Set (Set X)) :
    (vanKampenCocone X 𝒪).pt = Grpd.of (FundamentalGroupoid X) := rfl

@[simp, grind =] theorem vanKampenCocone_ι_app (X : Type u) [ConvergenceSpace X]
    (𝒪 : Set (Set X)) (U : ↥𝒪) :
    (vanKampenCocone X 𝒪).ι.app U =
      (fundamentalGroupoidFunctor.map (subtypeInclusion U.1) :
        (vanKampenDiagram X 𝒪).obj U ⟶ (vanKampenCocone X 𝒪).pt) := rfl

section Gluing

private def homMk {X : Type*} [ConvergenceSpace X] {x y : X} (P : Path x y) :
    (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨y⟩ := Path.Homotopic.Quotient.mk P

@[simp] private lemma homMk_refl {X : Type*} [ConvergenceSpace X] (x : X) :
    homMk (Path.refl x) = 𝟙 (⟨x⟩ : FundamentalGroupoid X) := rfl

private lemma map_homMk {X Y : Type*} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) {x y : X} (P : Path x y) :
    (map f).map (homMk P) = homMk (Path.map f P) := rfl

private lemma homMk_congr {X : Type*} [ConvergenceSpace X] {x y x' y' : X}
    (P : Path x y) (Q : Path x' y') (hx : x = x') (hy : y = y') (h : ∀ t, P t = Q t) :
    homMk P = eqToHom (congrArg FundamentalGroupoid.mk hx) ≫ homMk Q ≫
      eqToHom (congrArg FundamentalGroupoid.mk hy).symm := by
  subst hx hy; obtain rfl : P = Q := DFunLike.ext P Q h; simp

private lemma subsingleton_hom_of_simplyConnected {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (a b : FundamentalGroupoid Y) :
    Subsingleton
      (@Quiver.Hom _ (@instGroupoid Y (ofTopologicalSpace Y)).toCategory.toQuiver a b) :=
  ⟨fun p q ↦ by
    let _ : ConvergenceSpace Y := ofTopologicalSpace Y
    rcases p with ⟨α⟩; rcases q with ⟨β⟩
    exact Path.Homotopic.Quotient.ofTopQuotientEquiv.injective
      (_root_.Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic _ _))⟩

private noncomputable def pt (N k : ℕ) : unitInterval :=
  Set.Icc.addNSMul zero_le_one (1 / N : ℝ) k

private lemma coe_pt {N k : ℕ} (hk : k ≤ N) : (pt N k : ℝ) = k / N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := by omega
    simp [pt]
  rw [pt, Set.Icc.addNSMul, Set.projIcc_of_mem]
  · simp [div_eq_mul_inv]
  · simp only [zero_add, nsmul_eq_mul, Set.mem_Icc]
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hk

private lemma pt_zero (N : ℕ) : pt N 0 = 0 := Subtype.ext (by simp [pt])
private lemma pt_self {N : ℕ} (hN : N ≠ 0) : pt N N = 1 :=
  Subtype.ext (by rw [coe_pt le_rfl]; simp [hN])
private lemma pt_eq_one {N k : ℕ} (hN : N ≠ 0) (hk : N ≤ k) : pt N k = 1 := by
  rw [pt, Set.Icc.addNSMul, Set.projIcc_of_right_le]; · rfl
  rw [zero_add, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hk
private lemma pt_mono (N : ℕ) : Monotone (pt N) := Set.Icc.monotone_addNSMul _ (by positivity)
private lemma pt_mul {M N k : ℕ} (hM : M ≠ 0) (hk : k ≤ N) : pt (M * N) (M * k) = pt N k := by
  apply Subtype.ext; rw [coe_pt hk, coe_pt (Nat.mul_le_mul_left M hk)]
  push_cast; rw [mul_div_mul_left _ _ (by exact_mod_cast hM)]

private lemma mem_Icc_pt {N k : ℕ} : pt N k ∈ Set.Icc (pt N k) (pt N (k + 1)) :=
  Set.left_mem_Icc.2 (pt_mono N k.le_succ)
private lemma mem_Icc_pt_succ {N k : ℕ} : pt N (k + 1) ∈ Set.Icc (pt N k) (pt N (k + 1)) :=
  Set.right_mem_Icc.2 (pt_mono N k.le_succ)
private lemma convexComb_mem_Icc_pt (N k : ℕ) (u : unitInterval) :
    Set.Icc.convexComb (pt N k) (pt N (k + 1)) u ∈ Set.Icc (pt N k) (pt N (k + 1)) :=
  ⟨Set.Icc.le_convexComb (pt_mono N k.le_succ) u, Set.Icc.convexComb_le (pt_mono N k.le_succ) u⟩

private lemma dist_le_on_Icc_pt {N k : ℕ} {s t : unitInterval}
    (hs : s ∈ Set.Icc (pt N k) (pt N (k + 1))) (ht : t ∈ Set.Icc (pt N k) (pt N (k + 1))) :
    dist s t ≤ 1 / N := by
  have h1 := (abs_le.mp (Set.Icc.abs_sub_addNSMul_le zero_le_one
    (by positivity : (0 : ℝ) ≤ 1 / N) k (@mem_Icc_pt_succ N k))).2
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have hs1 : (pt N k : ℝ) ≤ s := hs.1; have hs2 : (s : ℝ) ≤ pt N (k + 1) := hs.2
  have ht1 : (pt N k : ℝ) ≤ t := ht.1; have ht2 : (t : ℝ) ≤ pt N (k + 1) := ht.2
  change (pt N (k + 1) : ℝ) - pt N k ≤ 1 / N at h1
  constructor <;> linarith

private lemma coe_convexComb_pt {N k : ℕ} (hk : k < N) (t : unitInterval) :
    (Set.Icc.convexComb (pt N k) (pt N (k + 1)) t : ℝ) = (k + t) / N := by
  have _ : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hk).ne'
  rw [Set.Icc.coe_convexComb, coe_pt hk.le, coe_pt hk]; push_cast; field_simp; ring

private lemma trans_pt_left {X : Type u} [ConvergenceSpace X] {x y z : X}
    (γ : Path x y) (δ : Path y z) {N k : ℕ} (hk : k ≤ N) :
    (γ.trans δ) (pt (N + N) k) = γ (pt N k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := by omega
    simp [pt_zero]
  have _ : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : (pt N k : ℝ) = 2 * (pt (N + N) k : ℝ) := by
    rw [coe_pt hk, coe_pt (by omega : k ≤ N + N)]; push_cast; field_simp; ring
  rw [Path.trans_of_le_half γ δ (by linarith [(pt N k).2.2])]
  exact congrArg γ (Subtype.ext hv.symm)

private lemma trans_pt_right {X : Type u} [ConvergenceSpace X] {x y z : X}
    (γ : Path x y) (δ : Path y z) {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    (γ.trans δ) (pt (N + N) (N + k)) = δ (pt N k) := by
  rcases le_or_gt k N with hk | hk
  · have _ : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hv : (pt N k : ℝ) = 2 * (pt (N + N) (N + k) : ℝ) - 1 := by
      rw [coe_pt hk, coe_pt (by omega : N + k ≤ N + N)]; push_cast; field_simp; ring
    rw [Path.trans_of_half_le γ δ (by linarith [(pt N k).2.1])]
    exact congrArg δ (Subtype.ext hv.symm)
  · rw [pt_eq_one (by omega) (by omega), pt_eq_one hN hk.le, (γ.trans δ).apply_one, δ.apply_one]

private lemma trans_subpath_left {X : Type u} [ConvergenceSpace X] {x y z : X}
    (γ : Path x y) (δ : Path y z) {N k : ℕ} (hk : k < N) (t : unitInterval) :
    (γ.trans δ).subpath (pt (N + N) k) (pt (N + N) (k + 1)) t =
      γ.subpath (pt N k) (pt N (k + 1)) t := by
  have _ : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hk
  let v := Set.Icc.convexComb (pt N k) (pt N (k + 1)) t
  have hv : (v : ℝ) = 2 * (Set.Icc.convexComb (pt (N + N) k) (pt (N + N) (k + 1)) t : ℝ) := by
    rw [coe_convexComb_pt hk, coe_convexComb_pt (by omega : k < N + N)]
    push_cast; field_simp; ring
  rw [Path.subpath_apply, Path.trans_of_le_half γ δ (by linarith [v.2.2])]
  exact congrArg γ (Subtype.ext hv.symm)

private lemma trans_subpath_right {X : Type u} [ConvergenceSpace X] {x y z : X}
    (γ : Path x y) (δ : Path y z) {N k : ℕ} (hk : k < N) (t : unitInterval) :
    (γ.trans δ).subpath (pt (N + N) (N + k)) (pt (N + N) (N + k + 1)) t =
      δ.subpath (pt N k) (pt N (k + 1)) t := by
  have _ : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hk
  let v := Set.Icc.convexComb (pt N k) (pt N (k + 1)) t
  have hv : (v : ℝ) =
      2 * (Set.Icc.convexComb (pt (N + N) (N + k)) (pt (N + N) (N + k + 1)) t : ℝ) - 1 := by
    rw [coe_convexComb_pt hk, coe_convexComb_pt (by omega : N + k < N + N)]
    push_cast; field_simp; ring
  rw [Path.subpath_apply, Path.trans_of_half_le γ δ (by linarith [v.2.1])]
  exact congrArg δ (Subtype.ext hv.symm)

private noncomputable def colSeg {X : Type u} [ConvergenceSpace X] {x y : X} {p q : Path x y}
    (H : Path.Homotopy p q) (N l k : ℕ) :
    Path (H.evalAt (pt N l) (pt N k)) (H.evalAt (pt N (l + 1)) (pt N k)) :=
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let _ : ConvergenceSpace (unitInterval × unitInterval) :=
    ofTopologicalSpace (unitInterval × unitInterval)
  let seg : unitInterval → unitInterval × unitInterval :=
    fun u ↦ (Set.Icc.convexComb (pt N l) (pt N (l + 1)) u, pt N k)
  { toContinuousMap := (Path.Homotopy.uncurryEquiv H).1.comp
      ⟨seg, (isContinuous_ofTopologicalSpace_iff seg).mpr
        ((Set.Icc.continuous_convexComb _ _).prodMk continuous_const)⟩
    source' := by
      change (Path.Homotopy.uncurryEquiv H).1 (Set.Icc.convexComb _ _ 0, pt N k) = _
      rw [Set.Icc.convexComb_zero]; rfl
    target' := by
      change (Path.Homotopy.uncurryEquiv H).1 (Set.Icc.convexComb _ _ 1, pt N k) = _
      rw [Set.Icc.convexComb_one]; rfl }

@[simp] private lemma colSeg_apply {X : Type u} [ConvergenceSpace X] {x y : X} {p q : Path x y}
    (H : Path.Homotopy p q) (N l k : ℕ) (u : unitInterval) :
    colSeg H N l k u = H (Set.Icc.convexComb (pt N l) (pt N (l + 1)) u) (pt N k) := rfl

private def IsFine {X : Type u} [ConvergenceSpace X] (𝒪 : Set (Set X)) {x y : X}
    (γ : Path x y) (N : ℕ) : Prop :=
  ∀ k, ∃ U : ↥𝒪, ∀ t ∈ Set.Icc (pt N k) (pt N (k + 1)), γ t ∈ U.1

private lemma IsFine.subpath_mem {X : Type u} [ConvergenceSpace X] {𝒪 : Set (Set X)} {x y : X}
    {γ : Path x y} {N : ℕ} (h : IsFine 𝒪 γ N) (k : ℕ) :
    ∃ U : ↥𝒪, ∀ t, γ.subpath (pt N k) (pt N (k + 1)) t ∈ U.1 :=
  (h k).imp fun _ hU ↦ Path.subpath_apply_mem hU mem_Icc_pt mem_Icc_pt_succ

private lemma exists_isFine {X : Type u} [ConvergenceSpace X] {𝒪 : Set (Set X)}
    (hCover : ConvergenceSpace.isConvergenceCover 𝒪) {x y : X} (γ : Path x y) :
    ∃ N₀, ∀ N, N₀ ≤ N → N ≠ 0 ∧ IsFine 𝒪 γ N := by
  obtain ⟨δ, hδ, hleb⟩ :=
    ConvergenceSpace.exists_lebesgue_number_isConvergenceCover γ.isContinuous hCover
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, fun N hN ↦ ⟨by omega, fun k ↦ ?_⟩⟩
  have hdiam : Metric.diam (Set.Icc (pt N k) (pt N (k + 1))) < δ :=
    (Metric.diam_le_of_forall_dist_le (by positivity : (0 : ℝ) ≤ 1 / N)
      fun _ hs _ ht ↦ dist_le_on_Icc_pt hs ht).trans_lt
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)).trans_lt hn)
  obtain ⟨U, hU𝒪, hsub⟩ := hleb (Set.Icc (pt N k) (pt N (k + 1))) hdiam
  exact ⟨⟨U, hU𝒪⟩, fun t ht ↦ hsub ⟨t, ht, rfl⟩⟩

private lemma exists_isFine_homotopy {X : Type u} [ConvergenceSpace X] {𝒪 : Set (Set X)}
    (hCover : ConvergenceSpace.isConvergenceCover 𝒪) {x y : X} {p q : Path x y}
    (H : Path.Homotopy p q) :
    ∃ N, N ≠ 0 ∧ ∀ l k, ∃ U : ↥𝒪, ∀ t ∈ Set.Icc (pt N l) (pt N (l + 1)),
      ∀ s ∈ Set.Icc (pt N k) (pt N (k + 1)), H t s ∈ U.1 := by
  let K := (Path.Homotopy.uncurryEquiv H).1
  have hK : @_root_.ConvergenceSpace.IsContinuous (unitInterval × unitInterval) X
      (ofTopologicalSpace (unitInterval × unitInterval)) _ ⇑K :=
    @_root_.ConvergenceSpace.ContinuousMap.isContinuous _ _
      (ofTopologicalSpace (unitInterval × unitInterval)) _ K
  obtain ⟨δ, hδ, hleb⟩ := ConvergenceSpace.exists_lebesgue_number_isConvergenceCover hK hCover
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N := n + 1
  have hNδ : (1 / (N : ℝ)) < δ := by exact_mod_cast hn
  refine ⟨N, Nat.succ_ne_zero n, fun l k ↦ ?_⟩
  let sq : Set (unitInterval × unitInterval) :=
    Set.Icc (pt N l) (pt N (l + 1)) ×ˢ Set.Icc (pt N k) (pt N (k + 1))
  have hdiam : Metric.diam sq < δ := by
    refine (Metric.diam_le_of_forall_dist_le (by positivity : (0 : ℝ) ≤ 1 / N)
      fun z₁ hz₁ z₂ hz₂ ↦ ?_).trans_lt hNδ
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨dist_le_on_Icc_pt hz₁.1 hz₂.1, dist_le_on_Icc_pt hz₁.2 hz₂.2⟩
  obtain ⟨U, hU𝒪, hsub⟩ := hleb sq hdiam
  exact ⟨⟨U, hU𝒪⟩, fun t ht s hs ↦ hsub ⟨(t, s), ⟨ht, hs⟩, rfl⟩⟩

private lemma exists_mem_cover {X : Type u} [ConvergenceSpace X] {𝒪 : Set (Set X)}
    (hCover : ConvergenceSpace.isConvergenceCover 𝒪) (x : X) : ∃ U : ↥𝒪, x ∈ U.1 := by
  obtain ⟨U, hU, hxU⟩ := hCover x (pure x) (ConvergenceSpace.converges_pure x)
  exact ⟨⟨U, hU⟩, mem_pure.mp hxU⟩

private lemma map_ofSequence_map {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D)
    {q : ℕ → C} (s : ∀ k, q k ⟶ q (k + 1)) (a b : ℕ) (hab : a ≤ b) :
    Φ.map (Functor.OfSequence.map s a b hab) =
      Functor.OfSequence.map (fun k ↦ Φ.map (s k)) a b hab := by
  induction b, hab using Nat.le_induction with
  | base => simp [Functor.OfSequence.map_id]
  | succ b hab ih =>
    rw [Functor.OfSequence.map_comp _ a b (b + 1) hab b.le_succ, Functor.map_comp, ih,
      Functor.OfSequence.map_le_succ, Functor.OfSequence.map_comp _ a b (b + 1) hab b.le_succ,
      Functor.OfSequence.map_le_succ]

private lemma homMk_eq_ofSequence_subpath {X : Type u} [ConvergenceSpace X] {x y : X}
    (γ : Path x y) {N : ℕ} (hN : N ≠ 0) :
    homMk γ =
      eqToHom (congrArg FundamentalGroupoid.mk
        (γ.apply_zero.symm.trans (congrArg γ (pt_zero N).symm))) ≫
        Functor.OfSequence.map (X := fun k ↦ (⟨γ (pt N k)⟩ : FundamentalGroupoid X))
          (fun k ↦ homMk (γ.subpath (pt N k) (pt N (k + 1)))) 0 N N.zero_le ≫
        eqToHom (congrArg FundamentalGroupoid.mk
          ((congrArg γ (pt_self hN)).trans γ.apply_one)) := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let idI : Path (0 : unitInterval) 1 := Path.ofTopPathEquiv.symm _root_.Path.id
  let eI : ∀ k, (⟨pt N k⟩ : FundamentalGroupoid unitInterval) ⟶ ⟨pt N (k + 1)⟩ :=
    fun k ↦ homMk (idI.subpath (pt N k) (pt N (k + 1)))
  have hI : homMk idI =
      eqToHom (congrArg FundamentalGroupoid.mk (pt_zero N)).symm ≫
        Functor.OfSequence.map eI 0 N N.zero_le ≫
        eqToHom (congrArg FundamentalGroupoid.mk (pt_self hN)) :=
    (subsingleton_hom_of_simplyConnected _ _).elim _ _
  have hmap : @homMk X _ (γ 0) (γ 1) (Path.map γ.toContinuousMap idI) =
      eqToHom (congrArg FundamentalGroupoid.mk (congrArg γ (pt_zero N).symm)) ≫
        Functor.OfSequence.map (X := fun k ↦ (⟨γ (pt N k)⟩ : FundamentalGroupoid X))
          (fun k ↦ homMk (γ.subpath (pt N k) (pt N (k + 1)))) 0 N N.zero_le ≫
        eqToHom (congrArg FundamentalGroupoid.mk (congrArg γ (pt_self hN))) := by
    have h := congrArg (map γ.toContinuousMap).map hI
    rwa [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, map_ofSequence_map,
      map_homMk] at h
  rw [homMk_congr γ (Path.map γ.toContinuousMap idI) γ.apply_zero.symm γ.apply_one.symm
    (fun _ ↦ rfl)]
  change eqToHom _ ≫ @homMk X _ (γ 0) (γ 1) (Path.map γ.toContinuousMap idI) ≫ eqToHom _ = _
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

section CategoryGluing

variable {X : Type u} [ConvergenceSpace X] {𝒪 : Set (Set X)} {D : Type*} [Category D]
  (hCover : ConvergenceSpace.isConvergenceCover 𝒪)
  (F : ∀ U : ↥𝒪, FundamentalGroupoid ↥U.1 ⥤ D)
  (hF : ∀ U V : ↥𝒪,
    map (subspaceInclusion (Set.inter_subset_left : U.1 ∩ V.1 ⊆ U.1)) ⋙ F U =
      map (subspaceInclusion (Set.inter_subset_right : U.1 ∩ V.1 ⊆ V.1)) ⋙ F V)

private noncomputable def glueObj (x : X) : D :=
  let h := exists_mem_cover hCover x
  (F h.choose).obj ⟨⟨x, h.choose_spec⟩⟩

include hF

private lemma obj_eq (U : ↥𝒪) {x : X} (hx : x ∈ U.1) :
    (F U).obj ⟨⟨x, hx⟩⟩ = glueObj hCover F x :=
  Functor.congr_obj (hF U (exists_mem_cover hCover x).choose)
    ⟨⟨x, hx, (exists_mem_cover hCover x).choose_spec⟩⟩

private noncomputable def locVal (U : ↥𝒪) {x y : X} (P : Path x y)
    (hP : ∀ t, P t ∈ U.1) : glueObj hCover F x ⟶ glueObj hCover F y :=
  let xU : ↥U.1 := ⟨x, P.apply_zero ▸ hP 0⟩
  let yU : ↥U.1 := ⟨y, P.apply_one ▸ hP 1⟩
  eqToHom (obj_eq hCover F hF U xU.2).symm ≫
    (F U).map (homMk (P.codRestrict (x := xU) (y := yU) hP)) ≫
    eqToHom (obj_eq hCover F hF U yU.2)

private lemma locVal_congr_index (U V : ↥𝒪) {x y : X} (P : Path x y)
    (hU : ∀ t, P t ∈ U.1) (hV : ∀ t, P t ∈ V.1) :
    locVal hCover F hF U P hU = locVal hCover F hF V P hV := by
  let hx : x ∈ U.1 ∩ V.1 := ⟨P.apply_zero ▸ hU 0, P.apply_zero ▸ hV 0⟩
  let hy : y ∈ U.1 ∩ V.1 := ⟨P.apply_one ▸ hU 1, P.apply_one ▸ hV 1⟩
  let PW := P.codRestrict (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) fun t ↦ ⟨hU t, hV t⟩
  let xU : ↥U.1 := ⟨x, P.apply_zero ▸ hU 0⟩; let yU : ↥U.1 := ⟨y, P.apply_one ▸ hU 1⟩
  let xV : ↥V.1 := ⟨x, P.apply_zero ▸ hV 0⟩; let yV : ↥V.1 := ⟨y, P.apply_one ▸ hV 1⟩
  have hh : (F U).map (homMk (P.codRestrict (x := xU) (y := yU) hU)) =
      eqToHom ((obj_eq hCover F hF U xU.2).trans (obj_eq hCover F hF V xV.2).symm) ≫
        (F V).map (homMk (P.codRestrict (x := xV) (y := yV) hV)) ≫
        eqToHom ((obj_eq hCover F hF V yV.2).trans (obj_eq hCover F hF U yU.2).symm) := by
    have hPU : Path.map (subspaceInclusion Set.inter_subset_left) PW =
        P.codRestrict (x := xU) (y := yU) hU := DFunLike.ext _ _ fun _ ↦ rfl
    have hPV : Path.map (subspaceInclusion Set.inter_subset_right) PW =
        P.codRestrict (x := xV) (y := yV) hV := DFunLike.ext _ _ fun _ ↦ rfl
    have h0 := Functor.congr_hom (hF U V) (homMk PW)
    dsimp only [Functor.comp_obj, Functor.comp_map] at h0
    rwa [map_homMk, map_homMk, hPU, hPV] at h0
  dsimp only [locVal]; rw [hh]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma locVal_congr (U : ↥𝒪) {x y x' y' : X} (P : Path x y) (Q : Path x' y')
    (hx : x = x') (hy : y = y') (h : ∀ t, P t = Q t)
    (hP : ∀ t, P t ∈ U.1) (hQ : ∀ t, Q t ∈ U.1) :
    locVal hCover F hF U P hP =
      eqToHom (congrArg (glueObj hCover F) hx) ≫ locVal hCover F hF U Q hQ ≫
        eqToHom (congrArg (glueObj hCover F) hy).symm := by
  subst hx hy; obtain rfl : P = Q := DFunLike.ext P Q h; simp

private lemma locVal_refl (U : ↥𝒪) (x : X) (h : ∀ t, Path.refl x t ∈ U.1) :
    locVal hCover F hF U (Path.refl x) h = 𝟙 (glueObj hCover F x) := by
  let xU : ↥U.1 := ⟨x, (Path.refl x).apply_zero ▸ h 0⟩
  have hr : (Path.refl x).codRestrict (x := xU) (y := xU) h = Path.refl xU :=
    DFunLike.ext _ _ fun _ ↦ rfl
  dsimp only [locVal]; rw [hr, homMk_refl, (F U).map_id]; simp

private lemma locVal_eq_push {Y : Type*} [ConvergenceSpace Y] (U : ↥𝒪)
    (g : _root_.ConvergenceSpace.ContinuousMap Y ↥U.1)
    {y₀ y₁ : Y} (α : Path y₀ y₁) {x₀ x₁ : X} (P : Path x₀ x₁)
    (hP : ∀ t, P t ∈ U.1) (hα : ∀ t, P t = (g (α t)).1) :
    locVal hCover F hF U P hP =
      eqToHom (congrArg (glueObj hCover F)
          (P.apply_zero.symm.trans ((hα 0).trans (congrArg (Subtype.val ∘ ⇑g) α.source')))) ≫
        eqToHom (obj_eq hCover F hF U (g y₀).2).symm ≫
        (F U).map (Path.Homotopic.Quotient.map g (homMk α)) ≫
        eqToHom (obj_eq hCover F hF U (g y₁).2) ≫
        eqToHom (congrArg (glueObj hCover F) (P.apply_one.symm.trans
          ((hα 1).trans (congrArg (Subtype.val ∘ ⇑g) α.target')))).symm := by
  have hx₀ : x₀ = (g y₀).1 :=
    P.apply_zero.symm.trans ((hα 0).trans (congrArg (Subtype.val ∘ ⇑g) α.source'))
  have hx₁ : x₁ = (g y₁).1 :=
    P.apply_one.symm.trans ((hα 1).trans (congrArg (Subtype.val ∘ ⇑g) α.target'))
  subst hx₀ hx₁
  have hcod : P.codRestrict (x := g y₀) (y := g y₁) hP = Path.map g α :=
    DFunLike.ext _ _ fun t ↦ Subtype.ext (hα t)
  change eqToHom _ ≫ (F U).map (homMk (P.codRestrict hP)) ≫ eqToHom _ = _
  rw [hcod, ← map_homMk]; simp

private noncomputable def pathVal {x y : X} (P : Path x y) (h : ∃ U : ↥𝒪, ∀ t, P t ∈ U.1) :
    glueObj hCover F x ⟶ glueObj hCover F y :=
  locVal hCover F hF h.choose P h.choose_spec

private lemma pathVal_eq (U : ↥𝒪) {x y : X} (P : Path x y)
    (h : ∃ U : ↥𝒪, ∀ t, P t ∈ U.1) (hU : ∀ t, P t ∈ U.1) :
    pathVal hCover F hF P h = locVal hCover F hF U P hU :=
  locVal_congr_index hCover F hF _ U P _ hU

private lemma pathVal_eq_eqToHom {x y : X} (P : Path x y)
    (hP : ∃ U : ↥𝒪, ∀ t, P t ∈ U.1) (hconst : ∀ t, P t = x) :
    pathVal hCover F hF P hP =
      eqToHom (congrArg (glueObj hCover F) (P.apply_one ▸ hconst 1).symm) := by
  obtain ⟨U, hU⟩ := hP
  rw [pathVal_eq hCover F hF U P _ hU,
    locVal_congr hCover F hF U P (Path.refl x) rfl (P.apply_one ▸ hconst 1) hconst hU
      (fun _ ↦ P.apply_zero ▸ hU 0), locVal_refl]; simp

private lemma pathVal_congr {x y x' y' : X} (P : Path x y) (Q : Path x' y')
    (hx : x = x') (hy : y = y') (h : ∀ t, P t = Q t)
    (hP : ∃ U : ↥𝒪, ∀ t, P t ∈ U.1) (hQ : ∃ U : ↥𝒪, ∀ t, Q t ∈ U.1) :
    pathVal hCover F hF P hP =
      eqToHom (congrArg (glueObj hCover F) hx) ≫ pathVal hCover F hF Q hQ ≫
        eqToHom (congrArg (glueObj hCover F) hy).symm := by
  subst hx hy; obtain rfl : P = Q := DFunLike.ext P Q h; simp

private lemma pathVal_subpath_trans {x y : X} (γ : Path x y) (U : ↥𝒪) {lo hi : unitInterval}
    (hγ : ∀ t ∈ Set.Icc lo hi, γ t ∈ U.1) {a b d : unitInterval}
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (hd : d ∈ Set.Icc lo hi)
    (hab : ∃ U : ↥𝒪, ∀ t, γ.subpath a b t ∈ U.1) (hbd : ∃ U : ↥𝒪, ∀ t, γ.subpath b d t ∈ U.1)
    (had : ∃ U : ↥𝒪, ∀ t, γ.subpath a d t ∈ U.1) :
    pathVal hCover F hF (γ.subpath a b) hab ≫ pathVal hCover F hF (γ.subpath b d) hbd =
      pathVal hCover F hF (γ.subpath a d) had := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  have hlohi : lo ≤ hi := ha.1.trans ha.2
  obtain ⟨a', rfl⟩ : ∃ a', Set.Icc.convexComb lo hi a' = a :=
    ⟨_, (Set.Icc.eq_convexComb ha.1 ha.2).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', Set.Icc.convexComb lo hi b' = b :=
    ⟨_, (Set.Icc.eq_convexComb hb.1 hb.2).symm⟩
  obtain ⟨d', rfl⟩ : ∃ d', Set.Icc.convexComb lo hi d' = d :=
    ⟨_, (Set.Icc.eq_convexComb hd.1 hd.2).symm⟩
  let g : _root_.ConvergenceSpace.ContinuousMap unitInterval ↥U.1 :=
    ⟨fun z ↦ ⟨γ (Set.Icc.convexComb lo hi z),
        hγ _ ⟨Set.Icc.le_convexComb hlohi z, Set.Icc.convexComb_le hlohi z⟩⟩,
      (ConvergenceSpace.isContinuous_subspace_iff U.1 _).mpr
        (γ.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff _).mpr
          (Set.Icc.continuous_convexComb lo hi)))⟩
  let idI : Path (0 : unitInterval) 1 := Path.ofTopPathEquiv.symm _root_.Path.id
  have hcc : ∀ r s u : unitInterval,
      γ.subpath (Set.Icc.convexComb lo hi r) (Set.Icc.convexComb lo hi s) u =
        (g (idI.subpath r s u)).1 := fun r s u ↦
    congrArg γ (Subtype.ext (by
      change (Set.Icc.convexComb (Set.Icc.convexComb lo hi r)
          (Set.Icc.convexComb lo hi s) u : ℝ) =
        Set.Icc.convexComb lo hi (Set.Icc.convexComb r s u)
      simp only [Set.Icc.coe_convexComb]; ring))
  rw [pathVal_eq hCover F hF U _ hab (Path.subpath_apply_mem hγ ha hb),
    pathVal_eq hCover F hF U _ hbd (Path.subpath_apply_mem hγ hb hd),
    pathVal_eq hCover F hF U _ had (Path.subpath_apply_mem hγ ha hd),
    locVal_eq_push hCover F hF U g (idI.subpath a' b') _ _ (hcc a' b'),
    locVal_eq_push hCover F hF U g (idI.subpath b' d') _ _ (hcc b' d'),
    locVal_eq_push hCover F hF U g (idI.subpath a' d') _ _ (hcc a' d')]
  have hsub : homMk (idI.subpath a' b') ≫ homMk (idI.subpath b' d') =
      homMk (idI.subpath a' d') := (subsingleton_hom_of_simplyConnected _ _).elim _ _
  have hmap : (F U).map (Path.Homotopic.Quotient.map g (homMk (idI.subpath a' b'))) ≫
      (F U).map (Path.Homotopic.Quotient.map g (homMk (idI.subpath b' d'))) =
      (F U).map (Path.Homotopic.Quotient.map g (homMk (idI.subpath a' d'))) := by
    have h0 := congrArg (map g ⋙ F U).map hsub; rwa [Functor.map_comp] at h0
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  rw [← Category.assoc ((F U).map _), hmap]

private noncomputable def segVal {x y : X} (γ : Path x y) {N : ℕ} (h : IsFine 𝒪 γ N) (k : ℕ) :
    glueObj hCover F (γ (pt N k)) ⟶ glueObj hCover F (γ (pt N (k + 1))) :=
  pathVal hCover F hF (γ.subpath (pt N k) (pt N (k + 1))) (h.subpath_mem k)

private lemma map_segVal_eq {x y : X} (γ : Path x y) {N : ℕ} (h : IsFine 𝒪 γ N) (U : ↥𝒪)
    {lo hi : unitInterval} (hγ : ∀ t ∈ Set.Icc lo hi, γ t ∈ U.1) {a b : ℕ} (hab : a ≤ b)
    (hpt : ∀ j, a ≤ j → j ≤ b → pt N j ∈ Set.Icc lo hi) :
    Functor.OfSequence.map (segVal hCover F hF γ h) a b hab =
      pathVal hCover F hF (γ.subpath (pt N a) (pt N b))
        ⟨U, Path.subpath_apply_mem hγ (hpt a le_rfl hab) (hpt b hab le_rfl)⟩ := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Functor.OfSequence.map_id,
      pathVal_eq_eqToHom hCover F hF _ _ (fun _ ↦ by simp [Path.subpath_apply])]; simp
  | succ b hab ih =>
    rw [Functor.OfSequence.map_comp _ a b (b + 1) hab b.le_succ,
      ih (fun j hj hj' ↦ hpt j hj (by omega)), Functor.OfSequence.map_le_succ, segVal,
      pathVal_subpath_trans hCover F hF γ U hγ (hpt a le_rfl (by omega))
        (hpt b hab (by omega)) (hpt (b + 1) (by omega) le_rfl)]

private noncomputable def liftN {x y : X} (γ : Path x y) {N : ℕ}
    (h : IsFine 𝒪 γ N) (hN : N ≠ 0) : glueObj hCover F x ⟶ glueObj hCover F y :=
  eqToHom (by rw [pt_zero, γ.apply_zero]) ≫
    Functor.OfSequence.map (segVal hCover F hF γ h) 0 N N.zero_le ≫
    eqToHom (by rw [pt_self hN, γ.apply_one])

private lemma liftN_eq_locVal {x y : X} (γ : Path x y) {N : ℕ} (h : IsFine 𝒪 γ N) (hN : N ≠ 0)
    (U : ↥𝒪) (hγ : ∀ t, γ t ∈ U.1) :
    liftN hCover F hF γ h hN = locVal hCover F hF U γ hγ := by
  have hmem : ∀ t, γ.subpath (pt N 0) (pt N N) t ∈ U.1 := fun _ ↦ hγ _
  rw [liftN, map_segVal_eq hCover F hF γ h U (lo := 0) (hi := 1) (fun t _ ↦ hγ t) N.zero_le
      (fun _ _ _ ↦ ⟨unitInterval.nonneg', unitInterval.le_one'⟩),
    pathVal_eq hCover F hF U _ _ hmem,
    locVal_congr hCover F hF U _ γ (by rw [pt_zero, γ.apply_zero])
      (by rw [pt_self hN, γ.apply_one])
      (fun _ ↦ by simp [Path.subpath_apply, pt_zero, pt_self hN]) hmem hγ]; simp

private lemma liftN_congr {x y : X} (γ : Path x y) {N N' : ℕ} (hNN' : N = N')
    (h : IsFine 𝒪 γ N) (h' : IsFine 𝒪 γ N') (hN : N ≠ 0) (hN' : N' ≠ 0) :
    liftN hCover F hF γ h hN = liftN hCover F hF γ h' hN' := by subst hNN'; rfl

private lemma liftN_mul {x y : X} (γ : Path x y) {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (h : IsFine 𝒪 γ N) (h' : IsFine 𝒪 γ (M * N)) :
    liftN hCover F hF γ h' (mul_ne_zero hM hN) = liftN hCover F hF γ h hN := by
  have key : ∀ k (hk : k ≤ N),
      Functor.OfSequence.map (segVal hCover F hF γ h') 0 (M * k) (M * k).zero_le =
        eqToHom (by rw [pt_zero, pt_zero]) ≫
          Functor.OfSequence.map (segVal hCover F hF γ h) 0 k k.zero_le ≫
          eqToHom (by rw [pt_mul hM hk]) := by
    intro k hk; induction k with
    | zero => simp [Functor.OfSequence.map_id]
    | succ k ih =>
      obtain ⟨U, hU⟩ := h k
      rw [Functor.OfSequence.map_comp _ 0 (M * k) (M * (k + 1)) (M * k).zero_le
          (Nat.mul_le_mul_left M k.le_succ),
        map_segVal_eq hCover F hF γ h' U hU (Nat.mul_le_mul_left M k.le_succ)
          (fun j hj hj' ↦ ⟨pt_mul hM (k.le_succ.trans hk) ▸ pt_mono _ hj,
            pt_mul hM hk ▸ pt_mono _ hj'⟩),
        ih (by omega), Functor.OfSequence.map_comp _ 0 k (k + 1) k.zero_le k.le_succ,
        Functor.OfSequence.map_le_succ, segVal,
        pathVal_congr hCover F hF _ _ (by rw [pt_mul hM (k.le_succ.trans hk)])
          (by rw [pt_mul hM hk]) (fun _ ↦ by
            rw [Path.subpath_apply, Path.subpath_apply, pt_mul hM (k.le_succ.trans hk),
              pt_mul hM hk]) _ (h.subpath_mem k)]
      simp
  rw [liftN, liftN, key N le_rfl]; simp

private noncomputable def lift {x y : X} (γ : Path x y) :
    glueObj hCover F x ⟶ glueObj hCover F y :=
  liftN hCover F hF γ ((exists_isFine hCover γ).choose_spec _ le_rfl).2
    ((exists_isFine hCover γ).choose_spec _ le_rfl).1

private lemma lift_eq_liftN {x y : X} (γ : Path x y) {N : ℕ} (h : IsFine 𝒪 γ N) (hN : N ≠ 0) :
    lift hCover F hF γ = liftN hCover F hF γ h hN := by
  have hspec := (exists_isFine hCover γ).choose_spec
  have hN₀ := (hspec _ le_rfl).1
  rw [lift,
    ← liftN_mul hCover F hF γ hN hN₀ _
      (hspec _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hN))).2,
    ← liftN_mul hCover F hF γ hN₀ hN h
      (hspec _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hN))).2]
  exact liftN_congr hCover F hF γ (Nat.mul_comm _ _) _ _ _ _

private lemma lift_eq_locVal {x y : X} (γ : Path x y) (U : ↥𝒪) (hγ : ∀ t, γ t ∈ U.1) :
    lift hCover F hF γ = locVal hCover F hF U γ hγ := by
  obtain ⟨N₀, hN₀⟩ := exists_isFine hCover γ
  rw [lift_eq_liftN hCover F hF γ (hN₀ N₀ le_rfl).2 (hN₀ N₀ le_rfl).1, liftN_eq_locVal]

private lemma lift_refl (x : X) : lift hCover F hF (Path.refl x) = 𝟙 _ := by
  obtain ⟨U, hxU⟩ := exists_mem_cover hCover x
  have hm : ∀ t, Path.refl x t ∈ U.1 := fun _ ↦ hxU
  rw [lift_eq_locVal hCover F hF (Path.refl x) U hm, locVal_refl]

private lemma lift_trans {x y z : X} (γ : Path x y) (δ : Path y z) :
    lift hCover F hF (γ.trans δ) = lift hCover F hF γ ≫ lift hCover F hF δ := by
  obtain ⟨N₁, h₁⟩ := exists_isFine hCover γ
  obtain ⟨N₂, h₂⟩ := exists_isFine hCover δ
  obtain ⟨N₃, h₃⟩ := exists_isFine hCover (γ.trans δ)
  set N := N₁ + N₂ + N₃
  obtain ⟨hN, hγ⟩ := h₁ N (by omega)
  obtain ⟨-, hδ⟩ := h₂ N (by omega)
  obtain ⟨hNN, hγδ⟩ := h₃ (N + N) (by omega)
  have first : ∀ k (hk : k ≤ N),
      Functor.OfSequence.map (segVal hCover F hF (γ.trans δ) hγδ) 0 k k.zero_le =
        eqToHom (by rw [pt_zero, pt_zero, (γ.trans δ).apply_zero, γ.apply_zero]) ≫
          Functor.OfSequence.map (segVal hCover F hF γ hγ) 0 k k.zero_le ≫
          eqToHom (by rw [trans_pt_left γ δ hk]) := by
    intro k hk; induction k with
    | zero =>
      simp only [Functor.OfSequence.map_id, eqToHom_trans, eqToHom_refl, Category.id_comp]
    | succ k ih =>
      have hk' : k < N := by omega
      have hseg : segVal hCover F hF (γ.trans δ) hγδ k =
          eqToHom (congrArg (glueObj hCover F) (trans_pt_left γ δ hk'.le)) ≫
            segVal hCover F hF γ hγ k ≫
            eqToHom (congrArg (glueObj hCover F) (trans_pt_left γ δ hk)).symm :=
        pathVal_congr hCover F hF _ _ (trans_pt_left γ δ hk'.le) (trans_pt_left γ δ hk)
          (trans_subpath_left γ δ hk') (hγδ.subpath_mem k) (hγ.subpath_mem k)
      rw [Functor.OfSequence.map_comp _ 0 k (k + 1) k.zero_le k.le_succ,
        Functor.OfSequence.map_comp _ 0 k (k + 1) k.zero_le k.le_succ,
        Functor.OfSequence.map_le_succ, Functor.OfSequence.map_le_succ, ih hk'.le, hseg]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have second : ∀ k (_ : k ≤ N),
      Functor.OfSequence.map (segVal hCover F hF (γ.trans δ) hγδ)
          N (N + k) (N.le_add_right k) =
        eqToHom (by rw [← trans_pt_right γ δ hN 0, Nat.add_zero]) ≫
          Functor.OfSequence.map (segVal hCover F hF δ hδ) 0 k k.zero_le ≫
          eqToHom (by rw [trans_pt_right γ δ hN k]) := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.add_zero, Functor.OfSequence.map_id, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    | succ k ih =>
      have hk' : k < N := by omega
      have step :
          Functor.OfSequence.map (segVal hCover F hF (γ.trans δ) hγδ)
            (N + k) (N + (k + 1)) (by omega) =
          segVal hCover F hF (γ.trans δ) hγδ (N + k) := Functor.OfSequence.map_le_succ _ (N + k)
      have hseg : segVal hCover F hF (γ.trans δ) hγδ (N + k) =
          eqToHom (congrArg (glueObj hCover F) (trans_pt_right γ δ hN k)) ≫
            segVal hCover F hF δ hδ k ≫
            eqToHom (congrArg (glueObj hCover F) (trans_pt_right γ δ hN (k + 1))).symm :=
        pathVal_congr hCover F hF _ _ (trans_pt_right γ δ hN k) (trans_pt_right γ δ hN (k + 1))
          (trans_subpath_right γ δ hk') (hγδ.subpath_mem (N + k)) (hδ.subpath_mem k)
      rw [Functor.OfSequence.map_comp _ N (N + k) (N + (k + 1)) (N.le_add_right k) (by omega),
        Functor.OfSequence.map_comp _ 0 k (k + 1) k.zero_le k.le_succ, step,
        Functor.OfSequence.map_le_succ, ih hk'.le, hseg]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [lift_eq_liftN hCover F hF _ hγδ hNN, lift_eq_liftN hCover F hF _ hγ hN,
    lift_eq_liftN hCover F hF _ hδ hN, liftN, liftN, liftN,
    Functor.OfSequence.map_comp _ 0 N (N + N) N.zero_le (N.le_add_right N),
    first N le_rfl, second N le_rfl]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma pathVal_cell {x y : X} {p q : Path x y} (H : Path.Homotopy p q)
    (N l k : ℕ) (U : ↥𝒪)
    (hU : ∀ t ∈ Set.Icc (pt N l) (pt N (l + 1)),
      ∀ s ∈ Set.Icc (pt N k) (pt N (k + 1)), H t s ∈ U.1)
    (h₁ : ∃ V : ↥𝒪, ∀ t, (H.evalAt (pt N l)).subpath (pt N k) (pt N (k + 1)) t ∈ V.1)
    (h₂ : ∃ V : ↥𝒪, ∀ t, colSeg H N l (k + 1) t ∈ V.1)
    (h₃ : ∃ V : ↥𝒪, ∀ t, colSeg H N l k t ∈ V.1)
    (h₄ : ∃ V : ↥𝒪, ∀ t, (H.evalAt (pt N (l + 1))).subpath (pt N k) (pt N (k + 1)) t ∈ V.1) :
    pathVal hCover F hF _ h₁ ≫ pathVal hCover F hF _ h₂ =
      pathVal hCover F hF _ h₃ ≫ pathVal hCover F hF _ h₄ := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let _ : ConvergenceSpace (unitInterval × unitInterval) :=
    ofTopologicalSpace (unitInterval × unitInterval)
  have m₁ : ∀ t, (H.evalAt (pt N l)).subpath (pt N k) (pt N (k + 1)) t ∈ U.1 :=
    fun t ↦ hU _ mem_Icc_pt _ (convexComb_mem_Icc_pt N k t)
  have m₂ : ∀ t, colSeg H N l (k + 1) t ∈ U.1 :=
    fun t ↦ hU _ (convexComb_mem_Icc_pt N l t) _ mem_Icc_pt_succ
  have m₃ : ∀ t, colSeg H N l k t ∈ U.1 :=
    fun t ↦ hU _ (convexComb_mem_Icc_pt N l t) _ mem_Icc_pt
  have m₄ : ∀ t, (H.evalAt (pt N (l + 1))).subpath (pt N k) (pt N (k + 1)) t ∈ U.1 :=
    fun t ↦ hU _ mem_Icc_pt_succ _ (convexComb_mem_Icc_pt N k t)
  let φ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun z ↦ (Set.Icc.convexComb (pt N l) (pt N (l + 1)) z.1,
      Set.Icc.convexComb (pt N k) (pt N (k + 1)) z.2)
  have hφ : Continuous φ :=
    ((Set.Icc.continuous_convexComb _ _).comp continuous_fst).prodMk
      ((Set.Icc.continuous_convexComb _ _).comp continuous_snd)
  let g : _root_.ConvergenceSpace.ContinuousMap (unitInterval × unitInterval) ↥U.1 :=
    ⟨fun z ↦ ⟨(Path.Homotopy.uncurryEquiv H).1 (φ z),
        hU _ (convexComb_mem_Icc_pt N l z.1) _ (convexComb_mem_Icc_pt N k z.2)⟩,
      (ConvergenceSpace.isContinuous_subspace_iff U.1 _).mpr
        (((Path.Homotopy.uncurryEquiv H).1).isContinuous.comp
          ((isContinuous_ofTopologicalSpace_iff φ).mpr hφ))⟩
  let e₁ : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    Path.ofTopPathEquiv.symm ((_root_.Path.refl 0).prod _root_.Path.id)
  let e₂ : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    Path.ofTopPathEquiv.symm (_root_.Path.id.prod (_root_.Path.refl 1))
  let e₃ : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    Path.ofTopPathEquiv.symm (_root_.Path.id.prod (_root_.Path.refl 0))
  let e₄ : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    Path.ofTopPathEquiv.symm ((_root_.Path.refl 1).prod _root_.Path.id)
  rw [pathVal_eq hCover F hF U _ h₁ m₁, pathVal_eq hCover F hF U _ h₂ m₂,
    pathVal_eq hCover F hF U _ h₃ m₃, pathVal_eq hCover F hF U _ h₄ m₄,
    locVal_eq_push hCover F hF U g e₁ _ m₁
      (fun _ ↦ by simp [g, φ, e₁, Set.Icc.convexComb_zero]; rfl),
    locVal_eq_push hCover F hF U g e₂ _ m₂
      (fun _ ↦ by simp [g, φ, e₂, Set.Icc.convexComb_one]; rfl),
    locVal_eq_push hCover F hF U g e₃ _ m₃
      (fun _ ↦ by simp [g, φ, e₃, Set.Icc.convexComb_zero]; rfl),
    locVal_eq_push hCover F hF U g e₄ _ m₄
      (fun _ ↦ by simp [g, φ, e₄, Set.Icc.convexComb_one]; rfl)]
  have hsq : homMk e₁ ≫ homMk e₂ = homMk e₃ ≫ homMk e₄ :=
    (subsingleton_hom_of_simplyConnected _ _).elim _ _
  have hmap : (F U).map (Path.Homotopic.Quotient.map g (homMk e₁)) ≫
      (F U).map (Path.Homotopic.Quotient.map g (homMk e₂)) =
      (F U).map (Path.Homotopic.Quotient.map g (homMk e₃)) ≫
      (F U).map (Path.Homotopic.Quotient.map g (homMk e₄)) := by
    have h0 := congrArg (map g ⋙ F U).map hsq
    rwa [Functor.map_comp, Functor.map_comp] at h0
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  rw [← Category.assoc ((F U).map _), ← Category.assoc ((F U).map _), hmap]

private lemma lift_eq_of_homotopy {x y : X} {p q : Path x y} (H : Path.Homotopy p q) :
    lift hCover F hF p = lift hCover F hF q := by
  obtain ⟨N, hN, hcell⟩ := exists_isFine_homotopy hCover H
  have hrow : ∀ l, IsFine 𝒪 (H.evalAt (pt N l)) N := fun l k ↦
    (hcell l k).imp fun _ hU s hs ↦ hU _ mem_Icc_pt s hs
  have hcol : ∀ l k, ∃ U : ↥𝒪, ∀ t, colSeg H N l k t ∈ U.1 := fun l k ↦
    (hcell l k).imp fun _ hU t ↦ hU _ (convexComb_mem_Icc_pt N l t) _ mem_Icc_pt
  have hstep : ∀ l,
      liftN hCover F hF _ (hrow l) hN = liftN hCover F hF _ (hrow (l + 1)) hN := fun l ↦ by
    have hsq :
        Functor.OfSequence.map (segVal hCover F hF _ (hrow l)) 0 N N.zero_le ≫
            pathVal hCover F hF (colSeg H N l N) (hcol l N) =
          pathVal hCover F hF (colSeg H N l 0) (hcol l 0) ≫
            Functor.OfSequence.map (segVal hCover F hF _ (hrow (l + 1))) 0 N N.zero_le :=
      (NatTrans.ofSequence
        (F := Functor.ofSequence (segVal hCover F hF _ (hrow l)))
        (G := Functor.ofSequence (segVal hCover F hF _ (hrow (l + 1))))
        (fun k ↦ pathVal hCover F hF (colSeg H N l k) (hcol l k)) fun k ↦ by
          obtain ⟨U, hU⟩ := hcell l k
          rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
          exact pathVal_cell hCover F hF H N l k U hU _ _ _ _).naturality (homOfLE N.zero_le)
    have hc₀ : ∀ u, colSeg H N l 0 u = H.evalAt (pt N l) (pt N 0) := fun _ ↦ by
      rw [colSeg_apply, pt_zero]; exact (H.prop_zero _).trans (H.prop_zero _).symm
    have hc₁ : ∀ u, colSeg H N l N u = H.evalAt (pt N l) (pt N N) := fun _ ↦ by
      rw [colSeg_apply, pt_self hN]; exact (H.prop_one _).trans (H.prop_one _).symm
    rw [pathVal_eq_eqToHom hCover F hF (colSeg H N l 0) _ hc₀,
      pathVal_eq_eqToHom hCover F hF (colSeg H N l N) _ hc₁, comp_eqToHom_iff] at hsq
    rw [liftN, liftN, hsq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hall : ∀ l, liftN hCover F hF _ (hrow 0) hN = liftN hCover F hF _ (hrow l) hN :=
    fun l ↦ by induction l with | zero => rfl | succ l ih => exact ih.trans (hstep l)
  calc lift hCover F hF p
      = lift hCover F hF (H.evalAt (pt N 0)) := by rw [pt_zero, H.evalAt_zero]
    _ = lift hCover F hF (H.evalAt (pt N N)) := by
          rw [lift_eq_liftN hCover F hF _ (hrow 0) hN,
            lift_eq_liftN hCover F hF _ (hrow N) hN, hall N]
    _ = lift hCover F hF q := by rw [pt_self hN, H.evalAt_one]

private noncomputable def glue : FundamentalGroupoid X ⥤ D where
  obj a := glueObj hCover F a.as
  map {a b} := _root_.Quotient.lift (lift hCover F hF (x := a.as) (y := b.as))
    fun _ _ h ↦ lift_eq_of_homotopy hCover F hF h.some
  map_id a := lift_refl hCover F hF a.as
  map_comp p q := by rcases p with ⟨γ⟩; rcases q with ⟨δ⟩; exact lift_trans hCover F hF γ δ

private lemma map_subtypeInclusion_comp_glue (U : ↥𝒪) :
    map (subtypeInclusion U.1) ⋙ glue hCover F hF = F U := by
  refine CategoryTheory.Functor.ext (fun a ↦ (obj_eq hCover F hF U a.as.2).symm) fun a b g ↦ ?_
  rcases g with ⟨γ⟩
  let γ' : Path a.as.1 b.as.1 := Path.map (subtypeInclusion U.1) γ
  have hγ' : ∀ t, γ' t ∈ U.1 := fun t ↦ (γ t).2
  have hcod : γ'.codRestrict (x := a.as) (y := b.as) hγ' = γ := DFunLike.ext _ _ fun _ ↦ rfl
  have hkey : locVal hCover F hF U γ' hγ' =
      eqToHom (obj_eq hCover F hF U a.as.2).symm ≫ (F U).map (homMk γ) ≫
        eqToHom (obj_eq hCover F hF U b.as.2) := by dsimp only [locVal]; rw [hcod]
  exact (lift_eq_locVal hCover F hF γ' U hγ').trans hkey

private lemma eq_glue (M : FundamentalGroupoid X ⥤ D)
    (hM : ∀ U : ↥𝒪, map (subtypeInclusion U.1) ⋙ M = F U) :
    M = glue hCover F hF := by
  let G := glue hCover F hF
  have hobj : ∀ a : FundamentalGroupoid X, M.obj a = G.obj a := fun a ↦ by
    obtain ⟨U, haU⟩ := exists_mem_cover hCover a.as
    exact Functor.congr_obj ((hM U).trans (map_subtypeInclusion_comp_glue hCover F hF U).symm)
      ⟨⟨a.as, haU⟩⟩
  have hloc : ∀ {x y : X} (P : Path x y) (hP : ∃ U : ↥𝒪, ∀ t, P t ∈ U.1),
      M.map (homMk P) = eqToHom (hobj ⟨x⟩) ≫ G.map (homMk P) ≫ eqToHom (hobj ⟨y⟩).symm := by
    intro x y P ⟨U, hU⟩
    let xU : ↥U.1 := ⟨x, P.apply_zero ▸ hU 0⟩
    let yU : ↥U.1 := ⟨y, P.apply_one ▸ hU 1⟩
    let PU := P.codRestrict (x := xU) (y := yU) hU
    have hmapP : Path.map (subtypeInclusion U.1) PU = P := DFunLike.ext _ _ fun _ ↦ rfl
    have hh := Functor.congr_hom
      ((hM U).trans (map_subtypeInclusion_comp_glue hCover F hF U).symm) (homMk PU)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hh
    rwa [map_homMk, hmapP] at hh
  refine CategoryTheory.Functor.ext hobj fun a b g ↦ ?_
  rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases g with ⟨γ⟩
  obtain ⟨N₀, hN₀⟩ := exists_isFine hCover γ
  obtain ⟨hN, hfine⟩ := hN₀ N₀ le_rfl
  let e : ∀ k, (⟨γ (pt N₀ k)⟩ : FundamentalGroupoid X) ⟶ ⟨γ (pt N₀ (k + 1))⟩ :=
    fun k ↦ homMk (γ.subpath (pt N₀ k) (pt N₀ (k + 1)))
  have hseq : ∀ k, M.map (Functor.OfSequence.map e 0 k k.zero_le) =
      eqToHom (hobj _) ≫ G.map (Functor.OfSequence.map e 0 k k.zero_le) ≫
        eqToHom (hobj _).symm := fun k ↦ by
    induction k with
    | zero => simp [Functor.OfSequence.map_id]
    | succ k ih =>
      rw [Functor.OfSequence.map_comp e 0 k (k + 1) k.zero_le k.le_succ,
        Functor.map_comp, Functor.map_comp, ih, Functor.OfSequence.map_le_succ,
        hloc (γ.subpath (pt N₀ k) (pt N₀ (k + 1))) (hfine.subpath_mem k)]
      simp [e]
  change M.map (homMk γ) = eqToHom (hobj ⟨x⟩) ≫ G.map (homMk γ) ≫ eqToHom (hobj ⟨y⟩).symm
  rw [homMk_eq_ofSequence_subpath γ hN, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hseq N₀]
  simp [e]

end CategoryGluing

/-- Groupoid Seifert--van Kampen theorem for limit spaces: if `𝒪` is a convergence cover of a
limit space `X` closed under binary intersections, then `vanKampenCocone X 𝒪` exhibits the
fundamental groupoid `Π(X)` as a colimit in `Grpd.{u, u}` of `vanKampenDiagram X 𝒪`. -/
noncomputable def vanKampenIsColimit {X : Type u} [ConvergenceSpace X] {𝒪 : Set (Set X)}
    (hCover : ConvergenceSpace.isConvergenceCover 𝒪)
    (hInter : ∀ ⦃U V : Set X⦄, U ∈ 𝒪 → V ∈ 𝒪 → U ∩ V ∈ 𝒪) :
    Limits.IsColimit (vanKampenCocone X 𝒪) :=
  let leg (c : Limits.Cocone (vanKampenDiagram X 𝒪)) (U : ↥𝒪) :
      FundamentalGroupoid ↥U.1 ⥤ ↥c.pt := c.ι.app U
  have hcompat : ∀ (c : Limits.Cocone (vanKampenDiagram X 𝒪)) (U V : ↥𝒪),
      map (subspaceInclusion (Set.inter_subset_left : U.1 ∩ V.1 ⊆ U.1)) ⋙ leg c U =
      map (subspaceInclusion (Set.inter_subset_right : U.1 ∩ V.1 ⊆ V.1)) ⋙ leg c V :=
    fun c U V ↦ by
      let W : ↥𝒪 := ⟨U.1 ∩ V.1, hInter U.2 V.2⟩
      exact (c.w (homOfLE (show W ≤ U from Set.inter_subset_left))).trans
        (c.w (homOfLE (show W ≤ V from Set.inter_subset_right))).symm
  { desc := fun c ↦
      (glue hCover (leg c) (hcompat c) : (vanKampenCocone X 𝒪).pt ⟶ c.pt)
    fac := fun c U ↦ map_subtypeInclusion_comp_glue hCover (leg c) (hcompat c) U
    uniq := fun c m hm ↦ eq_glue hCover (leg c) (hcompat c)
      (m : FundamentalGroupoid X ⥤ ↥c.pt) hm }

end Gluing

end FundamentalGroupoid

end ConvergenceSpace

end VanKampen

/-! ### Discreteness of `Π(SeqReal)` via the Seifert--Van Kampen Theorem -/

section SeqRealVanKampen

namespace Topology.SeqReal

open _root_.CategoryTheory

/-- The cover of `SeqReal` by unions `N ∪ {x₀}` where `N ⊆ SeqReal` is countable. -/
@[expose] def countablePointCover (x₀ : SeqReal) : Set (Set SeqReal) :=
  {S | ∃ N : Set SeqReal, N.Countable ∧ S = N ∪ {x₀}}

theorem countablePointCover_def (x₀ : SeqReal) :
    countablePointCover x₀ = {S | ∃ N : Set SeqReal, N.Countable ∧ S = N ∪ {x₀}} := rfl

@[simp, grind =] theorem mem_countablePointCover_iff (x₀ : SeqReal) {S : Set SeqReal} :
    S ∈ countablePointCover x₀ ↔ ∃ N : Set SeqReal, N.Countable ∧ S = N ∪ {x₀} := Iff.rfl

theorem countable_of_mem_countablePointCover {x₀ : SeqReal} {S : Set SeqReal}
    (hS : S ∈ countablePointCover x₀) : S.Countable := by
  obtain ⟨N, hN, rfl⟩ := hS; exact hN.union (Set.countable_singleton x₀)

/-- `countablePointCover x₀` is a convergence cover of `SeqReal`. -/
theorem isConvergenceCover_countablePointCover (x₀ : SeqReal) :
    ConvergenceSpace.isConvergenceCover (countablePointCover x₀) := by
  rw [ConvergenceSpace.isConvergenceCover_iff]; intro x
  rw [ConvergenceSpace.isLocalConvergenceCover_iff]; intro F _ hFx
  obtain ⟨s, _, hFs⟩ := (SeqReal.converges_iff_exists_seq F x).mp hFx
  refine ⟨Set.range s ∪ {x₀}, ⟨Set.range s, Set.countable_range s, rfl⟩, ?_⟩
  exact Filter.mem_of_superset
    (hFs (Filter.mem_seqTailFilter_iff.mpr ⟨0, fun n _ ↦ Set.mem_range_self n⟩))
    Set.subset_union_left

/-- `countablePointCover x₀` is closed under binary intersections via
`(N ∪ {x₀}) ∩ (M ∪ {x₀}) = (N ∩ M) ∪ {x₀}`. -/
theorem inter_mem_countablePointCover (x₀ : SeqReal) ⦃U V : Set SeqReal⦄
    (hU : U ∈ countablePointCover x₀) (hV : V ∈ countablePointCover x₀) :
    U ∩ V ∈ countablePointCover x₀ := by
  obtain ⟨N, hN, rfl⟩ := hU; obtain ⟨M, _, rfl⟩ := hV
  exact ⟨N ∩ M, hN.mono Set.inter_subset_left, (Set.inter_union_distrib_right N M {x₀}).symm⟩

/-- Every path in a countable subspace `(↥U, ConvergenceSpace.subspace U)` of `SeqReal` is
constant, proved directly from connectedness of `unitInterval` and uncountability of
non-degenerate real open intervals. -/
theorem countableSubspace_path_apply_eq_source {U : Set SeqReal} (hU : U.Countable)
    {a b : ↥U} (γ : @ConvergenceSpace.Path ↥U (ConvergenceSpace.subspace U) a b)
    (t : unitInterval) : γ t = a := by
  let _ : ConvergenceSpace unitInterval :=
    _root_.ConvergenceSpace.ofTopologicalSpace unitInterval
  by_contra hne
  let f : unitInterval → ℝ := SeqReal.val ∘ Subtype.val ∘ ⇑γ
  have hf : Continuous f := by
    let _ : ConvergenceSpace ℝ := _root_.ConvergenceSpace.ofTopologicalSpace ℝ
    exact (_root_.ConvergenceSpace.isContinuous_ofTopologicalSpace_iff f).mp
      (SeqReal.isContinuous_val.comp
        ((ConvergenceSpace.isContinuous_subtype_val U).comp γ.isContinuous))
  have hf0 : f 0 ≠ f t := fun heq ↦ hne (Subtype.ext (SeqReal.ext
    ((congrArg (fun z : ↥U ↦ z.1.val) γ.apply_zero).symm.trans heq).symm))
  have hIoo : Set.Ioo (min (f 0) (f t)) (max (f 0) (f t)) ⊆ Set.range f := by
    rcases lt_or_gt_of_ne hf0 with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact Set.Ioo_subset_Icc_self.trans
        ((isPreconnected_range hf).Icc_subset (Set.mem_range_self 0) (Set.mem_range_self t))
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact Set.Ioo_subset_Icc_self.trans
        ((isPreconnected_range hf).Icc_subset (Set.mem_range_self t) (Set.mem_range_self 0))
  have hrange : Set.range f ⊆ SeqReal.val '' U := by
    rintro _ ⟨s, rfl⟩; exact ⟨(γ s).1, (γ s).2, rfl⟩
  exact (min_lt_max.mpr hf0).not_ge
    (Cardinal.Real.Ioo_countable_iff.mp ((hU.image SeqReal.val).mono (hIoo.trans hrange)))

theorem countableSubspace_path_source_eq_target {U : Set SeqReal} (hU : U.Countable)
    {a b : ↥U} (γ : @ConvergenceSpace.Path ↥U (ConvergenceSpace.subspace U) a b) : a = b :=
  (countableSubspace_path_apply_eq_source hU γ 1).symm.trans γ.apply_one

theorem countableSubspace_path_eq_refl {U : Set SeqReal} (hU : U.Countable)
    {a : ↥U} (γ : @ConvergenceSpace.Path ↥U (ConvergenceSpace.subspace U) a a) :
    γ = @ConvergenceSpace.Path.refl ↥U (ConvergenceSpace.subspace U) a :=
  DFunLike.ext _ _ (countableSubspace_path_apply_eq_source hU γ)

theorem countableSubspace_hom_eq_obj {U : Set SeqReal} (hU : U.Countable)
    {a b : ConvergenceSpace.FundamentalGroupoid ↥U} (g : a ⟶ b) : a = b := by
  rcases g with ⟨γ⟩
  exact ConvergenceSpace.FundamentalGroupoid.ext (countableSubspace_path_source_eq_target hU γ)

theorem countableSubspace_hom_subsingleton {U : Set SeqReal} (hU : U.Countable)
    {a b : ConvergenceSpace.FundamentalGroupoid ↥U} (f g : a ⟶ b) : f = g := by
  obtain rfl := countableSubspace_hom_eq_obj hU f
  rcases f with ⟨γ₁⟩; rcases g with ⟨γ₂⟩
  change (⟦γ₁⟧ : ConvergenceSpace.Path.Homotopic.Quotient a.as a.as) = ⟦γ₂⟧
  rw [countableSubspace_path_eq_refl hU γ₁, countableSubspace_path_eq_refl hU γ₂]

/-- For every countable subset `U ⊆ SeqReal`, the subspace fundamental groupoid `Π(U)` is
isomorphic in `Grpd.{0, 0}` to `Discrete ↥U`. -/
noncomputable def countableSubspaceFundamentalGroupoidIsoDiscrete
    {U : Set SeqReal} (hU : U.Countable) :
    @Grpd.of (ConvergenceSpace.FundamentalGroupoid ↥U)
      (@ConvergenceSpace.FundamentalGroupoid.instGroupoid ↥U (ConvergenceSpace.subspace U)) ≅
      Grpd.of (Discrete ↥U) := by
  let F : ConvergenceSpace.FundamentalGroupoid ↥U ⥤ Discrete ↥U :=
    { obj := fun a ↦ ⟨a.as⟩
      map := fun g ↦ Discrete.eqToHom
        (congrArg ConvergenceSpace.FundamentalGroupoid.as (countableSubspace_hom_eq_obj hU g))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let G : Discrete ↥U ⥤ ConvergenceSpace.FundamentalGroupoid ↥U :=
    { obj := fun a ↦ ⟨a.as⟩
      map := fun g ↦ eqToHom (congrArg ConvergenceSpace.FundamentalGroupoid.mk
        (Discrete.eq_of_hom g))
      map_id := fun _ ↦ countableSubspace_hom_subsingleton hU _ _
      map_comp := fun _ _ ↦ countableSubspace_hom_subsingleton hU _ _ }
  have hFG : F ⋙ G = 𝟭 (ConvergenceSpace.FundamentalGroupoid ↥U) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      countableSubspace_hom_subsingleton hU _ _
  have hGF : G ⋙ F = 𝟭 (Discrete ↥U) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  exact { hom := F, inv := G, hom_inv_id := hFG, inv_hom_id := hGF }

/-- Projection functor `Π(U) ⥤ Discrete SeqReal` for `U ∈ countablePointCover x₀`. -/
@[expose] noncomputable def discreteSeqRealLeg {x₀ : SeqReal} (U : ↥(countablePointCover x₀)) :
    ConvergenceSpace.FundamentalGroupoid ↥U.1 ⥤ Discrete SeqReal where
  obj a := ⟨a.as.1⟩
  map g := Discrete.eqToHom (congrArg (fun a ↦ a.as.1)
    (countableSubspace_hom_eq_obj (countable_of_mem_countablePointCover U.2) g))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Cocone on `vanKampenDiagram SeqReal (countablePointCover x₀)` with discrete vertex
`Grpd.of (Discrete SeqReal)`. -/
@[expose] noncomputable def discreteSeqRealCocone (x₀ : SeqReal) :
    Limits.Cocone (ConvergenceSpace.FundamentalGroupoid.vanKampenDiagram
      SeqReal (countablePointCover x₀)) where
  pt := Grpd.of (Discrete SeqReal)
  ι :=
    { app := fun U ↦ discreteSeqRealLeg U
      naturality := fun {U _} _ ↦
        (CategoryTheory.Functor.ext (C := ConvergenceSpace.FundamentalGroupoid ↥U.1)
          (D := Discrete SeqReal) (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _).trans
          (@Category.comp_id Grpd _
            ((ConvergenceSpace.FundamentalGroupoid.vanKampenDiagram SeqReal
              (countablePointCover x₀)).obj U)
            (Grpd.of (Discrete SeqReal)) (discreteSeqRealLeg U)).symm }

@[simp, grind =] theorem discreteSeqRealCocone_pt (x₀ : SeqReal) :
    (discreteSeqRealCocone x₀).pt = Grpd.of (Discrete SeqReal) := rfl

@[simp, grind =] theorem discreteSeqRealCocone_ι_app_obj (x₀ : SeqReal)
    (U : ↥(countablePointCover x₀)) (a : ConvergenceSpace.FundamentalGroupoid ↥U.1) :
    ((discreteSeqRealCocone x₀).ι.app U :
      ConvergenceSpace.FundamentalGroupoid ↥U.1 ⥤ Discrete SeqReal).obj a =
      (⟨a.as.1⟩ : Discrete SeqReal) := rfl

private def pairPointCover (x₀ x : SeqReal) : ↥(countablePointCover x₀) :=
  ⟨{x} ∪ {x₀}, ⟨{x}, Set.countable_singleton x, rfl⟩⟩

private noncomputable def discreteSeqRealDesc {x₀ : SeqReal}
    (c : Limits.Cocone (ConvergenceSpace.FundamentalGroupoid.vanKampenDiagram
      SeqReal (countablePointCover x₀))) :
    Discrete SeqReal ⥤ ↥c.pt :=
  let objVal : SeqReal → ↥c.pt := fun x ↦
    let P := pairPointCover x₀ x
    (c.ι.app P : ConvergenceSpace.FundamentalGroupoid ↥P.1 ⥤ ↥c.pt).obj ⟨⟨x, Or.inl rfl⟩⟩
  { obj := fun a ↦ objVal a.as
    map := fun g ↦ eqToHom (congrArg objVal (Discrete.eq_of_hom g))
    map_id := fun _ ↦ eqToHom_refl _ _
    map_comp := fun {a b d} f g ↦ by
      obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
      obtain rfl : a = d := Discrete.ext (Discrete.eq_of_hom g)
      simp }

/-- Direct proof that `discreteSeqRealCocone x₀` is a colimit cocone of
`vanKampenDiagram SeqReal (countablePointCover x₀)`. -/
noncomputable def isColimitDiscreteSeqRealCocone (x₀ : SeqReal) :
    Limits.IsColimit (discreteSeqRealCocone x₀) where
  desc c := discreteSeqRealDesc c
  fac c U := by
    have hU := countable_of_mem_countablePointCover U.2
    let lhs : ConvergenceSpace.FundamentalGroupoid ↥U.1 ⥤ ↥c.pt :=
      discreteSeqRealLeg U ⋙ discreteSeqRealDesc c
    let rhs : ConvergenceSpace.FundamentalGroupoid ↥U.1 ⥤ ↥c.pt := c.ι.app U
    have hobj : ∀ a : ConvergenceSpace.FundamentalGroupoid ↥U.1, lhs.obj a = rhs.obj a :=
      fun a ↦ by
        let P := pairPointCover x₀ a.as.1
        let W : ↥(countablePointCover x₀) :=
          ⟨U.1 ∩ P.1, inter_mem_countablePointCover x₀ U.2 P.2⟩
        let w : ConvergenceSpace.FundamentalGroupoid ↥W.1 := ⟨⟨a.as.1, a.as.2, Or.inl rfl⟩⟩
        have hP := Functor.congr_obj (c.w (homOfLE (show W ≤ P from Set.inter_subset_right))) w
        have hU' := Functor.congr_obj (c.w (homOfLE (show W ≤ U from Set.inter_subset_left))) w
        exact hP.trans hU'.symm
    change lhs = rhs
    refine CategoryTheory.Functor.ext hobj fun a _ g ↦ ?_
    obtain rfl := countableSubspace_hom_eq_obj hU g
    obtain rfl : g = 𝟙 a := countableSubspace_hom_subsingleton hU g (𝟙 a)
    rw [lhs.map_id, rhs.map_id]; simp
  uniq c m hm := by
    let M : Discrete SeqReal ⥤ ↥c.pt := m
    let D : Discrete SeqReal ⥤ ↥c.pt := discreteSeqRealDesc c
    have hobj : ∀ a : Discrete SeqReal, M.obj a = D.obj a := fun a ↦
      Functor.congr_obj (hm (pairPointCover x₀ a.as)) ⟨⟨a.as, Or.inl rfl⟩⟩
    change M = D
    refine CategoryTheory.Functor.ext hobj fun a b g ↦ ?_
    obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom g)
    obtain rfl : g = 𝟙 a := Subsingleton.elim _ _
    rw [M.map_id, D.map_id]; simp

/-- Discreteness of `Π(SeqReal)` proved via the Seifert--van Kampen theorem on
`countablePointCover x₀`, comparing `vanKampenIsColimit` and
`isColimitDiscreteSeqRealCocone`. -/
noncomputable def seqRealFundamentalGroupoidIsoDiscreteOfVanKampen (x₀ : SeqReal) :
    Grpd.of (ConvergenceSpace.FundamentalGroupoid SeqReal) ≅ Grpd.of (Discrete SeqReal) :=
  (ConvergenceSpace.FundamentalGroupoid.vanKampenIsColimit
    (isConvergenceCover_countablePointCover x₀)
    (inter_mem_countablePointCover x₀)).coconePointUniqueUpToIso
    (isColimitDiscreteSeqRealCocone x₀)

end Topology.SeqReal

end SeqRealVanKampen

end Papers.arxiv_2412_11011
