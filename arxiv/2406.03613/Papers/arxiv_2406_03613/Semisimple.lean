module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan
   Mensah, "Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers",
   arXiv:2406.03613, https://arxiv.org/abs/2406.03613. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Compact.GelfandPair
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import TauCeti.Analysis.Normed.Algebra.Character.Basic
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Classical Gelfand Pairs: Unimodularity and Semisimplicity of `L¹(K \ G / K)`

This module develops the classical `L¹` convolution `⋆`-algebra `GroupL1 μ` of a locally compact
topological group `G` equipped with a regular left Haar measure `μ`, the closed `⋆`-subalgebra
`BiInvariantL1 μ K` of `K`-bi-invariant integrable functions for a compact subgroup `K ≤ G`, and
the unconditional proof (under standard Lean axioms) that for any classical Gelfand pair
`(G, K)`:

1. `G` is automatically unimodular (`IsClassicalGelfandPair.isUnimodularGroup`);
2. the left regular `⋆`-representation of `GroupL1 μ` on `L²(G, μ)` is injective
   (`leftRegularL1_injective`);
3. non-zero algebra characters `BiInvariantL1 μ K →ₙₐ[ℂ] ℂ` separate points
   (`exists_character_apply_ne_zero_of_ne_zero`), equivalently `BiInvariantL1 μ K` is semisimple
   (`nonUnitalJacobson_biInvariantL1_eq_bot`).

No second-countability, `σ`-finiteness, or extra separation assumptions are imposed beyond
`[Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]` and
`[MeasurableSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular]`.

## Main declarations

* `Papers.arxiv_2406_03613.GroupL1`: `Lp ℂ 1 μ` equipped with classical Haar convolution and
  modular involution as a complete nonunital normed `⋆`-algebra.
* `Papers.arxiv_2406_03613.biInvariantSubalgebra`,
  `Papers.arxiv_2406_03613.BiInvariantL1`: closed `⋆`-subalgebra of `K`-bi-invariant elements.
* `Papers.arxiv_2406_03613.biInvariantAverageCc`,
  `Papers.arxiv_2406_03613.biInvariantProjL1`: `K`-bi-invariant averaging projections on
  `C_c(G, ℂ)` and `GroupL1 μ`.
* `Papers.arxiv_2406_03613.IsClassicalGelfandPair`,
  `Papers.arxiv_2406_03613.isClassicalGelfandPair_iff_haarConv_comm`,
  `Papers.arxiv_2406_03613.IsClassicalGelfandPair.isUnimodularGroup`: classical Gelfand pair
  predicate and automatic unimodularity.
* `Papers.arxiv_2406_03613.leftRegularL1`,
  `Papers.arxiv_2406_03613.leftRegularL1_injective`: faithful left regular `⋆`-representation
  on `Lp ℂ 2 μ`.
* `Papers.arxiv_2406_03613.exists_character_apply_ne_zero_of_ne_zero`,
  `Papers.arxiv_2406_03613.nonUnitalJacobson_biInvariantL1_eq_bot`: character separation and
  semisimplicity of `BiInvariantL1 μ K`.

## Source correspondence

* `main.tex` (Sections 2.2 and 3.2): classical `L¹(K \ G / K)`,
  `C_c(K \ G / K)` density and `f ↦ f^♯`, unimodularity of classical Gelfand pairs, and
  semisimplicity of `L¹(K \ G / K)` used in the proof of `\label{injective}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure TauCeti Topology
open scoped CompactlySupported ENNReal InnerProductSpace IsMulCommutative NNReal Pointwise

namespace Papers.arxiv_2406_03613

/-! ### 1. Classical `L¹` convolution `⋆`-algebra -/

section GroupL1Def

/-- The classical `L¹` convolution algebra of a group `G` with measure `μ`, wrapping `Lp ℂ 1 μ`
so that multiplication is group convolution rather than pointwise multiplication. -/
@[ext]
structure GroupL1 {G : Type*} [MeasurableSpace G] (μ : Measure G) where
  /-- Underlying `L¹` class. -/
  toLp : Lp ℂ 1 μ

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

@[simp] lemma GroupL1.toLp_mk (u : Lp ℂ 1 μ) : (GroupL1.mk u).toLp = u := rfl
@[simp] lemma GroupL1.mk_toLp (f : GroupL1 μ) : GroupL1.mk f.toLp = f := rfl

lemma GroupL1.toLp_injective : Function.Injective (GroupL1.toLp : GroupL1 μ → Lp ℂ 1 μ) :=
  fun _ _ h => GroupL1.ext h

/-- Equivalence `GroupL1 μ ≃ Lp ℂ 1 μ`. -/
def GroupL1.toLpEquiv (μ : Measure G) : GroupL1 μ ≃ Lp ℂ 1 μ where
  toFun := GroupL1.toLp; invFun := GroupL1.mk; left_inv _ := rfl; right_inv _ := rfl

instance : AddCommGroup (GroupL1 μ) := (GroupL1.toLpEquiv μ).addCommGroup
instance : Module ℂ (GroupL1 μ) :=
  AddEquiv.module ℂ { toEquiv := GroupL1.toLpEquiv μ, map_add' := fun _ _ => rfl }
instance : Module ℝ (GroupL1 μ) :=
  AddEquiv.module ℝ { toEquiv := GroupL1.toLpEquiv μ, map_add' := fun _ _ => rfl }
instance : SMulCommClass ℝ ℂ (GroupL1 μ) := ⟨fun r c f => GroupL1.ext (smul_comm r c f.toLp)⟩
instance : IsScalarTower ℝ ℂ (GroupL1 μ) := ⟨fun r c f => GroupL1.ext (smul_assoc r c f.toLp)⟩

/-- Underlying `ℂ`-linear map `GroupL1 μ →ₗ[ℂ] Lp ℂ 1 μ`. -/
def GroupL1.toLpLinear (μ : Measure G) : GroupL1 μ →ₗ[ℂ] Lp ℂ 1 μ where
  toFun := GroupL1.toLp; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma GroupL1.toLpLinear_apply (f : GroupL1 μ) : GroupL1.toLpLinear μ f = f.toLp := rfl

instance : NormedAddCommGroup (GroupL1 μ) := @NormedAddCommGroup.ofSeparation (GroupL1 μ)
  (.induced _ _ (GroupL1.toLpLinear μ).toAddMonoidHom) fun _ hf =>
    GroupL1.toLp_injective <| norm_eq_zero.mp hf
instance : NormedSpace ℂ (GroupL1 μ) := .induced ℂ _ _ (GroupL1.toLpLinear μ)
instance : NormedSpace ℝ (GroupL1 μ) := .induced ℝ _ _ ((GroupL1.toLpLinear μ).restrictScalars ℝ)

/-- Isometric linear equivalence `GroupL1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ`. -/
def GroupL1.toLpLI (μ : Measure G) : GroupL1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ where
  toFun := GroupL1.toLp; invFun := GroupL1.mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp] lemma GroupL1.toLpLI_apply (f : GroupL1 μ) : GroupL1.toLpLI μ f = f.toLp := rfl
@[simp] lemma GroupL1.toLpLI_symm_apply (u : Lp ℂ 1 μ) : (GroupL1.toLpLI μ).symm u = ⟨u⟩ := rfl
@[simp] lemma GroupL1.norm_def (f : GroupL1 μ) : ‖f‖ = ‖f.toLp‖ := rfl
@[simp] lemma GroupL1.toLp_zero : (0 : GroupL1 μ).toLp = 0 := rfl
@[simp] lemma GroupL1.toLp_add (f g : GroupL1 μ) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] lemma GroupL1.toLp_sub (f g : GroupL1 μ) : (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] lemma GroupL1.toLp_neg (f : GroupL1 μ) : (-f).toLp = -f.toLp := rfl
@[simp] lemma GroupL1.toLp_smul (c : ℂ) (f : GroupL1 μ) : (c • f).toLp = c • f.toLp := rfl

instance : CompleteSpace (GroupL1 μ) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
      ((GroupL1.toLpLI μ).isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨⟨l⟩, by simpa [Metric.tendsto_atTop, dist_eq_norm] using Metric.tendsto_atTop.mp hl⟩

end GroupL1Def

section GroupL1Algebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

instance : Mul (GroupL1 μ) := ⟨fun f g => ⟨Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp g.toLp⟩⟩
lemma GroupL1.mul_def (f g : GroupL1 μ) :
    f * g = ⟨Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp g.toLp⟩ := rfl
@[simp] lemma GroupL1.toLp_mul (f g : GroupL1 μ) :
    (f * g).toLp = Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp g.toLp := rfl

instance : NonUnitalRing (GroupL1 μ) where
  left_distrib f g h := GroupL1.ext <|
    map_add (Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp) g.toLp h.toLp
  right_distrib f g h := GroupL1.ext <|
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_add₂ f.toLp g.toLp h.toLp
  zero_mul f := GroupL1.ext <|
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_zero₂ f.toLp
  mul_zero f := GroupL1.ext (map_zero (Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp))
  mul_assoc f g h := GroupL1.ext (Lp.convolutionL_assoc f.toLp g.toLp h.toLp)

instance : NonUnitalNormedRing (GroupL1 μ) :=
  let semiRing : NonUnitalSeminormedRing (GroupL1 μ) :=
    { __ := (inferInstance : SeminormedAddCommGroup (GroupL1 μ))
      __ := (inferInstance : NonUnitalRing (GroupL1 μ))
      norm_mul_le f g := Lp.norm_convolutionL_apply_le f.toLp g.toLp }
  { __ := semiRing, __ := (inferInstance : NormedAddCommGroup (GroupL1 μ)) }

instance : IsScalarTower ℂ (GroupL1 μ) (GroupL1 μ) where
  smul_assoc c f g := GroupL1.ext <|
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_smul₂ c f.toLp g.toLp

instance : SMulCommClass ℂ (GroupL1 μ) (GroupL1 μ) where
  smul_comm c f g := GroupL1.ext <|
    (map_smul (Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp) c g.toLp).symm

end GroupL1Algebra

section GroupL1Star

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.Regular]

private lemma star_modularInversion (u : Lp ℂ 1 μ) :
    star (Lp.modularInversion μ 1 ℂ u) = Lp.modularInversion μ 1 ℂ (star u) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (Lp.modularInversion μ 1 ℂ u),
    Lp.coeFn_modularInversion (𝕜 := ℂ) u, Lp.coeFn_modularInversion (𝕜 := ℂ) (star u),
    (quasiMeasurePreserving_inv_of_regular μ).ae (Lp.coeFn_star u)] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, Pi.star_apply, star_smul, star_trivial]

omit [LocallyCompactSpace G] [μ.Regular] in
private lemma star_leftTranslation (g : G) (u : Lp ℂ 1 μ) :
    star (Lp.leftTranslation μ 1 ℂ g u) = Lp.leftTranslation μ 1 ℂ g (star u) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (Lp.leftTranslation μ 1 ℂ g u),
    Lp.coeFn_leftTranslation (𝕜 := ℂ) g u, Lp.coeFn_leftTranslation (𝕜 := ℂ) g (star u),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_star u)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, Pi.star_apply]

private lemma star_convolutionL (u v : Lp ℂ 1 μ) :
    star (Lp.convolutionL μ 1 ENNReal.one_ne_top u v) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (star u) (star v) := by
  let S : Lp ℂ 1 μ →L[ℝ] Lp ℂ 1 μ :=
    (starL ℝ : Lp ℂ 1 μ ≃L[ℝ] Lp ℂ 1 μ).toContinuousLinearMap
  have hS (w : Lp ℂ 1 μ) : S w = star w := rfl
  rw [Lp.convolutionL_apply, Lp.convolutionL_apply, ← hS,
    ← S.integral_comp_comm (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top
      (MeasureTheory.L1.integrable_coeFn u) v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u] with y hy
  rw [hS, hy, Pi.star_apply, star_smul, star_leftTranslation]

instance : StarRing (GroupL1 μ) where
  star f := ⟨star (Lp.modularInversion μ 1 ℂ f.toLp)⟩
  star_involutive f := GroupL1.ext <| by
    change star (Lp.modularInversion μ 1 ℂ (star (Lp.modularInversion μ 1 ℂ f.toLp))) = f.toLp
    rw [star_modularInversion, star_star, Lp.modularInversion_modularInversion]
  star_add f g := GroupL1.ext <| by
    change star (Lp.modularInversion μ 1 ℂ (f.toLp + g.toLp)) =
      star (Lp.modularInversion μ 1 ℂ f.toLp) + star (Lp.modularInversion μ 1 ℂ g.toLp)
    rw [map_add, star_add]
  star_mul f g := GroupL1.ext <| by
    change star (Lp.modularInversion μ 1 ℂ (Lp.convolutionL μ 1 ENNReal.one_ne_top f.toLp g.toLp)) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (star (Lp.modularInversion μ 1 ℂ g.toLp))
        (star (Lp.modularInversion μ 1 ℂ f.toLp))
    rw [Lp.modularInversion_convolutionL, star_convolutionL]

lemma GroupL1.star_def (f : GroupL1 μ) :
    star f = ⟨star (Lp.modularInversion μ 1 ℂ f.toLp)⟩ := rfl
@[simp] lemma GroupL1.toLp_star (f : GroupL1 μ) :
    (star f).toLp = star (Lp.modularInversion μ 1 ℂ f.toLp) := rfl

instance : NormedStarGroup (GroupL1 μ) where
  norm_star_le f := by
    change ‖star (Lp.modularInversion μ 1 ℂ f.toLp)‖ ≤ ‖f.toLp‖
    rw [norm_star, LinearIsometryEquiv.norm_map]

instance : StarModule ℂ (GroupL1 μ) where
  star_smul c f := GroupL1.ext <| by
    simp only [GroupL1.toLp_star, GroupL1.toLp_smul, map_smul, star_smul]

/-- Embed a compactly supported continuous function `φ : C_c(G, ℂ)` into `GroupL1 μ`. -/
def ccToGroupL1 (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    C_c(G, ℂ) →ₗ[ℂ] GroupL1 μ where
  toFun φ := ⟨φ.integrable.toL1 φ⟩
  map_add' φ₁ φ₂ := GroupL1.ext <| by
    simpa only [CompactlySupportedContinuousMap.coe_add, GroupL1.toLp_add] using
      Integrable.toL1_add (φ₁ : G → ℂ) (φ₂ : G → ℂ) φ₁.integrable φ₂.integrable
  map_smul' c φ := GroupL1.ext <| by
    simpa only [CompactlySupportedContinuousMap.coe_smul, RingHom.id_apply, GroupL1.toLp_smul] using
      Integrable.toL1_smul' (φ : G → ℂ) φ.integrable c

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.Regular] in
lemma coeFn_ccToGroupL1 (φ : C_c(G, ℂ)) : (ccToGroupL1 μ φ).toLp =ᵐ[μ] φ := φ.integrable.coeFn_toL1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.Regular] in
lemma ccToGroupL1_injective : Function.Injective (ccToGroupL1 (G := G) μ) := by
  intro φ₁ φ₂ h
  have hae : (φ₁ : G → ℂ) =ᵐ[μ] (φ₂ : G → ℂ) :=
    (coeFn_ccToGroupL1 φ₁).symm.trans ((congrArg GroupL1.toLp h).symm ▸ coeFn_ccToGroupL1 φ₂)
  exact CompactlySupportedContinuousMap.ext <|
    congrFun (Measure.eq_of_ae_eq hae φ₁.continuous φ₂.continuous)

@[simp]
lemma ccToGroupL1_haarConv (φ₁ φ₂ : C_c(G, ℂ)) :
    ccToGroupL1 μ (MeasureTheory.haarConv μ φ₁ φ₂) = ccToGroupL1 μ φ₁ * ccToGroupL1 μ φ₂ := by
  apply GroupL1.ext
  have hae := Lp.convolutionL_toL1_ae_eq (μ := μ) φ₁.continuous φ₁.hasCompactSupport
    φ₂.continuous φ₂.hasCompactSupport
  refine Lp.ext ((coeFn_ccToGroupL1 _).trans ?_)
  filter_upwards [hae] with x hx
  have h1 : (ccToGroupL1 μ φ₁).toLp =
      (φ₁.continuous.integrable_of_hasCompactSupport φ₁.hasCompactSupport).toL1
        φ₁.toContinuousMap := rfl
  have h2 : (ccToGroupL1 μ φ₂).toLp =
      (φ₂.continuous.integrable_of_hasCompactSupport φ₂.hasCompactSupport).toL1
        φ₂.toContinuousMap := rfl
  rw [GroupL1.toLp_mul, h1, h2, hx, MeasureTheory.haarConv_apply]
  rfl

@[simp]
lemma ccToGroupL1_haarStar (φ : C_c(G, ℂ)) :
    ccToGroupL1 μ (MeasureTheory.haarStar φ) = star (ccToGroupL1 μ φ) := by
  apply GroupL1.ext; refine Lp.ext ?_
  filter_upwards [coeFn_ccToGroupL1 (MeasureTheory.haarStar φ),
    Lp.coeFn_star (Lp.modularInversion μ 1 ℂ (ccToGroupL1 μ φ).toLp),
    Lp.coeFn_modularInversion (𝕜 := ℂ) (ccToGroupL1 μ φ).toLp,
    (quasiMeasurePreserving_inv_of_regular μ).ae (coeFn_ccToGroupL1 φ)] with x h₁ h₂ h₃ h₄
  change (ccToGroupL1 μ (MeasureTheory.haarStar φ)).toLp x =
    (star (Lp.modularInversion μ 1 ℂ (ccToGroupL1 μ φ).toLp)) x
  rw [h₁, MeasureTheory.haarStar_apply, h₂, Pi.star_apply, h₃, h₄, ENNReal.toReal_one, inv_one,
    Real.rpow_one, star_smul, Complex.real_smul, smul_eq_mul]
  simp

/-- The image of `C_c(G, ℂ)` is dense in `GroupL1 μ`. -/
theorem denseRange_ccToGroupL1 : DenseRange (ccToGroupL1 (G := G) μ) := by
  have hd : Dense {u : Lp ℂ 1 μ | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[μ] f} :=
    Lp.dense_setOf_continuous_hasCompactSupport ENNReal.one_ne_top
  refine Metric.dense_iff.2 fun f ε hε => ?_
  obtain ⟨u, hu, f₀, hfc, hfs, huf⟩ := Metric.dense_iff.1 hd f.toLp ε hε
  let φ : C_c(G, ℂ) := ⟨⟨f₀, hfc⟩, hfs⟩
  have huφ : u = (ccToGroupL1 μ φ).toLp :=
    Lp.ext (huf.trans (coeFn_ccToGroupL1 (μ := μ) φ).symm)
  exact ⟨ccToGroupL1 μ φ, by simpa [GroupL1.norm_def, dist_eq_norm, huφ] using hu, ⟨φ, rfl⟩⟩

end GroupL1Star

/-! ### 2. `K`-bi-invariant `L¹` subalgebra and averaging projections -/

section BiInvariantSubalgebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The modular character of `G` restricts to `1` on any compact subgroup `K ≤ G`. -/
theorem modularCharacter_eq_one_of_mem_compact (K : Subgroup G) [CompactSpace K] (k : K) :
    Measure.modularCharacter (k : G) = 1 := by
  by_contra hk1
  have hpos : (0 : ℝ) < Measure.modularCharacter (k : G) :=
    NNReal.coe_pos.mpr (TauCeti.modularCharacter_apply (k : G) ▸
      Measure.modularCharacterFun_pos (k : G))
  have hcont : Continuous fun u : K => (Measure.modularCharacter (u : G) : ℝ) :=
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).comp continuous_subtype_val
  obtain ⟨C, hC⟩ := (isCompact_range hcont).isBounded.exists_norm_le
  rcases lt_trichotomy (Measure.modularCharacter (k : G) : ℝ) 1 with hlt | heq | hgt
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hpos).mpr hlt)) (max C 0 + 1)).exists
    have hle := hC (((Measure.modularCharacter (k : G) : ℝ)⁻¹) ^ n)
      ⟨(k⁻¹) ^ n, by simp [map_pow, map_inv]⟩
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) n)] at hle
    linarith [le_max_left C 0]
  · exact hk1 (NNReal.eq heq)
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt)
      (max C 0 + 1)).exists
    have hle := hC ((Measure.modularCharacter (k : G) : ℝ) ^ n) ⟨k ^ n, by simp [map_pow]⟩
    rw [Real.norm_of_nonneg (pow_nonneg hpos.le n)] at hle
    linarith [le_max_left C 0]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma isCompact_subgroup_coe (K : Subgroup G) [CompactSpace K] : IsCompact (K : Set G) :=
  isCompact_iff_compactSpace.mpr inferInstance

private lemma integrable_continuous_compact {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {E : Type*} [NormedAddCommGroup E] (f : K → E) (hf : Continuous f) :
    Integrable f (haarProb K) :=
  TauCeti.integrable_continuousMap K ⟨f, hf⟩

/-- Right `K`-averaging on `C_c(G, ℂ)`. -/
def rightAverageCc (K : Subgroup G) [CompactSpace K] (φ : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := ∫ k₂ : K, φ (x * (k₂ : G)) ∂haarProb K
  continuous_toFun := by
    refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
      fun _ _ _ => trivial
    simp only [uncurry_def]; fun_prop
  hasCompactSupport' := by
    refine (φ.hasCompactSupport.mul (isCompact_subgroup_coe K)).closure_of_subset fun x hx => ?_
    have hne : ∃ k₂ : K, φ (x * (k₂ : G)) ≠ 0 := by by_contra! hall; exact hx (by simp [hall])
    obtain ⟨k₂, hk₂⟩ := hne
    refine Set.mem_mul.mpr ⟨x * (k₂ : G), subset_tsupport _ hk₂, (k₂⁻¹ : K), k₂⁻¹.2, ?_⟩
    simp only [Subgroup.coe_inv]; group

/-- Left `K`-averaging on `C_c(G, ℂ)`. -/
def leftAverageCc (K : Subgroup G) [CompactSpace K] (ψ : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := ∫ k₁ : K, ψ ((k₁ : G) * x) ∂haarProb K
  continuous_toFun := by
    refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
      fun _ _ _ => trivial
    simp only [uncurry_def]; fun_prop
  hasCompactSupport' := by
    refine ((isCompact_subgroup_coe K).mul ψ.hasCompactSupport).closure_of_subset fun x hx => ?_
    have hne : ∃ k₁ : K, ψ ((k₁ : G) * x) ≠ 0 := by by_contra! hall; exact hx (by simp [hall])
    obtain ⟨k₁, hk₁⟩ := hne
    refine Set.mem_mul.mpr ⟨(k₁⁻¹ : K), k₁⁻¹.2, (k₁ : G) * x, subset_tsupport _ hk₁, ?_⟩
    simp only [Subgroup.coe_inv]; group

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma hasCompactSupport_biInvariant_prod {K : Subgroup G} [CompactSpace K]
    {α : Type*} [TopologicalSpace α] [CompactSpace α] (φ : C_c(G, ℂ)) {F : G → α → ℂ}
    (hsub : ∀ x a, F x a ≠ 0 → ∃ k₁ k₂ : K, φ ((k₁ : G) * x * (k₂ : G)) ≠ 0) :
    HasCompactSupport (uncurry F) := by
  have hK := isCompact_subgroup_coe K
  refine IsCompact.of_isClosed_subset
    (((hK.mul φ.hasCompactSupport).mul hK).closure.prod isCompact_univ) isClosed_closure ?_
  refine closure_minimal ?_ (isClosed_closure.prod isClosed_univ)
  rintro ⟨x, a⟩ hne
  obtain ⟨k₁, k₂, hk⟩ := hsub x a hne
  refine ⟨subset_closure (Set.mem_mul.mpr ⟨((k₁⁻¹ : K) : G) * ((k₁ : G) * x * (k₂ : G)),
    Set.mem_mul.mpr ⟨(k₁⁻¹ : K), k₁⁻¹.2, (k₁ : G) * x * (k₂ : G), subset_tsupport _ hk, rfl⟩,
    (k₂⁻¹ : K), k₂⁻¹.2, ?_⟩), Set.mem_univ _⟩
  change ((k₁⁻¹ : K) : G) * ((k₁ : G) * x * (k₂ : G)) * ((k₂⁻¹ : K) : G) = x
  simp only [Subgroup.coe_inv]; group

/-- The `K`-bi-invariant averaging projection `f ↦ f^♯` on `C_c(G, ℂ)` defined by
`f^♯(x) = ∫ k₁ : K, ∫ k₂ : K, f (k₁ * x * k₂) ∂haarProb K ∂haarProb K`. -/
def biInvariantAverageCc (K : Subgroup G) [CompactSpace K] : C_c(G, ℂ) →ₗ[ℂ] C_c(G, ℂ) where
  toFun φ := leftAverageCc K (rightAverageCc K φ)
  map_add' φ₁ φ₂ := CompactlySupportedContinuousMap.ext fun x => by
    change (∫ k₁ : K, ∫ k₂ : K, (φ₁ + φ₂) ((k₁ : G) * x * (k₂ : G)) ∂haarProb K ∂haarProb K) =
      (∫ k₁ : K, (rightAverageCc K φ₁) ((k₁ : G) * x) ∂haarProb K) +
      (∫ k₁ : K, (rightAverageCc K φ₂) ((k₁ : G) * x) ∂haarProb K)
    have hpt (k₁ : K) : (∫ k₂ : K, (φ₁ + φ₂) ((k₁ : G) * x * (k₂ : G)) ∂haarProb K) =
        (rightAverageCc K φ₁) ((k₁ : G) * x) + (rightAverageCc K φ₂) ((k₁ : G) * x) :=
      integral_add (integrable_continuous_compact _ (by fun_prop))
        (integrable_continuous_compact _ (by fun_prop))
    simp_rw [hpt]
    exact integral_add
      (integrable_continuous_compact _ ((rightAverageCc K φ₁).continuous.comp (by fun_prop)))
      (integrable_continuous_compact _ ((rightAverageCc K φ₂).continuous.comp (by fun_prop)))
  map_smul' c φ := CompactlySupportedContinuousMap.ext fun x => by
    change (∫ k₁ : K, (∫ k₂ : K, c * φ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K) ∂haarProb K) =
      c * ∫ k₁ : K, (∫ k₂ : K, φ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K) ∂haarProb K
    simp_rw [integral_const_mul]

@[simp, grind =]
theorem biInvariantAverageCc_apply (K : Subgroup G) [CompactSpace K] (φ : C_c(G, ℂ)) (x : G) :
    biInvariantAverageCc K φ x =
      ∫ k₁ : K, ∫ k₂ : K, φ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K ∂haarProb K :=
  rfl

theorem isBiInvariant_biInvariantAverageCc (K : Subgroup G) [CompactSpace K] (φ : C_c(G, ℂ)) :
    TauCeti.IsBiInvariant K (biInvariantAverageCc K φ) := by
  rw [TauCeti.isBiInvariant_iff]
  intro x u₁ u₂; rw [biInvariantAverageCc_apply, biInvariantAverageCc_apply]
  have hinner (k₁ : K) : (∫ k₂ : K, φ ((k₁ : G) * ((u₁ : G) * x * (u₂ : G)) * (k₂ : G))
      ∂haarProb K) = ∫ k₂ : K, φ (((k₁ * u₁ : K) : G) * x * (k₂ : G)) ∂haarProb K := by
    simpa [mul_assoc] using integral_mul_left_eq_self
      (fun k₂ : K => φ (((k₁ * u₁ : K) : G) * x * (k₂ : G))) u₂
  simp_rw [hinner]
  exact integral_mul_right_eq_self
    (fun z : K => ∫ k₂ : K, φ ((z : G) * x * (k₂ : G)) ∂haarProb K) u₁

theorem IsBiInvariant.biInvariantAverageCc_eq {K : Subgroup G} [CompactSpace K] {φ : C_c(G, ℂ)}
    (hφ : TauCeti.IsBiInvariant K φ) : biInvariantAverageCc K φ = φ := by
  ext x; rw [biInvariantAverageCc_apply]; simp [hφ.apply x]

theorem integral_biInvariantAverageCc {μ : Measure G} [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] (φ : C_c(G, ℂ)) :
    ∫ x, biInvariantAverageCc K φ x ∂μ = ∫ x, φ x ∂μ := by
  let H : G → K → ℂ := fun x k₁ => ∫ k₂ : K, φ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K
  have hHc : Continuous (uncurry H) := TauCeti.continuous_integral_of_compact_support
    (haarProb K) isCompact_univ (by simp only [uncurry_def]; fun_prop) fun _ _ _ => trivial
  have hHs : HasCompactSupport (uncurry H) :=
    hasCompactSupport_biInvariant_prod φ fun x k₁ hne => by
      by_contra! hall
      exact hne (by have h0 (k₂ : K) : φ ((k₁ : G) * x * (k₂ : G)) = 0 := hall k₁ k₂; simp [H, h0])
  rw [show ∫ x, biInvariantAverageCc K φ x ∂μ = ∫ k₁ : K, ∫ x, H x k₁ ∂μ ∂haarProb K from
    integral_integral_swap_of_hasCompactSupport hHc hHs]
  have hinner (k₁ : K) : ∫ x, H x k₁ ∂μ = ∫ x, φ x ∂μ := by
    let F : G → K → ℂ := fun x k₂ => φ ((k₁ : G) * x * (k₂ : G))
    have hFc : Continuous (uncurry F) := by simp only [F, uncurry_def]; fun_prop
    have hFs : HasCompactSupport (uncurry F) :=
      hasCompactSupport_biInvariant_prod φ fun x k₂ hne => ⟨k₁, k₂, hne⟩
    rw [show (∫ x, H x k₁ ∂μ) = ∫ k₂ : K, ∫ x, F x k₂ ∂μ ∂haarProb K from
      integral_integral_swap_of_hasCompactSupport hFc hFs]
    have hfix (k₂ : K) : ∫ x, F x k₂ ∂μ = ∫ x, φ x ∂μ := by
      have hsub : (fun x : G => F x k₂) = fun x : G => φ ((k₁ : G) * (x * (k₂ : G))) :=
        funext fun x => by simp [F, mul_assoc]
      have hr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ)
        (f := fun x : G => φ ((k₁ : G) * x)) (by fun_prop)
        (φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (k₁ : G))) (k₂ : G)
      rw [hsub, hr, modularCharacter_eq_one_of_mem_compact K k₂, NNReal.coe_one, one_smul]
      exact integral_mul_left_eq_self φ (k₁ : G)
    simp [hfix]
  simp [hinner]

section BiInvariantL1Def

private lemma coeFn_rightTranslation_compact {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) [CompactSpace K] (k : K) (u : Lp ℂ 1 μ) :
    Lp.rightTranslation μ 1 ℂ (k : G) u =ᵐ[μ] fun x => u (x * (k : G)) := by
  filter_upwards [Lp.coeFn_rightTranslation (μ := μ) (𝕜 := ℂ) (k : G) u] with x hx
  have hmk : Measure.modularCharacter (k : G)⁻¹ = 1 := by
    rw [map_inv, modularCharacter_eq_one_of_mem_compact K k, inv_one]
  simpa [hmk] using hx

/-- The closed `⋆`-subalgebra of `K`-bi-invariant elements in `GroupL1 μ`. -/
def biInvariantSubalgebra (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) : NonUnitalStarSubalgebra ℂ (GroupL1 μ) where
  carrier := {f : GroupL1 μ | ∀ k₁ k₂ : K,
    Lp.leftTranslation μ 1 ℂ (k₁ : G) (Lp.rightTranslation μ 1 ℂ (k₂ : G) f.toLp) = f.toLp}
  mul_mem' {f g} hf hg k₁ k₂ := by
    have hL : Lp.leftTranslation μ 1 ℂ (k₁ : G) f.toLp = f.toLp := by simpa using hf k₁ 1
    have hR : Lp.rightTranslation μ 1 ℂ (k₂ : G) g.toLp = g.toLp := by simpa using hg 1 k₂
    simp only [GroupL1.toLp_mul, Lp.rightTranslation_convolutionL, Lp.leftTranslation_convolutionL,
      hL, hR]
  add_mem' {f g} hf hg k₁ k₂ := by simp only [GroupL1.toLp_add, map_add, hf k₁ k₂, hg k₁ k₂]
  zero_mem' k₁ k₂ := by simp only [GroupL1.toLp_zero, map_zero]
  smul_mem' c {f} hf k₁ k₂ := by simp only [GroupL1.toLp_smul, map_smul, hf k₁ k₂]
  star_mem' {f} hf k₁ k₂ := by
    have hL : Lp.leftTranslation μ 1 ℂ (k₂ : G) f.toLp = f.toLp := by simpa using hf k₂ 1
    have hR : Lp.rightTranslation μ 1 ℂ (k₁ : G) f.toLp = f.toLp := by simpa using hf 1 k₁
    have hstarR (g : G) (w : Lp ℂ 1 μ) :
        star (Lp.rightTranslation μ 1 ℂ g w) = Lp.rightTranslation μ 1 ℂ g (star w) := by
      rw [Lp.rightTranslation_apply, Lp.rightTranslation_apply,
        star_modularInversion, star_leftTranslation, star_modularInversion]
    have h1 : Lp.rightTranslation μ 1 ℂ (k₂ : G) (star (Lp.modularInversion μ 1 ℂ f.toLp)) =
        star (Lp.modularInversion μ 1 ℂ f.toLp) := by
      rw [← hstarR, Lp.rightTranslation_apply, Lp.modularInversion_modularInversion, hL]
    have h2 : Lp.leftTranslation μ 1 ℂ (k₁ : G) (Lp.modularInversion μ 1 ℂ f.toLp) =
        Lp.modularInversion μ 1 ℂ f.toLp := by
      have hm := congrArg (Lp.modularInversion μ 1 ℂ)
        (Lp.rightTranslation_apply (μ := μ) (p := 1) (𝕜 := ℂ) (k₁ : G) f.toLp)
      rw [hR, Lp.modularInversion_modularInversion] at hm
      exact hm.symm
    change Lp.leftTranslation μ 1 ℂ (k₁ : G)
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) (star (Lp.modularInversion μ 1 ℂ f.toLp))) =
      star (Lp.modularInversion μ 1 ℂ f.toLp)
    rw [h1, ← star_leftTranslation, h2]

/-- The classical `L¹(K \ G / K)` Banach convolution `⋆`-algebra. -/
@[ext]
structure BiInvariantL1 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) where
  /-- Underlying `GroupL1 μ` element. -/
  toGroupL1 : GroupL1 μ
  /-- `K`-bi-invariance membership witness. -/
  mem_subalgebra : toGroupL1 ∈ biInvariantSubalgebra μ K

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

namespace BiInvariantL1

section Instances

variable {K : Subgroup G}

lemma toGroupL1_injective : Function.Injective (BiInvariantL1.toGroupL1 (μ := μ) (K := K)) :=
  fun _ _ h => BiInvariantL1.ext h

instance : Zero (BiInvariantL1 μ K) := ⟨⟨0, zero_mem _⟩⟩
instance : Add (BiInvariantL1 μ K) := ⟨fun f g => ⟨f.1 + g.1, add_mem f.2 g.2⟩⟩
instance : Neg (BiInvariantL1 μ K) := ⟨fun f => ⟨-f.1, neg_mem f.2⟩⟩
instance : Sub (BiInvariantL1 μ K) := ⟨fun f g => ⟨f.1 - g.1, sub_mem f.2 g.2⟩⟩
instance : SMul ℕ (BiInvariantL1 μ K) := ⟨fun n f => ⟨n • f.1, nsmul_mem f.2 n⟩⟩
instance : SMul ℤ (BiInvariantL1 μ K) := ⟨fun n f => ⟨n • f.1, zsmul_mem f.2 n⟩⟩
instance : SMul ℂ (BiInvariantL1 μ K) := ⟨fun c f => ⟨c • f.1, SMulMemClass.smul_mem c f.2⟩⟩
instance : Mul (BiInvariantL1 μ K) := ⟨fun f g => ⟨f.1 * g.1, mul_mem f.2 g.2⟩⟩
instance : Star (BiInvariantL1 μ K) := ⟨fun f => ⟨star f.1, star_mem f.2⟩⟩

@[simp] lemma toGroupL1_zero : (0 : BiInvariantL1 μ K).toGroupL1 = 0 := rfl
@[simp] lemma toGroupL1_add (f g : BiInvariantL1 μ K) : (f + g).toGroupL1 = f.1 + g.1 := rfl
@[simp] lemma toGroupL1_neg (f : BiInvariantL1 μ K) : (-f).toGroupL1 = -f.1 := rfl
@[simp] lemma toGroupL1_sub (f g : BiInvariantL1 μ K) : (f - g).toGroupL1 = f.1 - g.1 := rfl
@[simp] lemma toGroupL1_smul (c : ℂ) (f : BiInvariantL1 μ K) : (c • f).toGroupL1 = c • f.1 := rfl
@[simp] lemma toGroupL1_mul (f g : BiInvariantL1 μ K) : (f * g).toGroupL1 = f.1 * g.1 := rfl
@[simp] lemma toGroupL1_star (f : BiInvariantL1 μ K) : (star f).toGroupL1 = star f.1 := rfl

instance : NonUnitalRing (BiInvariantL1 μ K) :=
  toGroupL1_injective.nonUnitalRing _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (BiInvariantL1 μ K) := toGroupL1_injective.module ℂ
  { toFun := BiInvariantL1.toGroupL1, map_zero' := rfl, map_add' _ _ := rfl } fun _ _ => rfl

/-- Underlying `ℂ`-linear inclusion `BiInvariantL1 μ K →ₗ[ℂ] GroupL1 μ`. -/
def toGroupL1Linear : BiInvariantL1 μ K →ₗ[ℂ] GroupL1 μ where
  toFun := BiInvariantL1.toGroupL1; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance : NormedAddCommGroup (BiInvariantL1 μ K) := @NormedAddCommGroup.ofSeparation
  (BiInvariantL1 μ K) (.induced _ _ (toGroupL1Linear (μ := μ) (K := K)).toAddMonoidHom)
  fun _ hf => toGroupL1_injective <| norm_eq_zero.mp hf

instance : NormedSpace ℂ (BiInvariantL1 μ K) := .induced ℂ _ _ toGroupL1Linear
@[simp] lemma norm_def (f : BiInvariantL1 μ K) : ‖f‖ = ‖f.toGroupL1‖ := rfl

instance : NonUnitalNormedRing (BiInvariantL1 μ K) :=
  { (inferInstance : NormedAddCommGroup (BiInvariantL1 μ K)),
    (inferInstance : NonUnitalRing (BiInvariantL1 μ K)) with
    norm_mul_le f g := norm_mul_le f.1 g.1 }

instance : IsScalarTower ℂ (BiInvariantL1 μ K) (BiInvariantL1 μ K) :=
  ⟨fun c f g => BiInvariantL1.ext (smul_assoc c f.1 g.1)⟩
instance : SMulCommClass ℂ (BiInvariantL1 μ K) (BiInvariantL1 μ K) :=
  ⟨fun c f g => BiInvariantL1.ext (smul_comm c f.1 g.1)⟩
instance : StarRing (BiInvariantL1 μ K) where
  star_involutive f := BiInvariantL1.ext (star_involutive f.1)
  star_add f g := BiInvariantL1.ext (star_add f.1 g.1)
  star_mul f g := BiInvariantL1.ext (star_mul f.1 g.1)
instance : NormedStarGroup (BiInvariantL1 μ K) := ⟨fun f => (norm_star f.1).le⟩
instance : StarModule ℂ (BiInvariantL1 μ K) := ⟨fun c f => BiInvariantL1.ext (star_smul c f.1)⟩
end Instances
end BiInvariantL1

theorem mem_biInvariantSubalgebra_iff (K : Subgroup G) (f : GroupL1 μ) :
    f ∈ biInvariantSubalgebra μ K ↔ ∀ k₁ k₂ : K,
      Lp.leftTranslation μ 1 ℂ (k₁ : G) (Lp.rightTranslation μ 1 ℂ (k₂ : G) f.toLp) = f.toLp :=
  Iff.rfl

theorem mem_biInvariantSubalgebra_iff_left_right (K : Subgroup G) (f : GroupL1 μ) :
    f ∈ biInvariantSubalgebra μ K ↔
      (∀ k : K, Lp.leftTranslation μ 1 ℂ (k : G) f.toLp = f.toLp) ∧
      (∀ k : K, Lp.rightTranslation μ 1 ℂ (k : G) f.toLp = f.toLp) := by
  refine ⟨fun hf => ⟨fun k => by simpa using hf k 1, fun k => by simpa using hf 1 k⟩,
    fun ⟨hL, hR⟩ k₁ k₂ => by rw [hR k₂, hL k₁]⟩

theorem isClosed_biInvariantSubalgebra (K : Subgroup G) :
    IsClosed (biInvariantSubalgebra μ K : Set (GroupL1 μ)) := by
  have heq : (biInvariantSubalgebra μ K : Set (GroupL1 μ)) =
      ⋂ (k₁ : K) (k₂ : K), {f : GroupL1 μ |
        Lp.leftTranslation μ 1 ℂ (k₁ : G) (Lp.rightTranslation μ 1 ℂ (k₂ : G) f.toLp) =
          f.toLp} := by
    ext f; simp [mem_biInvariantSubalgebra_iff]
  rw [heq]
  refine isClosed_iInter fun k₁ => isClosed_iInter fun k₂ => isClosed_eq ?_ ?_
  · exact (Lp.leftTranslation μ 1 ℂ (k₁ : G)).continuous.comp
      ((Lp.rightTranslation μ 1 ℂ (k₂ : G)).continuous.comp (GroupL1.toLpLI μ).continuous)
  · exact (GroupL1.toLpLI μ).continuous

instance (K : Subgroup G) : CompleteSpace (BiInvariantL1 μ K) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hcu : CauchySeq fun n => (u n).toGroupL1 :=
      (Isometry.of_dist_eq (f := BiInvariantL1.toGroupL1)
        fun _ _ => rfl).uniformContinuous.comp_cauchySeq hu
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcu
    have hlmem : l ∈ biInvariantSubalgebra μ K :=
      (isClosed_biInvariantSubalgebra K).mem_of_tendsto hl (.of_forall fun n => (u n).2)
    exact ⟨⟨l, hlmem⟩, by
      simpa [Metric.tendsto_atTop, dist_eq_norm] using Metric.tendsto_atTop.mp hl⟩

theorem ccToGroupL1_mem_biInvariantSubalgebra_iff (K : Subgroup G) [CompactSpace K]
    (φ : C_c(G, ℂ)) :
    ccToGroupL1 μ φ ∈ biInvariantSubalgebra μ K ↔ TauCeti.IsBiInvariant K φ := by
  have hae (k₁ k₂ : K) :
      Lp.leftTranslation μ 1 ℂ (k₁ : G)
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) (ccToGroupL1 μ φ).toLp) =ᵐ[μ]
      fun x => φ ((k₁⁻¹ : G) * x * (k₂ : G)) := by
    have h1 := Lp.coeFn_leftTranslation (μ := μ) (𝕜 := ℂ) (k₁ : G)
      (Lp.rightTranslation μ 1 ℂ (k₂ : G) (ccToGroupL1 μ φ).toLp)
    have h2 := (measurePreserving_mul_left μ (k₁⁻¹ : G)).quasiMeasurePreserving.ae
      (coeFn_rightTranslation_compact (μ := μ) K k₂ (ccToGroupL1 μ φ).toLp)
    have h3 := ((quasiMeasurePreserving_mul_right_of_regular μ (k₂ : G)).comp
      (measurePreserving_mul_left μ (k₁⁻¹ : G)).quasiMeasurePreserving).ae
      (coeFn_ccToGroupL1 (μ := μ) φ)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simpa [Function.comp_apply, mul_assoc] using hx1.trans (hx2.trans hx3)
  constructor
  · intro h
    rw [TauCeti.isBiInvariant_iff]
    intro x k₁ k₂
    have heq := (hae k₁⁻¹ k₂).symm.trans
      ((congrArg (fun u : Lp ℂ 1 μ => (u : G → ℂ)) (h k₁⁻¹ k₂)).eventuallyEq.trans
        (coeFn_ccToGroupL1 (μ := μ) φ))
    have hc : Continuous fun z : G => φ (((k₁⁻¹ : K) : G)⁻¹ * z * (k₂ : G)) := by fun_prop
    have hfun := Measure.eq_of_ae_eq heq hc φ.continuous
    simpa [Subgroup.coe_inv] using congrFun hfun x
  · intro h k₁ k₂
    refine Lp.ext ((hae k₁ k₂).trans ?_)
    filter_upwards [coeFn_ccToGroupL1 (μ := μ) φ] with x hx
    rw [hx]
    simpa [mul_assoc] using h.apply x k₁⁻¹ k₂

/-- Left `K`-averaging operator on `Lp ℂ 1 μ`. -/
def leftKAvgLp (K : Subgroup G) [CompactSpace K] : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun u := ∫ k : K, Lp.leftTranslation μ 1 ℂ (k : G) u ∂haarProb K
      map_add' u₁ u₂ := by
        have hc (w : Lp ℂ 1 μ) : Continuous fun k : K => Lp.leftTranslation μ 1 ℂ (k : G) w :=
          (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top w).comp continuous_subtype_val
        simp_rw [map_add]
        exact integral_add (integrable_continuous_compact _ (hc u₁))
          (integrable_continuous_compact _ (hc u₂))
      map_smul' c u := by simp_rw [map_smul, integral_smul]; rfl }
    1 fun u => by
      rw [one_mul]
      simpa using norm_integral_le_of_norm_le
        (integrable_continuous_compact (fun _ : K => ‖u‖) continuous_const)
        (.of_forall fun k => (LinearIsometryEquiv.norm_map _ u).le)

/-- Right `K`-averaging operator on `Lp ℂ 1 μ`. -/
def rightKAvgLp (K : Subgroup G) [CompactSpace K] : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun u := ∫ k : K, Lp.rightTranslation μ 1 ℂ (k : G) u ∂haarProb K
      map_add' u₁ u₂ := by
        have hc (w : Lp ℂ 1 μ) : Continuous fun k : K => Lp.rightTranslation μ 1 ℂ (k : G) w :=
          (Lp.continuous_rightTranslation_apply ENNReal.one_ne_top w).comp continuous_subtype_val
        simp_rw [map_add]
        exact integral_add (integrable_continuous_compact _ (hc u₁))
          (integrable_continuous_compact _ (hc u₂))
      map_smul' c u := by simp_rw [map_smul, integral_smul]; rfl }
    1 fun u => by
      rw [one_mul]
      simpa using norm_integral_le_of_norm_le
        (integrable_continuous_compact (fun _ : K => ‖u‖) continuous_const)
        (.of_forall fun k => (LinearIsometryEquiv.norm_map _ u).le)

private lemma leftKAvgLp_apply (K : Subgroup G) [CompactSpace K] (u : Lp ℂ 1 μ) :
    leftKAvgLp K u = ∫ k : K, Lp.leftTranslation μ 1 ℂ (k : G) u ∂haarProb K := rfl

private lemma rightKAvgLp_apply (K : Subgroup G) [CompactSpace K] (u : Lp ℂ 1 μ) :
    rightKAvgLp K u = ∫ k : K, Lp.rightTranslation μ 1 ℂ (k : G) u ∂haarProb K := rfl

private lemma leftTranslation_leftKAvgLp (K : Subgroup G) [CompactSpace K] (u₁ : K)
    (v : Lp ℂ 1 μ) : Lp.leftTranslation μ 1 ℂ (u₁ : G) (leftKAvgLp K v) = leftKAvgLp K v := by
  have hc : Continuous fun k : K => Lp.leftTranslation μ 1 ℂ (k : G) v :=
    (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top v).comp continuous_subtype_val
  let L := (Lp.leftTranslation μ 1 ℂ (E := ℂ) (u₁ : G)).toLinearIsometry.toContinuousLinearMap
  have hL : L (leftKAvgLp K v) = ∫ k : K, L (Lp.leftTranslation μ 1 ℂ (k : G) v) ∂haarProb K :=
    (L.integral_comp_comm (integrable_continuous_compact _ hc)).symm
  change L (leftKAvgLp K v) = leftKAvgLp K v
  rw [hL, leftKAvgLp_apply, show (fun k : K => L (Lp.leftTranslation μ 1 ℂ (k : G) v)) =
    fun k : K => Lp.leftTranslation μ 1 ℂ (((u₁ * k : K) : G)) v from funext fun k => by
      change Lp.leftTranslation μ 1 ℂ (u₁ : G) (Lp.leftTranslation μ 1 ℂ (k : G) v) = _
      rw [Subgroup.coe_mul, map_mul]; rfl]
  exact integral_mul_left_eq_self (fun k : K => Lp.leftTranslation μ 1 ℂ (k : G) v) u₁

private lemma rightTranslation_leftKAvgLp (K : Subgroup G) [CompactSpace K] (u₂ : K)
    (v : Lp ℂ 1 μ) : Lp.rightTranslation μ 1 ℂ (u₂ : G) (leftKAvgLp K v) =
      leftKAvgLp K (Lp.rightTranslation μ 1 ℂ (u₂ : G) v) := by
  have hc : Continuous fun k : K => Lp.leftTranslation μ 1 ℂ (k : G) v :=
    (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top v).comp continuous_subtype_val
  let R := (Lp.rightTranslation μ 1 ℂ (E := ℂ) (u₂ : G)).toLinearIsometry.toContinuousLinearMap
  have hR : R (leftKAvgLp K v) = ∫ k : K, R (Lp.leftTranslation μ 1 ℂ (k : G) v) ∂haarProb K :=
    (R.integral_comp_comm (integrable_continuous_compact _ hc)).symm
  change R (leftKAvgLp K v) = _; rw [hR, leftKAvgLp_apply]
  exact integral_congr_ae (.of_forall fun k => (Lp.leftTranslation_rightTranslation _ _ v).symm)

private lemma rightTranslation_rightKAvgLp (K : Subgroup G) [CompactSpace K] (u₂ : K)
    (v : Lp ℂ 1 μ) : Lp.rightTranslation μ 1 ℂ (u₂ : G) (rightKAvgLp K v) = rightKAvgLp K v := by
  have hc : Continuous fun k : K => Lp.rightTranslation μ 1 ℂ (k : G) v :=
    (Lp.continuous_rightTranslation_apply ENNReal.one_ne_top v).comp continuous_subtype_val
  let R := (Lp.rightTranslation μ 1 ℂ (E := ℂ) (u₂ : G)).toLinearIsometry.toContinuousLinearMap
  have hR : R (rightKAvgLp K v) = ∫ k : K, R (Lp.rightTranslation μ 1 ℂ (k : G) v) ∂haarProb K :=
    (R.integral_comp_comm (integrable_continuous_compact _ hc)).symm
  change R (rightKAvgLp K v) = rightKAvgLp K v
  rw [hR, rightKAvgLp_apply, show (fun k : K => R (Lp.rightTranslation μ 1 ℂ (k : G) v)) =
    fun k : K => Lp.rightTranslation μ 1 ℂ (((u₂ * k : K) : G)) v from funext fun k => by
      change Lp.rightTranslation μ 1 ℂ (u₂ : G) (Lp.rightTranslation μ 1 ℂ (k : G) v) = _
      rw [Subgroup.coe_mul, map_mul]; rfl]
  exact integral_mul_left_eq_self (fun k : K => Lp.rightTranslation μ 1 ℂ (k : G) v) u₂

/-- Contractive `ℂ`-linear projection `GroupL1 μ →L[ℂ] GroupL1 μ` onto
`biInvariantSubalgebra μ K`. -/
def biInvariantProjL1 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) [CompactSpace K] : GroupL1 μ →L[ℂ] GroupL1 μ :=
  (GroupL1.toLpLI μ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (((leftKAvgLp K).comp (rightKAvgLp K)).comp
      (GroupL1.toLpLI μ).toLinearIsometry.toContinuousLinearMap)

theorem norm_biInvariantProjL1_le_one (K : Subgroup G) [CompactSpace K] :
    ‖biInvariantProjL1 μ K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  change ‖leftKAvgLp (μ := μ) K (rightKAvgLp (μ := μ) K f.toLp)‖ ≤ ‖f.toLp‖
  have h1 : ‖leftKAvgLp (μ := μ) K (rightKAvgLp (μ := μ) K f.toLp)‖ ≤
      1 * ‖rightKAvgLp (μ := μ) K f.toLp‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _ zero_le_one _) _
  have h2 : ‖rightKAvgLp (μ := μ) K f.toLp‖ ≤ 1 * ‖f.toLp‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _ zero_le_one _) _
  linarith

theorem biInvariantProjL1_mem (K : Subgroup G) [CompactSpace K] (f : GroupL1 μ) :
    biInvariantProjL1 μ K f ∈ biInvariantSubalgebra μ K := by
  intro k₁ k₂
  change Lp.leftTranslation μ 1 ℂ (k₁ : G)
      (Lp.rightTranslation μ 1 ℂ (k₂ : G) (leftKAvgLp K (rightKAvgLp K f.toLp))) =
    leftKAvgLp K (rightKAvgLp K f.toLp)
  rw [rightTranslation_leftKAvgLp, rightTranslation_rightKAvgLp, leftTranslation_leftKAvgLp]

theorem biInvariantProjL1_eq_self (K : Subgroup G) [CompactSpace K] {f : GroupL1 μ}
    (hf : f ∈ biInvariantSubalgebra μ K) : biInvariantProjL1 μ K f = f := by
  obtain ⟨hL, hR⟩ := (mem_biInvariantSubalgebra_iff_left_right K f).mp hf
  apply GroupL1.ext
  have hproj : (biInvariantProjL1 μ K f).toLp = leftKAvgLp K (rightKAvgLp K f.toLp) := rfl
  rw [hproj]
  have hr : rightKAvgLp K f.toLp = f.toLp := by rw [rightKAvgLp_apply]; simp [hR]
  rw [hr, leftKAvgLp_apply]; simp [hL]

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure]
  [μ.Regular] in
private lemma integrable_ofReal_mul_coeFn (u : C_c(G, ℝ)) (v : Lp ℂ 1 μ) :
    Integrable (fun x => (u x : ℂ) * v x) μ := by
  obtain ⟨M, hM⟩ := u.continuous.bounded_above_of_compact_support u.hasCompactSupport
  exact (MeasureTheory.L1.integrable_coeFn v).bdd_mul
    (Complex.continuous_ofReal.comp u.continuous).aestronglyMeasurable
    (.of_forall fun x => by simpa using hM x)

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure]
  [μ.Regular] in
private noncomputable def l1TestCLM (u : C_c(G, ℝ)) : Lp ℂ 1 μ →L[ℂ] ℂ :=
  let M : ℝ := ‖u.toBoundedContinuousFunction‖
  LinearMap.mkContinuous
    { toFun v := ∫ x, (u x : ℂ) * v x ∂μ
      map_add' v₁ v₂ := by
        have hae : (fun x => (u x : ℂ) * (v₁ + v₂) x) =ᵐ[μ]
            fun x => (u x : ℂ) * v₁ x + (u x : ℂ) * v₂ x := by
          filter_upwards [Lp.coeFn_add v₁ v₂] with x hx; rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (integrable_ofReal_mul_coeFn u v₁)
          (integrable_ofReal_mul_coeFn u v₂)]
      map_smul' c v := by
        have hae : (fun x => (u x : ℂ) * (c • v) x) =ᵐ[μ] fun x => c • ((u x : ℂ) * v x) := by
          filter_upwards [Lp.coeFn_smul c v] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
    M fun v => by
      have hi2 : Integrable (fun x => M * ‖v x‖) μ :=
        (MeasureTheory.L1.integrable_coeFn v).norm.const_mul M
      calc ‖∫ x, (u x : ℂ) * v x ∂μ‖
          ≤ ∫ x, ‖(u x : ℂ) * v x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, M * ‖v x‖ ∂μ := by
            refine integral_mono (integrable_ofReal_mul_coeFn u v).norm hi2 fun x => ?_
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (u.toBoundedContinuousFunction.norm_coe_le_norm x)
              (norm_nonneg _)
        _ = M * ‖v‖ := by rw [integral_const_mul, ← MeasureTheory.L1.norm_eq_integral_norm]

omit [μ.IsHaarMeasure] in
private lemma l1TestCLM_eq_zero_imp (w₁ w₂ : Lp ℂ 1 μ)
    (h : ∀ u : C_c(G, ℝ), l1TestCLM u w₁ = l1TestCLM u w₂) : w₁ = w₂ := by
  rw [← sub_eq_zero]
  refine Lp.ext <| (MeasureTheory.L1.integrable_coeFn
      (w₁ - w₂)).ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
    (fun u huc hus => ?_) |>.trans (Lp.coeFn_zero ℂ 1 μ).symm
  let uCc : C_c(G, ℝ) := ⟨⟨u, huc⟩, hus⟩
  have hsub := congrArg (· - l1TestCLM uCc w₂) (h uCc)
  rw [sub_self, ← map_sub] at hsub
  have hae : (fun x => (u x : ℂ) * (w₁ - w₂) x) =ᵐ[μ] fun x => u x • (w₁ - w₂) x :=
    .of_forall fun x => by dsimp only; rw [Complex.real_smul]
  rw [← integral_congr_ae hae]; exact hsub

private lemma rightKAvgLp_ccToGroupL1 (K : Subgroup G) [CompactSpace K] (φ : C_c(G, ℂ)) :
    rightKAvgLp K (ccToGroupL1 μ φ).toLp = (ccToGroupL1 μ (rightAverageCc K φ)).toLp := by
  refine l1TestCLM_eq_zero_imp _ _ fun u => ?_
  have hc : Continuous fun k : K => Lp.rightTranslation μ 1 ℂ (k : G) (ccToGroupL1 μ φ).toLp :=
    (Lp.continuous_rightTranslation_apply ENNReal.one_ne_top _).comp continuous_subtype_val
  have hcomm : l1TestCLM u (rightKAvgLp K (ccToGroupL1 μ φ).toLp) =
      ∫ k : K, l1TestCLM u (Lp.rightTranslation μ 1 ℂ (k : G) (ccToGroupL1 μ φ).toLp) ∂haarProb K :=
    ((l1TestCLM (μ := μ) u).integral_comp_comm (integrable_continuous_compact _ hc)).symm
  have hL (k : K) : l1TestCLM u (Lp.rightTranslation μ 1 ℂ (k : G) (ccToGroupL1 μ φ).toLp) =
      ∫ x, (u x : ℂ) * φ (x * (k : G)) ∂μ := integral_congr_ae <| by
    filter_upwards [coeFn_rightTranslation_compact K k (ccToGroupL1 μ φ).toLp,
      (quasiMeasurePreserving_mul_right_of_regular μ (k : G)).ae (coeFn_ccToGroupL1 φ)]
      with x hx1 hx2; rw [hx1, hx2]
  rw [hcomm]; simp_rw [hL]
  have hFs : HasCompactSupport (uncurry fun (k : K) (x : G) => (u x : ℂ) * φ (x * (k : G))) :=
    (isCompact_univ.prod u.hasCompactSupport).closure_of_subset fun ⟨_, _⟩ hx =>
      ⟨Set.mem_univ _, subset_tsupport _ fun hux => hx (by simp [hux])⟩
  calc ∫ k : K, ∫ x, (u x : ℂ) * φ (x * (k : G)) ∂μ ∂haarProb K
      = ∫ x, ∫ k : K, (u x : ℂ) * φ (x * (k : G)) ∂haarProb K ∂μ :=
        integral_integral_swap_of_hasCompactSupport (by simp only [uncurry_def]; fun_prop) hFs
    _ = ∫ x, (u x : ℂ) * rightAverageCc K φ x ∂μ := integral_congr_ae (.of_forall fun x => by
        change (∫ k : K, (u x : ℂ) * φ (x * (k : G)) ∂haarProb K) = _; rw [integral_const_mul]; rfl)
    _ = l1TestCLM u (ccToGroupL1 μ (rightAverageCc K φ)).toLp := integral_congr_ae <| by
        filter_upwards [coeFn_ccToGroupL1 (rightAverageCc K φ)] with x hx; rw [hx]

private lemma leftKAvgLp_ccToGroupL1 (K : Subgroup G) [CompactSpace K] (ψ : C_c(G, ℂ)) :
    leftKAvgLp K (ccToGroupL1 μ ψ).toLp = (ccToGroupL1 μ (leftAverageCc K ψ)).toLp := by
  refine l1TestCLM_eq_zero_imp _ _ fun u => ?_
  have hc : Continuous fun k : K => Lp.leftTranslation μ 1 ℂ (k : G) (ccToGroupL1 μ ψ).toLp :=
    (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top _).comp continuous_subtype_val
  have hcomm : l1TestCLM u (leftKAvgLp K (ccToGroupL1 μ ψ).toLp) =
      ∫ k : K, l1TestCLM u (Lp.leftTranslation μ 1 ℂ (k : G) (ccToGroupL1 μ ψ).toLp) ∂haarProb K :=
    ((l1TestCLM (μ := μ) u).integral_comp_comm (integrable_continuous_compact _ hc)).symm
  have hL (k : K) : l1TestCLM u (Lp.leftTranslation μ 1 ℂ (k : G) (ccToGroupL1 μ ψ).toLp) =
      ∫ x, (u x : ℂ) * ψ (((k⁻¹ : K) : G) * x) ∂μ := integral_congr_ae <| by
    filter_upwards [Lp.coeFn_leftTranslation (μ := μ) (𝕜 := ℂ) (k : G) (ccToGroupL1 μ ψ).toLp,
      (measurePreserving_mul_left μ (k⁻¹ : G)).quasiMeasurePreserving.ae (coeFn_ccToGroupL1 ψ)]
      with x hx1 hx2; simpa [Subgroup.coe_inv] using congrArg ((u x : ℂ) * ·) (hx1.trans hx2)
  rw [hcomm]; simp_rw [hL]
  have hFs : HasCompactSupport (uncurry fun (k : K) (x : G) =>
      (u x : ℂ) * ψ (((k⁻¹ : K) : G) * x)) :=
    (isCompact_univ.prod u.hasCompactSupport).closure_of_subset fun ⟨_, _⟩ hx =>
      ⟨Set.mem_univ _, subset_tsupport _ fun hux => hx (by simp [hux])⟩
  calc ∫ k : K, ∫ x, (u x : ℂ) * ψ (((k⁻¹ : K) : G) * x) ∂μ ∂haarProb K
      = ∫ x, ∫ k : K, (u x : ℂ) * ψ (((k⁻¹ : K) : G) * x) ∂haarProb K ∂μ :=
        integral_integral_swap_of_hasCompactSupport (by simp only [uncurry_def]; fun_prop) hFs
    _ = ∫ x, (u x : ℂ) * leftAverageCc K ψ x ∂μ := integral_congr_ae (.of_forall fun x => by
        change (∫ k : K, (u x : ℂ) * ψ (((k⁻¹ : K) : G) * x) ∂haarProb K) = _
        rw [integral_const_mul, integral_inv_eq_self (fun k : K => ψ ((k : G) * x)) (haarProb K)]
        rfl)
    _ = l1TestCLM u (ccToGroupL1 μ (leftAverageCc K ψ)).toLp := integral_congr_ae <| by
        filter_upwards [coeFn_ccToGroupL1 (leftAverageCc K ψ)] with x hx; rw [hx]

theorem biInvariantProjL1_ccToGroupL1 (K : Subgroup G) [CompactSpace K] (φ : C_c(G, ℂ)) :
    biInvariantProjL1 μ K (ccToGroupL1 μ φ) = ccToGroupL1 μ (biInvariantAverageCc K φ) := by
  apply GroupL1.ext
  have hproj : (biInvariantProjL1 μ K (ccToGroupL1 μ φ)).toLp =
      leftKAvgLp K (rightKAvgLp K (ccToGroupL1 μ φ).toLp) := rfl
  rw [hproj, rightKAvgLp_ccToGroupL1, leftKAvgLp_ccToGroupL1]; rfl

/-- The compactly supported `K`-bi-invariant continuous functions are dense in
`BiInvariantL1 μ K`. -/
theorem dense_ccToGroupL1_biInvariant (K : Subgroup G) [CompactSpace K] :
    Dense {f : BiInvariantL1 μ K |
      ∃ φ : C_c(G, ℂ), TauCeti.IsBiInvariant K φ ∧ f.toGroupL1 = ccToGroupL1 μ φ} := by
  refine Metric.dense_iff.2 fun f ε hε => ?_
  obtain ⟨u, hu, φ, rfl⟩ :=
    Metric.dense_iff.1 (denseRange_ccToGroupL1 (μ := μ)) f.toGroupL1 ε hε
  let g : BiInvariantL1 μ K :=
    ⟨ccToGroupL1 μ (biInvariantAverageCc K φ),
      (ccToGroupL1_mem_biInvariantSubalgebra_iff K _).2 (isBiInvariant_biInvariantAverageCc K φ)⟩
  refine ⟨g, ?_, biInvariantAverageCc K φ, isBiInvariant_biInvariantAverageCc K φ, rfl⟩
  have hdist : dist g f = ‖biInvariantProjL1 μ K (ccToGroupL1 μ φ - f.toGroupL1)‖ := by
    rw [dist_eq_norm, map_sub, biInvariantProjL1_ccToGroupL1, biInvariantProjL1_eq_self K f.2]; rfl
  rw [Metric.mem_ball, hdist]
  have hle := (biInvariantProjL1 μ K).le_of_opNorm_le (norm_biInvariantProjL1_le_one K)
    (ccToGroupL1 μ φ - f.toGroupL1)
  rw [one_mul, ← dist_eq_norm] at hle
  exact hle.trans_lt hu

/-- Every integrable `K`-bi-invariant function defines an element of `BiInvariantL1 μ K`. -/
def integrableBiInvariantToL1 (K : Subgroup G) [CompactSpace K] {f : G → ℂ}
    (hf : Integrable f μ) (hbi : TauCeti.IsBiInvariant K f) : BiInvariantL1 μ K :=
  ⟨⟨hf.toL1 f⟩, fun k₁ k₂ => by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_leftTranslation (μ := μ) (𝕜 := ℂ) (k₁ : G)
      (Lp.rightTranslation μ 1 ℂ (k₂ : G) (hf.toL1 f))
    have h2 := (measurePreserving_mul_left μ (k₁⁻¹ : G)).quasiMeasurePreserving.ae
      (coeFn_rightTranslation_compact K k₂ (hf.toL1 f))
    have h3 := ((quasiMeasurePreserving_mul_right_of_regular μ (k₂ : G)).comp
      (measurePreserving_mul_left μ (k₁⁻¹ : G)).quasiMeasurePreserving).ae hf.coeFn_toL1
    filter_upwards [h1, h2, h3, hf.coeFn_toL1] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply] at hx3
    rw [hx1, hx2, hx3, hx4]; simpa [mul_assoc] using hbi.apply x k₁⁻¹ k₂⟩

/-- Every element of `BiInvariantL1 μ K` admits a pointwise everywhere `K`-bi-invariant integrable
representative. -/
theorem exists_integrable_isBiInvariant_ae_eq (K : Subgroup G) [CompactSpace K]
    (f : BiInvariantL1 μ K) :
    ∃ g : G → ℂ, Integrable g μ ∧ TauCeti.IsBiInvariant K g ∧ g =ᵐ[μ] f.toGroupL1.toLp := by
  classical
  have hd := dense_ccToGroupL1_biInvariant (μ := μ) K
  have hhex (n : ℕ) : ∃ φ : C_c(G, ℂ), ∃ hφ : TauCeti.IsBiInvariant K φ,
      dist (⟨ccToGroupL1 μ φ, (ccToGroupL1_mem_biInvariantSubalgebra_iff K φ).2 hφ⟩ :
        BiInvariantL1 μ K) f < 1 / (n + 1 : ℝ) := by
    obtain ⟨g, hgd, φ, hφ, hgf⟩ := Metric.dense_iff.1 hd f (1 / (n + 1 : ℝ)) (by positivity)
    have hg_eq : (⟨ccToGroupL1 μ φ, (ccToGroupL1_mem_biInvariantSubalgebra_iff K φ).2 hφ⟩ :
        BiInvariantL1 μ K) = g := BiInvariantL1.ext hgf.symm
    exact ⟨φ, hφ, hg_eq ▸ hgd⟩
  choose φ hφbi hφdist using hhex
  have htend : Tendsto (fun n => (ccToGroupL1 μ (φ n)).toLp) atTop (𝓝 f.toGroupL1.toLp) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    rw [eventually_atTop]; refine ⟨N, fun n hn => ?_⟩
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hlt := (lt_of_lt_of_le (hφdist n) hle).trans hN
    simpa [BiInvariantL1.norm_def, GroupL1.norm_def, dist_eq_norm] using hlt
  obtain ⟨ψ, -, hψae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun k => φ (ψ k) x) atTop (𝓝 (f.toGroupL1.toLp x)) := by
    filter_upwards [ae_all_iff.2 fun k => coeFn_ccToGroupL1 (μ := μ) (φ (ψ k)), hψae]
      with x hxk hlim
    exact hlim.congr fun k => hxk k
  let g : G → ℂ := fun x =>
    if h : ∃ z : ℂ, Tendsto (fun k => φ (ψ k) x) atTop (𝓝 z) then Classical.choose h else 0
  have hg_ae : g =ᵐ[μ] f.toGroupL1.toLp := by
    filter_upwards [hae_lim] with x hx
    have hex : ∃ z : ℂ, Tendsto (fun k => φ (ψ k) x) atTop (𝓝 z) := ⟨_, hx⟩
    have hg_eq : g x = Classical.choose hex := by dsimp [g]; split_ifs; rfl
    rw [hg_eq]; exact tendsto_nhds_unique (Classical.choose_spec hex) hx
  have hg_bi : TauCeti.IsBiInvariant K g := by
    rw [TauCeti.isBiInvariant_iff]; intro x k₁ k₂
    have hseq : (fun k => φ (ψ k) ((k₁ : G) * x * (k₂ : G))) = fun k => φ (ψ k) x :=
      funext fun k => (hφbi (ψ k)).apply x k₁ k₂
    dsimp [g]; simp_rw [hseq]
  exact ⟨g, (MeasureTheory.L1.integrable_coeFn f.toGroupL1.toLp).congr hg_ae.symm, hg_bi, hg_ae⟩

end BiInvariantL1Def

end BiInvariantSubalgebra

/-! ### 3. Classical Gelfand pairs and automatic unimodularity -/

section ClassicalGelfandPair

/-- A pair `(G, K)` with compact subgroup `K ≤ G` and regular left Haar measure `μ` is a
**classical Gelfand pair** if the convolution algebra `BiInvariantL1 μ K` is commutative. -/
def IsClassicalGelfandPair (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] : Prop :=
  ∀ f g : BiInvariantL1 μ K, f * g = g * f

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma isClassicalGelfandPair_def (K : Subgroup G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] :
    IsClassicalGelfandPair G K μ = (∀ f g : BiInvariantL1 μ K, f * g = g * f) := rfl

@[simp, grind =]
theorem isClassicalGelfandPair_iff (K : Subgroup G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] :
    IsClassicalGelfandPair G K μ ↔ ∀ f g : BiInvariantL1 μ K, f * g = g * f := Iff.rfl

/-- `(G, K)` is a classical Gelfand pair iff `MeasureTheory.haarConv μ` commutes on compactly
supported continuous `K`-bi-invariant functions. -/
theorem isClassicalGelfandPair_iff_haarConv_comm (K : Subgroup G) [CompactSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    IsClassicalGelfandPair G K μ ↔
      ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
        MeasureTheory.haarConv μ f g = MeasureTheory.haarConv μ g f := by
  constructor
  · intro hgp f g hf hg
    let f' : BiInvariantL1 μ K :=
      ⟨ccToGroupL1 μ f, (ccToGroupL1_mem_biInvariantSubalgebra_iff K f).2 hf⟩
    let g' : BiInvariantL1 μ K :=
      ⟨ccToGroupL1 μ g, (ccToGroupL1_mem_biInvariantSubalgebra_iff K g).2 hg⟩
    have hval : f'.toGroupL1 * g'.toGroupL1 = g'.toGroupL1 * f'.toGroupL1 :=
      congrArg BiInvariantL1.toGroupL1 (hgp f' g')
    change ccToGroupL1 μ f * ccToGroupL1 μ g = ccToGroupL1 μ g * ccToGroupL1 μ f at hval
    rw [← ccToGroupL1_haarConv, ← ccToGroupL1_haarConv] at hval
    exact ccToGroupL1_injective hval
  · intro hcomm
    let S : Set (BiInvariantL1 μ K) :=
      {f : BiInvariantL1 μ K |
        ∃ φ : C_c(G, ℂ), TauCeti.IsBiInvariant K φ ∧ f.toGroupL1 = ccToGroupL1 μ φ}
    have hS : Dense S := dense_ccToGroupL1_biInvariant K
    have hpair : ∀ p ∈ S ×ˢ S, p.1 * p.2 = p.2 * p.1 := by
      rintro ⟨f', g'⟩ ⟨⟨φ₁, hφ₁, h1⟩, ⟨φ₂, hφ₂, h2⟩⟩
      apply BiInvariantL1.ext
      change f'.toGroupL1 * g'.toGroupL1 = g'.toGroupL1 * f'.toGroupL1
      rw [h1, h2, ← ccToGroupL1_haarConv, ← ccToGroupL1_haarConv, hcomm φ₁ φ₂ hφ₁ hφ₂]
    intro f g
    exact congrFun (Continuous.ext_on (hS.prod hS)
      (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst) hpair) (f, g)

/-- For a classical Gelfand pair `(G, K)`, inversion preserves the Haar integral of every
compactly supported continuous `K`-bi-invariant function. -/
theorem IsClassicalGelfandPair.integral_comp_inv_eq_self {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (hgp : IsClassicalGelfandPair G K μ)
    {f : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f) :
    ∫ x, f x ∂μ = ∫ x, f x⁻¹ ∂μ := by
  have hK := isCompact_subgroup_coe K
  let S : Set G := tsupport f ∪ (tsupport f)⁻¹
  have hS : IsCompact S := f.hasCompactSupport.union f.hasCompactSupport.inv
  obtain ⟨g₀, hg₀_one, -, hg₀_supp, -⟩ := exists_continuous_one_zero_of_isCompact
    ((hK.mul hS).mul hK) isClosed_empty (Set.disjoint_empty _)
  let g₁ : C_c(G, ℂ) :=
    { toFun x := (g₀ x : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp g₀.continuous
      hasCompactSupport' := hg₀_supp.comp_left Complex.ofReal_zero }
  let g : C_c(G, ℂ) := biInvariantAverageCc K g₁
  have hg_bi : TauCeti.IsBiInvariant K g := isBiInvariant_biInvariantAverageCc K g₁
  have hg_one : ∀ x ∈ S, g x = 1 := by
    intro x hx; rw [biInvariantAverageCc_apply]
    have hval (k₁ k₂ : K) : g₁ ((k₁ : G) * x * (k₂ : G)) = 1 := by
      have hmem : (k₁ : G) * x * (k₂ : G) ∈ (K : Set G) * S * (K : Set G) :=
        Set.mem_mul.mpr ⟨(k₁ : G) * x, Set.mem_mul.mpr ⟨(k₁ : G), k₁.2, x, hx, rfl⟩,
          (k₂ : G), k₂.2, rfl⟩
      simp [g₁, hg₀_one hmem]
    simp_rw [hval]; simp
  have h1 : MeasureTheory.haarConv μ f g 1 = ∫ x, f x ∂μ := by
    rw [MeasureTheory.haarConv_apply]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : f y = 0
    · simp [hy]
    · exact by simp [hg_one y⁻¹ (Or.inr (Set.mem_inv.mpr (by simpa using subset_tsupport _ hy)))]
  have h2 : MeasureTheory.haarConv μ g f 1 = ∫ x, f x⁻¹ ∂μ := by
    rw [MeasureTheory.haarConv_apply]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : f y⁻¹ = 0
    · simp [hy]
    · exact by simp [hg_one y (Or.inr (Set.mem_inv.mpr (subset_tsupport _ hy)))]
  rw [← h1, ← h2, (isClassicalGelfandPair_iff_haarConv_comm K μ).mp hgp f g hf hg_bi]

/-- **Automatic unimodularity of classical Gelfand pairs**: if `(G, K)` is a classical Gelfand
pair with respect to a regular left Haar measure `μ`, then `G` is unimodular. -/
theorem IsClassicalGelfandPair.isUnimodularGroup {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (hgp : IsClassicalGelfandPair G K μ) :
    MeasureTheory.IsUnimodularGroup G := by
  have hint_eq (φ : C_c(G, ℂ)) :
      ∫ x, ((Measure.modularCharacter x : ℝ) : ℂ) * φ x ∂μ = ∫ x, φ x ∂μ := by
    let cφ : C_c(G, ℂ) :=
      ⟨⟨fun x => ((Measure.modularCharacter x : ℝ) : ℂ) * φ x,
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
          TauCeti.continuous_modularCharacter)).mul φ.continuous⟩, φ.hasCompactSupport.mul_left⟩
    have havg (x : G) : biInvariantAverageCc K cφ x =
        ((Measure.modularCharacter x : ℝ) : ℂ) * biInvariantAverageCc K φ x := by
      rw [biInvariantAverageCc_apply, biInvariantAverageCc_apply]
      have hmod (k₁ k₂ : K) : Measure.modularCharacter ((k₁ : G) * x * (k₂ : G)) =
          Measure.modularCharacter x := by
        simp only [map_mul, modularCharacter_eq_one_of_mem_compact K k₁,
          modularCharacter_eq_one_of_mem_compact K k₂, one_mul, mul_one]
      simp_rw [show ∀ z : G, cφ z = ((Measure.modularCharacter z : ℝ) : ℂ) * φ z from fun _ => rfl,
        hmod, integral_const_mul]
    calc ∫ x, ((Measure.modularCharacter x : ℝ) : ℂ) * φ x ∂μ
        = ∫ x, biInvariantAverageCc K cφ x ∂μ := (integral_biInvariantAverageCc K cφ).symm
      _ = ∫ x, (Measure.modularCharacter x : ℝ) • biInvariantAverageCc K φ x ∂μ :=
          integral_congr_ae (.of_forall fun x => by dsimp only; rw [havg, Complex.real_smul])
      _ = ∫ x, biInvariantAverageCc K φ x⁻¹ ∂μ :=
          (TauCeti.integral_inv_eq_integral_modularCharacter_smul
            (biInvariantAverageCc K φ).continuous (biInvariantAverageCc K φ).hasCompactSupport).symm
      _ = ∫ x, biInvariantAverageCc K φ x ∂μ :=
          (hgp.integral_comp_inv_eq_self (isBiInvariant_biInvariantAverageCc K φ)).symm
      _ = ∫ x, φ x ∂μ := integral_biInvariantAverageCc K φ
  intro x₀; by_contra hx₀
  have hgt_exists : ∃ x₁ : G, 1 < (Measure.modularCharacter x₁ : ℝ) := by
    rcases ne_iff_lt_or_gt.mp fun h => hx₀ (NNReal.eq h) with hlt | hgt
    · refine ⟨x₀⁻¹, ?_⟩
      have hpos : (0 : ℝ) < Measure.modularCharacter x₀ :=
        NNReal.coe_pos.mpr (TauCeti.modularCharacter_apply x₀ ▸ Measure.modularCharacterFun_pos x₀)
      rw [map_inv, NNReal.coe_inv]; exact (one_lt_inv₀ hpos).mpr hlt
    · exact ⟨x₀, hgt⟩
  obtain ⟨x₁, hx₁⟩ := hgt_exists
  obtain ⟨φ, hφ_nn, hφ_supp, hφ_int⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    ((isOpen_lt continuous_const (NNReal.continuous_coe.comp
      TauCeti.continuous_modularCharacter)).mem_nhds hx₁)
  let φℂ : C_c(G, ℂ) := ⟨⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩,
    φ.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hint_zero : ∫ x, ((Measure.modularCharacter x : ℝ) - 1) * φ x ∂μ = 0 := by
    have hre := congrArg Complex.re (hint_eq φℂ)
    have hL : ∫ x, ((Measure.modularCharacter x : ℝ) : ℂ) * φℂ x ∂μ =
        ((∫ x, (Measure.modularCharacter x : ℝ) * φ x ∂μ : ℝ) : ℂ) := by
      rw [show (fun x : G => ((Measure.modularCharacter x : ℝ) : ℂ) * φℂ x) =
        fun x : G => (((Measure.modularCharacter x : ℝ) * φ x : ℝ) : ℂ) from
          funext fun x => by simp [φℂ]]; exact integral_ofReal
    rw [hL, show ∫ x, φℂ x ∂μ = ((∫ x, φ x ∂μ : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_re, Complex.ofReal_re] at hre
    have hi1 : Integrable (fun x : G => (Measure.modularCharacter x : ℝ) * φ x) μ :=
      ((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).mul
        φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    simp_rw [sub_mul, one_mul]; rw [integral_sub hi1 φ.integrable, hre, sub_self]
  have hnn (x : G) : 0 ≤ ((Measure.modularCharacter x : ℝ) - 1) * φ x := by
    by_cases hx : x ∈ tsupport φ
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hφ_supp hx))) (hφ_nn x)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hne_zero : ∃ y : G, ((Measure.modularCharacter y : ℝ) - 1) * φ y ≠ 0 := by
    classical
    by_contra! hall
    have hφz (y : G) : φ y = 0 := if hy : y ∈ tsupport φ then
      (mul_eq_zero.mp (hall y)).resolve_left (sub_ne_zero.mpr (hφ_supp hy).ne')
      else image_eq_zero_of_notMem_tsupport hy
    have hz : ∫ x, φ x ∂μ = 0 := by simp [hφz]
    linarith [hφ_int]
  obtain ⟨y, hy⟩ := hne_zero
  have hi : Integrable (fun x : G => ((Measure.modularCharacter x : ℝ) - 1) * φ x) μ :=
    (((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).sub continuous_const).mul
      φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  linarith [MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hi hnn hy]

end ClassicalGelfandPair

/-! ### 4. Left regular `⋆`-representation and semisimplicity of `BiInvariantL1 μ K` -/

section LeftRegularAndSemisimple

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma inner_leftRegularL1_cc {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (φ ψ₁ ψ₂ : C_c(G, ℂ)) :
    ⟪(ψ₁.continuous.memLp_of_hasCompactSupport (p := 2) ψ₁.hasCompactSupport).toLp ψ₁,
      Lp.convolutionL μ 2 ENNReal.ofNat_ne_top (ccToGroupL1 μ φ).toLp
        ((ψ₂.continuous.memLp_of_hasCompactSupport (p := 2) ψ₂.hasCompactSupport).toLp ψ₂)⟫_ℂ =
      ∫ y, φ y * ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ (y⁻¹ * x) ∂μ ∂μ := by
  let η :=
    (ψ₁.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) ψ₁.hasCompactSupport).toLp ψ₁
  let ξ :=
    (ψ₂.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) ψ₂.hasCompactSupport).toLp ψ₂
  have hcoe : (ccToGroupL1 μ φ).toLp = φ.integrable.toL1 φ := rfl
  rw [hcoe, Lp.convolutionL_toL1 φ.integrable ξ]
  have hint := (innerSL ℂ η).integral_comp_comm
    (Lp.integrable_smul_leftTranslation ENNReal.ofNat_ne_top φ.integrable ξ)
  change innerSL ℂ η (∫ y, φ y • Lp.leftTranslation μ 2 ℂ y ξ ∂μ) = _
  rw [← hint]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [innerSL_apply_apply, inner_smul_right, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  have hη : (η : G → ℂ) =ᵐ[μ] ψ₁ :=
    MemLp.coeFn_toLp (ψ₁.continuous.memLp_of_hasCompactSupport (p := 2) ψ₁.hasCompactSupport)
  have hξ : (ξ : G → ℂ) =ᵐ[μ] ψ₂ :=
    MemLp.coeFn_toLp (ψ₂.continuous.memLp_of_hasCompactSupport (p := 2) ψ₂.hasCompactSupport)
  filter_upwards [hη, Lp.coeFn_leftTranslation (μ := μ) (𝕜 := ℂ) y ξ,
    (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hξ] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  simp [RCLike.inner_apply, mul_comm]

private lemma inner_star_leftRegularL1_cc {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (φ ψ₁ ψ₂ : C_c(G, ℂ)) :
    ⟪(ψ₁.continuous.memLp_of_hasCompactSupport (p := 2) ψ₁.hasCompactSupport).toLp ψ₁,
      Lp.convolutionL μ 2 ENNReal.ofNat_ne_top (star (ccToGroupL1 μ φ)).toLp
        ((ψ₂.continuous.memLp_of_hasCompactSupport (p := 2) ψ₂.hasCompactSupport).toLp ψ₂)⟫_ℂ =
      ⟪Lp.convolutionL μ 2 ENNReal.ofNat_ne_top (ccToGroupL1 μ φ).toLp
          ((ψ₁.continuous.memLp_of_hasCompactSupport (p := 2) ψ₁.hasCompactSupport).toLp ψ₁),
        (ψ₂.continuous.memLp_of_hasCompactSupport (p := 2) ψ₂.hasCompactSupport).toLp ψ₂⟫_ℂ := by
  rw [← ccToGroupL1_haarStar, inner_leftRegularL1_cc (MeasureTheory.haarStar φ) ψ₁ ψ₂,
    ← inner_conj_symm, inner_leftRegularL1_cc φ ψ₂ ψ₁]
  have hinner_cont (a b : C_c(G, ℂ)) :
      Continuous fun y : G => ∫ x, starRingEnd ℂ (a x) * b (y⁻¹ * x) ∂μ := by
    refine TauCeti.continuous_integral_of_compact_support μ a.hasCompactSupport ?_
      fun _ _ h => subset_tsupport _ (left_ne_zero_of_mul (by simpa using h))
    simp only [uncurry_def]; fun_prop
  have hF_cont : Continuous fun y : G =>
      MeasureTheory.haarStar φ y * ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ (y⁻¹ * x) ∂μ :=
    (MeasureTheory.haarStar φ).continuous.mul (hinner_cont ψ₁ ψ₂)
  have hF_supp : HasCompactSupport fun y : G =>
      MeasureTheory.haarStar φ y * ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ (y⁻¹ * x) ∂μ :=
    (MeasureTheory.haarStar φ).hasCompactSupport.mul_right
  have hL : ∫ y, MeasureTheory.haarStar φ y * ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ (y⁻¹ * x) ∂μ ∂μ =
      ∫ y, starRingEnd ℂ (φ y) * ∫ x, starRingEnd ℂ (ψ₁ (y⁻¹ * x)) * ψ₂ x ∂μ ∂μ := by
    rw [← TauCeti.integral_modularCharacter_smul_inv_eq_self hF_cont hF_supp]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hhs : MeasureTheory.haarStar φ y⁻¹ =
        ((Measure.modularCharacter y⁻¹ : ℝ) : ℂ) * star (φ (y⁻¹)⁻¹) :=
      MeasureTheory.haarStar_apply φ y⁻¹
    change (Measure.modularCharacter y : ℝ) •
        (MeasureTheory.haarStar φ y⁻¹ * ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ ((y⁻¹)⁻¹ * x) ∂μ) = _
    have hc : (Measure.modularCharacter y : ℂ) * (Measure.modularCharacter y⁻¹ : ℂ) = 1 := by
      exact_mod_cast TauCeti.modularCharacter_mul_inv y
    rw [hhs, inv_inv, Complex.real_smul, show (Measure.modularCharacter y : ℂ) *
        (((Measure.modularCharacter y⁻¹ : ℝ) : ℂ) * star (φ y) *
          ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ (y * x) ∂μ) =
        ((Measure.modularCharacter y : ℂ) * (Measure.modularCharacter y⁻¹ : ℂ)) *
          (star (φ y) * ∫ x, starRingEnd ℂ (ψ₁ x) * ψ₂ (y * x) ∂μ) by ring, hc, one_mul]
    congr 1
    rw [← integral_mul_left_eq_self (fun x => starRingEnd ℂ (ψ₁ (y⁻¹ * x)) * ψ₂ x) y]
    refine integral_congr_ae (.of_forall fun x => ?_); simp [inv_mul_cancel_left]
  have hR : starRingEnd ℂ (∫ y, φ y * ∫ x, starRingEnd ℂ (ψ₂ x) * ψ₁ (y⁻¹ * x) ∂μ ∂μ) =
      ∫ y, starRingEnd ℂ (φ y) * ∫ x, starRingEnd ℂ (ψ₁ (y⁻¹ * x)) * ψ₂ x ∂μ ∂μ := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only; rw [map_mul, ← integral_conj]; congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    change starRingEnd ℂ (starRingEnd ℂ (ψ₂ x) * ψ₁ (y⁻¹ * x)) = _; simp [mul_comm]
  exact hL.trans hR.symm

/-- **Left regular `⋆`-representation** of `GroupL1 μ` on `L²(G, μ)` via convolution. -/
def leftRegularL1 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    GroupL1 μ →⋆ₙₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun f := Lp.convolutionL μ 2 ENNReal.ofNat_ne_top f.toLp
  map_zero' := map_zero (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top)
  map_add' f g := map_add (Lp.convolutionL μ 2 ENNReal.ofNat_ne_top) f.toLp g.toLp
  map_smul' c f := map_smul (Lp.convolutionL μ 2 ENNReal.ofNat_ne_top) c f.toLp
  map_mul' f g := ContinuousLinearMap.ext fun ξ => Lp.convolutionL_assoc f.toLp g.toLp ξ
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hconv : Continuous fun p : GroupL1 μ × Lp ℂ 2 μ =>
        Lp.convolutionL μ 2 ENNReal.ofNat_ne_top p.1.toLp p.2 :=
      (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top).continuous₂.comp
        ((GroupL1.toLpLI μ).continuous.prodMap continuous_id)
    have hcL : Continuous fun q : (GroupL1 μ × Lp ℂ 2 μ) × Lp ℂ 2 μ =>
        ⟪q.1.2, Lp.convolutionL μ 2 ENNReal.ofNat_ne_top (star q.1.1).toLp q.2⟫_ℂ :=
      continuous_inner.comp (continuous_snd.comp continuous_fst |>.prodMk
        (hconv.comp ((continuous_star.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd)))
    have hcR : Continuous fun q : (GroupL1 μ × Lp ℂ 2 μ) × Lp ℂ 2 μ =>
        ⟪Lp.convolutionL μ 2 ENNReal.ofNat_ne_top q.1.1.toLp q.1.2, q.2⟫_ℂ :=
      continuous_inner.comp ((hconv.comp continuous_fst).prodMk continuous_snd)
    have hd2 : Dense {u : Lp ℂ 2 μ |
        ∃ g : G → ℂ, Continuous g ∧ HasCompactSupport g ∧ u =ᵐ[μ] g} :=
      Lp.dense_setOf_continuous_hasCompactSupport (p := 2) ENNReal.ofNat_ne_top
    have heq := Continuous.ext_on
      ((denseRange_ccToGroupL1.prod hd2).prod hd2) hcL hcR ?_
    · exact congrFun heq ((f, η), ξ)
    rintro ⟨⟨f₀, η₀⟩, ξ₀⟩ ⟨⟨⟨φ, rfl⟩, ⟨g₁, hg₁c, hg₁s, hη₀⟩⟩, ⟨g₂, hg₂c, hg₂s, hξ₀⟩⟩
    let ψ₁ : C_c(G, ℂ) := ⟨⟨g₁, hg₁c⟩, hg₁s⟩
    let ψ₂ : C_c(G, ℂ) := ⟨⟨g₂, hg₂c⟩, hg₂s⟩
    have hηeq : η₀ = (ψ₁.continuous.memLp_of_hasCompactSupport ψ₁.hasCompactSupport).toLp ψ₁ :=
      Lp.ext (hη₀.trans (MemLp.coeFn_toLp _).symm)
    have hξeq : ξ₀ = (ψ₂.continuous.memLp_of_hasCompactSupport ψ₂.hasCompactSupport).toLp ψ₂ :=
      Lp.ext (hξ₀.trans (MemLp.coeFn_toLp _).symm)
    rw [hηeq, hξeq]; exact inner_star_leftRegularL1_cc φ ψ₁ ψ₂

@[simp] theorem leftRegularL1_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : GroupL1 μ)
    (ξ : Lp ℂ 2 μ) :
    leftRegularL1 μ f ξ = Lp.convolutionL μ 2 ENNReal.ofNat_ne_top f.toLp ξ := rfl

theorem norm_leftRegularL1_apply_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : GroupL1 μ) :
    ‖leftRegularL1 μ f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun ξ => Lp.norm_convolutionL_apply_le _ ξ

/-- **Faithfulness of the left regular representation**: `leftRegularL1 μ` is injective on
`GroupL1 μ` for any locally compact topological group with regular left Haar measure `μ`. -/
theorem leftRegularL1_injective (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Function.Injective (leftRegularL1 (G := G) μ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => GroupL1.ext <| Lp.ext <|
    ((MeasureTheory.L1.integrable_coeFn
      f.toLp).ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
      fun u huc hus => ?_).trans (Lp.coeFn_zero ℂ 1 μ).symm
  let uCc : C_c(G, ℝ) := ⟨⟨u, huc⟩, hus⟩
  let uℂ : C_c(G, ℂ) :=
    ⟨⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp huc⟩, hus.comp_left Complex.ofReal_zero⟩
  let η : Lp ℂ 2 μ := (uℂ.continuous.memLp_of_hasCompactSupport uℂ.hasCompactSupport).toLp uℂ
  have hnorm_zero : ‖∫ y, u y • f.toLp y ∂μ‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨V₀, hV₀c, hV₀⟩ := exists_compact_mem_nhds (1 : G)
    let C : Set G := tsupport u * V₀⁻¹
    have hC : IsCompact C := hus.mul hV₀c.inv
    let δ : ℝ := ε / (‖f‖ + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨V, hV, hVδ⟩ := hC.mem_uniformity_of_prod (q := (1 : G)) (s := Set.univ)
      (f := fun z y => u (y * z)) (by fun_prop) (Set.mem_univ _) (Metric.dist_mem_uniformity hδ)
    rw [nhdsWithin_univ] at hV
    obtain ⟨e, he_nn, he_supp, he_int⟩ :=
      TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ (inter_mem hV hV₀)
    let eℂ : C_c(G, ℂ) := ⟨⟨fun x => (e x : ℂ), Complex.continuous_ofReal.comp e.continuous⟩,
      e.hasCompactSupport.comp_left Complex.ofReal_zero⟩
    let ξ : Lp ℂ 2 μ := (eℂ.continuous.memLp_of_hasCompactSupport eℂ.hasCompactSupport).toLp eℂ
    have hinner_zero : ∫ y, f.toLp y * ⟪η, Lp.leftTranslation μ 2 ℂ y ξ⟫_ℂ ∂μ = 0 := by
      have h0 : ⟪η, leftRegularL1 μ f ξ⟫_ℂ = 0 := by rw [hf, zero_apply, inner_zero_right]
      rw [leftRegularL1_apply, Lp.convolutionL_apply] at h0
      have hint := (innerSL ℂ η).integral_comp_comm
        (Lp.integrable_smul_leftTranslation ENNReal.ofNat_ne_top
          (MeasureTheory.L1.integrable_coeFn f.toLp) ξ)
      change innerSL ℂ η (∫ y, f.toLp y • Lp.leftTranslation μ 2 ℂ y ξ ∂μ) = 0 at h0
      rw [← hint] at h0; simpa only [innerSL_apply_apply, inner_smul_right] using h0
    let g : G → ℝ := fun y => ∫ z, u (y * z) * e z ∂μ
    have hg_eq (y : G) : ⟪η, Lp.leftTranslation μ 2 ℂ y ξ⟫_ℂ = (g y : ℂ) := by
      rw [L2.inner_def]
      have hη_ae : (η : G → ℂ) =ᵐ[μ] uℂ := MemLp.coeFn_toLp _
      have hξ_ae : (ξ : G → ℂ) =ᵐ[μ] eℂ := MemLp.coeFn_toLp _
      have hae : (fun x => ⟪η x, Lp.leftTranslation μ 2 ℂ y ξ x⟫_ℂ) =ᵐ[μ]
          fun x => (u x : ℂ) * (e (y⁻¹ * x) : ℂ) := by
        filter_upwards [hη_ae, Lp.coeFn_leftTranslation (μ := μ) (𝕜 := ℂ) y ξ,
          (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hξ_ae]
          with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]
        simp [uℂ, eℂ, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hae, ← integral_mul_left_eq_self
        (fun x => (u x : ℂ) * (e (y⁻¹ * x) : ℂ)) y]
      have hsub : (fun z : G => (u (y * z) : ℂ) * (e (y⁻¹ * (y * z)) : ℂ)) =
          fun z : G => ((u (y * z) * e z : ℝ) : ℂ) := by ext z; simp [inv_mul_cancel_left]
      rw [hsub]; exact integral_ofReal
    have hg_bound (y : G) : |g y - u y| ≤ δ := by
      have hdiff : g y - u y = ∫ z, (u (y * z) - u y) * e z ∂μ := by
        calc g y - u y = (∫ z, u (y * z) * e z ∂μ) - ∫ z, u y * e z ∂μ := by
              rw [integral_const_mul, he_int, mul_one]
          _ = ∫ z, (u (y * z) * e z - u y * e z) ∂μ := (integral_sub
              ((by fun_prop : Continuous fun z => u (y * z) * e z
                ).integrable_of_hasCompactSupport e.hasCompactSupport.mul_left)
              ((continuous_const.mul e.continuous).integrable_of_hasCompactSupport
                e.hasCompactSupport.mul_left)).symm
          _ = ∫ z, (u (y * z) - u y) * e z ∂μ := by simp_rw [sub_mul]
      rw [hdiff]
      by_cases hyC : y ∈ C
      · have hpt (z : G) : ‖(u (y * z) - u y) * e z‖ ≤ δ * e z := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (he_nn z)]
          by_cases hz : z ∈ tsupport e
          · have hdist : dist (u (y * z)) (u (y * 1)) < δ := hVδ z (he_supp hz).1 y hyC
            rw [mul_one, Real.dist_eq] at hdist
            exact mul_le_mul_of_nonneg_right hdist.le (he_nn z)
          · simp [image_eq_zero_of_notMem_tsupport hz]
        have hi1 : Integrable (fun z => (u (y * z) - u y) * e z) μ :=
          (by fun_prop : Continuous fun z => (u (y * z) - u y) * e z
            ).integrable_of_hasCompactSupport e.hasCompactSupport.mul_left
        rw [← Real.norm_eq_abs]
        calc ‖∫ z, (u (y * z) - u y) * e z ∂μ‖
            ≤ ∫ z, ‖(u (y * z) - u y) * e z‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ z, δ * e z ∂μ := integral_mono hi1.norm (e.integrable.const_mul δ) hpt
          _ = δ := by rw [integral_const_mul, he_int, mul_one]
      · have hzero (z : G) : (u (y * z) - u y) * e z = 0 := by
          by_cases hz : z ∈ tsupport e
          · have hzV₀ : z ∈ V₀ := (he_supp hz).2
            have hy1 : u (y * z) = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
              hyC ⟨y * z, hmem, z⁻¹, Set.inv_mem_inv.mpr hzV₀, mul_inv_cancel_right y z⟩
            have hy2 : u y = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
              hyC ⟨y, hmem, 1⁻¹, Set.inv_mem_inv.mpr (by simpa using mem_of_mem_nhds hV₀), by simp⟩
            simp [hy1, hy2]
          · simp [image_eq_zero_of_notMem_tsupport hz]
        simp [hzero, hδ.le]
    have hsmul_eq : (fun y => u y • f.toLp y) = fun y => f.toLp y * (u y : ℂ) :=
      funext fun y => by rw [Complex.real_smul, mul_comm]
    have hi_uf : Integrable (fun y => f.toLp y * (u y : ℂ)) μ := by
      obtain ⟨M, hM⟩ := huc.bounded_above_of_compact_support hus
      exact (MeasureTheory.L1.integrable_coeFn f.toLp).mul_bdd uℂ.continuous.aestronglyMeasurable
        (.of_forall fun y => by simpa [uℂ] using hM y)
    have hi_gf : Integrable (fun y => f.toLp y * (g y : ℂ)) μ := by
      have hg_cont : Continuous g := TauCeti.continuous_integral_of_compact_support μ
        e.hasCompactSupport (by simp only [uncurry_def]; fun_prop)
        fun _ _ h => subset_tsupport _ (right_ne_zero_of_mul h)
      refine (MeasureTheory.L1.integrable_coeFn f.toLp).mul_bdd
        (Complex.continuous_ofReal.comp hg_cont).aestronglyMeasurable
        (c := δ + ‖uCc.toBoundedContinuousFunction‖) (.of_forall fun y => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |g y| ≤ |g y - u y| + |u y| := by
        calc |g y| = |(g y - u y) + u y| := by ring_nf
          _ ≤ |g y - u y| + |u y| := abs_add_le _ _
      have h2 : |u y| ≤ ‖uCc.toBoundedContinuousFunction‖ := by
        simpa [uCc, Real.norm_eq_abs] using uCc.toBoundedContinuousFunction.norm_coe_le_norm y
      linarith [hg_bound y]
    have hint_diff : ∫ y, f.toLp y * (u y : ℂ) ∂μ =
        ∫ y, f.toLp y * ((u y : ℂ) - (g y : ℂ)) ∂μ := by
      simp_rw [mul_sub]; rw [integral_sub hi_uf hi_gf]
      have hgz : ∫ y, f.toLp y * (g y : ℂ) ∂μ = 0 := by simpa [hg_eq] using hinner_zero
      rw [hgz, sub_zero]
    rw [hsmul_eq, hint_diff]
    have hnorm_sub : (fun y => ‖f.toLp y * ((u y : ℂ) - (g y : ℂ))‖) =
        fun y => ‖((fun z => f.toLp z * (u z : ℂ)) - fun z => f.toLp z * (g z : ℂ)) y‖ :=
      funext fun y => by simp [mul_sub]
    calc ‖∫ y, f.toLp y * ((u y : ℂ) - (g y : ℂ)) ∂μ‖
        ≤ ∫ y, ‖f.toLp y * ((u y : ℂ) - (g y : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖f.toLp y‖ * δ ∂μ := by
          refine integral_mono (hnorm_sub ▸ (hi_uf.sub hi_gf).norm)
            ((MeasureTheory.L1.integrable_coeFn f.toLp).norm.mul_const δ) fun y => ?_
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hg_bound y) (norm_nonneg _)
      _ = ‖f‖ * δ := by
          rw [integral_mul_const, ← MeasureTheory.L1.norm_eq_integral_norm, GroupL1.norm_def]
      _ ≤ ε := by
          dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg f]
  exact norm_eq_zero.mp hnorm_zero

private lemma exists_algHom_ne_zero_of_isClosed_starSubalgebra {E : Type*} [CStarAlgebra E]
    (B : StarSubalgebra ℂ E) [IsMulCommutative B] (hB : IsClosed (B : Set E))
    {b : B} (hb : b ≠ 0) : ∃ χ : B →ₐ[ℂ] ℂ, χ b ≠ 0 := by
  have : CompleteSpace B := hB.completeSpace_coe
  have hgt_norm : ‖WeakDual.gelfandTransform ℂ B b‖ ≠ 0 := by
    rw [(gelfandTransform_isometry B).norm_map_of_map_zero (map_zero _)]
    exact norm_ne_zero_iff.mpr hb
  obtain ⟨ψ, hψ⟩ := DFunLike.ne_iff.mp (norm_ne_zero_iff.mp hgt_norm)
  refine ⟨WeakDual.CharacterSpace.equivAlgHom ψ, ?_⟩
  rw [WeakDual.CharacterSpace.equivAlgHom_coe]
  exact hψ

private lemma exists_character_of_injective_comm_starHom
    {A E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [CStarAlgebra E]
    (ρ : A →⋆ₙₐ[ℂ] E) (hρ : Function.Injective ρ)
    (hcomm : ∀ a b : A, Commute (ρ a) (ρ b)) {a : A} (ha : a ≠ 0) :
    ∃ χ : A →ₙₐ[ℂ] ℂ, χ a ≠ 0 := by
  have hnorm : ∀ x ∈ Set.range ρ, IsStarNormal x := by
    rintro _ ⟨x, rfl⟩; exact ⟨by rw [← map_star]; exact hcomm (star x) x⟩
  have hpair : (Set.range ρ).Pairwise Commute := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _; exact hcomm x y
  let B : StarSubalgebra ℂ E := (StarAlgebra.adjoin ℂ (Set.range ρ)).topologicalClosure
  have : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range ρ)) :=
    CStarAlgebra.isMulCommutative_adjoin hnorm hpair
  have : IsMulCommutative B := StarSubalgebra.isMulCommutative_topologicalClosure _
  let b : B :=
    ⟨ρ a, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨a, rfl⟩)⟩
  have hb : b ≠ 0 := fun h0 => ha (hρ (by simpa [b] using congrArg Subtype.val h0))
  obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isClosed_starSubalgebra B
    (StarSubalgebra.isClosed_topologicalClosure _) hb
  let ι : A →ₙₐ[ℂ] B :=
    { toFun x :=
        ⟨ρ x, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨x, rfl⟩)⟩
      map_zero' := Subtype.ext (map_zero ρ), map_add' x y := Subtype.ext (map_add ρ x y)
      map_smul' c x := Subtype.ext (map_smul ρ c x), map_mul' x y := Subtype.ext (map_mul ρ x y) }
  have hι : ι a = b := Subtype.ext rfl
  refine ⟨χ.toNonUnitalAlgHom.comp ι, ?_⟩
  change χ (ι a) ≠ 0; rw [hι]; exact hχ

/-- **Character separation for `L¹(K \ G / K)`**: for any classical Gelfand pair `(G, K)` with
regular left Haar measure `μ`, every nonzero `f : BiInvariantL1 μ K` admits a nonunital algebra
character `χ : BiInvariantL1 μ K →ₙₐ[ℂ] ℂ` with `χ f ≠ 0`. -/
theorem exists_character_apply_ne_zero_of_ne_zero {K : Subgroup G}
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (hgp : IsClassicalGelfandPair G K μ)
    {f : BiInvariantL1 μ K} (hf : f ≠ 0) :
    ∃ χ : BiInvariantL1 μ K →ₙₐ[ℂ] ℂ, χ f ≠ 0 := by
  let subHom : BiInvariantL1 μ K →⋆ₙₐ[ℂ] GroupL1 μ :=
    { toFun := BiInvariantL1.toGroupL1, map_zero' := rfl, map_add' _ _ := rfl,
      map_smul' _ _ := rfl, map_mul' _ _ := rfl, map_star' _ := rfl }
  exact exists_character_of_injective_comm_starHom ((leftRegularL1 μ).comp subHom)
    ((leftRegularL1_injective μ).comp BiInvariantL1.toGroupL1_injective)
    (fun a b => by
      change leftRegularL1 μ a.toGroupL1 * leftRegularL1 μ b.toGroupL1 =
        leftRegularL1 μ b.toGroupL1 * leftRegularL1 μ a.toGroupL1
      rw [← map_mul, ← map_mul, show a.toGroupL1 * b.toGroupL1 = b.toGroupL1 * a.toGroupL1 from
        congrArg BiInvariantL1.toGroupL1 (hgp a b)])
    hf

/-- **Semisimplicity of `L¹(K \ G / K)`**: for any classical Gelfand pair `(G, K)` with regular
left Haar measure `μ`, the nonunital Jacobson radical of `BiInvariantL1 μ K` vanishes. -/
theorem nonUnitalJacobson_biInvariantL1_eq_bot {K : Subgroup G}
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (hgp : IsClassicalGelfandPair G K μ) :
    TauCeti.nonUnitalJacobson ℂ (BiInvariantL1 μ K) = ⊥ := by
  let instComm : NonUnitalNormedCommRing (BiInvariantL1 μ K) :=
    { (inferInstance : NonUnitalNormedRing (BiInvariantL1 μ K)) with mul_comm := hgp }
  refine eq_bot_iff.2 fun f hf => ?_
  rw [TwoSidedIdeal.mem_bot]; by_contra hne
  obtain ⟨χ, hχ⟩ := exists_character_apply_ne_zero_of_ne_zero hgp hne
  exact hχ ((@TauCeti.mem_nonUnitalJacobson_iff_forall_nonUnitalAlgHom_apply_eq_zero _
    instComm _ _ _ _ _).mp hf χ)

end LeftRegularAndSemisimple
end Papers.arxiv_2406_03613
