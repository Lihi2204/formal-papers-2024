module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Arman, Andriy Bondarenko, Fedor
   Nazarov, Andriy Prymak, Danylo Radchenko, "Small volume bodies of constant width",
   arXiv:2405.18501 (v2), https://arxiv.org/abs/2405.18501 (DOI:
   https://doi.org/10.1093/imrn/rnaf020). Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Construction of the Arman–Bondarenko–Nazarov–Prymak–Radchenko Constant-Width Body

This module formalizes Section 2 (`Preliminaries and the construction of M`), the line-projection
characterization of constant width from the Introduction (`main.tex:151`), the coordinate-orthant
slice identities (`main.tex:266`), and the non-ball property (`main.tex:339`) of
Arman, Bondarenko, Nazarov, Prymak, and Radchenko, *Small volume bodies of constant width*.

## Main declarations

- `ConvexBody.diam_starProjection_span_singleton`,
  `ConvexBody.hasConstantWidth_iff_forall_unit_diam_starProjection`,
  `ConvexBody.hasConstantWidth_iff_forall_diam_starProjection`: diameter of the orthogonal
  projection of a convex body onto any line and equivalence with `ConvexBody.HasConstantWidth`.
- `EuclideanSpace.posPart`, `EuclideanSpace.negPart`, `EuclideanSpace.posPart_sub_negPart`,
  `EuclideanSpace.inner_posPart_negPart`,
  `EuclideanSpace.norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq`,
  `EuclideanSpace.eq_posPart_and_negPart_iff`: orthogonal positive/negative-part decomposition in
  `EuclideanSpace ℝ ι` and its uniqueness.
- `Real.subQuadSet`, `Real.reflectedSubQuadSet`,
  `Real.subQuadSet_cross_norm_sq_le_four`,
  `Real.subQuadSet_dist_sq_reflectedSubQuadSet_le_four`: the planar circular-arc region `A`, its
  reflection `A'` across `y = -x`, and the sharp cross-distance bound `≤ 4`.
- `EuclideanSpace.posUnitSphere`, `EuclideanSpace.constWidthGen`,
  `EuclideanSpace.constWidthSet`, `EuclideanSpace.altConstWidthSet`,
  `EuclideanSpace.mem_subQuadSet_of_mem_constWidthSet`,
  `EuclideanSpace.constWidthSet_eq_altConstWidthSet`,
  `ConvexBody.constWidthBody`, `ConvexBody.hasConstantWidth_constWidthBody`,
  `ConvexBody.diam_constWidthBody`, `ConvexBody.hasConstantWidth_constWidthBody_zero`:
  construction of `S`, `L`, `M`, `\widetilde{M}`, the equality `M = \widetilde{M}`, and the proof
  that `M` is a convex body of constant width `2` (vacuously at `n = 0`).
- `EuclideanSpace.constWidthSet_inter_nonnegOrthant`,
  `EuclideanSpace.constWidthSet_inter_neg_nonnegOrthant`,
  `ConvexBody.constWidthBody_coe_ne_closedBall`: intersection of `M` with `±ℝⁿ₊` and proof that
  `M` is distinct from every Euclidean closed ball for `n ≥ 2`.

## Source correspondence

Source: `main.tex`.

- Introduction (`main.tex:151`): `ConvexBody.diam_starProjection_span_singleton`,
  `ConvexBody.hasConstantWidth_iff_forall_unit_diam_starProjection`,
  `ConvexBody.hasConstantWidth_iff_forall_diam_starProjection`.
- Section 2 (`main.tex:164–191`, Eq. (1)): `EuclideanSpace.posPart`,
  `EuclideanSpace.negPart`, `EuclideanSpace.eq_posPart_and_negPart_iff`, `Real.subQuadSet`,
  `Real.reflectedSubQuadSet`, `EuclideanSpace.posUnitSphere`, `EuclideanSpace.constWidthGen`,
  `EuclideanSpace.constWidthSet`.
- Claim 2 (`main.tex:192–198`):
  `EuclideanSpace.mem_subQuadSet_of_mem_constWidthSet`.
- Claim 3 (`main.tex:215–256`):
  `EuclideanSpace.altConstWidthSet`, `EuclideanSpace.dist_le_two_of_mem_altConstWidthSet`,
  `EuclideanSpace.constWidthSet_eq_altConstWidthSet`,
  `EuclideanSpace.mem_constWidthSet_iff_mem_subQuadSet`, `ConvexBody.constWidthBody`,
  `ConvexBody.hasConstantWidth_constWidthBody`, `ConvexBody.diam_constWidthBody`,
  `ConvexBody.hasConstantWidth_constWidthBody_zero`.
- Section 3 (`main.tex:266`, `main.tex:339`): `EuclideanSpace.constWidthSet_inter_nonnegOrthant`,
  `EuclideanSpace.constWidthSet_inter_neg_nonnegOrthant`,
  `ConvexBody.constWidthBody_coe_ne_closedBall`.
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2405_18501

/-! ### Orthogonal Line Projections and Constant Width -/

namespace ConvexBody

section LineProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a unit vector `u` in a complete real inner product space `E`, the metric diameter of the
orthogonal projection of a convex body `K` onto the line `ℝ ∙ u` equals the directional width
`K.width (InnerProductSpace.toDual ℝ E u)`. -/
theorem diam_starProjection_span_singleton (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    Metric.diam (((ℝ ∙ u).starProjection : E → E) '' (K : Set E)) =
      K.width (InnerProductSpace.toDual ℝ E u) := by
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  have hproj : ∀ x : E, (ℝ ∙ u).starProjection x = (f x) • u := fun x ↦ by
    rw [Submodule.starProjection_unit_singleton ℝ hu x]
    rfl
  have hdist : ∀ x y : E,
      dist ((ℝ ∙ u).starProjection x) ((ℝ ∙ u).starProjection y) = |f x - f y| := fun x y ↦ by
    rw [hproj x, hproj y, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have himg_bdd : Bornology.IsBounded (((ℝ ∙ u).starProjection : E → E) '' (K : Set E)) :=
    (K.isCompact.image (ℝ ∙ u).starProjection.continuous).isBounded
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (K.width_nonneg f) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hdist x y, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · calc f x - f y = f x + (-f) y := by simp [sub_eq_add_neg]
        _ ≤ K.supportFun f + K.supportFun (-f) :=
          add_le_add (K.apply_le_supportFun f hx) (K.apply_le_supportFun (-f) hy)
        _ = K.width f := (K.width_def f).symm
    · calc f y - f x = f y + (-f) x := by simp [sub_eq_add_neg]
        _ ≤ K.supportFun f + K.supportFun (-f) :=
          add_le_add (K.apply_le_supportFun f hy) (K.apply_le_supportFun (-f) hx)
        _ = K.width f := (K.width_def f).symm
  · obtain ⟨x, hxf⟩ := K.exists_mem_supportFace f
    obtain ⟨y, hyf⟩ := K.exists_mem_supportFace (-f)
    obtain ⟨hx, hfx⟩ := ConvexBody.mem_supportFace.mp hxf
    obtain ⟨hy, hfy⟩ := ConvexBody.mem_supportFace.mp hyf
    have hval : K.width f = f x - f y := by
      rw [K.width_def f, ← hfx, ← hfy, neg_apply, sub_eq_add_neg]
    calc K.width f ≤ |K.width f| := le_abs_self _
      _ = |f x - f y| := by rw [hval]
      _ = dist ((ℝ ∙ u).starProjection x) ((ℝ ∙ u).starProjection y) := (hdist x y).symm
      _ ≤ Metric.diam (((ℝ ∙ u).starProjection : E → E) '' (K : Set E)) :=
        Metric.dist_le_diam_of_mem himg_bdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- A convex body `K` in a complete real inner product space has constant width `w` if and only if
for every unit vector `u`, the orthogonal projection of `K` onto `ℝ ∙ u` has diameter `w`. -/
theorem hasConstantWidth_iff_forall_unit_diam_starProjection {K : ConvexBody E} {w : ℝ} :
    K.HasConstantWidth w ↔
      ∀ u : E, ‖u‖ = 1 →
        Metric.diam (((ℝ ∙ u).starProjection : E → E) '' (K : Set E)) = w := by
  rw [ConvexBody.hasConstantWidth_iff]
  refine ⟨fun h u hu ↦ ?_, fun h f hf ↦ ?_⟩
  · rw [diam_starProjection_span_singleton K hu]
    exact h _ (by rw [LinearIsometryEquiv.norm_map, hu])
  · let u : E := (InnerProductSpace.toDual ℝ E).symm f
    have hu : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hf]
    have hfu : InnerProductSpace.toDual ℝ E u = f :=
      (InnerProductSpace.toDual ℝ E).apply_symm_apply f
    rw [← hfu, ← diam_starProjection_span_singleton K hu]
    exact h u hu

/-- A convex body `K` in a complete real inner product space has constant width `w` if and only if
for every nonzero vector `u`, the orthogonal projection of `K` onto the line `ℝ ∙ u` has diameter
`w`. -/
theorem hasConstantWidth_iff_forall_diam_starProjection {K : ConvexBody E} {w : ℝ} :
    K.HasConstantWidth w ↔
      ∀ u : E, u ≠ 0 →
        Metric.diam (((ℝ ∙ u).starProjection : E → E) '' (K : Set E)) = w := by
  rw [hasConstantWidth_iff_forall_unit_diam_starProjection]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ h u (fun h0 ↦ by simp [h0] at hu)⟩
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hspan : (ℝ ∙ u) = (ℝ ∙ e) := by
    symm
    exact Submodule.span_singleton_smul_eq (Units.mk0 ‖u‖⁻¹ (inv_ne_zero hpos.ne')).isUnit u
  have hproj : ((ℝ ∙ u).starProjection : E → E) = ((ℝ ∙ e).starProjection : E → E) := by
    ext x
    rw [Submodule.starProjection_singleton, Submodule.starProjection_unit_singleton ℝ he,
      real_inner_smul_left]
    simp only [e, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    congr 1
    rw [sq]
    field_simp [hpos.ne']
  rw [hproj]
  exact h e he

end LineProjection

end ConvexBody

/-! ### Positive and Negative Parts in `EuclideanSpace ℝ ι` -/

namespace EuclideanSpace

section PosNegPart

variable {ι : Type*}

/-- Coordinatewise positive part `v₊` of a vector `v : EuclideanSpace ℝ ι`, with `i`-th coordinate
`max (v.ofLp i) 0`. -/
def posPart (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ max (v.ofLp i) 0)

/-- Coordinatewise negative part `v₋` of a vector `v : EuclideanSpace ℝ ι`, with `i`-th coordinate
`max (-v.ofLp i) 0`. -/
def negPart (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ max (-v.ofLp i) 0)

/-- Definitional unfolding of `EuclideanSpace.posPart`. -/
theorem posPart_def (v : EuclideanSpace ℝ ι) :
    posPart v = WithLp.toLp 2 (fun i ↦ max (v.ofLp i) 0) :=
  rfl

/-- Definitional unfolding of `EuclideanSpace.negPart`. -/
theorem negPart_def (v : EuclideanSpace ℝ ι) :
    negPart v = WithLp.toLp 2 (fun i ↦ max (-v.ofLp i) 0) :=
  rfl

@[simp, grind =]
theorem posPart_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    (posPart v).ofLp i = max (v.ofLp i) 0 :=
  rfl

@[simp, grind =]
theorem negPart_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    (negPart v).ofLp i = max (-v.ofLp i) 0 :=
  rfl

/-- The positive part `posPart v` lies in the nonnegative orthant `ProperCone.nonnegOrthant ι`. -/
theorem posPart_mem_nonnegOrthant (v : EuclideanSpace ℝ ι) :
    posPart v ∈ ProperCone.nonnegOrthant ι :=
  fun i ↦ le_max_right (v.ofLp i) 0

/-- The negative part `negPart v` lies in the nonnegative orthant `ProperCone.nonnegOrthant ι`. -/
theorem negPart_mem_nonnegOrthant (v : EuclideanSpace ℝ ι) :
    negPart v ∈ ProperCone.nonnegOrthant ι :=
  fun i ↦ le_max_right (-v.ofLp i) 0

@[simp, grind =]
theorem posPart_zero : posPart (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem negPart_zero : negPart (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem posPart_neg (v : EuclideanSpace ℝ ι) : posPart (-v) = negPart v := by
  ext i
  simp

@[simp, grind =]
theorem negPart_neg (v : EuclideanSpace ℝ ι) : negPart (-v) = posPart v := by
  ext i
  simp

/-- Every vector `v : EuclideanSpace ℝ ι` decomposes as `posPart v - negPart v = v`. -/
@[simp, grind =]
theorem posPart_sub_negPart (v : EuclideanSpace ℝ ι) : posPart v - negPart v = v := by
  ext i
  simp only [PiLp.sub_apply, posPart_apply, negPart_apply]
  rcases le_total 0 (v.ofLp i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]

/-- If `v ∈ ProperCone.nonnegOrthant ι`, then `posPart v = v`. -/
theorem posPart_eq_self_of_mem_nonnegOrthant {v : EuclideanSpace ℝ ι}
    (hv : v ∈ ProperCone.nonnegOrthant ι) : posPart v = v := by
  ext i
  exact max_eq_left (ProperCone.mem_nonnegOrthant_iff.mp hv i)

/-- If `v ∈ ProperCone.nonnegOrthant ι`, then `negPart v = 0`. -/
theorem negPart_eq_zero_of_mem_nonnegOrthant {v : EuclideanSpace ℝ ι}
    (hv : v ∈ ProperCone.nonnegOrthant ι) : negPart v = 0 := by
  ext i
  exact max_eq_right (neg_nonpos.mpr (ProperCone.mem_nonnegOrthant_iff.mp hv i))

/-- `negPart v = 0` if and only if `v ∈ ProperCone.nonnegOrthant ι`. -/
theorem negPart_eq_zero_iff {v : EuclideanSpace ℝ ι} :
    negPart v = 0 ↔ v ∈ ProperCone.nonnegOrthant ι := by
  rw [ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun h i ↦ ?_, fun hv ↦ negPart_eq_zero_of_mem_nonnegOrthant hv⟩
  have hi : max (-v.ofLp i) 0 = 0 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) h
  have hle : -v.ofLp i ≤ 0 := (le_max_left (-v.ofLp i) 0).trans_eq hi
  linarith

/-- Orthogonality of the positive and negative parts: `⟪posPart v, negPart v⟫ = 0`. -/
@[simp, grind =]
theorem inner_posPart_negPart [Fintype ι] (v : EuclideanSpace ℝ ι) :
    inner ℝ (posPart v) (negPart v) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [posPart_apply, negPart_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rcases le_total 0 (v.ofLp i) with hi | hi
  · rw [max_eq_right (neg_nonpos.mpr hi), zero_mul]
  · rw [max_eq_right hi, mul_zero]

/-- Pythagorean norm identity `‖v‖ ^ 2 = ‖posPart v‖ ^ 2 + ‖negPart v‖ ^ 2`. -/
theorem norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ‖posPart v‖ ^ 2 + ‖negPart v‖ ^ 2 := by
  conv_lhs => rw [← posPart_sub_negPart v]
  rw [norm_sub_sq_real, inner_posPart_negPart, mul_zero, sub_zero]

/-- For `x, y ∈ ProperCone.nonnegOrthant ι`, `inner ℝ x y ≥ 0`. -/
theorem inner_nonneg_of_mem_nonnegOrthant [Fintype ι] {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ ProperCone.nonnegOrthant ι) (hy : y ∈ ProperCone.nonnegOrthant ι) :
    0 ≤ inner ℝ x y := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i)

/-- Uniqueness of the orthogonal nonnegative decomposition `v = x - y`: `x = posPart v` and
`y = negPart v` if and only if `v = x - y`, `x, y ∈ ProperCone.nonnegOrthant ι`, and
`inner ℝ x y = 0`. -/
theorem eq_posPart_and_negPart_iff [Fintype ι] {v x y : EuclideanSpace ℝ ι} :
    (x = posPart v ∧ y = negPart v) ↔
      v = x - y ∧ x ∈ ProperCone.nonnegOrthant ι ∧ y ∈ ProperCone.nonnegOrthant ι ∧
        inner ℝ x y = 0 := by
  refine ⟨?_, fun ⟨hv, hx, hy, horth⟩ ↦ ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(posPart_sub_negPart v).symm, posPart_mem_nonnegOrthant v, negPart_mem_nonnegOrthant v,
      inner_posPart_negPart v⟩
  · rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, RCLike.conj_to_real] at horth
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hy i) (hx i))] at horth
    refine ⟨?_, ?_⟩ <;> ext i
    · have hprod : y.ofLp i * x.ofLp i = 0 := horth i (Finset.mem_univ i)
      have hvi : v.ofLp i = x.ofLp i - y.ofLp i :=
        congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i) hv
      simp only [posPart_apply, hvi]
      rcases mul_eq_zero.mp hprod with hy0 | hx0
      · rw [hy0, sub_zero, max_eq_left (hx i)]
      · rw [hx0, zero_sub, max_eq_right (neg_nonpos.mpr (hy i))]
    · have hprod : y.ofLp i * x.ofLp i = 0 := horth i (Finset.mem_univ i)
      have hvi : v.ofLp i = x.ofLp i - y.ofLp i :=
        congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i) hv
      simp only [negPart_apply, hvi, neg_sub]
      rcases mul_eq_zero.mp hprod with hy0 | hx0
      · rw [hy0, zero_sub, max_eq_right (neg_nonpos.mpr (hx i))]
      · rw [hx0, sub_zero, max_eq_left (hy i)]

end PosNegPart

end EuclideanSpace

/-! ### The Planar Set `A` and Reflected Set `A'` -/

namespace Real

/-- The planar circular-arc region `A := {(a, b) ∈ ℝ²₊ : a² + (b + √2)² ≤ 4}` from Section 2. -/
def subQuadSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + (p.2 + √2) ^ 2 ≤ 4}

/-- Reflection `A' := {(x, y) ∈ ℝ² : (-y, -x) ∈ A}` of `subQuadSet` across the line `y = -x`. -/
def reflectedSubQuadSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (-p.2, -p.1) ∈ subQuadSet}

/-- Definitional unfolding of `Real.subQuadSet`. -/
theorem subQuadSet_def :
    subQuadSet = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + (p.2 + √2) ^ 2 ≤ 4} :=
  rfl

@[simp, grind =]
theorem mem_subQuadSet {p : ℝ × ℝ} :
    p ∈ subQuadSet ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + (p.2 + √2) ^ 2 ≤ 4 :=
  Iff.rfl

/-- Definitional unfolding of `Real.reflectedSubQuadSet`. -/
theorem reflectedSubQuadSet_def :
    reflectedSubQuadSet = {p : ℝ × ℝ | (-p.2, -p.1) ∈ subQuadSet} :=
  rfl

@[simp, grind =]
theorem mem_reflectedSubQuadSet {p : ℝ × ℝ} :
    p ∈ reflectedSubQuadSet ↔ 0 ≤ -p.2 ∧ 0 ≤ -p.1 ∧ (-p.2) ^ 2 + (-p.1 + √2) ^ 2 ≤ 4 :=
  Iff.rfl

/-- `Real.subQuadSet` is closed in `ℝ × ℝ`. -/
theorem isClosed_subQuadSet : IsClosed subQuadSet := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + (p.2 + √2) ^ 2 ≤ 4} :=
    isClosed_le ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2))
      continuous_const
  exact h1.inter (h2.inter h3)

/-- Every `(a, b) ∈ Real.subQuadSet` satisfies `a ≤ √2`. -/
theorem mem_subQuadSet_fst_le_sqrt_two {p : ℝ × ℝ} (hp : p ∈ subQuadSet) : p.1 ≤ √2 := by
  rcases mem_subQuadSet.mp hp with ⟨_, hp2, hsq⟩
  have hsqrt_pos : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hb_sq : 2 ≤ (p.2 + √2) ^ 2 := by
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [mul_nonneg hp2 hsqrt_pos]
  have ha_sq : p.1 ^ 2 ≤ (√2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [sq_nonneg (p.1 - √2)]

/-- Every `(a, b) ∈ Real.subQuadSet` satisfies `b ≤ 2 - √2`. -/
theorem mem_subQuadSet_snd_le_two_sub_sqrt_two {p : ℝ × ℝ} (hp : p ∈ subQuadSet) :
    p.2 ≤ 2 - √2 := by
  rcases mem_subQuadSet.mp hp with ⟨_, hp2, hsq⟩
  have hb_sq : (p.2 + √2) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg p.1]
  have hpos : 0 ≤ p.2 + √2 := add_nonneg hp2 (Real.sqrt_nonneg 2)
  have hle : p.2 + √2 ≤ 2 := by nlinarith
  linarith

/-- `Real.subQuadSet` is compact in `ℝ × ℝ`. -/
theorem isCompact_subQuadSet : IsCompact subQuadSet := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := √2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 - √2)) |>.of_isClosed_subset isClosed_subQuadSet ?_
  intro p hp
  exact ⟨⟨hp.1, mem_subQuadSet_fst_le_sqrt_two hp⟩,
    ⟨hp.2.1, mem_subQuadSet_snd_le_two_sub_sqrt_two hp⟩⟩

/-- `Real.subQuadSet` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_subQuadSet : MeasurableSet subQuadSet :=
  isClosed_subQuadSet.measurableSet

/-- The origin `(0, 0)` belongs to `Real.subQuadSet`. -/
theorem zero_mem_subQuadSet : ((0 : ℝ), (0 : ℝ)) ∈ subQuadSet := by
  rw [mem_subQuadSet]
  refine ⟨le_rfl, le_rfl, ?_⟩
  rw [zero_add, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Sharp cross-sum bound for `p, q ∈ Real.subQuadSet`:
`(p.1 + q.2) ^ 2 + (p.2 + q.1) ^ 2 ≤ 4`. -/
theorem subQuadSet_cross_norm_sq_le_four {p q : ℝ × ℝ}
    (hp : p ∈ subQuadSet) (hq : q ∈ subQuadSet) :
    (p.1 + q.2) ^ 2 + (p.2 + q.1) ^ 2 ≤ 4 := by
  have hp1_le : p.1 ≤ √2 := mem_subQuadSet_fst_le_sqrt_two hp
  have hq1_le : q.1 ≤ √2 := mem_subQuadSet_fst_le_sqrt_two hq
  rcases mem_subQuadSet.mp hp with ⟨_, hp2, hpsq⟩
  rcases mem_subQuadSet.mp hq with ⟨_, hq2, hqsq⟩
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_expand : p.1 ^ 2 + p.2 ^ 2 + 2 * √2 * p.2 ≤ 2 := by
    nlinarith [hpsq, h2]
  have hq_expand : q.1 ^ 2 + q.2 ^ 2 + 2 * √2 * q.2 ≤ 2 := by
    nlinarith [hqsq, h2]
  have hcross1 : (p.1 - √2) * q.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp1_le) hq2
  have hcross2 : (q.1 - √2) * p.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq1_le) hp2
  nlinarith

/-- Squared Euclidean distance between any `p ∈ Real.subQuadSet` and any
`r ∈ Real.reflectedSubQuadSet` is at most `4`. -/
theorem subQuadSet_dist_sq_reflectedSubQuadSet_le_four {p r : ℝ × ℝ}
    (hp : p ∈ subQuadSet) (hr : r ∈ reflectedSubQuadSet) :
    (p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2 ≤ 4 := by
  have hq : (-r.2, -r.1) ∈ subQuadSet := hr
  have h := subQuadSet_cross_norm_sq_le_four hp hq
  simpa only [sub_eq_add_neg] using h

end Real

/-! ### Construction of `S`, `L`, `M`, `\widetilde{M}`, and Constant Width `2` -/

namespace EuclideanSpace

section Construction

/-- The positive-orthant unit sphere `S := Sⁿ⁻¹ ∩ ℝⁿ₊` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def posUnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1 ∩ (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `EuclideanSpace.posUnitSphere`. -/
theorem posUnitSphere_def (n : ℕ) :
    posUnitSphere n =
      Metric.sphere 0 1 ∩ (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

@[simp, grind =]
theorem mem_posUnitSphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posUnitSphere n ↔ ‖x‖ = 1 ∧ x ∈ ProperCone.nonnegOrthant (Fin n) := by
  rw [posUnitSphere_def, Set.mem_inter_iff, mem_sphere_zero_iff_norm, SetLike.mem_coe]

/-- The spherical generator `L := (√2 • S) ∪ ((√2 - 2) • S)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def constWidthGen (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ((√2 : ℝ) • posUnitSphere n) ∪ (((√2 - 2 : ℝ)) • posUnitSphere n)

/-- Definitional unfolding of `EuclideanSpace.constWidthGen`. -/
theorem constWidthGen_def (n : ℕ) :
    constWidthGen n = ((√2 : ℝ) • posUnitSphere n) ∪ (((√2 - 2 : ℝ)) • posUnitSphere n) :=
  rfl

@[simp, grind =]
theorem mem_constWidthGen {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constWidthGen n ↔
      x ∈ (√2 : ℝ) • posUnitSphere n ∨ x ∈ (√2 - 2 : ℝ) • posUnitSphere n :=
  Iff.rfl

/-- The constant-width set `M := ⋂_{x ∈ L} (x + 2 Bⁿ)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def constWidthSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ x ∈ constWidthGen n, Metric.closedBall x 2

/-- Definitional unfolding of `EuclideanSpace.constWidthSet`. -/
theorem constWidthSet_def (n : ℕ) :
    constWidthSet n = ⋂ x ∈ constWidthGen n, Metric.closedBall x 2 :=
  rfl

@[simp, grind =]
theorem mem_constWidthSet {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ constWidthSet n ↔ ∀ x ∈ constWidthGen n, dist v x ≤ 2 := by
  simp [constWidthSet_def]

/-- The parametric representation `\widetilde{M} := {v - w : v, w ∈ ℝⁿ₊, (‖v‖, ‖w‖) ∈ A}`. -/
def altConstWidthSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∃ v ∈ ProperCone.nonnegOrthant (Fin n), ∃ w ∈ ProperCone.nonnegOrthant (Fin n),
    (‖v‖, ‖w‖) ∈ Real.subQuadSet ∧ u = v - w}

/-- Definitional unfolding of `EuclideanSpace.altConstWidthSet`. -/
theorem altConstWidthSet_def (n : ℕ) :
    altConstWidthSet n =
      {u | ∃ v ∈ ProperCone.nonnegOrthant (Fin n), ∃ w ∈ ProperCone.nonnegOrthant (Fin n),
        (‖v‖, ‖w‖) ∈ Real.subQuadSet ∧ u = v - w} :=
  rfl

@[simp, grind =]
theorem mem_altConstWidthSet {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ altConstWidthSet n ↔
      ∃ v ∈ ProperCone.nonnegOrthant (Fin n), ∃ w ∈ ProperCone.nonnegOrthant (Fin n),
        (‖v‖, ‖w‖) ∈ Real.subQuadSet ∧ u = v - w :=
  Iff.rfl

private lemma unit_mem_posUnitSphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProperCone.nonnegOrthant (Fin n)) (hne : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ posUnitSphere n := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
  rw [mem_posUnitSphere]
  refine ⟨?_, (ProperCone.nonnegOrthant (Fin n)).smul_mem hx (inv_nonneg.mpr hpos.le)⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Claim 2: for every `n : ℕ` and every `v ∈ constWidthSet n`, the pair of
norms `(‖posPart v‖, ‖negPart v‖)` belongs to `Real.subQuadSet`. -/
theorem mem_subQuadSet_of_mem_constWidthSet {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ constWidthSet n) :
    (‖posPart v‖, ‖negPart v‖) ∈ Real.subQuadSet := by
  by_cases hv0 : v = 0
  · subst hv0
    simpa using Real.zero_mem_subQuadSet
  by_cases hneg : negPart v = 0
  · have hv_orth : v ∈ ProperCone.nonnegOrthant (Fin n) := negPart_eq_zero_iff.mp hneg
    have hpos_eq : posPart v = v := posPart_eq_self_of_mem_nonnegOrthant hv_orth
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ posUnitSphere n := unit_mem_posUnitSphere hv_orth hv0
    have hxL : (√2 - 2 : ℝ) • u ∈ constWidthGen n :=
      Or.inr ⟨u, hu, rfl⟩
    have hdist : dist v ((√2 - 2 : ℝ) • u) ≤ 2 := mem_constWidthSet.mp hv _ hxL
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hvu : v = ‖v‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    have hsub : v - (√2 - 2 : ℝ) • u = (‖v‖ + 2 - √2) • u := by
      conv_lhs => rw [hvu]
      rw [← sub_smul]
      congr 1
      ring
    have hsqrt_lt_two : √2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hcoeff_nonneg : 0 ≤ ‖v‖ + 2 - √2 := by linarith
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hcoeff_nonneg,
      (mem_posUnitSphere.mp hu).1, mul_one] at hdist
    have hv_le : ‖v‖ ≤ √2 := by linarith
    rw [hpos_eq, hneg, norm_zero, Real.mem_subQuadSet]
    refine ⟨norm_nonneg v, le_rfl, ?_⟩
    have hsq_le : ‖v‖ ^ 2 ≤ 2 := by
      calc ‖v‖ ^ 2 ≤ (√2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv_le
        _ = 2 := Real.sq_sqrt (by norm_num)
    rw [zero_add, Real.sq_sqrt (by norm_num)]
    linarith
  · let u := ‖negPart v‖⁻¹ • negPart v
    have hu : u ∈ posUnitSphere n :=
      unit_mem_posUnitSphere (negPart_mem_nonnegOrthant v) hneg
    have hxL : (√2 : ℝ) • u ∈ constWidthGen n := Or.inl ⟨u, hu, rfl⟩
    have hdist : dist v ((√2 : ℝ) • u) ≤ 2 := mem_constWidthSet.mp hv _ hxL
    have hneg_pos : 0 < ‖negPart v‖ := norm_pos_iff.mpr hneg
    have hnegu : negPart v = ‖negPart v‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hneg_pos.ne']
    have hsub : v - (√2 : ℝ) • u = posPart v - (‖negPart v‖ + √2) • u := by
      conv_lhs => rw [← posPart_sub_negPart v, hnegu]
      rw [sub_sub, ← add_smul]
    have horth : inner ℝ (posPart v) ((‖negPart v‖ + √2) • u) = 0 := by
      simp only [u, real_inner_smul_right, inner_posPart_negPart, mul_zero]
    have hsq : ‖v - (√2 : ℝ) • u‖ ^ 2 = ‖posPart v‖ ^ 2 + (‖negPart v‖ + √2) ^ 2 := by
      rw [hsub, norm_sub_sq_real, horth, mul_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg (by positivity), (mem_posUnitSphere.mp hu).1, mul_one]
    have hdist_sq : ‖v - (√2 : ℝ) • u‖ ^ 2 ≤ 4 := by
      rw [← dist_eq_norm]
      nlinarith [dist_nonneg (x := v) (y := (√2 : ℝ) • u)]
    rw [Real.mem_subQuadSet]
    exact ⟨norm_nonneg _, norm_nonneg _, hsq ▸ hdist_sq⟩

/-- Every pair of points in `altConstWidthSet n` has distance at most `2`. -/
theorem dist_le_two_of_mem_altConstWidthSet {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ altConstWidthSet n) (hy : y ∈ altConstWidthSet n) :
    dist x y ≤ 2 := by
  rcases mem_altConstWidthSet.mp hx with ⟨v₁, hv₁, w₁, hw₁, hp₁, rfl⟩
  rcases mem_altConstWidthSet.mp hy with ⟨v₂, hv₂, w₂, hw₂, hp₂, rfl⟩
  have hnonneg : 0 ≤ inner ℝ (v₁ + w₂) (v₂ + w₁) :=
    inner_nonneg_of_mem_nonnegOrthant
      ((ProperCone.nonnegOrthant (Fin n)).add_mem hv₁ hw₂)
      ((ProperCone.nonnegOrthant (Fin n)).add_mem hv₂ hw₁)
  have hrearr : (v₁ - w₁) - (v₂ - w₂) = (v₁ + w₂) - (v₂ + w₁) := by abel
  have hsq : dist (v₁ - w₁) (v₂ - w₂) ^ 2 ≤ 4 := by
    rw [dist_eq_norm, hrearr, norm_sub_sq_real]
    have h1 : ‖v₁ + w₂‖ ^ 2 ≤ (‖v₁‖ + ‖w₂‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (v₁ + w₂), norm_nonneg v₁, norm_nonneg w₂])
        (norm_add_le v₁ w₂)
    have h2 : ‖v₂ + w₁‖ ^ 2 ≤ (‖v₂‖ + ‖w₁‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (v₂ + w₁), norm_nonneg v₂, norm_nonneg w₁])
        (norm_add_le v₂ w₁)
    have hcross := Real.subQuadSet_cross_norm_sq_le_four hp₁ hp₂
    linarith
  nlinarith [dist_nonneg (x := v₁ - w₁) (y := v₂ - w₂)]

private lemma constWidthGen_subset_altConstWidthSet (n : ℕ) :
    constWidthGen n ⊆ altConstWidthSet n := by
  rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
  · rcases mem_posUnitSphere.mp hu with ⟨hu_norm, hu_orth⟩
    refine ⟨(√2 : ℝ) • u, (ProperCone.nonnegOrthant (Fin n)).smul_mem hu_orth (Real.sqrt_nonneg 2),
      0, (ProperCone.nonnegOrthant (Fin n)).zero_mem, ?_, by simp⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hu_norm, mul_one, norm_zero,
      Real.mem_subQuadSet]
    refine ⟨Real.sqrt_nonneg 2, le_rfl, ?_⟩
    rw [zero_add, Real.sq_sqrt (by norm_num)]
    norm_num
  · rcases mem_posUnitSphere.mp hu with ⟨hu_norm, hu_orth⟩
    have hsqrt_lt_two : √2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : 0 ≤ 2 - √2 := sub_nonneg.mpr hsqrt_lt_two
    refine ⟨0, (ProperCone.nonnegOrthant (Fin n)).zero_mem,
      (2 - √2 : ℝ) • u, (ProperCone.nonnegOrthant (Fin n)).smul_mem hu_orth hpos, ?_, ?_⟩
    · rw [norm_zero, norm_smul, Real.norm_of_nonneg hpos, hu_norm, mul_one, Real.mem_subQuadSet]
      refine ⟨le_rfl, hpos, ?_⟩
      ring_nf
      norm_num
    · rw [zero_sub, ← neg_smul, neg_sub]

/-- Claim 3, first part: `constWidthSet n = altConstWidthSet n` for
all `n : ℕ`. -/
theorem constWidthSet_eq_altConstWidthSet (n : ℕ) :
    constWidthSet n = altConstWidthSet n := by
  refine Subset.antisymm (fun v hv ↦ ?_) (fun u hu ↦ mem_constWidthSet.mpr fun x hx ↦
    dist_le_two_of_mem_altConstWidthSet hu (constWidthGen_subset_altConstWidthSet n hx))
  exact ⟨posPart v, posPart_mem_nonnegOrthant v, negPart v, negPart_mem_nonnegOrthant v,
    mem_subQuadSet_of_mem_constWidthSet hv, (posPart_sub_negPart v).symm⟩

/-- Characterization of membership in `constWidthSet n`: `v ∈ constWidthSet n` if and only if
`(‖posPart v‖, ‖negPart v‖) ∈ Real.subQuadSet`. -/
theorem mem_constWidthSet_iff_mem_subQuadSet {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ constWidthSet n ↔ (‖posPart v‖, ‖negPart v‖) ∈ Real.subQuadSet := by
  refine ⟨mem_subQuadSet_of_mem_constWidthSet, fun h ↦ ?_⟩
  rw [constWidthSet_eq_altConstWidthSet]
  exact ⟨posPart v, posPart_mem_nonnegOrthant v, negPart v, negPart_mem_nonnegOrthant v,
    h, (posPart_sub_negPart v).symm⟩

/-- `constWidthSet n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_constWidthSet (n : ℕ) : Convex ℝ (constWidthSet n) :=
  convex_iInter fun x ↦ convex_iInter fun _ ↦ convex_closedBall x 2

/-- `constWidthSet n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_constWidthSet (n : ℕ) : IsClosed (constWidthSet n) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall

/-- The origin belongs to `constWidthSet n`. -/
theorem zero_mem_constWidthSet (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ constWidthSet n := by
  rw [mem_constWidthSet_iff_mem_subQuadSet]
  simpa using Real.zero_mem_subQuadSet

/-- `constWidthSet n` is bounded (specifically contained in `Metric.closedBall 0 2`). -/
theorem isBounded_constWidthSet (n : ℕ) :
    Bornology.IsBounded (constWidthSet n) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2)).subset
    fun v hv ↦ ?_
  rw [constWidthSet_eq_altConstWidthSet] at hv
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ altConstWidthSet n := by
    rw [← constWidthSet_eq_altConstWidthSet]
    exact zero_mem_constWidthSet n
  exact Metric.mem_closedBall.mpr (dist_le_two_of_mem_altConstWidthSet hv h0)

/-- `constWidthSet n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_constWidthSet (n : ℕ) : IsCompact (constWidthSet n) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).of_isClosed_subset
    (isClosed_constWidthSet n) fun v hv ↦ by
      rw [constWidthSet_eq_altConstWidthSet] at hv
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ altConstWidthSet n := by
        rw [← constWidthSet_eq_altConstWidthSet]
        exact zero_mem_constWidthSet n
      exact Metric.mem_closedBall.mpr (dist_le_two_of_mem_altConstWidthSet hv h0)

/-- Intersection of `constWidthSet n` with the nonnegative orthant (`main.tex:266`):
`M ∩ ℝⁿ₊ = √2 Bⁿ ∩ ℝⁿ₊`. -/
theorem constWidthSet_inter_nonnegOrthant (n : ℕ) :
    constWidthSet n ∩ (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.closedBall 0 √2 ∩
        (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_constWidthSet_iff_mem_subQuadSet,
    mem_closedBall_zero_iff]
  refine ⟨fun ⟨hvA, hv⟩ ↦ ⟨?_, hv⟩, fun ⟨hnorm, hv⟩ ↦ ⟨?_, hv⟩⟩
  · rw [posPart_eq_self_of_mem_nonnegOrthant hv] at hvA
    exact Real.mem_subQuadSet_fst_le_sqrt_two hvA
  · rw [posPart_eq_self_of_mem_nonnegOrthant hv, negPart_eq_zero_of_mem_nonnegOrthant hv,
      norm_zero, Real.mem_subQuadSet]
    refine ⟨norm_nonneg v, le_rfl, ?_⟩
    have hsq : ‖v‖ ^ 2 ≤ 2 := by
      calc ‖v‖ ^ 2 ≤ (√2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hnorm
        _ = 2 := Real.sq_sqrt (by norm_num)
    rw [zero_add, Real.sq_sqrt (by norm_num)]
    linarith

/-- Intersection of `constWidthSet n` with the nonpositive orthant (`main.tex:266`):
`M ∩ (-ℝⁿ₊) = (2 - √2) Bⁿ ∩ (-ℝⁿ₊)`. -/
theorem constWidthSet_inter_neg_nonnegOrthant (n : ℕ) :
    constWidthSet n ∩ -(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.closedBall 0 (2 - √2) ∩
        -(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_neg, SetLike.mem_coe, mem_constWidthSet_iff_mem_subQuadSet,
    mem_closedBall_zero_iff]
  refine ⟨fun ⟨hvA, hnv⟩ ↦ ⟨?_, hnv⟩, fun ⟨hnorm, hnv⟩ ↦ ⟨?_, hnv⟩⟩
  · have hneg_eq : negPart v = -v := by
      rw [← posPart_neg]
      exact posPart_eq_self_of_mem_nonnegOrthant hnv
    rw [hneg_eq, norm_neg] at hvA
    exact Real.mem_subQuadSet_snd_le_two_sub_sqrt_two hvA
  · have hpos_eq : posPart v = 0 := by
      rw [← negPart_neg]
      exact negPart_eq_zero_of_mem_nonnegOrthant hnv
    have hneg_eq : negPart v = -v := by
      rw [← posPart_neg]
      exact posPart_eq_self_of_mem_nonnegOrthant hnv
    rw [hpos_eq, hneg_eq, norm_zero, norm_neg, Real.mem_subQuadSet]
    refine ⟨le_rfl, norm_nonneg v, ?_⟩
    have hsum : ‖v‖ + √2 ≤ 2 := by linarith
    have hpos_sum : 0 ≤ ‖v‖ + √2 := add_nonneg (norm_nonneg v) (Real.sqrt_nonneg 2)
    have hsq : (‖v‖ + √2) ^ 2 ≤ 2 ^ 2 :=
      sq_le_sq' (by linarith) hsum
    linarith

end Construction

end EuclideanSpace

/-! ### The Bundled Convex Body `constWidthBody`, Constant Width `2`, and Non-Ball Property -/

namespace ConvexBody

/-- The Arman–Bondarenko–Nazarov–Prymak–Radchenko convex body `M ⊆ ℝⁿ` bundled as a
`ConvexBody (EuclideanSpace ℝ (Fin n))` for every `n : ℕ`. -/
noncomputable def constWidthBody (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := EuclideanSpace.constWidthSet n
  convex' := EuclideanSpace.convex_constWidthSet n
  isCompact' := EuclideanSpace.isCompact_constWidthSet n
  nonempty' := ⟨0, EuclideanSpace.zero_mem_constWidthSet n⟩

/-- Definitional unfolding of `ConvexBody.constWidthBody`. -/
theorem constWidthBody_def (n : ℕ) :
    constWidthBody n =
      ⟨EuclideanSpace.constWidthSet n, EuclideanSpace.convex_constWidthSet n,
        EuclideanSpace.isCompact_constWidthSet n,
        ⟨0, EuclideanSpace.zero_mem_constWidthSet n⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_constWidthBody (n : ℕ) :
    (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) = EuclideanSpace.constWidthSet n :=
  rfl

@[simp, grind =]
theorem mem_constWidthBody {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constWidthBody n ↔ x ∈ EuclideanSpace.constWidthSet n :=
  Iff.rfl

private lemma two_le_width_constWidthBody_of_le {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : ‖θ‖ = 1) (hle : ‖EuclideanSpace.posPart θ‖ ≤ ‖EuclideanSpace.negPart θ‖) :
    2 ≤ (constWidthBody n).width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) θ) := by
  let θp := EuclideanSpace.posPart θ
  let θm := EuclideanSpace.negPart θ
  have hnorm_sq : ‖θp‖ ^ 2 + ‖θm‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq θ, hθ, one_pow]
  have hθm_sq : (1 : ℝ) / 2 ≤ ‖θm‖ ^ 2 := by
    have hle_sq : ‖θp‖ ^ 2 ≤ ‖θm‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg θp, norm_nonneg θm]) hle
    linarith
  have hθm_pos : 0 < ‖θm‖ := by
    by_contra h0
    have hzero : ‖θm‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg θm)
    rw [hzero] at hθm_sq
    norm_num at hθm_sq
  have hθm_ne : θm ≠ 0 := norm_ne_zero_iff.mp hθm_pos.ne'
  have htwo_θm : √2 ≤ 2 * ‖θm‖ := by
    have hsq : (√2) ^ 2 ≤ (2 * ‖θm‖) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  let u := ‖θm‖⁻¹ • θm
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθm_pos.le), inv_mul_cancel₀ hθm_pos.ne']
  have hu_orth : u ∈ ProperCone.nonnegOrthant (Fin n) :=
    (ProperCone.nonnegOrthant (Fin n)).smul_mem (EuclideanSpace.negPart_mem_nonnegOrthant θ)
      (inv_nonneg.mpr hθm_pos.le)
  let x₁ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • θp - (2 * ‖θm‖ - √2) • u
  let x₂ : EuclideanSpace ℝ (Fin n) := (√2 : ℝ) • u
  have hx₁_mem : x₁ ∈ constWidthBody n := by
    rw [mem_constWidthBody, EuclideanSpace.constWidthSet_eq_altConstWidthSet,
      EuclideanSpace.mem_altConstWidthSet]
    refine ⟨(2 : ℝ) • θp,
      (ProperCone.nonnegOrthant (Fin n)).smul_mem (EuclideanSpace.posPart_mem_nonnegOrthant θ)
        zero_le_two,
      (2 * ‖θm‖ - √2) • u,
      (ProperCone.nonnegOrthant (Fin n)).smul_mem hu_orth (sub_nonneg.mpr htwo_θm), ?_, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr htwo_θm), hu_norm, mul_one, Real.mem_subQuadSet]
    refine ⟨by positivity, sub_nonneg.mpr htwo_θm, ?_⟩
    rw [sub_add_cancel]
    nlinarith
  have hx₂_mem : x₂ ∈ constWidthBody n := by
    rw [mem_constWidthBody]
    have hx₂L : x₂ ∈ EuclideanSpace.constWidthGen n :=
      Or.inl ⟨u, EuclideanSpace.mem_posUnitSphere.mpr ⟨hu_norm, hu_orth⟩, rfl⟩
    rw [EuclideanSpace.constWidthSet_eq_altConstWidthSet]
    exact EuclideanSpace.constWidthGen_subset_altConstWidthSet n hx₂L
  have hθm_eq : θm = ‖θm‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hθm_pos.ne']
  have hdiff : x₁ - x₂ = (2 : ℝ) • θ := by
    dsimp only [x₁, x₂]
    rw [sub_sub, ← add_smul, sub_add_cancel, ← smul_assoc, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ hθm_pos.ne', mul_one, ← smul_sub]
    change (2 : ℝ) • (EuclideanSpace.posPart θ - EuclideanSpace.negPart θ) = (2 : ℝ) • θ
    rw [EuclideanSpace.posPart_sub_negPart]
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) θ
  have hf_diff : f (x₁ - x₂) = 2 := by
    rw [hdiff, map_smul, smul_eq_mul]
    simp only [f, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hθ, one_pow,
      mul_one]
  calc (2 : ℝ) = f (x₁ - x₂) := hf_diff.symm
    _ = f x₁ + (-f) x₂ := by simp [sub_eq_add_neg]
    _ ≤ (constWidthBody n).supportFun f + (constWidthBody n).supportFun (-f) :=
      add_le_add ((constWidthBody n).apply_le_supportFun f hx₁_mem)
        ((constWidthBody n).apply_le_supportFun (-f) hx₂_mem)
    _ = (constWidthBody n).width f := ((constWidthBody n).width_def f).symm

/-- Claim 3, second part: for every `n : ℕ`, `constWidthBody n` has
constant width `2` (vacuously at `n = 0`, where no unit dual functional exists). -/
theorem hasConstantWidth_constWidthBody (n : ℕ) :
    (constWidthBody n).HasConstantWidth 2 := by
  have hdiam_le : Metric.diam (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_two fun x hx y hy ↦ ?_
    rw [coe_constWidthBody, EuclideanSpace.constWidthSet_eq_altConstWidthSet] at hx hy
    exact EuclideanSpace.dist_le_two_of_mem_altConstWidthSet hx hy
  rw [ConvexBody.hasConstantWidth_iff]
  intro f hf
  let θ : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hθ : ‖θ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hf]
  have hf_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) θ = f :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply f
  have hle_two : (constWidthBody n).width f ≤ 2 := by
    calc (constWidthBody n).width f
        = Metric.diam (((ℝ ∙ θ).starProjection : _ → _) '' (constWidthBody n : Set _)) := by
          rw [← hf_eq, (diam_starProjection_span_singleton (constWidthBody n) hθ).symm]
      _ ≤ Metric.diam (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) := by
          refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [dist_eq_norm, ← map_sub]
          exact ((ℝ ∙ θ).norm_starProjection_apply_le (x - y)).trans
            (by
              rw [← dist_eq_norm]
              exact Metric.dist_le_diam_of_mem (constWidthBody n).isBounded hx hy)
      _ ≤ 2 := hdiam_le
  have hge_two : 2 ≤ (constWidthBody n).width f := by
    rcases le_total ‖EuclideanSpace.posPart θ‖ ‖EuclideanSpace.negPart θ‖ with hle | hle
    · rw [← hf_eq]
      exact two_le_width_constWidthBody_of_le hθ hle
    · have hle' : ‖EuclideanSpace.posPart (-θ)‖ ≤ ‖EuclideanSpace.negPart (-θ)‖ := by
        simpa using hle
      have hneg := two_le_width_constWidthBody_of_le (by simpa using hθ) hle'
      rwa [map_neg, ConvexBody.width_neg, hf_eq] at hneg
  exact le_antisymm hle_two hge_two

/-- For every `n ≥ 1`, the metric diameter of `constWidthBody n` equals `2`. -/
theorem diam_constWidthBody (n : ℕ) [NeZero n] :
    Metric.diam (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) = 2 := by
  have hle : Metric.diam (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_two fun x hx y hy ↦ ?_
    rw [coe_constWidthBody, EuclideanSpace.constWidthSet_eq_altConstWidthSet] at hx hy
    exact EuclideanSpace.dist_le_two_of_mem_altConstWidthSet hx hy
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) e₀
  have hf₀ : f₀ ∈ Metric.closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, he₀]
  have hw₀ : (constWidthBody n).width f₀ = 2 :=
    (ConvexBody.hasConstantWidth_iff.mp (hasConstantWidth_constWidthBody n)) f₀
      (by rw [LinearIsometryEquiv.norm_map, he₀])
  refine le_antisymm hle ?_
  rw [ConvexBody.diam_coe_eq_sSup_closedBall_width]
  have hbdd : BddAbove ((constWidthBody n).width ''
      Metric.closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) 1) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, hxg⟩ := (constWidthBody n).exists_mem_supportFace g
    obtain ⟨y, hyg⟩ := (constWidthBody n).exists_mem_supportFace (-g)
    obtain ⟨hx, hgx⟩ := ConvexBody.mem_supportFace.mp hxg
    obtain ⟨hy, hgy⟩ := ConvexBody.mem_supportFace.mp hyg
    rw [ConvexBody.width_def, ← hgx, ← hgy, neg_apply, ← sub_eq_add_neg, ← map_sub]
    calc g (x - y) ≤ ‖g (x - y)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖x - y‖ := g.le_opNorm (x - y)
      _ ≤ 1 * 2 := mul_le_mul (mem_closedBall_zero_iff.mp hg)
          (by
            rw [← dist_eq_norm]
            exact (Metric.dist_le_diam_of_mem (constWidthBody n).isBounded hx hy).trans hle)
          (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  exact hw₀ ▸ le_csSup hbdd ⟨f₀, hf₀, rfl⟩

/-- Boundary dimension `n = 0`: `constWidthBody 0` has constant width `0` (vacuously on unit
functionals, since `StrongDual ℝ (EuclideanSpace ℝ (Fin 0))` is subsingleton). -/
theorem hasConstantWidth_constWidthBody_zero :
    (constWidthBody 0).HasConstantWidth 0 := by
  rw [ConvexBody.hasConstantWidth_iff]
  intro f hf
  have hf0 : f = 0 := Subsingleton.elim f 0
  rw [hf0, norm_zero] at hf
  exact absurd hf zero_ne_one

private lemma axis_pos_mem_constWidthBody {n : ℕ} (i : Fin n) :
    (√2 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ constWidthBody n := by
  have hu : EuclideanSpace.single i (1 : ℝ) ∈ EuclideanSpace.posUnitSphere n := by
    rw [EuclideanSpace.mem_posUnitSphere]
    refine ⟨by simp [PiLp.norm_single], fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  have hxL : (√2 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ EuclideanSpace.constWidthGen n :=
    Or.inl ⟨_, hu, rfl⟩
  rw [mem_constWidthBody, EuclideanSpace.constWidthSet_eq_altConstWidthSet]
  exact EuclideanSpace.constWidthGen_subset_altConstWidthSet n hxL

private lemma axis_neg_mem_constWidthBody {n : ℕ} (i : Fin n) :
    ((√2 - 2 : ℝ)) • EuclideanSpace.single i (1 : ℝ) ∈ constWidthBody n := by
  have hu : EuclideanSpace.single i (1 : ℝ) ∈ EuclideanSpace.posUnitSphere n := by
    rw [EuclideanSpace.mem_posUnitSphere]
    refine ⟨by simp [PiLp.norm_single], fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  have hxL : (√2 - 2 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ EuclideanSpace.constWidthGen n :=
    Or.inr ⟨_, hu, rfl⟩
  rw [mem_constWidthBody, EuclideanSpace.constWidthSet_eq_altConstWidthSet]
  exact EuclideanSpace.constWidthGen_subset_altConstWidthSet n hxL

/-- Non-ball theorem (`main.tex:339`): for every `n ≥ 2`, `constWidthBody n` is distinct from every
Euclidean closed ball `Metric.closedBall c r` in `EuclideanSpace ℝ (Fin n)`. -/
theorem constWidthBody_coe_ne_closedBall {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) ≠ Metric.closedBall c r := by
  intro heq
  have : NeZero n := ⟨by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hr_nonneg : 0 ≤ r := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall c r :=
      heq ▸ EuclideanSpace.zero_mem_constWidthSet n
    exact dist_nonneg.trans (Metric.mem_closedBall.mp h0)
  have hr_le_one : r ≤ 1 := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hx : c + r • e₀ ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
    have hy : c - r • e₀ ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
    have hdist : dist (c + r • e₀) (c - r • e₀) ≤ 2 := by
      rw [← diam_constWidthBody n, heq]
      exact Metric.dist_le_diam_of_mem isBounded_closedBall hx hy
    have htwo_r : dist (c + r • e₀) (c - r • e₀) = 2 * r := by
      rw [dist_eq_norm, show (c + r • e₀) - (c - r • e₀) = (2 * r) • e₀ by module,
        norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    linarith
  have hcenter : ∀ i : Fin n, c = (√2 - 1 : ℝ) • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    let p := (√2 : ℝ) • EuclideanSpace.single i (1 : ℝ)
    let q := (√2 - 2 : ℝ) • EuclideanSpace.single i (1 : ℝ)
    have hp : p ∈ Metric.closedBall c r := heq ▸ axis_pos_mem_constWidthBody i
    have hq : q ∈ Metric.closedBall c r := heq ▸ axis_neg_mem_constWidthBody i
    have hp1 : ‖p - c‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hp).trans hr_le_one
    have hq1 : ‖c - q‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_closedBall.mp hq).trans hr_le_one
    have hpq : p - q = (2 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
      dsimp only [p, q]
      rw [← sub_smul]
      congr 1
      ring
    have hpq_norm : ‖p - q‖ = 2 := by
      rw [hpq, norm_smul, Real.norm_of_nonneg zero_le_two, PiLp.norm_single, norm_one, mul_one]
    let u := p - c
    let v := c - q
    have huv : u + v = p - q := by simp [u, v]
    have hdiff_zero : ‖u - v‖ = 0 := by
      have hpar := norm_add_sq_real u v
      have hpar2 := norm_sub_sq_real u v
      have hsum : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by linarith
      rw [huv, hpq_norm] at hsum
      have hu_sq : ‖u‖ ^ 2 ≤ 1 := by
        have h := sq_le_sq' (by linarith [norm_nonneg u]) hp1
        simpa [u] using h
      have hv_sq : ‖v‖ ^ 2 ≤ 1 := by
        have h := sq_le_sq' (by linarith [norm_nonneg v]) hq1
        simpa [v] using h
      have hle0 : ‖u - v‖ ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
    have hu_eq_v : p - c = c - q := sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) hu_eq_v
    simp only [p, q, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i₀)
    ((hcenter i₀).symm.trans (hcenter i₁))
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  simp only [PiLp.smul_apply, smul_eq_mul] at hc0
  rw [show (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i₀ = 1 by simp,
    show (EuclideanSpace.single i₁ (1 : ℝ)).ofLp i₀ = 0 by simp [hne.symm],
    mul_one, mul_zero] at hc0
  have hsqrt_ne_one : √2 ≠ 1 := by
    intro h
    have := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  exact hsqrt_ne_one (sub_eq_zero.mp hc0)

/-- Positive `[Nontrivial]` witness in `ℝ²`: `√2 • e₀` belongs to `constWidthBody 2`. -/
theorem sqrt_two_smul_single_zero_mem_constWidthBody_two :
    (√2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ constWidthBody 2 :=
  axis_pos_mem_constWidthBody (0 : Fin 2)

/-- Negative `[Nontrivial]` witness in `ℝ²`: `2 • e₀` does not belong to `constWidthBody 2`. -/
theorem not_two_smul_single_zero_mem_constWidthBody_two :
    (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ constWidthBody 2 := by
  rw [mem_constWidthBody, EuclideanSpace.mem_constWidthSet_iff_mem_subQuadSet]
  intro h
  have hv_orth : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      ProperCone.nonnegOrthant (Fin 2) := by
    refine (ProperCone.nonnegOrthant (Fin 2)).smul_mem (fun j ↦ ?_) zero_le_two
    rcases eq_or_ne j 0 with rfl | hne <;> simp [*]
  rw [EuclideanSpace.posPart_eq_self_of_mem_nonnegOrthant hv_orth] at h
  have hle := Real.mem_subQuadSet_fst_le_sqrt_two h
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, PiLp.norm_single, norm_one, mul_one] at hle
  have hlt : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end ConvexBody

end Papers.arxiv_2405_18501
