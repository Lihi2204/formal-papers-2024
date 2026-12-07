module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v2), https://arxiv.org/abs/2412.11011v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.LollipopSpace
public import Papers.arxiv_2412_11011.FundamentalGroupoid
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Fundamental Groups of the Planar Lollipop Limit Space and Its Cartesian Square

Computation of the fundamental group $\pi_1(X, p) \cong \mathbb{Z}$ of the planar lollipop
limit space $X = L \cup C$ (`TCC-Arxiv.tex:2025-2033`) and the fundamental group
$\pi_1(X \times X, (p, p)) \cong \mathbb{Z} \times \mathbb{Z}$ of its cartesian square
(`TCC-Arxiv.tex:2060-2070`) for Section 3.3 of `arXiv:2412.11011v2`
(Rodrigo Santos Monteiro), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11011.ConvergenceSpace.FundamentalGroup.mulEquivOfContinuousEquiv`:
  group isomorphism $\pi_1(X, x_0) \simeq^* \pi_1(Y, e(x_0))$ induced by a bijection $e$
  continuous in both directions between limit spaces.
- `Papers.arxiv_2412_11011.LollipopSpace.circleSubInclusion`,
  `LollipopSpace.disjoint_range_path_stemSub`, `LollipopSpace.circleSubPathEquiv`,
  `LollipopSpace.bijective_fundamentalGroup_map_circleSubInclusion`,
  `LollipopSpace.circleSubFundamentalGroupMulEquiv`: bundled circle-subspace inclusion and
  bijection / group isomorphism $\pi_1(C, p) \simeq^* \pi_1(X, p)$ via path and relative
  homotopy confinement to $C$.
- `Papers.arxiv_2412_11011.LollipopSpace.circleSubFundamentalGroupMulEquivCircle`,
  `LollipopSpace.fundamentalGroupMulEquivInt`, `stdLollipopFundamentalGroupMulEquivInt`:
  isomorphism $\pi_1(X, p) \simeq^* \mathrm{Multiplicative}\,\mathbb{Z}$ in general planar
  lollipop geometry and on `StdLollipop`.
- `Papers.arxiv_2412_11011.LollipopSpace.prodFundamentalGroupMulEquiv`,
  `LollipopSpace.prodFundamentalGroupMulEquivIntProd`,
  `stdLollipopProdFundamentalGroupMulEquiv`,
  `stdLollipopProdFundamentalGroupMulEquivIntProd`: product fundamental group isomorphisms
  $\pi_1(X \times X, (p, p)) \simeq^* \mathrm{Multiplicative}\,\mathbb{Z} \times
  \mathrm{Multiplicative}\,\mathbb{Z} \simeq^* \mathrm{Multiplicative}\,(\mathbb{Z} \times
  \mathbb{Z})$ in general and on `StdLollipop × StdLollipop`.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v2` (`TCC-Arxiv.tex`, Section 3.3):
  lollipop fundamental group example (`TCC-Arxiv.tex:2025-2033`) and lollipop cartesian square
  example `\label{prod}` (`TCC-Arxiv.tex:2060-2070`).

## Formalization Notes

None (uses the repaired `LollipopSpace` carrier documented in `LollipopSpace.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology

/-! ### Section 1: Fundamental Group Isomorphism from Continuous Equivalence -/

section ContinuousEquivFundamentalGroup
universe u v
namespace ConvergenceSpace
open _root_.ConvergenceSpace

private def pullbackPath {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (e : X ≃ Y) (he_symm : IsContinuous ⇑e.symm) {x₀ y₀ : X}
    (δ : Path (e x₀) (e y₀)) : Path x₀ y₀ where
  toContinuousMap :=
    @_root_.ConvergenceSpace.ContinuousMap.comp unitInterval Y X
      (ofTopologicalSpace unitInterval) _ _ ⟨⇑e.symm, he_symm⟩ δ.toContinuousMap
  source' := by change e.symm (δ 0) = x₀; rw [δ.apply_zero, e.symm_apply_apply]
  target' := by change e.symm (δ 1) = y₀; rw [δ.apply_one, e.symm_apply_apply]

private lemma map_pullbackPath {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (e : X ≃ Y) (he : IsContinuous ⇑e) (he_symm : IsContinuous ⇑e.symm)
    {x₀ y₀ : X} (δ : Path (e x₀) (e y₀)) :
    Path.map ⟨⇑e, he⟩ (pullbackPath e he_symm δ) = δ := by
  ext t; exact e.apply_symm_apply (δ t)

private lemma pullbackPath_map {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (e : X ≃ Y) (he : IsContinuous ⇑e) (he_symm : IsContinuous ⇑e.symm)
    {x₀ y₀ : X} (γ : Path x₀ y₀) :
    pullbackPath e he_symm (Path.map ⟨⇑e, he⟩ γ) = γ := by
  ext t; exact e.symm_apply_apply (γ t)

private def pullbackHomotopy {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (e : X ≃ Y) (he_symm : IsContinuous ⇑e.symm) {x₀ y₀ : X}
    {δ₁ δ₂ : Path (e x₀) (e y₀)} (H : Path.Homotopy δ₁ δ₂) :
    Path.Homotopy (pullbackPath e he_symm δ₁) (pullbackPath e he_symm δ₂) :=
  let _ : ConvergenceSpace (unitInterval × unitInterval) :=
    ofTopologicalSpace (unitInterval × unitInterval)
  let U := Path.Homotopy.uncurryEquiv H
  Path.Homotopy.ofUncurry (fun q ↦ e.symm (U.1 q)) (he_symm.comp U.1.isContinuous)
    (fun s ↦ congrArg (⇑e.symm) (U.2.1 s))
    (fun s ↦ congrArg (⇑e.symm) (U.2.2.1 s))
    (fun t ↦ (congrArg (⇑e.symm) (U.2.2.2.1 t)).trans (e.symm_apply_apply x₀))
    (fun t ↦ (congrArg (⇑e.symm) (U.2.2.2.2 t)).trans (e.symm_apply_apply y₀))

namespace FundamentalGroup

/-- Group isomorphism `π₁(X, x₀) ≃* π₁(Y, e x₀)` induced by an equivalence `e : X ≃ Y`
between limit spaces such that both `e` and `e.symm` are continuous. -/
def mulEquivOfContinuousEquiv {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (e : X ≃ Y) (he : IsContinuous ⇑e) (he_symm : IsContinuous ⇑e.symm)
    (x₀ : X) : FundamentalGroup X x₀ ≃* FundamentalGroup Y (e x₀) where
  toFun := map ⟨⇑e, he⟩ x₀
  invFun q := .of (@_root_.Quotient.map _ _
    (Path.Homotopic.setoid (e x₀) (e x₀)) (Path.Homotopic.setoid x₀ x₀)
    (pullbackPath e he_symm) (fun _ _ ⟨H⟩ ↦ ⟨pullbackHomotopy e he_symm H⟩) q.asHom)
  left_inv p := by
    ext; rcases p with ⟨⟨γ⟩⟩
    exact congrArg _root_.Quotient.mk'' (pullbackPath_map e he he_symm γ)
  right_inv q := by
    ext; rcases q with ⟨⟨δ⟩⟩
    exact congrArg _root_.Quotient.mk'' (map_pullbackPath e he he_symm δ)
  map_mul' := (map ⟨⇑e, he⟩ x₀).map_mul

@[simp, grind =] theorem mulEquivOfContinuousEquiv_apply {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] (e : X ≃ Y) (he : IsContinuous ⇑e)
    (he_symm : IsContinuous ⇑e.symm) (x₀ : X) (p : FundamentalGroup X x₀) :
    mulEquivOfContinuousEquiv e he he_symm x₀ p = map ⟨⇑e, he⟩ x₀ p := by rfl

end FundamentalGroup
end ConvergenceSpace
end ContinuousEquivFundamentalGroup

/-! ### Section 2: Fundamental Group of the Lollipop Limit Space -/

namespace LollipopSpace

section FundamentalGroup

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}

/-- Subspace `ConvergenceSpace` instance on `↥(LollipopSpace.circleSub L c r p D hLC)`. -/
instance instConvergenceSpaceCircleSub
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    _root_.ConvergenceSpace ↥(circleSub L c r p D hLC) :=
  ConvergenceSpace.subspace (circleSub L c r p D hLC)

/-- Bundled continuous inclusion of the circle subspace `↥(circleSub L c r p D hLC)` into
`LollipopSpace L c r p D hLC`. -/
@[expose] def circleSubInclusion (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    _root_.ConvergenceSpace.ContinuousMap
      ↥(circleSub L c r p D hLC) (LollipopSpace L c r p D hLC) :=
  ⟨Subtype.val, ConvergenceSpace.isContinuous_subtype_val (circleSub L c r p D hLC)⟩

theorem circleSubInclusion_def (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    circleSubInclusion (D := D) hLC =
      ⟨Subtype.val, ConvergenceSpace.isContinuous_subtype_val (circleSub L c r p D hLC)⟩ := by
  rfl

@[simp, grind =] theorem circleSubInclusion_apply
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (x : ↥(circleSub L c r p D hLC)) :
    circleSubInclusion hLC x = x.1 := by rfl

/-- A continuous path in `LollipopSpace` starting in `circleSub` is disjoint from the stem
`stemSub`, when `finrank ℝ L.direction = 1` and `D` is countable. -/
theorem disjoint_range_path_stemSub (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : LollipopSpace L c r p D hLC} (γ : ConvergenceSpace.Path x y)
    (hx : x ∈ circleSub L c r p D hLC) :
    Disjoint (Set.range ⇑γ) (stemSub L c r p D hLC) := by
  refine Set.disjoint_left.mpr fun _ ⟨t, hγt⟩ htS ↦ ?_
  subst hγt
  have htC : (γ t).val ∈ Papers.arxiv_2412_11011.circleSub L c r :=
    (mem_circleSub_iff L c r p D hLC).mp (path_mem_circleSub hLC hL hDcount γ hx t)
  have htS' : (γ t).val ∈ Papers.arxiv_2412_11011.stemSub L c r p :=
    (mem_stemSub_iff L c r p D hLC).mp htS
  rw [Papers.arxiv_2412_11011.stemSub_eq_compl_circleSub hLC] at htS'
  exact htS' htC

/-- Corestriction of a path `γ : Path x.1 y.1` in `LollipopSpace` with `x, y ∈ circleSub` to a
path in `↥(circleSub L c r p D hLC)`. -/
def codRestrictCircleSubPath (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : ↥(circleSub L c r p D hLC)} (γ : ConvergenceSpace.Path x.1 y.1) :
    ConvergenceSpace.Path x y where
  toContinuousMap :=
    @_root_.ConvergenceSpace.ContinuousMap.mk unitInterval ↥(circleSub L c r p D hLC)
      (_root_.ConvergenceSpace.ofTopologicalSpace unitInterval) _
      (fun t ↦ ⟨γ t, path_mem_circleSub hLC hL hDcount γ x.2 t⟩)
      ((@ConvergenceSpace.isContinuous_subspace_iff (LollipopSpace L c r p D hLC) _
        unitInterval (_root_.ConvergenceSpace.ofTopologicalSpace unitInterval)
        (circleSub L c r p D hLC)
        (fun t ↦ ⟨γ t, path_mem_circleSub hLC hL hDcount γ x.2 t⟩)).mpr γ.isContinuous)
  source' := Subtype.ext γ.apply_zero
  target' := Subtype.ext γ.apply_one

@[simp, grind =] theorem codRestrictCircleSubPath_coe_apply
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : ↥(circleSub L c r p D hLC)} (γ : ConvergenceSpace.Path x.1 y.1)
    (t : unitInterval) :
    (codRestrictCircleSubPath hLC hL hDcount γ t : LollipopSpace L c r p D hLC) = γ t := by
  rfl

@[simp] theorem map_circleSubInclusion_codRestrictCircleSubPath
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : ↥(circleSub L c r p D hLC)} (γ : ConvergenceSpace.Path x.1 y.1) :
    ConvergenceSpace.Path.map (circleSubInclusion hLC)
      (codRestrictCircleSubPath hLC hL hDcount γ) = γ := by ext t; rfl

@[simp] theorem codRestrictCircleSubPath_map_circleSubInclusion
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : ↥(circleSub L c r p D hLC)} (γ : ConvergenceSpace.Path x y) :
    codRestrictCircleSubPath hLC hL hDcount
      (ConvergenceSpace.Path.map (circleSubInclusion hLC) γ) = γ := by ext t; rfl

/-- Bijection between paths in `↥(circleSub L c r p D hLC)` and paths in `LollipopSpace` with
endpoints in `circleSub`, when `finrank ℝ L.direction = 1` and `D` is countable. -/
def circleSubPathEquiv (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    (x y : ↥(circleSub L c r p D hLC)) :
    ConvergenceSpace.Path x y ≃ ConvergenceSpace.Path x.1 y.1 where
  toFun := ConvergenceSpace.Path.map (circleSubInclusion hLC)
  invFun := codRestrictCircleSubPath hLC hL hDcount
  left_inv := codRestrictCircleSubPath_map_circleSubInclusion hLC hL hDcount
  right_inv := map_circleSubInclusion_codRestrictCircleSubPath hLC hL hDcount

@[simp, grind =] theorem circleSubPathEquiv_apply
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    (x y : ↥(circleSub L c r p D hLC)) (γ : ConvergenceSpace.Path x y) :
    circleSubPathEquiv hLC hL hDcount x y γ =
      ConvergenceSpace.Path.map (circleSubInclusion hLC) γ := by rfl

@[simp, grind =] theorem circleSubPathEquiv_symm_apply
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    (x y : ↥(circleSub L c r p D hLC)) (γ : ConvergenceSpace.Path x.1 y.1) :
    (circleSubPathEquiv hLC hL hDcount x y).symm γ =
      codRestrictCircleSubPath hLC hL hDcount γ := by rfl

/-- Corestriction of a relative path homotopy in `LollipopSpace` between paths in `circleSub`
to a relative path homotopy inside `↥(circleSub L c r p D hLC)`. -/
def codRestrictCircleSubHomotopy (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : ↥(circleSub L c r p D hLC)} {γ₁ γ₂ : ConvergenceSpace.Path x y}
    (H : ConvergenceSpace.Path.Homotopy
      (ConvergenceSpace.Path.map (circleSubInclusion hLC) γ₁)
      (ConvergenceSpace.Path.map (circleSubInclusion hLC) γ₂)) :
    ConvergenceSpace.Path.Homotopy γ₁ γ₂ := by
  let _ : _root_.ConvergenceSpace (unitInterval × unitInterval) :=
    _root_.ConvergenceSpace.ofTopologicalSpace (unitInterval × unitInterval)
  let U := ConvergenceSpace.Path.Homotopy.uncurryEquiv H
  have hmem : ∀ q : unitInterval × unitInterval, U.1 q ∈ circleSub L c r p D hLC := fun q ↦
    path_mem_circleSub hLC hL hDcount (H.evalAt q.1) x.2 q.2
  let K₀ : unitInterval × unitInterval → ↥(circleSub L c r p D hLC) :=
    fun q ↦ ⟨U.1 q, hmem q⟩
  have hK₀ : _root_.ConvergenceSpace.IsContinuous K₀ :=
    (@ConvergenceSpace.isContinuous_subspace_iff (LollipopSpace L c r p D hLC) _
      (unitInterval × unitInterval) _ (circleSub L c r p D hLC) K₀).mpr U.1.isContinuous
  exact ConvergenceSpace.Path.Homotopy.ofUncurry K₀ hK₀ (fun s ↦ Subtype.ext (U.2.1 s))
    (fun s ↦ Subtype.ext (U.2.2.1 s)) (fun t ↦ Subtype.ext (U.2.2.2.1 t))
    (fun t ↦ Subtype.ext (U.2.2.2.2 t))

/-- Group isomorphism `π₁(C, p) ≃* π₁(X, p)` induced by `circleSubInclusion` on `LollipopSpace`
when `finrank ℝ L.direction = 1` and `D` is countable. -/
def circleSubFundamentalGroupMulEquiv (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    ConvergenceSpace.FundamentalGroup ↥(circleSub L c r p D hLC)
      ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩ ≃*
      ConvergenceSpace.FundamentalGroup (LollipopSpace L c r p D hLC)
        (basePt L c r p D hLC) :=
  let bp : ↥(circleSub L c r p D hLC) :=
    ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩
  { toFun := ConvergenceSpace.FundamentalGroup.map (circleSubInclusion hLC) bp
    invFun := fun q ↦ .of (@_root_.Quotient.map _ _
      (ConvergenceSpace.Path.Homotopic.setoid bp.1 bp.1)
      (ConvergenceSpace.Path.Homotopic.setoid bp bp)
      (codRestrictCircleSubPath hLC hL hDcount (x := bp) (y := bp))
      (fun γ₁ γ₂ ⟨H⟩ ↦ ⟨codRestrictCircleSubHomotopy hLC hL hDcount
        (H.cast (map_circleSubInclusion_codRestrictCircleSubPath hLC hL hDcount
            (x := bp) (y := bp) γ₁).symm
          (map_circleSubInclusion_codRestrictCircleSubPath hLC hL hDcount
            (x := bp) (y := bp) γ₂).symm)⟩) q.asHom)
    left_inv := fun q ↦ by
      ext; rcases q with ⟨⟨γ⟩⟩
      exact congrArg _root_.Quotient.mk''
        (codRestrictCircleSubPath_map_circleSubInclusion hLC hL hDcount γ)
    right_inv := fun q ↦ by
      ext; rcases q with ⟨⟨γ⟩⟩
      exact congrArg _root_.Quotient.mk''
        (map_circleSubInclusion_codRestrictCircleSubPath hLC hL hDcount (x := bp) (y := bp) γ)
    map_mul' := (ConvergenceSpace.FundamentalGroup.map (circleSubInclusion hLC) bp).map_mul }

@[simp, grind =] theorem circleSubFundamentalGroupMulEquiv_apply
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    (q : ConvergenceSpace.FundamentalGroup ↥(circleSub L c r p D hLC)
      ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩) :
    circleSubFundamentalGroupMulEquiv hLC hL hDcount q =
      ConvergenceSpace.FundamentalGroup.map (circleSubInclusion hLC)
        ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩ q := by rfl

/-- Bijectivity of the homomorphism on `ConvergenceSpace.FundamentalGroup` induced by
`circleSubInclusion` at `basePt`, when `finrank ℝ L.direction = 1` and `D` is countable. -/
theorem bijective_fundamentalGroup_map_circleSubInclusion
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    Function.Bijective
      (ConvergenceSpace.FundamentalGroup.map (circleSubInclusion (D := D) hLC)
        ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩) :=
  (circleSubFundamentalGroupMulEquiv hLC hL hDcount).bijective

/-- Group isomorphism between the fundamental group of `↥(circleSub L c r p D hLC)` and the
limit-space fundamental group of `(Circle, ofTopologicalSpace Circle)` for `0 < r`. -/
def circleSubFundamentalGroupMulEquivCircle
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (D : Set Plane) (hr : 0 < r) :
    ConvergenceSpace.FundamentalGroup ↥(circleSub L c r p D hLC)
      ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩ ≃*
      @ConvergenceSpace.FundamentalGroup Circle
        (_root_.ConvergenceSpace.ofTopologicalSpace Circle)
        (circleSubEquivCircle hLC D hr
          ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩) :=
  let _ : _root_.ConvergenceSpace Circle := _root_.ConvergenceSpace.ofTopologicalSpace Circle
  ConvergenceSpace.FundamentalGroup.mulEquivOfContinuousEquiv (circleSubEquivCircle hLC D hr)
    (isContinuous_circleSubEquivCircle hLC D hr)
    (isContinuous_circleSubEquivCircle_symm hLC D hr)
    ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩

/-- Fundamental group isomorphism `π₁(X, p) ≃* Multiplicative ℤ` for any planar lollipop limit
space `LollipopSpace L c r p D hLC` with `0 < r`, `finrank ℝ L.direction = 1`, and countable
`D`. -/
def fundamentalGroupMulEquivInt (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hr : 0 < r)
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    ConvergenceSpace.FundamentalGroup (LollipopSpace L c r p D hLC)
      (basePt L c r p D hLC) ≃* Multiplicative ℤ :=
  let bp : ↥(circleSub L c r p D hLC) :=
    ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩
  let z₀ : Circle := circleSubEquivCircle hLC D hr bp
  (circleSubFundamentalGroupMulEquiv hLC hL hDcount).symm.trans <|
    (circleSubFundamentalGroupMulEquivCircle hLC D hr).trans <|
      (ConvergenceSpace.FundamentalGroup.ofTopologicalSpaceMulEquiv Circle z₀).trans
        (Circle.fundamentalGroupMulEquiv z₀)

theorem fundamentalGroupMulEquivInt_def (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hr : 0 < r) (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    fundamentalGroupMulEquivInt hLC hr hL hDcount =
      ((circleSubFundamentalGroupMulEquiv hLC hL hDcount).symm.trans
        ((circleSubFundamentalGroupMulEquivCircle hLC D hr).trans
          ((ConvergenceSpace.FundamentalGroup.ofTopologicalSpaceMulEquiv Circle
              (circleSubEquivCircle hLC D hr
                ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩)).trans
            (Circle.fundamentalGroupMulEquiv
              (circleSubEquivCircle hLC D hr
                ⟨basePt L c r p D hLC, basePt_mem_circleSub L c r p D hLC⟩))))) := by rfl

/-! ### Section 3: Fundamental Group of the Cartesian Square `X × X` -/

/-- Fundamental group isomorphism `π₁(X × X, (p, p)) ≃* Multiplicative ℤ × Multiplicative ℤ`
for a planar lollipop limit space `X` with `0 < r`, `finrank ℝ L.direction = 1`, and countable
`D`. -/
def prodFundamentalGroupMulEquiv (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hr : 0 < r)
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    ConvergenceSpace.FundamentalGroup
      (LollipopSpace L c r p D hLC × LollipopSpace L c r p D hLC)
      (basePt L c r p D hLC, basePt L c r p D hLC) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (ConvergenceSpace.FundamentalGroup.prodMulEquiv
    (basePt L c r p D hLC) (basePt L c r p D hLC)).trans
    ((fundamentalGroupMulEquivInt hLC hr hL hDcount).prodCongr
      (fundamentalGroupMulEquivInt hLC hr hL hDcount))

theorem prodFundamentalGroupMulEquiv_def (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hr : 0 < r) (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    prodFundamentalGroupMulEquiv hLC hr hL hDcount =
      (ConvergenceSpace.FundamentalGroup.prodMulEquiv
        (basePt L c r p D hLC) (basePt L c r p D hLC)).trans
        ((fundamentalGroupMulEquivInt hLC hr hL hDcount).prodCongr
          (fundamentalGroupMulEquivInt hLC hr hL hDcount)) := by rfl

/-- Fundamental group isomorphism `π₁(X × X, (p, p)) ≃* Multiplicative (ℤ × ℤ)` for a planar
lollipop limit space `X` with `0 < r`, `finrank ℝ L.direction = 1`, and countable `D`. -/
def prodFundamentalGroupMulEquivIntProd (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hr : 0 < r) (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    ConvergenceSpace.FundamentalGroup
      (LollipopSpace L c r p D hLC × LollipopSpace L c r p D hLC)
      (basePt L c r p D hLC, basePt L c r p D hLC) ≃*
      Multiplicative (ℤ × ℤ) :=
  (prodFundamentalGroupMulEquiv hLC hr hL hDcount).trans
    (MulEquiv.prodMultiplicative ℤ ℤ).symm

theorem prodFundamentalGroupMulEquivIntProd_def
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hr : 0 < r)
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    prodFundamentalGroupMulEquivIntProd hLC hr hL hDcount =
      (prodFundamentalGroupMulEquiv hLC hr hL hDcount).trans
        (MulEquiv.prodMultiplicative ℤ ℤ).symm := by rfl

end FundamentalGroup

end LollipopSpace

/-! ### Section 4: Concrete Specializations to `StdLollipop` and `StdLollipop × StdLollipop` -/

/-- Concrete fundamental group isomorphism `π₁(StdLollipop, p) ≃* Multiplicative ℤ` on the
standard non-topological tangent-line lollipop limit space. -/
def stdLollipopFundamentalGroupMulEquivInt :
    ConvergenceSpace.FundamentalGroup StdLollipop
      (LollipopSpace.basePt stdTangentLine 0 1 stdBasePt stdDenseStem
        stdTangentLine_inter_sphere) ≃* Multiplicative ℤ :=
  LollipopSpace.fundamentalGroupMulEquivInt stdTangentLine_inter_sphere zero_lt_one
    finrank_stdTangentLine_direction countable_stdDenseStem

theorem stdLollipopFundamentalGroupMulEquivInt_def :
    stdLollipopFundamentalGroupMulEquivInt =
      LollipopSpace.fundamentalGroupMulEquivInt stdTangentLine_inter_sphere zero_lt_one
        finrank_stdTangentLine_direction countable_stdDenseStem := by rfl

/-- Concrete fundamental group isomorphism
`π₁(StdLollipop × StdLollipop, (p, p)) ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
def stdLollipopProdFundamentalGroupMulEquiv :
    ConvergenceSpace.FundamentalGroup (StdLollipop × StdLollipop)
      (LollipopSpace.basePt stdTangentLine 0 1 stdBasePt stdDenseStem
        stdTangentLine_inter_sphere,
       LollipopSpace.basePt stdTangentLine 0 1 stdBasePt stdDenseStem
        stdTangentLine_inter_sphere) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  LollipopSpace.prodFundamentalGroupMulEquiv stdTangentLine_inter_sphere zero_lt_one
    finrank_stdTangentLine_direction countable_stdDenseStem

theorem stdLollipopProdFundamentalGroupMulEquiv_def :
    stdLollipopProdFundamentalGroupMulEquiv =
      LollipopSpace.prodFundamentalGroupMulEquiv stdTangentLine_inter_sphere zero_lt_one
        finrank_stdTangentLine_direction countable_stdDenseStem := by rfl

/-- Concrete fundamental group isomorphism
`π₁(StdLollipop × StdLollipop, (p, p)) ≃* Multiplicative (ℤ × ℤ)`. -/
def stdLollipopProdFundamentalGroupMulEquivIntProd :
    ConvergenceSpace.FundamentalGroup (StdLollipop × StdLollipop)
      (LollipopSpace.basePt stdTangentLine 0 1 stdBasePt stdDenseStem
        stdTangentLine_inter_sphere,
       LollipopSpace.basePt stdTangentLine 0 1 stdBasePt stdDenseStem
        stdTangentLine_inter_sphere) ≃*
      Multiplicative (ℤ × ℤ) :=
  LollipopSpace.prodFundamentalGroupMulEquivIntProd stdTangentLine_inter_sphere zero_lt_one
    finrank_stdTangentLine_direction countable_stdDenseStem

theorem stdLollipopProdFundamentalGroupMulEquivIntProd_def :
    stdLollipopProdFundamentalGroupMulEquivIntProd =
      LollipopSpace.prodFundamentalGroupMulEquivIntProd stdTangentLine_inter_sphere zero_lt_one
        finrank_stdTangentLine_direction countable_stdDenseStem := by rfl

end Papers.arxiv_2412_11011

end
