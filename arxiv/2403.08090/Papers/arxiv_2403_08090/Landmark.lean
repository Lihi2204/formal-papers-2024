module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erlend Grong, Sylvie Vega-Molino,
   "Controllability on landmark manifolds for shapes and neural ODEs", arXiv:2403.08090,
   https://arxiv.org/abs/2403.08090, DOI: https://doi.org/10.1007/s00498-026-00435-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.ChowRashevsky
public import PaperLib.Topology.Constructions.Sym.Configuration
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Sets.Opens

import PaperLib.AlgebraicTopology.Operad.Configuration
import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Landmark Manifolds, Diagonal Lifts, Flows, and Polynomial Vector Fields

This module sets up the foundational geometric objects of Section 2 of Grong–Vega-Molino
(`arXiv:2403.08090`):

- **Landmark manifolds and connectedness**: `LandmarkManifold n E` as the canonical open submanifold
  `Sym.orderedConfigSet E n` of `Fin n → E`, connectedness for `1 < Module.finrank ℝ E`
  (`connectedSpace_landmarkManifold`), the strictly ordered chamber `orderedLandmarkManifold n` in
  dimension one (`connectedSpace_orderedLandmarkManifold`), and the exact characterization of
  connected components of `LandmarkManifold n ℝ` by `SameRelativeOrder`
  (`mem_connectedComponent_landmarkManifold_real_iff`).
- **Diagonal lift and Lie algebra homomorphism**:
  `liftVectorFieldOn`, `liftVectorField`, `liftDistributionOn`, `liftDistribution`,
  `contMDiff_liftVectorFieldOn`, `mlieBracket_liftVectorFieldOn`, and
  `inBracketClosure_liftVectorFieldOn`, together with the coordinate basis fields `coordPartial` and
  `landmarkPartial` (`\eqref{partialij}`).
- **Simultaneous flows (`\ell e^X = e^{\ell X}`) and paper alternating-flow order**:
  `mem_flowDomain_of_liftVectorFieldOn`, `flowOf_liftVectorFieldOn_apply`,
  `PaperAlternatingFlowValid`, `evalPaperAlternatingFlow`, and
  `exists_paperAlternatingFlow_of_flowReachable`.
- **Polynomial vector fields on `EuclideanSpace ℝ (Fin d)`**: `evalPolyVF`, `polyBracket`,
  `contMDiff_evalPolyVF`, and `mlieBracket_evalPolyVF`.

## Main declarations

- `Papers.arxiv_2403_08090.LandmarkManifold`,
  `Papers.arxiv_2403_08090.connectedSpace_landmarkManifold`,
  `Papers.arxiv_2403_08090.orderedLandmarkManifold`,
  `Papers.arxiv_2403_08090.connectedSpace_orderedLandmarkManifold`,
  `Papers.arxiv_2403_08090.SameRelativeOrder`,
  `Papers.arxiv_2403_08090.mem_connectedComponent_landmarkManifold_real_iff`.
- `Papers.arxiv_2403_08090.liftVectorFieldOn`, `Papers.arxiv_2403_08090.liftVectorField`,
  `Papers.arxiv_2403_08090.liftDistributionOn`, `Papers.arxiv_2403_08090.liftDistribution`,
  `Papers.arxiv_2403_08090.contMDiff_liftVectorFieldOn`,
  `Papers.arxiv_2403_08090.mlieBracket_liftVectorFieldOn`,
  `Papers.arxiv_2403_08090.mlieBracket_liftVectorField`,
  `Papers.arxiv_2403_08090.inBracketClosure_liftVectorFieldOn`,
  `Papers.arxiv_2403_08090.coordPartial`, `Papers.arxiv_2403_08090.landmarkPartial`.
- `Papers.arxiv_2403_08090.mem_flowDomain_of_liftVectorFieldOn`,
  `Papers.arxiv_2403_08090.flowOf_liftVectorFieldOn_apply`,
  `Papers.arxiv_2403_08090.PaperAlternatingFlowValid`,
  `Papers.arxiv_2403_08090.evalPaperAlternatingFlow`,
  `Papers.arxiv_2403_08090.exists_paperAlternatingFlow_of_flowReachable`.
- `Papers.arxiv_2403_08090.evalPolyVF`, `Papers.arxiv_2403_08090.polyBracket`,
  `Papers.arxiv_2403_08090.contMDiff_evalPolyVF`,
  `Papers.arxiv_2403_08090.mlieBracket_evalPolyVF`.

## Source correspondence

- `main.tex` (`arXiv:2403.08090`, Section 2.1–2.2):
  - Landmark manifold `\LM^n(\R^d)` (line 225): `LandmarkManifold`.
  - Ordered 1D chamber `\LM_<` (line 300): `orderedLandmarkManifold`.
  - Canonical lift `\ell` (line 227): `liftVectorFieldOn`, `liftVectorField`.
  - `\label{lemma:LieAlgHom}` (lines 232–247): `mlieBracket_liftVectorFieldOn`,
    `mlieBracket_liftVectorField`.
  - Coordinate basis `\partial^i_j` (`\label{partialij}`, line 237): `landmarkPartial`.
  - Simultaneous flow `\ell e^X = e^{\ell X}` (lines 223, 229, 273):
    `flowOf_liftVectorFieldOn_apply`, `exists_paperAlternatingFlow_of_flowReachable`.

## Formalization Notes

None in the statements of Section 2.
-/

@[expose] public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2403_08090

section LandmarkSpace

/-- The `n`-landmark manifold `LM^n(E)` of pairwise distinct `n`-tuples in a Hausdorff space `E`,
viewed as an open subset of `Fin n → E` (hence inheriting the canonical smooth open-submanifold
structure when `E` is a real normed space). -/
def LandmarkManifold (n : ℕ) (E : Type*) [TopologicalSpace E] [T2Space E] :
    TopologicalSpace.Opens (Fin n → E) :=
  ⟨PaperLib.Sym.orderedConfigSet E n, PaperLib.Sym.isOpen_orderedConfigSet⟩

/-- Definitional unfolding of `LandmarkManifold`. -/
lemma landmarkManifold_def (n : ℕ) (E : Type*) [TopologicalSpace E] [T2Space E] :
    (LandmarkManifold n E : Set (Fin n → E)) = PaperLib.Sym.orderedConfigSet E n :=
  rfl

/-- Membership in `LandmarkManifold n E` is injectivity of the tuple `Fin n → E`. -/
@[simp, grind =]
lemma mem_landmarkManifold {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E] {x : Fin n → E} :
    x ∈ LandmarkManifold n E ↔ Function.Injective x :=
  PaperLib.Sym.mem_orderedConfigSet

/-- Every point of `LandmarkManifold n E` has pairwise distinct coordinates. -/
lemma landmarkManifold_injective {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    (x : ↥(LandmarkManifold n E)) : Function.Injective x.1 :=
  PaperLib.Sym.mem_orderedConfigSet.mp x.2

/-- In any real normed space of `Module.finrank ℝ E > 1`, the `n`-landmark manifold
`LandmarkManifold n E` is path-connected and hence connected. -/
theorem connectedSpace_landmarkManifold {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 1 < Module.finrank ℝ E) :
    ConnectedSpace ↥(LandmarkManifold n E) := by
  have hrank : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank hdim
  let _ : PathConnectedSpace (PaperLib.Topology.OrderedConfigurationSpace E (Fin n)) :=
    PaperLib.Topology.OrderedConfigurationSpace.pathConnectedSpace_of_one_lt_rank hrank (Fin n)
  let hfin := PaperLib.Topology.OrderedConfigurationSpace.finHomeomorphOrderedConfigSet E n
  let _ : PathConnectedSpace ↥(LandmarkManifold n E) := hfin.pathConnectedSpace
  infer_instance

/-- The strictly ordered chamber `LM_< = {x : Fin n → ℝ | x_0 < x_1 < ⋯ < x_{n-1}}` in `ℝ^n`. -/
def orderedLandmarkSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x}

/-- Definitional unfolding of `orderedLandmarkSet`. -/
lemma orderedLandmarkSet_def (n : ℕ) :
    orderedLandmarkSet n = {x : Fin n → ℝ | StrictMono x} :=
  rfl

/-- The strictly ordered landmark chamber `LM_<` is open in `Fin n → ℝ`. -/
lemma isOpen_orderedLandmarkSet (n : ℕ) : IsOpen (orderedLandmarkSet n) := by
  have heq : orderedLandmarkSet n =
      ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {x : Fin n → ℝ | x p.1.1 < x p.1.2} := by
    ext x
    simp only [orderedLandmarkSet, mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
    exact ⟨fun h i j hij ↦ h hij, fun h i j hij ↦ h i j hij⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- The strictly ordered 1D landmark chamber `LM_<` as an open submanifold of `Fin n → ℝ`. -/
def orderedLandmarkManifold (n : ℕ) : TopologicalSpace.Opens (Fin n → ℝ) :=
  ⟨orderedLandmarkSet n, isOpen_orderedLandmarkSet n⟩

/-- Membership in `orderedLandmarkManifold n` is strict monotonicity. -/
@[simp, grind =]
lemma mem_orderedLandmarkManifold {n : ℕ} {x : Fin n → ℝ} :
    x ∈ orderedLandmarkManifold n ↔ StrictMono x :=
  Iff.rfl

/-- The strictly ordered chamber `LM_<` is an open subset of `LandmarkManifold n ℝ`. -/
lemma orderedLandmarkManifold_le (n : ℕ) :
    orderedLandmarkManifold n ≤ LandmarkManifold n ℝ :=
  fun _ hx ↦ PaperLib.Sym.mem_orderedConfigSet.mpr hx.injective

/-- The strictly ordered 1D landmark chamber `LM_<` is convex, nonempty, and connected. -/
theorem connectedSpace_orderedLandmarkManifold (n : ℕ) :
    ConnectedSpace ↥(orderedLandmarkManifold n) := by
  have hconv : Convex ℝ (orderedLandmarkSet n) := by
    intro x hx y hy a b ha hb hab i j hij
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy hij
    · have h1 : a * x i < a * x j := mul_lt_mul_of_pos_left (hx hij) ha_pos
      have h2 : b * y i ≤ b * y j := mul_le_mul_of_nonneg_left (hy hij).le hb
      change a * x i + b * y i < a * x j + b * y j
      linarith
  have hne : (orderedLandmarkSet n).Nonempty :=
    ⟨fun i : Fin n ↦ (i : ℝ), fun _ _ hij ↦ Nat.cast_lt.mpr hij⟩
  exact isConnected_iff_connectedSpace.mp (hconv.isConnected hne)

/-- Two `n`-tuples of real numbers have the same relative order if `x i < x j ↔ y i < y j` for all
indices `i, j : Fin n`. -/
def SameRelativeOrder {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, x i < x j ↔ y i < y j

/-- Definitional unfolding of `SameRelativeOrder`. -/
lemma sameRelativeOrder_def {n : ℕ} (x y : Fin n → ℝ) :
    SameRelativeOrder x y = ∀ i j : Fin n, x i < x j ↔ y i < y j :=
  rfl

/-- Reflexivity of `SameRelativeOrder`. -/
lemma SameRelativeOrder.refl {n : ℕ} (x : Fin n → ℝ) : SameRelativeOrder x x :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameRelativeOrder`. -/
lemma SameRelativeOrder.symm {n : ℕ} {x y : Fin n → ℝ} (h : SameRelativeOrder x y) :
    SameRelativeOrder y x :=
  fun i j ↦ (h i j).symm

/-- Two 1D landmark configurations lie in the same connected component of `LandmarkManifold n ℝ`
if and only if they have the same relative order. -/
theorem mem_connectedComponent_landmarkManifold_real_iff {n : ℕ}
    {x y : ↥(LandmarkManifold n ℝ)} :
    y ∈ connectedComponent x ↔ SameRelativeOrder x.1 y.1 := by
  constructor
  · intro hy i j
    have hcomp : ∀ u v : ↥(LandmarkManifold n ℝ), v ∈ connectedComponent u →
        u.1 i < u.1 j → v.1 i < v.1 j := by
      intro u v hv hu
      have hij : i ≠ j := fun h ↦ (h ▸ hu).false
      let f : ↥(LandmarkManifold n ℝ) → ℝ := fun p ↦ p.1 j - p.1 i
      have hf : Continuous f :=
        ((continuous_apply j).comp continuous_subtype_val).sub
          ((continuous_apply i).comp continuous_subtype_val)
      have hconn : IsConnected (f '' connectedComponent u) :=
        isConnected_connectedComponent.image f hf.continuousOn
      have h0 : (0 : ℝ) ∉ f '' connectedComponent u := by
        rintro ⟨p, _, hp⟩
        exact hij ((PaperLib.Sym.mem_orderedConfigSet.mp p.2) (sub_eq_zero.mp hp).symm)
      have hfu : 0 < f u := sub_pos.mpr hu
      by_contra hnot
      have hfv : f v ≤ 0 := sub_nonpos.mpr (not_lt.mp hnot)
      have hmem0 : (0 : ℝ) ∈ Icc (f v) (f u) := ⟨hfv, hfu.le⟩
      exact h0 (hconn.isPreconnected.Icc_subset
        (mem_image_of_mem f hv) (mem_image_of_mem f mem_connectedComponent) hmem0)
    exact ⟨hcomp x y hy, hcomp y x (connectedComponent_eq hy ▸ mem_connectedComponent)⟩
  · intro hord
    have hseg : ∀ t : unitInterval,
        Function.Injective (fun i : Fin n ↦ (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i) := by
      intro t i j hij
      by_contra hne
      have hlt_step : ∀ a b : Fin n, x.1 a < x.1 b →
          (1 - (t : ℝ)) * x.1 a + (t : ℝ) * y.1 a < (1 - (t : ℝ)) * x.1 b + (t : ℝ) * y.1 b := by
        intro a b hab
        have hyab : y.1 a < y.1 b := (hord a b).mp hab
        rcases eq_or_lt_of_le (sub_nonneg.mpr t.2.2) with h1t | h1t
        · have ht1 : (t : ℝ) = 1 := by linarith
          rw [ht1]
          linarith
        · have h1 := mul_lt_mul_of_pos_left hab h1t
          have h2 := mul_le_mul_of_nonneg_left hyab.le t.2.1
          linarith
      rcases lt_or_gt_of_ne ((PaperLib.Sym.mem_orderedConfigSet.mp x.2).ne hne) with hlt | hgt
      · exact (hlt_step i j hlt).ne hij
      · exact (hlt_step j i hgt).ne hij.symm
    let γ : Path x y :=
      { toFun := fun t ↦ ⟨fun i ↦ (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i,
          PaperLib.Sym.mem_orderedConfigSet.mpr (hseg t)⟩
        continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)) _
        source' := Subtype.ext (funext fun i ↦ by simp)
        target' := Subtype.ext (funext fun i ↦ by simp) }
    have hconn : IsConnected (range γ) := isConnected_range γ.continuous
    exact hconn.isPreconnected.subset_connectedComponent
      ⟨0, γ.source⟩ ⟨1, γ.target⟩

end LandmarkSpace

section DiagonalLift

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical diagonal lift `ℓ X` of a vector field `X` on `E` to an open submanifold `U` of
`Fin n → E`, evaluating `(ℓ X)(x₁, …, xₙ) = (X(x₁), …, X(xₙ))`. -/
def liftVectorFieldOn (U : TopologicalSpace.Opens (Fin n → E))
    (X : Π x : E, TangentSpace 𝓘(ℝ, E) x) :
    Π p : ↥U, TangentSpace 𝓘(ℝ, Fin n → E) p :=
  fun p i ↦ X (p.1 i)

/-- Definitional unfolding of `liftVectorFieldOn`. -/
lemma liftVectorFieldOn_def (U : TopologicalSpace.Opens (Fin n → E))
    (X : Π x : E, TangentSpace 𝓘(ℝ, E) x) (p : ↥U) :
    liftVectorFieldOn U X p = fun i ↦ X (p.1 i) :=
  rfl

/-- Coordinatewise evaluation of `liftVectorFieldOn`. -/
@[simp, grind =]
lemma liftVectorFieldOn_apply (U : TopologicalSpace.Opens (Fin n → E))
    (X : Π x : E, TangentSpace 𝓘(ℝ, E) x) (p : ↥U) (i : Fin n) :
    liftVectorFieldOn U X p i = X (p.1 i) :=
  rfl

/-- Canonical diagonal lift `ℓ X` of a vector field `X` on `E` to the `n`-landmark manifold
`LandmarkManifold n E`. -/
def liftVectorField (n : ℕ) (X : Π x : E, TangentSpace 𝓘(ℝ, E) x) :
    Π p : ↥(LandmarkManifold n E), TangentSpace 𝓘(ℝ, Fin n → E) p :=
  liftVectorFieldOn (LandmarkManifold n E) X

/-- Definitional unfolding of `liftVectorField`. -/
lemma liftVectorField_def (n : ℕ) (X : Π x : E, TangentSpace 𝓘(ℝ, E) x) :
    liftVectorField n X = liftVectorFieldOn (LandmarkManifold n E) X :=
  rfl

/-- Coordinatewise evaluation of `liftVectorField`. -/
@[simp, grind =]
lemma liftVectorField_apply (n : ℕ) (X : Π x : E, TangentSpace 𝓘(ℝ, E) x)
    (p : ↥(LandmarkManifold n E)) (i : Fin n) :
    liftVectorField n X p i = X (p.1 i) :=
  rfl

/-- Distribution spanned by the diagonal lifts of a family `ℱ` of vector fields on `E` over an open
submanifold `U` of `Fin n → E`. -/
def liftDistributionOn (U : TopologicalSpace.Opens (Fin n → E))
    (ℱ : Set (Π x : E, TangentSpace 𝓘(ℝ, E) x)) (p : ↥U) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → E) p) :=
  Submodule.span ℝ {v | ∃ X ∈ ℱ, liftVectorFieldOn U X p = v}

/-- Definitional unfolding of `liftDistributionOn`. -/
lemma liftDistributionOn_def (U : TopologicalSpace.Opens (Fin n → E))
    (ℱ : Set (Π x : E, TangentSpace 𝓘(ℝ, E) x)) (p : ↥U) :
    liftDistributionOn U ℱ p = Submodule.span ℝ {v | ∃ X ∈ ℱ, liftVectorFieldOn U X p = v} :=
  rfl

/-- Distribution spanned by the diagonal lifts of `ℱ` on `LandmarkManifold n E`. -/
def liftDistribution (n : ℕ) (ℱ : Set (Π x : E, TangentSpace 𝓘(ℝ, E) x))
    (p : ↥(LandmarkManifold n E)) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → E) p) :=
  liftDistributionOn (LandmarkManifold n E) ℱ p

/-- Definitional unfolding of `liftDistribution`. -/
lemma liftDistribution_def (n : ℕ) (ℱ : Set (Π x : E, TangentSpace 𝓘(ℝ, E) x))
    (p : ↥(LandmarkManifold n E)) :
    liftDistribution n ℱ p = liftDistributionOn (LandmarkManifold n E) ℱ p :=
  rfl

/-- Helper: on an open subset `U` of a normed space `F`, the chart inverse `chartAt.symm` sends
every `y ∈ U` to `⟨y, hy⟩`. -/
private lemma opens_chartAt_symm_val {F : Type*} [NormedAddCommGroup F]
    (U : TopologicalSpace.Opens F) (p : ↥U) {y : F} (hy : y ∈ U.1) :
    ((chartAt F p).symm y).1 = y := by
  have hmem : y ∈ (chartAt F p).target := by
    rw [TopologicalSpace.Opens.chartAt_eq]
    exact ⟨trivial, by simpa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe] using hy⟩
  have hright : (chartAt F p) ((chartAt F p).symm y) = y := (chartAt F p).right_inv hmem
  exact hright

/-- The inclusion `Subtype.val : ↥U → (Fin n → E)` of an open subset has identity differential. -/
lemma mfderiv_opens_subtypeVal_apply (U : TopologicalSpace.Opens (Fin n → E)) (p : ↥U)
    (v : TangentSpace 𝓘(ℝ, Fin n → E) p) :
    mfderiv 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E) (Subtype.val : ↥U → Fin n → E) p v = v := by
  let idT : TangentSpace 𝓘(ℝ, Fin n → E) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → E) p.1 :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin n → E) p.1).symm.toContinuousLinearMap.comp
      (tangentSpaceCastModel 𝓘(ℝ, Fin n → E) p).toContinuousLinearMap
  have hhas : HasMFDerivAt 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E)
      (Subtype.val : ↥U → Fin n → E) p idT := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have hcomp :
        (writtenInExtChartAt 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E) p
          (Subtype.val : ↥U → Fin n → E)) =ᶠ[𝓝 p.1] id := by
      filter_upwards [U.isOpen.mem_nhds p.2] with y hy
      exact opens_chartAt_symm_val U p hy
    have hpt : extChartAt 𝓘(ℝ, Fin n → E) p p = p.1 := rfl
    rw [hpt, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ]
    exact (hasFDerivAt_id p.1).congr_of_eventuallyEq hcomp
  exact DFunLike.congr_fun hhas.mfderiv v

/-- The `i`-th coordinate projection `p ↦ p.1 i` on an open subset `U ⊆ (Fin n → E)` is `C^∞`. -/
lemma contMDiff_opens_coord (U : TopologicalSpace.Opens (Fin n → E)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, Fin n → E) 𝓘(ℝ, E) ∞ (fun p : ↥U ↦ p.1 i) :=
  (contDiff_apply ℝ (fun _ : Fin n ↦ E) i).contMDiff.comp contMDiff_subtype_val

/-- The differential of the `i`-th coordinate projection `p ↦ p.1 i` on `U` is coordinate
projection `v ↦ v i`. -/
lemma mfderiv_opens_coord_apply (U : TopologicalSpace.Opens (Fin n → E)) (i : Fin n) (p : ↥U)
    (v : TangentSpace 𝓘(ℝ, Fin n → E) p) :
    mfderiv 𝓘(ℝ, Fin n → E) 𝓘(ℝ, E) (fun p : ↥U ↦ p.1 i) p v = v i := by
  have hproj : MDifferentiableAt 𝓘(ℝ, Fin n → E) 𝓘(ℝ, E)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) p.1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i).mdifferentiableAt
  have hval : MDifferentiableAt 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E)
      (Subtype.val : ↥U → Fin n → E) p :=
    (contMDiff_subtype_val (n := (1 : ℕ∞ω)) (U := U)).mdifferentiable one_ne_zero p
  have hcomp := mfderiv_comp p hproj hval
  change mfderiv 𝓘(ℝ, Fin n → E) 𝓘(ℝ, E)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) ∘ Subtype.val) p v = _
  rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_opens_subtypeVal_apply]
  have hfd : mfderiv 𝓘(ℝ, Fin n → E) 𝓘(ℝ, E)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) p.1 =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i).hasFDerivAt
      (x := p.1)).hasMFDerivAt.mfderiv
  exact DFunLike.congr_fun hfd v

/-- On an open submanifold `U` of a real normed space `F`, the tangent-bundle trivialization at
`p : ↥U` preserves vector coordinates identically for every `q : ↥U`. -/
private lemma trivializationAt_opens_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens F) (p q : ↥U) (v : TangentSpace 𝓘(ℝ, F) q) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) p ⟨q, v⟩).2 = v := by
  change fderivWithin ℝ ((chartAt F p) ∘ (chartAt F q).symm) (Set.range 𝓘(ℝ, F))
      ((chartAt F q) q) v = v
  have hmem : (chartAt F q) q ∈ U.1 := q.2
  have heq : ((chartAt F p) ∘ (chartAt F q).symm) =ᶠ[𝓝 ((chartAt F q) q)] id := by
    filter_upwards [U.isOpen.mem_nhds hmem] with y hy
    exact opens_chartAt_symm_val U q hy
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, heq.fderiv_eq, fderiv_id]
  rfl

/-- Smoothness (`C^m`) is preserved by the diagonal lift `liftVectorFieldOn`. -/
lemma contMDiff_liftVectorFieldOn {m : ℕ∞ω} (U : TopologicalSpace.Opens (Fin n → E))
    {X : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (T% X)) :
    ContMDiff 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E).tangent m (T% (liftVectorFieldOn U X)) := by
  have hX_cd : ContDiff ℝ m (fun x : E ↦ (X x : E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := X)).mp hX
  have hpi : ContDiff ℝ m (fun x : Fin n → E ↦ fun i : Fin n ↦ (X (x i) : E)) :=
    contDiff_pi.mpr fun i ↦ hX_cd.comp (contDiff_apply ℝ (fun _ : Fin n ↦ E) i)
  intro p
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E) m
      (fun q : ↥U ↦ (liftVectorFieldOn U X q : Fin n → E)) p :=
    (hpi.contMDiff.comp contMDiff_subtype_val).contMDiffAt
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ trivializationAt_opens_snd U p q (liftVectorFieldOn U X q))

/-- Smoothness (`C^m`) is preserved by `liftVectorField`. -/
lemma contMDiff_liftVectorField {m : ℕ∞ω} {X : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (T% X)) :
    ContMDiff 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E).tangent m (T% (liftVectorField n X)) :=
  contMDiff_liftVectorFieldOn (LandmarkManifold n E) hX

/-- **Diagonal-Lift Lie Algebra Homomorphism on Open Submanifolds**:
For any smooth (`C^1`) vector fields `X` and `Y` on `E`, the diagonal lift satisfies
`[ℓ X, ℓ Y] = ℓ [X, Y]` on `U ⊆ (Fin n → E)`. -/
theorem mlieBracket_liftVectorFieldOn [CompleteSpace E]
    (U : TopologicalSpace.Opens (Fin n → E))
    {X Y : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin n → E) (liftVectorFieldOn U X) (liftVectorFieldOn U Y) =
      liftVectorFieldOn U (VectorField.mlieBracket 𝓘(ℝ, E) X Y) := by
  have hX_cd : ContDiff ℝ 1 (fun x : E ↦ (X x : E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := X)).mp hX
  have hY_cd : ContDiff ℝ 1 (fun x : E ↦ (Y x : E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := Y)).mp hY
  let X' : Π x : Fin n → E, TangentSpace 𝓘(ℝ, Fin n → E) x := fun x i ↦ X (x i)
  let Y' : Π x : Fin n → E, TangentSpace 𝓘(ℝ, Fin n → E) x := fun x i ↦ Y (x i)
  have hX'_cd : ContDiff ℝ 1 (fun x : Fin n → E ↦ (X' x : Fin n → E)) :=
    contDiff_pi.mpr fun i ↦ hX_cd.comp (contDiff_apply ℝ (fun _ : Fin n ↦ E) i)
  have hY'_cd : ContDiff ℝ 1 (fun x : Fin n → E ↦ (Y' x : Fin n → E)) :=
    contDiff_pi.mpr fun i ↦ hY_cd.comp (contDiff_apply ℝ (fun _ : Fin n ↦ E) i)
  have hX'_md : ContMDiff 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E).tangent 1 (T% X') :=
    (contMDiff_vectorSpace_iff_contDiff (V := X')).mpr hX'_cd
  have hY'_md : ContMDiff 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E).tangent 1 (T% Y') :=
    (contMDiff_vectorSpace_iff_contDiff (V := Y')).mpr hY'_cd
  have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    simp
  have : IsManifold 𝓘(ℝ, Fin n → E) (minSmoothness ℝ 2) ↥U := IsManifold.of_le (n := ∞) h2le
  have : IsManifold 𝓘(ℝ, Fin n → E) (minSmoothness ℝ 2) (Fin n → E) :=
    IsManifold.of_le (n := ∞) h2le
  funext p
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := (Subtype.val : ↥U → Fin n → E))
    (contMDiff_subtype_val (n := ∞) (U := U)).contMDiffAt h2le
    ((contMDiff_liftVectorFieldOn U hX).mdifferentiable one_ne_zero p)
    ((contMDiff_liftVectorFieldOn U hY).mdifferentiable one_ne_zero p)
    (hX'_md.mdifferentiable one_ne_zero p.1)
    (hY'_md.mdifferentiable one_ne_zero p.1)
    (Eventually.of_forall fun q ↦ by rw [mfderiv_opens_subtypeVal_apply]; rfl)
    (Eventually.of_forall fun q ↦ by rw [mfderiv_opens_subtypeVal_apply]; rfl)
  rw [mfderiv_opens_subtypeVal_apply] at hrel
  rw [hrel, VectorField.mlieBracket_eq_lieBracket]
  funext i
  rw [liftVectorFieldOn_apply, VectorField.mlieBracket_eq_lieBracket]
  change (fderiv ℝ Y' p.1 (X' p.1) - fderiv ℝ X' p.1 (Y' p.1)) i =
    fderiv ℝ Y (p.1 i) (X (p.1 i)) - fderiv ℝ X (p.1 i) (Y (p.1 i))
  have hcomp_deriv (Z : E → E) (hZ : ContDiff ℝ 1 Z) (v : Fin n → E) :
      fderiv ℝ (fun x : Fin n → E ↦ fun j : Fin n ↦ Z (x j)) p.1 v i =
        fderiv ℝ Z (p.1 i) (v i) := by
    have hZ_diff : DifferentiableAt ℝ Z (p.1 i) :=
      (hZ.differentiable one_ne_zero) (p.1 i)
    have hproj : HasFDerivAt (fun x : Fin n → E ↦ x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) p.1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i).hasFDerivAt
    have hcomp : HasFDerivAt (fun x : Fin n → E ↦ Z (x i))
        ((fderiv ℝ Z (p.1 i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i)) p.1 :=
      hZ_diff.hasFDerivAt.comp p.1 hproj
    have hpi_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun x : Fin n → E ↦ Z (x j)) p.1 :=
      fun j ↦ ((hZ.differentiable one_ne_zero) (p.1 j)).comp p.1
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j).differentiableAt
    rw [fderiv_pi hpi_diff, ContinuousLinearMap.pi_apply, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change fderiv ℝ Y' p.1 (X' p.1) i - fderiv ℝ X' p.1 (Y' p.1) i = _
  rw [hcomp_deriv Y hY_cd (X' p.1), hcomp_deriv X hX_cd (Y' p.1)]

/-- **Diagonal-Lift Lie Algebra Homomorphism**: The canonical diagonal lift
`ℓ : Γ(T E) → Γ(T LM^n(E))` preserves the Lie bracket of smooth (`C^1`) vector fields:
`[ℓ X, ℓ Y] = ℓ [X, Y]`. -/
theorem mlieBracket_liftVectorField [CompleteSpace E]
    {X Y : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin n → E) (liftVectorField n X) (liftVectorField n Y) =
      liftVectorField n (VectorField.mlieBracket 𝓘(ℝ, E) X Y) :=
  mlieBracket_liftVectorFieldOn (LandmarkManifold n E) hX hY

/-- The diagonal lift preserves `Manifold.InBracketClosure` for smooth (`C^∞`) families. -/
theorem inBracketClosure_liftVectorFieldOn [CompleteSpace E]
    (U : TopologicalSpace.Opens (Fin n → E))
    {ℱ : Set (Π x : E, TangentSpace 𝓘(ℝ, E) x)}
    (hℱ : ∀ X ∈ ℱ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X))
    {W : Π x : E, TangentSpace 𝓘(ℝ, E) x} (hW : Manifold.InBracketClosure 𝓘(ℝ, E) ℱ W) :
    Manifold.InBracketClosure 𝓘(ℝ, Fin n → E) (liftVectorFieldOn U '' ℱ)
      (liftVectorFieldOn U W) := by
  induction hW with
  | of_mem hX => exact .of_mem ⟨_, hX, rfl⟩
  | zero => exact .zero
  | add _ _ ihV ihW => exact ihV.add ihW
  | smul c _ ihV => exact ihV.smul c
  | @bracket V₁ V₂ hV₁ hV₂ ihV₁ ihV₂ =>
    rw [← mlieBracket_liftVectorFieldOn U
      ((hV₁.contMDiff hℱ).of_le (by simp)) ((hV₂.contMDiff hℱ).of_le (by simp))]
    exact ihV₁.bracket ihV₂

/-- The `j`-th standard coordinate vector field `∂_j` on `EuclideanSpace ℝ (Fin d)`. -/
def coordPartial {d : ℕ} (j : Fin d) :
    Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  fun _ ↦ EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `coordPartial`. -/
lemma coordPartial_def {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j x = EuclideanSpace.single j (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `coordPartial`. -/
@[simp]
lemma coordPartial_apply {d : ℕ} (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.ofLp (coordPartial j x) k = if k = j then 1 else 0 := by
  change WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)) k = if k = j then 1 else 0
  simp [EuclideanSpace.single]

/-- Coordinate vector field `∂^i_j` on `LandmarkManifold n (ℝ^d)` pointing
in the `j`-th Euclidean coordinate of the `i`-th landmark. -/
def landmarkPartial {n d : ℕ} (i : Fin n) (j : Fin d) :
    Π p : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))),
      TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) p :=
  fun _ ↦ Pi.single i (EuclideanSpace.single j (1 : ℝ))

/-- The coordinate fields `{∂^i_j}` span the entire tangent space at every landmark point. -/
lemma span_landmarkPartial_eq_top {n d : ℕ}
    (p : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d)))) :
    Submodule.span ℝ {v | ∃ (i : Fin n) (j : Fin d), landmarkPartial i j p = v} = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin n, ∑ j : Fin d, (v i j) • landmarkPartial i j p := by
    funext i
    apply PiLp.ext
    intro j
    change (v i).ofLp j =
      ((∑ i', ∑ j', (v i').ofLp j' • Pi.single i' (EuclideanSpace.single j' (1 : ℝ))) i).ofLp j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, rfl⟩)

/-- The coordinate vector fields `∂^i_j` commute pairwise: `[∂^{i₁}_{j₁}, ∂^{i₂}_{j₂}] = 0`. -/
lemma mlieBracket_landmarkPartial {n d : ℕ} (i₁ i₂ : Fin n) (j₁ j₂ : Fin d) :
    VectorField.mlieBracket 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      (landmarkPartial i₁ j₁) (landmarkPartial i₂ j₂) = 0 := by
  have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    simp
  have : IsManifold 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) (minSmoothness ℝ 2)
      ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))) := IsManifold.of_le (n := ∞) h2le
  have : IsManifold 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) (minSmoothness ℝ 2)
      (Fin n → EuclideanSpace ℝ (Fin d)) := IsManifold.of_le (n := ∞) h2le
  have hconst_md (i : Fin n) (j : Fin d) :
      ContMDiff 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
        𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)).tangent 1
        (T% (landmarkPartial (n := n) (d := d) i j)) := by
    intro p
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    exact contMDiffAt_const.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ trivializationAt_opens_snd _ p q _)
  funext p
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := (Subtype.val : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))) →
      Fin n → EuclideanSpace ℝ (Fin d)))
    (V := landmarkPartial i₁ j₁) (W := landmarkPartial i₂ j₂)
    (V' := fun _ ↦ Pi.single i₁ (EuclideanSpace.single j₁ (1 : ℝ)))
    (W' := fun _ ↦ Pi.single i₂ (EuclideanSpace.single j₂ (1 : ℝ)))
    (contMDiff_subtype_val (n := ∞)).contMDiffAt h2le
    ((hconst_md i₁ j₁).mdifferentiable one_ne_zero p)
    ((hconst_md i₂ j₂).mdifferentiable one_ne_zero p)
    (((contMDiff_vectorSpace_iff_contDiff (n := (1 : ℕ∞ω))).mpr
      contDiff_const).mdifferentiable one_ne_zero p.1)
    (((contMDiff_vectorSpace_iff_contDiff (n := (1 : ℕ∞ω))).mpr
      contDiff_const).mdifferentiable one_ne_zero p.1)
    (Eventually.of_forall fun q ↦ by rw [mfderiv_opens_subtypeVal_apply]; rfl)
    (Eventually.of_forall fun q ↦ by rw [mfderiv_opens_subtypeVal_apply]; rfl)
  rw [mfderiv_opens_subtypeVal_apply] at hrel
  rw [hrel, VectorField.mlieBracket_const_model_space]
  rfl

end DiagonalLift

section SimultaneousFlows

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every maximal-flow time of the lifted field `ℓ X` on `U ⊆ (Fin n → E)` lies in the maximal
flow domain of `X` at every landmark coordinate `p.1 i`. -/
theorem mem_flowDomain_of_liftVectorFieldOn (U : TopologicalSpace.Opens (Fin n → E))
    {X : Π x : E, TangentSpace 𝓘(ℝ, E) x} {t : ℝ} {p : ↥U}
    (ht : (t, p) ∈ TauCeti.flowDomain (liftVectorFieldOn U X)) (i : Fin n) :
    (t, p.1 i) ∈ TauCeti.flowDomain X := by
  rw [TauCeti.mem_flowDomain] at ht ⊢
  exact ((contMDiff_opens_coord U i).mdifferentiable (by simp)).maximalIntegralCurveInterval_subset
    (fun q ↦ by rw [mfderiv_opens_coord_apply]; rfl) p ht

/-- **Simultaneous Flow Identity (`ℓ e^X = e^{ℓ X}`)**: On the maximal flow domain of `ℓ X`,
the `i`-th coordinate of the lifted flow equals the maximal flow of `X` starting at `p.1 i`. -/
theorem flowOf_liftVectorFieldOn_apply (U : TopologicalSpace.Opens (Fin n → E))
    {X : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X)) {t : ℝ} {p : ↥U}
    (ht : (t, p) ∈ TauCeti.flowDomain (liftVectorFieldOn U X)) (i : Fin n) :
    (TauCeti.flowOf (liftVectorFieldOn U X) t p).1 i = TauCeti.flowOf X t (p.1 i) :=
  ((contMDiff_opens_coord U i).mdifferentiable (by simp)).apply_flowOf hX
    (fun q ↦ by rw [mfderiv_opens_coord_apply]; rfl) ht

/-- Evaluation of the alternating flow in the paper's left-to-right composition order:
`e^{s_0 X} ∘ e^{t_0 Y} ∘ ⋯ ∘ e^{s_{l-1} X} ∘ e^{t_{l-1} Y}(x)`. -/
def evalPaperAlternatingFlow {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ}, (Fin l → ℝ) → (Fin l → ℝ) → M → M
  | 0, _, _, x => x
  | _ + 1, s, t, x =>
      TauCeti.flowOf X (s 0)
        (TauCeti.flowOf Y (t 0)
          (evalPaperAlternatingFlow I X Y (Fin.tail s) (Fin.tail t) x))

/-- Domain-validity predicate for `evalPaperAlternatingFlow`, ensuring every intermediate step in
`e^{s_0 X} ∘ e^{t_0 Y} ∘ ⋯ ∘ e^{s_{l-1} X} ∘ e^{t_{l-1} Y}(x)` lies in the maximal flow domains. -/
def PaperAlternatingFlowValid {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ}, (Fin l → ℝ) → (Fin l → ℝ) → M → Prop
  | 0, _, _, _ => True
  | _ + 1, s, t, x =>
      PaperAlternatingFlowValid I X Y (Fin.tail s) (Fin.tail t) x ∧
      (t 0, evalPaperAlternatingFlow I X Y (Fin.tail s) (Fin.tail t) x) ∈ TauCeti.flowDomain Y ∧
      (s 0, TauCeti.flowOf Y (t 0)
        (evalPaperAlternatingFlow I X Y (Fin.tail s) (Fin.tail t) x)) ∈ TauCeti.flowDomain X

@[simp]
lemma evalPaperAlternatingFlow_zero {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) (s t : Fin 0 → ℝ) (x : M) :
    evalPaperAlternatingFlow I X Y s t x = x :=
  rfl

@[simp]
lemma evalPaperAlternatingFlow_succ {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) {l : ℕ} (s t : Fin (l + 1) → ℝ) (x : M) :
    evalPaperAlternatingFlow I X Y s t x =
      TauCeti.flowOf X (s 0)
        (TauCeti.flowOf Y (t 0)
          (evalPaperAlternatingFlow I X Y (Fin.tail s) (Fin.tail t) x)) :=
  rfl

@[simp]
lemma paperAlternatingFlowValid_zero {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) (s t : Fin 0 → ℝ) (x : M) :
    PaperAlternatingFlowValid I X Y s t x ↔ True :=
  Iff.rfl

@[simp]
lemma paperAlternatingFlowValid_succ {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) {l : ℕ} (s t : Fin (l + 1) → ℝ) (x : M) :
    PaperAlternatingFlowValid I X Y s t x ↔
      PaperAlternatingFlowValid I X Y (Fin.tail s) (Fin.tail t) x ∧
      (t 0, evalPaperAlternatingFlow I X Y (Fin.tail s) (Fin.tail t) x) ∈ TauCeti.flowDomain Y ∧
      (s 0, TauCeti.flowOf Y (t 0)
        (evalPaperAlternatingFlow I X Y (Fin.tail s) (Fin.tail t) x)) ∈ TauCeti.flowDomain X :=
  Iff.rfl

private lemma fin_snoc_zero_of_succ {α : Type*} {l : ℕ} (s : Fin (l + 1) → α) (a : α) :
    Fin.snoc (α := fun _ ↦ α) s a 0 = s 0 := by
  have h0 : (0 : Fin (l + 2)) = Fin.castSucc (0 : Fin (l + 1)) := rfl
  rw [h0, Fin.snoc_castSucc]

private lemma fin_tail_snoc_of_succ {α : Type*} {l : ℕ} (s : Fin (l + 1) → α) (a : α) :
    Fin.tail (Fin.snoc (α := fun _ ↦ α) s a) = Fin.snoc (α := fun _ ↦ α) (Fin.tail s) a := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [Fin.tail, Fin.succ_last]
  · change Fin.snoc (α := fun _ ↦ α) s a j.castSucc.succ =
      Fin.snoc (α := fun _ ↦ α) (Fin.tail s) a j.castSucc
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

private lemma evalPaperAlternatingFlow_snoc {F H M : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    [TopologicalSpace M] [ChartedSpace H M] (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ} (s t : Fin l → ℝ) (sLast tLast : ℝ) (x : M),
      evalPaperAlternatingFlow I X Y (Fin.snoc s sLast) (Fin.snoc t tLast) x =
        evalPaperAlternatingFlow I X Y s t (TauCeti.flowOf X sLast (TauCeti.flowOf Y tLast x))
  | 0, _, _, _, _, _ => rfl
  | _ + 1, s, t, sLast, tLast, x => by
    rw [evalPaperAlternatingFlow_succ, fin_snoc_zero_of_succ, fin_snoc_zero_of_succ,
      fin_tail_snoc_of_succ, fin_tail_snoc_of_succ,
      evalPaperAlternatingFlow_snoc I X Y (Fin.tail s) (Fin.tail t) sLast tLast x,
      evalPaperAlternatingFlow_succ]

private lemma paperAlternatingFlowValid_snoc {F H M : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    [TopologicalSpace M] [ChartedSpace H M] (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ} (s t : Fin l → ℝ) (sLast tLast : ℝ) (x : M),
      PaperAlternatingFlowValid I X Y (Fin.snoc s sLast) (Fin.snoc t tLast) x ↔
        (tLast, x) ∈ TauCeti.flowDomain Y ∧
        (sLast, TauCeti.flowOf Y tLast x) ∈ TauCeti.flowDomain X ∧
        PaperAlternatingFlowValid I X Y s t (TauCeti.flowOf X sLast (TauCeti.flowOf Y tLast x))
  | 0, _, _, _, _, _ => by
    simp only [paperAlternatingFlowValid_succ, paperAlternatingFlowValid_zero,
      evalPaperAlternatingFlow_zero, Fin.snoc_zero, true_and, and_true]
  | _ + 1, s, t, sLast, tLast, x => by
    rw [paperAlternatingFlowValid_succ, fin_snoc_zero_of_succ, fin_snoc_zero_of_succ,
      fin_tail_snoc_of_succ, fin_tail_snoc_of_succ, evalPaperAlternatingFlow_snoc,
      paperAlternatingFlowValid_snoc I X Y (Fin.tail s) (Fin.tail t) sLast tLast x,
      paperAlternatingFlowValid_succ]
    tauto

/-- Reversing the time-parameter tuples converts `Manifold.evalAlternatingFlow` into
`evalPaperAlternatingFlow`. -/
lemma evalPaperAlternatingFlow_rev {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ} (s t : Fin l → ℝ) (x : M),
      evalPaperAlternatingFlow I X Y (s ∘ Fin.rev) (t ∘ Fin.rev) x =
        Manifold.evalAlternatingFlow I X Y s t x
  | 0, _, _, _ => rfl
  | l + 1, s, t, x => by
    have hs : s ∘ Fin.rev = Fin.snoc (Fin.tail s ∘ Fin.rev) (s 0) := by
      funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp [Fin.rev_castSucc, Fin.tail]
    have ht : t ∘ Fin.rev = Fin.snoc (Fin.tail t ∘ Fin.rev) (t 0) := by
      funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp [Fin.rev_castSucc, Fin.tail]
    rw [hs, ht, evalPaperAlternatingFlow_snoc, evalPaperAlternatingFlow_rev,
      Manifold.evalAlternatingFlow_succ]

/-- Reversing the time-parameter tuples converts `Manifold.AlternatingFlowValid` into
`PaperAlternatingFlowValid`. -/
lemma paperAlternatingFlowValid_rev {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ} (s t : Fin l → ℝ) (x : M),
      PaperAlternatingFlowValid I X Y (s ∘ Fin.rev) (t ∘ Fin.rev) x ↔
        Manifold.AlternatingFlowValid I X Y s t x
  | 0, _, _, _ => Iff.rfl
  | l + 1, s, t, x => by
    have hs : s ∘ Fin.rev = Fin.snoc (Fin.tail s ∘ Fin.rev) (s 0) := by
      funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp [Fin.rev_castSucc, Fin.tail]
    have ht : t ∘ Fin.rev = Fin.snoc (Fin.tail t ∘ Fin.rev) (t 0) := by
      funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp [Fin.rev_castSucc, Fin.tail]
    rw [hs, ht, paperAlternatingFlowValid_snoc, paperAlternatingFlowValid_rev,
      Manifold.alternatingFlowValid_succ]

/-- Coordinate projection of `PaperAlternatingFlowValid` and `evalPaperAlternatingFlow` from the
lifted fields `(ℓ X, ℓ Y)` on `U` down to `(X, Y)` on `E`. -/
lemma paperAlternatingFlow_coord_of_lift (U : TopologicalSpace.Opens (Fin n → E))
    {X Y : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y)) :
    ∀ {l : ℕ} {s t : Fin l → ℝ} {p : ↥U},
      PaperAlternatingFlowValid 𝓘(ℝ, Fin n → E) (liftVectorFieldOn U X) (liftVectorFieldOn U Y)
        s t p →
      ∀ i : Fin n,
        PaperAlternatingFlowValid 𝓘(ℝ, E) X Y s t (p.1 i) ∧
        evalPaperAlternatingFlow 𝓘(ℝ, E) X Y s t (p.1 i) =
          (evalPaperAlternatingFlow 𝓘(ℝ, Fin n → E)
            (liftVectorFieldOn U X) (liftVectorFieldOn U Y) s t p).1 i
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | _ + 1, s, t, p, ⟨hval_tail, ht_dom, hs_dom⟩, i => by
    obtain ⟨hval_i, heq_i⟩ := paperAlternatingFlow_coord_of_lift U hX hY hval_tail i
    have ht_i : (t 0, evalPaperAlternatingFlow 𝓘(ℝ, E) X Y (Fin.tail s) (Fin.tail t) (p.1 i)) ∈
        TauCeti.flowDomain Y := by
      rw [heq_i]
      exact mem_flowDomain_of_liftVectorFieldOn U ht_dom i
    have hY_eq :
        TauCeti.flowOf Y (t 0)
            (evalPaperAlternatingFlow 𝓘(ℝ, E) X Y (Fin.tail s) (Fin.tail t) (p.1 i)) =
          (TauCeti.flowOf (liftVectorFieldOn U Y) (t 0)
            (evalPaperAlternatingFlow 𝓘(ℝ, Fin n → E)
              (liftVectorFieldOn U X) (liftVectorFieldOn U Y)
              (Fin.tail s) (Fin.tail t) p)).1 i := by
      rw [heq_i]
      exact (flowOf_liftVectorFieldOn_apply U hY ht_dom i).symm
    have hs_i :
        (s 0, TauCeti.flowOf Y (t 0)
          (evalPaperAlternatingFlow 𝓘(ℝ, E) X Y (Fin.tail s) (Fin.tail t) (p.1 i))) ∈
          TauCeti.flowDomain X := by
      rw [hY_eq]
      exact mem_flowDomain_of_liftVectorFieldOn U hs_dom i
    refine ⟨⟨hval_i, ht_i, hs_i⟩, ?_⟩
    simp only [evalPaperAlternatingFlow_succ]
    rw [hY_eq]
    exact (flowOf_liftVectorFieldOn_apply U hX hs_dom i).symm

/-- Any two configurations in the same `{ℓ X, ℓ Y}`-flow orbit on `U` are linked simultaneously
on every landmark `i : Fin n` by a single valid nonempty alternating flow composition
`e^{s_0 X} ∘ e^{t_0 Y} ∘ ⋯ ∘ e^{s_{l-1} X} ∘ e^{t_{l-1} Y}(p_i) = q_i`. -/
theorem exists_paperAlternatingFlow_of_flowReachable [CompleteSpace E]
    (U : TopologicalSpace.Opens (Fin n → E))
    {X Y : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y))
    {p q : ↥U}
    (hpq : Manifold.FlowReachable 𝓘(ℝ, Fin n → E)
      {liftVectorFieldOn U X, liftVectorFieldOn U Y} p q) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, E) X Y s t (p.1 i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, E) X Y s t (p.1 i) = q.1 i := by
  obtain ⟨l, hl, s, t, hval, hev⟩ :=
    Manifold.exists_alternatingFlowValid_evalAlternatingFlow_eq
      (contMDiff_liftVectorFieldOn U hX) (contMDiff_liftVectorFieldOn U hY) hpq
  have hval' : PaperAlternatingFlowValid 𝓘(ℝ, Fin n → E)
      (liftVectorFieldOn U X) (liftVectorFieldOn U Y) (s ∘ Fin.rev) (t ∘ Fin.rev) p :=
    (paperAlternatingFlowValid_rev _ _ _ s t p).mpr hval
  have hev' : evalPaperAlternatingFlow 𝓘(ℝ, Fin n → E)
      (liftVectorFieldOn U X) (liftVectorFieldOn U Y) (s ∘ Fin.rev) (t ∘ Fin.rev) p = q :=
    (evalPaperAlternatingFlow_rev _ _ _ s t p).trans hev
  refine ⟨l, hl, s ∘ Fin.rev, t ∘ Fin.rev, fun i ↦ ?_⟩
  obtain ⟨hvi, hei⟩ := paperAlternatingFlow_coord_of_lift U hX hY hval' i
  exact ⟨hvi, hei.trans (congrArg (fun z : ↥U ↦ z.1 i) hev')⟩

end SimultaneousFlows

section PolynomialVectorFields

/-- Evaluation of a polynomial vector field `P : Fin d → MvPolynomial (Fin d) ℝ` as a smooth
vector field on `EuclideanSpace ℝ (Fin d)`. -/
def evalPolyVF (d : ℕ) (P : Fin d → MvPolynomial (Fin d) ℝ) :
    Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  fun x ↦ WithLp.toLp 2 (fun k ↦ MvPolynomial.eval (fun r ↦ x r) (P k))

/-- Coordinate evaluation of `evalPolyVF`. -/
@[simp, grind =]
lemma evalPolyVF_apply (d : ℕ) (P : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    WithLp.ofLp (evalPolyVF d P x) k = MvPolynomial.eval (fun r ↦ x r) (P k) :=
  rfl

/-- Algebraic Lie bracket of two polynomial vector fields on `ℝ^d`:
`[P, Q]_k = ∑_r (P_r · ∂_r Q_k - Q_r · ∂_r P_k)`. -/
def polyBracket (d : ℕ) (P Q : Fin d → MvPolynomial (Fin d) ℝ) :
    Fin d → MvPolynomial (Fin d) ℝ :=
  fun k ↦ ∑ r : Fin d, (P r * MvPolynomial.pderiv r (Q k) - Q r * MvPolynomial.pderiv r (P k))

/-- Coordinate evaluation of `polyBracket`. -/
@[simp, grind =]
lemma polyBracket_apply (d : ℕ) (P Q : Fin d → MvPolynomial (Fin d) ℝ) (k : Fin d) :
    polyBracket d P Q k =
      ∑ r : Fin d, (P r * MvPolynomial.pderiv r (Q k) - Q r * MvPolynomial.pderiv r (P k)) :=
  rfl

/-- `evalPolyVF` preserves zero. -/
@[simp]
lemma evalPolyVF_zero (d : ℕ) : evalPolyVF d 0 = 0 := by
  funext x
  apply PiLp.ext
  intro k
  change WithLp.ofLp (evalPolyVF d 0 x) k = WithLp.ofLp (0 : EuclideanSpace ℝ (Fin d)) k
  simp

/-- `evalPolyVF` preserves addition. -/
@[simp]
lemma evalPolyVF_add (d : ℕ) (P Q : Fin d → MvPolynomial (Fin d) ℝ) :
    evalPolyVF d (P + Q) = evalPolyVF d P + evalPolyVF d Q := by
  funext x
  apply PiLp.ext
  intro k
  change WithLp.ofLp (evalPolyVF d (P + Q) x) k =
    WithLp.ofLp (evalPolyVF d P x) k + WithLp.ofLp (evalPolyVF d Q x) k
  simp

/-- `evalPolyVF` preserves real scalar multiplication. -/
@[simp]
lemma evalPolyVF_smul (d : ℕ) (c : ℝ) (P : Fin d → MvPolynomial (Fin d) ℝ) :
    evalPolyVF d (c • P) = c • evalPolyVF d P := by
  funext x
  apply PiLp.ext
  intro k
  change WithLp.ofLp (evalPolyVF d (c • P) x) k = c * WithLp.ofLp (evalPolyVF d P x) k
  simp

/-- Evaluation of any multivariate polynomial on `EuclideanSpace ℝ (Fin d)` is `C^∞`. -/
lemma contDiff_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun r ↦ x r) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p r hp =>
    have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

/-- The Fréchet derivative of `x ↦ MvPolynomial.eval x p` at `x` in direction `v` equals
`∑ r, v r * MvPolynomial.eval x (MvPolynomial.pderiv r p)`. -/
lemma hasFDerivAt_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun r ↦ y r) p)
      (∑ r : Fin d,
        (MvPolynomial.eval (fun s ↦ x s) (MvPolynomial.pderiv r p)) •
          (EuclideanSpace.proj (𝕜 := ℝ) r)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ r : Fin d,
        (MvPolynomial.eval (fun s ↦ x s) (MvPolynomial.pderiv r (MvPolynomial.C a))) •
          (EuclideanSpace.proj (𝕜 := ℝ) r)) = 0 := by
      simp
    rw [h0]
    simpa only [MvPolynomial.eval_C] using hasFDerivAt_const a x
  | add p q hp hq =>
    have hsum := hp.add hq
    convert hsum using 1
    · funext y
      simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_add, map_add, add_smul]
  | mul_X p j hp =>
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hmul := hp.mul hcoord
    convert hmul using 1
    · funext y
      simp
    · ext v
      simp only [add_apply, smul_apply, sum_apply, smul_eq_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X,
        Pi.single_apply]
      have hsplit : ∀ r : Fin d,
          ((MvPolynomial.eval fun s ↦ x.ofLp s) (MvPolynomial.pderiv r p) * x.ofLp j +
            (MvPolynomial.eval fun s ↦ x.ofLp s) p *
              (MvPolynomial.eval fun s ↦ x.ofLp s) (if j = r then 1 else 0)) *
            (EuclideanSpace.proj (𝕜 := ℝ) r) v =
          x.ofLp j * ((MvPolynomial.eval fun s ↦ x.ofLp s) (MvPolynomial.pderiv r p) *
            (EuclideanSpace.proj (𝕜 := ℝ) r) v) +
          (if r = j then (MvPolynomial.eval fun s ↦ x.ofLp s) p *
            (EuclideanSpace.proj (𝕜 := ℝ) r) v else 0) := by
        intro r
        by_cases hr : r = j
        · subst hr
          simp
          ring
        · have hr' : j ≠ r := Ne.symm hr
          simp [hr, hr']
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, add_comm]

/-- Every polynomial vector field on `EuclideanSpace ℝ (Fin d)` is globally smooth (`C^∞`). -/
lemma contMDiff_evalPolyVF (d : ℕ) (P : Fin d → MvPolynomial (Fin d) ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (T% (evalPolyVF d P)) := by
  rw [contMDiff_vectorSpace_iff_contDiff]
  have hpi : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin d) ↦ fun k : Fin d ↦ MvPolynomial.eval (fun r ↦ x r) (P k)) :=
    contDiff_pi.mpr fun k ↦ contDiff_mvPolynomial_eval (P k)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hpi

/-- **Polynomial Lie Bracket Homomorphism**: The manifold Lie bracket of two polynomial vector
fields on `EuclideanSpace ℝ (Fin d)` equals the evaluation of their algebraic `polyBracket`. -/
theorem mlieBracket_evalPolyVF (d : ℕ) (P Q : Fin d → MvPolynomial (Fin d) ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (evalPolyVF d P) (evalPolyVF d Q) =
      evalPolyVF d (polyBracket d P Q) := by
  funext x
  rw [VectorField.mlieBracket_eq_lieBracket]
  have hfd (R : Fin d → MvPolynomial (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
      fderiv ℝ (evalPolyVF d R) x v k =
        ∑ r : Fin d, v r * MvPolynomial.eval (fun s ↦ x s) (MvPolynomial.pderiv r (R k)) := by
    have hcomp : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun s ↦ y s) (R k))
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (evalPolyVF d R) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
        (((contMDiff_vectorSpace_iff_contDiff (V := evalPolyVF d R)).mp
          (contMDiff_evalPolyVF d R)).differentiable (by simp) x).hasFDerivAt
    have heq := hcomp.unique (hasFDerivAt_mvPolynomial_eval (R k) x)
    have happ := DFunLike.congr_fun heq v
    simpa [mul_comm] using happ
  apply PiLp.ext
  intro k
  change (fderiv ℝ (evalPolyVF d Q) x (evalPolyVF d P x) -
    fderiv ℝ (evalPolyVF d P) x (evalPolyVF d Q x)) k =
    WithLp.ofLp (evalPolyVF d (polyBracket d P Q) x) k
  rw [PiLp.sub_apply, hfd Q (evalPolyVF d P x) k, hfd P (evalPolyVF d Q x) k,
    evalPolyVF_apply, polyBracket_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [evalPolyVF_apply]

end PolynomialVectorFields

end Papers.arxiv_2403_08090
