module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Geometry.Manifold.JetBundle.HigherOrder
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The 1-Jet Groupoid of a Smooth Manifold and Chart Representations in $GL(3, \mathbb{R})$

This module formalizes the 1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$ of a
smooth manifold $\mathcal{B}$ without boundary, its canonical equivalence with continuous linear
isomorphisms between tangent spaces, its bridge to `Manifold.HasSameJetAt` at order `1`, and its
chart-level representation in $GL(3, \mathbb{R})$ for 3-dimensional body manifolds, following
Marcelo Epstein, *Hypercubes, $n$-groupoids, and mixtures* (`arXiv:2409.10730`), proved under
standard Lean axioms.

## Main declarations

- **Pointed local diffeomorphisms and 1-jet equivalence**:
  - `Papers.arxiv_2409_10730.LocalDiffeoAt`: smooth partial diffeomorphisms from a
    neighborhood of `X` to a neighborhood of `Y` sending `X` to `Y`, with operations `id`, `trans`,
    and `symm`.
  - `Papers.arxiv_2409_10730.LocalDiffeoAt.toContinuousLinearEquiv`: the induced tangent-space
    isomorphism `TangentSpace I X ≃L[ℝ] TangentSpace I Y`.
  - `Papers.arxiv_2409_10730.SameOneJetAt`,
    `Papers.arxiv_2409_10730.sameOneJetAtSetoid`: equality of 1-jets at `X`.
  - `Papers.arxiv_2409_10730.sameOneJetAt_iff_hasSameJetAt`: bridge to
    `Manifold.HasSameJetAt I I 1 X f g` for global smooth local diffeomorphisms.
- **The 1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$**:
  - `Papers.arxiv_2409_10730.OneJetObj` and its `CategoryTheory.Groupoid` instance.
  - `Papers.arxiv_2409_10730.OneJetObj.homEquivLinearEquiv`: constructive bijection
    `(X ⟶ Y) ≃ (TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as)` preserving identities,
    composition, and inverses.
- **Chart representations in $GL(3, \mathbb{R})$**:
  - `Papers.arxiv_2409_10730.chartMatrix`: chart representation in `GL (Fin 3) ℝ` with
    `chartMatrix_id`, `chartMatrix_comp`, `chartMatrix_inv`, and
    `chartMatrix_vertexGroup_mulEquiv`.
  - `Papers.arxiv_2409_10730.singleChartMatrix`: single-chart specialization for manifolds
    modeled on `EuclideanSpace ℝ (Fin 3)` and an explicit non-vacuity check on
    `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`, Section 1, lines 83–88,
and Section 4, lines 389–394).

## Formalization Notes

None.
-/

public section

open CategoryTheory Filter Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2409_10730

section LocalDiffeos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (B : Type*) [TopologicalSpace B] [ChartedSpace H B]

/-- A smooth local diffeomorphism defined on an open neighborhood of `X` in `B` sending `X` to
`Y`. -/
structure LocalDiffeoAt (X Y : B) where
  /-- The underlying `C^∞` partial diffeomorphism on `B`. -/
  toPartialDiffeomorph : PartialDiffeomorph I I B B ∞
  /-- Membership of the source basepoint in the domain of definition. -/
  mem_source : X ∈ toPartialDiffeomorph.source
  /-- Value at the source basepoint. -/
  map_eq : toPartialDiffeomorph X = Y

variable {I B}

private lemma cast_clm_eq {X a b : B} (h : a = b)
    (f : TangentSpace I X →L[ℝ] TangentSpace I a) (v : TangentSpace I X) :
    tangentSpaceCastModel I b ((h ▸ f : TangentSpace I X →L[ℝ] TangentSpace I b) v) =
      tangentSpaceCastModel I a (f v) := by
  cases h
  rfl

private lemma cast_cle_eq {X a b : B} (h : a = b)
    (e : TangentSpace I X ≃L[ℝ] TangentSpace I a) (v : TangentSpace I X) :
    tangentSpaceCastModel I b ((h ▸ e : TangentSpace I X ≃L[ℝ] TangentSpace I b) v) =
      tangentSpaceCastModel I a (e v) := by
  cases h
  rfl

private lemma coe_cast_cle {X a b : B} (h : a = b)
    (e : TangentSpace I X ≃L[ℝ] TangentSpace I a) :
    ((h ▸ e : TangentSpace I X ≃L[ℝ] TangentSpace I b) :
        TangentSpace I X →L[ℝ] TangentSpace I b) =
      (h ▸ (e : TangentSpace I X →L[ℝ] TangentSpace I a) :
        TangentSpace I X →L[ℝ] TangentSpace I b) := by
  cases h
  rfl

namespace LocalDiffeoAt

/-- The identity pointed local diffeomorphism at `X`. -/
protected noncomputable def id (X : B) : LocalDiffeoAt I B X X where
  toPartialDiffeomorph :=
    { toPartialEquiv := PartialEquiv.refl B
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
  mem_source := Set.mem_univ X
  map_eq := rfl

/-- Underlying partial equivalence of `LocalDiffeoAt.id`. -/
theorem id_toPartialEquiv (X : B) :
    (LocalDiffeoAt.id X (I := I)).toPartialDiffeomorph.toPartialEquiv =
      PartialEquiv.refl B := by rfl

/-- Composition of pointed local diffeomorphisms from `X` to `Y` and from `Y` to `Z`. -/
protected noncomputable def trans {X Y Z : B}
    (Φ : LocalDiffeoAt I B X Y) (Ψ : LocalDiffeoAt I B Y Z) : LocalDiffeoAt I B X Z where
  toPartialDiffeomorph := Φ.toPartialDiffeomorph.trans Ψ.toPartialDiffeomorph
  mem_source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨Φ.mem_source, by simpa only [Set.mem_preimage, Φ.map_eq] using Ψ.mem_source⟩
  map_eq := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, Φ.map_eq, Ψ.map_eq]

/-- Definitional expansion of `LocalDiffeoAt.trans`. -/
theorem trans_toPartialDiffeomorph {X Y Z : B}
    (Φ : LocalDiffeoAt I B X Y) (Ψ : LocalDiffeoAt I B Y Z) :
    (Φ.trans Ψ).toPartialDiffeomorph =
      Φ.toPartialDiffeomorph.trans Ψ.toPartialDiffeomorph := by rfl

/-- Inverse of a pointed local diffeomorphism from `X` to `Y`. -/
protected noncomputable def symm {X Y : B} (Φ : LocalDiffeoAt I B X Y) :
    LocalDiffeoAt I B Y X where
  toPartialDiffeomorph := Φ.toPartialDiffeomorph.symm
  mem_source := by
    change Y ∈ Φ.toPartialDiffeomorph.target
    simpa only [← Φ.map_eq] using Φ.toPartialDiffeomorph.map_source Φ.mem_source
  map_eq := by
    change Φ.toPartialDiffeomorph.toPartialEquiv.symm Y = X
    simpa only [← Φ.map_eq] using Φ.toPartialDiffeomorph.left_inv Φ.mem_source

/-- Definitional expansion of `LocalDiffeoAt.symm`. -/
theorem symm_toPartialDiffeomorph {X Y : B} (Φ : LocalDiffeoAt I B X Y) :
    Φ.symm.toPartialDiffeomorph = Φ.toPartialDiffeomorph.symm := by rfl

/-- The tangent-space continuous linear equivalence induced by a pointed local diffeomorphism. -/
noncomputable def toContinuousLinearEquiv {X Y : B} (Φ : LocalDiffeoAt I B X Y) :
    TangentSpace I X ≃L[ℝ] TangentSpace I Y :=
  Φ.map_eq ▸
    (Φ.toPartialDiffeomorph.isLocalDiffeomorphAt I I ∞
      Φ.mem_source).mfderivToContinuousLinearEquiv (by simp)

/-- Defining formula for `LocalDiffeoAt.toContinuousLinearEquiv`. -/
theorem toContinuousLinearEquiv_def {X Y : B} (Φ : LocalDiffeoAt I B X Y) :
    Φ.toContinuousLinearEquiv =
      Φ.map_eq ▸
        (Φ.toPartialDiffeomorph.isLocalDiffeomorphAt I I ∞
          Φ.mem_source).mfderivToContinuousLinearEquiv (by simp) := by rfl

/-- Evaluation of `LocalDiffeoAt.toContinuousLinearEquiv` in model coordinates. -/
@[simp]
theorem toContinuousLinearEquiv_coe_castModel {X Y : B} (Φ : LocalDiffeoAt I B X Y)
    (v : TangentSpace I X) :
    tangentSpaceCastModel I Y (Φ.toContinuousLinearEquiv v) =
      tangentSpaceCastModel I (Φ.toPartialDiffeomorph X)
        (mfderiv I I Φ.toPartialDiffeomorph X v) := by
  rw [toContinuousLinearEquiv_def, cast_cle_eq Φ.map_eq]
  exact congrArg
    (fun T : TangentSpace I X →L[ℝ] TangentSpace I (Φ.toPartialDiffeomorph X) ↦
      tangentSpaceCastModel I (Φ.toPartialDiffeomorph X) (T v))
    ((Φ.toPartialDiffeomorph.isLocalDiffeomorphAt I I ∞
      Φ.mem_source).mfderivToContinuousLinearEquiv_coe (by simp))

/-- Underlying continuous linear map of `LocalDiffeoAt.toContinuousLinearEquiv`. -/
theorem toContinuousLinearEquiv_toContinuousLinearMap {X Y : B} (Φ : LocalDiffeoAt I B X Y) :
    (Φ.toContinuousLinearEquiv : TangentSpace I X →L[ℝ] TangentSpace I Y) =
      (Φ.map_eq ▸ mfderiv I I Φ.toPartialDiffeomorph X :
        TangentSpace I X →L[ℝ] TangentSpace I Y) := by
  rw [toContinuousLinearEquiv_def, coe_cast_cle]
  congr 1

/-- The tangent-space equivalence of the identity pointed local diffeomorphism is the identity. -/
@[simp]
theorem toContinuousLinearEquiv_id (X : B) :
    (LocalDiffeoAt.id X (I := I)).toContinuousLinearEquiv =
      ContinuousLinearEquiv.refl ℝ (TangentSpace I X) := by
  ext v
  apply (tangentSpaceCastModel I X).injective
  rw [toContinuousLinearEquiv_coe_castModel]
  have hid : (⇑(LocalDiffeoAt.id X (I := I)).toPartialDiffeomorph : B → B) = id := by rfl
  have hidX : (LocalDiffeoAt.id X (I := I)).toPartialDiffeomorph X = X := by rfl
  rw [hid, mfderiv_id]
  change tangentSpaceCastModel I ((LocalDiffeoAt.id X (I := I)).toPartialDiffeomorph X)
      (ContinuousLinearMap.id ℝ (TangentSpace I X) v) =
    tangentSpaceCastModel I X v
  rw [hidX]
  rfl

/-- The tangent-space equivalence of a composition is the composition of tangent-space
equivalences. -/
@[simp]
theorem toContinuousLinearEquiv_trans {X Y Z : B}
    (Φ : LocalDiffeoAt I B X Y) (Ψ : LocalDiffeoAt I B Y Z) :
    (Φ.trans Ψ).toContinuousLinearEquiv =
      Φ.toContinuousLinearEquiv.trans Ψ.toContinuousLinearEquiv := by
  obtain ⟨φ, hφ, rfl⟩ := Φ
  obtain ⟨ψ, hψ, rfl⟩ := Ψ
  ext v
  apply (tangentSpaceCastModel I (ψ (φ X))).injective
  rw [toContinuousLinearEquiv_coe_castModel, ContinuousLinearEquiv.trans_apply]
  have hcomp : ⇑(φ.trans ψ) = ⇑ψ ∘ ⇑φ := PartialDiffeomorph.coe_trans φ ψ
  have hdφ : MDifferentiableAt I I φ X := φ.mdifferentiableAt (by simp) hφ
  have hdψ : MDifferentiableAt I I ψ (φ X) := ψ.mdifferentiableAt (by simp) hψ
  rw [trans_toPartialDiffeomorph, hcomp, Function.comp_apply, mfderiv_comp X hdψ hdφ,
    ContinuousLinearMap.comp_apply]
  have h1 : (⟨φ, hφ, rfl⟩ : LocalDiffeoAt I B X (φ X)).toContinuousLinearEquiv v =
      mfderiv I I φ X v :=
    (tangentSpaceCastModel I (φ X)).injective
      (toContinuousLinearEquiv_coe_castModel ⟨φ, hφ, rfl⟩ v)
  have h2 := toContinuousLinearEquiv_coe_castModel ⟨ψ, hψ, rfl⟩
    ((⟨φ, hφ, rfl⟩ : LocalDiffeoAt I B X (φ X)).toContinuousLinearEquiv v)
  change (tangentSpaceCastModel I (ψ (φ X)))
      ((mfderiv I I ψ (φ X)) ((mfderiv I I φ X) v)) =
    (tangentSpaceCastModel I (ψ (φ X)))
      ((⟨ψ, hψ, rfl⟩ : LocalDiffeoAt I B (φ X) (ψ (φ X))).toContinuousLinearEquiv
        ((⟨φ, hφ, rfl⟩ : LocalDiffeoAt I B X (φ X)).toContinuousLinearEquiv v))
  rw [h2, h1]

/-- The tangent-space equivalence of the inverse pointed local diffeomorphism is the inverse
equivalence. -/
@[simp]
theorem toContinuousLinearEquiv_symm {X Y : B} (Φ : LocalDiffeoAt I B X Y) :
    Φ.symm.toContinuousLinearEquiv = Φ.toContinuousLinearEquiv.symm := by
  have hcomp : (Φ.symm.trans Φ).toContinuousLinearEquiv =
      ContinuousLinearEquiv.refl ℝ (TangentSpace I Y) := by
    ext v
    apply (tangentSpaceCastModel I Y).injective
    rw [toContinuousLinearEquiv_coe_castModel]
    have hev : ⇑(Φ.symm.trans Φ).toPartialDiffeomorph =ᶠ[𝓝 Y] id := by
      filter_upwards [(Φ.symm.trans Φ).toPartialDiffeomorph.open_source.mem_nhds
        (Φ.symm.trans Φ).mem_source] with z hz
      rw [trans_toPartialDiffeomorph, PartialDiffeomorph.coe_trans, Function.comp_apply,
        symm_toPartialDiffeomorph]
      rw [trans_toPartialDiffeomorph, PartialDiffeomorph.trans_source, symm_toPartialDiffeomorph]
        at hz
      exact Φ.toPartialDiffeomorph.right_inv hz.1
    have hderiv := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) hev
    have hmem : (Φ.symm.trans Φ).toPartialDiffeomorph Y = Y := (Φ.symm.trans Φ).map_eq
    rw [hderiv, mfderiv_id, ContinuousLinearMap.comp_id]
    have hcast : ∀ {a : B} (ha : id Y = a) (w : TangentSpace I (id Y)),
        tangentSpaceCastModel I a (tangentSpaceCast I (id Y) a w) =
          tangentSpaceCastModel I (id Y) w := by
      intro a ha _
      cases ha
      rfl
    exact hcast hmem.symm v
  rw [toContinuousLinearEquiv_trans] at hcomp
  ext v
  apply Φ.toContinuousLinearEquiv.injective
  have hv := congrArg (fun e ↦ e v) hcomp
  simpa only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearEquiv.apply_symm_apply] using hv

/-- Extract a `LocalDiffeoAt` witness from an `IsLocalDiffeomorphAt I I ∞` hypothesis. -/
noncomputable def ofIsLocalDiffeomorphAt {X Y : B} {f : B → B}
    (hf : IsLocalDiffeomorphAt I I ∞ f X) (hfX : f X = Y) : LocalDiffeoAt I B X Y where
  toPartialDiffeomorph := hf.localInverse.symm
  mem_source := hf.localInverse_mem_target
  map_eq := by
    change hf.localInverse.toPartialEquiv.symm X = Y
    have h1 : hf.localInverse (f X) = X := hf.localInverse_left_inv hf.localInverse_mem_target
    have h2 : hf.localInverse.toPartialEquiv.symm (hf.localInverse (f X)) = f X :=
      hf.localInverse.left_inv hf.localInverse_mem_source
    exact (congrArg hf.localInverse.toPartialEquiv.symm h1).symm.trans (h2.trans hfX)

/-- The tangent-space equivalence of `LocalDiffeoAt.ofIsLocalDiffeomorphAt` agrees with `mfderiv`
of the original map. -/
theorem toContinuousLinearEquiv_ofIsLocalDiffeomorphAt_castModel {X Y : B} {f : B → B}
    (hf : IsLocalDiffeomorphAt I I ∞ f X) (hfX : f X = Y) (v : TangentSpace I X) :
    tangentSpaceCastModel I Y ((ofIsLocalDiffeomorphAt hf hfX).toContinuousLinearEquiv v) =
      tangentSpaceCastModel I (f X) (mfderiv I I f X v) := by
  have hev : ⇑hf.localInverse.symm =ᶠ[𝓝 X] f := by
    have hcont : ContinuousAt f X := hf.contMDiffAt.continuousAt
    have hf_src : ∀ᶠ z in 𝓝 X, f z ∈ hf.localInverse.source :=
      hcont.preimage_mem_nhds (hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source)
    filter_upwards [hf.localInverse_eventuallyEq_left, hf_src] with z hinv hfz
    change hf.localInverse.toPartialEquiv.symm z = f z
    have hinv' : hf.localInverse (f z) = z := hinv
    exact (congrArg hf.localInverse.toPartialEquiv.symm hinv').symm.trans
      (hf.localInverse.left_inv hfz)
  have hderiv := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) hev
  rw [toContinuousLinearEquiv_coe_castModel]
  have hloc :
      (ofIsLocalDiffeomorphAt hf hfX).toPartialDiffeomorph = hf.localInverse.symm := by rfl
  have hfx_eq : hf.localInverse.symm X = f X := by
    change hf.localInverse.toPartialEquiv.symm X = f X
    have h1 : hf.localInverse (f X) = X := hf.localInverse_left_inv hf.localInverse_mem_target
    exact (congrArg hf.localInverse.toPartialEquiv.symm h1).symm.trans
      (hf.localInverse.left_inv hf.localInverse_mem_source)
  rw [hloc, hderiv, ContinuousLinearMap.comp_apply]
  have hcast : ∀ {a : B} (ha : f X = a) (w : TangentSpace I (f X)),
      tangentSpaceCastModel I a (tangentSpaceCast I (f X) a w) =
        tangentSpaceCastModel I (f X) w := by
    intro a ha _
    cases ha
    rfl
  exact hcast hfx_eq.symm (mfderiv I I f X v)

end LocalDiffeoAt

/-- Two pointed local diffeomorphisms from `X` to `Y` have the same 1-jet at `X` if they induce
the same continuous linear equivalence `TangentSpace I X ≃L[ℝ] TangentSpace I Y`. -/
def SameOneJetAt {X Y : B} (Φ Ψ : LocalDiffeoAt I B X Y) : Prop :=
  Φ.toContinuousLinearEquiv = Ψ.toContinuousLinearEquiv

/-- Definitional expansion of `SameOneJetAt`. -/
theorem sameOneJetAt_def {X Y : B} (Φ Ψ : LocalDiffeoAt I B X Y) :
    SameOneJetAt Φ Ψ ↔ Φ.toContinuousLinearEquiv = Ψ.toContinuousLinearEquiv := Iff.rfl

/-- `SameOneJetAt` is equivalent to agreement of `mfderiv` at `X` transported to `Y`. -/
theorem sameOneJetAt_iff_mfderiv {X Y : B} (Φ Ψ : LocalDiffeoAt I B X Y) :
    SameOneJetAt Φ Ψ ↔
      (Φ.map_eq ▸ mfderiv I I Φ.toPartialDiffeomorph X :
          TangentSpace I X →L[ℝ] TangentSpace I Y) =
        (Ψ.map_eq ▸ mfderiv I I Ψ.toPartialDiffeomorph X) := by
  rw [sameOneJetAt_def, ← Φ.toContinuousLinearEquiv_toContinuousLinearMap,
    ← Ψ.toContinuousLinearEquiv_toContinuousLinearMap]
  constructor
  · intro h
    rw [h]
  · intro h
    ext v
    exact congrArg (fun T : TangentSpace I X →L[ℝ] TangentSpace I Y ↦ T v) h

section

variable (I B)

/-- `SameOneJetAt` is an equivalence relation on `LocalDiffeoAt I B X Y`. -/
theorem sameOneJetAt_equivalence (X Y : B) :
    Equivalence (SameOneJetAt (I := I) (B := B) (X := X) (Y := Y)) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The `Setoid` of having the same 1-jet on `LocalDiffeoAt I B X Y`. -/
def sameOneJetAtSetoid (X Y : B) : Setoid (LocalDiffeoAt I B X Y) where
  r := SameOneJetAt
  iseqv := sameOneJetAt_equivalence I B X Y

end

/-- The relation underlying `sameOneJetAtSetoid` is `SameOneJetAt`. -/
@[simp]
theorem sameOneJetAtSetoid_rel {X Y : B} (Φ Ψ : LocalDiffeoAt I B X Y) :
    (sameOneJetAtSetoid I B X Y).r Φ Ψ ↔ SameOneJetAt Φ Ψ := Iff.rfl

/-- For global smooth maps `f, g : B → B` sending `X` to `Y`, agreement of their `mfderiv` at `X`
is equivalent to having the same 1-jet in the sense of `Manifold.HasSameJetAt`. -/
theorem mfderiv_eq_iff_hasSameJetAt
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B]
    {X Y : B} {f g : B → B}
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g)
    (hfX : f X = Y) (hgX : g X = Y) :
    (hfX ▸ mfderiv I I f X : TangentSpace I X →L[ℝ] TangentSpace I Y) =
        (hgX ▸ mfderiv I I g X) ↔
      Manifold.HasSameJetAt I I 1 X f g := by
  have hfgX : f X = g X := hfX.trans hgX.symm
  rw [Manifold.hasSameJetAt_iff_extChartAt hf hg]
  constructor
  · intro hderiv
    refine ⟨hfgX, fun k hk ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · ext m
      simp only [iteratedFDeriv_zero_apply, Function.comp_apply, extChartAt_to_inv, hfgX]
    · ext m
      simp only [iteratedFDeriv_one_apply]
      have hmf :
          tangentSpaceCastModel I (f X)
              (mfderiv I I f X ((tangentSpaceCastModel I X).symm (m 0))) =
            tangentSpaceCastModel I (g X)
              (mfderiv I I g X ((tangentSpaceCastModel I X).symm (m 0))) := by
        have h' := congrArg (fun T : TangentSpace I X →L[ℝ] TangentSpace I Y ↦
          tangentSpaceCastModel I Y (T ((tangentSpaceCastModel I X).symm (m 0)))) hderiv
        simpa only [cast_clm_eq hfX, cast_clm_eq hgX] using h'
      have hfd := ((hf X).mdifferentiableAt (by simp)).mfderiv
      have hgd := ((hg X).mdifferentiableAt (by simp)).mfderiv
      rw [hfd, hgd, I.range_eq_univ, fderivWithin_univ, fderivWithin_univ] at hmf
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, writtenInExtChartAt, hfgX] using hmf
  · rintro ⟨-, hjet⟩
    have h1 := hjet 1 le_rfl
    ext v
    apply (tangentSpaceCastModel I Y).injective
    rw [cast_clm_eq hfX, cast_clm_eq hgX]
    have hfd := ((hf X).mdifferentiableAt (by simp)).mfderiv
    have hgd := ((hg X).mdifferentiableAt (by simp)).mfderiv
    rw [hfd, hgd, I.range_eq_univ, fderivWithin_univ, fderivWithin_univ]
    have h1m := congrArg
      (fun T : E [×1]→L[ℝ] E ↦ T (fun _ ↦ tangentSpaceCastModel I X v)) h1
    simp only [iteratedFDeriv_one_apply] at h1m
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, writtenInExtChartAt, hfgX] using h1m

/-- Bridge between `SameOneJetAt` and `Manifold.HasSameJetAt I I 1 X f g` for global smooth maps
that are local diffeomorphisms at `X`. -/
theorem sameOneJetAt_iff_hasSameJetAt
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B]
    {X Y : B} {f g : B → B}
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g)
    (hf_loc : IsLocalDiffeomorphAt I I ∞ f X) (hg_loc : IsLocalDiffeomorphAt I I ∞ g X)
    (hfX : f X = Y) (hgX : g X = Y) :
    SameOneJetAt (LocalDiffeoAt.ofIsLocalDiffeomorphAt hf_loc hfX)
        (LocalDiffeoAt.ofIsLocalDiffeomorphAt hg_loc hgX) ↔
      Manifold.HasSameJetAt I I 1 X f g := by
  rw [← mfderiv_eq_iff_hasSameJetAt hf hg hfX hgX, sameOneJetAt_def]
  constructor
  · intro h
    ext v
    apply (tangentSpaceCastModel I Y).injective
    rw [cast_clm_eq hfX, cast_clm_eq hgX,
      ← LocalDiffeoAt.toContinuousLinearEquiv_ofIsLocalDiffeomorphAt_castModel hf_loc hfX v,
      ← LocalDiffeoAt.toContinuousLinearEquiv_ofIsLocalDiffeomorphAt_castModel hg_loc hgX v, h]
  · intro h
    ext v
    apply (tangentSpaceCastModel I Y).injective
    rw [LocalDiffeoAt.toContinuousLinearEquiv_ofIsLocalDiffeomorphAt_castModel hf_loc hfX v,
      LocalDiffeoAt.toContinuousLinearEquiv_ofIsLocalDiffeomorphAt_castModel hg_loc hgX v]
    have h' := congrArg (fun T : TangentSpace I X →L[ℝ] TangentSpace I Y ↦
      tangentSpaceCastModel I Y (T v)) h
    simpa only [cast_clm_eq hfX, cast_clm_eq hgX] using h'

end LocalDiffeos

section GroupoidStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Objects of the 1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$, wrapping
points of the base manifold `B` with model `I`. -/
@[ext]
structure OneJetObj (I : ModelWithCorners ℝ E H) (B : Type*) where
  /-- The underlying point of the base manifold. -/
  as : B

namespace OneJetObj

variable {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

/-- The 1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$ of a manifold `B`. -/
noncomputable instance instGroupoid : CategoryTheory.Groupoid (OneJetObj I B) where
  Hom X Y := Quotient (sameOneJetAtSetoid I B X.as Y.as)
  id X := Quotient.mk (sameOneJetAtSetoid I B X.as X.as) (LocalDiffeoAt.id X.as)
  comp {X Y Z} := Quotient.lift₂
    (fun Φ Ψ ↦ Quotient.mk (sameOneJetAtSetoid I B X.as Z.as) (Φ.trans Ψ))
    (fun Φ₁ Ψ₁ Φ₂ Ψ₂ hΦ hΨ ↦ Quotient.sound <| by
      change SameOneJetAt (Φ₁.trans Ψ₁) (Φ₂.trans Ψ₂)
      change SameOneJetAt Φ₁ Φ₂ at hΦ
      change SameOneJetAt Ψ₁ Ψ₂ at hΨ
      rw [sameOneJetAt_def, LocalDiffeoAt.toContinuousLinearEquiv_trans,
        LocalDiffeoAt.toContinuousLinearEquiv_trans, hΦ, hΨ])
  inv {X Y} := Quotient.lift
    (fun Φ ↦ Quotient.mk (sameOneJetAtSetoid I B Y.as X.as) Φ.symm)
    (fun Φ₁ Φ₂ hΦ ↦ Quotient.sound <| by
      change SameOneJetAt Φ₁.symm Φ₂.symm
      change SameOneJetAt Φ₁ Φ₂ at hΦ
      rw [sameOneJetAt_def, LocalDiffeoAt.toContinuousLinearEquiv_symm,
        LocalDiffeoAt.toContinuousLinearEquiv_symm, hΦ])
  id_comp {X Y} f := by
    induction f using Quotient.inductionOn with
    | h Φ =>
      apply Quotient.sound
      change SameOneJetAt ((LocalDiffeoAt.id X.as).trans Φ) Φ
      rw [sameOneJetAt_def, LocalDiffeoAt.toContinuousLinearEquiv_trans,
        LocalDiffeoAt.toContinuousLinearEquiv_id]
      ext v
      rfl
  comp_id {X Y} f := by
    induction f using Quotient.inductionOn with
    | h Φ =>
      apply Quotient.sound
      change SameOneJetAt (Φ.trans (LocalDiffeoAt.id Y.as)) Φ
      rw [sameOneJetAt_def, LocalDiffeoAt.toContinuousLinearEquiv_trans,
        LocalDiffeoAt.toContinuousLinearEquiv_id]
      ext v
      rfl
  assoc {W X Y Z} f g h := by
    induction f using Quotient.inductionOn with
    | h Φ =>
      induction g using Quotient.inductionOn with
      | h Ψ =>
        induction h using Quotient.inductionOn with
        | h Θ =>
          apply Quotient.sound
          change SameOneJetAt ((Φ.trans Ψ).trans Θ) (Φ.trans (Ψ.trans Θ))
          rw [sameOneJetAt_def, LocalDiffeoAt.toContinuousLinearEquiv_trans,
            LocalDiffeoAt.toContinuousLinearEquiv_trans,
            LocalDiffeoAt.toContinuousLinearEquiv_trans,
            LocalDiffeoAt.toContinuousLinearEquiv_trans]
          ext v
          rfl
  inv_comp {X Y} f := by
    induction f using Quotient.inductionOn with
    | h Φ =>
      apply Quotient.sound
      change SameOneJetAt (Φ.symm.trans Φ) (LocalDiffeoAt.id Y.as)
      simp [sameOneJetAt_def]
  comp_inv {X Y} f := by
    induction f using Quotient.inductionOn with
    | h Φ =>
      apply Quotient.sound
      change SameOneJetAt (Φ.trans Φ.symm) (LocalDiffeoAt.id X.as)
      simp [sameOneJetAt_def]

/-- Construct a 1-jet morphism from a pointed local diffeomorphism. -/
def mkHom {X Y : OneJetObj I B} (Φ : LocalDiffeoAt I B X.as Y.as) : X ⟶ Y :=
  Quotient.mk (sameOneJetAtSetoid I B X.as Y.as) Φ

/-- Defining formula for `OneJetObj.mkHom`. -/
theorem mkHom_def {X Y : OneJetObj I B} (Φ : LocalDiffeoAt I B X.as Y.as) :
    mkHom Φ = Quotient.mk (sameOneJetAtSetoid I B X.as Y.as) Φ := by rfl

/-- Two pointed local diffeomorphisms represent the same morphism iff they have the same 1-jet. -/
@[simp]
theorem mkHom_eq_iff {X Y : OneJetObj I B} (Φ Ψ : LocalDiffeoAt I B X.as Y.as) :
    mkHom Φ = mkHom Ψ ↔ SameOneJetAt Φ Ψ := by
  change Quotient.mk (sameOneJetAtSetoid I B X.as Y.as) Φ =
    Quotient.mk (sameOneJetAtSetoid I B X.as Y.as) Ψ ↔ _
  exact Quotient.eq

/-- Identity morphism in `OneJetObj I B`. -/
theorem id_def (X : OneJetObj I B) : (𝟙 X : X ⟶ X) = mkHom (LocalDiffeoAt.id X.as) := by rfl

/-- Composition of morphisms in `OneJetObj I B`. -/
theorem comp_def {X Y Z : OneJetObj I B}
    (Φ : LocalDiffeoAt I B X.as Y.as) (Ψ : LocalDiffeoAt I B Y.as Z.as) :
    mkHom Φ ≫ mkHom Ψ = mkHom (Φ.trans Ψ) := by rfl

/-- Inversion of morphisms in `OneJetObj I B`. -/
theorem inv_def {X Y : OneJetObj I B} (Φ : LocalDiffeoAt I B X.as Y.as) :
    CategoryTheory.Groupoid.inv (mkHom Φ) = mkHom Φ.symm := by rfl

/-- The tangent-space continuous linear equivalence associated to a 1-jet morphism. -/
noncomputable def toContinuousLinearEquiv {X Y : OneJetObj I B} (j : X ⟶ Y) :
    TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as :=
  Quotient.lift LocalDiffeoAt.toContinuousLinearEquiv (fun _ _ h ↦ h) j

/-- Evaluating `toContinuousLinearEquiv` on a quotient representative. -/
@[simp]
theorem toContinuousLinearEquiv_mkHom {X Y : OneJetObj I B}
    (Φ : LocalDiffeoAt I B X.as Y.as) :
    toContinuousLinearEquiv (mkHom Φ) = Φ.toContinuousLinearEquiv := by rfl

/-- `toContinuousLinearEquiv` is injective on 1-jet morphisms. -/
theorem toContinuousLinearEquiv_injective {X Y : OneJetObj I B} :
    Function.Injective (toContinuousLinearEquiv : (X ⟶ Y) → _) := by
  intro j₁ j₂ h
  induction j₁ using Quotient.inductionOn with
  | h Φ =>
    induction j₂ using Quotient.inductionOn with
    | h Ψ => exact Quotient.sound h

/-- Two 1-jet morphisms are equal iff their tangent-space linear equivalences coincide. -/
@[simp]
theorem toContinuousLinearEquiv_eq_iff {X Y : OneJetObj I B} (j₁ j₂ : X ⟶ Y) :
    toContinuousLinearEquiv j₁ = toContinuousLinearEquiv j₂ ↔ j₁ = j₂ :=
  toContinuousLinearEquiv_injective.eq_iff

/-- `toContinuousLinearEquiv` sends the identity 1-jet to the identity linear equivalence. -/
@[simp]
theorem toContinuousLinearEquiv_id (X : OneJetObj I B) :
    toContinuousLinearEquiv (𝟙 X : X ⟶ X) =
      ContinuousLinearEquiv.refl ℝ (TangentSpace I X.as) := by
  rw [id_def, toContinuousLinearEquiv_mkHom]
  exact LocalDiffeoAt.toContinuousLinearEquiv_id X.as

/-- `toContinuousLinearEquiv` sends composition in the 1-jet groupoid to composition of linear
equivalences. -/
@[simp]
theorem toContinuousLinearEquiv_comp {X Y Z : OneJetObj I B} (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) :
    toContinuousLinearEquiv (j₁ ≫ j₂) =
      (toContinuousLinearEquiv j₁).trans (toContinuousLinearEquiv j₂) := by
  induction j₁ using Quotient.inductionOn with
  | h Φ =>
    induction j₂ using Quotient.inductionOn with
    | h Ψ =>
      change toContinuousLinearEquiv (mkHom Φ ≫ mkHom Ψ) =
        (toContinuousLinearEquiv (mkHom Φ)).trans (toContinuousLinearEquiv (mkHom Ψ))
      rw [comp_def, toContinuousLinearEquiv_mkHom, toContinuousLinearEquiv_mkHom,
        toContinuousLinearEquiv_mkHom]
      exact LocalDiffeoAt.toContinuousLinearEquiv_trans Φ Ψ

/-- `toContinuousLinearEquiv` sends groupoid inversion to inverse linear equivalences. -/
@[simp]
theorem toContinuousLinearEquiv_inv {X Y : OneJetObj I B} (j : X ⟶ Y) :
    toContinuousLinearEquiv (CategoryTheory.inv j) =
      (toContinuousLinearEquiv j).symm := by
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  induction j using Quotient.inductionOn with
  | h Φ =>
    change toContinuousLinearEquiv (CategoryTheory.Groupoid.inv (mkHom Φ)) =
      (toContinuousLinearEquiv (mkHom Φ)).symm
    rw [inv_def, toContinuousLinearEquiv_mkHom, toContinuousLinearEquiv_mkHom]
    exact LocalDiffeoAt.toContinuousLinearEquiv_symm Φ

private noncomputable def translationPartialDiffeomorph (c : E) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toFun x := x + c
  invFun x := x - c
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' x _ := add_sub_cancel_right x c
  right_inv' x _ := sub_add_cancel x c
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

private lemma translationPartialDiffeomorph_apply (c v : E) :
    translationPartialDiffeomorph c v = v + c := by rfl

private lemma cle_toPartialDiffeomorph_apply (A : E ≃L[ℝ] E) (v : E) :
    (A.toPartialDiffeomorph (n := ∞)) v = A v := by
  rw [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  rfl

/-- Every continuous linear equivalence between tangent spaces is realized by a 1-jet morphism
on a boundaryless smooth manifold. -/
theorem toContinuousLinearEquiv_surjective
    [I.Boundaryless] [IsManifold I ∞ B] {X Y : OneJetObj I B} :
    Function.Surjective
      (toContinuousLinearEquiv : (X ⟶ Y) → (TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as)) := by
  intro L
  let L₀ : E ≃L[ℝ] E :=
    (tangentSpaceCastModel I X.as).symm.trans (L.trans (tangentSpaceCastModel I Y.as))
  let x₀ : E := extChartAt I X.as X.as
  let y₀ : E := extChartAt I Y.as Y.as
  let eX := TauCeti.extChartPartialDiffeomorph I ∞ X.as
  let eY := TauCeti.extChartPartialDiffeomorph I ∞ Y.as
  let aff : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    (translationPartialDiffeomorph (-x₀)).trans
      ((L₀.toPartialDiffeomorph (n := ∞)).trans (translationPartialDiffeomorph y₀))
  have haff_apply (u : E) : aff u = L₀ (u + (-x₀)) + y₀ := by
    simp only [aff, PartialDiffeomorph.coe_trans, Function.comp_apply,
      cle_toPartialDiffeomorph_apply, translationPartialDiffeomorph_apply]
  have haff_src : aff.source = Set.univ := by
    ext u
    simp [aff, translationPartialDiffeomorph,
      ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have haff_cont : Continuous aff := by
    rw [← continuousOn_univ, ← haff_src]
    exact aff.contMDiffOn.continuousOn
  let V : Set E := interior (extChartAt I Y.as).target
  let U : Set E := aff ⁻¹' V
  have hU_open : IsOpen U := isOpen_interior.preimage haff_cont
  let Φpd : PartialDiffeomorph I I B B ∞ := (eX.trans (aff.restrOpen U hU_open)).trans eY.symm
  have hx_int : I.IsInteriorPoint X.as := BoundarylessManifold.isInteriorPoint
  have hy_int : I.IsInteriorPoint Y.as := BoundarylessManifold.isInteriorPoint
  have hx_eX : X.as ∈ eX.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source I ∞ X.as).mpr hx_int
  have hy_eY : Y.as ∈ eY.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source I ∞ Y.as).mpr hy_int
  have hy₀_V : y₀ ∈ V := (ModelWithCorners.isInteriorPoint_iff (I := I)).mp hy_int
  have haff_x₀ : aff x₀ = y₀ := by simp [haff_apply]
  have hx₀_U : x₀ ∈ U := by simpa only [U, Set.mem_preimage, haff_x₀] using hy₀_V
  have hx_src : X.as ∈ Φpd.source := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source,
      PartialDiffeomorph.restrOpen_source, haff_src, Set.univ_inter]
    refine ⟨⟨hx_eX, ?_⟩, ?_⟩
    · simpa only [Set.mem_preimage, eX, TauCeti.coe_extChartPartialDiffeomorph] using hx₀_U
    · rw [Set.mem_preimage, PartialDiffeomorph.coe_trans, Function.comp_apply,
        PartialDiffeomorph.coe_restrOpen, PartialDiffeomorph.symm_toPartialEquiv,
        PartialEquiv.symm_source]
      have heX_X : eX X.as = x₀ := TauCeti.coe_extChartPartialDiffeomorph I ∞ X.as ▸ rfl
      have heY_tgt : eY.target = V := TauCeti.extChartPartialDiffeomorph_target I ∞ Y.as
      rw [heX_X, haff_x₀, heY_tgt]
      exact hy₀_V
  have hΦ_X : Φpd X.as = Y.as := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, PartialDiffeomorph.coe_trans,
      Function.comp_apply, PartialDiffeomorph.coe_restrOpen]
    have heX_X : eX X.as = x₀ := TauCeti.coe_extChartPartialDiffeomorph I ∞ X.as ▸ rfl
    rw [heX_X, haff_x₀]
    change (eY.toPartialEquiv.symm) y₀ = Y.as
    rw [TauCeti.extChartPartialDiffeomorph_symm_apply]
    exact extChartAt_to_inv Y.as
  let Φ : LocalDiffeoAt I B X.as Y.as := ⟨Φpd, hx_src, hΦ_X⟩
  refine ⟨mkHom Φ, ?_⟩
  ext v
  apply (tangentSpaceCastModel I Y.as).injective
  rw [toContinuousLinearEquiv_mkHom, Φ.toContinuousLinearEquiv_coe_castModel]
  have heX_md : MDiffAt (⇑eX) X.as := eX.mdifferentiableAt (by simp) hx_eX
  have haff_md : MDiffAt (⇑(aff.restrOpen U hU_open)) x₀ := by
    apply (aff.restrOpen U hU_open).mdifferentiableAt (by simp)
    rw [PartialDiffeomorph.restrOpen_source, haff_src]
    exact ⟨trivial, hx₀_U⟩
  have heYsymm_md : MDiffAt (⇑eY.symm) y₀ := by
    apply eY.symm.mdifferentiableAt (by simp)
    simpa only [eY, PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
      TauCeti.extChartPartialDiffeomorph_target] using hy₀_V
  have h1 : ⇑Φpd = ⇑eY.symm ∘ (⇑(aff.restrOpen U hU_open) ∘ ⇑eX) := by
    rw [PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_trans]
  have heX_X : (⇑eX) X.as = x₀ := TauCeti.coe_extChartPartialDiffeomorph I ∞ X.as ▸ rfl
  have haff_X : (⇑(aff.restrOpen U hU_open) ∘ ⇑eX) X.as = y₀ := by
    simp only [Function.comp_apply, PartialDiffeomorph.coe_restrOpen, heX_X, haff_x₀]
  have hcomp_md : MDiffAt (⇑(aff.restrOpen U hU_open) ∘ ⇑eX) X.as :=
    MDifferentiableAt.comp_of_eq X.as haff_md heX_md heX_X
  have h_mf :
      mfderiv I I (⇑Φpd) X.as v =
        mfderiv 𝓘(ℝ, E) I (⇑eY.symm) y₀
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑(aff.restrOpen U hU_open)) x₀
            (mfderiv I 𝓘(ℝ, E) (⇑eX) X.as v)) := by
    rw [h1, mfderiv_comp_apply_of_eq X.as heYsymm_md hcomp_md haff_X v,
      mfderiv_comp_apply_of_eq X.as haff_md heX_md heX_X v]
  have heX_deriv : mfderiv I 𝓘(ℝ, E) (⇑eX) X.as = ContinuousLinearMap.id ℝ _ := by
    have : ⇑eX = ⇑(extChartAt I X.as) := TauCeti.coe_extChartPartialDiffeomorph I ∞ X.as
    rw [this]
    exact mfderiv_extChartAt_self
  have heYsymm_deriv : mfderiv 𝓘(ℝ, E) I (⇑eY.symm) y₀ = ContinuousLinearMap.id ℝ _ := by
    have hcoe : (⇑eY.symm : E → B) = ⇑(extChartAt I Y.as).symm :=
      funext (TauCeti.extChartPartialDiffeomorph_symm_apply I ∞ Y.as)
    rw [hcoe, ← mfderivWithin_univ, ← I.range_eq_univ]
    exact mfderivWithin_range_extChartAt_symm
  have haff_fderiv : HasFDerivAt (⇑(aff.restrOpen U hU_open)) (L₀ : E →L[ℝ] E) x₀ := by
    have hfn : (⇑(aff.restrOpen U hU_open) : E → E) = fun u ↦ L₀ (u + (-x₀)) + y₀ :=
      funext fun u ↦ by rw [PartialDiffeomorph.coe_restrOpen, haff_apply]
    rw [hfn]
    have h1' : HasFDerivAt (fun u : E ↦ u + (-x₀)) (ContinuousLinearMap.id ℝ E) x₀ :=
      (hasFDerivAt_id x₀).add_const (-x₀)
    have h2' : HasFDerivAt (fun u : E ↦ L₀ (u + (-x₀))) (L₀ : E →L[ℝ] E) x₀ := by
      change HasFDerivAt (⇑(L₀ : E →L[ℝ] E) ∘ fun u : E ↦ u + (-x₀)) (L₀ : E →L[ℝ] E) x₀
      simpa only [ContinuousLinearMap.comp_id] using (L₀ : E →L[ℝ] E).hasFDerivAt.comp x₀ h1'
    exact h2'.add_const y₀
  have haff_deriv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑(aff.restrOpen U hU_open)) x₀ =
      (L₀ : E →L[ℝ] E) :=
    haff_fderiv.hasMFDerivAt.mfderiv
  have h_eX : mfderiv I 𝓘(ℝ, E) (⇑eX) X.as v = v :=
    congrArg (fun T : E →L[ℝ] E ↦ T v) heX_deriv
  have h_aff : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑(aff.restrOpen U hU_open)) x₀ v = L₀ v :=
    congrArg (fun T : E →L[ℝ] E ↦ T v) haff_deriv
  have h_eY : mfderiv 𝓘(ℝ, E) I (⇑eY.symm) y₀ (L₀ v) = L₀ v :=
    congrArg (fun T : E →L[ℝ] E ↦ T (L₀ v)) heYsymm_deriv
  rw [h_mf, h_eX, h_aff, h_eY]
  rfl

/-- Canonical bijection between 1-jet morphisms `X ⟶ Y` and tangent-space continuous linear
equivalences `TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as` on a boundaryless smooth manifold. -/
noncomputable def homEquivLinearEquiv
    [I.Boundaryless] [IsManifold I ∞ B] {X Y : OneJetObj I B} :
    (X ⟶ Y) ≃ (TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as) :=
  Equiv.ofBijective toContinuousLinearEquiv
    ⟨toContinuousLinearEquiv_injective, toContinuousLinearEquiv_surjective⟩

/-- `OneJetObj.homEquivLinearEquiv` evaluates to `OneJetObj.toContinuousLinearEquiv`. -/
@[simp]
theorem homEquivLinearEquiv_apply
    [I.Boundaryless] [IsManifold I ∞ B] {X Y : OneJetObj I B} (j : X ⟶ Y) :
    homEquivLinearEquiv j = toContinuousLinearEquiv j := by rfl

/-- `OneJetObj.homEquivLinearEquiv` preserves identities. -/
theorem homEquivLinearEquiv_id
    [I.Boundaryless] [IsManifold I ∞ B] (X : OneJetObj I B) :
    homEquivLinearEquiv (𝟙 X : X ⟶ X) =
      ContinuousLinearEquiv.refl ℝ (TangentSpace I X.as) := by
  simp

/-- `OneJetObj.homEquivLinearEquiv` preserves composition. -/
theorem homEquivLinearEquiv_comp
    [I.Boundaryless] [IsManifold I ∞ B] {X Y Z : OneJetObj I B} (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) :
    homEquivLinearEquiv (j₁ ≫ j₂) =
      (homEquivLinearEquiv j₁).trans (homEquivLinearEquiv j₂) := by
  simp

/-- `OneJetObj.homEquivLinearEquiv` preserves groupoid inverses. -/
theorem homEquivLinearEquiv_inv
    [I.Boundaryless] [IsManifold I ∞ B] {X Y : OneJetObj I B} (j : X ⟶ Y) :
    homEquivLinearEquiv (CategoryTheory.Groupoid.inv j) =
      (homEquivLinearEquiv j).symm := by
  simp

end OneJetObj

end GroupoidStructure

section ChartMatrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

/-- The linear automorphism of the model space `E` representing a 1-jet morphism `j : X ⟶ Y` in
maximal-atlas charts `eX` around `X.as` and `eY` around `Y.as`. -/
noncomputable def chartLinearEquiv
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) : E ≃L[ℝ] E :=
  let dX :=
    (eX.isLocalDiffeomorphAt_of_mem_maximalAtlas heX hX).mfderivToContinuousLinearEquiv (by simp)
  let dY :=
    (eY.isLocalDiffeomorphAt_of_mem_maximalAtlas heY hY).mfderivToContinuousLinearEquiv (by simp)
  (tangentSpaceCastModel I (eX X.as)).symm.trans
    ((dX.symm.trans ((OneJetObj.toContinuousLinearEquiv j).trans dY)).trans
      (tangentSpaceCastModel I (eY Y.as)))

/-- Definitional expansion of `chartLinearEquiv`. -/
theorem chartLinearEquiv_def
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) :
    chartLinearEquiv eX heX hX eY heY hY j =
      (tangentSpaceCastModel I (eX X.as)).symm.trans
        ((((eX.isLocalDiffeomorphAt_of_mem_maximalAtlas heX hX).mfderivToContinuousLinearEquiv
              (by simp)).symm.trans
            ((OneJetObj.toContinuousLinearEquiv j).trans
              ((eY.isLocalDiffeomorphAt_of_mem_maximalAtlas heY hY).mfderivToContinuousLinearEquiv
                (by simp)))).trans
          (tangentSpaceCastModel I (eY Y.as))) := by rfl

/-- In matching charts, the identity 1-jet maps to the identity linear equivalence. -/
@[simp]
theorem chartLinearEquiv_id
    {X : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source) :
    chartLinearEquiv eX heX hX eX heX hX (𝟙 X) = ContinuousLinearEquiv.refl ℝ E := by
  ext v
  simp [chartLinearEquiv_def]

/-- Functoriality of `chartLinearEquiv` under composition of 1-jets, cancelling the intermediate
chart differential at `Y`. -/
theorem chartLinearEquiv_comp
    {X Y Z : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (eZ : OpenPartialHomeomorph B H) (heZ : eZ ∈ IsManifold.maximalAtlas I ∞ B)
    (hZ : Z.as ∈ eZ.source)
    (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) :
    chartLinearEquiv eX heX hX eZ heZ hZ (j₁ ≫ j₂) =
      (chartLinearEquiv eX heX hX eY heY hY j₁).trans
        (chartLinearEquiv eY heY hY eZ heZ hZ j₂) := by
  ext v
  simp [chartLinearEquiv_def]

/-- Swapping charts inverts `chartLinearEquiv` on the groupoid inverse. -/
theorem chartLinearEquiv_inv
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) :
    chartLinearEquiv eY heY hY eX heX hX (CategoryTheory.Groupoid.inv j) =
      (chartLinearEquiv eX heX hX eY heY hY j).symm := by
  ext v
  simp [chartLinearEquiv_def]

/-- Injectivity of `chartLinearEquiv` for fixed charts. -/
theorem chartLinearEquiv_injective
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source) :
    Function.Injective (chartLinearEquiv eX heX hX eY heY hY) := by
  intro j₁ j₂ h
  apply OneJetObj.toContinuousLinearEquiv_injective
  let dX :=
    (eX.isLocalDiffeomorphAt_of_mem_maximalAtlas heX hX).mfderivToContinuousLinearEquiv (by simp)
  let dY :=
    (eY.isLocalDiffeomorphAt_of_mem_maximalAtlas heY hY).mfderivToContinuousLinearEquiv (by simp)
  ext v
  have hv := congrArg (fun L : E ≃L[ℝ] E ↦ L (tangentSpaceCastModel I (eX X.as) (dX v))) h
  rw [chartLinearEquiv_def, chartLinearEquiv_def] at hv
  dsimp only [dX, dY, ContinuousLinearEquiv.trans_apply] at hv
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hv
  exact dY.injective ((tangentSpaceCastModel I (eY Y.as)).injective hv)

/-- Surjectivity of `chartLinearEquiv` on a boundaryless smooth manifold. -/
theorem chartLinearEquiv_surjective
    [I.Boundaryless] [IsManifold I ∞ B] {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source) :
    Function.Surjective (chartLinearEquiv eX heX hX eY heY hY) := by
  intro L
  let dX :=
    (eX.isLocalDiffeomorphAt_of_mem_maximalAtlas heX hX).mfderivToContinuousLinearEquiv (by simp)
  let dY :=
    (eY.isLocalDiffeomorphAt_of_mem_maximalAtlas heY hY).mfderivToContinuousLinearEquiv (by simp)
  let T : TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as :=
    dX.trans ((tangentSpaceCastModel I (eX X.as)).trans
      (L.trans ((tangentSpaceCastModel I (eY Y.as)).symm.trans dY.symm)))
  refine ⟨OneJetObj.homEquivLinearEquiv.symm T, ?_⟩
  ext v
  rw [chartLinearEquiv_def]
  have hT : OneJetObj.toContinuousLinearEquiv (OneJetObj.homEquivLinearEquiv.symm T) = T :=
    OneJetObj.homEquivLinearEquiv.apply_symm_apply T
  dsimp only [ContinuousLinearEquiv.trans_apply]
  rw [hT]
  dsimp only [T, dX, dY]
  simp

/-- Matrix representation in `GL (Fin 3) ℝ` of a 1-jet morphism `j : X ⟶ Y` relative to a basis
`b : Module.Basis (Fin 3) ℝ E` and maximal-atlas charts `eX` around `X.as` and `eY` around
`Y.as`. -/
noncomputable def chartMatrix (b : Module.Basis (Fin 3) ℝ E)
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) : GL (Fin 3) ℝ :=
  (Matrix.GeneralLinearGroup.toLin' b).symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E).symm
      (chartLinearEquiv eX heX hX eY heY hY j).toLinearEquiv)

/-- Defining formula for `chartMatrix`. -/
theorem chartMatrix_def (b : Module.Basis (Fin 3) ℝ E)
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) :
    chartMatrix b eX heX hX eY heY hY j =
      (Matrix.GeneralLinearGroup.toLin' b).symm
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E).symm
          (chartLinearEquiv eX heX hX eY heY hY j).toLinearEquiv) := by rfl

/-- Action of `chartMatrix` in the basis `b` recovers `chartLinearEquiv`. -/
theorem chartMatrix_mulVec (b : Module.Basis (Fin 3) ℝ E)
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) (v : E) :
    Fintype.linearCombination ℝ ⇑b
        ((chartMatrix b eX heX hX eY heY hY j : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ b.repr v) =
      chartLinearEquiv eX heX hX eY heY hY j v := by
  rw [← Matrix.GeneralLinearGroup.toLin'_apply b, chartMatrix_def, MulEquiv.apply_symm_apply]
  rfl

/-- In matching charts, the identity 1-jet has chart matrix `1` in `GL (Fin 3) ℝ`. -/
@[simp]
theorem chartMatrix_id (b : Module.Basis (Fin 3) ℝ E)
    {X : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source) :
    chartMatrix b eX heX hX eX heX hX (𝟙 X) = 1 := by
  rw [chartMatrix_def, chartLinearEquiv_id]
  exact ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E).symm.trans
    (Matrix.GeneralLinearGroup.toLin' b).symm).map_one

/-- Composition of 1-jets multiplies their chart matrices in `GL (Fin 3) ℝ` with order reversed
between diagrammatic composition `≫` and left matrix multiplication. -/
theorem chartMatrix_comp (b : Module.Basis (Fin 3) ℝ E)
    {X Y Z : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (eZ : OpenPartialHomeomorph B H) (heZ : eZ ∈ IsManifold.maximalAtlas I ∞ B)
    (hZ : Z.as ∈ eZ.source)
    (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) :
    chartMatrix b eX heX hX eZ heZ hZ (j₁ ≫ j₂) =
      chartMatrix b eY heY hY eZ heZ hZ j₂ * chartMatrix b eX heX hX eY heY hY j₁ := by
  rw [chartMatrix_def, chartLinearEquiv_comp eX heX hX eY heY hY eZ heZ hZ]
  have hmul :
      ((chartLinearEquiv eX heX hX eY heY hY j₁).trans
        (chartLinearEquiv eY heY hY eZ heZ hZ j₂)).toLinearEquiv =
      (chartLinearEquiv eY heY hY eZ heZ hZ j₂).toLinearEquiv *
        (chartLinearEquiv eX heX hX eY heY hY j₁).toLinearEquiv := by
    ext v
    rfl
  rw [hmul, map_mul, map_mul]
  rfl

/-- Groupoid inversion corresponds to matrix inversion in `GL (Fin 3) ℝ`. -/
theorem chartMatrix_inv (b : Module.Basis (Fin 3) ℝ E)
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source)
    (j : X ⟶ Y) :
    chartMatrix b eY heY hY eX heX hX (CategoryTheory.Groupoid.inv j) =
      (chartMatrix b eX heX hX eY heY hY j)⁻¹ := by
  rw [chartMatrix_def, chartLinearEquiv_inv]
  have hinv :
      (chartLinearEquiv eX heX hX eY heY hY j).symm.toLinearEquiv =
        ((chartLinearEquiv eX heX hX eY heY hY j).toLinearEquiv)⁻¹ := rfl
  rw [hinv, map_inv, map_inv]
  rfl

/-- Injectivity of `chartMatrix` for fixed charts. -/
theorem chartMatrix_injective (b : Module.Basis (Fin 3) ℝ E)
    {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source) :
    Function.Injective (chartMatrix b eX heX hX eY heY hY) := by
  intro j₁ j₂ h
  apply chartLinearEquiv_injective eX heX hX eY heY hY
  have h1 := ((Matrix.GeneralLinearGroup.toLin' b).symm.injective h)
  have h2 := ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E).symm.injective h1)
  exact ContinuousLinearEquiv.toLinearEquiv_injective h2

/-- Surjectivity of `chartMatrix` on a boundaryless smooth manifold. -/
theorem chartMatrix_surjective (b : Module.Basis (Fin 3) ℝ E)
    [I.Boundaryless] [IsManifold I ∞ B] {X Y : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source)
    (eY : OpenPartialHomeomorph B H) (heY : eY ∈ IsManifold.maximalAtlas I ∞ B)
    (hY : Y.as ∈ eY.source) :
    Function.Surjective (chartMatrix b eX heX hX eY heY hY) := by
  intro M
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let L : E ≃L[ℝ] E :=
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E)
      (Matrix.GeneralLinearGroup.toLin' b M)).toContinuousLinearEquiv
  obtain ⟨j, hj⟩ := chartLinearEquiv_surjective eX heX hX eY heY hY L
  refine ⟨j, ?_⟩
  rw [chartMatrix_def, hj]
  have hL : L.toLinearEquiv =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E)
        (Matrix.GeneralLinearGroup.toLin' b M) :=
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv _
  rw [hL, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-- A vertex 1-jet equals the identity iff its chart matrix is `1`. -/
@[simp]
theorem chartMatrix_eq_one_iff (b : Module.Basis (Fin 3) ℝ E)
    {X : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source) (j : X ⟶ X) :
    chartMatrix b eX heX hX eX heX hX j = 1 ↔ j = 𝟙 X := by
  rw [← chartMatrix_id b eX heX hX]
  exact (chartMatrix_injective b eX heX hX eX heX hX).eq_iff

/-- At a single vertex `X`, `chartMatrix` induces a multiplicative isomorphism from the vertex
group `X ⟶ X` onto `(GL (Fin 3) ℝ)ᵐᵒᵖ`. -/
noncomputable def chartMatrix_vertexGroup_mulEquiv (b : Module.Basis (Fin 3) ℝ E)
    [I.Boundaryless] [IsManifold I ∞ B] {X : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source) :
    (X ⟶ X) ≃* (GL (Fin 3) ℝ)ᵐᵒᵖ where
  toEquiv :=
    (Equiv.ofBijective (chartMatrix b eX heX hX eX heX hX)
      ⟨chartMatrix_injective b eX heX hX eX heX hX,
        chartMatrix_surjective b eX heX hX eX heX hX⟩).trans MulOpposite.opEquiv
  map_mul' j₁ j₂ := by
    change MulOpposite.op (chartMatrix b eX heX hX eX heX hX (j₁ ≫ j₂)) =
      MulOpposite.op (chartMatrix b eX heX hX eX heX hX j₁) *
        MulOpposite.op (chartMatrix b eX heX hX eX heX hX j₂)
    rw [chartMatrix_comp b eX heX hX eX heX hX eX heX hX j₁ j₂]
    rfl

/-- Evaluation of `chartMatrix_vertexGroup_mulEquiv`. -/
@[simp]
theorem chartMatrix_vertexGroup_mulEquiv_apply (b : Module.Basis (Fin 3) ℝ E)
    [I.Boundaryless] [IsManifold I ∞ B] {X : OneJetObj I B}
    (eX : OpenPartialHomeomorph B H) (heX : eX ∈ IsManifold.maximalAtlas I ∞ B)
    (hX : X.as ∈ eX.source) (j : X ⟶ X) :
    chartMatrix_vertexGroup_mulEquiv b eX heX hX j =
      MulOpposite.op (chartMatrix b eX heX hX eX heX hX j) := by rfl

section SingleChart

variable {B₃ : Type*} [TopologicalSpace B₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B₃]

/-- Single-chart `GL (Fin 3) ℝ` representation of a 1-jet morphism between points in the domain
of a chart `e` on a smooth 3-manifold modeled on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def singleChartMatrix
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X Y : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) (hY : Y.as ∈ e.source) (j : X ⟶ Y) : GL (Fin 3) ℝ :=
  chartMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis e he hX e he hY j

/-- Defining formula for `singleChartMatrix`. -/
theorem singleChartMatrix_def
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X Y : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) (hY : Y.as ∈ e.source) (j : X ⟶ Y) :
    singleChartMatrix e he hX hY j =
      chartMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis e he hX e he hY j := by rfl

/-- The identity 1-jet maps to `1 : GL (Fin 3) ℝ` in any single chart. -/
@[simp]
theorem singleChartMatrix_id
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) :
    singleChartMatrix e he hX hX (𝟙 X) = 1 :=
  chartMatrix_id _ e he hX

/-- Composition of 1-jets multiplies their single-chart matrices in `GL (Fin 3) ℝ`. -/
theorem singleChartMatrix_comp
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X Y Z : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) (hY : Y.as ∈ e.source) (hZ : Z.as ∈ e.source)
    (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) :
    singleChartMatrix e he hX hZ (j₁ ≫ j₂) =
      singleChartMatrix e he hY hZ j₂ * singleChartMatrix e he hX hY j₁ :=
  chartMatrix_comp _ e he hX e he hY e he hZ j₁ j₂

/-- Inversion of 1-jets corresponds to matrix inversion in `singleChartMatrix`. -/
theorem singleChartMatrix_inv
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X Y : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) (hY : Y.as ∈ e.source) (j : X ⟶ Y) :
    singleChartMatrix e he hY hX (CategoryTheory.Groupoid.inv j) =
      (singleChartMatrix e he hX hY j)⁻¹ :=
  chartMatrix_inv _ e he hX e he hY j

/-- A vertex 1-jet equals `𝟙 X` iff its single-chart matrix equals `1`. -/
@[simp]
theorem singleChartMatrix_eq_one_iff
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) (j : X ⟶ X) :
    singleChartMatrix e he hX hX j = 1 ↔ j = 𝟙 X :=
  chartMatrix_eq_one_iff _ e he hX j

/-- Vertex-group isomorphism with `(GL (Fin 3) ℝ)ᵐᵒᵖ` in a single chart on a smooth
3-manifold. -/
noncomputable def singleChartMatrix_vertexGroup_mulEquiv
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃]
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃}
    (hX : X.as ∈ e.source) :
    (X ⟶ X) ≃* (GL (Fin 3) ℝ)ᵐᵒᵖ :=
  chartMatrix_vertexGroup_mulEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis e he hX

/-- Non-vacuity witness on the 3-manifold `EuclideanSpace ℝ (Fin 3)`: two distinct points and a
non-identity 1-jet endomorphism with `GL (Fin 3) ℝ` chart matrix equal to `2 • 1 ≠ 1`. -/
theorem euclideanSpace_three_nonvacuity :
    ∃ (X Y : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (j : X ⟶ Y) (f : X ⟶ X)
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 3)))
      (hX : X.as ∈ e.source) (hY : Y.as ∈ e.source),
      X ≠ Y ∧
        singleChartMatrix e he hX hX f =
          Matrix.GeneralLinearGroup.scalar (Fin 3) (Units.mk0 (2 : ℝ) two_ne_zero) ∧
        singleChartMatrix e he hX hX f ≠ 1 ∧
        (singleChartMatrix e he hX hY j : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 2 := by
  let B₃ := EuclideanSpace ℝ (Fin 3)
  let I₃ := 𝓘(ℝ, B₃)
  let X : OneJetObj I₃ B₃ := ⟨0⟩
  let Y : OneJetObj I₃ B₃ := ⟨EuclideanSpace.single 0 1⟩
  let e : OpenPartialHomeomorph B₃ B₃ := OpenPartialHomeomorph.refl B₃
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ B₃ := by
    have hc := IsManifold.chart_mem_maximalAtlas (I := I₃) (n := ∞) (0 : B₃)
    rwa [chartAt_self_eq] at hc
  have hX : X.as ∈ e.source := trivial
  have hY : Y.as ∈ e.source := trivial
  let u2 : ℝˣ := Units.mk0 (2 : ℝ) two_ne_zero
  let S_XY : TangentSpace I₃ X.as ≃L[ℝ] TangentSpace I₃ Y.as :=
    (tangentSpaceCastModel I₃ X.as).trans
      ((u2 • ContinuousLinearEquiv.refl ℝ B₃).trans (tangentSpaceCastModel I₃ Y.as).symm)
  let S_XX : TangentSpace I₃ X.as ≃L[ℝ] TangentSpace I₃ X.as :=
    (tangentSpaceCastModel I₃ X.as).trans
      ((u2 • ContinuousLinearEquiv.refl ℝ B₃).trans (tangentSpaceCastModel I₃ X.as).symm)
  let j : X ⟶ Y := OneJetObj.homEquivLinearEquiv.symm S_XY
  let f : X ⟶ X := OneJetObj.homEquivLinearEquiv.symm S_XX
  have hXY : X ≠ Y := by
    intro h
    have h0 := congrArg (fun Z : OneJetObj I₃ B₃ ↦ Z.as 0) h
    simp [X, Y] at h0
  have he_deriv (Z : OneJetObj I₃ B₃) (hZ : Z.as ∈ e.source) :
      ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hZ).mfderivToContinuousLinearEquiv
        (by simp) : TangentSpace I₃ Z.as →L[ℝ] TangentSpace I₃ (e Z.as)) =
      ContinuousLinearMap.id ℝ _ := by
    rw [IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
    change mfderiv I₃ I₃ (@id B₃) Z.as = _
    exact mfderiv_id
  have hchart_f : chartLinearEquiv e he hX e he hX f =
      u2 • ContinuousLinearEquiv.refl ℝ B₃ := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hf_cle : OneJetObj.toContinuousLinearEquiv f = S_XX :=
      OneJetObj.homEquivLinearEquiv.apply_symm_apply S_XX
    rw [chartLinearEquiv_def]
    dsimp only [ContinuousLinearEquiv.trans_apply]
    rw [hf_cle]
    have hdX_coe : ∀ w,
        ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hX).mfderivToContinuousLinearEquiv
          (by simp)) w = w := fun w ↦
      congrArg (fun T : TangentSpace I₃ X.as →L[ℝ] TangentSpace I₃ (e X.as) ↦ T w)
        (he_deriv X hX)
    have hdX_symm : ∀ w,
        ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hX).mfderivToContinuousLinearEquiv
          (by simp)).symm w = w := fun w ↦ by
      apply ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hX).mfderivToContinuousLinearEquiv
        (by simp)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (hdX_coe w).symm
    rw [hdX_symm, hdX_coe]
    rfl
  have hchart_j : chartLinearEquiv e he hX e he hY j =
      u2 • ContinuousLinearEquiv.refl ℝ B₃ := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hj_cle : OneJetObj.toContinuousLinearEquiv j = S_XY :=
      OneJetObj.homEquivLinearEquiv.apply_symm_apply S_XY
    rw [chartLinearEquiv_def]
    dsimp only [ContinuousLinearEquiv.trans_apply]
    rw [hj_cle]
    have hdX_symm : ∀ w,
        ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hX).mfderivToContinuousLinearEquiv
          (by simp)).symm w = w := fun w ↦ by
      apply ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hX).mfderivToContinuousLinearEquiv
        (by simp)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (congrArg (fun T : TangentSpace I₃ X.as →L[ℝ] TangentSpace I₃ (e X.as) ↦ T w)
        (he_deriv X hX)).symm
    have hdY_coe : ∀ w,
        ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hY).mfderivToContinuousLinearEquiv
          (by simp)) w = w := fun w ↦
      congrArg (fun T : TangentSpace I₃ Y.as →L[ℝ] TangentSpace I₃ (e Y.as) ↦ T w)
        (he_deriv Y hY)
    rw [hdX_symm, hdY_coe]
    rfl
  let M2 : GL (Fin 3) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 3) u2
  have hM2_lin :
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ B₃)
        (Matrix.GeneralLinearGroup.toLin' (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis M2)) =
      (u2 • ContinuousLinearEquiv.refl ℝ B₃).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    rw [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
    change (Matrix.GeneralLinearGroup.toLin'
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis M2).toLinearEquiv v = _
    rw [Matrix.GeneralLinearGroup.toLin'_apply]
    have hdiag : ((M2 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr v) =
        u2.1 • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr v := by
      ext i
      simp [M2, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.mulVec_diagonal]
    rw [hdiag]
    simp only [Fintype.linearCombination_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum]
    rw [(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v]
    simp only [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.smul_apply,
      ContinuousLinearEquiv.refl_apply]
  have hf_mat : singleChartMatrix e he hX hX f = M2 := by
    rw [singleChartMatrix_def, chartMatrix_def, hchart_f, ← hM2_lin,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  have hj_mat : singleChartMatrix e he hX hY j = M2 := by
    rw [singleChartMatrix_def, chartMatrix_def, hchart_j, ← hM2_lin,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  refine ⟨X, Y, j, f, e, he, hX, hY, hXY, hf_mat, ?_, ?_⟩
  · intro h1
    rw [hf_mat] at h1
    have h00 := congrArg (fun M : GL (Fin 3) ℝ ↦ (M : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h1
    simp [M2, u2] at h00
  · simp [hj_mat, M2, u2]

end SingleChart

end ChartMatrices

end Papers.arxiv_2409_10730
