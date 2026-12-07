module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v2), https://arxiv.org/abs/2408.02785v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.DimensionBound
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
public import PaperLib.Topology.CWComplex.MappingTelescope
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.CWComplex.Classical.CWType

import all PaperLib.AlgebraicTopology.Homotopy.MappingTelescope

/-!
# Homotopy Idempotents and the Bi-Infinite Mapping Telescope

This module formalizes Section 1 (`main.tex` lines 117–120) and Definition 2.1 / Definition 2.3
(`main.tex` lines 143–179) of Jerzy Dydak, *Splitting of homotopy idempotents revisited*,
`arXiv:2408.02785v2`. It introduces unpointed and pointed homotopy idempotents, their splittings
over Hausdorff CW complexes, the bi-infinite mapping telescope `Telescope f`, the coherent base
ray `telescopeRay f x₀ hx₀`, and the telescope structural maps `telescopeDown`, `telescopeUp`, and
`telescopeIdempotent`. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_02785.IsHomotopyIdempotent`,
  `Papers.arxiv_2408_02785.SplitsHomotopyIdempotent`,
  `Papers.arxiv_2408_02785.IsPointedHomotopyIdempotent`,
  `Papers.arxiv_2408_02785.SplitsPointedHomotopyIdempotent`: unpointed and pointed homotopy
  idempotents and splittings over CW complexes, with homotopy invariance and homotopy-type
  transfer.
- `Papers.arxiv_2408_02785.TelescopeSeq`, `Papers.arxiv_2408_02785.Telescope`:
  bi-infinite mapping telescopes over `TauCeti.DoubleMappingTelescope`.
- `Papers.arxiv_2408_02785.telescopeIncl`, `Papers.arxiv_2408_02785.telescopeRay`: stage
  embeddings $K \hookrightarrow \mathrm{Tel}(f)$ and coherent base ray
  $\mathbb{R} \to \mathrm{Tel}(f)$.
- `Papers.arxiv_2408_02785.telescopeDownAt`, `Papers.arxiv_2408_02785.telescopeDown`,
  `Papers.arxiv_2408_02785.telescopeUp`, `Papers.arxiv_2408_02785.telescopeIdempotent`:
  the maps $d_n, d : K \to \mathrm{Tel}(f)$, $u : \mathrm{Tel}(f) \to K$, and
  $g = d \circ u : \mathrm{Tel}(f) \to \mathrm{Tel}(f)$.

## Source correspondence

- Section 1 (`main.tex` lines 117–120): `IsHomotopyIdempotent`, `SplitsHomotopyIdempotent`,
  `IsPointedHomotopyIdempotent`, `SplitsPointedHomotopyIdempotent`.
- Definition 2.1 (`main.tex` lines 143–149): `TelescopeSeq`, `Telescope`, `telescopeRay`.
- Definition 2.3 (`\label{MapsRelTel}`, `main.tex` lines 169–179): `telescopeDownAt`,
  `telescopeDown`, `telescopeUp`, `telescopeIdempotent`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology ContinuousMap Set Topology Topology.CWComplex Topology.RelCWComplex
  TauCeti
open scoped unitInterval

universe u

/-! ### Section 1: Homotopy Idempotents and Splittings -/

/-- A continuous self-map `f : C(K, K)` is a **homotopy idempotent** when `f ∘ f` is freely
homotopic to `f`. -/
def IsHomotopyIdempotent {K : Type u} [TopologicalSpace K] (f : C(K, K)) : Prop :=
  (f.comp f).Homotopic f

theorem isHomotopyIdempotent_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    IsHomotopyIdempotent f ↔ (f.comp f).Homotopic f := Iff.rfl

@[simp]
theorem isHomotopyIdempotent_iff {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    IsHomotopyIdempotent f ↔ f.Homotopic (f.comp f) :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

theorem IsHomotopyIdempotent.homotopic_comp_self {K : Type u} [TopologicalSpace K]
    {f : C(K, K)} (hf : IsHomotopyIdempotent f) : f.Homotopic (f.comp f) :=
  hf.symm

theorem IsHomotopyIdempotent.of_homotopic {K : Type u} [TopologicalSpace K]
    {f f' : C(K, K)} (hf : IsHomotopyIdempotent f) (h : f.Homotopic f') :
    IsHomotopyIdempotent f' :=
  ((h.symm.comp h.symm).trans hf).trans h

theorem IsHomotopyIdempotent.iterate_homotopic {K : Type u} [TopologicalSpace K]
    {f : C(K, K)} (hf : IsHomotopyIdempotent f) :
    ∀ {n : ℕ}, 1 ≤ n → (⟨f^[n], f.continuous.iterate n⟩ : C(K, K)).Homotopic f
  | 0, hn => by omega
  | 1, _ => by
    have heq : (⟨f^[1], f.continuous.iterate 1⟩ : C(K, K)) = f := by
      ext x
      simp
    rw [heq]
  | n + 2, _ => by
    have ih := hf.iterate_homotopic (n := n + 1) (by omega)
    have hcomp :
        (⟨f^[n + 2], f.continuous.iterate (n + 2)⟩ : C(K, K)) =
          f.comp ⟨f^[n + 1], f.continuous.iterate (n + 1)⟩ := by
      ext x
      exact Function.iterate_succ_apply' (⇑f) (n + 1) x
    rw [hcomp]
    exact ((ContinuousMap.Homotopic.refl f).comp ih).trans hf

/-- A continuous self-map `f : C(K, K)` **splits** (in the unpointed CW homotopy category) if
there exist a Hausdorff CW complex `L` and continuous maps `d : C(K, L)` and `u : C(L, K)` such
that `d ∘ u ~ id_L` and `f ~ u ∘ d`. -/
def SplitsHomotopyIdempotent {K : Type u} [TopologicalSpace K] (f : C(K, K)) : Prop :=
  ∃ (L : Type u) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CWComplex (univ : Set L))
    (d : C(K, L)) (u : C(L, K)), (d.comp u).Homotopic (.id L) ∧ f.Homotopic (u.comp d)

theorem splitsHomotopyIdempotent_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    SplitsHomotopyIdempotent f ↔
      ∃ (L : Type u) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CWComplex (univ : Set L))
        (d : C(K, L)) (u : C(L, K)), (d.comp u).Homotopic (.id L) ∧ f.Homotopic (u.comp d) :=
  Iff.rfl

theorem SplitsHomotopyIdempotent.homotopy_invariant {K : Type u} [TopologicalSpace K]
    {f f' : C(K, K)} (h : f.Homotopic f') :
    SplitsHomotopyIdempotent f ↔ SplitsHomotopyIdempotent f' := by
  constructor <;> rintro ⟨L, τ, hT2, hCW, d, u, hdu, hud⟩
  · exact ⟨L, τ, hT2, hCW, d, u, hdu, h.symm.trans hud⟩
  · exact ⟨L, τ, hT2, hCW, d, u, hdu, h.trans hud⟩

theorem SplitsHomotopyIdempotent.isHomotopyIdempotent {K : Type u} [TopologicalSpace K]
    {f : C(K, K)} (hs : SplitsHomotopyIdempotent f) : IsHomotopyIdempotent f := by
  rcases hs with ⟨L, _, _, _, d, u, hdu, hud⟩
  have h1 : (f.comp f).Homotopic ((u.comp (d.comp u)).comp d) := by
    have h := hud.comp hud
    simpa [ContinuousMap.comp_assoc] using h
  have h2 : ((u.comp (d.comp u)).comp d).Homotopic (u.comp d) :=
    ((ContinuousMap.Homotopic.refl u).comp hdu).comp (ContinuousMap.Homotopic.refl d)
  exact (h1.trans h2).trans hud.symm

theorem SplitsHomotopyIdempotent.of_cwTypeTarget {K : Type u} [TopologicalSpace K]
    {f : C(K, K)} {L' : Type u} [TopologicalSpace L'] (hCW' : TauCeti.CWType L')
    (d : C(K, L')) (u : C(L', K)) (hdu : (d.comp u).Homotopic (.id L'))
    (hud : f.Homotopic (u.comp d)) : SplitsHomotopyIdempotent f := by
  obtain ⟨Y, τY, hT2Y, C, hCWY, ⟨e⟩⟩ := hCW'.exists_homotopyEquiv
  let _ : CWComplex (univ : Set C) := AlgebraicTopology.cwComplexUniv C
  let d' : C(K, C) := e.toFun.comp d
  let u' : C(C, K) := u.comp e.invFun
  refine ⟨C, inferInstance, inferInstance, inferInstance, d', u', ?_, ?_⟩
  · have hstep1 : (d'.comp u').Homotopic (e.toFun.comp ((d.comp u).comp e.invFun)) := by
      rw [show d'.comp u' = e.toFun.comp ((d.comp u).comp e.invFun) from by
        ext x; simp [d', u']]
    have hstep2 :
        (e.toFun.comp ((d.comp u).comp e.invFun)).Homotopic (e.toFun.comp e.invFun) :=
      (ContinuousMap.Homotopic.refl e.toFun).comp
        (by simpa [ContinuousMap.id_comp] using hdu.comp (ContinuousMap.Homotopic.refl e.invFun))
    exact (hstep1.trans hstep2).trans e.right_inv
  · have hstep1 : (u.comp d).Homotopic (u.comp ((e.invFun.comp e.toFun).comp d)) :=
      ((ContinuousMap.Homotopic.refl u).comp
        (by simpa [ContinuousMap.id_comp] using
          e.left_inv.comp (ContinuousMap.Homotopic.refl d))).symm
    have hstep2 : (u.comp ((e.invFun.comp e.toFun).comp d)).Homotopic (u'.comp d') := by
      rw [show u.comp ((e.invFun.comp e.toFun).comp d) = u'.comp d' from by
        ext x; simp [d', u']]
    exact hud.trans (hstep1.trans hstep2)

theorem SplitsHomotopyIdempotent.of_homotopyEquiv {K K' : Type u}
    [TopologicalSpace K] [TopologicalSpace K'] (e : K ≃ₕ K')
    {f : C(K, K)} {f' : C(K', K')}
    (hconj : f.Homotopic (e.invFun.comp (f'.comp e.toFun)))
    (hs : SplitsHomotopyIdempotent f') : SplitsHomotopyIdempotent f := by
  rcases hs with ⟨L, τL, hT2L, hCWL, d', u', hdu', hud'⟩
  have hCW : TauCeti.CWType L := TauCeti.CWType.of_cwComplex_univ L
  let d : C(K, L) := d'.comp e.toFun
  let u : C(L, K) := e.invFun.comp u'
  refine SplitsHomotopyIdempotent.of_cwTypeTarget hCW d u ?_ ?_
  · have h1 : (d.comp u).Homotopic (d'.comp ((e.toFun.comp e.invFun).comp u')) := by
      rw [show d.comp u = d'.comp ((e.toFun.comp e.invFun).comp u') from by
        ext x; simp [d, u]]
    have h2 : (d'.comp ((e.toFun.comp e.invFun).comp u')).Homotopic (d'.comp u') :=
      (ContinuousMap.Homotopic.refl d').comp
        (by simpa [ContinuousMap.id_comp] using e.right_inv.comp (ContinuousMap.Homotopic.refl u'))
    exact (h1.trans h2).trans hdu'
  · have hud : (e.invFun.comp (f'.comp e.toFun)).Homotopic (u.comp d) :=
      (ContinuousMap.Homotopic.refl e.invFun).comp
        (hud'.comp (ContinuousMap.Homotopic.refl e.toFun))
    exact hconj.trans hud

/-- A continuous self-map `f : C(K, K)` fixing `x₀ : K` is a **pointed homotopy idempotent** at
`x₀` when `f ∘ f` is homotopic to `f` relative to `{x₀}`. -/
def IsPointedHomotopyIdempotent {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x₀ : K) : Prop :=
  f x₀ = x₀ ∧ (f.comp f).HomotopicRel f {x₀}

theorem isPointedHomotopyIdempotent_def {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (x₀ : K) : IsPointedHomotopyIdempotent f x₀ ↔ f x₀ = x₀ ∧ (f.comp f).HomotopicRel f {x₀} :=
  Iff.rfl

theorem IsPointedHomotopyIdempotent.to_unpointed {K : Type u} [TopologicalSpace K]
    {f : C(K, K)} {x₀ : K} (hf : IsPointedHomotopyIdempotent f x₀) :
    IsHomotopyIdempotent f :=
  hf.2.homotopic

/-- Pointed splitting of `f : C(K, K)` at `x₀ : K` through a pointed Hausdorff CW complex
`(L, y₀)`. -/
def SplitsPointedHomotopyIdempotent {K : Type u} [TopologicalSpace K]
    (f : C(K, K)) (x₀ : K) : Prop :=
  ∃ (L : Type u) (_ : TopologicalSpace L) (y₀ : L) (_ : T2Space L)
    (_ : CWComplex (univ : Set L)) (d : C(K, L)) (u : C(L, K)),
    d x₀ = y₀ ∧ u y₀ = x₀ ∧ (d.comp u).HomotopicRel (.id L) {y₀} ∧
      f.HomotopicRel (u.comp d) {x₀}

theorem splitsPointedHomotopyIdempotent_def {K : Type u} [TopologicalSpace K]
    (f : C(K, K)) (x₀ : K) :
    SplitsPointedHomotopyIdempotent f x₀ ↔
      ∃ (L : Type u) (_ : TopologicalSpace L) (y₀ : L) (_ : T2Space L)
        (_ : CWComplex (univ : Set L)) (d : C(K, L)) (u : C(L, K)),
        d x₀ = y₀ ∧ u y₀ = x₀ ∧ (d.comp u).HomotopicRel (.id L) {y₀} ∧
          f.HomotopicRel (u.comp d) {x₀} :=
  Iff.rfl

theorem SplitsPointedHomotopyIdempotent.to_unpointed {K : Type u} [TopologicalSpace K]
    {f : C(K, K)} {x₀ : K} (hs : SplitsPointedHomotopyIdempotent f x₀) :
    SplitsHomotopyIdempotent f := by
  rcases hs with ⟨L, τL, _, hT2L, hCWL, d, u, _, _, hdu, hud⟩
  exact ⟨L, τL, hT2L, hCWL, d, u, hdu.homotopic, hud.homotopic⟩

theorem SplitsPointedHomotopyIdempotent.homotopicRel_invariant {K : Type u} [TopologicalSpace K]
    {f f' : C(K, K)} {x₀ : K} (h : f.HomotopicRel f' {x₀}) :
    SplitsPointedHomotopyIdempotent f x₀ ↔ SplitsPointedHomotopyIdempotent f' x₀ := by
  constructor <;> rintro ⟨L, τL, y₀, hT2L, hCWL, d, u, hd, hu, hdu, hud⟩
  · exact ⟨L, τL, y₀, hT2L, hCWL, d, u, hd, hu, hdu, h.symm.trans hud⟩
  · exact ⟨L, τL, y₀, hT2L, hCWL, d, u, hd, hu, hdu, h.trans hud⟩

/-! ### Section 2 (Definitions 2.1 & 2.3): Infinite Mapping Telescope and Structural Maps -/

/-- Bi-infinite mapping telescope of a `ℤ`-indexed sequence of continuous maps
`f n : C(X n, X (n + 1))` (Definition 2.1, `main.tex` lines 143–149). -/
abbrev TelescopeSeq {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) : Type u :=
  TauCeti.DoubleMappingTelescope f

/-- Bi-infinite mapping telescope `Tel(f)` of a continuous self-map `f : C(K, K)`, obtained from
the constant sequence `K_n = K`, `f_n = f` (`main.tex` lines 166–168). -/
abbrev Telescope {K : Type u} [TopologicalSpace K] (f : C(K, K)) : Type u :=
  TauCeti.DoubleMappingTelescope (fun _ : ℤ ↦ f)

/-- Inclusion of the `n`-th stage `K_n = K` into `Telescope f`. -/
def telescopeIncl {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) :
    C(K, Telescope f) :=
  doubleTelescopeIncl (fun _ : ℤ ↦ f) n

theorem telescopeIncl_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) :
    ⇑(telescopeIncl f n) = fun x ↦ DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨n, (x, 0)⟩ :=
  doubleTelescopeIncl_def (fun _ : ℤ ↦ f) n

@[simp]
theorem telescopeIncl_apply {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) (x : K) :
    telescopeIncl f n x = DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨n, (x, 0)⟩ :=
  doubleTelescopeIncl_apply (fun _ : ℤ ↦ f) n x

theorem telescopeIncl_homotopic_succ_comp {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (n : ℤ) : (telescopeIncl f n).Homotopic ((telescopeIncl f (n + 1)).comp f) :=
  doubleTelescopeIncl_homotopic_succ_comp (fun _ : ℤ ↦ f) n

theorem isClosedEmbedding_telescopeIncl {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) :
    IsClosedEmbedding (telescopeIncl f n) :=
  isClosedEmbedding_doubleTelescopeIncl (fun _ : ℤ ↦ f) n

/-- Coherent base ray `ℝ → Telescope f` associated to a fixed point `f x₀ = x₀`, whose image is a
closed contractible subset homeomorphic to `ℝ` (`main.tex` lines 151–152). -/
def telescopeRay {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x₀ : K) (hx₀ : f x₀ = x₀) :
    C(ℝ, Telescope f) :=
  doubleTelescopeRay (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)

theorem telescopeRay_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x₀ : K)
    (hx₀ : f x₀ = x₀) :
    telescopeRay f x₀ hx₀ = doubleTelescopeRay (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) := by
  rfl

theorem telescopeRay_apply {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x₀ : K)
    (hx₀ : f x₀ = x₀) (r : ℝ) :
    telescopeRay f x₀ hx₀ r = DoubleMappingTelescope.mk (fun _ : ℤ ↦ f)
      ⟨⌊r⌋, (x₀, ⟨r - (⌊r⌋ : ℝ), sub_nonneg.mpr (Int.floor_le r),
        by linarith [Int.lt_floor_add_one r]⟩)⟩ :=
  doubleTelescopeRay_apply (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) r

@[simp]
theorem telescopeRay_intCast {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x₀ : K)
    (hx₀ : f x₀ = x₀) (n : ℤ) :
    telescopeRay f x₀ hx₀ (n : ℝ) = telescopeIncl f n x₀ := by
  rw [telescopeRay_apply, telescopeIncl_apply]
  congr 1
  ext
  · exact Int.floor_intCast n
  · simp [Int.floor_intCast]

/-- Homeomorphism between `ℝ` and the coherent base ray `range (telescopeRay f x₀ hx₀)`. -/
def telescopeRayHomeomorph {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x₀ : K)
    (hx₀ : f x₀ = x₀) : ℝ ≃ₜ range (telescopeRay f x₀ hx₀) :=
  doubleTelescopeRayHomeomorph (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)

theorem contractibleSpace_telescopeRay_range {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (x₀ : K) (hx₀ : f x₀ = x₀) : ContractibleSpace (range (telescopeRay f x₀ hx₀)) :=
  contractibleSpace_range_doubleTelescopeRay (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)

theorem isClosed_telescopeRay_range {K : Type u} [TopologicalSpace K] [T2Space K] (f : C(K, K))
    (x₀ : K) (hx₀ : f x₀ = x₀) : IsClosed (range (telescopeRay f x₀ hx₀)) :=
  isClosed_range_doubleTelescopeRay (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)

/-- Classical CW complex structure on `Telescope f` when `K` is a Hausdorff CW complex and `f` is
cellular. -/
@[instance_reducible]
def cwComplexTelescope {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (f : C(K, K))
    (hf : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f.restrictPreimage univ))) :
    CWComplex (univ : Set (Telescope f)) :=
  cwComplexDoubleMappingTelescope (fun _ : ℤ ↦ f) (fun _ ↦ hf)

theorem cwType_telescope {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (f : C(K, K))
    (hf : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f.restrictPreimage univ))) :
    CWType (Telescope f) :=
  cwType_doubleMappingTelescope (fun _ : ℤ ↦ f) (fun _ ↦ hf)

theorem cellDim_telescope_le {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (f : C(K, K))
    (hf : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f.restrictPreimage univ)))
    {d : ℕ} (hd : cellDim (univ : Set K) ≤ (d : ℕ∞)) :
    let _ := cwComplexTelescope f hf
    cellDim (univ : Set (Telescope f)) ≤ ((d + 1 : ℕ) : ℕ∞) :=
  cellDim_doubleMappingTelescope_le (fun _ : ℤ ↦ f) (fun _ ↦ hf) (fun _ ↦ hd)

/-- The `n`-th downward telescope map `d_n : K → Telescope f` sending `x ↦ ι_n(f(x))`
(`main.tex` line 213). -/
def telescopeDownAt {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) :
    C(K, Telescope f) :=
  (telescopeIncl f n).comp f

theorem telescopeDownAt_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) :
    telescopeDownAt f n = (telescopeIncl f n).comp f := by
  rfl

@[simp]
theorem telescopeDownAt_apply {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) (x : K) :
    telescopeDownAt f n x = DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨n, (f x, 0)⟩ := by
  change telescopeIncl f n (f x) = _
  rw [telescopeIncl_apply]

/-- The canonical downward map `d = d_0 : K → Telescope f` (`\label{MapsRelTel}`,
`main.tex` line 174). -/
def telescopeDown {K : Type u} [TopologicalSpace K] (f : C(K, K)) : C(K, Telescope f) :=
  telescopeDownAt f 0

theorem telescopeDown_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    telescopeDown f = telescopeDownAt f 0 := by
  rfl

@[simp]
theorem telescopeDown_apply {K : Type u} [TopologicalSpace K] (f : C(K, K)) (x : K) :
    telescopeDown f x = DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨0, (f x, 0)⟩ :=
  telescopeDownAt_apply f 0 x

private def telescopeUpPre {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    C(TauCeti.DoubleTelescopePre (fun _ : ℤ ↦ K), K) where
  toFun p := H (p.2.2, p.2.1)
  continuous_toFun :=
    continuous_sigma fun _ ↦ H.continuous.comp (continuous_snd.prodMk continuous_fst)

private theorem telescopeUpPre_respects {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f))
    (a b : TauCeti.DoubleTelescopePre (fun _ : ℤ ↦ K))
    (hab : DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) a =
      DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) b) :
    telescopeUpPre f H a = telescopeUpPre f H b := by
  have hrel : (DoubleTelescopeSetoid (fun _ : ℤ ↦ f)).r a b := Quotient.exact hab
  clear hab
  induction hrel with
  | rel _ _ h =>
    rcases h with ⟨n, x, rfl, rfl⟩
    change H (1, x) = H (0, f x)
    rw [H.apply_one, H.apply_zero, ContinuousMap.comp_apply]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The upward telescope map `u : Telescope f → K` induced on each mapping cylinder `M_n` by a
homotopy `H : f.Homotopy (f.comp f)` (`\label{MapsRelTel}`, `main.tex` line 176). -/
def telescopeUp {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) : C(Telescope f, K) :=
  (DoubleMappingTelescope.isQuotientMap_mk (fun _ : ℤ ↦ f)).lift (telescopeUpPre f H)
    (telescopeUpPre_respects f H)

@[simp]
theorem telescopeUp_mk {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) (n : ℤ) (x : K) (t : I) :
    telescopeUp f H (DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨n, (x, t)⟩) = H (t, x) := by
  change (DoubleMappingTelescope.isQuotientMap_mk (fun _ : ℤ ↦ f)).lift
    (telescopeUpPre f H) (telescopeUpPre_respects f H)
      (DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨n, (x, t)⟩) = H (t, x)
  exact DFunLike.congr_fun
    (Topology.IsQuotientMap.lift_comp
      (DoubleMappingTelescope.isQuotientMap_mk (fun _ : ℤ ↦ f))
      (telescopeUpPre f H) (telescopeUpPre_respects f H))
    ⟨n, (x, t)⟩

@[simp]
theorem telescopeUp_comp_incl {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) (n : ℤ) :
    (telescopeUp f H).comp (telescopeIncl f n) = f := by
  ext x
  rw [ContinuousMap.comp_apply, telescopeIncl_apply, telescopeUp_mk, H.apply_zero]

@[simp]
theorem telescopeUp_comp_telescopeDownAt {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) (n : ℤ) :
    (telescopeUp f H).comp (telescopeDownAt f n) = f.comp f := by
  ext x
  rw [ContinuousMap.comp_apply, telescopeDownAt_apply, telescopeUp_mk, H.apply_zero,
    ContinuousMap.comp_apply]

@[simp]
theorem telescopeUp_comp_telescopeDown {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    (telescopeUp f H).comp (telescopeDown f) = f.comp f :=
  telescopeUp_comp_telescopeDownAt f H 0

/-- The induced telescope homotopy idempotent `g = d ∘ u : Telescope f → Telescope f`
(`main.tex` line 189). -/
def telescopeIdempotent {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) : C(Telescope f, Telescope f) :=
  (telescopeDown f).comp (telescopeUp f H)

theorem telescopeIdempotent_def {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    telescopeIdempotent f H = (telescopeDown f).comp (telescopeUp f H) := by
  rfl

@[simp]
theorem telescopeIdempotent_apply {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) (z : Telescope f) :
    telescopeIdempotent f H z = telescopeDown f (telescopeUp f H z) := by
  rfl

theorem telescopeDownAt_comp_f_homotopic_self {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) (n : ℤ) :
    ((telescopeDownAt f n).comp f).Homotopic (telescopeDownAt f n) := by
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun tx := telescopeIncl f n (H tx)
    continuous_toFun := (telescopeIncl f n).continuous.comp H.continuous
    map_zero_left x := by simp [H.apply_zero]
    map_one_left x := by simp [H.apply_one]
  }⟩

theorem telescopeDown_comp_f_homotopic_self {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    ((telescopeDown f).comp f).Homotopic (telescopeDown f) :=
  telescopeDownAt_comp_f_homotopic_self f H 0

theorem telescopeDownAt_homotopic_succ {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) (n : ℤ) :
    (telescopeDownAt f n).Homotopic (telescopeDownAt f (n + 1)) := by
  have h1 : (telescopeDownAt f n).Homotopic ((telescopeDownAt f (n + 1)).comp f) :=
    (telescopeIncl_homotopic_succ_comp f n).comp (ContinuousMap.Homotopic.refl f)
  exact h1.trans (telescopeDownAt_comp_f_homotopic_self f H (n + 1))

theorem telescopeDownAt_homotopic {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    ∀ m n : ℤ, (telescopeDownAt f m).Homotopic (telescopeDownAt f n) := by
  have step : ∀ k : ℤ, (telescopeDownAt f k).Homotopic (telescopeDownAt f (k + 1)) :=
    telescopeDownAt_homotopic_succ f H
  have fwd : ∀ k : ℤ, ∀ r : ℕ,
      (telescopeDownAt f k).Homotopic (telescopeDownAt f (k + r)) := by
    intro k r
    induction r with
    | zero => simpa using ContinuousMap.Homotopic.refl (telescopeDownAt f k)
    | succ r ih =>
      have hsucc : (k + (r + 1 : ℕ) : ℤ) = (k + r) + 1 := by omega
      rw [hsucc]
      exact ih.trans (step (k + r))
  intro m n
  rcases le_total m n with hmn | hnm
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
    have h : n = m + r := by omega
    rw [h]
    exact fwd m r
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    have h : m = n + r := by omega
    rw [h]
    exact (fwd n r).symm

end Papers.arxiv_2408_02785
