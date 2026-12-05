module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v1), https://arxiv.org/abs/2408.02785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Homotopy.FiniteTestEquivalence
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
public import PaperLib.Topology.CWComplex.OneDimensional
public import Papers.arxiv_2408_02785.Defs
public import Papers.arxiv_2408_02785.ThompsonAlgebra
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import PaperLib.Topology.CWComplex.Connectedness
import PaperLib.Topology.CWComplex.SubcomplexLattice
import Papers.arxiv_2408_02785.Telescope
import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import TauCeti.Topology.CWComplex.Classical.WedgeCircles

/-!
# Finite-CW Test Identities, One-Dimensional CW Complexes, and Question 5.7

This module formalizes Section 5 (Conjecture 5.4, Corollary 5.6, and Question 5.7; `main.tex`
lines 439–491) of Jerzy Dydak, *Splitting of homotopy idempotents revisited*, `arXiv:2408.02785v1`.
All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_02785.telescopeIdempotent_isFiniteCWTestIdentity`,
  `Papers.arxiv_2408_02785.splitsHomotopyIdempotent_of_telescopeIdempotent_homotopyEquiv`:
  the telescope map $g = d \circ u$ on $\mathrm{Tel}(f)$ is a finite-CW test identity and splits
  $f$ whenever it is a homotopy equivalence.
- `Papers.arxiv_2408_02785.conjecture54_implies_mainResult`,
  `Papers.arxiv_2408_02785.conjecture54_typeZero_implies_mainResult`:
  Conjecture 5.4 (`AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv` /
  `FiniteTestHomotopyEquivalenceConjecture`) implies Theorem 5.3 (every unpointed homotopy
  idempotent on a finite-dimensional Hausdorff CW complex splits).
- `Papers.arxiv_2408_02785.aspherical_freePi1_finiteTest_isWeakHomotopyEquivalence`,
  `Papers.arxiv_2408_02785.aspherical_freePi1_finiteTest_homotopyEquiv`:
  every finite-CW test identity on an aspherical Hausdorff CW complex with free fundamental group
  is a weak homotopy equivalence and extends to a homotopy equivalence.
- `Papers.arxiv_2408_02785.oneDimConnected_finiteTest_isWeakHomotopyEquivalence`,
  `Papers.arxiv_2408_02785.oneDimConnected_finiteTest_homotopyEquiv`,
  `Papers.arxiv_2408_02785.oneDim_finiteTest_homotopyEquiv`,
  `Papers.arxiv_2408_02785.oneDim_finiteTest_isWeakHomotopyEquivalence`:
  Corollary 5.6 for connected and arbitrary (possibly disconnected) Hausdorff CW complexes of
  cellular dimension at most $1$.
- `Papers.arxiv_2408_02785.infiniteWedgeCircles_oneDim_witness`:
  non-vacuity witness on the infinite, non-finite $1$-dimensional CW complex
  $\bigvee_{n \in \mathbb{N}} S^1$.
- `Papers.arxiv_2408_02785.IsUniversalFiniteTestObstructionGroup`,
  `Papers.arxiv_2408_02785.UniversalGroupObstructionExists`,
  `Papers.arxiv_2408_02785.not_isFreeGroup_of_aspherical_finiteTest_counterexample`:
  formalization of Question 5.7 and proof that no free group
  can be realized as an aspherical universal obstruction group.

## Source correspondence

- Remark preceding Conjecture 5.4 (`main.tex` lines 439–440):
  `conjecture54_implies_mainResult`, `conjecture54_typeZero_implies_mainResult`.
- Conjecture 5.4 (`\label{MyConjecture}`, `main.tex` lines 441–444):
  `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv`,
  `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture`.
- Corollary 5.6 (`main.tex` lines 480–483):
  `oneDimConnected_finiteTest_isWeakHomotopyEquivalence`,
  `oneDimConnected_finiteTest_homotopyEquiv`,
  `oneDim_finiteTest_homotopyEquiv`,
  `oneDim_finiteTest_isWeakHomotopyEquivalence`.
- Question 5.7 (`\label{UniversalGroupConjecture}`, `main.tex` lines 486–491):
  `IsUniversalFiniteTestObstructionGroup`, `UniversalGroupObstructionExists`,
  `not_isFreeGroup_of_aspherical_finiteTest_counterexample`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology ContinuousMap Set Topology Topology.CWComplex Topology.RelCWComplex
  TauCeti
open scoped unitInterval

universe u

/-! ### Section 1: Conjecture 5.4 implies Theorem 5.3 -/

/-- Every telescope idempotent `g = d ∘ u : Telescope f → Telescope f` is a finite-CW test
identity: for every finite Hausdorff CW complex `L` and continuous map `h : C(L, Telescope f)`,
`g ∘ h` is homotopic to `h`. -/
theorem telescopeIdempotent_isFiniteCWTestIdentity {K : Type u} [TopologicalSpace K] (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    AlgebraicTopology.IsFiniteCWTestIdentity (telescopeIdempotent f H) :=
  isFiniteCWTestIdentity_telescopeIdempotent f H

/-- If the telescope idempotent `g = d ∘ u` of a cellular homotopy idempotent `f` is a homotopy
equivalence, then `f` splits in the unpointed CW homotopy category. -/
theorem splitsHomotopyIdempotent_of_telescopeIdempotent_homotopyEquiv {K : Type u}
    [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)] (f : C(K, K))
    (hcell : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f.restrictPreimage univ)))
    (H : ContinuousMap.Homotopy f (f.comp f))
    (heq : ∃ e : Telescope f ≃ₕ Telescope f, e.toFun = telescopeIdempotent f H) :
    SplitsHomotopyIdempotent f := by
  obtain ⟨e, he⟩ := heq
  let _ : CWComplex (univ : Set (Telescope f)) := cwComplexTelescope f hcell
  have hgid : (telescopeIdempotent f H).Homotopic (.id (Telescope f)) := by
    have hidem : ((telescopeIdempotent f H).comp (telescopeIdempotent f H)).Homotopic
        (telescopeIdempotent f H) :=
      (isHomotopyIdempotent_def _).mp (telescopeIdempotent_isHomotopyIdempotent f H)
    have h1 : (telescopeIdempotent f H).Homotopic
        ((e.invFun.comp e.toFun).comp (telescopeIdempotent f H)) := by
      simpa using e.left_inv.symm.comp (ContinuousMap.Homotopic.refl (telescopeIdempotent f H))
    have h2 :
        ((e.invFun.comp e.toFun).comp (telescopeIdempotent f H)) =
          e.invFun.comp ((telescopeIdempotent f H).comp (telescopeIdempotent f H)) := by
      rw [he]
      ext z
      rfl
    rw [h2] at h1
    have h3 : (e.invFun.comp ((telescopeIdempotent f H).comp (telescopeIdempotent f H))).Homotopic
        (e.invFun.comp e.toFun) := by
      rw [he]
      exact (ContinuousMap.Homotopic.refl e.invFun).comp hidem
    exact (h1.trans h3).trans e.left_inv
  rw [splitsHomotopyIdempotent_def]
  refine ⟨Telescope f, inferInstance, inferInstance, inferInstance,
    telescopeDown f, telescopeUp f H, ?_, ?_⟩
  · simpa [telescopeIdempotent_def] using hgid
  · rw [telescopeUp_comp_telescopeDown]
    exact ⟨H⟩

private theorem exists_nat_cellDim_le_of_finiteDimensional {K : Type u} [TopologicalSpace K]
    [CWComplex (univ (α := K))] [RelCWComplex.FiniteDimensional (univ (α := K))] :
    ∃ d : ℕ, RelCWComplex.cellDim (univ : Set K) ≤ (d : ℕ∞) := by
  have hlt : RelCWComplex.cellDim (univ : Set K) < (⊤ : WithBot ℕ∞) :=
    (RelCWComplex.cellDim_lt_top_iff_finiteDimensional (C := (univ : Set K))).mpr inferInstance
  rcases h : RelCWComplex.cellDim (univ : Set K) with _ | a
  · exact ⟨0, bot_le⟩
  · cases a with
    | top =>
      rw [h] at hlt
      exact (lt_irrefl _ hlt).elim
    | coe d => exact ⟨d, le_rfl⟩

/-- Assuming `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv`, every unpointed
homotopy idempotent on a finite-dimensional Hausdorff CW complex splits. -/
theorem conjecture54_implies_mainResult
    (hConj : AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv.{u})
    {K : Type u} [TopologicalSpace K] [T2Space K] [CWComplex (univ (α := K))]
    [RelCWComplex.FiniteDimensional (univ (α := K))]
    {f : C(K, K)} (hf : IsHomotopyIdempotent f) :
    SplitsHomotopyIdempotent f := by
  let fTop : TopCat.of (univ : Set K) ⟶ TopCat.of (univ : Set K) :=
    TopCat.ofHom (f.restrictPreimage univ)
  obtain ⟨gTop, hgCell, hfgSub⟩ :=
    TauCeti.exists_isCellular_homotopic (C := (univ : Set K)) (C' := (univ : Set K)) fTop
  let eU : (univ : Set K) ≃ₜ K := Homeomorph.Set.univ K
  let f' : C(K, K) :=
    (eU : C((univ : Set K), K)).comp (gTop.hom.comp (eU.symm : C(K, (univ : Set K))))
  have hff' : f.Homotopic f' := by
    have hcomp :=
      ((ContinuousMap.Homotopic.refl (eU : C((univ : Set K), K))).comp hfgSub).comp
        (ContinuousMap.Homotopic.refl (eU.symm : C(K, (univ : Set K))))
    have hl : ((eU : C((univ : Set K), K)).comp fTop.hom).comp
        (eU.symm : C(K, (univ : Set K))) = f := by
      ext x
      rfl
    have hr : ((eU : C((univ : Set K), K)).comp gTop.hom).comp
        (eU.symm : C(K, (univ : Set K))) = f' := by
      ext x
      rfl
    simpa only [hl, hr] using hcomp
  have hf'Restr :
      (TopCat.ofHom (f'.restrictPreimage univ) :
        TopCat.of (univ : Set K) ⟶ TopCat.of (univ : Set K)) = gTop := by
    ext x
    rfl
  have hf'Cell :
      IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f'.restrictPreimage univ)) :=
    hf'Restr.symm ▸ hgCell
  have hf'Idem : IsHomotopyIdempotent f' := hf.of_homotopic hff'
  obtain ⟨H'⟩ := hf'Idem.homotopic_comp_self
  obtain ⟨d, hd⟩ := exists_nat_cellDim_le_of_finiteDimensional (K := K)
  let _ : CWComplex (univ : Set (Telescope f')) :=
    Topology.CWComplex.cwComplexDoubleMappingTelescope (fun _ : ℤ ↦ f') (fun _ ↦ hf'Cell)
  have _ : RelCWComplex.FiniteDimensional (univ : Set (Telescope f')) :=
    Topology.CWComplex.finiteDimensional_doubleMappingTelescope
      (fun _ : ℤ ↦ f') (fun _ ↦ hf'Cell) (fun _ ↦ hd)
  have hTest : AlgebraicTopology.IsFiniteCWTestIdentity (telescopeIdempotent f' H') :=
    telescopeIdempotent_isFiniteCWTestIdentity f' H'
  have hEquiv : ∃ e : Telescope f' ≃ₕ Telescope f', e.toFun = telescopeIdempotent f' H' :=
    (AlgebraicTopology.finiteTestHomotopyEquivalenceConjectureUniv_iff).mp hConj
      (Telescope f') (telescopeIdempotent f' H') hTest
  have hSplit' : SplitsHomotopyIdempotent f' :=
    splitsHomotopyIdempotent_of_telescopeIdempotent_homotopyEquiv f' hf'Cell H' hEquiv
  exact (SplitsHomotopyIdempotent.homotopy_invariant hff').mpr hSplit'

/-- `Type 0` specialization of `conjecture54_implies_mainResult` from
`AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture`. -/
theorem conjecture54_typeZero_implies_mainResult
    (hConj : AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture)
    {K : Type} [TopologicalSpace K] [T2Space K] [CWComplex (univ (α := K))]
    [RelCWComplex.FiniteDimensional (univ (α := K))]
    {f : C(K, K)} (hf : IsHomotopyIdempotent f) :
    SplitsHomotopyIdempotent f :=
  conjecture54_implies_mainResult
    (AlgebraicTopology.finiteTestHomotopyEquivalenceConjecture_def ▸ hConj) hf

/-! ### Section 2: Aspherical CW complexes with free fundamental group & connected Corollary 5.6 -/

private theorem exists_homotopic_fixing_basepoint {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (x₀ : K) {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    ∃ f₁ : C(K, K), f.Homotopic f₁ ∧ f₁ x₀ = x₀ := by
  have hhep : TauCeti.HasHomotopyExtensionProperty ({x₀} : Set K) :=
    Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_cwComplex_univ x₀
  obtain ⟨γ⟩ := hf.joined x₀
  let Hsub : C(I × ({x₀} : Set K), K) :=
    ⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩
  have h0 : ∀ a : ({x₀} : Set K), Hsub (0, a) = f a := by
    rintro ⟨a, ha⟩
    have hax : a = x₀ := mem_singleton_iff.mp ha
    subst hax
    exact γ.source
  obtain ⟨G, hG0, hGA⟩ :=
    (TauCeti.hasHomotopyExtensionProperty_iff (A := ({x₀} : Set K))).mp hhep f Hsub h0
  let f₁ : C(K, K) := ⟨fun x ↦ G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f₁, ⟨{
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := hG0
    map_one_left := fun _ ↦ rfl
  }⟩, ?_⟩
  have h1 := hGA 1 ⟨x₀, mem_singleton x₀⟩
  simpa [f₁, Hsub, γ.target] using h1

private def liftFreeGroupHomToWedgeCircles {K : Type u} [TopologicalSpace K] (x₀ : K) (r : ℕ)
    (g : FreeGroup (Fin r) →* FundamentalGroup K x₀) :
    C(WedgeSum (fun _ : Fin r ↦ (1 : Circle)), K) :=
  WedgeSum.lift
    (fun j : Fin r ↦ (Quotient.out (FundamentalGroup.toPath (g (FreeGroup.of j)))).toCircle)
    x₀
    (fun j ↦ (Quotient.out (FundamentalGroup.toPath (g (FreeGroup.of j)))).toCircle_one)

private theorem liftFreeGroupHomToWedgeCircles_base {K : Type u} [TopologicalSpace K] (x₀ : K)
    (r : ℕ) (g : FreeGroup (Fin r) →* FundamentalGroup K x₀) :
    liftFreeGroupHomToWedgeCircles x₀ r g (WedgeSum.base (fun _ : Fin r ↦ (1 : Circle))) = x₀ :=
  WedgeSum.lift_base _ x₀ _

private theorem liftFreeGroupHomToWedgeCircles_mapOfEq {K : Type u} [TopologicalSpace K] (x₀ : K)
    (r : ℕ) (g : FreeGroup (Fin r) →* FundamentalGroup K x₀) (y : FreeGroup (Fin r)) :
    FundamentalGroup.mapOfEq (liftFreeGroupHomToWedgeCircles x₀ r g)
        (liftFreeGroupHomToWedgeCircles_base x₀ r g)
        ((WedgeSum.circleFundamentalGroupMulEquiv (Fin r)).symm y) = g y := by
  let φ : FreeGroup (Fin r) →* FundamentalGroup K x₀ :=
    (FundamentalGroup.mapOfEq (liftFreeGroupHomToWedgeCircles x₀ r g)
        (liftFreeGroupHomToWedgeCircles_base x₀ r g)).comp
      (WedgeSum.circleFundamentalGroupMulEquiv (Fin r)).symm.toMonoidHom
  suffices h : φ = g from DFunLike.congr_fun h y
  ext j
  simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hgen :
      (WedgeSum.circleFundamentalGroupMulEquiv (Fin r)).symm (FreeGroup.of j) =
        FundamentalGroup.mapOfEq (WedgeSum.incl (fun _ : Fin r ↦ (1 : Circle)) j)
          (WedgeSum.incl_apply_self j)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) := by
    apply (WedgeSum.circleFundamentalGroupMulEquiv (Fin r)).injective
    rw [MulEquiv.apply_symm_apply, WedgeSum.circleFundamentalGroupMulEquiv_expLoop]
  rw [hgen, FundamentalGroup.mapOfEq_comp]
  have hcomp :
      (liftFreeGroupHomToWedgeCircles x₀ r g).comp
          (WedgeSum.incl (fun _ : Fin r ↦ (1 : Circle)) j) =
        (Quotient.out (FundamentalGroup.toPath (g (FreeGroup.of j)))).toCircle := by
    ext z
    exact WedgeSum.lift_incl (x := fun _ : Fin r ↦ (1 : Circle)) _ x₀ _ j z
  rw [FundamentalGroup.mapOfEq_congr hcomp _
      (Quotient.out (FundamentalGroup.toPath (g (FreeGroup.of j)))).toCircle_one,
    Circle.mapOfEq_toCircle_expLoop, FundamentalGroup.fromPath_mk_out]

private theorem mapOfEq_eq_cast_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf p =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (f x)).cast rfl hf.symm)
        (FundamentalGroup.map f x p) := by
  subst hf
  simp [FundamentalGroup.mapOfEq_rfl]

private theorem fundamentalGroupMulEquivOfPath_cast {X : Type*} [TopologicalSpace X]
    {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) (p : FundamentalGroup X a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.cast ha hb)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl a).cast rfl ha) p) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl b).cast rfl hb)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ p) := by
  subst ha hb
  simp

private theorem fundamentalGroup_mapOfEq_conjugate_of_homotopic {W : Type*} {K : Type u}
    [TopologicalSpace W] [TopologicalSpace K] {w₀ : W} {x₀ : K}
    {f₁ : C(K, K)} (hf₁ : f₁ x₀ = x₀) {φ : C(W, K)} (hφ : φ w₀ = x₀)
    (hh : (f₁.comp φ).Homotopic φ) :
    ∃ b : FundamentalGroup K x₀, ∀ p : FundamentalGroup W w₀,
      FundamentalGroup.mapOfEq f₁ hf₁ (FundamentalGroup.mapOfEq φ hφ p) =
        b⁻¹ * FundamentalGroup.mapOfEq φ hφ p * b := by
  obtain ⟨H⟩ := hh
  have hfφ : (f₁.comp φ) w₀ = x₀ := by
    rw [ContinuousMap.comp_apply, hφ, hf₁]
  let γ : Path x₀ x₀ := (H.evalAt w₀).cast hfφ.symm hφ.symm
  let b : FundamentalGroup K x₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  refine ⟨b, fun p ↦ ?_⟩
  have hstep :
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.mapOfEq (f₁.comp φ) hfφ p) =
        FundamentalGroup.mapOfEq φ hφ p := by
    rw [mapOfEq_eq_cast_map (f₁.comp φ) hfφ p, mapOfEq_eq_cast_map φ hφ p]
    rw [fundamentalGroupMulEquivOfPath_cast (H.evalAt w₀) hfφ.symm hφ.symm]
    rw [ContinuousMap.Homotopy.fundamentalGroupMulEquivOfPath_evalAt_map H w₀ p]
  rw [FundamentalGroup.mapOfEq_comp]
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj, MulAut.conj_apply] at hstep
  change b * FundamentalGroup.mapOfEq (f₁.comp φ) hfφ p * b⁻¹ =
    FundamentalGroup.mapOfEq φ hφ p at hstep
  calc
    FundamentalGroup.mapOfEq (f₁.comp φ) hfφ p
        = b⁻¹ * (b * FundamentalGroup.mapOfEq (f₁.comp φ) hfφ p * b⁻¹) * b := by group
    _ = b⁻¹ * FundamentalGroup.mapOfEq φ hφ p * b := by rw [hstep]

/-- Every finite-CW test identity on an aspherical Hausdorff CW complex with free fundamental group
is a weak homotopy equivalence. -/
theorem aspherical_freePi1_finiteTest_isWeakHomotopyEquivalence {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ : Set K)] {x₀ : K} (hasph : TauCeti.IsAspherical K x₀)
    [IsFreeGroup (FundamentalGroup K x₀)] {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    f.IsWeakHomotopyEquivalence := by
  obtain ⟨f₁, hff₁, hf₁x₀⟩ := exists_homotopic_fixing_basepoint x₀ hf
  have hf₁ : AlgebraicTopology.IsFiniteCWTestIdentity f₁ := hf.of_homotopic hff₁
  have hfin : ∀ (r : ℕ) (g : FreeGroup (Fin r) →* FundamentalGroup K x₀),
      ∃ b : FundamentalGroup K x₀, ∀ y : FreeGroup (Fin r),
        FundamentalGroup.mapOfEq f₁ hf₁x₀ (g y) = b⁻¹ * g y * b := by
    intro r g
    let W := WedgeSum (fun _ : Fin r ↦ (1 : Circle))
    let φ : C(W, K) := liftFreeGroupHomToWedgeCircles x₀ r g
    have hh : (f₁.comp φ).Homotopic φ := hf₁.homotopic_comp W φ
    obtain ⟨b, hb⟩ :=
      fundamentalGroup_mapOfEq_conjugate_of_homotopic hf₁x₀
        (liftFreeGroupHomToWedgeCircles_base x₀ r g) hh
    refine ⟨b, fun y ↦ ?_⟩
    have hy := hb ((WedgeSum.circleFundamentalGroupMulEquiv (Fin r)).symm y)
    rwa [liftFreeGroupHomToWedgeCircles_mapOfEq] at hy
  obtain ⟨b, hb⟩ :=
    freeGroupEndomorphism_conjugate_id_of_fin (FundamentalGroup.mapOfEq f₁ hf₁x₀) hfin
  have hbij : Function.Bijective (FundamentalGroup.mapOfEq f₁ hf₁x₀) := by
    have heq : ⇑(FundamentalGroup.mapOfEq f₁ hf₁x₀) = ⇑(MulAut.conj b⁻¹) := by
      funext x
      simpa [MulAut.conj_apply] using hb x
    rw [heq]
    exact (MulAut.conj b⁻¹).bijective
  have hw₁ : f₁.IsWeakHomotopyEquivalence :=
    (TauCeti.IsAspherical.isWeakHomotopyEquivalence_iff hasph hasph hf₁x₀).mpr hbij
  exact hw₁.of_homotopic hff₁.symm

/-- Every finite-CW test identity on an aspherical Hausdorff CW complex with free fundamental group
extends to a homotopy equivalence `K ≃ₕ K`. -/
theorem aspherical_freePi1_finiteTest_homotopyEquiv {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ : Set K)] {x₀ : K} (hasph : TauCeti.IsAspherical K x₀)
    [IsFreeGroup (FundamentalGroup K x₀)] {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    ∃ e : K ≃ₕ K, e.toFun = f :=
  (ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv f).mp
    (aspherical_freePi1_finiteTest_isWeakHomotopyEquivalence hasph hf)

/-- Every finite-CW test identity on a connected Hausdorff CW complex of cellular dimension at
most `1` is a weak homotopy equivalence. -/
theorem oneDimConnected_finiteTest_isWeakHomotopyEquivalence {K : Type u} [TopologicalSpace K]
    [T2Space K] [ConnectedSpace K] [CWComplex (univ : Set K)]
    (hdim : RelCWComplex.cellDim (univ : Set K) ≤ (1 : ℕ∞)) {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    f.IsWeakHomotopyEquivalence := by
  have hpc : PathConnectedSpace K :=
    pathConnectedSpace_iff_univ.mpr
      ((Topology.CWComplex.isConnected_iff_isPathConnected (C := (univ : Set K))).mp
        isConnected_univ)
  obtain ⟨x₀⟩ := hpc.nonempty
  have hasph : TauCeti.IsAspherical K x₀ :=
    Topology.CWComplex.isAspherical_of_cellDim_le_one hdim x₀
  have _ : IsFreeGroup (FundamentalGroup K x₀) :=
    Topology.CWComplex.isFreeGroup_fundamentalGroup_of_cellDim_le_one hdim x₀
  exact aspherical_freePi1_finiteTest_isWeakHomotopyEquivalence hasph hf

/-- Every finite-CW test identity on a connected Hausdorff CW complex of cellular dimension at
most `1` extends to a homotopy equivalence `K ≃ₕ K`. -/
theorem oneDimConnected_finiteTest_homotopyEquiv {K : Type u} [TopologicalSpace K]
    [T2Space K] [ConnectedSpace K] [CWComplex (univ : Set K)]
    (hdim : RelCWComplex.cellDim (univ : Set K) ≤ (1 : ℕ∞)) {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    ∃ e : K ≃ₕ K, e.toFun = f :=
  (ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv f).mp
    (oneDimConnected_finiteTest_isWeakHomotopyEquivalence hdim hf)

/-! ### Section 3: Corollary 5.6 for arbitrary (possibly disconnected) 1-dimensional CW complexes -/

private theorem mem_componentSubcomplex_of_joined {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] {c : ConnectedComponents (univ : Set K)} {x y : K}
    (hx : x ∈ (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K))
    (hxy : Joined x y) :
    y ∈ (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K) := by
  change x ∈ Topology.CWComplex.componentSubcomplex (univ : Set K) c at hx
  change y ∈ Topology.CWComplex.componentSubcomplex (univ : Set K) c
  rw [Topology.CWComplex.mem_componentSubcomplex_iff] at hx ⊢
  obtain ⟨_, hxc⟩ := hx
  refine ⟨mem_univ y, ?_⟩
  rw [← hxc]
  obtain ⟨γ⟩ := hxy
  have hsub : Joined (⟨x, mem_univ x⟩ : (univ : Set K)) ⟨y, mem_univ y⟩ :=
    ⟨{ toFun := fun t ↦ ⟨γ t, mem_univ _⟩
       continuous_toFun := γ.continuous.subtype_mk _
       source' := Subtype.ext γ.source
       target' := Subtype.ext γ.target }⟩
  exact (ConnectedComponents.coe_eq_coe' (x := (⟨y, mem_univ y⟩ : (univ : Set K)))
    (y := ⟨x, mem_univ x⟩)).mpr
    ((Topology.CWComplex.pathComponent_eq_connectedComponent (C := (univ : Set K))
      ⟨x, mem_univ x⟩) ▸ hsub)

private def restrictToComponent {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] {f : C(K, K)} (hf : AlgebraicTopology.IsFiniteCWTestIdentity f)
    (c : ConnectedComponents (univ : Set K)) :
    C((Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K),
      (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K)) :=
  ⟨fun x ↦ ⟨f x.1, mem_componentSubcomplex_of_joined x.2 (hf.joined x.1).symm⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem isFiniteCWTestIdentity_restrictToComponent {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ : Set K)] {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f)
    (c : ConnectedComponents (univ : Set K)) :
    AlgebraicTopology.IsFiniteCWTestIdentity (restrictToComponent hf c) := by
  rw [AlgebraicTopology.isFiniteCWTestIdentity_iff]
  intro L _ _ _ _ h
  let C : Set K := (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K)
  let ι : C(C, K) := ContinuousMap.subtypeVal C
  obtain ⟨H⟩ := hf.homotopic_comp L (ι.comp h)
  have hmem : ∀ p : I × L, H p ∈ C := by
    rintro ⟨t, y⟩
    have hI : ∀ s : I, (1 - s.1) * t.1 + s.1 ∈ I := fun s ↦ by
      have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
      have ht1 : t.1 ≤ 1 := t.2.2
      have hs0 : (0 : ℝ) ≤ s.1 := s.2.1
      have hs1 : s.1 ≤ 1 := s.2.2
      exact ⟨by nlinarith, by nlinarith⟩
    have hjoin : Joined (H (1, y)) (H (t, y)) := by
      let γ : Path (H (t, y)) (H (1, y)) :=
        { toFun := fun s ↦ H (⟨(1 - s.1) * t.1 + s.1, hI s⟩, y)
          continuous_toFun := by
            refine H.continuous.comp (Continuous.prodMk ?_ continuous_const)
            exact Continuous.subtype_mk
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                continuous_subtype_val) _
          source' := by
            have h0 : (⟨(1 - (0 : I).1) * t.1 + (0 : I).1, hI 0⟩ : I) = t := by
              ext
              simp
            exact congrArg (fun u ↦ H (u, y)) h0
          target' := by
            have h1 : (⟨(1 - (1 : I).1) * t.1 + (1 : I).1, hI 1⟩ : I) = 1 := by
              ext
              simp
            exact congrArg (fun u ↦ H (u, y)) h1 }
      exact ⟨γ.symm⟩
    have h1 : H (1, y) ∈ C := by
      simp [ι]
    exact mem_componentSubcomplex_of_joined h1 hjoin
  refine ⟨{
    toFun := fun p ↦ ⟨H p, hmem p⟩
    continuous_toFun := H.continuous.subtype_mk hmem
    map_zero_left := fun y ↦ Subtype.ext (H.map_zero_left y)
    map_one_left := fun y ↦ Subtype.ext (H.map_one_left y)
  }⟩

/-- If `K` is an arbitrary (possibly disconnected) Hausdorff CW complex of cellular dimension at
most `1` and `f : C(K, K)` satisfies `f ∘ g ~ g` for every continuous map `g : L → K` from a
finite Hausdorff CW complex `L`, then `f` extends to a homotopy equivalence `K ≃ₕ K`. -/
theorem oneDim_finiteTest_homotopyEquiv {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (hdim : RelCWComplex.cellDim (univ : Set K) ≤ (1 : ℕ∞))
    {f : C(K, K)} (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    ∃ e : K ≃ₕ K, e.toFun = f := by
  let comp (c : ConnectedComponents (univ : Set K)) : Set K :=
    (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K)
  have hex : ∀ c : ConnectedComponents (univ : Set K),
      ∃ ec : comp c ≃ₕ comp c, ec.toFun = restrictToComponent hf c := by
    intro c
    let _ : CWComplex (univ : Set (comp c)) := AlgebraicTopology.cwComplexUniv (comp c)
    have hconn : ConnectedSpace (comp c) :=
      isConnected_iff_connectedSpace.mp (Topology.CWComplex.isConnected_componentSubcomplex c)
    have hdimc : RelCWComplex.cellDim (univ : Set (comp c)) ≤ (1 : ℕ∞) := by
      rw [AlgebraicTopology.cellDim_cwComplexUniv (comp c), RelCWComplex.cellDim_le_iff]
      intro n ⟨i⟩
      exact (RelCWComplex.le_cellDim_of_nonempty_cell (C := (univ : Set K)) ⟨i.1⟩).trans hdim
    exact oneDimConnected_finiteTest_homotopyEquiv hdimc
      (isFiniteCWTestIdentity_restrictToComponent hf c)
  choose ec hec using hex
  let S := Σ c : ConnectedComponents (univ : Set K), comp c
  let Φ : S ≃ₜ K :=
    (Topology.CWComplex.sigmaComponentHomeomorph (univ : Set K)).trans (Homeomorph.Set.univ K)
  let invSigma : C(S, S) :=
    ⟨fun p ↦ ⟨p.1, (ec p.1).invFun p.2⟩,
      continuous_sigma fun c ↦ continuous_sigmaMk.comp (ec c).invFun.continuous⟩
  let toSigma : C(S, S) :=
    ⟨fun p ↦ ⟨p.1, (ec p.1).toFun p.2⟩,
      continuous_sigma fun c ↦ continuous_sigmaMk.comp (ec c).toFun.continuous⟩
  let eProd : (I × S) ≃ₜ (Σ c : ConnectedComponents (univ : Set K), comp c × I) :=
    (Homeomorph.prodComm I S).trans Homeomorph.sigmaProdDistrib
  have hsplice : ∀ {g₀ g₁ : ∀ c, C(comp c, comp c)},
      (∀ c, (g₀ c).Homotopic (g₁ c)) →
      (⟨fun p : S ↦ ⟨p.1, g₀ p.1 p.2⟩,
          continuous_sigma fun c ↦ continuous_sigmaMk.comp (g₀ c).continuous⟩ : C(S, S)).Homotopic
        ⟨fun p : S ↦ ⟨p.1, g₁ p.1 p.2⟩,
          continuous_sigma fun c ↦ continuous_sigmaMk.comp (g₁ c).continuous⟩ := by
    intro g₀ g₁ hh
    let Hc : ∀ c, (g₀ c).Homotopy (g₁ c) := fun c ↦ (hh c).some
    let H : C(I × S, S) :=
      { toFun := fun q ↦ ⟨q.2.1, Hc q.2.1 (q.1, q.2.2)⟩
        continuous_toFun := by
          have hcomp :
              (fun q : I × S ↦ (⟨q.2.1, Hc q.2.1 (q.1, q.2.2)⟩ : S)) =
                (fun r : Σ c, comp c × I ↦ (⟨r.1, Hc r.1 (r.2.2, r.2.1)⟩ : S)) ∘ eProd := by
            funext ⟨t, ⟨c, x⟩⟩
            rfl
          rw [hcomp]
          exact (continuous_sigma fun c ↦
            (continuous_sigmaMk (i := c)).comp
              ((Hc c).continuous.comp (continuous_snd.prodMk continuous_fst))).comp
            eProd.continuous }
    exact ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun ⟨c, x⟩ ↦ Sigma.ext rfl (heq_of_eq ((Hc c).map_zero_left x))
      map_one_left := fun ⟨c, x⟩ ↦ Sigma.ext rfl (heq_of_eq ((Hc c).map_one_left x))
    }⟩
  have hleftSigma : (invSigma.comp toSigma).Homotopic (.id S) :=
    hsplice (g₀ := fun c ↦ (ec c).invFun.comp (ec c).toFun)
      (g₁ := fun c ↦ .id (comp c)) (fun c ↦ (ec c).left_inv)
  have hrightSigma : (toSigma.comp invSigma).Homotopic (.id S) :=
    hsplice (g₀ := fun c ↦ (ec c).toFun.comp (ec c).invFun)
      (g₁ := fun c ↦ .id (comp c)) (fun c ↦ (ec c).right_inv)
  let eSigma : S ≃ₕ S :=
    { toFun := toSigma
      invFun := invSigma
      left_inv := hleftSigma
      right_inv := hrightSigma }
  let e : K ≃ₕ K := (Φ.symm.toHomotopyEquiv.trans eSigma).trans Φ.toHomotopyEquiv
  refine ⟨e, ?_⟩
  ext x
  change Φ (toSigma (Φ.symm x)) = f x
  have hsymm : Φ.symm x =
      ⟨ConnectedComponents.mk (⟨x, mem_univ x⟩ : (univ : Set K)),
        ⟨x, Topology.CWComplex.mem_componentSubcomplex_iff.mpr ⟨mem_univ x, rfl⟩⟩⟩ :=
    Topology.CWComplex.sigmaComponentHomeomorph_symm_apply (C := (univ : Set K)) ⟨x, mem_univ x⟩
  rw [hsymm]
  have hval : (toSigma ⟨ConnectedComponents.mk (⟨x, mem_univ x⟩ : (univ : Set K)),
      ⟨x, Topology.CWComplex.mem_componentSubcomplex_iff.mpr ⟨mem_univ x, rfl⟩⟩⟩).2.1 = f x := by
    dsimp only [toSigma, ContinuousMap.coe_mk]
    rw [hec]
    rfl
  change ((Topology.CWComplex.sigmaComponentHomeomorph (univ : Set K))
      (toSigma ⟨ConnectedComponents.mk (⟨x, mem_univ x⟩ : (univ : Set K)),
        ⟨x, Topology.CWComplex.mem_componentSubcomplex_iff.mpr ⟨mem_univ x, rfl⟩⟩⟩) : K) = f x
  rw [Topology.CWComplex.sigmaComponentHomeomorph_apply]
  exact hval

/-- Every finite-CW test identity on an arbitrary (possibly disconnected) Hausdorff CW complex of
cellular dimension at most `1` is a weak homotopy equivalence. -/
theorem oneDim_finiteTest_isWeakHomotopyEquivalence {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (hdim : RelCWComplex.cellDim (univ : Set K) ≤ (1 : ℕ∞))
    {f : C(K, K)} (hf : AlgebraicTopology.IsFiniteCWTestIdentity f) :
    f.IsWeakHomotopyEquivalence := by
  obtain ⟨e, rfl⟩ := oneDim_finiteTest_homotopyEquiv hdim hf
  exact e.isWeakHomotopyEquivalence

/-- Non-vacuity witness on the infinite, non-finite $1$-dimensional CW complex
`WedgeSum (fun _ : ℕ ↦ (1 : Circle))`: it has cellular dimension `1`, is not a finite CW complex,
admits finite-CW test identities (such as the identity map), and every finite-CW test identity on
it extends to a homotopy equivalence. -/
theorem infiniteWedgeCircles_oneDim_witness :
    let W := WedgeSum (fun _ : ℕ ↦ (1 : Circle))
    ¬ RelCWComplex.Finite (univ : Set W) ∧
      RelCWComplex.cellDim (univ : Set W) = (1 : ℕ∞) ∧
      AlgebraicTopology.IsFiniteCWTestIdentity (.id W) ∧
      ∀ f : C(W, W), AlgebraicTopology.IsFiniteCWTestIdentity f → ∃ e : W ≃ₕ W, e.toFun = f := by
  let W := WedgeSum (fun _ : ℕ ↦ (1 : Circle))
  have hnotfin : ¬ RelCWComplex.Finite (univ : Set W) := by
    intro hfin
    have hfin1 : _root_.Finite (cell (univ : Set W) 1) := hfin.finite_cell 1
    have hfinNat : _root_.Finite ℕ :=
      Finite.of_equiv (cell (univ : Set W) 1) (WedgeSum.circleCellOneEquiv (S := ℕ))
    exact not_finite ℕ
  have hdim : RelCWComplex.cellDim (univ : Set W) = (1 : ℕ∞) :=
    Topology.CWComplex.cellDim_wedgeCircles_of_nonempty
  refine ⟨hnotfin, hdim, AlgebraicTopology.IsFiniteCWTestIdentity.id W, fun f hf ↦ ?_⟩
  exact oneDim_finiteTest_homotopyEquiv (by rw [hdim]) hf

/-! ### Section 4: Question 5.7 (Universal Obstruction Group) -/

/-- A group `U` is a *universal obstruction group* for finite-CW test identities if:
1. whenever a connected Hausdorff CW complex `K` (with basepoint `x₀ : K`) admits a finite-CW test
   identity `f : C(K, K)` that is not a homotopy equivalence, `U` embeds into
   `FundamentalGroup K x₀`;
2. conversely, `U` is realized as the fundamental group of a connected Hausdorff CW complex
   admitting a finite-CW test identity that is not a homotopy equivalence. -/
def IsUniversalFiniteTestObstructionGroup (U : Type u) [Group U] : Prop :=
  (∀ (K : Type u) [TopologicalSpace K] [T2Space K] [ConnectedSpace K] [CWComplex (univ : Set K)]
      (x₀ : K) (f : C(K, K)),
      AlgebraicTopology.IsFiniteCWTestIdentity f →
      (¬ ∃ e : K ≃ₕ K, e.toFun = f) →
      ∃ φ : U →* FundamentalGroup K x₀, Function.Injective φ) ∧
  (∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : ConnectedSpace K)
      (_ : CWComplex (univ : Set K)) (x₀ : K) (f : C(K, K)),
      Nonempty (FundamentalGroup K x₀ ≃* U) ∧
      AlgebraicTopology.IsFiniteCWTestIdentity f ∧
      ¬ ∃ e : K ≃ₕ K, e.toFun = f)

/-- Definitional unfolding of `IsUniversalFiniteTestObstructionGroup`. -/
theorem isUniversalFiniteTestObstructionGroup_def (U : Type u) [Group U] :
    IsUniversalFiniteTestObstructionGroup U =
      ((∀ (K : Type u) [TopologicalSpace K] [T2Space K] [ConnectedSpace K]
          [CWComplex (univ : Set K)] (x₀ : K) (f : C(K, K)),
          AlgebraicTopology.IsFiniteCWTestIdentity f →
          (¬ ∃ e : K ≃ₕ K, e.toFun = f) →
          ∃ φ : U →* FundamentalGroup K x₀, Function.Injective φ) ∧
       (∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : ConnectedSpace K)
          (_ : CWComplex (univ : Set K)) (x₀ : K) (f : C(K, K)),
          Nonempty (FundamentalGroup K x₀ ≃* U) ∧
          AlgebraicTopology.IsFiniteCWTestIdentity f ∧
          ¬ ∃ e : K ≃ₕ K, e.toFun = f)) := by
  rw [IsUniversalFiniteTestObstructionGroup]

/-- Logical characterization of `IsUniversalFiniteTestObstructionGroup`. -/
@[simp]
theorem isUniversalFiniteTestObstructionGroup_iff (U : Type u) [Group U] :
    IsUniversalFiniteTestObstructionGroup U ↔
      ((∀ (K : Type u) [TopologicalSpace K] [T2Space K] [ConnectedSpace K]
          [CWComplex (univ : Set K)] (x₀ : K) (f : C(K, K)),
          AlgebraicTopology.IsFiniteCWTestIdentity f →
          (¬ ∃ e : K ≃ₕ K, e.toFun = f) →
          ∃ φ : U →* FundamentalGroup K x₀, Function.Injective φ) ∧
       (∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : ConnectedSpace K)
          (_ : CWComplex (univ : Set K)) (x₀ : K) (f : C(K, K)),
          Nonempty (FundamentalGroup K x₀ ≃* U) ∧
          AlgebraicTopology.IsFiniteCWTestIdentity f ∧
          ¬ ∃ e : K ≃ₕ K, e.toFun = f)) :=
  Iff.rfl

/-- Existence of a universal obstruction group `U` measuring whether a finite-CW test identity
`f : C(K, K)` is a homotopy equivalence. -/
def UniversalGroupObstructionExists.{w} : Prop :=
  ∃ (U : Type w) (_ : Group U), IsUniversalFiniteTestObstructionGroup U

/-- Definitional unfolding of `UniversalGroupObstructionExists`. -/
theorem universalGroupObstructionExists_def :
    UniversalGroupObstructionExists.{u} =
      ∃ (U : Type u) (_ : Group U), IsUniversalFiniteTestObstructionGroup U := by
  rw [UniversalGroupObstructionExists]

/-- Logical characterization of `UniversalGroupObstructionExists`. -/
@[simp]
theorem universalGroupObstructionExists_iff :
    UniversalGroupObstructionExists.{u} ↔
      ∃ (U : Type u) (_ : Group U), IsUniversalFiniteTestObstructionGroup U :=
  Iff.rfl

/-- No free group can be realized as an aspherical (`K(U, 1)`) counterexample to finite-CW test
equivalence: if a Hausdorff CW complex `K` is an Eilenberg–MacLane space `K(U, 1)` admitting a
finite-CW test identity that is not a homotopy equivalence, then `U` is not a free group. -/
theorem not_isFreeGroup_of_aspherical_finiteTest_counterexample {U : Type u} [Group U]
    {K : Type u} [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)] {x₀ : K}
    (hK : TauCeti.IsEilenbergMacLaneSpaceOne U K x₀) {f : C(K, K)}
    (hf : AlgebraicTopology.IsFiniteCWTestIdentity f)
    (hne : ¬ ∃ e : K ≃ₕ K, e.toFun = f) :
    ¬ IsFreeGroup U := by
  intro hfree
  obtain ⟨eπ⟩ := hK.nonempty_fundamentalGroupMulEquiv
  have _ : IsFreeGroup (FundamentalGroup K x₀) := IsFreeGroup.ofMulEquiv eπ.symm
  exact hne (aspherical_freePi1_finiteTest_homotopyEquiv hK.isAspherical hf)

end Papers.arxiv_2408_02785
