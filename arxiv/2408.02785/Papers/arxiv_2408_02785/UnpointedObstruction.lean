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

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
public import PaperLib.GroupTheory.SpecificGroups.ThompsonInfinitePresentation
public import Papers.arxiv_2408_02785.Defs
public import Papers.arxiv_2408_02785.Telescope
public import Papers.arxiv_2408_02785.TelescopeCover
public import Papers.arxiv_2408_02785.ThompsonAlgebra

import all Papers.arxiv_2408_02785.TelescopeCover
import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Collar
import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.Topology.Homotopy.Path

/-!
# Unpointed Homotopy Idempotents and the Thompson Group Obstruction

This module formalizes Section 4 (`main.tex` lines 339–366) of Jerzy Dydak, *Splitting of homotopy
idempotents revisited*, `arXiv:2408.02785v1`, together with the telescope-stage fundamental-group
colimit lemmas needed in Section 5. All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_02785.homotopyBasepointLoop`,
  `Papers.arxiv_2408_02785.mapOfEq_eq_conj_of_homotopy`,
  `Papers.arxiv_2408_02785.idempotentLoopElement`,
  `Papers.arxiv_2408_02785.mapOfEq_comp_self_eq_conj`:
  basepoint loop of a homotopy between pointed maps and the induced conjugation relation on `π₁`.
- `Papers.arxiv_2408_02785.exists_homotopy_evalAt_eq_of_hep`,
  `Papers.arxiv_2408_02785.exists_homotopy_evalAt_eq`,
  `Papers.arxiv_2408_02785.exists_homotopic_pointed`,
  `Papers.arxiv_2408_02785.exists_homotopy_pointed_conj`:
  homotopy-extension basepoint dragging and inner-automorphism realization on CW complexes.
- `Papers.arxiv_2408_02785.sufficientConditionForSplitting`,
  `Papers.arxiv_2408_02785.splitsHomotopyIdempotent_of_mapOfEq_surjective`,
  `Papers.arxiv_2408_02785.splitsHomotopyIdempotent_of_cwType_mapOfEq_surjective`:
  **Lemma 4.1** and its surjective-`π₁` corollaries.
- `Papers.arxiv_2408_02785.exists_stageFundamentalGroupHom_eq`,
  `Papers.arxiv_2408_02785.exists_iterate_mapOfEq_eq_one_of_stageFundamentalGroupHom_eq_one`,
  `Papers.arxiv_2408_02785.telescopeIdempotent_mapOfEq_surjective_of_idem`:
  stage surjectivity and kernel characterization for `π₁(Tel(f))`.
- `Papers.arxiv_2408_02785.inducedThompsonHom`,
  `Papers.arxiv_2408_02785.algebraicObstruction`,
  `Papers.arxiv_2408_02785.algebraicObstruction_unpointed`,
  `Papers.arxiv_2408_02785.stageFundamentalGroupHom_comp_inducedThompsonHom_injective`:
  **Lemma 4.2** and stage injectivity of the induced
  homomorphism from Thompson's group `F` into `π₁(Tel(f))`.

## Source correspondence

- Lemma 4.1 (`\label{SufficientConditionForSplitting}`, `main.tex` lines 342–352):
  `sufficientConditionForSplitting`.
- Lemma 4.2 (`\label{AlgebraicObstruction}`, `main.tex` lines 354–364):
  `inducedThompsonHom`, `algebraicObstruction`, `algebraicObstruction_unpointed`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology ContinuousMap Set Topology Topology.CWComplex Topology.RelCWComplex
  TauCeti ThompsonGroupF
open scoped unitInterval

universe u

/-! ### Part 1: Basepoint Loops, Homotopy Conjugation, and HEP Basepoint Dragging -/

section BasepointHelpers

variable {K : Type u} [TopologicalSpace K]

/-- Basepoint loop at `x₀` traced by a homotopy `H : f₀.Homotopy f₁` between pointed self-maps
fixing `x₀`. -/
def homotopyBasepointLoop {x₀ : K} {f₀ f₁ : C(K, K)}
    (hf₀ : f₀ x₀ = x₀) (hf₁ : f₁ x₀ = x₀) (H : f₀.Homotopy f₁) : Path x₀ x₀ :=
  (H.evalAt x₀).cast hf₀.symm hf₁.symm

theorem homotopyBasepointLoop_def {x₀ : K} {f₀ f₁ : C(K, K)}
    (hf₀ : f₀ x₀ = x₀) (hf₁ : f₁ x₀ = x₀) (H : f₀.Homotopy f₁) :
    homotopyBasepointLoop hf₀ hf₁ H = (H.evalAt x₀).cast hf₀.symm hf₁.symm := by
  rfl

@[simp]
theorem homotopyBasepointLoop_apply {x₀ : K} {f₀ f₁ : C(K, K)}
    (hf₀ : f₀ x₀ = x₀) (hf₁ : f₁ x₀ = x₀) (H : f₀.Homotopy f₁) (t : I) :
    homotopyBasepointLoop hf₀ hf₁ H t = H (t, x₀) := by
  rfl

/-- Evaluation of `FundamentalGroup.mapOfEq` on a loop class `fromPath ⟦α⟧`. -/
theorem mapOfEq_fromPath {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (α : Path x₀ x₀) :
    FundamentalGroup.mapOfEq f hf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((α.map f.continuous).cast hf.symm hf.symm)) := by
  have h : ∀ {y : Y} (hy : f x₀ = y),
      FundamentalGroup.mapOfEq f hy (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((α.map f.continuous).cast hy.symm hy.symm)) := by
    rintro _ rfl
    rw [FundamentalGroup.mapOfEq_rfl]
    simpa using TauCeti.FundamentalGroup.map_fromPath f x₀ α
  exact h hf

private theorem mapOfEq_eq_eqRec_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ : FundamentalGroup X x₀) :
    FundamentalGroup.mapOfEq f hf γ = hf ▸ FundamentalGroup.map f x₀ γ := by
  have h : ∀ {y : Y} (hy : f x₀ = y),
      FundamentalGroup.mapOfEq f hy γ = hy ▸ FundamentalGroup.map f x₀ γ := by
    rintro _ rfl
    simp [FundamentalGroup.mapOfEq_rfl]
  exact h hf

/-- A homotopy `H : f₀.Homotopy f₁` between pointed self-maps fixing `x₀` conjugates the induced
fundamental-group endomorphism by the basepoint loop class
`c = fromPath ⟦homotopyBasepointLoop hf₀ hf₁ H⟧`. -/
theorem mapOfEq_eq_conj_of_homotopy {x₀ : K} {f₀ f₁ : C(K, K)}
    (hf₀ : f₀ x₀ = x₀) (hf₁ : f₁ x₀ = x₀) (H : f₀.Homotopy f₁)
    (γ : FundamentalGroup K x₀) :
    let c : FundamentalGroup K x₀ :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hf₀ hf₁ H))
    FundamentalGroup.mapOfEq f₁ hf₁ γ = c * FundamentalGroup.mapOfEq f₀ hf₀ γ * c⁻¹ := by
  dsimp only
  have hraw := H.fundamentalGroupMulEquivOfPath_evalAt_map x₀ γ
  have hcast : ∀ {a b : K} (ha : a = x₀) (hb : b = x₀) (p : Path a b)
      (u : FundamentalGroup K a) (v : FundamentalGroup K b),
      FundamentalGroup.fundamentalGroupMulEquivOfPath p u = v →
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.cast ha.symm hb.symm) (ha ▸ u) =
        (hb ▸ v) := by
    rintro _ _ rfl rfl p u v h
    exact h
  have h1 := hcast hf₀ hf₁ (H.evalAt x₀)
    (FundamentalGroup.map f₀ x₀ γ) (FundamentalGroup.map f₁ x₀ γ) hraw
  rw [← mapOfEq_eq_eqRec_map f₀ hf₀ γ, ← mapOfEq_eq_eqRec_map f₁ hf₁ γ] at h1
  rw [← h1, homotopyBasepointLoop_def, FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj,
    MulAut.conj_apply]

/-- Fundamental-group element `x₀_loop = [ω]⁻¹ ∈ π₁(K, x₀)` associated to a homotopy
`H : f.Homotopy (f.comp f)` of a pointed self-map `f x₀ = x₀`, chosen so that
`f_* (f_* γ) = x₀_loop⁻¹ * f_* γ * x₀_loop` in `FundamentalGroup K x₀`. -/
def idempotentLoopElement {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) : FundamentalGroup K x₀ :=
  (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hx₀ (by simp [hx₀]) H)))⁻¹

theorem idempotentLoopElement_def {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) :
    idempotentLoopElement f hx₀ H =
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hx₀ (by simp [hx₀]) H)))⁻¹ := by
  rfl

/-- Conjugation identity `f_* (f_* γ) = (idempotentLoopElement f hx₀ H)⁻¹ * f_* γ *
(idempotentLoopElement f hx₀ H)` for a pointed homotopy idempotent `(f, hx₀, H)`. -/
theorem mapOfEq_comp_self_eq_conj {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) (γ : FundamentalGroup K x₀) :
    FundamentalGroup.mapOfEq f hx₀ (FundamentalGroup.mapOfEq f hx₀ γ) =
      (idempotentLoopElement f hx₀ H)⁻¹ *
        FundamentalGroup.mapOfEq f hx₀ γ *
        idempotentLoopElement f hx₀ H := by
  have hcomp :
      FundamentalGroup.mapOfEq f hx₀ (FundamentalGroup.mapOfEq f hx₀ γ) =
        FundamentalGroup.mapOfEq (f.comp f) (by simp [hx₀]) γ :=
    FundamentalGroup.mapOfEq_comp f f hx₀ hx₀ γ
  rw [hcomp, mapOfEq_eq_conj_of_homotopy hx₀ (by simp [hx₀]) H γ, idempotentLoopElement_def,
    inv_inv]

/-- **Singleton-HEP basepoint dragging**: if `{x₀}` has the homotopy extension property in `K`,
any continuous map `f : C(K, K)` and path `p : Path (f x₀) y₀` extend to a homotopy
`G : f.Homotopy g` with `g x₀ = y₀` whose trace at `x₀` is `p`. -/
theorem exists_homotopy_evalAt_eq_of_hep {x₀ y₀ : K}
    (hHEP : HasHomotopyExtensionProperty ({x₀} : Set K))
    (f : C(K, K)) (p : Path (f x₀) y₀) :
    ∃ (g : C(K, K)) (hg : g x₀ = y₀) (G : f.Homotopy g),
      (G.evalAt x₀).cast rfl hg.symm = p := by
  let side : C(I × ({x₀} : Set K), K) :=
    ⟨fun q ↦ p q.1, p.continuous.comp continuous_fst⟩
  obtain ⟨E, hE₀, hE₁⟩ := hHEP.exists_extension f side fun ⟨a, ha⟩ ↦ by
    obtain rfl : a = x₀ := mem_singleton_iff.mp ha
    exact p.source
  let g : C(K, K) :=
    ⟨fun x ↦ E (1, x), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg : g x₀ = y₀ := by
    change E (1, x₀) = y₀
    rw [hE₁ 1 ⟨x₀, mem_singleton x₀⟩]
    exact p.target
  let G : f.Homotopy g :=
    { toFun := E
      continuous_toFun := E.continuous
      map_zero_left := hE₀
      map_one_left := fun _ ↦ rfl }
  refine ⟨g, hg, G, ?_⟩
  ext t
  change E (t, x₀) = p t
  exact hE₁ t ⟨x₀, mem_singleton x₀⟩

/-- Singleton-HEP basepoint dragging on any Hausdorff CW complex `K`. -/
theorem exists_homotopy_evalAt_eq [T2Space K] [CWComplex (univ : Set K)]
    {x₀ y₀ : K} (f : C(K, K)) (p : Path (f x₀) y₀) :
    ∃ (g : C(K, K)) (hg : g x₀ = y₀) (G : f.Homotopy g),
      (G.evalAt x₀).cast rfl hg.symm = p :=
  exists_homotopy_evalAt_eq_of_hep
    (hasHomotopyExtensionProperty_singleton_of_cwComplex_univ x₀) f p

/-- Every continuous self-map of a connected Hausdorff CW complex is freely homotopic to a
pointed self-map fixing any chosen basepoint `x₀`. -/
theorem exists_homotopic_pointed [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    (f : C(K, K)) (x₀ : K) :
    ∃ (f' : C(K, K)), f' x₀ = x₀ ∧ f.Homotopic f' := by
  have : PathConnectedSpace K := pathConnectedSpace_of_connectedSpace_cwComplex
  let p : Path (f x₀) x₀ := PathConnectedSpace.somePath (f x₀) x₀
  obtain ⟨f', hf', G, _⟩ := exists_homotopy_evalAt_eq f p
  exact ⟨f', hf', ⟨G⟩⟩

/-- Realizing an inner automorphism on `π₁(K, x₀)` by a free homotopy of a pointed self-map on a
Hausdorff CW complex `K`: for any `y ∈ π₁(K, x₀)`, there exist a pointed self-map `g` fixing `x₀`
and a homotopy `G : f.Homotopy g` with `g_* γ = y * f_* γ * y⁻¹`. -/
theorem exists_homotopy_pointed_conj [T2Space K] [CWComplex (univ : Set K)]
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (y : FundamentalGroup K x₀) :
    ∃ (g : C(K, K)) (hg₀ : g x₀ = x₀) (_ : f.Homotopy g),
      ∀ γ : FundamentalGroup K x₀,
        FundamentalGroup.mapOfEq g hg₀ γ = y * FundamentalGroup.mapOfEq f hx₀ γ * y⁻¹ := by
  let β : Path x₀ x₀ := Quotient.out (FundamentalGroup.toPath y)
  have hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = y :=
    FundamentalGroup.fromPath_mk_out y
  obtain ⟨g, hg₀, G, htrace⟩ := exists_homotopy_evalAt_eq f (β.cast hx₀ rfl)
  refine ⟨g, hg₀, G, fun γ ↦ ?_⟩
  have hloop : homotopyBasepointLoop hx₀ hg₀ G = β := by
    ext t
    exact congrArg (fun q : Path (f x₀) x₀ ↦ q t) htrace
  have hconj := mapOfEq_eq_conj_of_homotopy hx₀ hg₀ G γ
  dsimp only at hconj
  rw [hloop, hβ] at hconj
  exact hconj

end BasepointHelpers

/-! ### Part 2: Lemma 4.1 (`sufficientConditionForSplitting`) and Surjective-`π₁` Corollaries -/

section SufficientCondition

variable {K : Type u} [TopologicalSpace K]

private theorem fromPath_mk_trans {x₀ : K} (p q : Path x₀ x₀) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
  rfl

private theorem fromPath_mk_symm {x₀ : K} (p : Path x₀ x₀) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))⁻¹ :=
  rfl

private theorem fromPath_mk_refl {x₀ : K} :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x₀)) = 1 :=
  rfl

private theorem homotopic_refl_of_fromPath_eq_one {x₀ : K} (p : Path x₀ x₀)
    (hp : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1) :
    p.Homotopic (Path.refl x₀) := by
  have hq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Path.refl x₀) := by
    have h := congrArg FundamentalGroup.toPath (hp.trans fromPath_mk_refl.symm)
    simpa using h
  exact Quotient.exact hq

/-- **Lemma 4.1 (`\label{SufficientConditionForSplitting}`, `main.tex` lines 342–352)**:
suppose `f : C(K, K)` is a pointed self-map of a connected Hausdorff CW complex fixing `x₀` and
`H : f.Homotopy (f.comp f)` has basepoint loop `ω`. If there exists a loop `α : Path x₀ x₀` such
that `[ω] = [f ∘ α]` in `π₁(K, x₀)`, then `f` splits in the unpointed CW homotopy category. -/
theorem sufficientConditionForSplitting [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (H : f.Homotopy (f.comp f))
    (hω : ∃ α : Path x₀ x₀,
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hx₀ (by simp [hx₀]) H)) =
      FundamentalGroup.mapOfEq f hx₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))) :
    SplitsHomotopyIdempotent f := by
  obtain ⟨α, hα⟩ := hω
  let ω : Path x₀ x₀ := homotopyBasepointLoop hx₀ (by simp [hx₀]) H
  let β : Path x₀ x₀ := (α.map f.continuous).cast hx₀.symm hx₀.symm
  have hωβ :
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) := by
    rw [← mapOfEq_fromPath f hx₀ α]
    exact hα
  obtain ⟨g, hg₀, G, hGtrace⟩ := exists_homotopy_evalAt_eq f (α.symm.cast hx₀ rfl)
  have hGx₀ : ∀ t : I, G (t, x₀) = α (σ t) := fun t ↦
    congrArg (fun q : Path (f x₀) x₀ ↦ q t) hGtrace
  let H₁ : g.Homotopy f := G.symm
  let H₃ : (f.comp f).Homotopy (f.comp g) :=
    { toFun := fun p ↦ f (G p)
      continuous_toFun := f.continuous.comp G.continuous
      map_zero_left := fun x ↦ congrArg f (G.apply_zero x)
      map_one_left := fun x ↦ congrArg f (G.apply_one x) }
  let H₄ : (f.comp g).Homotopy (g.comp g) :=
    { toFun := fun p ↦ G (p.1, g p.2)
      continuous_toFun :=
        G.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ G.apply_zero (g x)
      map_one_left := fun x ↦ G.apply_one (g x) }
  let K_hom : g.Homotopy (g.comp g) := (H₁.trans H).trans (H₃.trans H₄)
  have hK_loop :
      homotopyBasepointLoop hg₀ (by simp [hg₀]) K_hom =
        (α.trans ω).trans (β.symm.trans α.symm) := by
    ext t
    change ((H₁.trans H).trans (H₃.trans H₄)) (t, x₀) =
      ((α.trans ω).trans (β.symm.trans α.symm)) t
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs with h1
    · rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs with h2
      · change G (σ _, x₀) = α _
        rw [hGx₀, unitInterval.symm_symm]
      · rfl
    · rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs with h2
      · change f (G (_, x₀)) = f (α (σ _))
        rw [hGx₀]
      · change G (_, g x₀) = α (σ _)
        rw [hg₀, hGx₀]
  have hnull : (homotopyBasepointLoop hg₀ (by simp [hg₀]) K_hom).Homotopic (Path.refl x₀) := by
    rw [hK_loop]
    refine homotopic_refl_of_fromPath_eq_one _ ?_
    rw [fromPath_mk_trans, fromPath_mk_trans, fromPath_mk_trans, fromPath_mk_symm,
      fromPath_mk_symm, hωβ]
    group
  have hrel : g.HomotopicRel (g.comp g) {x₀} :=
    homotopicRel_singleton_of_evalAt_homotopic_refl
      (hasHomotopyExtensionProperty_singleton_of_cwComplex_univ x₀)
      hg₀ (by simp [hg₀]) K_hom hnull
  have hg_pt : IsPointedHomotopyIdempotent g x₀ :=
    (isPointedHomotopyIdempotent_def g x₀).mpr ⟨hg₀, hrel.symm⟩
  have hg_split : SplitsHomotopyIdempotent g :=
    splitsHomotopyIdempotent_of_isPointedHomotopyIdempotent hg_pt
  exact (SplitsHomotopyIdempotent.homotopy_invariant ⟨G⟩).mpr hg_split

/-- Corollary of Lemma 4.1: if a pointed homotopy idempotent `f` on a connected Hausdorff CW
complex induces a surjective endomorphism on `π₁(K, x₀)`, then `f` splits. -/
theorem splitsHomotopyIdempotent_of_mapOfEq_surjective [T2Space K] [CWComplex (univ : Set K)]
    [ConnectedSpace K] {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (hf : IsHomotopyIdempotent f) (hsurj : Function.Surjective (FundamentalGroup.mapOfEq f hx₀)) :
    SplitsHomotopyIdempotent f := by
  obtain ⟨H⟩ := hf.homotopic_comp_self
  obtain ⟨a, ha⟩ := hsurj
    (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hx₀ (by simp [hx₀]) H)))
  let α : Path x₀ x₀ := Quotient.out (FundamentalGroup.toPath a)
  refine sufficientConditionForSplitting f hx₀ H ⟨α, ?_⟩
  rw [FundamentalGroup.fromPath_mk_out a, ha]

private theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] (e : X ≃ₕ Y) :
    PathConnectedSpace Y := by
  refine ⟨⟨e.toFun (Nonempty.some inferInstance)⟩, fun y₁ y₂ ↦ ?_⟩
  obtain ⟨H⟩ := e.right_inv
  have h1 : Joined y₁ (e.toFun (e.invFun y₁)) := ⟨(H.evalAt y₁).symm⟩
  have h2 : Joined (e.toFun (e.invFun y₁)) (e.toFun (e.invFun y₂)) :=
    (PathConnectedSpace.joined (e.invFun y₁) (e.invFun y₂)).map e.toFun.continuous
  have h3 : Joined (e.toFun (e.invFun y₂)) y₂ := ⟨H.evalAt y₂⟩
  exact (h1.trans h2).trans h3

private theorem homotopyEquiv_map_surjective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (e : X ≃ₕ Y) (x : X) : Function.Surjective (FundamentalGroup.map e.toFun x) := by
  obtain ⟨H⟩ := e.right_inv
  let y := e.toFun x
  have hsurj_at : Function.Surjective (FundamentalGroup.map e.toFun (e.invFun y)) := by
    intro γ
    let γ' : FundamentalGroup Y y :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt y) γ
    refine ⟨FundamentalGroup.map e.invFun y γ', ?_⟩
    have hcomp := H.fundamentalGroupMulEquivOfPath_evalAt_map y γ'
    rw [FundamentalGroup.map_comp, MonoidHom.comp_apply, FundamentalGroup.map_id] at hcomp
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt y)).injective hcomp
  exact FundamentalGroup.map_surjective_of_path e.toFun
    (PathConnectedSpace.somePath (e.invFun y) x) hsurj_at

/-- Transfer of the surjective-`π₁` splitting criterion to any path-connected space of `CWType`. -/
theorem splitsHomotopyIdempotent_of_cwType_mapOfEq_surjective {T : Type u} [TopologicalSpace T]
    [PathConnectedSpace T] (hCW : CWType T) {z₀ : T} (g : C(T, T)) (hg₀ : g z₀ = z₀)
    (hg : IsHomotopyIdempotent g) (hsurj : Function.Surjective (FundamentalGroup.mapOfEq g hg₀)) :
    SplitsHomotopyIdempotent g := by
  obtain ⟨Y, τY, hT2Y, C, hCWY, ⟨e⟩⟩ := hCW.exists_homotopyEquiv
  let _ : CWComplex (univ : Set C) := AlgebraicTopology.cwComplexUniv C
  have : PathConnectedSpace C := pathConnectedSpace_of_homotopyEquiv e
  have : ConnectedSpace C := inferInstance
  let g' : C(C, C) := e.toFun.comp (g.comp e.invFun)
  have hconj : g.Homotopic (e.invFun.comp (g'.comp e.toFun)) := by
    have h1 : g.Homotopic ((ContinuousMap.id T).comp (g.comp (ContinuousMap.id T))) := by
      rfl
    have h2 :
        ((ContinuousMap.id T).comp (g.comp (ContinuousMap.id T))).Homotopic
          ((e.invFun.comp e.toFun).comp (g.comp (e.invFun.comp e.toFun))) :=
      e.left_inv.symm.comp ((ContinuousMap.Homotopic.refl g).comp e.left_inv.symm)
    have h3 :
        (e.invFun.comp e.toFun).comp (g.comp (e.invFun.comp e.toFun)) =
          e.invFun.comp (g'.comp e.toFun) := by
      ext x; rfl
    exact h3 ▸ (h1.trans h2)
  have hg'_idem : IsHomotopyIdempotent g' := by
    rw [isHomotopyIdempotent_def]
    have h1 :
        g'.comp g' =
          e.toFun.comp (g.comp ((e.invFun.comp e.toFun).comp (g.comp e.invFun))) := by
      ext x; rfl
    have h2 :
        (e.toFun.comp (g.comp ((e.invFun.comp e.toFun).comp (g.comp e.invFun)))).Homotopic
          (e.toFun.comp ((g.comp g).comp e.invFun)) :=
      (ContinuousMap.Homotopic.refl e.toFun).comp <| by
        have hassoc : g.comp ((ContinuousMap.id T).comp (g.comp e.invFun)) =
            (g.comp g).comp e.invFun := by ext x; rfl
        rw [← hassoc]
        exact (ContinuousMap.Homotopic.refl g).comp
          (e.left_inv.comp (ContinuousMap.Homotopic.refl (g.comp e.invFun)))
    have h3 :
        (e.toFun.comp ((g.comp g).comp e.invFun)).Homotopic g' :=
      (ContinuousMap.Homotopic.refl e.toFun).comp
        (((isHomotopyIdempotent_def g).mp hg).comp (ContinuousMap.Homotopic.refl e.invFun))
    exact h1 ▸ (h2.trans h3)
  let y₀ : C := e.toFun z₀
  obtain ⟨g'', hg''₀, hg'g''⟩ := exists_homotopic_pointed g' y₀
  obtain ⟨G⟩ := hg'g''
  have hg''_idem : IsHomotopyIdempotent g'' := hg'_idem.of_homotopic ⟨G⟩
  have hsurj_g_z₀ : Function.Surjective (FundamentalGroup.map g z₀) := by
    intro γ
    obtain ⟨a, ha⟩ := hsurj (hg₀ ▸ γ)
    refine ⟨a, ?_⟩
    rw [mapOfEq_eq_eqRec_map g hg₀ a] at ha
    have hinv : ∀ {z : T} (hz : g z₀ = z) (u v : FundamentalGroup T (g z₀)),
        (hz ▸ u : FundamentalGroup T z) = (hz ▸ v : FundamentalGroup T z) → u = v := by
      rintro _ rfl u v h; exact h
    exact hinv hg₀ _ _ ha
  have hsurj_g' : Function.Surjective (FundamentalGroup.map g' y₀) := by
    have h1 : Function.Surjective (FundamentalGroup.map e.invFun y₀) :=
      homotopyEquiv_map_surjective e.symm y₀
    have h2 : Function.Surjective (FundamentalGroup.map g (e.invFun y₀)) :=
      FundamentalGroup.map_surjective_of_path g (PathConnectedSpace.somePath z₀ (e.invFun y₀))
        hsurj_g_z₀
    have h3 : Function.Surjective (FundamentalGroup.map e.toFun (g (e.invFun y₀))) :=
      homotopyEquiv_map_surjective e (g (e.invFun y₀))
    have hcomp :
        ⇑(FundamentalGroup.map g' y₀) =
          ⇑(FundamentalGroup.map e.toFun (g (e.invFun y₀))) ∘
            (⇑(FundamentalGroup.map g (e.invFun y₀)) ∘ ⇑(FundamentalGroup.map e.invFun y₀)) := by
      funext γ
      change FundamentalGroup.map (e.toFun.comp (g.comp e.invFun)) y₀ γ = _
      rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp]
      rfl
    rw [hcomp]
    exact h3.comp (h2.comp h1)
  have hsurj_g'' : Function.Surjective (FundamentalGroup.mapOfEq g'' hg''₀) := by
    have hsurj_map : Function.Surjective (FundamentalGroup.map g'' y₀) := by
      intro γ
      obtain ⟨a, ha⟩ := hsurj_g'
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath (G.evalAt y₀)).symm γ)
      refine ⟨a, ?_⟩
      rw [← G.fundamentalGroupMulEquivOfPath_evalAt_map y₀ a, ha, MulEquiv.apply_symm_apply]
    intro γ
    obtain ⟨a, ha⟩ := hsurj_map (hg''₀.symm ▸ γ)
    refine ⟨a, ?_⟩
    rw [mapOfEq_eq_eqRec_map g'' hg''₀ a, ha]
    have hcancel : ∀ {c : C} (hc : g'' y₀ = c) (u : FundamentalGroup C c),
        (hc ▸ (hc.symm ▸ u : FundamentalGroup C (g'' y₀)) : FundamentalGroup C c) = u := by
      rintro _ rfl u; rfl
    exact hcancel hg''₀ γ
  have hsplit'' : SplitsHomotopyIdempotent g'' :=
    splitsHomotopyIdempotent_of_mapOfEq_surjective g'' hg''₀ hg''_idem hsurj_g''
  have hsplit' : SplitsHomotopyIdempotent g' :=
    (SplitsHomotopyIdempotent.homotopy_invariant ⟨G⟩).mpr hsplit''
  exact SplitsHomotopyIdempotent.of_homotopyEquiv e hconj hsplit'

end SufficientCondition

/-! ### Part 3: Fundamental-Group Colimit Lemmas for the Mapping Telescope -/

section TelescopePi1

variable {K : Type u} [TopologicalSpace K]

private def stageCollapseCyl (f : C(K, K)) (M i : ℤ) : C(K × I, Telescope f) :=
  if _ : i < M then
    ⟨fun p ↦ telescopeIncl f M ((f^[(M - i).toNat]) p.1),
      (telescopeIncl f M).continuous.comp
        ((f.continuous.iterate (M - i).toNat).comp continuous_fst)⟩
  else
    ⟨fun p ↦ DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨i, p⟩,
      (DoubleMappingTelescope.mk (fun _ : ℤ ↦ f)).continuous.comp continuous_sigmaMk⟩

private def stageCollapse (f : C(K, K)) (M : ℤ) : C(Telescope f, Telescope f) :=
  telLift (fun _ : ℤ ↦ f) (stageCollapseCyl f M) fun i x ↦ by
    simp only [stageCollapseCyl]
    by_cases hi : i + 1 < M
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < M) h,
        dite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp only [ContinuousMap.coe_mk]
      have hK : (M - i).toNat = (M - (i + 1)).toNat + 1 := by omega
      rw [hK, Function.iterate_succ_apply]
    · by_cases heq : i + 1 = M
      · rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < M) h,
          dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        have hK1 : (M - i).toNat = 1 := by omega
        simp only [hK1, ContinuousMap.coe_mk, Function.iterate_one, telescopeIncl_apply]
        subst heq
        rfl
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ i < M),
          dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact DoubleMappingTelescope.mk_glue (fun _ : ℤ ↦ f) i x

private theorem stageCollapse_incl (f : C(K, K)) {N M : ℤ} (hNM : N ≤ M) (x : K) :
    stageCollapse f M (telescopeIncl f N x) = telescopeIncl f M ((f^[(M - N).toNat]) x) := by
  rw [telescopeIncl_apply, stageCollapse, telLift_mk]
  simp only [stageCollapseCyl]
  split_ifs with hlt
  · rfl
  · obtain rfl : N = M := by omega
    simp [telescopeIncl_apply]

private theorem stageCollapse_mem_range_incl (f : C(K, K)) (M : ℤ) {z : Telescope f}
    (hz : doubleTelescopeHeight (fun _ : ℤ ↦ f) z ≤ (M : ℝ)) :
    stageCollapse f M z ∈ range (telescopeIncl f M) := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective (fun _ : ℤ ↦ f) z
  rw [doubleTelescopeHeight_mk] at hz
  rw [stageCollapse, telLift_mk]
  simp only [stageCollapseCyl]
  split_ifs with hlt
  · exact ⟨(f^[(M - i).toNat]) x, rfl⟩
  · have hi : i = M := by
      have hMi : (M : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_of_not_gt hlt
      exact_mod_cast le_antisymm (by linarith [t.2.1]) hMi
    subst hi
    obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
    exact ⟨x, telescopeIncl_apply f i x⟩

private theorem iterate_apply_fix {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) :
    ∀ k : ℕ, (f^[k]) x₀ = x₀
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hx₀, iterate_apply_fix f hx₀ k]

private theorem mapOfEq_iterate {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) :
    ∀ (k : ℕ) (γ : FundamentalGroup K x₀),
      FundamentalGroup.mapOfEq ⟨f^[k], f.continuous.iterate k⟩ (iterate_apply_fix f hx₀ k) γ =
        ((FundamentalGroup.mapOfEq f hx₀)^[k]) γ
  | 0, γ => by
    have hid : (⟨f^[0], f.continuous.iterate 0⟩ : C(K, K)) = ContinuousMap.id K := by
      ext x; rfl
    exact (FundamentalGroup.mapOfEq_congr hid (iterate_apply_fix f hx₀ 0) rfl γ).trans
      (FundamentalGroup.mapOfEq_id rfl γ)
  | k + 1, γ => by
    have hcomp :
        (⟨f^[k + 1], f.continuous.iterate (k + 1)⟩ : C(K, K)) =
          f.comp ⟨f^[k], f.continuous.iterate k⟩ := by
      ext x
      exact Function.iterate_succ_apply' (⇑f) k x
    rw [FundamentalGroup.mapOfEq_congr hcomp _ (by simp [iterate_apply_fix f hx₀ k, hx₀]),
      ← FundamentalGroup.mapOfEq_comp f ⟨f^[k], f.continuous.iterate k⟩
        (iterate_apply_fix f hx₀ k) hx₀ γ,
      mapOfEq_iterate f hx₀ k γ, Function.iterate_succ_apply']

/-- **Stage kernel characterization for `π₁(Tel(f))`**: if a loop class `γ ∈ π₁(K, x₀)` becomes
trivial under `stageFundamentalGroupHom` at stage `N`, then some iterate `(f_*)^[k] γ` is already
trivial in `π₁(K, x₀)`. -/
theorem exists_iterate_mapOfEq_eq_one_of_stageFundamentalGroupHom_eq_one
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (N : ℤ) (γ : FundamentalGroup K x₀)
    (hγ : stageFundamentalGroupHom (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N γ = 1) :
    ∃ k : ℕ, ((FundamentalGroup.mapOfEq f hx₀)^[k]) γ = 1 := by
  have hmap1 : FundamentalGroup.map (telescopeIncl f N) x₀ γ = 1 := by
    have h' :
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (doubleTelescopeRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N)).symm
            (FundamentalGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) x₀ γ) = 1 := hγ
    have h'' := (MulEquiv.map_eq_one_iff _).mp h'
    rwa [← telescopeIncl_eq_double f N] at h''
  let p : Path x₀ x₀ := Quotient.out (FundamentalGroup.toPath γ)
  have hp : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ :=
    FundamentalGroup.fromPath_mk_out γ
  have hnull : (p.map (telescopeIncl f N).continuous).Homotopic
      (Path.refl (telescopeIncl f N x₀)) := by
    rw [← hp, ← FundamentalGroup.mapOfEq_rfl] at hmap1
    exact (FundamentalGroup.mapOfEq_fromPath_eq_one_iff (telescopeIncl f N) rfl p).mp hmap1
  obtain ⟨F⟩ := hnull
  obtain ⟨hi, hhi⟩ :=
    (isCompact_range
      ((doubleTelescopeHeight (fun _ : ℤ ↦ f)).continuous.comp F.continuous)).bddAbove
  let M : ℤ := max N ⌈hi⌉
  have hNM : N ≤ M := le_max_left _ _
  have hFmem : ∀ q : I × I, stageCollapse f M (F q) ∈ range (telescopeIncl f M) := fun q ↦
    stageCollapse_mem_range_incl f M <|
      (hhi (mem_range_self q)).trans
        ((Int.le_ceil hi).trans (by exact_mod_cast le_max_right N ⌈hi⌉))
  choose L hL using hFmem
  have hL_cont : Continuous L :=
    (isClosedEmbedding_telescopeIncl f M).isEmbedding.continuous_iff.mpr
      (((stageCollapse f M).continuous.comp F.continuous).congr fun q ↦ (hL q).symm)
  let k : ℕ := (M - N).toNat
  let fk : C(K, K) := ⟨f^[k], f.continuous.iterate k⟩
  have hfkx : fk x₀ = x₀ := iterate_apply_fix f hx₀ k
  have hfix : (f^[k]) x₀ = x₀ := iterate_apply_fix f hx₀ k
  have hL_zero : ∀ t : I, L (0, t) = fk (p t) := fun t ↦
    (isClosedEmbedding_telescopeIncl f M).injective <| by
      rw [hL (0, t), F.apply_zero t]
      exact stageCollapse_incl f hNM (p t)
  have hL_one : ∀ t : I, L (1, t) = x₀ := fun t ↦
    (isClosedEmbedding_telescopeIncl f M).injective <| by
      rw [hL (1, t), F.apply_one t]
      change stageCollapse f M (telescopeIncl f N x₀) = telescopeIncl f M x₀
      rw [stageCollapse_incl f hNM x₀, hfix]
  have hL_left : ∀ s : I, L (s, 0) = x₀ := fun s ↦
    (isClosedEmbedding_telescopeIncl f M).injective <| by
      rw [hL (s, 0), F.eq_fst s (Or.inl rfl)]
      change stageCollapse f M (telescopeIncl f N (p 0)) = telescopeIncl f M x₀
      rw [p.source, stageCollapse_incl f hNM x₀, hfix]
  have hL_right : ∀ s : I, L (s, 1) = x₀ := fun s ↦
    (isClosedEmbedding_telescopeIncl f M).injective <| by
      rw [hL (s, 1), F.eq_fst s (Or.inr rfl)]
      change stageCollapse f M (telescopeIncl f N (p 1)) = telescopeIncl f M x₀
      rw [p.target, stageCollapse_incl f hNM x₀, hfix]
  have hpk : ((p.map fk.continuous).cast hfkx.symm hfkx.symm).Homotopic (Path.refl x₀) :=
    Path.homotopic_of_continuous_square L hL_cont hL_zero hL_one hL_left hL_right
  refine ⟨k, ?_⟩
  rw [← mapOfEq_iterate f hx₀ k γ, ← hp, mapOfEq_fromPath fk hfkx p]
  have hq :
      Path.Homotopic.Quotient.mk ((p.map fk.continuous).cast hfkx.symm hfkx.symm) =
        Path.Homotopic.Quotient.mk (Path.refl x₀) :=
    Quotient.sound hpk
  rw [hq, fromPath_mk_refl]

private theorem pi1EquivFundamentalGroup_homotopyGroupTransport {X : Type u} [TopologicalSpace X]
    {x y : X} (γ : Path x y) (a : π_ 1 X x) :
    HomotopyGroup.pi1EquivFundamentalGroup (homotopyGroupTransport γ a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (HomotopyGroup.pi1EquivFundamentalGroup a) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  rw [TauCeti.homotopyGroupTransport_mk]
  let q := TauCeti.GenLoop.transport γ p
  let H := TauCeti.GenLoop.collarHomotopyAlong γ p
  let p' : Path x x := genLoopEquivOfUnique (Fin 1) p
  let q' : Path y y := genLoopEquivOfUnique (Fin 1) q
  let K : I × I → X := fun st ↦
    if (st.2 : ℝ) ≤ 1 / 2 then
      γ (Set.projIcc 0 1 zero_le_one (1 - (1 - (st.1 : ℝ)) * (2 * (st.2 : ℝ))))
    else if (st.2 : ℝ) ≤ 3 / 4 then
      H (st.1, fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (st.2 : ℝ) - 2))
    else
      γ (Set.projIcc 0 1 zero_le_one ((st.1 : ℝ) + (1 - (st.1 : ℝ)) * (4 * (st.2 : ℝ) - 3)))
  have hK_cont : Continuous K := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      fun st hst ↦ ?_
    · exact γ.continuous.comp (continuous_projIcc.comp (by fun_prop))
    · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
        fun st hst2 ↦ ?_
      · exact H.continuous.comp
          (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_projIcc.comp (by fun_prop)))
      · exact γ.continuous.comp (continuous_projIcc.comp (by fun_prop))
      · have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (st.2 : ℝ) - 2) = 1 := by
          rw [hst2]; norm_num
        have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one
            ((st.1 : ℝ) + (1 - (st.1 : ℝ)) * (4 * (st.2 : ℝ) - 3)) = st.1 := by
          rw [hst2]
          have : (st.1 : ℝ) + (1 - (st.1 : ℝ)) * (4 * (3 / 4 : ℝ) - 3) = (st.1 : ℝ) := by ring
          rw [this, Set.projIcc_val]
        rw [h1, h2]
        exact H.map_boundary st.1 (fun _ ↦ 1) ⟨0, Or.inr rfl⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (st.2 : ℝ) ≤ 3 / 4) h]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one
          (1 - (1 - (st.1 : ℝ)) * (2 * (st.2 : ℝ))) = st.1 := by
        rw [hst]
        have : 1 - (1 - (st.1 : ℝ)) * (2 * (1 / 2 : ℝ)) = (st.1 : ℝ) := by ring
        rw [this, Set.projIcc_val]
      have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (st.2 : ℝ) - 2) = 0 := by
        rw [hst]; norm_num
      rw [h1, h2]
      exact (H.map_boundary st.1 (fun _ ↦ 0) ⟨0, Or.inl rfl⟩).symm
  have hK_zero : ∀ t : I, K (0, t) = (γ.symm.trans (p'.trans γ)) t := fun t ↦ by
    simp only [K, Icc.coe_zero, sub_zero, one_mul, zero_add]
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      let v : I := ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
      rw [Path.trans_apply_of_eq_two_mul γ.symm (p'.trans γ) v rfl]
      change γ _ = γ (σ v)
      congr 1
      have ht : 1 - 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.1]⟩
      rw [Set.projIcc_of_mem zero_le_one ht]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      let u : I := ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩
      rw [Path.trans_apply_of_eq_two_mul_sub_one γ.symm (p'.trans γ) u rfl]
      by_cases h2 : (t : ℝ) ≤ 3 / 4
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        let w : I := ⟨4 * (t : ℝ) - 2, by linarith, by linarith⟩
        rw [Path.trans_apply_of_eq_two_mul p' γ w
          (by change 4 * (t : ℝ) - 2 = 2 * (2 * (t : ℝ) - 1); ring)]
        have hH0 : H (0, fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (t : ℝ) - 2)) =
            p (fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (t : ℝ) - 2)) := H.apply_zero _
        rw [hH0]
        change p (fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (t : ℝ) - 2)) = p (fun _ ↦ w)
        congr 1; funext _
        have ht : 4 * (t : ℝ) - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [Set.projIcc_of_mem zero_le_one ht]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        let w : I := ⟨4 * (t : ℝ) - 3, by linarith, by linarith [t.2.2]⟩
        rw [Path.trans_apply_of_eq_two_mul_sub_one p' γ w
          (by change 4 * (t : ℝ) - 3 = 2 * (2 * (t : ℝ) - 1) - 1; ring)]
        congr 1
        have ht : 4 * (t : ℝ) - 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
        rw [Set.projIcc_of_mem zero_le_one ht]
  have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := Subtype.ext (by simp)
  have hK_one : ∀ t : I, K (1, t) = ((Path.refl y).trans (q'.trans (Path.refl y))) t := fun t ↦ by
    simp only [K, Icc.coe_one, sub_self, zero_mul, sub_zero, add_zero]
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      let v : I := ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
      rw [Path.trans_apply_of_eq_two_mul (Path.refl y) (q'.trans (Path.refl y)) v rfl,
        hproj1, γ.target]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      let u : I := ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩
      rw [Path.trans_apply_of_eq_two_mul_sub_one (Path.refl y) (q'.trans (Path.refl y)) u rfl]
      by_cases h2 : (t : ℝ) ≤ 3 / 4
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        let w : I := ⟨4 * (t : ℝ) - 2, by linarith, by linarith⟩
        rw [Path.trans_apply_of_eq_two_mul q' (Path.refl y) w
          (by change 4 * (t : ℝ) - 2 = 2 * (2 * (t : ℝ) - 1); ring)]
        have hH1 : H (1, fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (t : ℝ) - 2)) =
            q (fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (t : ℝ) - 2)) := H.apply_one _
        rw [hH1]
        change q (fun _ ↦ Set.projIcc 0 1 zero_le_one (4 * (t : ℝ) - 2)) = q (fun _ ↦ w)
        congr 1; funext _
        have ht : 4 * (t : ℝ) - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [Set.projIcc_of_mem zero_le_one ht]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        let w : I := ⟨4 * (t : ℝ) - 3, by linarith, by linarith [t.2.2]⟩
        rw [Path.trans_apply_of_eq_two_mul_sub_one q' (Path.refl y) w
          (by change 4 * (t : ℝ) - 3 = 2 * (2 * (t : ℝ) - 1) - 1; ring),
          hproj1, γ.target]
        rfl
  have hK_left : ∀ s : I, K (s, 0) = y := fun s ↦ by
    simp only [K, Icc.coe_zero, mul_zero, sub_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h, hproj1, γ.target]
  have hK_right : ∀ s : I, K (s, 1) = y := fun s ↦ by
    simp only [K, Icc.coe_one]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ (1 : ℝ) ≤ 3 / 4)]
    have hval : (s : ℝ) + (1 - (s : ℝ)) * (4 * (1 : ℝ) - 3) = 1 := by ring
    rw [hval, hproj1, γ.target]
  have hsq : (γ.symm.trans (p'.trans γ)).Homotopic ((Path.refl y).trans (q'.trans (Path.refl y))) :=
    Path.homotopic_of_continuous_square K hK_cont hK_zero hK_one hK_left hK_right
  have hhom : (γ.symm.trans (p'.trans γ)).Homotopic q' :=
    hsq.trans ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl q'))
  have hquot :
      Path.Homotopic.Quotient.mk q' =
        Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ).symm
          (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p')
            (Path.Homotopic.Quotient.mk γ)) :=
    (Quotient.sound hhom).symm
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q') =
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ).symm
        (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p')
          (Path.Homotopic.Quotient.mk γ)))
  exact congrArg FundamentalGroup.fromPath hquot

/-- **Stage surjectivity for `π₁(Tel(f))`**: every element of `π₁(Telescope f, ι_0 x₀)` lies in
the image of `stageFundamentalGroupHom` at some nonnegative stage `N : ℕ`. -/
theorem exists_stageFundamentalGroupHom_eq {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (w : FundamentalGroup (Telescope f) (doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀)) :
    ∃ (N : ℕ) (γ : FundamentalGroup K x₀),
      stageFundamentalGroupHom (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) (N : ℤ) γ = w := by
  let a : π_ 1 (Telescope f) (doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm w
  obtain ⟨p, hp⟩ := Quotient.exists_rep a
  obtain ⟨N, hN, _, q, hfac⟩ :=
    exists_genLoop_stage_factorization (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) p 0
  let qC : π_ 1 K x₀ := ⟦q⟧
  have hfac' :
      homotopyGroupTransport
          (stagePushRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N hN) a =
        HomotopyGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) rfl qC :=
    hp ▸ hfac
  have hpi1 := congrArg HomotopyGroup.pi1EquivFundamentalGroup hfac'
  rw [pi1EquivFundamentalGroup_homotopyGroupTransport,
    HomotopyGroup.pi1EquivFundamentalGroup_map, FundamentalGroup.mapOfEq_rfl] at hpi1
  have ha_eq : HomotopyGroup.pi1EquivFundamentalGroup a = w :=
    HomotopyGroup.pi1EquivFundamentalGroup.apply_symm_apply w
  rw [ha_eq] at hpi1
  have hray :
      (stagePushRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N hN).Homotopic
        (doubleTelescopeRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N) :=
    path_homotopic_of_mem_ray (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) _ _
      (fun s ↦ stagePushHomotopy_ray (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N s)
      (fun s ↦ ⟨_, rfl⟩)
  have hray_q :
      Path.Homotopic.Quotient.mk
          (stagePushRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N hN) =
        Path.Homotopic.Quotient.mk
          (doubleTelescopeRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N) :=
    Quotient.sound hray
  have heq_equiv :
      FundamentalGroup.fundamentalGroupMulEquivOfPath
          (stagePushRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N hN) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath
          (doubleTelescopeRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N) := by
    ext g
    simp [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, hray_q]
  rw [heq_equiv] at hpi1
  refine ⟨N.toNat, HomotopyGroup.pi1EquivFundamentalGroup qC, ?_⟩
  have hNcast : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg hN
  rw [hNcast]
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (doubleTelescopeRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N)).symm
      (FundamentalGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) x₀
        (HomotopyGroup.pi1EquivFundamentalGroup qC)) = w
  rw [← hpi1, MulEquiv.symm_apply_apply]

/-- If `f_* ∘ f_* = f_*` on `π₁(K, x₀)`, then the telescope idempotent `g = d ∘ u : Tel(f) → Tel(f)`
induces a surjective endomorphism on `π₁(Tel(f), ι_0 x₀)`. -/
theorem telescopeIdempotent_mapOfEq_surjective_of_idem {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f))
    (hidem : (FundamentalGroup.mapOfEq f hx₀).comp (FundamentalGroup.mapOfEq f hx₀) =
      FundamentalGroup.mapOfEq f hx₀) :
    Function.Surjective
      (FundamentalGroup.mapOfEq (telescopeIdempotent f H)
        (by
          rw [telescopeIdempotent_apply, doubleTelescopeIncl_apply, telescopeUp_mk, H.apply_zero,
            telescopeDown_apply, hx₀, hx₀] :
          telescopeIdempotent f H (doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀) =
            doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀)) := by
  let φ := stageFundamentalGroupHom (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)
  let fstar := FundamentalGroup.mapOfEq f hx₀
  have hfidem : ∀ γ, fstar (fstar γ) = fstar γ := fun γ ↦ DFunLike.congr_fun hidem γ
  have hstage_eq : ∀ (k : ℕ) (γ : FundamentalGroup K x₀), φ (k : ℤ) (fstar γ) = φ 0 (fstar γ) := by
    intro k
    induction k with
    | zero => intro γ; rfl
    | succ k ih =>
      intro γ
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hstep :
          φ ((k : ℤ) + 1) (fstar (fstar γ)) = φ (k : ℤ) (fstar γ) :=
        stageFundamentalGroupHom_succ_comp (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)
          (k : ℤ) (fstar γ)
      rw [hcast]
      exact (congrArg (φ ((k : ℤ) + 1)) (hfidem γ).symm).trans (hstep.trans (ih γ))
  have hstage_any : ∀ (N : ℕ) (γ : FundamentalGroup K x₀), φ (N : ℤ) γ = φ 0 (fstar γ) := by
    intro N γ
    have h1 := (stageFundamentalGroupHom_succ_comp (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)
      (N : ℤ) γ).symm
    have hcast : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by omega
    rw [h1, hcast, hstage_eq (N + 1) γ]
  let ι₀ := doubleTelescopeIncl (fun _ : ℤ ↦ f) 0
  have hg₀ : telescopeIdempotent f H (ι₀ x₀) = ι₀ x₀ := by
    rw [telescopeIdempotent_apply, doubleTelescopeIncl_apply, telescopeUp_mk, H.apply_zero,
      telescopeDown_apply, hx₀, hx₀]
  have hcomp_eq : (telescopeIdempotent f H).comp ι₀ = ι₀.comp (f.comp f) := by
    ext x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      telescopeIdempotent_apply, doubleTelescopeIncl_apply, telescopeUp_mk, H.apply_zero,
      telescopeDown_apply, doubleTelescopeIncl_apply]
  have hφ0 : ∀ α : FundamentalGroup K x₀, φ 0 α = FundamentalGroup.mapOfEq ι₀ rfl α := fun α ↦ by
    change stageFundamentalGroupHom (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) 0 α = _
    rw [stageFundamentalGroupHom_zero, FundamentalGroup.mapOfEq_rfl]
  intro w
  obtain ⟨N, γ, rfl⟩ := exists_stageFundamentalGroupHom_eq f hx₀ w
  refine ⟨φ 0 γ, ?_⟩
  rw [hstage_any N γ, hφ0 γ, hφ0 (fstar γ),
    FundamentalGroup.mapOfEq_comp (telescopeIdempotent f H) ι₀ rfl hg₀ γ,
    FundamentalGroup.mapOfEq_congr hcomp_eq _ (by simp [hx₀]),
    ← FundamentalGroup.mapOfEq_comp ι₀ (f.comp f) (by simp [hx₀]) rfl γ,
    ← FundamentalGroup.mapOfEq_comp f f hx₀ hx₀ γ, hfidem γ]

end TelescopePi1

/-! ### Part 4: Induced Thompson Homomorphism and Lemma 4.2 (`algebraicObstruction`) -/

section AlgebraicObstruction

variable {K : Type u} [TopologicalSpace K]

/-- Natural homomorphism `e : ThompsonGroupFReal →* FundamentalGroup K x₀` induced by a pointed
self-map `f : C(K, K)` fixing `x₀` and a homotopy `H : f.Homotopy (f.comp f)`, sending
`γ_k ↦ (f_*)^[k] (idempotentLoopElement f hx₀ H)`. -/
def inducedThompsonHom {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) : ThompsonGroupFReal →* FundamentalGroup K x₀ :=
  thompsonEndomorphismHom
    (FundamentalGroup.mapOfEq f hx₀)
    (idempotentLoopElement f hx₀ H)
    (mapOfEq_comp_self_eq_conj f hx₀ H)

theorem inducedThompsonHom_def {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) :
    inducedThompsonHom f hx₀ H =
      thompsonEndomorphismHom
        (FundamentalGroup.mapOfEq f hx₀)
        (idempotentLoopElement f hx₀ H)
        (mapOfEq_comp_self_eq_conj f hx₀ H) := by
  rfl

@[simp]
theorem inducedThompsonHom_gamma {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) (k : ℕ) :
    inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma k) =
      ((FundamentalGroup.mapOfEq f hx₀)^[k]) (idempotentLoopElement f hx₀ H) :=
  thompsonEndomorphismHom_gamma _ _ _ k

@[simp]
theorem inducedThompsonHom_shift_apply {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) (u : ThompsonGroupFReal) :
    inducedThompsonHom f hx₀ H (ThompsonGroupFReal.shift u) =
      FundamentalGroup.mapOfEq f hx₀ (inducedThompsonHom f hx₀ H u) :=
  thompsonEndomorphismHom_shift_apply _ _ _ u

theorem inducedThompsonHom_shift_iterate {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀)
    (H : f.Homotopy (f.comp f)) (k : ℕ) (u : ThompsonGroupFReal) :
    inducedThompsonHom f hx₀ H ((ThompsonGroupFReal.shift^[k]) u) =
      ((FundamentalGroup.mapOfEq f hx₀)^[k]) (inducedThompsonHom f hx₀ H u) :=
  thompsonEndomorphismHom_shift_iterate _ _ _ k u

/-- **Lemma 4.2 (`\label{AlgebraicObstruction}`, `main.tex` lines 354–364)**:
if `f : C(K, K)` is a pointed self-map of a connected Hausdorff CW complex fixing `x₀` with a
homotopy `H : f.Homotopy (f.comp f)` and `f` does not split in the unpointed CW homotopy category,
then the induced homomorphism `inducedThompsonHom f hx₀ H : ThompsonGroupFReal →* π₁(K, x₀)` is
injective. -/
theorem algebraicObstruction [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (H : f.Homotopy (f.comp f))
    (hns : ¬ SplitsHomotopyIdempotent f) :
    Function.Injective (inducedThompsonHom f hx₀ H) := by
  by_contra hninj
  obtain ⟨n, g_alg, y, hn, hg_alg, hg_idem⟩ :=
    t1HellerFreyd (FundamentalGroup.mapOfEq f hx₀) (idempotentLoopElement f hx₀ H)
      (mapOfEq_comp_self_eq_conj f hx₀ H) hninj
  let fn : C(K, K) := ⟨f^[n], f.continuous.iterate n⟩
  have hfnx : fn x₀ = x₀ := iterate_apply_fix f hx₀ n
  have hf_idem : IsHomotopyIdempotent f := (isHomotopyIdempotent_iff f).mpr ⟨H⟩
  have hfn_f : fn.Homotopic f := hf_idem.iterate_homotopic hn
  obtain ⟨h, hh₀, G, hconj⟩ := exists_homotopy_pointed_conj fn hfnx y
  have hfh : f.Homotopic h := hfn_f.symm.trans ⟨G⟩
  have hh_pi1 : FundamentalGroup.mapOfEq h hh₀ = g_alg := by
    refine MonoidHom.ext fun γ ↦ ?_
    rw [hconj γ, mapOfEq_iterate f hx₀ n γ, hg_alg γ]
  have hh_pi1_idem :
      (FundamentalGroup.mapOfEq h hh₀).comp (FundamentalGroup.mapOfEq h hh₀) =
        FundamentalGroup.mapOfEq h hh₀ := by
    rw [hh_pi1, hg_idem]
  have hh_idem : IsHomotopyIdempotent h := hf_idem.of_homotopic hfh
  obtain ⟨Hh⟩ := hh_idem.homotopic_comp_self
  have : PathConnectedSpace K := pathConnectedSpace_of_connectedSpace_cwComplex
  have hsurj := telescopeIdempotent_mapOfEq_surjective_of_idem h hh₀ Hh hh_pi1_idem
  have hg_split : SplitsHomotopyIdempotent (telescopeIdempotent h Hh) :=
    splitsHomotopyIdempotent_of_cwType_mapOfEq_surjective
      (cwType_telescope_of_cwComplex h)
      (telescopeIdempotent h Hh)
      (by
        rw [telescopeIdempotent_apply, doubleTelescopeIncl_apply, telescopeUp_mk, Hh.apply_zero,
          telescopeDown_apply, hh₀, hh₀])
      (telescopeIdempotent_isHomotopyIdempotent h Hh)
      hsurj
  have hh_split : SplitsHomotopyIdempotent h :=
    splits_of_splits_telescopeIdempotent h Hh hg_split
  exact hns ((SplitsHomotopyIdempotent.homotopy_invariant hfh).mpr hh_split)

/-- **Lemma 4.2 (unpointed form)**: for any unpointed homotopy idempotent `f` on a connected
Hausdorff CW complex `K` that does not split and any basepoint `x₀ : K`, there exist a homotopic
pointed map `f'` fixing `x₀` and a homotopy `H' : f'.Homotopy (f'.comp f')` whose induced Thompson
homomorphism `ThompsonGroupFReal →* FundamentalGroup K x₀` is injective. -/
theorem algebraicObstruction_unpointed [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    (f : C(K, K)) (hf : IsHomotopyIdempotent f) (hns : ¬ SplitsHomotopyIdempotent f) (x₀ : K) :
    ∃ (f' : C(K, K)) (hx₀' : f' x₀ = x₀) (H' : f'.Homotopy (f'.comp f')),
      f.Homotopic f' ∧ Function.Injective (inducedThompsonHom f' hx₀' H') := by
  obtain ⟨f', hx₀', hff'⟩ := exists_homotopic_pointed f x₀
  have hf'_idem : IsHomotopyIdempotent f' := hf.of_homotopic hff'
  obtain ⟨H'⟩ := hf'_idem.homotopic_comp_self
  have hns' : ¬ SplitsHomotopyIdempotent f' := fun hs ↦
    hns ((SplitsHomotopyIdempotent.homotopy_invariant hff').mpr hs)
  exact ⟨f', hx₀', H', hff', algebraicObstruction f' hx₀' H' hns'⟩

private theorem thompsonShift_iterate_one :
    ∀ k : ℕ, (ThompsonGroupFReal.shift^[k]) (1 : ThompsonGroupFReal) = 1
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', thompsonShift_iterate_one k, map_one]

/-- **Telescope-stage injectivity of the Thompson homomorphism**: if
`inducedThompsonHom f hx₀ H : ThompsonGroupFReal →* FundamentalGroup K x₀` is injective, then for
every stage `N : ℤ`, its composition with `stageFundamentalGroupHom` into
`FundamentalGroup (Telescope f) (telescopeIncl f 0 x₀)` is also injective. -/
theorem stageFundamentalGroupHom_comp_inducedThompsonHom_injective
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (H : f.Homotopy (f.comp f))
    (hinj : Function.Injective (inducedThompsonHom f hx₀ H)) (N : ℤ) :
    Function.Injective
      ((stageFundamentalGroupHom (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N).comp
        (inducedThompsonHom f hx₀ H)) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  change stageFundamentalGroupHom (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N
      (inducedThompsonHom f hx₀ H u) = 1 at hu
  obtain ⟨k, hk⟩ :=
    exists_iterate_mapOfEq_eq_one_of_stageFundamentalGroupHom_eq_one f hx₀ N _ hu
  rw [← inducedThompsonHom_shift_iterate f hx₀ H k u] at hk
  have hshift1 : (ThompsonGroupFReal.shift^[k]) u = 1 :=
    hinj (hk.trans (inducedThompsonHom f hx₀ H).map_one.symm)
  exact ThompsonGroupFReal.shift_injective.iterate k
    (hshift1.trans (thompsonShift_iterate_one k).symm)

end AlgebraicObstruction

end Papers.arxiv_2408_02785
