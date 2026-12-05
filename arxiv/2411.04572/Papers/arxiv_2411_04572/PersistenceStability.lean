module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Quotient
public import Papers.arxiv_2411_04572.DigraphHomotopy
public import Papers.arxiv_2411_04572.PersistenceInstabilities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Naive `dFl`-Homotopy Category and Persistence Stability

This module formalizes Section 6.2 (`ms.tex` lines 2421–2706) of Chaplin, Harrington, and
Tillmann (`arXiv:2411.04572v1`) under standard Lean axioms:

1. **Naive `dFl`-homotopy category `h_{dFl} TcDgr` (Definition 6.3)**: congruence structure on
   `sysDFl.Homotopic`, quotient category `NaiveDFlHomotopyCat`, projection `toNaiveDFlHomotopyCat`
   (`[•]_{dFl}`), and morphism/isomorphism characterizations (`toNaiveDFlHomotopyCat_map_eq_iff`,
   `nonempty_iso_toNaiveDFlHomotopyCat_iff`).
2. **Homology factorisation and generic stability (Corollary 6.4)**: factorisation of degree-`k`
   and graded directed flag homology through `NaiveDFlHomotopyCat` (`dFlHomologyThroughNaive`,
   `dFlGradedHomologyThroughNaive`), interleaving-distance chains over `ℝ` and `ℝ≥0`, and explicit
   `δ`-interleavings from pointwise `sysDFl`-homotopies (`naiveDFlRealInterleaving`,
   `naiveDFlNNRealInterleaving`).
3. **Entrance-time supremum stability (Proposition 6.5)**: explicit `(δ + ε)`-interleavings in
   `StDgr` on a common vertex type `V`, bounding `d_I` by `‖ET(F₁) - ET(F₂)‖_∞` across `StDgr`,
   `TcDgr`, persistent directed flag homology, and persistent allowed-path homology.
4. **Weighted DAG subdivision stability (Proposition 6.10)**: supremum subdivided edge weight
   `maxSubdivEdgeWeight`, shortest-path shift transformations `subdivInclNatTrans` and
   `subdivRoundNatTrans`, two-step `sysDFl`-homotopy via `subdivHalfHom` for `-3 * δ / 2 ≤ t`,
   unconditional `ℝ≥0` stability in all degrees and graded homology, `ℝ` stability in all positive
   degrees `k ≥ 1`, and concrete verification on `singleEdgeWDgr`.

## Formalization Notes

- Section 6.2, Proposition 6.10 (`arXiv:2411.04572v1`, `ms.tex` L2595): over `ℝ`, subdividing a DAG
  adds isolated interior vertices on `(-∞, 0]`, raising `finrank H_0` so `d_I = ∞` in degree `0`
  (`subdiv_dag_homologyZero_realInterleavingDist_eq_top`). Over `ℝ≥0` the bound holds in all
  degrees `k ≥ 0` and in graded homology (`nnrealInterleavingDist_subdiv_dag_graded_le`), and over
  `ℝ` it holds for all `1 ≤ k` (`realInterleavingDist_subdiv_dag_homology_le`).
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory PaperLib.CategoryTheory PaperLib.CategoryTheory.Preorder Limits Relation
open scoped NNReal ENNReal

universe u v

/-! ### Naive `dFl`-homotopy category `h_{dFl} TcDgr` -/

section NaiveDFlHomotopyCategory
/-- Hom-relation on `TcDgr` identifying `sysDFl`-homotopic triangle-collapsing digraph maps. -/
def sysDFlHomRel : HomRel TcDgr.{u} := fun _ _ f g ↦ sysDFl.Homotopic f g
lemma sysDFlHomRel_def : sysDFlHomRel.{u} = fun _ _ f g ↦ sysDFl.Homotopic f g := by rfl
/-- Two morphisms in `TcDgr` satisfy `sysDFlHomRel` iff they are `sysDFl`-homotopic. -/
@[simp, grind =] theorem sysDFlHomRel_iff {G H : TcDgr.{u}} {f g : G ⟶ H} :
    sysDFlHomRel f g ↔ sysDFl.Homotopic f g := by rfl

/-- Congruence structure on `sysDFlHomRel` induced by transitivity of `sysDFl`. -/
instance instCongruenceSysDFlHomRel : CategoryTheory.Congruence (sysDFlHomRel.{u}) :=
  have : HomRel.IsStableUnderPrecomp (sysDFlHomRel.{u}) :=
    ⟨by intro _ _ _ f _ _ hg
        exact sysDFlHomRel_iff.mpr (isTransitive_sysDFl.whiskerLeft f (sysDFlHomRel_iff.mp hg))⟩
  have : HomRel.IsStableUnderPostcomp (sysDFlHomRel.{u}) :=
    ⟨by intro _ _ _ _ _ g hf
        exact sysDFlHomRel_iff.mpr (isTransitive_sysDFl.whiskerRight (sysDFlHomRel_iff.mp hf) g)⟩
  ⟨{ refl := fun f ↦ sysDFlHomRel_iff.mpr (.refl f)
     symm := fun h ↦ sysDFlHomRel_iff.mpr (sysDFlHomRel_iff.mp h).symm
     trans := fun h₁ h₂ ↦
       sysDFlHomRel_iff.mpr ((sysDFlHomRel_iff.mp h₁).trans (sysDFlHomRel_iff.mp h₂)) }⟩

/-- The naive `dFl`-homotopy category `h_{dFl} TcDgr` of simple digraphs modulo `sysDFl`-homotopy
of triangle-collapsing digraph maps. -/
abbrev NaiveDFlHomotopyCat : Type (u + 1) := CategoryTheory.Quotient (sysDFlHomRel.{u})
/-- Canonical quotient projection functor `[•]_{dFl} : TcDgr ⥤ NaiveDFlHomotopyCat`. -/
def toNaiveDFlHomotopyCat : TcDgr.{u} ⥤ NaiveDFlHomotopyCat.{u} :=
  CategoryTheory.Quotient.functor (sysDFlHomRel.{u})
lemma toNaiveDFlHomotopyCat_def :
    toNaiveDFlHomotopyCat.{u} = CategoryTheory.Quotient.functor (sysDFlHomRel.{u}) := by rfl
/-- Underlying `TcDgr` object of `[G]_{dFl}`. -/
@[simp] theorem toNaiveDFlHomotopyCat_obj_as (G : TcDgr.{u}) :
    (toNaiveDFlHomotopyCat.obj G).as = G := by rfl
/-- Fullness of the quotient functor `toNaiveDFlHomotopyCat`. -/
instance instFullToNaiveDFlHomotopyCat : toNaiveDFlHomotopyCat.{u}.Full := by
  rw [toNaiveDFlHomotopyCat_def]; infer_instance
/-- Essential surjectivity of the quotient functor `toNaiveDFlHomotopyCat`. -/
instance instEssSurjToNaiveDFlHomotopyCat : toNaiveDFlHomotopyCat.{u}.EssSurj := by
  rw [toNaiveDFlHomotopyCat_def]; infer_instance

/-- Two triangle-collapsing digraph maps become equal in `NaiveDFlHomotopyCat` iff they are
`sysDFl`-homotopic. -/
@[simp] theorem toNaiveDFlHomotopyCat_map_eq_iff {G H : TcDgr.{u}} {f g : G ⟶ H} :
    toNaiveDFlHomotopyCat.map f = toNaiveDFlHomotopyCat.map g ↔ sysDFl.Homotopic f g := by
  rw [toNaiveDFlHomotopyCat_def, CategoryTheory.Quotient.functor_map_eq_iff, sysDFlHomRel_iff]
/-- `sysDFl`-homotopic morphisms map to equal morphisms in `NaiveDFlHomotopyCat`. -/
theorem toNaiveDFlHomotopyCat_sound {G H : TcDgr.{u}} {f g : G ⟶ H} (h : sysDFl.Homotopic f g) :
    toNaiveDFlHomotopyCat.map f = toNaiveDFlHomotopyCat.map g :=
  toNaiveDFlHomotopyCat_map_eq_iff.mpr h
/-- Two simple digraphs become isomorphic in `NaiveDFlHomotopyCat` iff they are `sysDFl`-homotopy
equivalent in `TcDgr`. -/
theorem nonempty_iso_toNaiveDFlHomotopyCat_iff {G H : TcDgr.{u}} :
    Nonempty (toNaiveDFlHomotopyCat.obj G ≅ toNaiveDFlHomotopyCat.obj H) ↔
      sysDFl.ObjHomotopyEquiv G H := by
  refine ⟨fun ⟨e⟩ ↦ ⟨toNaiveDFlHomotopyCat.preimage e.hom, toNaiveDFlHomotopyCat.preimage e.inv,
    toNaiveDFlHomotopyCat_map_eq_iff.mp ?_, toNaiveDFlHomotopyCat_map_eq_iff.mp ?_⟩, ?_⟩
  · rw [toNaiveDFlHomotopyCat.map_comp, toNaiveDFlHomotopyCat.map_preimage,
      toNaiveDFlHomotopyCat.map_preimage, e.hom_inv_id, toNaiveDFlHomotopyCat.map_id]
  · rw [toNaiveDFlHomotopyCat.map_comp, toNaiveDFlHomotopyCat.map_preimage,
      toNaiveDFlHomotopyCat.map_preimage, e.inv_hom_id, toNaiveDFlHomotopyCat.map_id]
  · rintro ⟨f, g, hfg, hgf⟩
    refine ⟨⟨toNaiveDFlHomotopyCat.map f, toNaiveDFlHomotopyCat.map g, ?_, ?_⟩⟩ <;>
      rw [← toNaiveDFlHomotopyCat.map_comp]
    · rw [toNaiveDFlHomotopyCat_sound hfg, toNaiveDFlHomotopyCat.map_id]
    · rw [toNaiveDFlHomotopyCat_sound hgf, toNaiveDFlHomotopyCat.map_id]
end NaiveDFlHomotopyCategory

/-! ### Homology factorisation and generic stability -/

section HomologyFactorisationAndStability
/-- `sysDFl`-homotopic morphisms induce identical maps on graded directed flag homology. -/
theorem sysDFl_gradedHomology_map_eq (𝔽 : Type v) [Field 𝔽] {G H : TcDgr.{u}} {f g : G ⟶ H}
    (h : sysDFl.Homotopic f g) :
    (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽).map f =
      (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽).map g :=
  pullback_sysWkRPC_gradedHomology_map_eq 𝔽 (dFlTcFunctor ⋙ tcOSCToWkRPC)
    (sysDFl_eq_pullback_wkRPC ▸ h)

/-- Degree-`k` directed flag homology descended to `NaiveDFlHomotopyCat`. -/
noncomputable def dFlHomologyThroughNaive (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    NaiveDFlHomotopyCat.{u} ⥤ ModuleCat.{max u v} 𝔽 :=
  CategoryTheory.Quotient.lift sysDFlHomRel (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
    fun _ _ _ _ h ↦ sysDFl_homology_map_eq 𝔽 (sysDFlHomRel_iff.mp h) k
lemma dFlHomologyThroughNaive_def (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    dFlHomologyThroughNaive.{u, v} 𝔽 k = CategoryTheory.Quotient.lift sysDFlHomRel
      (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
      fun _ _ _ _ h ↦ sysDFl_homology_map_eq 𝔽 (sysDFlHomRel_iff.mp h) k := by rfl
/-- Exact functor factorisation of degree-`k` directed flag homology through
`NaiveDFlHomotopyCat`. -/
@[simp] theorem toNaiveDFlHomotopyCat_comp_dFlHomologyThroughNaive (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    toNaiveDFlHomotopyCat.{u} ⋙ dFlHomologyThroughNaive 𝔽 k =
      dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k := by
  rw [toNaiveDFlHomotopyCat_def, dFlHomologyThroughNaive_def]
  exact CategoryTheory.Quotient.lift_spec _ _ _
/-- Natural isomorphism witnessing degree-`k` factorisation through `NaiveDFlHomotopyCat`. -/
noncomputable def toNaiveDFlHomotopyCatCompDFlHomologyIso (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    toNaiveDFlHomotopyCat.{u} ⋙ dFlHomologyThroughNaive 𝔽 k ≅
      dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k :=
  eqToIso (toNaiveDFlHomotopyCat_comp_dFlHomologyThroughNaive 𝔽 k)

/-- Graded directed flag homology `H ∘ dFl` descended to `NaiveDFlHomotopyCat`. -/
noncomputable def dFlGradedHomologyThroughNaive (𝔽 : Type v) [Field 𝔽] :
    NaiveDFlHomotopyCat.{u} ⥤ GradedObject ℕ (ModuleCat.{max u v} 𝔽) :=
  CategoryTheory.Quotient.lift sysDFlHomRel
    (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
    fun _ _ _ _ h ↦ sysDFl_gradedHomology_map_eq 𝔽 (sysDFlHomRel_iff.mp h)
lemma dFlGradedHomologyThroughNaive_def (𝔽 : Type v) [Field 𝔽] :
    dFlGradedHomologyThroughNaive.{u, v} 𝔽 = CategoryTheory.Quotient.lift sysDFlHomRel
      (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
      fun _ _ _ _ h ↦ sysDFl_gradedHomology_map_eq 𝔽 (sysDFlHomRel_iff.mp h) := by rfl
/-- Exact functor factorisation of graded directed flag homology through `NaiveDFlHomotopyCat`. -/
@[simp] theorem toNaiveDFlHomotopyCat_comp_dFlGradedHomologyThroughNaive (𝔽 : Type v) [Field 𝔽] :
    toNaiveDFlHomotopyCat.{u} ⋙ dFlGradedHomologyThroughNaive 𝔽 =
      dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽 := by
  rw [toNaiveDFlHomotopyCat_def, dFlGradedHomologyThroughNaive_def]
  exact CategoryTheory.Quotient.lift_spec _ _ _
/-- Natural isomorphism witnessing graded factorisation through `NaiveDFlHomotopyCat`. -/
noncomputable def toNaiveDFlHomotopyCatCompDFlGradedHomologyIso (𝔽 : Type v) [Field 𝔽] :
    toNaiveDFlHomotopyCat.{u} ⋙ dFlGradedHomologyThroughNaive 𝔽 ≅
      dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽 :=
  eqToIso (toNaiveDFlHomotopyCat_comp_dFlGradedHomologyThroughNaive 𝔽)
/-- Evaluating `dFlGradedHomologyThroughNaive` in degree `k` yields `dFlHomologyThroughNaive`. -/
@[simp] theorem dFlGradedHomologyThroughNaive_comp_eval (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    dFlGradedHomologyThroughNaive.{u, v} 𝔽 ⋙ GradedObject.eval k = dFlHomologyThroughNaive 𝔽 k := by
  have h := toNaiveDFlHomotopyCat_comp_dFlGradedHomologyThroughNaive.{u, v} 𝔽
  rw [toNaiveDFlHomotopyCat_def] at h; rw [dFlHomologyThroughNaive_def]
  exact CategoryTheory.Quotient.lift_unique _ _ _ _ (by rw [← Functor.assoc, h]; rfl)

private def naiveDFlRayInterleaving {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {σ : ℝ≥0 →+ P} (hσ : Monotone σ) {M N : Diagram P TcDgr.{u}} {δ : ℝ≥0}
    (f : M ⟶ shiftFunctor (σ δ) ⋙ N) (g : N ⟶ shiftFunctor (σ δ) ⋙ M)
    (hfg : ∀ p : P, sysDFl.Homotopic (f.app p ≫ g.app (p + σ δ))
      (M.map (homOfLE ((le_add_of_nonneg_right (monotone_shift_nonneg hσ δ)).trans
        (le_add_of_nonneg_right (monotone_shift_nonneg hσ δ))))))
    (hgf : ∀ p : P, sysDFl.Homotopic (g.app p ≫ f.app (p + σ δ))
      (N.map (homOfLE ((le_add_of_nonneg_right (monotone_shift_nonneg hσ δ)).trans
        (le_add_of_nonneg_right (monotone_shift_nonneg hσ δ)))))) :
    Interleaving (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (monotone_shift_nonneg hσ δ) where
  φ p := toNaiveDFlHomotopyCat.map (f.app p)
  ψ p := toNaiveDFlHomotopyCat.map (g.app p)
  naturality_φ h := (toNaiveDFlHomotopyCat.map_comp _ _).symm.trans <|
    (congrArg toNaiveDFlHomotopyCat.map (f.naturality (homOfLE h))).trans
      (toNaiveDFlHomotopyCat.map_comp _ _)
  naturality_ψ h := (toNaiveDFlHomotopyCat.map_comp _ _).symm.trans <|
    (congrArg toNaiveDFlHomotopyCat.map (g.naturality (homOfLE h))).trans
      (toNaiveDFlHomotopyCat.map_comp _ _)
  φ_ψ p := (toNaiveDFlHomotopyCat.map_comp _ _).symm.trans (toNaiveDFlHomotopyCat_sound (hfg p))
  ψ_φ p := (toNaiveDFlHomotopyCat.map_comp _ _).symm.trans (toNaiveDFlHomotopyCat_sound (hgf p))

/-- Projecting `ℝ`-indexed `TcDgr` diagrams to `NaiveDFlHomotopyCat` is `1`-Lipschitz. -/
theorem realInterleavingDist_toNaiveDFlHomotopyCat_le (M N : Diagram ℝ TcDgr.{u}) :
    realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤
      realInterleavingDist M N := realInterleavingDist_whiskerRight_le M N toNaiveDFlHomotopyCat
/-- Graded directed flag homology over `ℝ` is bounded by `d_I` in `NaiveDFlHomotopyCat`. -/
theorem realInterleavingDist_dFlGradedHomology_le_naive (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ TcDgr.{u}) :
    realInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽) ≤
      realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) := by
  simpa only [Functor.assoc, toNaiveDFlHomotopyCat_comp_dFlGradedHomologyThroughNaive] using
    realInterleavingDist_whiskerRight_le (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (dFlGradedHomologyThroughNaive 𝔽)
/-- Degree-`k` directed flag homology over `ℝ` is bounded by `d_I` in `NaiveDFlHomotopyCat`. -/
theorem realInterleavingDist_dFlHomology_le_naive (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ TcDgr.{u}) (k : ℕ) :
    realInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k) ≤
      realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) := by
  simpa only [Functor.assoc, toNaiveDFlHomotopyCat_comp_dFlHomologyThroughNaive] using
    realInterleavingDist_whiskerRight_le (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (dFlHomologyThroughNaive 𝔽 k)
/-- Interleaving-distance chain `d_I((H ∘ dFl)(M), (H ∘ dFl)(N)) ≤ d_I([M]_{dFl}, [N]_{dFl}) ≤
d_I(M, N)` over `ℝ`. -/
theorem realInterleavingDist_dFlGradedHomology_chain (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ TcDgr.{u}) :
    realInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
          (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽) ≤
        realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ∧
      realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤
        realInterleavingDist M N :=
  ⟨realInterleavingDist_dFlGradedHomology_le_naive 𝔽 M N,
    realInterleavingDist_toNaiveDFlHomotopyCat_le M N⟩
/-- Degree-`k` interleaving-distance chain over `ℝ` through `NaiveDFlHomotopyCat`. -/
theorem realInterleavingDist_dFlHomology_chain (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ TcDgr.{u}) (k : ℕ) :
    realInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
          (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k) ≤
        realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ∧
      realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤
        realInterleavingDist M N :=
  ⟨realInterleavingDist_dFlHomology_le_naive 𝔽 M N k,
    realInterleavingDist_toNaiveDFlHomotopyCat_le M N⟩

/-- Projecting `ℝ≥0`-indexed `TcDgr` diagrams to `NaiveDFlHomotopyCat` is `1`-Lipschitz. -/
theorem nnrealInterleavingDist_toNaiveDFlHomotopyCat_le (M N : Diagram ℝ≥0 TcDgr.{u}) :
    nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤
      nnrealInterleavingDist M N := nnrealInterleavingDist_whiskerRight_le M N toNaiveDFlHomotopyCat
/-- Graded directed flag homology over `ℝ≥0` is bounded by `d_I` in `NaiveDFlHomotopyCat`. -/
theorem nnrealInterleavingDist_dFlGradedHomology_le_naive (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ≥0 TcDgr.{u}) :
    nnrealInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽) ≤
      nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) := by
  simpa only [Functor.assoc, toNaiveDFlHomotopyCat_comp_dFlGradedHomologyThroughNaive] using
    nnrealInterleavingDist_whiskerRight_le (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (dFlGradedHomologyThroughNaive 𝔽)
/-- Degree-`k` directed flag homology over `ℝ≥0` is bounded by `d_I` in `NaiveDFlHomotopyCat`. -/
theorem nnrealInterleavingDist_dFlHomology_le_naive (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ≥0 TcDgr.{u}) (k : ℕ) :
    nnrealInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k) ≤
      nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) := by
  simpa only [Functor.assoc, toNaiveDFlHomotopyCat_comp_dFlHomologyThroughNaive] using
    nnrealInterleavingDist_whiskerRight_le (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (dFlHomologyThroughNaive 𝔽 k)
/-- Interleaving-distance chain over `ℝ≥0` for graded directed flag homology. -/
theorem nnrealInterleavingDist_dFlGradedHomology_chain (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ≥0 TcDgr.{u}) :
    nnrealInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
          (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽) ≤
        nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ∧
      nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤
        nnrealInterleavingDist M N :=
  ⟨nnrealInterleavingDist_dFlGradedHomology_le_naive 𝔽 M N,
    nnrealInterleavingDist_toNaiveDFlHomotopyCat_le M N⟩
/-- Degree-`k` interleaving-distance chain over `ℝ≥0` through `NaiveDFlHomotopyCat`. -/
theorem nnrealInterleavingDist_dFlHomology_chain (𝔽 : Type v) [Field 𝔽]
    (M N : Diagram ℝ≥0 TcDgr.{u}) (k : ℕ) :
    nnrealInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
          (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k) ≤
        nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ∧
      nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤
        nnrealInterleavingDist M N :=
  ⟨nnrealInterleavingDist_dFlHomology_le_naive 𝔽 M N k,
    nnrealInterleavingDist_toNaiveDFlHomotopyCat_le M N⟩

section PointwiseReal
variable {M N : Diagram ℝ TcDgr.{u}} {δ : ℝ≥0}
  (f : M ⟶ shiftFunctor (realShiftRay δ) ⋙ N) (g : N ⟶ shiftFunctor (realShiftRay δ) ⋙ M)
  (hfg : ∀ t : ℝ, sysDFl.Homotopic (f.app t ≫ g.app (t + realShiftRay δ))
    (M.map (homOfLE ((le_add_of_nonneg_right δ.coe_nonneg).trans
      (le_add_of_nonneg_right δ.coe_nonneg)))))
  (hgf : ∀ t : ℝ, sysDFl.Homotopic (g.app t ≫ f.app (t + realShiftRay δ))
    (N.map (homOfLE ((le_add_of_nonneg_right δ.coe_nonneg).trans
      (le_add_of_nonneg_right δ.coe_nonneg)))))
include f g hfg hgf

/-- Explicit `δ`-interleaving in `NaiveDFlHomotopyCat` over `ℝ` from pointwise `sysDFl`-homotopic
shift natural transformations. -/
def naiveDFlRealInterleaving :
    Interleaving (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (monotone_shift_nonneg monotone_realShiftRay δ) :=
  naiveDFlRayInterleaving monotone_realShiftRay f g hfg hgf
/-- Pointwise `sysDFl`-homotopic `δ`-shift transformations over `ℝ` give `d_I ≤ δ` in
`NaiveDFlHomotopyCat`. -/
theorem realInterleavingDist_toNaiveDFlHomotopyCat_le_of_homotopic :
    realInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤ (δ : ℝ≥0∞) :=
  realInterleavingDist_le_of_interleaving (naiveDFlRealInterleaving f g hfg hgf)
/-- Pointwise `sysDFl`-homotopic `δ`-shift transformations over `ℝ` give `d_I ≤ δ` on graded
directed flag homology. -/
theorem realInterleavingDist_dFlGradedHomology_le_of_homotopic (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽) ≤ (δ : ℝ≥0∞) :=
  (realInterleavingDist_dFlGradedHomology_le_naive 𝔽 M N).trans
    (realInterleavingDist_toNaiveDFlHomotopyCat_le_of_homotopic f g hfg hgf)
/-- Pointwise `sysDFl`-homotopic `δ`-shift transformations over `ℝ` give `d_I ≤ δ` on degree-`k`
directed flag homology. -/
theorem realInterleavingDist_dFlHomology_le_of_homotopic (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    realInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k) ≤ (δ : ℝ≥0∞) :=
  (realInterleavingDist_dFlHomology_le_naive 𝔽 M N k).trans
    (realInterleavingDist_toNaiveDFlHomotopyCat_le_of_homotopic f g hfg hgf)
end PointwiseReal

section PointwiseNNReal
variable {M N : Diagram ℝ≥0 TcDgr.{u}} {δ : ℝ≥0}
  (f : M ⟶ shiftFunctor (AddMonoidHom.id ℝ≥0 δ) ⋙ N)
  (g : N ⟶ shiftFunctor (AddMonoidHom.id ℝ≥0 δ) ⋙ M)
  (hfg : ∀ t : ℝ≥0, sysDFl.Homotopic (f.app t ≫ g.app (t + AddMonoidHom.id ℝ≥0 δ))
    (M.map (homOfLE (le_self_add.trans le_self_add))))
  (hgf : ∀ t : ℝ≥0, sysDFl.Homotopic (g.app t ≫ f.app (t + AddMonoidHom.id ℝ≥0 δ))
    (N.map (homOfLE (le_self_add.trans le_self_add))))
include f g hfg hgf

/-- Explicit `δ`-interleaving in `NaiveDFlHomotopyCat` over `ℝ≥0` from pointwise `sysDFl`-homotopic
shift natural transformations. -/
def naiveDFlNNRealInterleaving :
    Interleaving (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat)
      (monotone_shift_nonneg monotone_nnrealIdRay δ) :=
  naiveDFlRayInterleaving monotone_nnrealIdRay f g hfg hgf
/-- Pointwise `sysDFl`-homotopic `δ`-shift transformations over `ℝ≥0` give `d_I ≤ δ` in
`NaiveDFlHomotopyCat`. -/
theorem nnrealInterleavingDist_toNaiveDFlHomotopyCat_le_of_homotopic :
    nnrealInterleavingDist (M ⋙ toNaiveDFlHomotopyCat) (N ⋙ toNaiveDFlHomotopyCat) ≤ (δ : ℝ≥0∞) :=
  nnrealInterleavingDist_le_of_interleaving (naiveDFlNNRealInterleaving f g hfg hgf)
/-- Pointwise `sysDFl`-homotopic `δ`-shift transformations over `ℝ≥0` give `d_I ≤ δ` on graded
directed flag homology. -/
theorem nnrealInterleavingDist_dFlGradedHomology_le_of_homotopic (𝔽 : Type v) [Field 𝔽] :
    nnrealInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽) ≤ (δ : ℝ≥0∞) :=
  (nnrealInterleavingDist_dFlGradedHomology_le_naive 𝔽 M N).trans
    (nnrealInterleavingDist_toNaiveDFlHomotopyCat_le_of_homotopic f g hfg hgf)
/-- Pointwise `sysDFl`-homotopic `δ`-shift transformations over `ℝ≥0` give `d_I ≤ δ` on degree-`k`
directed flag homology. -/
theorem nnrealInterleavingDist_dFlHomology_le_of_homotopic (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    nnrealInterleavingDist (M ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k)
        (N ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k) ≤ (δ : ℝ≥0∞) :=
  (nnrealInterleavingDist_dFlHomology_le_naive 𝔽 M N k).trans
    (nnrealInterleavingDist_toNaiveDFlHomotopyCat_le_of_homotopic f g hfg hgf)
end PointwiseNNReal
end HomologyFactorisationAndStability

/-! ### Entrance-time supremum stability on a common vertex set -/

section EntranceTimeStability
variable (𝔽 : Type v) [Field 𝔽] {V : Type u} (F₁ F₂ : DigraphFiltration V)

/-- Explicit `(δ + ε)`-interleaving in `StDgr` between filtrations `F₁, F₂` on `V` satisfying
`entranceTimeSupDist F₁ F₂ ≤ δ` (`ε > 0`), given by the identity vertex map in both directions. -/
def entranceTimeStDgrInterleaving {F₁ F₂ : DigraphFiltration V} {δ ε : ℝ≥0}
    (hδ : entranceTimeSupDist F₁ F₂ ≤ (δ : ℝ≥0∞)) (hε : 0 < ε) :
    Interleaving F₁.toStDgrDiagram F₂.toStDgrDiagram
      (monotone_shift_nonneg monotone_realShiftRay (δ + ε)) where
  φ t := ⟨id, fun _ _ huv ↦ (interleaving_le_of_entranceTimeSupDist_le hδ hε t).1 huv⟩
  ψ t := ⟨id, fun _ _ huv ↦ (interleaving_le_of_entranceTimeSupDist_le hδ hε t).2 huv⟩
  naturality_φ _ := StDgr.Hom.ext rfl
  naturality_ψ _ := StDgr.Hom.ext rfl
  φ_ψ _ := StDgr.Hom.ext rfl
  ψ_φ _ := StDgr.Hom.ext rfl

/-- `StDgr` interleaving distance over `ℝ` is bounded by `entranceTimeSupDist`. -/
theorem realInterleavingDist_toStDgrDiagram_le_entranceTimeSupDist :
    realInterleavingDist F₁.toStDgrDiagram F₂.toStDgrDiagram ≤ entranceTimeSupDist F₁ F₂ := by
  by_cases htop : entranceTimeSupDist F₁ F₂ = ⊤
  · rw [htop]; exact le_top
  · lift entranceTimeSupDist F₁ F₂ to ℝ≥0 using htop with δ hδeq
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [← ENNReal.coe_add]
    exact realInterleavingDist_le_of_interleaving (entranceTimeStDgrInterleaving hδeq.symm.le hε)
/-- `TcDgr` interleaving distance over `ℝ` is bounded by `entranceTimeSupDist`. -/
theorem realInterleavingDist_toTcDgrDiagram_le_entranceTimeSupDist :
    realInterleavingDist F₁.toTcDgrDiagram F₂.toTcDgrDiagram ≤ entranceTimeSupDist F₁ F₂ :=
  (realInterleavingDist_whiskerRight_le F₁.toStDgrDiagram F₂.toStDgrDiagram stDgrToTcDgr).trans
    (realInterleavingDist_toStDgrDiagram_le_entranceTimeSupDist F₁ F₂)
/-- Entrance-time supremum stability for graded persistent directed flag homology over `ℝ`. -/
theorem realInterleavingDist_persistentDFlGradedHomology_le_entranceTimeSupDist :
    realInterleavingDist (persistentDFlGradedHomology 𝔽 F₁) (persistentDFlGradedHomology 𝔽 F₂) ≤
      entranceTimeSupDist F₁ F₂ :=
  (realInterleavingDist_whiskerRight_le F₁.toTcDgrDiagram F₂.toTcDgrDiagram
      (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽)).trans
    (realInterleavingDist_toTcDgrDiagram_le_entranceTimeSupDist F₁ F₂)
/-- Entrance-time supremum stability for degree-`k` persistent directed flag homology over `ℝ`. -/
theorem realInterleavingDist_persistentDFlHomology_le_entranceTimeSupDist (k : ℕ) :
    realInterleavingDist (persistentDFlHomology 𝔽 F₁ k) (persistentDFlHomology 𝔽 F₂ k) ≤
      entranceTimeSupDist F₁ F₂ :=
  (realInterleavingDist_persistentDFlHomology_le_graded 𝔽 F₁ F₂ k).trans
    (realInterleavingDist_persistentDFlGradedHomology_le_entranceTimeSupDist 𝔽 F₁ F₂)
/-- Entrance-time supremum stability for degree-`k` persistent allowed-path homology over `ℝ`. -/
theorem realInterleavingDist_persistentAllowedHomology_le_entranceTimeSupDist (k : ℕ) :
    realInterleavingDist (persistentAllowedHomology 𝔽 F₁ k) (persistentAllowedHomology 𝔽 F₂ k) ≤
      entranceTimeSupDist F₁ F₂ :=
  (realInterleavingDist_whiskerRight_le F₁.toStDgrDiagram F₂.toStDgrDiagram
      (stDgrToWkDgr ⋙ allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k)).trans
    (realInterleavingDist_toStDgrDiagram_le_entranceTimeSupDist F₁ F₂)
/-- Entrance-time supremum stability for `StDgr` diagrams restricted to `ℝ≥0`. -/
theorem nnrealInterleavingDist_toNNRealStDgrDiagram_le_entranceTimeSupDist :
    nnrealInterleavingDist F₁.toNNRealStDgrDiagram F₂.toNNRealStDgrDiagram ≤
      entranceTimeSupDist F₁ F₂ :=
  (nnrealInterleavingDist_le_realInterleavingDist F₁.toStDgrDiagram F₂.toStDgrDiagram).trans
    (realInterleavingDist_toStDgrDiagram_le_entranceTimeSupDist F₁ F₂)
/-- Entrance-time supremum stability for `TcDgr` diagrams restricted to `ℝ≥0`. -/
theorem nnrealInterleavingDist_toNNRealTcDgrDiagram_le_entranceTimeSupDist :
    nnrealInterleavingDist F₁.toNNRealTcDgrDiagram F₂.toNNRealTcDgrDiagram ≤
      entranceTimeSupDist F₁ F₂ :=
  (nnrealInterleavingDist_le_realInterleavingDist F₁.toTcDgrDiagram F₂.toTcDgrDiagram).trans
    (realInterleavingDist_toTcDgrDiagram_le_entranceTimeSupDist F₁ F₂)
/-- Entrance-time supremum stability for graded persistent directed flag homology over `ℝ≥0`. -/
theorem nnrealInterleavingDist_nnrealPersistentDFlGradedHomology_le_entranceTimeSupDist :
    nnrealInterleavingDist (nnrealPersistentDFlGradedHomology 𝔽 F₁)
        (nnrealPersistentDFlGradedHomology 𝔽 F₂) ≤ entranceTimeSupDist F₁ F₂ :=
  (nnrealInterleavingDist_le_realInterleavingDist
      (persistentDFlGradedHomology 𝔽 F₁) (persistentDFlGradedHomology 𝔽 F₂)).trans
    (realInterleavingDist_persistentDFlGradedHomology_le_entranceTimeSupDist 𝔽 F₁ F₂)
/-- Entrance-time supremum stability for degree-`k` persistent directed flag homology over
`ℝ≥0`. -/
theorem nnrealInterleavingDist_nnrealPersistentDFlHomology_le_entranceTimeSupDist (k : ℕ) :
    nnrealInterleavingDist (nnrealPersistentDFlHomology 𝔽 F₁ k)
        (nnrealPersistentDFlHomology 𝔽 F₂ k) ≤ entranceTimeSupDist F₁ F₂ :=
  (nnrealInterleavingDist_le_realInterleavingDist
      (persistentDFlHomology 𝔽 F₁ k) (persistentDFlHomology 𝔽 F₂ k)).trans
    (realInterleavingDist_persistentDFlHomology_le_entranceTimeSupDist 𝔽 F₁ F₂ k)
/-- Entrance-time supremum stability for degree-`k` persistent allowed-path homology over `ℝ≥0`. -/
theorem nnrealInterleavingDist_nnrealPersistentAllowedHomology_le_entranceTimeSupDist (k : ℕ) :
    nnrealInterleavingDist (nnrealPersistentAllowedHomology 𝔽 F₁ k)
        (nnrealPersistentAllowedHomology 𝔽 F₂ k) ≤ entranceTimeSupDist F₁ F₂ :=
  (nnrealInterleavingDist_le_realInterleavingDist
      (persistentAllowedHomology 𝔽 F₁ k) (persistentAllowedHomology 𝔽 F₂ k)).trans
    (realInterleavingDist_persistentAllowedHomology_le_entranceTimeSupDist 𝔽 F₁ F₂ k)
end EntranceTimeStability

/-! ### Weighted DAG subdivision stability -/

section SubdivisionStability
/-- Extended supremum weight `⨆ e ∈ F, w(e)` of a subset of directed edges `F ⊆ E(G)`. -/
noncomputable def maxSubdivEdgeWeight {V : Type u} (G : WeightedDigraph V)
    (F : Set (DirEdge G.digraph)) : ℝ≥0∞ := ⨆ e : F, ENNReal.ofReal (G.weight e.1.adj)
lemma maxSubdivEdgeWeight_def {V : Type u} (G : WeightedDigraph V) (F : Set (DirEdge G.digraph)) :
    maxSubdivEdgeWeight G F = ⨆ e : F, ENNReal.ofReal (G.weight e.1.adj) := by rfl
/-- When no edges are subdivided (`F = ∅`), `maxSubdivEdgeWeight G ∅ = 0`. -/
@[simp] theorem maxSubdivEdgeWeight_empty {V : Type u} (G : WeightedDigraph V) :
    maxSubdivEdgeWeight G ∅ = 0 := by rw [maxSubdivEdgeWeight_def]; simp
private lemma weight_le_of_maxSubdivEdgeWeight_le {V : Type u} {G : WeightedDigraph V}
    {F : Set (DirEdge G.digraph)} {δ : ℝ≥0} (hδ : maxSubdivEdgeWeight G F ≤ (δ : ℝ≥0∞)) (e : F) :
    G.weight e.1.adj ≤ (δ : ℝ) :=
  (ENNReal.ofReal_le_ofReal_iff δ.coe_nonneg).mp <|
    (show ENNReal.ofReal (G.weight e.1.adj) ≤ maxSubdivEdgeWeight G F by
      rw [maxSubdivEdgeWeight_def]
      exact le_iSup (fun e : F ↦ ENNReal.ofReal (G.weight e.1.adj)) e).trans
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hδ)
/-- On a finite nonempty edge set `F`, `maxSubdivEdgeWeight G F` agrees with `max_{e ∈ F} w(e)`. -/
theorem maxSubdivEdgeWeight_eq_sup' {V : Type u} (G : WeightedDigraph V)
    (F : Set (DirEdge G.digraph)) [Fintype F] [Nonempty F] :
    maxSubdivEdgeWeight G F =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty fun e : F ↦ G.weight e.1.adj) := by
  rw [maxSubdivEdgeWeight_def]
  refine le_antisymm (iSup_le fun e ↦ ENNReal.ofReal_le_ofReal
      (Finset.le_sup' (fun e : F ↦ G.weight e.1.adj) (Finset.mem_univ e))) ?_
  obtain ⟨e₀, -, he₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e : F ↦ G.weight e.1.adj)
  rw [he₀]; exact le_iSup (fun e : F ↦ ENNReal.ofReal (G.weight e.1.adj)) e₀

section SubdivMorphisms
variable {V : Type u} (G : WeightedDigraph V) {F : Set (DirEdge G.digraph)}
  (S : EdgeSubdivision G F)

/-- Natural transformation `SP(G) ⟶ shift δ SP(O^s_S G)` in `TcDgr` over `ℝ` induced by
`subdivIncl G S`. -/
def subdivInclNatTrans (δ : ℝ≥0) :
    G.shortestPathFiltration.toTcDgrDiagram ⟶
      shiftFunctor (realShiftRay δ) ⋙ (G.subdivide S).shortestPathFiltration.toTcDgrDiagram where
  app _ := ⟨subdivIncl G S, isTriangleCollapsingDigraphMap_subdivIncl_shift G S δ.coe_nonneg⟩
  naturality _ _ _ := TcDgr.Hom.ext rfl
/-- Natural transformation `SP(G) ⟶ shift δ SP(O^s_S G)` in `TcDgr` over `ℝ≥0` induced by
`subdivIncl G S`. -/
def subdivNNRealInclNatTrans (δ : ℝ≥0) :
    G.shortestPathFiltration.toNNRealTcDgrDiagram ⟶
      shiftFunctor (AddMonoidHom.id ℝ≥0 δ) ⋙
        (G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram where
  app t := (subdivInclNatTrans G S δ).app (t : ℝ)
  naturality _ _ _ := TcDgr.Hom.ext rfl
/-- Natural transformation `SP(O^s_S G) ⟶ shift δ SP(G)` in `TcDgr` over `ℝ` on a weighted DAG `G`
induced by `subdivRound G S`. -/
noncomputable def subdivRoundNatTrans (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) :
    (G.subdivide S).shortestPathFiltration.toTcDgrDiagram ⟶
      shiftFunctor (realShiftRay δ) ⋙ G.shortestPathFiltration.toTcDgrDiagram where
  app t := ⟨subdivRound G S,
    isTriangleCollapsingDigraphMap_subdivRound_shortestPathDigraph G S hDAG δ.coe_nonneg hδ t⟩
  naturality _ _ _ := TcDgr.Hom.ext rfl
/-- Natural transformation `SP(O^s_S G) ⟶ shift δ SP(G)` in `TcDgr` over `ℝ≥0` on a weighted DAG
`G` induced by `subdivRound G S`. -/
noncomputable def subdivNNRealRoundNatTrans (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) :
    (G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram ⟶
      shiftFunctor (AddMonoidHom.id ℝ≥0 δ) ⋙ G.shortestPathFiltration.toNNRealTcDgrDiagram where
  app t := (subdivRoundNatTrans G S hDAG δ hδ).app (t : ℝ)
  naturality _ _ _ := TcDgr.Hom.ext rfl

private lemma subdivIncl_comp_subdivRound_eq (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) (t : ℝ) :
    (subdivInclNatTrans G S δ).app t ≫
        (subdivRoundNatTrans G S hDAG δ hδ).app (t + realShiftRay δ) =
      G.shortestPathFiltration.toTcDgrDiagram.map
        (homOfLE ((le_add_of_nonneg_right δ.coe_nonneg).trans
          (le_add_of_nonneg_right δ.coe_nonneg))) :=
  TcDgr.Hom.ext (subdivRound_comp_subdivIncl G S)

/-- Interim half-collapsing `TcDgr` morphism `h : SP(O^s_S G)_t ⟶ SP(O^s_S G)_{t + δ + δ}` on a
weighted DAG `G`. -/
noncomputable def subdivHalfHom (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) (t : ℝ) :
    (G.subdivide S).shortestPathFiltration.toTcDgrDiagram.obj t ⟶
      (G.subdivide S).shortestPathFiltration.toTcDgrDiagram.obj
        (t + realShiftRay δ + realShiftRay δ) where
  toFun := subdivHalf G S
  isTriangleCollapsingDigraphMap := by
    change IsTriangleCollapsingDigraphMap _
      ((G.subdivide S).shortestPathDigraph (t + (δ : ℝ) + (δ : ℝ))) _
    rw [show t + (δ : ℝ) + (δ : ℝ) = t + 2 * (δ : ℝ) by ring]
    exact isTriangleCollapsingDigraphMap_subdivHalf_shortestPathDigraph G S hDAG δ.coe_nonneg hδ t

/-- Directional one-step `sysDFl`-homotopy from `subdivHalfHom` to the `2δ`-shift transition map of
`SP(O^s_S G)` at every threshold `-3 * δ / 2 ≤ t`. -/
theorem subdivHalf_oneStep_idShift (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) {t : ℝ} (ht : -3 * (δ : ℝ) / 2 ≤ t) :
    sysDFl.OneStep (subdivHalfHom G S hDAG δ hδ t)
      ((G.subdivide S).shortestPathFiltration.toTcDgrDiagram.map
        (homOfLE ((le_add_of_nonneg_right δ.coe_nonneg).trans
          (le_add_of_nonneg_right δ.coe_nonneg)))) := by
  refine sysDFl_oneStep_iff.mpr ⟨fun x y hxy ↦ ?_, fun x y hadj heq ↦
    absurd heq (subdivHalf_ne_of_adj G S hDAG hadj)⟩
  change adjOrEq ((G.subdivide S).shortestPathDigraph (t + (δ : ℝ) + (δ : ℝ))) (subdivHalf G S x) y
  rw [show t + (δ : ℝ) + (δ : ℝ) = t + 2 * (δ : ℝ) by ring]
  exact subdivHalf_adjOrEq_id G S δ.coe_nonneg hδ ht hxy

/-- Directional one-step `sysDFl`-homotopy from `subdivHalfHom` to `f ∘ g` at every threshold
`-3 * δ / 2 ≤ t`. -/
theorem subdivHalf_oneStep_roundCompIncl (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) {t : ℝ} (ht : -3 * (δ : ℝ) / 2 ≤ t) :
    sysDFl.OneStep (subdivHalfHom G S hDAG δ hδ t)
      ((subdivRoundNatTrans G S hDAG δ hδ).app t ≫
        (subdivInclNatTrans G S δ).app (t + realShiftRay δ)) := by
  refine sysDFl_oneStep_iff.mpr ⟨fun x y hxy ↦ ?_, fun x y hadj heq ↦
    subdivHalf_collapse_of_adj G S hDAG hadj heq⟩
  change adjOrEq ((G.subdivide S).shortestPathDigraph (t + (δ : ℝ) + (δ : ℝ)))
    (subdivHalf G S x) (subdivIncl G S (subdivRound G S y))
  rw [show t + (δ : ℝ) + (δ : ℝ) = t + 2 * (δ : ℝ) by ring]
  exact subdivHalf_adjOrEq_comp G S δ.coe_nonneg hδ ht hxy

/-- Two-step `sysDFl`-homotopy `f ∘ g ≃_{dFl} SP(O^s_S G)(t ≤ t + 2δ)` for `-3 * δ / 2 ≤ t`. -/
theorem subdivRound_comp_subdivIncl_homotopic (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) {t : ℝ} (ht : -3 * (δ : ℝ) / 2 ≤ t) :
    sysDFl.Homotopic
      ((subdivRoundNatTrans G S hDAG δ hδ).app t ≫
        (subdivInclNatTrans G S δ).app (t + realShiftRay δ))
      ((G.subdivide S).shortestPathFiltration.toTcDgrDiagram.map
        (homOfLE ((le_add_of_nonneg_right δ.coe_nonneg).trans
          (le_add_of_nonneg_right δ.coe_nonneg)))) :=
  (subdivHalf_oneStep_roundCompIncl G S hDAG δ hδ ht).homotopic.symm.trans
    (subdivHalf_oneStep_idShift G S hDAG δ hδ ht).homotopic

/-- Unconditional two-step `sysDFl`-homotopy `f ∘ g ≃_{dFl} SP(O^s_S G)(t ≤ t + 2δ)` on `ℝ≥0`. -/
theorem subdivNNRealRound_comp_subdivNNRealIncl_homotopic (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) (t : ℝ≥0) :
    sysDFl.Homotopic
      ((subdivNNRealRoundNatTrans G S hDAG δ hδ).app t ≫
        (subdivNNRealInclNatTrans G S δ).app (t + AddMonoidHom.id ℝ≥0 δ))
      ((G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram.map
        (homOfLE (le_self_add.trans le_self_add))) :=
  subdivRound_comp_subdivIncl_homotopic G S hDAG δ hδ (by linarith [t.coe_nonneg, δ.coe_nonneg])

/-- Explicit `δ`-interleaving over `ℝ≥0` in `NaiveDFlHomotopyCat` between `[SP(G)]_{dFl}` and
`[SP(O^s_S G)]_{dFl}` on a weighted DAG `G`. -/
noncomputable def subdivNaiveDFlNNRealInterleaving (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) :
    Interleaving (G.shortestPathFiltration.toNNRealTcDgrDiagram ⋙ toNaiveDFlHomotopyCat)
      ((G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram ⋙ toNaiveDFlHomotopyCat)
      (monotone_shift_nonneg monotone_nnrealIdRay δ) :=
  naiveDFlNNRealInterleaving (subdivNNRealInclNatTrans G S δ)
    (subdivNNRealRoundNatTrans G S hDAG δ hδ)
    (fun t ↦ subdivIncl_comp_subdivRound_eq G S hDAG δ hδ (t : ℝ) ▸ .refl _)
    (subdivNNRealRound_comp_subdivNNRealIncl_homotopic G S hDAG δ hδ)
/-- Interleaving bound `≤ δ` over `ℝ≥0` in `NaiveDFlHomotopyCat` for a subdivided weighted DAG. -/
theorem nnrealInterleavingDist_subdiv_dag_naive_le_of_bound (hDAG : G.IsDAG) {δ : ℝ≥0}
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) :
    nnrealInterleavingDist
        (G.shortestPathFiltration.toNNRealTcDgrDiagram ⋙ toNaiveDFlHomotopyCat)
        ((G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram ⋙ toNaiveDFlHomotopyCat) ≤
      (δ : ℝ≥0∞) :=
  nnrealInterleavingDist_le_of_interleaving (subdivNaiveDFlNNRealInterleaving G S hDAG δ hδ)
/-- Supremum edge-weight stability `≤ maxSubdivEdgeWeight G F` over `ℝ≥0` in `NaiveDFlHomotopyCat`
for a subdivided weighted DAG. -/
theorem nnrealInterleavingDist_subdiv_dag_naive_le (hDAG : G.IsDAG) :
    nnrealInterleavingDist
        (G.shortestPathFiltration.toNNRealTcDgrDiagram ⋙ toNaiveDFlHomotopyCat)
        ((G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram ⋙ toNaiveDFlHomotopyCat) ≤
      maxSubdivEdgeWeight G F := by
  by_cases htop : maxSubdivEdgeWeight G F = ⊤
  · rw [htop]; exact le_top
  · lift maxSubdivEdgeWeight G F to ℝ≥0 using htop with δ hδeq
    exact nnrealInterleavingDist_subdiv_dag_naive_le_of_bound G S hDAG
      (weight_le_of_maxSubdivEdgeWeight_le hδeq.symm.le)
end SubdivMorphisms

section SubdivHomologyStability
variable (𝔽 : Type v) [Field 𝔽] {V : Type u} (G : WeightedDigraph V)
  {F : Set (DirEdge G.digraph)} (S : EdgeSubdivision G F)

/-- Graded persistent directed flag homology stability `≤ maxSubdivEdgeWeight G F` over `ℝ≥0` for a
subdivided weighted DAG. -/
theorem nnrealInterleavingDist_subdiv_dag_graded_le (hDAG : G.IsDAG) :
    nnrealInterleavingDist (nnrealPersistentDFlGradedHomology 𝔽 G.shortestPathFiltration)
        (nnrealPersistentDFlGradedHomology 𝔽 (G.subdivide S).shortestPathFiltration) ≤
      maxSubdivEdgeWeight G F :=
  (nnrealInterleavingDist_dFlGradedHomology_le_naive 𝔽
      G.shortestPathFiltration.toNNRealTcDgrDiagram
      (G.subdivide S).shortestPathFiltration.toNNRealTcDgrDiagram).trans
    (nnrealInterleavingDist_subdiv_dag_naive_le G S hDAG)
/-- Degree-`k` persistent directed flag homology stability `≤ maxSubdivEdgeWeight G F` over `ℝ≥0`
in every degree `k` (including `k = 0`) for a subdivided weighted DAG. -/
theorem nnrealInterleavingDist_subdiv_dag_homology_le (hDAG : G.IsDAG) (k : ℕ) :
    nnrealInterleavingDist (nnrealPersistentDFlHomology 𝔽 G.shortestPathFiltration k)
        (nnrealPersistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration k) ≤
      maxSubdivEdgeWeight G F :=
  (nnrealInterleavingDist_persistentDFlHomology_le_graded 𝔽
      G.shortestPathFiltration (G.subdivide S).shortestPathFiltration k).trans
    (nnrealInterleavingDist_subdiv_dag_graded_le 𝔽 G S hDAG)

private lemma dFl_bot_simplices_succ (W : Type u) (k : ℕ) :
    (dFl (⊥ : Digraph W)).simplices (k + 1) = ∅ := by
  ext p
  simp only [mem_dFl_simplices, isDirectedClique_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ hadj ↦ hadj Fin.zero_lt_one
private lemma isZero_persistentDFlHomology_succ_of_nonpos {W : Type u} (H : WeightedDigraph W)
    (k : ℕ) {t : ℝ} (ht : t ≤ 0) :
    IsZero ((persistentDFlHomology 𝔽 H.shortestPathFiltration (k + 1)).obj t) := by
  change IsZero ((omegaChainComplex 𝔽 (dFl (H.shortestPathDigraph t)).toPathComplex).homology
    (k + 1))
  rw [H.shortestPathDigraph_eq_bot_of_nonpos ht]
  exact isZero_osc_homology_of_simplices_empty 𝔽 (dFl (⊥ : Digraph W))
    (dFl_bot_simplices_succ W k)

/-- Explicit `δ`-interleaving over `ℝ` between `(H_{k+1} ∘ dFl)(SP(G))` and
`(H_{k+1} ∘ dFl)(SP(O^s_S G))` on a weighted DAG `G` in every positive degree `k + 1`. -/
noncomputable def subdivDFlHomologySuccRealInterleaving (hDAG : G.IsDAG) (δ : ℝ≥0)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) (k : ℕ) :
    Interleaving (persistentDFlHomology 𝔽 G.shortestPathFiltration (k + 1))
      (persistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration (k + 1))
      (monotone_shift_nonneg monotone_realShiftRay δ) where
  φ t := (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 (k + 1)).map
    ((subdivInclNatTrans G S δ).app t)
  ψ t := (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 (k + 1)).map
    ((subdivRoundNatTrans G S hDAG δ hδ).app t)
  naturality_φ h := by
    let Hk := dFlTcFunctor.{u} ⋙ tcOSCToWkRPC.{u} ⋙ pathHomologyFunctor 𝔽 (k + 1)
    exact (Hk.map_comp _ _).symm.trans <|
      (congrArg Hk.map ((subdivInclNatTrans G S δ).naturality (homOfLE h))).trans (Hk.map_comp _ _)
  naturality_ψ h := by
    let Hk := dFlTcFunctor.{u} ⋙ tcOSCToWkRPC.{u} ⋙ pathHomologyFunctor 𝔽 (k + 1)
    exact (Hk.map_comp _ _).symm.trans <|
      (congrArg Hk.map ((subdivRoundNatTrans G S hDAG δ hδ).naturality (homOfLE h))).trans
        (Hk.map_comp _ _)
  φ_ψ t := by
    let Hk := dFlTcFunctor.{u} ⋙ tcOSCToWkRPC.{u} ⋙ pathHomologyFunctor 𝔽 (k + 1)
    exact (Hk.map_comp _ _).symm.trans
      (congrArg Hk.map (subdivIncl_comp_subdivRound_eq G S hDAG δ hδ t))
  ψ_φ t := by
    by_cases ht : 0 < t
    · let Hk := dFlTcFunctor.{u} ⋙ tcOSCToWkRPC.{u} ⋙ pathHomologyFunctor 𝔽 (k + 1)
      exact (Hk.map_comp _ _).symm.trans (sysDFl_homology_map_eq 𝔽
        (subdivRound_comp_subdivIncl_homotopic G S hDAG δ hδ (by linarith [δ.coe_nonneg])) (k + 1))
    · exact (isZero_persistentDFlHomology_succ_of_nonpos 𝔽 (G.subdivide S) k
        (not_lt.mp ht)).eq_of_src _ _

/-- Positive-degree (`k + 1`) persistent directed flag homology stability `≤ δ` over `ℝ` for a
subdivided weighted DAG. -/
theorem realInterleavingDist_subdiv_dag_homology_succ_le_of_bound (hDAG : G.IsDAG) {δ : ℝ≥0}
    (hδ : ∀ e : F, G.weight e.1.adj ≤ (δ : ℝ)) (k : ℕ) :
    realInterleavingDist (persistentDFlHomology 𝔽 G.shortestPathFiltration (k + 1))
        (persistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration (k + 1)) ≤ (δ : ℝ≥0∞) :=
  realInterleavingDist_le_of_interleaving (subdivDFlHomologySuccRealInterleaving 𝔽 G S hDAG δ hδ k)
/-- Positive-degree (`k + 1`) persistent directed flag homology stability
`≤ maxSubdivEdgeWeight G F` over `ℝ` for a subdivided weighted DAG. -/
theorem realInterleavingDist_subdiv_dag_homology_succ_le (hDAG : G.IsDAG) (k : ℕ) :
    realInterleavingDist (persistentDFlHomology 𝔽 G.shortestPathFiltration (k + 1))
        (persistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration (k + 1)) ≤
      maxSubdivEdgeWeight G F := by
  by_cases htop : maxSubdivEdgeWeight G F = ⊤
  · rw [htop]; exact le_top
  · lift maxSubdivEdgeWeight G F to ℝ≥0 using htop with δ hδeq
    exact realInterleavingDist_subdiv_dag_homology_succ_le_of_bound 𝔽 G S hDAG
      (weight_le_of_maxSubdivEdgeWeight_le hδeq.symm.le) k
/-- Positive-degree (`1 ≤ k`) persistent directed flag homology stability
`≤ maxSubdivEdgeWeight G F` over `ℝ` for a subdivided weighted DAG. -/
theorem realInterleavingDist_subdiv_dag_homology_le (hDAG : G.IsDAG) {k : ℕ} (hk : 1 ≤ k) :
    realInterleavingDist (persistentDFlHomology 𝔽 G.shortestPathFiltration k)
        (persistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration k) ≤
      maxSubdivEdgeWeight G F := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  exact realInterleavingDist_subdiv_dag_homology_succ_le 𝔽 G S hDAG m
end SubdivHomologyStability

/-! ### Concrete verification on `singleEdgeWDgr` -/

section SingleEdgeSanity
/-- The supremum subdivided edge weight of `singleEdgeWDgr` across all edges is `1`. -/
@[simp] theorem maxSubdivEdgeWeight_singleEdgeWDgr :
    maxSubdivEdgeWeight singleEdgeWDgr Set.univ = 1 := by
  have : Nonempty (Set.univ : Set (DirEdge singleEdgeWDgr.digraph)) :=
    ⟨⟨⟨(0, 1), ⟨rfl, rfl⟩⟩, trivial⟩⟩
  rw [maxSubdivEdgeWeight_def]; simp
/-- Over `ℝ≥0`, midpoint subdivision of `singleEdgeWDgr` has graded persistent directed flag
homology interleaving distance at most `1` (contrasting with `= ⊤` over `ℝ`). -/
theorem nnrealInterleavingDist_singleEdge_subdiv_graded_le_one (𝔽 : Type v) [Field 𝔽] :
    nnrealInterleavingDist
        (nnrealPersistentDFlGradedHomology 𝔽 singleEdgeWDgr.shortestPathFiltration)
        (nnrealPersistentDFlGradedHomology 𝔽
          (singleEdgeWDgr.subdivide singleEdgeMidpointSubdiv).shortestPathFiltration) ≤ 1 :=
  (nnrealInterleavingDist_subdiv_dag_graded_le 𝔽 singleEdgeWDgr singleEdgeMidpointSubdiv
    isDAG_singleEdgeWDgr).trans_eq maxSubdivEdgeWeight_singleEdgeWDgr
/-- Over `ℝ≥0`, midpoint subdivision of `singleEdgeWDgr` has degree-`k` persistent directed flag
homology interleaving distance at most `1` in every degree `k : ℕ` (including `k = 0`). -/
theorem nnrealInterleavingDist_singleEdge_subdiv_le_one (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    nnrealInterleavingDist
        (nnrealPersistentDFlHomology 𝔽 singleEdgeWDgr.shortestPathFiltration k)
        (nnrealPersistentDFlHomology 𝔽
          (singleEdgeWDgr.subdivide singleEdgeMidpointSubdiv).shortestPathFiltration k) ≤ 1 :=
  (nnrealInterleavingDist_subdiv_dag_homology_le 𝔽 singleEdgeWDgr singleEdgeMidpointSubdiv
    isDAG_singleEdgeWDgr k).trans_eq maxSubdivEdgeWeight_singleEdgeWDgr
/-- Over `ℝ`, midpoint subdivision of `singleEdgeWDgr` has degree-`k` persistent directed flag
homology interleaving distance at most `1` in every positive degree `1 ≤ k`. -/
theorem realInterleavingDist_singleEdge_subdiv_le_one (𝔽 : Type v) [Field 𝔽] {k : ℕ} (hk : 1 ≤ k) :
    realInterleavingDist (persistentDFlHomology 𝔽 singleEdgeWDgr.shortestPathFiltration k)
        (persistentDFlHomology 𝔽
          (singleEdgeWDgr.subdivide singleEdgeMidpointSubdiv).shortestPathFiltration k) ≤ 1 :=
  (realInterleavingDist_subdiv_dag_homology_le 𝔽 singleEdgeWDgr singleEdgeMidpointSubdiv
    isDAG_singleEdgeWDgr hk).trans_eq maxSubdivEdgeWeight_singleEdgeWDgr
end SingleEdgeSanity
end SubdivisionStability

end Papers.arxiv_2411_04572
