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

public import Papers.arxiv_2411_04572.DigraphExamples
public import Papers.arxiv_2411_04572.PersistenceInstabilities
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Grounded Persistent Directed Flag Homology and Stability

Formalizes Appendix B of Chaplin, Harrington, and Tillmann (`arXiv:2411.04572v1`) under standard
Lean axioms: grounded directed flag chain complexes and persistent homology functors on `ContPcWDgr`
and `ContWDag`, relative `Sys[dFl, A]` homotopies and chain-homotopy vanishing, stability over
`(ℝ≥0, ≤)`, non-vacuity, and source counterexamples for infinite codomains, bare contractions on
finite DAGs, and negative filtration parameters over `(ℝ, ≤)`.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory PaperLib.CategoryTheory PaperLib.CategoryTheory.Preorder Limits Relation
open scoped NNReal ENNReal

universe u v

/-! ### Grounded chain complex `\check{C}_{SP}(G)(t)` and persistent diagrams -/

section GroundedChainComplex
private lemma pair_eq {W : Type*} (p : ElementaryPath W 1) : p = .pair (p 0) (p 1) := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
private lemma isLoopless_sup {W : Type*} {D₁ D₂ : Digraph W} (h₁ : D₁.IsLoopless)
    (h₂ : D₂.IsLoopless) : (D₁ ⊔ D₂).IsLoopless := fun v h ↦ h.elim (h₁ v) (h₂ v)
private lemma IsWeakDigraphMap.sup {W₁ W₂ : Type*} {D₁ D₂ : Digraph W₁} {E₁ E₂ : Digraph W₂}
    {f : W₁ → W₂} (h₁ : IsWeakDigraphMap D₁ E₁ f) (h₂ : IsWeakDigraphMap D₂ E₂ f) :
    IsWeakDigraphMap (D₁ ⊔ D₂) (E₁ ⊔ E₂) f :=
  fun _ _ huv ↦ huv.elim (fun h ↦ (h₁ h).imp id Or.inl) (fun h ↦ (h₂ h).imp id Or.inr)
private lemma isPathCollapsing_const {W₁ W₂ : Type*} (G : Digraph W₁) (H : Digraph W₂) (c : W₂) :
    IsPathCollapsing G H (fun _ ↦ c) :=
  ⟨isWeakDigraphMap_const G H c, fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
private lemma isRegular_toPathComplex {V : Type u} (K : OrderedSimplicialComplex V) :
    K.toPathComplex.IsRegular := fun _ _ hp ↦ (K.isSimplicial hp).isRegular
private lemma IsTriangleCollapsingDigraphMap.isWeakPathMorphism_dFl {V₁ V₂ : Type u}
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsTriangleCollapsingDigraphMap D₁ D₂ f) :
    IsWeakPathMorphism (dFl D₁).toPathComplex (dFl D₂).toPathComplex f :=
  isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
    (isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl.mp hf)
private abbrev supDgr {W : Type*} (G : WeightedDigraph W) (t : ℝ) : Digraph W :=
  G.digraph ⊔ G.shortestPathDigraph t
private abbrev spDgr {W : Type*} (G : WeightedDigraph W) (t : ℝ) : Digraph W :=
  G.shortestPathDigraph t

/-- For any weighted digraph `G` and `t : ℝ`, `G.digraph ⊔ G.shortestPathDigraph t` is loopless. -/
theorem WeightedDigraph.isLoopless_digraph_sup_shortestPathDigraph {V : Type u}
    (G : WeightedDigraph V) (t : ℝ) : (G.digraph ⊔ G.shortestPathDigraph t).IsLoopless :=
  isLoopless_sup G.isLoopless (G.isLoopless_shortestPathDigraph t)
/-- Identity strong digraph map `G.shortestPathDigraph t → G.digraph ⊔ G.shortestPathDigraph t`. -/
theorem WeightedDigraph.isStrongDigraphMap_shortestPath_le_sup {V : Type u}
    (G : WeightedDigraph V) (t : ℝ) :
    IsStrongDigraphMap (G.shortestPathDigraph t) (G.digraph ⊔ G.shortestPathDigraph t) id :=
  fun _ _ (h : (G.shortestPathDigraph t).Adj _ _) ↦ Or.inr h

variable (𝔽 : Type v) [Field 𝔽] {V V₁ V₂ V₃ : Type u}

private lemma regPushforward_mem_dFl_omega_zero (D₁ : Digraph V₁) (D₂ : Digraph V₂) (f : V₁ → V₂)
    {c : ElementaryPath V₁ 0 →₀ 𝔽} (hc : c ∈ omegaSubmodule 𝔽 (dFl D₁).toPathComplex 0) :
    regPushforward 𝔽 f 0 c ∈ omegaSubmodule 𝔽 (dFl D₂).toPathComplex 0 := by
  refine (?_ : omegaSubmodule 𝔽 (dFl D₁).toPathComplex 0 ≤
    (omegaSubmodule 𝔽 (dFl D₂).toPathComplex 0).comap (regPushforward 𝔽 f 0)) hc
  rw [omegaSubmodule_toPathComplex_eq_supported, Finsupp.supported_eq_span_single,
    Submodule.span_le]; rintro _ ⟨p, _, rfl⟩
  have hsing : p.map f = .singleton (f (p 0)) := by ext i; rw [Fin.eq_zero i]; rfl
  change regPushforward 𝔽 f 0 (Finsupp.single p 1) ∈ omegaSubmodule 𝔽 (dFl D₂).toPathComplex 0
  rw [regPushforward_single_of_isRegular 𝔽 f (fun _ hi ↦ by omega), hsing,
    omegaSubmodule_toPathComplex]; exact single_mem_allowedSubmodule 𝔽 (singleton_mem_dFl D₂ _) 1

private lemma regPushforward_mem_dFl_omega_one {D₁ : Digraph V₁} {D₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsWeakDigraphMap D₁ D₂ f) {c : ElementaryPath V₁ 1 →₀ 𝔽}
    (hc : c ∈ omegaSubmodule 𝔽 (dFl D₁).toPathComplex 1) :
    regPushforward 𝔽 f 1 c ∈ omegaSubmodule 𝔽 (dFl D₂).toPathComplex 1 := by
  refine (?_ : omegaSubmodule 𝔽 (dFl D₁).toPathComplex 1 ≤
    (omegaSubmodule 𝔽 (dFl D₂).toPathComplex 1).comap (regPushforward 𝔽 f 1)) hc
  rw [omegaSubmodule_toPathComplex_eq_supported, Finsupp.supported_eq_span_single,
    Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
  have hadj := (pair_mem_dFl_iff.mp (pair_eq p ▸ show p ∈ (dFl D₁).simplices 1 from hp)).2
  change regPushforward 𝔽 f 1 (Finsupp.single p 1) ∈ omegaSubmodule 𝔽 (dFl D₂).toPathComplex 1
  by_cases heq : f (p 0) = f (p 1)
  · rw [regPushforward_single_of_isIrregular 𝔽 f ⟨0, by decide, heq⟩]; exact Submodule.zero_mem _
  · have hmem₂ : p.map f ∈ (dFl D₂).simplices 1 :=
      pair_eq (p.map f) ▸ pair_mem_dFl_iff.mpr ⟨heq, (hf hadj).resolve_left heq⟩
    rw [regPushforward_single_of_isRegular 𝔽 f (((dFl D₂).isSimplicial hmem₂).isRegular),
      omegaSubmodule_toPathComplex]; exact single_mem_allowedSubmodule 𝔽 hmem₂ 1

/-- Degree-`0` linear map `Ω_0(dFl D₁) →ₗ[𝔽] Ω_0(dFl D₂)` induced by any vertex map `f`. -/
noncomputable def dFlOmegaMapZero (D₁ : Digraph V₁) (D₂ : Digraph V₂) (f : V₁ → V₂) :
    omegaSubmodule 𝔽 (dFl D₁).toPathComplex 0 →ₗ[𝔽] omegaSubmodule 𝔽 (dFl D₂).toPathComplex 0 :=
  LinearMap.restrict (regPushforward 𝔽 f 0) fun _ ↦ regPushforward_mem_dFl_omega_zero 𝔽 D₁ D₂ f
/-- Degree-`1` linear map `Ω_1(dFl D₁) →ₗ[𝔽] Ω_1(dFl D₂)` induced by a weak digraph map `f`. -/
noncomputable def dFlOmegaMapOne {D₁ : Digraph V₁} {D₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsWeakDigraphMap D₁ D₂ f) :
    omegaSubmodule 𝔽 (dFl D₁).toPathComplex 1 →ₗ[𝔽] omegaSubmodule 𝔽 (dFl D₂).toPathComplex 1 :=
  LinearMap.restrict (regPushforward 𝔽 f 1) fun _ ↦ regPushforward_mem_dFl_omega_one 𝔽 hf
/-- Grounded directed flag chain submodule `\check{C}_k(G)(t) ⊆ Λ_k(V)` at threshold `t : ℝ`. -/
noncomputable def groundedDFlSubmodule (G : WeightedDigraph V) (t : ℝ) :
    ∀ k : ℕ, Submodule 𝔽 (ElementaryPath V k →₀ 𝔽)
  | 0 => omegaSubmodule 𝔽 (dFl (G.digraph ⊔ G.shortestPathDigraph t)).toPathComplex 0
  | 1 => omegaSubmodule 𝔽 (dFl (G.digraph ⊔ G.shortestPathDigraph t)).toPathComplex 1
  | k + 2 => omegaSubmodule 𝔽 (dFl (G.shortestPathDigraph t)).toPathComplex (k + 2)
@[simp] private lemma groundedDFlSubmodule_one (G : WeightedDigraph V) (t : ℝ) :
    groundedDFlSubmodule 𝔽 G t 1 = omegaSubmodule 𝔽 (dFl (supDgr G t)).toPathComplex 1 := by rfl
@[simp] private lemma groundedDFlSubmodule_add_two (G : WeightedDigraph V) (t : ℝ) (k : ℕ) :
    groundedDFlSubmodule 𝔽 G t (k + 2) =
      omegaSubmodule 𝔽 (dFl (spDgr G t)).toPathComplex (k + 2) := by rfl
/-- Underlying `𝔽`-vector space `\check{C}_k(G)(t)` of the grounded directed flag chain complex. -/
abbrev groundedDFlChainModule (G : WeightedDigraph V) (t : ℝ) (k : ℕ) : Type (max u v) :=
  groundedDFlSubmodule 𝔽 G t k
private lemma groundedDFlSubmodule_le_regPathSubmodule (G : WeightedDigraph V) (t : ℝ) :
    ∀ k : ℕ, groundedDFlSubmodule 𝔽 G t k ≤ regPathSubmodule 𝔽 V k
  | 0 | 1 | _ + 2 => (omegaSubmodule_le_allowedSubmodule 𝔽 _ _).trans
      (allowedSubmodule_le_regPathSubmodule 𝔽 (isRegular_toPathComplex _) _)
/-- Grounded boundary operator `\check{∂}_{k+1} : \check{C}_{k+1}(G)(t) →ₗ[𝔽] \check{C}_k(G)(t)`. -/
noncomputable def groundedDFlBoundary (G : WeightedDigraph V) (t : ℝ) :
    ∀ k : ℕ, groundedDFlChainModule 𝔽 G t (k + 1) →ₗ[𝔽] groundedDFlChainModule 𝔽 G t k
  | 0 => omegaBoundary 𝔽 (dFl (G.digraph ⊔ G.shortestPathDigraph t)).toPathComplex 0
  | 1 => (dFlOmegaMapOne 𝔽 (G.isStrongDigraphMap_shortestPath_le_sup t).isWeakDigraphMap).comp
      (omegaBoundary 𝔽 (dFl (G.shortestPathDigraph t)).toPathComplex 1)
  | k + 2 => omegaBoundary 𝔽 (dFl (G.shortestPathDigraph t)).toPathComplex (k + 2)
@[simp] private lemma coe_groundedDFlBoundary_apply (G : WeightedDigraph V) (t : ℝ) (k : ℕ)
    (c : groundedDFlChainModule 𝔽 G t (k + 1)) :
    (groundedDFlBoundary 𝔽 G t k c : ElementaryPath V k →₀ 𝔽) = regBoundary 𝔽 V k c.1 := by
  have _ := G.digraph
  match k with
  | 0 | _ + 2 => rfl
  | 1 => exact regPushforward_id_apply_of_mem 𝔽 (regBoundary_mem_regPathSubmodule 𝔽 c.1)
/-- The square of `groundedDFlBoundary` vanishes: `\check{∂}_{k+1} ∘ \check{∂}_{k+2} = 0`. -/
@[simp] theorem groundedDFlBoundary_comp_groundedDFlBoundary (G : WeightedDigraph V) (t : ℝ)
    (k : ℕ) : (groundedDFlBoundary 𝔽 G t k).comp (groundedDFlBoundary 𝔽 G t (k + 1)) = 0 :=
  LinearMap.ext fun c ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, coe_groundedDFlBoundary_apply 𝔽 G,
      coe_groundedDFlBoundary_apply 𝔽 G]
    exact LinearMap.congr_fun (regBoundary_comp_regBoundary 𝔽 V k) c.1
/-- Grounded directed flag chain complex `\check{C}_{SP}(G)(t)`. -/
@[expose] noncomputable def groundedDFlChainComplex (G : WeightedDigraph V) (t : ℝ) :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of 𝔽 (groundedDFlChainModule 𝔽 G t k))
    (fun k ↦ ModuleCat.ofHom (groundedDFlBoundary 𝔽 G t k))
    (fun k ↦ by rw [← ModuleCat.ofHom_comp, groundedDFlBoundary_comp_groundedDFlBoundary]; rfl)
private lemma groundedDFlChainComplex_d (G : WeightedDigraph V) (t : ℝ) (k : ℕ) :
    (groundedDFlChainComplex 𝔽 G t).d (k + 1) k =
      ModuleCat.ofHom (groundedDFlBoundary 𝔽 G t k) := by
  dsimp [groundedDFlChainComplex]; exact ChainComplex.of_d _ _ k
/-- Degree-`k` linear map `\check{C}_k(G)(t) →ₗ[𝔽] \check{C}_k(H)(t')` induced by `f`. -/
noncomputable def groundedDFlComponentMap {G : WeightedDigraph V₁} {H : WeightedDigraph V₂}
    {t t' : ℝ} {f : V₁ → V₂} (hsup : IsWeakDigraphMap (G.digraph ⊔ G.shortestPathDigraph t)
      (H.digraph ⊔ H.shortestPathDigraph t') f)
    (hsp : IsTriangleCollapsingDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t') f) :
    ∀ k : ℕ, groundedDFlChainModule 𝔽 G t k →ₗ[𝔽] groundedDFlChainModule 𝔽 H t' k
  | 0 => dFlOmegaMapZero 𝔽 _ _ f
  | 1 => dFlOmegaMapOne 𝔽 hsup
  | k + 2 => omegaComponentMap 𝔽 hsp.isWeakPathMorphism_dFl (k + 2)
@[simp] private lemma coe_groundedDFlComponentMap_apply {G : WeightedDigraph V₁}
    {H : WeightedDigraph V₂} {t t' : ℝ} {f : V₁ → V₂}
    (hsup : IsWeakDigraphMap (supDgr G t) (supDgr H t') f)
    (hsp : IsTriangleCollapsingDigraphMap (spDgr G t) (spDgr H t') f) (k : ℕ)
    (c : groundedDFlChainModule 𝔽 G t k) :
    (groundedDFlComponentMap 𝔽 hsup hsp k c : ElementaryPath V₂ k →₀ 𝔽) =
      regPushforward 𝔽 f k c.1 := by match k with | 0 | 1 | _ + 2 => rfl
/-- Induced chain map `\check{C}_{SP}(G)(t) ⟶ \check{C}_{SP}(H)(t')`. -/
noncomputable def groundedDFlChainMap {G : WeightedDigraph V₁} {H : WeightedDigraph V₂}
    {t t' : ℝ} {f : V₁ → V₂} (hsup : IsWeakDigraphMap (G.digraph ⊔ G.shortestPathDigraph t)
      (H.digraph ⊔ H.shortestPathDigraph t') f)
    (hsp : IsTriangleCollapsingDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t') f) :
    groundedDFlChainComplex 𝔽 G t ⟶ groundedDFlChainComplex 𝔽 H t' :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (groundedDFlComponentMap 𝔽 hsup hsp k)) fun k ↦ by
    dsimp [groundedDFlChainComplex]
    rw [ChainComplex.of_d, ChainComplex.of_d, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    refine congrArg ModuleCat.ofHom (LinearMap.ext fun c ↦ Subtype.ext ?_)
    simp only [LinearMap.comp_apply, coe_groundedDFlBoundary_apply,
      coe_groundedDFlComponentMap_apply]
    exact LinearMap.congr_fun (regBoundary_comp_regPushforward 𝔽 f k) c.1
private lemma groundedDFlChainMap_id (G : WeightedDigraph V) (t : ℝ)
    (hsup : IsWeakDigraphMap (supDgr G t) (supDgr G t) id)
    (hsp : IsTriangleCollapsingDigraphMap (spDgr G t) (spDgr G t) id) :
    groundedDFlChainMap 𝔽 hsup hsp = 𝟙 (groundedDFlChainComplex 𝔽 G t) := by
  ext k : 2; dsimp [groundedDFlChainComplex, groundedDFlChainMap]
  refine LinearMap.ext fun c ↦ Subtype.ext ?_; rw [coe_groundedDFlComponentMap_apply]
  exact regPushforward_id_apply_of_mem 𝔽 (groundedDFlSubmodule_le_regPathSubmodule 𝔽 G t k c.2)
private lemma groundedDFlChainMap_comp {G₁ : WeightedDigraph V₁} {G₂ : WeightedDigraph V₂}
    {G₃ : WeightedDigraph V₃} {t₁ t₂ t₃ : ℝ} {g : V₂ → V₃} {f : V₁ → V₂}
    (hgsup : IsWeakDigraphMap (supDgr G₂ t₂) (supDgr G₃ t₃) g)
    (hgsp : IsTriangleCollapsingDigraphMap (spDgr G₂ t₂) (spDgr G₃ t₃) g)
    (hfsup : IsWeakDigraphMap (supDgr G₁ t₁) (supDgr G₂ t₂) f)
    (hfsp : IsTriangleCollapsingDigraphMap (spDgr G₁ t₁) (spDgr G₂ t₂) f) :
    groundedDFlChainMap 𝔽 hfsup hfsp ≫ groundedDFlChainMap 𝔽 hgsup hgsp =
      groundedDFlChainMap 𝔽 (hgsup.comp hfsup) (hgsp.comp hfsp) := by
  ext k : 2; dsimp [groundedDFlChainComplex, groundedDFlChainMap]
  refine LinearMap.ext fun c ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, coe_groundedDFlComponentMap_apply]
  exact LinearMap.congr_fun (regPushforward_comp 𝔽 g f k) c.1
private lemma isWeakDigraphMap_sup_mono (G : WeightedDigraph V) {s t : ℝ} (hst : s ≤ t) :
    IsWeakDigraphMap (supDgr G s) (supDgr G t) id :=
  (isWeakDigraphMap_id G.digraph).sup
    (IsStrongDigraphMap.isWeakDigraphMap fun _ _ hadj ↦ G.monotone_shortestPathDigraph hst hadj)
private lemma isTriangleCollapsing_sp_mono (G : WeightedDigraph V) {s t : ℝ} (hst : s ≤ t) :
    IsTriangleCollapsingDigraphMap (spDgr G s) (spDgr G t) id :=
  IsStrongDigraphMap.isTriangleCollapsingDigraphMap
    (fun _ _ hadj ↦ G.monotone_shortestPathDigraph hst hadj) (G.isLoopless_shortestPathDigraph t)
/-- Persistent grounded directed flag chain complex `\check{C}_{SP}(G)` over `(ℝ, ≤)`. -/
noncomputable def groundedDFlChainDiagram (G : WeightedDigraph V) :
    Diagram ℝ (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) where
  obj t := groundedDFlChainComplex 𝔽 G t
  map h := groundedDFlChainMap 𝔽 (isWeakDigraphMap_sup_mono G h.le)
    (isTriangleCollapsing_sp_mono G h.le)
  map_id t := groundedDFlChainMap_id 𝔽 G t
    (isWeakDigraphMap_sup_mono G (le_refl t)) (isTriangleCollapsing_sp_mono G (le_refl t))
  map_comp f g := (groundedDFlChainMap_comp 𝔽
    (isWeakDigraphMap_sup_mono G g.le) (isTriangleCollapsing_sp_mono G g.le)
    (isWeakDigraphMap_sup_mono G f.le) (isTriangleCollapsing_sp_mono G f.le)).symm
/-- Persistent grounded directed flag chain complex `\check{C}_{SP}(G)` restricted to `(ℝ≥0, ≤)`. -/
noncomputable def nnrealGroundedDFlChainDiagram (G : WeightedDigraph V) :
    Diagram ℝ≥0 (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  nnrealToRealFunctor ⋙ groundedDFlChainDiagram 𝔽 G
/-- Grounded persistent directed flag homology `\check{H}_1^{dFl}(G)` over `(ℝ, ≤)`. -/
noncomputable def groundedPersistentDFlHomology (G : WeightedDigraph V) :
    Diagram ℝ (ModuleCat.{max u v} 𝔽) :=
  groundedDFlChainDiagram 𝔽 G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) 1
/-- Grounded persistent directed flag homology `\check{H}_1^{dFl}(G)` restricted to `(ℝ≥0, ≤)`. -/
noncomputable def nnrealGroundedPersistentDFlHomology (G : WeightedDigraph V) :
    Diagram ℝ≥0 (ModuleCat.{max u v} 𝔽) :=
  nnrealToRealFunctor ⋙ groundedPersistentDFlHomology 𝔽 G
end GroundedChainComplex

/-! ### Categories `ContPcWDgr` and `ContWDag`, counterexamples, and functors -/

section GroundedCategories
/-- If `f : G → H` is path-collapsing and induces a weak map `SP(G)_t → SP(H)_{t'}`, that induced
map is triangle-collapsing. -/
theorem IsPathCollapsing.isTriangleCollapsingDigraphMap_shortestPathDigraph_shift
    {V₁ V₂ : Type*} {G : WeightedDigraph V₁} {H : WeightedDigraph V₂} {f : V₁ → V₂}
    (hf : IsPathCollapsing G.digraph H.digraph f) {t t' : ℝ}
    (hwk : IsWeakDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t') f) :
    IsTriangleCollapsingDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t') f := by
  refine ⟨hwk, fun _ _ _ hp h02 ↦ ?_⟩
  obtain ⟨_, h02_ne, _, ⟨-, p01, -⟩, _, ⟨-, p12, -⟩⟩ := triple_mem_dFl_iff.mp hp
  exact hf.2 h02_ne (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨p01⟩)
    (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨p12⟩) h02

private noncomputable def infUnattainedPcWDgr : WeightedDigraph ℕ where
  digraph := { Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ 2 ≤ v) ∨ (2 ≤ u ∧ v = 1) }
  isLoopless _ _ := by omega
  weight {u v} _ := if u = 0 then (if v = 1 then 2 else 1 / 2) else 1 / 2 + 1 / ((u - 1 : ℕ) : ℝ)
  weight_pos {u _} h := by
    split_ifs with hu; · norm_num
    · norm_num
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _⟩; · exact (hu rfl).elim
      · exact (hu rfl).elim
      · have : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
@[simp] private lemma infUnattainedPcWDgr_weight {u v : ℕ}
    (h : infUnattainedPcWDgr.digraph.Adj u v) : infUnattainedPcWDgr.weight h =
      if u = 0 then (if v = 1 then 2 else 1 / 2) else 1 / 2 + 1 / ((u - 1 : ℕ) : ℝ) := by rfl
private lemma infUnattainedPcWDgr_isDAG : infUnattainedPcWDgr.IsDAG := by
  let rk : ℕ → ℕ := fun u ↦ if u = 0 then 0 else if u = 1 then 2 else 1
  have hstep {u v : ℕ} (h : infUnattainedPcWDgr.digraph.Adj u v) : rk u < rk v := by
    dsimp [infUnattainedPcWDgr, rk] at h ⊢; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · decide
    · simp [show v ≠ 0 by omega, show v ≠ 1 by omega]
    · simp [show u ≠ 0 by omega, show u ≠ 1 by omega]
  have htr {u v} (h : TransGen infUnattainedPcWDgr.digraph.Adj u v) : rk u < rk v := by
    induction h with | single ha => exact hstep ha | tail _ ha ih => exact ih.trans (hstep ha)
  exact fun v hv ↦ lt_irrefl (rk v) (htr hv)
private lemma singleEdgeWDgr_dist_one_zero : singleEdgeWDgr.shortestPathDist 1 0 = ⊤ := by
  have hno {u w : Fin 2} (p : WeightedWalk singleEdgeWDgr u w) (hw : w = 0) : u = 0 := by
    induction p with
    | nil => exact hw | cons h _ ih => exact (Fin.zero_ne_one (h.2.symm.trans (ih hw)).symm).elim
  exact eq_top_iff.mpr (le_iInf fun p ↦ absurd (hno p rfl) Fin.zero_ne_one.symm)

private lemma singleEdgeWDgr_walk_length_ge_one (p : WeightedWalk singleEdgeWDgr 0 1) :
    1 ≤ p.length := by
  cases p with
  | @cons _ _ _ h q =>
    obtain rfl : _ = 1 := h.2
    rw [WeightedWalk.length_cons, singleEdgeWDgr_weight]
    linarith [q.length_nonneg]

/-- Even between finite weighted DAGs, a vertex map `f : Fin 2 → ℕ` that is both a contraction and
path-collapsing need not induce a weak digraph map `SP(G)_1 → SP(H)_1` when `V(H)` is infinite. -/
theorem exists_isContraction_and_isPathCollapsing_not_isWeakDigraphMap_shortestPathDigraph :
    ∃ (G : WeightedDigraph (Fin 2)) (H : WeightedDigraph ℕ) (f : Fin 2 → ℕ),
      G.IsDAG ∧ H.IsDAG ∧ IsContraction G H f ∧ IsPathCollapsing G.digraph H.digraph f ∧
        ¬ IsWeakDigraphMap (G.shortestPathDigraph 1) (H.shortestPathDigraph 1) f := by
  have hwkGH : IsWeakDigraphMap singleEdgeWDgr.digraph infUnattainedPcWDgr.digraph Fin.val := by
    rintro u v ⟨rfl, rfl⟩; exact .inr (.inl ⟨rfl, rfl⟩)
  have hdistH : infUnattainedPcWDgr.shortestPathDist 0 1 ≤ 1 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
    have h0w : infUnattainedPcWDgr.digraph.Adj 0 (n + 2) := .inr (.inl ⟨rfl, by omega⟩)
    have hw1 : infUnattainedPcWDgr.digraph.Adj (n + 2) 1 := .inr (.inr ⟨by omega, rfl⟩)
    let p : WeightedWalk infUnattainedPcWDgr 0 1 := WeightedWalk.cons h0w (WeightedWalk.single hw1)
    have hp : p.length = 1 + 1 / ((n : ℝ) + 1) := by
      have hsub : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
      rw [WeightedWalk.length_cons, WeightedWalk.length_single, infUnattainedPcWDgr_weight,
        infUnattainedPcWDgr_weight, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_right_iff.mpr fun h : n + 2 = 1 ↦ by omega,
        ite_eq_right_iff.mpr fun h : n + 2 = 0 ↦ by omega, hsub]; ring
    exact (infUnattainedPcWDgr.shortestPathDist_le_of_walk p).trans
      ((ENNReal.ofReal_le_ofReal (show p.length ≤ 1 + (ε : ℝ) by linarith)).trans_eq (by
        rw [ENNReal.ofReal_add zero_le_one ε.coe_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_coe_nnreal]))
  have hcont : IsContraction singleEdgeWDgr infUnattainedPcWDgr Fin.val := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · simp
    · refine hdistH.trans (le_iInf fun p ↦ ?_)
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p.length :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (singleEdgeWDgr_walk_length_ge_one p)
      exact hle
    · rw [singleEdgeWDgr_dist_one_zero]; exact le_top
    · simp
  refine ⟨singleEdgeWDgr, infUnattainedPcWDgr, Fin.val, isDAG_singleEdgeWDgr,
    infUnattainedPcWDgr_isDAG, hcont, hwkGH.isPathCollapsing_of_injective Fin.val_injective,
    fun hwk ↦ ?_⟩
  have hadj01 : singleEdgeWDgr.digraph.Adj 0 1 := ⟨rfl, rfl⟩
  let q01 : WeightedWalk singleEdgeWDgr 0 1 := WeightedWalk.single hadj01
  have hsingle01 : q01.length ≤ 1 := by
    dsimp [q01]; rw [WeightedWalk.length_single, singleEdgeWDgr_weight]
  rcases hwk ⟨Fin.zero_ne_one, q01, hsingle01⟩ with heq | ⟨_, p, hp⟩
  · exact absurd heq (by decide)
  cases p with | @cons _ w _ h₁ q =>
    have h₁' := h₁; rcases h₁' with ⟨_, rfl⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · rw [WeightedWalk.length_cons, show infUnattainedPcWDgr.weight h₁ = 2 by simp] at hp
      linarith [q.length_nonneg]
    · cases q with
      | nil => omega
      | @cons _ _ _ h₂ r =>
        have : (0 : ℝ) < 1 / ((w - 1 : ℕ) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
        rw [WeightedWalk.length_cons, WeightedWalk.length_cons,
          show infUnattainedPcWDgr.weight h₁ = 1 / 2 by simp [show w ≠ 1 by omega],
          show infUnattainedPcWDgr.weight h₂ = 1 / 2 + 1 / ((w - 1 : ℕ) : ℝ) by
            simp [show w ≠ 0 by omega]] at hp; linarith [r.length_nonneg]
    · omega

/-- Bundled object of `ContPcWDgr`: a finite simple weighted digraph. -/
structure ContPcWDgr : Type (u + 1) where
  /-- Underlying vertex type. -/
  V : Type u
  /-- Underlying simple weighted digraph on `V`. -/
  wdgr : WeightedDigraph V
  /-- Finiteness of `V`, ensuring shortest-path infima are attained by walks. -/
  finite : Finite V
namespace ContPcWDgr
/-- Morphisms in `ContPcWDgr` are contracting path-collapsing vertex maps. -/
@[ext] structure Hom (X Y : ContPcWDgr.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Contraction property with respect to shortest-path quasimetrics. -/
  isContraction : IsContraction X.wdgr Y.wdgr toFun
  /-- Path-collapsing weak digraph map property on underlying digraphs. -/
  isPathCollapsing : IsPathCollapsing X.wdgr.digraph Y.wdgr.digraph toFun
/-- Coercion of a `ContPcWDgr` morphism to its underlying vertex map. -/
instance instCoeFunHom {X Y : ContPcWDgr.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) := ⟨Hom.toFun⟩
/-- Large category of finite simple weighted digraphs with contracting path-collapsing maps. -/
instance instLargeCategory : LargeCategory ContPcWDgr.{u} where
  Hom := Hom
  id X := ⟨id, isContraction_id X.wdgr, isPathCollapsing_id X.wdgr.digraph⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isContraction.comp f.isContraction,
    g.isPathCollapsing.comp f.isPathCollapsing⟩
private lemma Hom.isWeakDigraphMap_sp {X Y : ContPcWDgr.{u}} (f : X ⟶ Y) (t : ℝ) :
    IsWeakDigraphMap (spDgr X.wdgr t) (spDgr Y.wdgr t) f.toFun := by
  have := Y.finite; exact f.isContraction.isWeakDigraphMap_shortestPathDigraph t
private lemma Hom.isTriangleCollapsing_sp {X Y : ContPcWDgr.{u}} (f : X ⟶ Y) (t : ℝ) :
    IsTriangleCollapsingDigraphMap (spDgr X.wdgr t) (spDgr Y.wdgr t) f.toFun :=
  f.isPathCollapsing.isTriangleCollapsingDigraphMap_shortestPathDigraph (f.isWeakDigraphMap_sp t)
private lemma Hom.isWeakDigraphMap_sup {X Y : ContPcWDgr.{u}} (f : X ⟶ Y) (t : ℝ) :
    IsWeakDigraphMap (supDgr X.wdgr t) (supDgr Y.wdgr t) f.toFun :=
  f.isPathCollapsing.1.sup (f.isWeakDigraphMap_sp t)
end ContPcWDgr

/-- Even between finite weighted DAGs (`Fin 2 → Fin 3`), a bare contraction need not be a weak
digraph map on the underlying digraphs. -/
theorem exists_finite_dag_isContraction_not_isWeakDigraphMap :
    ∃ (G : WeightedDigraph (Fin 2)) (H : WeightedDigraph (Fin 3)) (f : Fin 2 → Fin 3),
      G.IsDAG ∧ H.IsDAG ∧ IsContraction G H f ∧ ¬ IsWeakDigraphMap G.digraph H.digraph f := by
  let H : WeightedDigraph (Fin 3) :=
    { digraph := { Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) }
      isLoopless := fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
      weight := fun _ ↦ 1 / 2, weight_pos := fun _ ↦ by norm_num }
  let f : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
  have htr {u v : Fin 3} (h : TransGen H.digraph.Adj u v) : u < v := by
    induction h with
    | single hadj => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih => refine ih.trans ?_; rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨singleEdgeWDgr, H, f, isDAG_singleEdgeWDgr, fun v hv ↦ lt_irrefl v (htr hv),
    fun i j ↦ ?_, fun hwk ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [f]
    · simp
    · let pH : WeightedWalk H 0 2 := WeightedWalk.cons (.inl ⟨rfl, rfl⟩)
        (WeightedWalk.single (.inr ⟨rfl, rfl⟩))
      refine (H.shortestPathDist_le_of_walk pH).trans
        ((ENNReal.ofReal_le_ofReal (show pH.length ≤ 1 by simp [pH, H]; norm_num)).trans
          (le_iInf fun pG ↦ ENNReal.ofReal_le_ofReal (singleEdgeWDgr_walk_length_ge_one pG)))
    · rw [singleEdgeWDgr_dist_one_zero]; exact le_top
    · simp
  · rcases hwk (show singleEdgeWDgr.digraph.Adj 0 1 from ⟨rfl, rfl⟩) with heq | hadj
    · exact absurd heq (by decide)
    · dsimp [f, H] at hadj; rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Bundled object of `ContWDag`: a finite simple weighted directed acyclic graph. -/
structure ContWDag : Type (u + 1) where
  /-- Underlying vertex type. -/
  V : Type u
  /-- Underlying simple weighted digraph on `V`. -/
  wdgr : WeightedDigraph V
  /-- Finiteness of `V`. -/
  finite : Finite V
  /-- Directed acyclicity of `wdgr`. -/
  isDAG : wdgr.IsDAG
namespace ContWDag
/-- Morphisms in `ContWDag` are contracting weak digraph maps. -/
@[ext] structure Hom (X Y : ContWDag.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Weak digraph map property on underlying digraphs. -/
  isWeakDigraphMap : IsWeakDigraphMap X.wdgr.digraph Y.wdgr.digraph toFun
  /-- Contraction property with respect to shortest-path quasimetrics. -/
  isContraction : IsContraction X.wdgr Y.wdgr toFun
/-- Coercion of a `ContWDag` morphism to its underlying vertex map. -/
instance instCoeFunHom {X Y : ContWDag.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) := ⟨Hom.toFun⟩
/-- Large category of finite weighted DAGs with contracting weak digraph maps. -/
instance instLargeCategory : LargeCategory ContWDag.{u} where
  Hom := Hom
  id X := ⟨id, isWeakDigraphMap_id X.wdgr.digraph, isContraction_id X.wdgr⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isWeakDigraphMap.comp f.isWeakDigraphMap,
    g.isContraction.comp f.isContraction⟩
end ContWDag

/-- Full subcategory inclusion functor `ContWDag ⥤ ContPcWDgr`. -/
def contWDagToContPcWDgr : ContWDag.{u} ⥤ ContPcWDgr.{u} where
  obj X := ⟨X.V, X.wdgr, X.finite⟩
  map {_ Y} f := ⟨f.toFun, f.isContraction,
    f.isWeakDigraphMap.isPathCollapsing_of_isAcyclic Y.isDAG⟩
/-- Faithfulness of `contWDagToContPcWDgr`. -/
instance instFaithfulContWDagToContPcWDgr : contWDagToContPcWDgr.{u}.Faithful :=
  ⟨fun h ↦ ContWDag.Hom.ext (congrArg ContPcWDgr.Hom.toFun h)⟩
/-- Fullness of `contWDagToContPcWDgr`. -/
instance instFullContWDagToContPcWDgr : contWDagToContPcWDgr.{u}.Full where
  map_surjective f := ⟨⟨f.toFun, f.isPathCollapsing.1, f.isContraction⟩, rfl⟩
/-- Persistent grounded directed flag chain complex functor over `(ℝ, ≤)`. -/
noncomputable def groundedDFlChainFunctor (𝔽 : Type v) [Field 𝔽] :
    ContPcWDgr.{u} ⥤ Diagram ℝ (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) where
  obj X := groundedDFlChainDiagram 𝔽 X.wdgr
  map {X Y} f :=
    { app := fun t ↦ groundedDFlChainMap 𝔽 (f.isWeakDigraphMap_sup t) (f.isTriangleCollapsing_sp t)
      naturality := fun {s t} h ↦ by
        refine (groundedDFlChainMap_comp 𝔽
          (f.isWeakDigraphMap_sup t) (f.isTriangleCollapsing_sp t)
          (isWeakDigraphMap_sup_mono X.wdgr h.le) (isTriangleCollapsing_sp_mono X.wdgr h.le)).trans
          (groundedDFlChainMap_comp 𝔽
            (isWeakDigraphMap_sup_mono Y.wdgr h.le) (isTriangleCollapsing_sp_mono Y.wdgr h.le)
            (f.isWeakDigraphMap_sup s) (f.isTriangleCollapsing_sp s)).symm }
  map_id X := NatTrans.ext (funext fun t ↦ groundedDFlChainMap_id 𝔽 X.wdgr t
    (ContPcWDgr.Hom.isWeakDigraphMap_sup (𝟙 X) t) (ContPcWDgr.Hom.isTriangleCollapsing_sp (𝟙 X) t))
  map_comp {X Y Z} f g := NatTrans.ext (funext fun t ↦ (groundedDFlChainMap_comp 𝔽
    (ContPcWDgr.Hom.isWeakDigraphMap_sup g t) (ContPcWDgr.Hom.isTriangleCollapsing_sp g t)
    (ContPcWDgr.Hom.isWeakDigraphMap_sup f t) (ContPcWDgr.Hom.isTriangleCollapsing_sp f t)).symm)
/-- Persistent grounded directed flag chain complex functor over `(ℝ≥0, ≤)`. -/
noncomputable def nnrealGroundedDFlChainFunctor (𝔽 : Type v) [Field 𝔽] :
    ContPcWDgr.{u} ⥤ Diagram ℝ≥0 (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  groundedDFlChainFunctor 𝔽 ⋙ (Functor.whiskeringLeft ℝ≥0 ℝ _).obj nnrealToRealFunctor
/-- Grounded persistent directed flag homology functor `\check{PH}_1^{dFl}` over `(ℝ, ≤)`. -/
noncomputable def groundedPersistentDFlHomologyFunctor (𝔽 : Type v) [Field 𝔽] :
    ContPcWDgr.{u} ⥤ Diagram ℝ (ModuleCat.{max u v} 𝔽) :=
  groundedDFlChainFunctor 𝔽 ⋙ (Functor.whiskeringRight ℝ _ _).obj
    (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) 1)
/-- Grounded persistent directed flag homology functor `\check{PH}_1^{dFl}` over `(ℝ≥0, ≤)`. -/
noncomputable def nnrealGroundedPersistentDFlHomologyFunctor (𝔽 : Type v) [Field 𝔽] :
    ContPcWDgr.{u} ⥤ Diagram ℝ≥0 (ModuleCat.{max u v} 𝔽) :=
  nnrealGroundedDFlChainFunctor 𝔽 ⋙ (Functor.whiskeringRight ℝ≥0 _ _).obj
    (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) 1)
end GroundedCategories

/-! ### Relative `Sys[dFl, A]` homotopies and chain-homotopy vanishing -/

section RelativeDFlHomotopy
/-- Family-parameterized relative one-step homotopy system on `TcDgr`. -/
def sysDFlRelFamily (A : ∀ X : TcDgr.{u}, Set X.V) : OneStepSystem TcDgr.{u} where
  homDigraph X _ := ⟨fun f g ↦ sysDFl.OneStep f g ∧ ∀ v ∈ A X, f.toFun v = g.toFun v⟩
/-- System of one-step `sysDFl`-homotopies relative to `A ⊆ V(G)`. -/
noncomputable def sysDFlRel (G : TcDgr.{u}) (A : Set G.V) : OneStepSystem TcDgr.{u} := by
  classical exact sysDFlRelFamily (fun X ↦ if h : X = G then h ▸ A else ∅)

variable {G H : TcDgr.{u}} {A : Set G.V} {f g : G ⟶ H}

/-- Characterization of directional one-step homotopies in `sysDFlRel G A`. -/
theorem sysDFlRel_oneStep_iff :
    (sysDFlRel G A).OneStep f g ↔ sysDFl.OneStep f g ∧ ∀ v ∈ A, f.toFun v = g.toFun v := by
  change (sysDFl.OneStep f g ∧
    ∀ v ∈ (by classical exact if h : G = G then h ▸ A else (∅ : Set G.V)),
      f.toFun v = g.toFun v) ↔ _; simp
/-- Characterization of symmetric one-step homotopies in `sysDFlRel G A`. -/
theorem sysDFlRel_oneStepHomotopic_iff : (sysDFlRel G A).OneStepHomotopic f g ↔
    sysDFl.OneStepHomotopic f g ∧ ∀ v ∈ A, f.toFun v = g.toFun v := by
  rw [OneStepSystem.oneStepHomotopic_iff, OneStepSystem.oneStepHomotopic_iff,
    sysDFlRel_oneStep_iff, sysDFlRel_oneStep_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨.inl h1, h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨.inr h1, fun v hv ↦ (h2 v hv).symm⟩),
    fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ .inl ⟨h, h2⟩) (fun h ↦ .inr ⟨h, fun v hv ↦ (h2 v hv).symm⟩)⟩
/-- Forgetting the relative constraint sends `sysDFlRel G A`-homotopies to `sysDFl`-homotopies. -/
theorem sysDFlRel_homotopic_to_sysDFl (h : (sysDFlRel G A).Homotopic f g) :
    sysDFl.Homotopic f g := by
  rw [OneStepSystem.homotopic_iff_eqvGen] at h ⊢; induction h with
  | rel _ _ hr => exact .rel _ _ (sysDFlRel_oneStep_iff.mp hr).1 | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
/-- Morphisms that are `sysDFlRel G A`-homotopic agree pointwise on `A`. -/
theorem sysDFlRel_homotopic_eq_on (h : (sysDFlRel G A).Homotopic f g) :
    ∀ v ∈ A, f.toFun v = g.toFun v := by
  rw [OneStepSystem.homotopic_iff_eqvGen] at h; induction h with
  | rel _ _ hr => exact (sysDFlRel_oneStep_iff.mp hr).2 | refl _ => exact fun _ _ ↦ rfl
  | symm _ _ _ ih => exact fun v hv ↦ (ih v hv).symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact fun v hv ↦ (ih₁ v hv).trans (ih₂ v hv)

private lemma exists_wkRPCOneStep_of_sysDFl_oneStep (h : sysDFl.OneStep f g) :
    ∃ Φ : wkRPCCylFunctor.cyl.obj ((dFlTcFunctor ⋙ tcOSCToWkRPC).obj G) ⟶
        (dFlTcFunctor ⋙ tcOSCToWkRPC).obj H,
      wkRPCCylFunctor.IsOneStepHomotopy ((dFlTcFunctor ⋙ tcOSCToWkRPC).map f)
        ((dFlTcFunctor ⋙ tcOSCToWkRPC).map g) Φ := by
  let F : G.V × Fin 2 → H.V := fun p ↦ match p.2 with | 0 => f.toFun p.1 | 1 => g.toFun p.1
  obtain ⟨hc1, hc2⟩ := isDFlOneStep_iff.mp (sysDFl_oneStep_iff.mp h)
  obtain ⟨Ψ, hΨF, _⟩ := (exists_isOneStepHomotopy_dFlTcFunctor_iff f g F).mpr
    ⟨hc1, hc2, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨Φ, -, hΦ⟩ := (exists_isOneStepHomotopy_tcOSCToWkRPC_iff
    (dFlTcFunctor.map f) (dFlTcFunctor.map g) F).mpr
    ⟨hΨF ▸ Ψ.isTriangleCollapsingSimplicialMorphism, fun _ ↦ rfl, fun _ ↦ rfl⟩; exact ⟨Φ, hΦ⟩
/-- Lifting a relative `sysDFlRel G A`-homotopy to an explicit `WkRPCZigZag` whose intermediate
maps all agree pointwise on `A`. -/
theorem exists_wkRPCZigZag_of_sysDFlRel_homotopic (hrel : (sysDFlRel G A).Homotopic f g) :
    ∃ Z : WkRPCZigZag ((dFlTcFunctor ⋙ tcOSCToWkRPC).map f) ((dFlTcFunctor ⋙ tcOSCToWkRPC).map g),
      ∀ i : Fin Z.steps, ∀ v ∈ A, (Z.seq i.castSucc).toFun v = (Z.seq i.succ).toFun v := by
  obtain ⟨m, seq, h0, hm, hstep⟩ := OneStepSystem.homotopic_iff_exists_zigZag.mp hrel
  let M := (dFlTcFunctor ⋙ tcOSCToWkRPC).map (X := G) (Y := H)
  choose dir homotopy isStep using fun i : Fin m ↦
    (sysDFlRel_oneStepHomotopic_iff.mp (hstep i)).1.elim
      (fun h ↦ let ⟨Φ, hΦ⟩ := exists_wkRPCOneStep_of_sysDFl_oneStep h
        (⟨true, Φ, hΦ⟩ : ∃ (b : Bool) (Φ : _), if b then
          wkRPCCylFunctor.IsOneStepHomotopy (M (seq i.castSucc)) (M (seq i.succ)) Φ else
          wkRPCCylFunctor.IsOneStepHomotopy (M (seq i.succ)) (M (seq i.castSucc)) Φ))
      (fun h ↦ let ⟨Φ, hΦ⟩ := exists_wkRPCOneStep_of_sysDFl_oneStep h; ⟨false, Φ, hΦ⟩)
  exact ⟨⟨m, fun j ↦ M (seq j), h0 ▸ rfl, hm ▸ rfl, dir, homotopy, isStep⟩,
    fun i v hv ↦ (sysDFlRel_oneStepHomotopic_iff.mp (hstep i)).2 v hv⟩
/-- Relative chain-homotopy vanishing: if `f, g : G ⟶ H` in `TcDgr` are `sysDFlRel G A`-homotopic,
the induced `WkRPCZigZag` chain homotopy vanishes on chains supported on `A` and `Ω_k(dFl(G_A))`. -/
theorem sysDFlRel_exists_chainHomotopy_vanishing (𝔽 : Type v) [Field 𝔽]
    (hrel : (sysDFlRel G A).Homotopic f g) :
    ∃ Z : WkRPCZigZag ((dFlTcFunctor ⋙ tcOSCToWkRPC).map f) ((dFlTcFunctor ⋙ tcOSCToWkRPC).map g),
      (∀ (k : ℕ) (c : omegaSubmodule 𝔽 (dFl G.digraph).toPathComplex k),
        (∀ p ∈ c.1.support, ∀ j, p j ∈ A) → Z.chainHomotopyOp 𝔽 k c = 0) ∧
      (∀ k : ℕ, (Z.chainHomotopyOp 𝔽 k).comp (omegaComponentMap 𝔽
        ((dFlTcFunctor ⋙ tcOSCToWkRPC).map (induceTcIncl G.isLoopless A)).isWeakPathMorphism
          k) = 0) ∧
      (∀ k : ℕ, ((omegaFunctor 𝔽).map ((dFlTcFunctor ⋙ tcOSCToWkRPC).map
        (induceTcIncl G.isLoopless A))).f k ≫ (Z.chainHomotopy 𝔽).hom k (k + 1) = 0) := by
  obtain ⟨Z, hZA⟩ := exists_wkRPCZigZag_of_sysDFlRel_homotopic hrel
  exact ⟨Z, fun k c hc ↦ Z.chainHomotopyOp_eq_zero_of_seq_eq_on 𝔽 hZA c hc,
    fun k ↦ Z.chainHomotopyOp_comp_omegaComponentMap_eq_zero 𝔽 _ (fun i (u : A) ↦ hZA i u.1 u.2) k,
    fun k ↦ Z.map_comp_chainHomotopy_hom_eq_zero 𝔽 _ (fun (u : A) ↦ u.2) hZA k⟩
end RelativeDFlHomotopy

/-! ### `δ`-shifting maps, grounded `dFl`-interleavings, and stability -/

section GroundedStability
/-- A vertex map `f : W₁ → W₂` is `δ`-shifting over `ℝ` if for every `t : ℝ` it induces weak
digraph maps `SP(G)_t → SP(H)_{t + δ}` and `G ⊔ SP(G)_t → H ⊔ SP(H)_{t + δ}`. -/
def IsDeltaShifting {W₁ W₂ : Type*} (G : WeightedDigraph W₁) (H : WeightedDigraph W₂) (δ : ℝ)
    (f : W₁ → W₂) : Prop :=
  ∀ t : ℝ, IsWeakDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph (t + δ)) f ∧
    IsWeakDigraphMap (G.digraph ⊔ G.shortestPathDigraph t)
      (H.digraph ⊔ H.shortestPathDigraph (t + δ)) f
/-- Nonnegative-threshold `δ`-shifting condition for `t : ℝ≥0`. -/
def IsNNRealDeltaShifting {W₁ W₂ : Type*} (G : WeightedDigraph W₁) (H : WeightedDigraph W₂)
    (δ : ℝ≥0) (f : W₁ → W₂) : Prop :=
  ∀ t : ℝ≥0, IsWeakDigraphMap (G.shortestPathDigraph (t : ℝ))
      (H.shortestPathDigraph ((t : ℝ) + (δ : ℝ))) f ∧
    IsWeakDigraphMap (G.digraph ⊔ G.shortestPathDigraph (t : ℝ))
      (H.digraph ⊔ H.shortestPathDigraph ((t : ℝ) + (δ : ℝ))) f
/-- Every `δ`-shifting vertex map over `ℝ` is `δ`-shifting over `ℝ≥0`. -/
theorem IsDeltaShifting.isNNRealDeltaShifting {W₁ W₂ : Type*} {G : WeightedDigraph W₁}
    {H : WeightedDigraph W₂} {δ : ℝ≥0} {f : W₁ → W₂} (hf : IsDeltaShifting G H (δ : ℝ) f) :
    IsNNRealDeltaShifting G H δ f := fun t ↦ hf (t : ℝ)
/-- Fixed vertex set `V_fix(g, f) = {v ∈ V(G) | (g ∘ f)(v) = v}`. -/
def fixedVertexSet {W₁ W₂ : Type*} (g : W₂ → W₁) (f : W₁ → W₂) : Set W₁ := {v | (g ∘ f) v = v}
/-- Moved vertex set `V_diff(g, f) = {v ∈ V(G) | (g ∘ f)(v) ≠ v}`. -/
def diffVertexSet {W₁ W₂ : Type*} (g : W₂ → W₁) (f : W₁ → W₂) : Set W₁ := {v | (g ∘ f) v ≠ v}
/-- Fixed directed edge set `E_fix(g, f) = {e ∈ E(G) | (g ∘ f)(e) = e}`. -/
def fixedEdgeSet {W₁ W₂ : Type*} (G : WeightedDigraph W₁) (g : W₂ → W₁) (f : W₁ → W₂) :
    Set (W₁ × W₁) := {e | G.digraph.Adj e.1 e.2 ∧ Prod.map (g ∘ f) (g ∘ f) e = e}
/-- Moved directed edge set `E_diff(g, f) = {e ∈ E(G) | (g ∘ f)(e) ≠ e}`. -/
def diffEdgeSet {W₁ W₂ : Type*} (G : WeightedDigraph W₁) (g : W₂ → W₁) (f : W₁ → W₂) :
    Set (W₁ × W₁) := {e | G.digraph.Adj e.1 e.2 ∧ Prod.map (g ∘ f) (g ∘ f) e ≠ e}
@[simp] private lemma mem_fixedVertexSet_iff {W₁ W₂ : Type*} {g : W₂ → W₁} {f : W₁ → W₂} {v : W₁} :
    v ∈ fixedVertexSet g f ↔ g (f v) = v := by rfl
@[simp] private lemma mem_diffEdgeSet_iff {W₁ W₂ : Type*} {G : WeightedDigraph W₁} {g : W₂ → W₁}
    {f : W₁ → W₂} {u v : W₁} :
    (u, v) ∈ diffEdgeSet G g f ↔ G.digraph.Adj u v ∧ ¬ (g (f u) = u ∧ g (f v) = v) := by
  change (G.digraph.Adj u v ∧ (g (f u), g (f v)) ≠ (u, v)) ↔ _; simp
/-- Difference subdigraph `G_diff(g, f) = (V(G), E_diff(g, f))`. -/
def WeightedDigraph.diffDigraph {W₁ W₂ : Type*} (G : WeightedDigraph W₁) (g : W₂ → W₁)
    (f : W₁ → W₂) : Digraph W₁ where Adj u v := (u, v) ∈ diffEdgeSet G g f
/-- Adjacency in `G.diffDigraph g f`. -/
@[simp, grind =] theorem WeightedDigraph.diffDigraph_adj_iff {W₁ W₂ : Type*}
    (G : WeightedDigraph W₁) (g : W₂ → W₁) (f : W₁ → W₂) (u v : W₁) :
    (G.diffDigraph g f).Adj u v ↔ G.digraph.Adj u v ∧ ¬ (g (f u) = u ∧ g (f v) = v) :=
  mem_diffEdgeSet_iff
/-- `G.diffDigraph g f` is loopless. -/
theorem WeightedDigraph.isLoopless_diffDigraph {W₁ W₂ : Type*} (G : WeightedDigraph W₁)
    (g : W₂ → W₁) (f : W₁ → W₂) : (G.diffDigraph g f).IsLoopless :=
  fun v hv ↦ G.isLoopless v (G.diffDigraph_adj_iff g f v v |>.mp hv).1
/-- Bundled `TcDgr` object for `G.diffDigraph g f`. -/
def WeightedDigraph.diffTcDgr {V₁ : Type u} {W₂ : Type*} (G : WeightedDigraph V₁) (g : W₂ → V₁)
    (f : V₁ → W₂) : TcDgr.{u} := ⟨V₁, G.diffDigraph g f, G.isLoopless_diffDigraph g f⟩
/-- Bundled `TcDgr` object for `G.shortestPathDigraph t`. -/
def WeightedDigraph.shortestPathTcDgr {V₁ : Type u} (G : WeightedDigraph V₁) (t : ℝ) : TcDgr.{u} :=
  ⟨V₁, G.shortestPathDigraph t, G.isLoopless_shortestPathDigraph t⟩
/-- Grounded `dFl`-codistortion `≤ δ` for `(g, f)`. -/
def HasGroundedDFlCodistortionLe {V₁ : Type u} {W₂ : Type*} (G : WeightedDigraph V₁)
    (g : W₂ → V₁) (f : V₁ → W₂) (δ : ℝ≥0) : Prop :=
  ∃ (hid : IsTriangleCollapsingDigraphMap (G.diffDigraph g f)
        (G.shortestPathDigraph (2 * (δ : ℝ))) id)
    (hgf : IsTriangleCollapsingDigraphMap (G.diffDigraph g f)
        (G.shortestPathDigraph (2 * (δ : ℝ))) (g ∘ f)),
    (sysDFlRel (G.diffTcDgr g f) (fixedVertexSet g f)).Homotopic
      (⟨id, hid⟩ : G.diffTcDgr g f ⟶ G.shortestPathTcDgr (2 * (δ : ℝ))) ⟨g ∘ f, hgf⟩
/-- `f : V(G) → V(H)` and `g : V(H) → V(G)` form a `δ`-grounded `dFl`-interleaving over `ℝ`. -/
def IsGroundedDFlInterleaving {V₁ V₂ : Type u} (G : WeightedDigraph V₁) (H : WeightedDigraph V₂)
    (δ : ℝ≥0) (f : V₁ → V₂) (g : V₂ → V₁) : Prop :=
  IsPathCollapsing G.digraph H.digraph f ∧ IsPathCollapsing H.digraph G.digraph g ∧
    IsDeltaShifting G H (δ : ℝ) f ∧ IsDeltaShifting H G (δ : ℝ) g ∧
    HasGroundedDFlCodistortionLe G g f δ ∧ HasGroundedDFlCodistortionLe H f g δ
/-- `f : V(G) → V(H)` and `g : V(H) → V(G)` form a `δ`-grounded `dFl`-interleaving over `ℝ≥0`. -/
def IsNNRealGroundedDFlInterleaving {V₁ V₂ : Type u} (G : WeightedDigraph V₁)
    (H : WeightedDigraph V₂) (δ : ℝ≥0) (f : V₁ → V₂) (g : V₂ → V₁) : Prop :=
  IsPathCollapsing G.digraph H.digraph f ∧ IsPathCollapsing H.digraph G.digraph g ∧
    IsNNRealDeltaShifting G H δ f ∧ IsNNRealDeltaShifting H G δ g ∧
    HasGroundedDFlCodistortionLe G g f δ ∧ HasGroundedDFlCodistortionLe H f g δ
/-- Every `δ`-grounded `dFl`-interleaving over `ℝ` restricts to one over `ℝ≥0`. -/
theorem IsGroundedDFlInterleaving.isNNRealGroundedDFlInterleaving {V₁ V₂ : Type u}
    {G : WeightedDigraph V₁} {H : WeightedDigraph V₂} {δ : ℝ≥0} {f : V₁ → V₂} {g : V₂ → V₁}
    (h : IsGroundedDFlInterleaving G H δ f g) : IsNNRealGroundedDFlInterleaving G H δ f g :=
  ⟨h.1, h.2.1, h.2.2.1.isNNRealDeltaShifting, h.2.2.2.1.isNNRealDeltaShifting,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

variable (𝔽 : Type v) [Field 𝔽] {V V₁ V₂ : Type u}

private lemma fst_mem_walk_vertices {G : WeightedDigraph V} {u v : V} (q : WeightedWalk G u v) :
    u ∈ q.vertices := by obtain ⟨tl, htl⟩ := q.vertices_eq_cons; simp [htl]

private lemma grounded_one_chain_decomp (G : WeightedDigraph V) (s : ℝ)
    (z : groundedDFlChainModule 𝔽 G s 1) :
    ∃ (zG : omegaSubmodule 𝔽 (dFl G.digraph).toPathComplex 1)
      (b₀ : groundedDFlChainModule 𝔽 G s 2), z.1 = zG.1 + regBoundary 𝔽 V 1 b₀.1 := by
  let bdMap := (regBoundary 𝔽 V 1).comp (groundedDFlSubmodule 𝔽 G s 2).subtype
  let M := omegaSubmodule 𝔽 (dFl G.digraph).toPathComplex 1 ⊔ LinearMap.range bdMap
  have hwalk {u w : V} (q : WeightedWalk G u w) : q.vertices.Nodup → q.length ≤ s → u ≠ w →
      Finsupp.single (ElementaryPath.pair u w) (1 : 𝔽) ∈ M := by
    induction q with
    | nil => intro _ _ hne; exact absurd rfl hne
    | @cons u m w hadj q' ih =>
      intro hnodup hqlen hne
      obtain ⟨hu, hq'_nodup⟩ := List.nodup_cons.mp (show (u :: q'.vertices).Nodup from hnodup)
      have hum : u ≠ m := fun h ↦ hu (h ▸ fst_mem_walk_vertices q')
      have hum_mem : Finsupp.single (ElementaryPath.pair u m) (1 : 𝔽) ∈ M :=
        Submodule.mem_sup_left (omegaSubmodule_toPathComplex 𝔽 (dFl G.digraph) 1 ▸
          single_mem_allowedSubmodule 𝔽 (pair_mem_dFl_iff.mpr ⟨hum, hadj⟩) 1)
      by_cases hmw : m = w; · subst hmw; exact hum_mem
      have hq'_le : q'.length ≤ s := by
        linarith [G.weight_nonneg hadj, show G.weight hadj + q'.length ≤ s from hqlen]
      have hlen_um : (WeightedWalk.single hadj).length ≤ s := by
        rw [WeightedWalk.length_single]
        linarith [q'.length_nonneg, show G.weight hadj + q'.length ≤ s from hqlen]
      have htri : ElementaryPath.triple u m w ∈ (dFl (spDgr G s)).simplices 2 :=
        triple_mem_dFl_iff.mpr ⟨hum, hne, hmw, ⟨hum, .single hadj, hlen_um⟩,
          ⟨hne, .cons hadj q', hqlen⟩, ⟨hmw, q', hq'_le⟩⟩
      let bTri : groundedDFlSubmodule 𝔽 G s 2 := oscOmegaBasis 𝔽 (dFl (spDgr G s)) 2 ⟨_, htri⟩
      have hbd_eq : bdMap bTri = Finsupp.single (.pair m w) 1 -
          Finsupp.single (.pair u w) 1 + Finsupp.single (.pair u m) 1 := by
        change (omegaBoundary 𝔽 (dFl (spDgr G s)).toPathComplex 1 bTri).1 = _
        rw [omegaBoundary_oscOmegaBasis_triple]
        simp only [AddSubgroupClass.coe_sub, Submodule.coe_add, coe_oscOmegaBasis_apply]
      rw [show Finsupp.single (ElementaryPath.pair u w) (1 : 𝔽) =
          Finsupp.single (.pair u m) 1 + Finsupp.single (.pair m w) 1 - bdMap bTri by
            rw [hbd_eq]; abel]
      exact M.sub_mem (M.add_mem hum_mem (ih hq'_nodup hq'_le hmw))
        (Submodule.mem_sup_right ⟨bTri, rfl⟩)
  have hle : groundedDFlSubmodule 𝔽 G s 1 ≤ M := by
    rw [groundedDFlSubmodule_one, omegaSubmodule_toPathComplex_eq_supported,
      Finsupp.supported_eq_span_single, Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hne, hadj⟩ := pair_mem_dFl_iff.mp
      (pair_eq p ▸ show p ∈ (dFl (supDgr G s)).simplices 1 from hp)
    rw [pair_eq p]; rcases hadj with hadjG | ⟨_, p₀, hp₀⟩
    · exact Submodule.mem_sup_left (omegaSubmodule_toPathComplex 𝔽 (dFl G.digraph) 1 ▸
        single_mem_allowedSubmodule 𝔽 (pair_mem_dFl_iff.mpr ⟨hne, hadjG⟩) 1)
    · obtain ⟨q, hnodup, hqlen⟩ := p₀.exists_nodup_le_length
      exact hwalk q hnodup (hqlen.trans hp₀) hne
  obtain ⟨x, hx, _, ⟨b₀, rfl⟩, hsum⟩ := Submodule.mem_sup.mp (hle z.2)
  exact ⟨⟨x, hx⟩, b₀, hsum.symm⟩

private lemma chainComplex_homologyMap_one_eq_of_cycles
    {C₁ C₂ : ChainComplex (ModuleCat.{max u v} 𝔽) ℕ} (α β : C₁ ⟶ C₂)
    (hcyc : ∀ z : C₁.X 1, (C₁.d 1 0).hom z = 0 →
      ∃ b : C₂.X 2, (C₂.d 2 1).hom b = (α.f 1).hom z - (β.f 1).hom z) :
    HomologicalComplex.homologyMap α 1 = HomologicalComplex.homologyMap β 1 := by
  rw [← cancel_epi (C₁.homologyπ 1)]; apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ ?_
  obtain ⟨b, hb⟩ := hcyc ((C₁.iCycles 1).hom c) (C₁.iCycles_d_apply 1 0 c)
  refine (C₁.moduleCat_homologyMap_homologyπ α 1 c).trans
    ((C₂.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d b ?_).trans
      (C₁.moduleCat_homologyMap_homologyπ β 1 c).symm)
  rw [C₁.moduleCat_iCycles_cyclesMap_apply, C₁.moduleCat_iCycles_cyclesMap_apply, hb.symm]

private noncomputable def shiftChainMap {G : WeightedDigraph V₁} {H : WeightedDigraph V₂}
    {δ : ℝ≥0} {f : V₁ → V₂} (hf_pc : IsPathCollapsing G.digraph H.digraph f)
    (hf_sh : IsNNRealDeltaShifting G H δ f) (t : ℝ≥0) :
    groundedDFlChainComplex 𝔽 G (t : ℝ) ⟶ groundedDFlChainComplex 𝔽 H ((t + δ : ℝ≥0) : ℝ) :=
  groundedDFlChainMap 𝔽 (by rw [NNReal.coe_add]; exact (hf_sh t).2)
    (hf_pc.isTriangleCollapsingDigraphMap_shortestPathDigraph_shift
      (by rw [NNReal.coe_add]; exact (hf_sh t).1))

private lemma grounded_interleaving_triangle_nnreal {G : WeightedDigraph V₁}
    {H : WeightedDigraph V₂} {δ : ℝ≥0} {f : V₁ → V₂} {g : V₂ → V₁}
    (hf_pc : IsPathCollapsing G.digraph H.digraph f)
    (hg_pc : IsPathCollapsing H.digraph G.digraph g)
    (hf_sh : IsNNRealDeltaShifting G H δ f) (hg_sh : IsNNRealDeltaShifting H G δ g)
    (hcodist : HasGroundedDFlCodistortionLe G g f δ) (t : ℝ≥0) :
    HomologicalComplex.homologyMap
        (shiftChainMap 𝔽 hf_pc hf_sh t ≫ shiftChainMap 𝔽 hg_pc hg_sh (t + δ)) 1 =
      HomologicalComplex.homologyMap ((groundedDFlChainDiagram 𝔽 G).map (homOfLE
        (by push_cast; linarith [δ.coe_nonneg] : (t : ℝ) ≤ ((t + δ + δ : ℝ≥0) : ℝ)))) 1 := by
  classical
  let t₂ : ℝ := ((t + δ + δ : ℝ≥0) : ℝ)
  have ht_le : (t : ℝ) ≤ t₂ := by dsimp [t₂]; linarith [δ.coe_nonneg]
  have h2δ_le : 2 * (δ : ℝ) ≤ t₂ := by dsimp [t₂]; linarith [t.coe_nonneg]
  refine chainComplex_homologyMap_one_eq_of_cycles 𝔽 _ _ fun z hz ↦ ?_
  let z' : groundedDFlChainModule 𝔽 G (t : ℝ) 1 := z
  have hd10 := congrArg ModuleCat.Hom.hom (groundedDFlChainComplex_d 𝔽 G (t : ℝ) 0)
  have hz0 : regBoundary 𝔽 V₁ 0 z'.1 = 0 :=
    (coe_groundedDFlBoundary_apply 𝔽 G (t : ℝ) 0 z').symm.trans (congrArg Subtype.val (hd10 ▸ hz))
  obtain ⟨zG, b₀, hz_decomp⟩ := grounded_one_chain_decomp 𝔽 G (t : ℝ) z'
  have hzG0 : regBoundary 𝔽 V₁ 0 zG.1 = 0 := by
    have hbb : regBoundary 𝔽 V₁ 0 (regBoundary 𝔽 V₁ 1 b₀.1) = 0 :=
      LinearMap.congr_fun (regBoundary_comp_regBoundary 𝔽 V₁ 0) b₀.1
    rw [hz_decomp, map_add, hbb, add_zero] at hz0; exact hz0
  let P : ElementaryPath V₁ 1 → Prop := fun p ↦ g (f (p 0)) = p 0 ∧ g (f (p 1)) = p 1
  let xFix := zG.1.filter P; let xDiff := zG.1.filter (fun p ↦ ¬ P p)
  have hx_sum : xFix + xDiff = zG.1 := Finsupp.filter_add_filter_not zG.1 P
  have hzG_supp : (zG.1.support : Set (ElementaryPath V₁ 1)) ⊆ (dFl G.digraph).simplices 1 :=
    (Finsupp.mem_supported 𝔽 zG.1).mp
      (omegaSubmodule_toPathComplex_eq_supported 𝔽 (dFl G.digraph) 1 ▸ zG.2)
  let S₀ := Finsupp.supported 𝔽 𝔽 {q : ElementaryPath V₁ 0 | ∀ j, q j ∈ fixedVertexSet g f}
  have hFix : xFix ∈ LinearMap.eqLocus (regPushforward 𝔽 (g ∘ f) 1) LinearMap.id ⊓
      S₀.comap (regBoundary 𝔽 V₁ 0) := by
    refine (?_ : Finsupp.supported 𝔽 𝔽 {p | p ∈ (dFl G.digraph).simplices 1 ∧ P p} ≤ _)
      ((Finsupp.mem_supported 𝔽 xFix).mpr fun p hp ↦
        let hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        ⟨hzG_supp (Finset.mem_coe.mpr hp'.1), hp'.2⟩)
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨p, ⟨hp_dfl, hp0, hp1⟩, rfl⟩; refine ⟨?_, ?_⟩
    · have hmap : p.map (g ∘ f) = p := by
        ext ⟨i, hi⟩; match i, hi with | 0, _ => exact hp0 | 1, _ => exact hp1
      change regPushforward 𝔽 (g ∘ f) 1 (Finsupp.single p 1) = Finsupp.single p 1
      rw [regPushforward_single_of_isRegular 𝔽 (g ∘ f)
        (hmap.symm ▸ ((dFl G.digraph).isSimplicial hp_dfl).isRegular), hmap]
    · change regBoundary 𝔽 V₁ 0 (Finsupp.single p 1) ∈ S₀
      rw [regBoundary_single_of_mem_simplices 𝔽 (dFl G.digraph) hp_dfl]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((Finsupp.mem_supported 𝔽 _).mpr
        fun q hq j ↦ ?_)
      obtain rfl : q = p.deleteVertex i := by
        by_contra hne; exact Finsupp.mem_support_iff.mp hq (Finsupp.single_eq_of_ne hne)
      fin_cases i <;> fin_cases j <;> simp [hp0, hp1]
  have hbdDiff_mem : regBoundary 𝔽 V₁ 0 xDiff ∈ S₀ := by
    rw [eq_neg_of_add_eq_zero_right (show regBoundary 𝔽 V₁ 0 xFix + regBoundary 𝔽 V₁ 0 xDiff = 0
      by rw [← map_add, hx_sum, hzG0])]; exact S₀.neg_mem hFix.2
  have hxDiff_mem : xDiff ∈ omegaSubmodule 𝔽 (dFl (G.diffDigraph g f)).toPathComplex 1 := by
    rw [omegaSubmodule_toPathComplex_eq_supported, Finsupp.mem_supported]; intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hne, hadj⟩ := pair_mem_dFl_iff.mp (pair_eq p ▸ hzG_supp (Finset.mem_coe.mpr hp'.1))
    exact pair_eq p ▸ pair_mem_dFl_iff.mpr ⟨hne, G.diffDigraph_adj_iff g f _ _ |>.mpr ⟨hadj, hp'.2⟩⟩
  let zDiff : omegaSubmodule 𝔽 (dFl (G.diffDigraph g f)).toPathComplex 1 := ⟨xDiff, hxDiff_mem⟩
  obtain ⟨_, _, hrel⟩ := hcodist; obtain ⟨Z, hZA⟩ := exists_wkRPCZigZag_of_sysDFlRel_homotopic hrel
  have hL0 : Z.chainHomotopyOp 𝔽 0
      (omegaBoundary 𝔽 (dFl (G.diffDigraph g f)).toPathComplex 0 zDiff) = 0 :=
    Z.chainHomotopyOp_eq_zero_of_seq_eq_on 𝔽 hZA _ ((Finsupp.mem_supported 𝔽 _).mp hbdDiff_mem)
  have hL1_eq : regBoundary 𝔽 V₁ 1 (Z.chainHomotopyOp 𝔽 1 zDiff).1 =
      regPushforward 𝔽 (g ∘ f) 1 xDiff - xDiff := by
    have h := Z.omegaBoundary_chainHomotopyOp_succ 𝔽 0 zDiff
    have h0 : Z.chainHomotopyOp 𝔽 0
        (omegaBoundary 𝔽 ((dFlTcFunctor ⋙ tcOSCToWkRPC).obj (G.diffTcDgr g f)).complex 0 zDiff) =
        0 := hL0
    rw [h0, add_zero] at h; refine (congrArg Subtype.val h).trans ?_
    change regPushforward 𝔽 (g ∘ f) 1 xDiff - regPushforward 𝔽 id 1 xDiff = _
    rw [regPushforward_id_apply_of_mem 𝔽 (allowedSubmodule_le_regPathSubmodule 𝔽
      (isRegular_toPathComplex _) 1 (omegaSubmodule_le_allowedSubmodule 𝔽 _ 1 hxDiff_mem))]
  have hmono_sub {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
      omegaSubmodule 𝔽 (dFl (spDgr G s₁)).toPathComplex 2 ≤
        omegaSubmodule 𝔽 (dFl (spDgr G s₂)).toPathComplex 2 := by
    rw [omegaSubmodule_toPathComplex_eq_supported, omegaSubmodule_toPathComplex_eq_supported]
    exact Finsupp.supported_mono fun p hp ↦
      ⟨hp.1, fun _ _ hij ↦ G.monotone_shortestPathDigraph hs (hp.2 hij)⟩
  have hf1 : IsWeakDigraphMap (spDgr G (t : ℝ)) (spDgr H ((t + δ : ℝ≥0) : ℝ)) f :=
    NNReal.coe_add t δ ▸ (hf_sh t).1
  have ht2 : t₂ = ((t + δ : ℝ≥0) : ℝ) + (δ : ℝ) := by
    simp only [t₂, NNReal.coe_add, add_assoc]
  have hg1 : IsWeakDigraphMap (spDgr H ((t + δ : ℝ≥0) : ℝ)) (spDgr G t₂) g := by
    rw [ht2]; exact (hg_sh (t + δ)).1
  have hf2 : IsWeakDigraphMap (supDgr G (t : ℝ)) (supDgr H ((t + δ : ℝ≥0) : ℝ)) f :=
    NNReal.coe_add t δ ▸ (hf_sh t).2
  have hg2 : IsWeakDigraphMap (supDgr H ((t + δ : ℝ≥0) : ℝ)) (supDgr G t₂) g := by
    rw [ht2]; exact (hg_sh (t + δ)).2
  let hgf_sup := hg2.comp hf2
  let hgf_sp := (hg_pc.isTriangleCollapsingDigraphMap_shortestPathDigraph_shift hg1).comp
    (hf_pc.isTriangleCollapsingDigraphMap_shortestPathDigraph_shift hf1)
  let wDiff : omegaSubmodule 𝔽 (dFl (spDgr G (2 * (δ : ℝ)))).toPathComplex 2 :=
    Z.chainHomotopyOp 𝔽 1 zDiff
  let bTot : groundedDFlChainModule 𝔽 G t₂ 2 := ⟨wDiff.1 + regPushforward 𝔽 (g ∘ f) 2 b₀.1 - b₀.1,
    Submodule.sub_mem _ (Submodule.add_mem _ (hmono_sub h2δ_le wDiff.2)
      (omegaComponentMap 𝔽 hgf_sp.isWeakPathMorphism_dFl 2 b₀).2) (hmono_sub ht_le b₀.2)⟩
  refine ⟨bTot, Subtype.ext ?_⟩
  have hd : ((groundedDFlChainComplex 𝔽 G t₂).d 2 1).hom bTot =
      groundedDFlBoundary 𝔽 G t₂ 1 bTot := by rw [groundedDFlChainComplex_d]; rfl
  change (((groundedDFlChainComplex 𝔽 G t₂).d 2 1).hom bTot).1 =
    (((shiftChainMap 𝔽 hf_pc hf_sh t ≫ shiftChainMap 𝔽 hg_pc hg_sh (t + δ)).f 1).hom z).1 -
      ((((groundedDFlChainDiagram 𝔽 G).map (homOfLE ht_le)).f 1).hom z).1
  have hcomp_val :
      (((shiftChainMap 𝔽 hf_pc hf_sh t ≫ shiftChainMap 𝔽 hg_pc hg_sh (t + δ)).f 1).hom z).1 =
        regPushforward 𝔽 (g ∘ f) 1 z'.1 :=
    (congrArg (fun φ : groundedDFlChainComplex 𝔽 G (t : ℝ) ⟶ groundedDFlChainComplex 𝔽 G t₂ ↦
        (((φ.f 1).hom z') : groundedDFlChainModule 𝔽 G t₂ 1).1)
      (groundedDFlChainMap_comp 𝔽 _ _ _ _)).trans
      (coe_groundedDFlComponentMap_apply 𝔽 hgf_sup hgf_sp 1 z')
  have hmap_val : ((((groundedDFlChainDiagram 𝔽 G).map (homOfLE ht_le)).f 1).hom z).1 = z'.1 :=
    (coe_groundedDFlComponentMap_apply 𝔽 (isWeakDigraphMap_sup_mono G ht_le)
      (isTriangleCollapsing_sp_mono G ht_le) 1 z').trans (regPushforward_id_apply_of_mem 𝔽
        (groundedDFlSubmodule_le_regPathSubmodule 𝔽 G (t : ℝ) 1 z'.2))
  have hxFix_push : regPushforward 𝔽 (g ∘ f) 1 xFix = xFix := hFix.1
  have hcomm := LinearMap.congr_fun (regBoundary_comp_regPushforward 𝔽 (g ∘ f) 1) b₀.1
  simp only [LinearMap.comp_apply] at hcomm
  rw [hd, coe_groundedDFlBoundary_apply, hcomp_val, hmap_val, hz_decomp, ← hx_sum,
    map_sub, map_add, hL1_eq, hcomm, map_add, map_add, hxFix_push]; abel

/-- Explicit `δ`-interleaving of `nnrealGroundedPersistentDFlHomology` induced by an `ℝ≥0`
`δ`-grounded `dFl`-interleaving. -/
noncomputable def nnrealGroundedInterleavingOfDFl {G : WeightedDigraph V₁} {H : WeightedDigraph V₂}
    {δ : ℝ≥0} {f : V₁ → V₂} {g : V₂ → V₁} (hI : IsNNRealGroundedDFlInterleaving G H δ f g) :
    Interleaving (nnrealGroundedPersistentDFlHomology 𝔽 G)
      (nnrealGroundedPersistentDFlHomology 𝔽 H) (monotone_shift_nonneg monotone_nnrealIdRay δ) :=
  let ⟨hf_pc, hg_pc, hf_sh, hg_sh, hcodG, hcodH⟩ := hI
  { φ := fun t ↦ HomologicalComplex.homologyMap (shiftChainMap 𝔽 hf_pc hf_sh t) 1
    ψ := fun t ↦ HomologicalComplex.homologyMap (shiftChainMap 𝔽 hg_pc hg_sh t) 1
    naturality_φ := fun _ ↦ (HomologicalComplex.homologyMap_comp _ _ 1).symm.trans <|
      (congrArg (HomologicalComplex.homologyMap · 1) (by
        change groundedDFlChainMap 𝔽 _ _ ≫ groundedDFlChainMap 𝔽 _ _ =
          groundedDFlChainMap 𝔽 _ _ ≫ groundedDFlChainMap 𝔽 _ _
        refine (groundedDFlChainMap_comp 𝔽 _ _ _ _).trans ?_; symm
        exact groundedDFlChainMap_comp 𝔽 _ _ _ _)).trans (HomologicalComplex.homologyMap_comp _ _ 1)
    naturality_ψ := fun _ ↦ (HomologicalComplex.homologyMap_comp _ _ 1).symm.trans <|
      (congrArg (HomologicalComplex.homologyMap · 1) (by
        change groundedDFlChainMap 𝔽 _ _ ≫ groundedDFlChainMap 𝔽 _ _ =
          groundedDFlChainMap 𝔽 _ _ ≫ groundedDFlChainMap 𝔽 _ _
        refine (groundedDFlChainMap_comp 𝔽 _ _ _ _).trans ?_; symm
        exact groundedDFlChainMap_comp 𝔽 _ _ _ _)).trans (HomologicalComplex.homologyMap_comp _ _ 1)
    φ_ψ := fun t ↦ (HomologicalComplex.homologyMap_comp _ _ 1).symm.trans
      (grounded_interleaving_triangle_nnreal 𝔽 hf_pc hg_pc hf_sh hg_sh hcodG t)
    ψ_φ := fun t ↦ (HomologicalComplex.homologyMap_comp _ _ 1).symm.trans
      (grounded_interleaving_triangle_nnreal 𝔽 hg_pc hf_pc hg_sh hf_sh hcodH t) }
/-- Stability of grounded persistent directed flag homology over `(ℝ≥0, ≤)` under any
`IsNNRealGroundedDFlInterleaving`. -/
theorem nnrealInterleavingDist_le_of_isNNRealGroundedDFlInterleaving {G : WeightedDigraph V₁}
    {H : WeightedDigraph V₂} {δ : ℝ≥0} {f : V₁ → V₂} {g : V₂ → V₁}
    (hI : IsNNRealGroundedDFlInterleaving G H δ f g) :
    nnrealInterleavingDist (nnrealGroundedPersistentDFlHomology 𝔽 G)
      (nnrealGroundedPersistentDFlHomology 𝔽 H) ≤ (δ : ℝ≥0∞) :=
  nnrealInterleavingDist_le_of_interleaving (nnrealGroundedInterleavingOfDFl 𝔽 hI)
/-- Stability of grounded persistent directed flag homology over `(ℝ≥0, ≤)`: if there is a
`δ`-grounded `dFl`-interleaving between `G` and `H`, then
`d_I(\check{PH}_1^{dFl}(G), \check{PH}_1^{dFl}(H)) ≤ δ`. -/
theorem nnrealInterleavingDist_le_of_isGroundedDFlInterleaving {G : WeightedDigraph V₁}
    {H : WeightedDigraph V₂} {δ : ℝ≥0} {f : V₁ → V₂} {g : V₂ → V₁}
    (hI : IsGroundedDFlInterleaving G H δ f g) :
    nnrealInterleavingDist (nnrealGroundedPersistentDFlHomology 𝔽 G)
      (nnrealGroundedPersistentDFlHomology 𝔽 H) ≤ (δ : ℝ≥0∞) :=
  nnrealInterleavingDist_le_of_isNNRealGroundedDFlInterleaving 𝔽 hI.isNNRealGroundedDFlInterleaving
end GroundedStability

/-! ### Explicit homology bridge, non-vacuity, and negative-threshold counterexample over `ℝ` -/

section GroundedExamples
/-- Linear equivalence identifying `\check{H}_1^{dFl}(G)(t)` with
`ker \check{∂}_1 ⧸ im \check{∂}_2`. -/
noncomputable def groundedDFlHomologyOneEquiv (𝔽 : Type v) [Field 𝔽] {V : Type u}
    (G : WeightedDigraph V) (t : ℝ) :
    ((groundedDFlChainComplex 𝔽 G t).homology 1 : Type (max u v)) ≃ₗ[𝔽]
      (LinearMap.ker (groundedDFlBoundary 𝔽 G t 0) ⧸
        (LinearMap.range (groundedDFlBoundary 𝔽 G t 1)).comap
          (LinearMap.ker (groundedDFlBoundary 𝔽 G t 0)).subtype) := by
  let C := groundedDFlChainComplex 𝔽 G t
  have hg : (C.sc' 2 1 0).g = ModuleCat.ofHom (groundedDFlBoundary 𝔽 G t 0) :=
    groundedDFlChainComplex_d 𝔽 G t 0
  have hf (y : groundedDFlChainModule 𝔽 G t 2) :
      ((C.sc' 2 1 0).f).hom y = groundedDFlBoundary 𝔽 G t 1 y := by
    change ((C.d 2 1).hom) y = _; rw [groundedDFlChainComplex_d]; rfl
  refine (ShortComplex.homologyMapIso (C.isoSc' 2 1 0
      ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)) ≪≫
    (C.sc' 2 1 0).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by rw [hg]; rfl)) ?_)
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨_, _⟩, ⟨y, hy⟩, hax⟩ ↦
      ⟨y, ((hf y).symm.trans (congrArg Subtype.val hy)).trans (congrArg Subtype.val hax)⟩,
    fun ⟨y, hy⟩ ↦ ⟨⟨x, by rw [hg]; exact hx⟩, ⟨y, Subtype.ext ((hf y).trans hy)⟩, rfl⟩⟩

private lemma finite_groundedPersistentDFlHomology_obj (𝔽 : Type v) [Field 𝔽] {V : Type u}
    [Finite V] (G : WeightedDigraph V) (t : ℝ) :
    Module.Finite 𝔽 ((groundedPersistentDFlHomology 𝔽 G).obj t) := by
  cases nonempty_fintype V
  have : Module.Finite 𝔽 (groundedDFlSubmodule 𝔽 G t 1) := Submodule.finiteDimensional_of_le le_top
  have : Module.Finite 𝔽 (LinearMap.ker (groundedDFlBoundary 𝔽 G t 0)) :=
    Submodule.finiteDimensional_of_le le_top
  exact Module.Finite.equiv (groundedDFlHomologyOneEquiv 𝔽 G t).symm

/-- Transitive directed `3`-clique weighted digraph on `Fin 3` with unit edge weights. -/
def groundedTriangleWDgr : WeightedDigraph (Fin 3) where
  digraph := { Adj u v := u < v }
  isLoopless u h := lt_irrefl u h
  weight _ := 1
  weight_pos _ := zero_lt_one
/-- One-vertex edgeless weighted digraph on `Fin 1`. -/
def groundedPointWDgr : WeightedDigraph (Fin 1) where
  digraph := ⊥
  isLoopless _ h := h
  weight h := False.elim h
  weight_pos h := False.elim h

/-- `groundedTriangleWDgr` and `groundedPointWDgr` admit a `1`-grounded `dFl`-interleaving via
`f = const 0` and `g = const 2`. -/
theorem isGroundedDFlInterleaving_groundedTriangle_point :
    IsGroundedDFlInterleaving groundedTriangleWDgr groundedPointWDgr 1 (fun _ ↦ 0) (fun _ ↦ 2) := by
  refine ⟨isPathCollapsing_const _ _ _, isPathCollapsing_const _ _ _,
    fun _ ↦ ⟨isWeakDigraphMap_const _ _ _, isWeakDigraphMap_const _ _ _⟩,
    fun _ ↦ ⟨isWeakDigraphMap_const _ _ _, isWeakDigraphMap_const _ _ _⟩, ?_, ?_⟩
  · have hid_st : IsStrongDigraphMap
        (groundedTriangleWDgr.diffDigraph (fun _ : Fin 1 ↦ (2 : Fin 3)) (fun _ : Fin 3 ↦ 0))
        (spDgr groundedTriangleWDgr (2 * ((1 : ℝ≥0) : ℝ))) id := fun u v huv ↦
      let hlt : u < v := (groundedTriangleWDgr.diffDigraph_adj_iff _ _ u v |>.mp huv).1
      ⟨ne_of_lt hlt, WeightedWalk.single hlt, by simp [groundedTriangleWDgr]⟩
    have hid := hid_st.isTriangleCollapsingDigraphMap
      (groundedTriangleWDgr.isLoopless_shortestPathDigraph _)
    refine ⟨hid, isTriangleCollapsingDigraphMap_const _ _ 2, OneStepSystem.OneStep.homotopic ?_⟩
    rw [sysDFlRel_oneStep_iff]
    refine ⟨sysDFl_oneStep_iff.mpr (isDFlOneStep_iff.mpr ⟨fun x _ _ ↦ ?_, fun x y hxy hx2 ↦ ?_⟩),
      fun v hv ↦ hv.symm⟩
    · change Fin 3 at x; by_cases hx2 : x = 2; · exact .inl hx2
      have hlt : x < (2 : Fin 3) := by fin_cases x <;> first | decide | exact (hx2 rfl).elim
      exact .inr ⟨hx2, WeightedWalk.single hlt, by simp [groundedTriangleWDgr]⟩
    · change Fin 3 at x y; change x = 2 at hx2; subst hx2
      have hlt : (2 : Fin 3) < y := (groundedTriangleWDgr.diffDigraph_adj_iff _ _ 2 y |>.mp hxy).1
      fin_cases y <;> exact absurd hlt (by decide)
  · have hid : IsTriangleCollapsingDigraphMap
        (groundedPointWDgr.diffDigraph (fun _ : Fin 3 ↦ 0) (fun _ : Fin 1 ↦ 2))
        (spDgr groundedPointWDgr (2 * ((1 : ℝ≥0) : ℝ))) id :=
      IsStrongDigraphMap.isTriangleCollapsingDigraphMap
        (fun _ _ h ↦ False.elim (groundedPointWDgr.diffDigraph_adj_iff _ _ _ _ |>.mp h).1)
        (groundedPointWDgr.isLoopless_shortestPathDigraph _)
    have hfg : IsTriangleCollapsingDigraphMap
        (groundedPointWDgr.diffDigraph (fun _ : Fin 3 ↦ 0) (fun _ : Fin 1 ↦ 2))
        (spDgr groundedPointWDgr (2 * ((1 : ℝ≥0) : ℝ)))
        ((fun _ : Fin 3 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ (2 : Fin 3))) :=
      isTriangleCollapsingDigraphMap_const _ _ 0
    refine ⟨hid, hfg, ?_⟩
    have hm : (⟨(fun _ : Fin 3 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ (2 : Fin 3)), hfg⟩ :
        groundedPointWDgr.diffTcDgr _ _ ⟶ groundedPointWDgr.shortestPathTcDgr _) = ⟨id, hid⟩ :=
      TcDgr.Hom.ext (funext fun _ ↦ @Subsingleton.elim (Fin 1) inferInstance _ _)
    rw [hm]

private lemma nontrivial_groundedTriangle_homology_of_nonpos (𝔽 : Type v) [Field 𝔽] {t : ℝ}
    (ht : t ≤ 0) : Nontrivial ((groundedPersistentDFlHomology 𝔽 groundedTriangleWDgr).obj t) := by
  have hsp := groundedTriangleWDgr.shortestPathDigraph_eq_bot_of_nonpos ht
  have hrange : LinearMap.range (groundedDFlBoundary 𝔽 groundedTriangleWDgr t 1) = ⊥ := by
    rw [LinearMap.range_eq_bot]; refine LinearMap.ext fun b ↦ Subtype.ext ?_
    let x : ElementaryPath (Fin 3) 2 →₀ 𝔽 := b.1
    have hx : x ∈ groundedDFlSubmodule 𝔽 groundedTriangleWDgr t 2 := b.2
    have hemp : (dFl (⊥ : Digraph (Fin 3))).simplices 2 = ∅ := Set.eq_empty_of_forall_notMem
      fun _ hp ↦ hp.2 (show (0 : Fin 3) < 1 by decide)
    rw [groundedDFlSubmodule_add_two, spDgr, hsp, omegaSubmodule_toPathComplex_eq_supported, hemp,
      Finsupp.supported_empty, Submodule.mem_bot] at hx
    change (groundedDFlBoundary 𝔽 groundedTriangleWDgr t 1 b).1 = 0
    rw [coe_groundedDFlBoundary_apply]; change regBoundary 𝔽 (Fin 3) 1 x = 0; rw [hx, map_zero]
  let D := supDgr groundedTriangleWDgr t
  have mem1 {u v : Fin 3} (h : u < v) : ElementaryPath.pair u v ∈ (dFl D).simplices 1 :=
    pair_mem_dFl_iff.mpr ⟨ne_of_lt h, .inl h⟩
  let c : groundedDFlChainModule 𝔽 groundedTriangleWDgr t 1 :=
    oscOmegaBasis 𝔽 (dFl D) 1 ⟨_, mem1 (by decide : (0 : Fin 3) < 1)⟩ +
      oscOmegaBasis 𝔽 (dFl D) 1 ⟨_, mem1 (by decide : (1 : Fin 3) < 2)⟩ -
      oscOmegaBasis 𝔽 (dFl D) 1 ⟨_, mem1 (by decide : (0 : Fin 3) < 2)⟩
  have hc_ker : c ∈ LinearMap.ker (groundedDFlBoundary 𝔽 groundedTriangleWDgr t 0) := by
    rw [LinearMap.mem_ker]; change omegaBoundary 𝔽 (dFl D).toPathComplex 0 c = 0; dsimp only [c]
    rw [map_sub, map_add, omegaBoundary_oscOmegaBasis_pair, omegaBoundary_oscOmegaBasis_pair,
      omegaBoundary_oscOmegaBasis_pair]; abel
  have hc_ne : (⟨c, hc_ker⟩ : LinearMap.ker (groundedDFlBoundary 𝔽 groundedTriangleWDgr t 0)) ≠
      0 := fun h0 ↦ by
    have hval : c.1 (ElementaryPath.pair 0 1) = 0 := by rw [congrArg (fun x ↦ x.1.1) h0]; rfl
    have h12 : ElementaryPath.pair (1 : Fin 3) 2 ≠ .pair 0 1 :=
      fun h ↦ by simpa using congrArg (· 0) h
    have h02 : ElementaryPath.pair (0 : Fin 3) 2 ≠ .pair 0 1 :=
      fun h ↦ by simpa using congrArg (· 1) h
    simp only [c, AddSubgroupClass.coe_sub, Submodule.coe_add, coe_oscOmegaBasis_apply,
      Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h02.symm, add_zero, sub_zero,
      one_ne_zero] at hval
  let q := Submodule.Quotient.mk (p := (LinearMap.range
    (groundedDFlBoundary 𝔽 groundedTriangleWDgr t 1)).comap
      (LinearMap.ker (groundedDFlBoundary 𝔽 groundedTriangleWDgr t 0)).subtype) ⟨c, hc_ker⟩
  have hq_ne : q ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hrange, Submodule.mem_bot]
    exact fun h ↦ hc_ne (Subtype.ext h)
  exact ⟨⟨(groundedDFlHomologyOneEquiv 𝔽 groundedTriangleWDgr t).symm q, 0,
    fun h ↦ hq_ne ((LinearEquiv.map_eq_zero_iff _).mp h)⟩⟩

/-- Non-vacuity at `t = 0`: `\check{PH}_1^{dFl}(groundedTriangleWDgr)(0)` is non-zero while its
`ℝ≥0` interleaving distance to `groundedPointWDgr` is at most `1`. -/
theorem not_isZero_nnrealGroundedPersistentDFlHomology_groundedTriangle_zero
    (𝔽 : Type v) [Field 𝔽] :
    ¬ IsZero ((nnrealGroundedPersistentDFlHomology 𝔽 groundedTriangleWDgr).obj 0) ∧
      nnrealInterleavingDist (nnrealGroundedPersistentDFlHomology 𝔽 groundedTriangleWDgr)
        (nnrealGroundedPersistentDFlHomology 𝔽 groundedPointWDgr) ≤ 1 := by
  refine ⟨fun h0 ↦ ?_, ENNReal.coe_one ▸ nnrealInterleavingDist_le_of_isGroundedDFlInterleaving 𝔽
    isGroundedDFlInterleaving_groundedTriangle_point⟩
  have : Subsingleton ((groundedPersistentDFlHomology 𝔽 groundedTriangleWDgr).obj 0) :=
    ModuleCat.subsingleton_of_isZero h0
  have := nontrivial_groundedTriangle_homology_of_nonpos 𝔽 (le_rfl : (0 : ℝ) ≤ 0)
  exact false_of_nontrivial_of_subsingleton
    ((groundedPersistentDFlHomology 𝔽 groundedTriangleWDgr).obj 0)

/-- Over all of `ℝ` (including negative parameters `t ≤ 0`), the interleaving distance between
`\check{PH}_1^{dFl}(groundedTriangleWDgr)` and `\check{PH}_1^{dFl}(groundedPointWDgr)` is `⊤`,
even though they form a `1`-grounded `dFl`-interleaving. -/
theorem groundedTriangle_point_realInterleavingDist_eq_top (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist (groundedPersistentDFlHomology 𝔽 groundedTriangleWDgr)
      (groundedPersistentDFlHomology 𝔽 groundedPointWDgr) = ⊤ := by
  have hpt_sub {t : ℝ} (ht : t ≤ 0) :
      Subsingleton ((groundedPersistentDFlHomology 𝔽 groundedPointWDgr).obj t) := by
    have hemp : (dFl (supDgr groundedPointWDgr t)).simplices 1 = ∅ := by
      rw [supDgr, groundedPointWDgr.shortestPathDigraph_eq_bot_of_nonpos ht]
      exact Set.eq_empty_of_forall_notMem fun _ hp ↦ (hp.2 (by decide : (0 : Fin 2) < 1)).elim id id
    have : Subsingleton (groundedDFlChainModule 𝔽 groundedPointWDgr t 1) :=
      ⟨fun a b ↦ Subtype.ext <| by
        let xa : ElementaryPath (Fin 1) 1 →₀ 𝔽 := a.1; let xb : ElementaryPath (Fin 1) 1 →₀ 𝔽 := b.1
        have ha : xa ∈ groundedDFlSubmodule 𝔽 groundedPointWDgr t 1 := a.2
        have hb : xb ∈ groundedDFlSubmodule 𝔽 groundedPointWDgr t 1 := b.2
        rw [groundedDFlSubmodule_one, omegaSubmodule_toPathComplex_eq_supported, hemp,
          Finsupp.supported_empty, Submodule.mem_bot] at ha hb; exact ha.trans hb.symm⟩
    exact (groundedDFlHomologyOneEquiv 𝔽 groundedPointWDgr t).subsingleton
  rw [realInterleavingDist_comm]
  refine realInterleavingDist_eq_top_of_nonpos_isIso_finrank_lt 𝔽 (fun {s t} hst ht ↦ ?_)
    (fun {t} _ ↦ finite_groundedPersistentDFlHomology_obj 𝔽 groundedPointWDgr t) (fun {t} ht ↦ ?_)
  · have ht0 := groundedTriangleWDgr.shortestPathDigraph_eq_bot_of_nonpos ht
    have hsup_inv : IsWeakDigraphMap (supDgr groundedTriangleWDgr t)
        (supDgr groundedTriangleWDgr s) id := by
      intro u v huv; dsimp [supDgr] at huv ⊢; rcases huv with h | h
      · exact .inr (.inl h)
      · rw [ht0] at h; exact h.elim
    have hsp_inv : IsTriangleCollapsingDigraphMap (spDgr groundedTriangleWDgr t)
        (spDgr groundedTriangleWDgr s) id := by
      refine ⟨fun u v h ↦ ?_, fun u v w hp h02 ↦ ?_⟩
      · dsimp [spDgr] at h; rw [ht0] at h; exact h.elim
      · have h01 : (spDgr groundedTriangleWDgr t).Adj u v := (triple_mem_dFl_iff.mp hp).2.2.2.1
        dsimp [spDgr] at h01; rw [ht0] at h01; exact h01.elim
    have hinv : (groundedDFlChainDiagram 𝔽 groundedTriangleWDgr).map (homOfLE hst) ≫
        groundedDFlChainMap 𝔽 hsup_inv hsp_inv = 𝟙 _ :=
      (groundedDFlChainMap_comp 𝔽 hsup_inv hsp_inv
        (isWeakDigraphMap_sup_mono groundedTriangleWDgr hst)
        (isTriangleCollapsing_sp_mono groundedTriangleWDgr hst)).trans
        (groundedDFlChainMap_id 𝔽 groundedTriangleWDgr s _ _)
    have hinv' : groundedDFlChainMap 𝔽 hsup_inv hsp_inv ≫
        (groundedDFlChainDiagram 𝔽 groundedTriangleWDgr).map (homOfLE hst) = 𝟙 _ :=
      (groundedDFlChainMap_comp 𝔽
        (isWeakDigraphMap_sup_mono groundedTriangleWDgr hst)
        (isTriangleCollapsing_sp_mono groundedTriangleWDgr hst) hsup_inv hsp_inv).trans
        (groundedDFlChainMap_id 𝔽 groundedTriangleWDgr t _ _)
    have : IsIso ((groundedDFlChainDiagram 𝔽 groundedTriangleWDgr).map (homOfLE hst)) :=
      ⟨⟨groundedDFlChainMap 𝔽 hsup_inv hsp_inv, hinv, hinv'⟩⟩
    exact (HomologicalComplex.homologyFunctor _ _ 1).map_isIso _
  · have := hpt_sub ht; rw [Module.finrank_zero_of_subsingleton]
    have := finite_groundedPersistentDFlHomology_obj 𝔽 groundedTriangleWDgr t
    have := nontrivial_groundedTriangle_homology_of_nonpos 𝔽 ht
    exact Module.finrank_pos
end GroundedExamples

end Papers.arxiv_2411_04572
