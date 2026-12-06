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

public import PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Papers.arxiv_2411_04572.DigraphHomology
public import Papers.arxiv_2411_04572.SimplicialSets

/-!
# Simplicial Normalized Moore Homology Invariance and the Ordered Simplicial Chain Isomorphism

Formalization of the homological results of Section 4.3 of Chaplin, Harrington, and Tillmann
(`arXiv:2411.04572v1`), proved under standard Lean axioms:
1. Normalized Moore chain complex and homology functors on `SSet.{u}` over a field `𝔽`.
2. Chain homotopy and homology invariance for `sysSSet`-homotopic maps and homotopy equivalences.
3. Non-degenerate simplex classification for `tcOSCToSSet.obj K`, explicit natural chain
   isomorphism `tcOSCOmegaIsoNormalizedMoore` (`Ω ≅ N ∘ σ`), and induced homology isomorphisms.

## Main declarations

- `typeToModuleCat`, `sSetToSimplicialModule`, `sSetNormalizedMooreFunctor`,
  `sSetMooreHomologyFunctor`, `sSetMooreGradedHomologyFunctor`.
- `sSetHomotopyToNormalizedMooreHomotopy`, `sysSSet_oneStep_nonempty_homotopy`,
  `sysSSet_homotopic_nonempty_homotopy`, `sSetMooreHomologyFunctor_map_eq_of_homotopic`,
  `sSetMooreGradedHomologyFunctor_map_eq_of_homotopic`,
  `sSetMooreHomologyFunctor_iso_of_objHomotopyEquiv`,
  `sSetMooreGradedHomologyFunctor_iso_of_objHomotopyEquiv`.
- `IsDegenerateTcOSCSimplex`, `tcOSCNondegenerateEquivSimplices`,
  `tcOSCOmegaIsoNormalizedMoore`, `tcOSCPathHomologyIsoMooreHomology`,
  `tcOSCGradedPathHomologyIsoMooreGradedHomology`, `finrank_sSetMooreHomology_zero_dFl`.

## Source correspondence

- `ms.tex` (`arXiv:2411.04572v1`), Section 4.3 (`sec:sset`,
  lines 1205–1208 and Theorem 4.19 on lines 1319–1324).
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open PaperLib.AlgebraicTopology PaperLib.AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

universe u v

/-! ### Free `𝔽`-linearization and normalized Moore complex functors on `SSet` -/

section MooreFunctors
variable (𝔽 : Type v) [Field 𝔽]

/-- Free `𝔽`-vector space functor `Type u ⥤ ModuleCat.{max u v} 𝔽` sending `X` to `X →₀ 𝔽`. -/
@[expose] noncomputable def typeToModuleCat : Type u ⥤ ModuleCat.{max u v} 𝔽 where
  obj X := ModuleCat.of 𝔽 (X →₀ 𝔽)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain 𝔽 𝔽 f)
  map_id _ := ModuleCat.hom_ext (Finsupp.lmapDomain_id 𝔽 𝔽)
  map_comp f g := ModuleCat.hom_ext (Finsupp.lmapDomain_comp 𝔽 𝔽 f g)

@[simp, grind =] lemma typeToModuleCat_obj (X : Type u) :
    (typeToModuleCat.{u, v} 𝔽).obj X = ModuleCat.of 𝔽 (X →₀ 𝔽) := rfl
@[simp, grind =] lemma typeToModuleCat_map_hom {X Y : Type u} (f : X ⟶ Y) :
    ((typeToModuleCat.{u, v} 𝔽).map f).hom = Finsupp.lmapDomain 𝔽 𝔽 f := rfl

/-- Simplicial `𝔽`-module linearization functor
`SSet.{u} ⥤ SimplicialObject (ModuleCat.{max u v} 𝔽)`. -/
@[expose] noncomputable def sSetToSimplicialModule :
    SSet.{u} ⥤ SimplicialObject (ModuleCat.{max u v} 𝔽) :=
  (SimplicialObject.whiskering (Type u) (ModuleCat.{max u v} 𝔽)).obj (typeToModuleCat.{u, v} 𝔽)

lemma sSetToSimplicialModule_def :
    sSetToSimplicialModule.{u, v} 𝔽 =
      (SimplicialObject.whiskering (Type u) (ModuleCat.{max u v} 𝔽)).obj
        (typeToModuleCat.{u, v} 𝔽) := rfl
@[simp, grind =] lemma sSetToSimplicialModule_obj_obj (S : SSet.{u}) (Δ : SimplexCategoryᵒᵖ) :
    ((sSetToSimplicialModule.{u, v} 𝔽).obj S).obj Δ = ModuleCat.of 𝔽 (S.obj Δ →₀ 𝔽) := rfl
@[simp, grind =] lemma sSetToSimplicialModule_obj_map_hom (S : SSet.{u})
    {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂) :
    (((sSetToSimplicialModule.{u, v} 𝔽).obj S).map θ).hom = Finsupp.lmapDomain 𝔽 𝔽 (S.map θ) := rfl
@[simp, grind =] lemma sSetToSimplicialModule_map_app_hom {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂)
    (Δ : SimplexCategoryᵒᵖ) :
    (((sSetToSimplicialModule.{u, v} 𝔽).map f).app Δ).hom = Finsupp.lmapDomain 𝔽 𝔽 (f.app Δ) := rfl

/-- Normalized Moore chain complex functor
`N : SSet.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ` over a field `𝔽`. -/
@[expose] noncomputable def sSetNormalizedMooreFunctor :
    SSet.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  sSetToSimplicialModule.{u, v} 𝔽 ⋙ normalizedMooreComplex (ModuleCat.{max u v} 𝔽)
lemma sSetNormalizedMooreFunctor_def :
    sSetNormalizedMooreFunctor.{u, v} 𝔽 =
      sSetToSimplicialModule.{u, v} 𝔽 ⋙ normalizedMooreComplex (ModuleCat.{max u v} 𝔽) := rfl

/-- Degree-`k` normalized Moore homology functor `H_k ∘ N : SSet.{u} ⥤ ModuleCat.{max u v} 𝔽`. -/
@[expose] noncomputable def sSetMooreHomologyFunctor (k : ℕ) :
    SSet.{u} ⥤ ModuleCat.{max u v} 𝔽 :=
  sSetNormalizedMooreFunctor.{u, v} 𝔽 ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k
lemma sSetMooreHomologyFunctor_def (k : ℕ) :
    sSetMooreHomologyFunctor.{u, v} 𝔽 k =
      sSetNormalizedMooreFunctor.{u, v} 𝔽 ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k := rfl

/-- Graded normalized Moore homology functor
`H ∘ N : SSet.{u} ⥤ GradedObject ℕ (ModuleCat.{max u v} 𝔽)`. -/
@[expose] noncomputable def sSetMooreGradedHomologyFunctor :
    SSet.{u} ⥤ GradedObject ℕ (ModuleCat.{max u v} 𝔽) :=
  sSetNormalizedMooreFunctor.{u, v} 𝔽 ⋙
    HomologicalComplex.gradedHomologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ)
lemma sSetMooreGradedHomologyFunctor_def :
    sSetMooreGradedHomologyFunctor.{u, v} 𝔽 =
      sSetNormalizedMooreFunctor.{u, v} 𝔽 ⋙
        HomologicalComplex.gradedHomologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) :=
  rfl

end MooreFunctors

/-! ### Chain homotopy and homology invariance of normalized Moore complexes -/

section HomotopyInvariance
variable (𝔽 : Type v) [Field 𝔽] {S₁ S₂ : SSet.{u}}

lemma normalizedMooreComplex_map_eq_conj
    {X Y : SimplicialObject (ModuleCat.{max u v} 𝔽)} (φ : X ⟶ Y) :
    inclusionOfMooreComplexMap X ≫
        (AlternatingFaceMapComplex.map φ ≫ PInftyToNormalizedMooreComplex Y) =
      NormalizedMooreComplex.map φ := by
  rw [PInftyToNormalizedMooreComplex_naturality, ← Category.assoc]
  have hid : inclusionOfMooreComplexMap X ≫ PInftyToNormalizedMooreComplex X = 𝟙 N[X] :=
    (splitMonoInclusionOfMooreComplexMap X).id
  erw [hid, Category.id_comp]

/-- A simplicial homotopy `H : SSet.Homotopy f g` induces a chain homotopy between
`(sSetNormalizedMooreFunctor 𝔽).map f` and `(sSetNormalizedMooreFunctor 𝔽).map g`. -/
noncomputable def sSetHomotopyToNormalizedMooreHomotopy {f g : S₁ ⟶ S₂} (H : SSet.Homotopy f g) :
    _root_.Homotopy ((sSetNormalizedMooreFunctor.{u, v} 𝔽).map f)
      ((sSetNormalizedMooreFunctor.{u, v} 𝔽).map g) :=
  let F := sSetToSimplicialModule.{u, v} 𝔽
  let hAlt := (H.toSimplicialObjectHomotopy.whiskerRight
    (typeToModuleCat.{u, v} 𝔽)).toChainHomotopy
  (Homotopy.ofEq (normalizedMooreComplex_map_eq_conj 𝔽 (F.map f)).symm).trans <|
    (((hAlt.compRight (PInftyToNormalizedMooreComplex (F.obj S₂))).compLeft
      (inclusionOfMooreComplexMap (F.obj S₁))).trans
      (Homotopy.ofEq (normalizedMooreComplex_map_eq_conj 𝔽 (F.map g))))

/-- Every directional one-step homotopy in `sysSSet` induces a chain homotopy on normalized Moore
complexes. -/
theorem sysSSet_oneStep_nonempty_homotopy {f g : S₁ ⟶ S₂} (h : sysSSet.{u}.OneStep f g) :
    Nonempty (_root_.Homotopy ((sSetNormalizedMooreFunctor.{u, v} 𝔽).map f)
      ((sSetNormalizedMooreFunctor.{u, v} 𝔽).map g)) :=
  let ⟨H⟩ := (sysSSet_oneStep_iff_nonempty_homotopy f g).mp h
  ⟨sSetHomotopyToNormalizedMooreHomotopy 𝔽 H⟩

/-- Every pair of `sysSSet`-homotopic simplicial maps induces chain-homotopic chain maps on
normalized Moore complexes. -/
theorem sysSSet_homotopic_nonempty_homotopy {f g : S₁ ⟶ S₂} (h : sysSSet.{u}.Homotopic f g) :
    Nonempty (_root_.Homotopy ((sSetNormalizedMooreFunctor.{u, v} 𝔽).map f)
      ((sSetNormalizedMooreFunctor.{u, v} 𝔽).map g)) := by
  induction h with
  | rel _ _ hs => exact sysSSet_oneStep_nonempty_homotopy 𝔽 hs
  | refl _ => exact ⟨Homotopy.refl _⟩
  | symm _ _ _ ih => exact let ⟨ho⟩ := ih; ⟨ho.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact let ⟨ho₁⟩ := ih₁; let ⟨ho₂⟩ := ih₂; ⟨ho₁.trans ho₂⟩

/-- `sysSSet`-homotopic simplicial maps induce identical morphisms on degree-`k` normalized Moore
homology. -/
theorem sSetMooreHomologyFunctor_map_eq_of_homotopic {f g : S₁ ⟶ S₂}
    (h : sysSSet.{u}.Homotopic f g) (k : ℕ) :
    (sSetMooreHomologyFunctor.{u, v} 𝔽 k).map f = (sSetMooreHomologyFunctor.{u, v} 𝔽 k).map g :=
  let ⟨ho⟩ := sysSSet_homotopic_nonempty_homotopy 𝔽 h; ho.homologyMap_eq k

/-- `sysSSet`-homotopic simplicial maps induce identical morphisms on graded normalized Moore
homology. -/
theorem sSetMooreGradedHomologyFunctor_map_eq_of_homotopic {f g : S₁ ⟶ S₂}
    (h : sysSSet.{u}.Homotopic f g) :
    (sSetMooreGradedHomologyFunctor.{u, v} 𝔽).map f =
      (sSetMooreGradedHomologyFunctor.{u, v} 𝔽).map g :=
  GradedObject.hom_ext _ _ fun k ↦ sSetMooreHomologyFunctor_map_eq_of_homotopic 𝔽 h k

/-- Every `sysSSet` homotopy equivalence between simplicial sets induces a chain homotopy
equivalence between their normalized Moore complexes. -/
theorem sysSSet_objHomotopyEquiv_nonempty_homotopyEquiv
    (h : sysSSet.{u}.ObjHomotopyEquiv S₁ S₂) :
    Nonempty (HomotopyEquiv ((sSetNormalizedMooreFunctor.{u, v} 𝔽).obj S₁)
      ((sSetNormalizedMooreFunctor.{u, v} 𝔽).obj S₂)) := by
  let N := sSetNormalizedMooreFunctor.{u, v} 𝔽
  obtain ⟨f, g, hfg, hgf⟩ := h
  obtain ⟨h₁⟩ := sysSSet_homotopic_nonempty_homotopy 𝔽 hfg
  obtain ⟨h₂⟩ := sysSSet_homotopic_nonempty_homotopy 𝔽 hgf
  exact ⟨{ hom := N.map f, inv := N.map g
           homotopyHomInvId := (Homotopy.ofEq (N.map_comp f g).symm).trans
             (h₁.trans (Homotopy.ofEq (N.map_id S₁)))
           homotopyInvHomId := (Homotopy.ofEq (N.map_comp g f).symm).trans
             (h₂.trans (Homotopy.ofEq (N.map_id S₂))) }⟩

/-- `sysSSet`-homotopy equivalent simplicial sets have isomorphic degree-`k` normalized Moore
homology groups. -/
theorem sSetMooreHomologyFunctor_iso_of_objHomotopyEquiv
    (h : sysSSet.{u}.ObjHomotopyEquiv S₁ S₂) (k : ℕ) :
    Nonempty (((sSetMooreHomologyFunctor.{u, v} 𝔽 k).obj S₁) ≅
      ((sSetMooreHomologyFunctor.{u, v} 𝔽 k).obj S₂)) :=
  let ⟨e⟩ := sysSSet_objHomotopyEquiv_nonempty_homotopyEquiv 𝔽 h; ⟨e.toHomologyIso k⟩

/-- `sysSSet`-homotopy equivalent simplicial sets have isomorphic graded normalized Moore
homology. -/
theorem sSetMooreGradedHomologyFunctor_iso_of_objHomotopyEquiv
    (h : sysSSet.{u}.ObjHomotopyEquiv S₁ S₂) :
    Nonempty (((sSetMooreGradedHomologyFunctor.{u, v} 𝔽).obj S₁) ≅
      ((sSetMooreGradedHomologyFunctor.{u, v} 𝔽).obj S₂)) :=
  let ⟨e⟩ := sysSSet_objHomotopyEquiv_nonempty_homotopyEquiv 𝔽 h
  ⟨GradedObject.isoMk _ _ fun k ↦ e.toHomologyIso k⟩

end HomotopyInvariance

/-! ### Simplex classification of `tcOSCToSSet` and natural isomorphism `Ω ≅ N ∘ σ` -/

section OmegaIsoNormalizedMoore

/-- Underlying elementary `n`-path `i ↦ g(i)` of an `n`-simplex `g : (tcOSCToSSet.obj K) _⦋n⦌`. -/
@[expose] def tcOSCSimplexPath (K : TcOSC.{u}) {n : ℕ} (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) :
    ElementaryPath K.V n := ⟨fun i ↦ g.toFun (ULift.up i)⟩

@[simp, grind =] lemma tcOSCSimplexPath_apply (K : TcOSC.{u}) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) (i : Fin (n + 1)) :
    tcOSCSimplexPath K g i = g.toFun (ULift.up i) := rfl
@[simp] lemma tcOSCSimplexPath_δ (K : TcOSC.{u}) {n : ℕ} (i : Fin (n + 2))
    (g : (tcOSCToSSet.{u}.obj K) _⦋n + 1⦌) :
    tcOSCSimplexPath K ((tcOSCToSSet.{u}.obj K).δ i g) =
      (tcOSCSimplexPath K g).deleteVertex i :=
  (ElementaryPath.ext fun _ ↦ rfl : tcOSCSimplexPath K ((tcOSCToSSet.{u}.obj K).δ i g) = _)
lemma tcOSCSimplexPath_map {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K₁) _⦋n⦌) :
    tcOSCSimplexPath K₂ ((tcOSCToSSet.{u}.map f).app (op ⦋n⦌) g) =
      (tcOSCSimplexPath K₁ g).map f.toFun := ElementaryPath.ext fun _ ↦ rfl

/-- Canonical embedding of `K.complex.simplices n` into `(tcOSCToSSet.obj K) _⦋n⦌`. -/
@[expose] def tcOSCSimplexToSSet (K : TcOSC.{u}) {n : ℕ} (p : K.complex.simplices n) :
    (tcOSCToSSet.{u}.obj K) _⦋n⦌ :=
  ⟨fun x ↦ p.1 x.down,
    (show IsStrongSimplicialMorphism (ordinalULiftOSC.{u} n) K.complex (fun x ↦ p.1 x.down) from
      fun _ q hq ↦ K.complex.mem_of_isFace p.2
        ⟨OrderEmbedding.ofStrictMono (fun i ↦ (q i).down) hq,
          ElementaryPath.ext fun _ ↦ rfl⟩).isTriangleCollapsingSimplicialMorphism⟩

@[simp, grind =] lemma tcOSCSimplexToSSet_toFun (K : TcOSC.{u}) {n : ℕ} (p : K.complex.simplices n)
    (x : ULift.{u} (Fin (n + 1))) : (tcOSCSimplexToSSet K p).toFun x = p.1 x.down := rfl
@[simp] lemma tcOSCSimplexPath_tcOSCSimplexToSSet (K : TcOSC.{u}) {n : ℕ}
    (p : K.complex.simplices n) :
    tcOSCSimplexPath K (tcOSCSimplexToSSet K p) = p.1 :=
  (ElementaryPath.ext fun _ ↦ rfl : tcOSCSimplexPath K (tcOSCSimplexToSSet K p) = p.1)
@[simp] lemma tcOSCSimplexToSSet_tcOSCSimplexPath (K : TcOSC.{u}) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) (hg : tcOSCSimplexPath K g ∈ K.complex.simplices n) :
    tcOSCSimplexToSSet K ⟨tcOSCSimplexPath K g, hg⟩ = g := TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
@[simp] lemma tcOSCSimplexToSSet_δ (K : TcOSC.{u}) {n : ℕ} (i : Fin (n + 2))
    (p : K.complex.simplices (n + 1)) :
    (tcOSCToSSet.{u}.obj K).δ i (tcOSCSimplexToSSet K p) =
      tcOSCSimplexToSSet K ⟨p.1.deleteVertex i, K.complex.deleteVertex_mem i p.2⟩ :=
  TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)

lemma tcOSCSimplexPath_isIrregular_or_mem_simplices (K : TcOSC.{u}) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) :
    (tcOSCSimplexPath K g).IsIrregular ∨ tcOSCSimplexPath K g ∈ K.complex.simplices n := by
  have hwk := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
    (isTriangleCollapsing_ordinalULiftOSC_iff.mp g.isTriangleCollapsingSimplicialMorphism)
  exact (ElementaryPath.ext fun _ ↦ rfl :
      (ordinalTopSimplex n).map (g.toFun ∘ ULift.up) = tcOSCSimplexPath K g) ▸
    hwk n (ordinalTopSimplex n) (ordinalTopSimplex_mem_ordinalOSC n)

theorem tcOSCSimplexPath_mem_simplices_iff_isRegular (K : TcOSC.{u}) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) :
    tcOSCSimplexPath K g ∈ K.complex.simplices n ↔ (tcOSCSimplexPath K g).IsRegular :=
  ⟨fun hp ↦ (K.complex.isSimplicial hp).isRegular, fun hreg ↦
    (tcOSCSimplexPath_isIrregular_or_mem_simplices K g).resolve_left
      (ElementaryPath.not_isIrregular_iff_isRegular.mpr hreg)⟩

theorem tcOSCSimplexPath_mem_simplices_iff_injective (K : TcOSC.{u}) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) :
    tcOSCSimplexPath K g ∈ K.complex.simplices n ↔ Function.Injective (tcOSCSimplexPath K g) :=
  ⟨fun hp ↦ K.complex.isSimplicial hp, fun hinj ↦
    (tcOSCSimplexPath_mem_simplices_iff_isRegular K g).mpr
      (ElementaryPath.IsSimplicial.isRegular hinj)⟩

/-- Predicate stating that an `n`-simplex of `tcOSCToSSet.obj K` lies in the image of a
degeneracy operator `σ_i`. -/
def IsDegenerateTcOSCSimplex (K : TcOSC.{u}) :
    ∀ {n : ℕ}, (tcOSCToSSet.{u}.obj K) _⦋n⦌ → Prop
  | 0, _ => False
  | m + 1, g => ∃ (i : Fin (m + 1)) (h : (tcOSCToSSet.{u}.obj K) _⦋m⦌),
      (tcOSCToSSet.{u}.obj K).σ i h = g

lemma tcOSCSimplexPath_σ_isIrregular (K : TcOSC.{u}) {m : ℕ} (i : Fin (m + 1))
    (h : (tcOSCToSSet.{u}.obj K) _⦋m⦌) :
    (tcOSCSimplexPath K ((tcOSCToSSet.{u}.obj K).σ i h)).IsIrregular := by
  refine ⟨i.1, i.isLt, ?_⟩
  change TcOSC.Hom.toFun ((tcOSCToSSet.{u}.obj K).σ i h) (ULift.up i.castSucc) =
    TcOSC.Hom.toFun ((tcOSCToSSet.{u}.obj K).σ i h) (ULift.up i.succ)
  rw [tcOSCToSSet_σ_toFun, tcOSCToSSet_σ_toFun]
  have h1 : i.predAbove i.castSucc = i := Fin.predAbove_of_le_castSucc i i.castSucc le_rfl
  have h2 : i.predAbove i.succ = i := by
    rw [Fin.predAbove_of_castSucc_lt i i.succ Fin.castSucc_lt_succ, Fin.pred_succ]
  rw [h1, h2]

private lemma succAbove_castSucc_predAbove {m : ℕ} (a : Fin (m + 1)) (j : Fin (m + 2))
    (hne : j ≠ a.castSucc) : a.castSucc.succAbove (a.predAbove j) = j := by
  by_cases hj : j ≤ a.castSucc
  · have hlt : j.1 < a.1 := Fin.lt_def.mp (lt_of_le_of_ne hj hne)
    let j' : Fin (m + 1) := ⟨j.1, lt_trans hlt a.isLt⟩
    have hp : a.predAbove j = j' := by rw [Fin.predAbove_of_le_castSucc a j hj]; rfl
    rw [hp, Fin.succAbove_of_castSucc_lt a.castSucc j' (Fin.lt_def.mpr hlt)]; rfl
  · have hgt : a.castSucc < j := lt_of_not_ge hj
    have hj0 : j ≠ 0 := fun h0 ↦ by subst h0; exact not_lt_of_ge (Fin.zero_le _) hgt
    rw [Fin.predAbove_of_castSucc_lt a j hgt, Fin.succAbove_of_le_castSucc a.castSucc _
      (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_pred]; exact
        Nat.le_sub_of_add_le (Fin.lt_def.mp hgt)), Fin.succ_pred]

/-- An `n`-simplex of `tcOSCToSSet.obj K` is degenerate iff its vertex sequence is irregular. -/
theorem isDegenerateTcOSCSimplex_iff_isIrregular (K : TcOSC.{u}) :
    ∀ {n : ℕ} (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌),
      IsDegenerateTcOSCSimplex K g ↔ (tcOSCSimplexPath K g).IsIrregular
  | 0, _ => ⟨False.elim, fun ⟨_, hi, _⟩ ↦ Nat.not_lt_zero _ hi⟩
  | m + 1, g => by
    refine ⟨fun ⟨i, h, hσ⟩ ↦ hσ ▸ tcOSCSimplexPath_σ_isIrregular K i h, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    let a : Fin (m + 1) := ⟨i, hi⟩
    refine ⟨a, (tcOSCToSSet.{u}.obj K).δ a.castSucc g, TcOSC.Hom.ext (funext fun ⟨j⟩ ↦ ?_)⟩
    rw [tcOSCToSSet_σ_toFun, tcOSCToSSet_δ_toFun]
    by_cases hja : j = a.castSucc
    · subst hja
      have hp : a.predAbove a.castSucc = a := Fin.predAbove_of_le_castSucc a a.castSucc le_rfl
      have hs : a.castSucc.succAbove a = a.succ := Fin.succAbove_of_le_castSucc a.castSucc a le_rfl
      rw [hp, hs]; exact heq.symm
    · rw [succAbove_castSucc_predAbove a j hja]

/-- An `n`-simplex of `tcOSCToSSet.obj K` is non-degenerate iff its vertex map is injective. -/
theorem not_isDegenerateTcOSCSimplex_iff_injective (K : TcOSC.{u}) {n : ℕ}
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) :
    ¬ IsDegenerateTcOSCSimplex K g ↔ Function.Injective (tcOSCSimplexPath K g) := by
  rw [isDegenerateTcOSCSimplex_iff_isIrregular K, ElementaryPath.not_isIrregular_iff_isRegular,
    ← tcOSCSimplexPath_mem_simplices_iff_isRegular, tcOSCSimplexPath_mem_simplices_iff_injective]

/-- Explicit bijection between non-degenerate `n`-simplices of `tcOSCToSSet.obj K` and
`K.complex.simplices n`. -/
def tcOSCNondegenerateEquivSimplices (K : TcOSC.{u}) (n : ℕ) :
    {g : (tcOSCToSSet.{u}.obj K) _⦋n⦌ // ¬ IsDegenerateTcOSCSimplex K g} ≃
      K.complex.simplices n where
  toFun g := ⟨tcOSCSimplexPath K g.1,
    (tcOSCSimplexPath_mem_simplices_iff_injective K g.1).mpr
      ((not_isDegenerateTcOSCSimplex_iff_injective K g.1).mp g.2)⟩
  invFun p := ⟨tcOSCSimplexToSSet K p,
    (not_isDegenerateTcOSCSimplex_iff_injective K _).mpr
      (by rw [tcOSCSimplexPath_tcOSCSimplexToSSet]; exact K.complex.isSimplicial p.2)⟩
  left_inv g := Subtype.ext (tcOSCSimplexToSSet_tcOSCSimplexPath K g.1 _)
  right_inv p := Subtype.ext (tcOSCSimplexPath_tcOSCSimplexToSSet K p)

section ChainIso
variable (𝔽 : Type v) [Field 𝔽]

/-- Simplicial `𝔽`-module `(sSetToSimplicialModule 𝔽).obj (tcOSCToSSet.obj K)` of `K : TcOSC`. -/
noncomputable abbrev tcOSCSimplicialModule (K : TcOSC.{u}) :
    SimplicialObject (ModuleCat.{max u v} 𝔽) :=
  (sSetToSimplicialModule.{u, v} 𝔽).obj (tcOSCToSSet.{u}.obj K)

lemma regProj_lmapDomain_tcOSCSimplexPath_mem_omega (K : TcOSC.{u}) (n : ℕ)
    (x : (tcOSCToSSet.{u}.obj K) _⦋n⦌ →₀ 𝔽) :
    regProj 𝔽 K.V n (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K) x) ∈
      omegaSubmodule 𝔽 K.complex.toPathComplex n := by
  rw [omegaSubmodule_toPathComplex]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hy hz => simp only [map_add]; exact Submodule.add_mem _ hy hz
  | single g c =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    by_cases hg : (tcOSCSimplexPath K g).IsRegular
    · rw [regProj_single_of_isRegular 𝔽 hg]
      exact single_mem_allowedSubmodule 𝔽
        ((tcOSCSimplexPath_mem_simplices_iff_isRegular K g).mpr hg) c
    · rw [regProj_single_of_isIrregular 𝔽 (ElementaryPath.not_isRegular_iff_isIrregular.mp hg)]
      exact Submodule.zero_mem _

/-- Degree-`n` linear projection from the simplicial `n`-chains of `tcOSCToSSet.obj K` onto
`Ω_n(K)` sending injective simplices to their basis elements and degenerate simplices to `0`. -/
@[expose] noncomputable def tcOSCAlternatingToOmegaLinear (K : TcOSC.{u}) (n : ℕ) :
    ((tcOSCToSSet.{u}.obj K) _⦋n⦌ →₀ 𝔽) →ₗ[𝔽] omegaSubmodule 𝔽 K.complex.toPathComplex n :=
  ((regProj 𝔽 K.V n).comp (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K))).codRestrict
    (omegaSubmodule 𝔽 K.complex.toPathComplex n)
    (regProj_lmapDomain_tcOSCSimplexPath_mem_omega 𝔽 K n)

@[simp] lemma coe_tcOSCAlternatingToOmegaLinear_apply (K : TcOSC.{u}) (n : ℕ)
    (x : (tcOSCToSSet.{u}.obj K) _⦋n⦌ →₀ 𝔽) :
    (tcOSCAlternatingToOmegaLinear 𝔽 K n x : ElementaryPath K.V n →₀ 𝔽) =
      regProj 𝔽 K.V n (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K) x) := rfl

private lemma zsmul_neg_one_pow_eq_smul {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    (i : ℕ) (m : M) : ((-1 : ℤ) ^ i) • m = ((-1 : 𝔽) ^ i) • m := by
  rw [← Int.cast_smul_eq_zsmul 𝔽, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma sSetAlternatingD_apply (S : SSet.{u}) (n : ℕ) (x : S _⦋n + 1⦌ →₀ 𝔽) :
    (((alternatingFaceMapComplex (ModuleCat.{max u v} 𝔽)).obj
        ((sSetToSimplicialModule.{u, v} 𝔽).obj S)).d (n + 1) n).hom x =
      ∑ k : Fin (n + 2), (-1 : 𝔽) ^ (k : ℕ) • Finsupp.mapDomain (S.δ k) x := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  have hlin : (∑ k : Fin (n + 2),
        ((-1 : ℤ) ^ (k : ℕ) • ((sSetToSimplicialModule.{u, v} 𝔽).obj S).δ k).hom :
      (S _⦋n + 1⦌ →₀ 𝔽) →ₗ[𝔽] (S _⦋n⦌ →₀ 𝔽)) =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • Finsupp.lmapDomain 𝔽 𝔽 (S.δ k) :=
    Finset.sum_congr rfl fun k _ ↦ ModuleCat.hom_zsmul _ _
  have hx := LinearMap.congr_fun hlin x; rw [LinearMap.sum_apply] at hx
  refine Eq.trans hx (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [LinearMap.smul_apply, zsmul_neg_one_pow_eq_smul 𝔽, Finsupp.lmapDomain_apply]

/-- Natural chain map `K[σ(K)] ⟶ Ω(K)` projecting alternating-face chains onto regular OSC
chains. -/
noncomputable def tcOSCAlternatingToOmegaChainMap (K : TcOSC.{u}) :
    (alternatingFaceMapComplex (ModuleCat.{max u v} 𝔽)).obj (tcOSCSimplicialModule 𝔽 K) ⟶
      (omegaFunctor.{u, v} 𝔽).obj (tcOSCToWkRPC.{u}.obj K) where
  f n := ModuleCat.ofHom (tcOSCAlternatingToOmegaLinear 𝔽 K n)
  comm' i j hij := by
    rcases hij with rfl; let n := j
    let A := (alternatingFaceMapComplex (ModuleCat.{max u v} 𝔽)).obj (tcOSCSimplicialModule 𝔽 K)
    change ModuleCat.ofHom (tcOSCAlternatingToOmegaLinear 𝔽 K (n + 1)) ≫
        (omegaChainComplex 𝔽 K.complex.toPathComplex).d (n + 1) n =
      A.d (n + 1) n ≫ ModuleCat.ofHom (tcOSCAlternatingToOmegaLinear 𝔽 K n)
    rw [omegaChainComplex_d]; apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring <| Subtype.ext ?_
    let dg := (A.d (n + 1) n).hom (Finsupp.single g (1 : 𝔽))
    have hdg : Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K) dg =
        nonRegBoundary 𝔽 K.V n (Finsupp.single (tcOSCSimplexPath K g) 1) := by
      dsimp only [dg]
      rw [sSetAlternatingD_apply 𝔽 (tcOSCToSSet.{u}.obj K) n, nonRegBoundary_single_one, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, Finsupp.mapDomain_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, tcOSCSimplexPath_δ]
    change regBoundary 𝔽 K.V n (regProj 𝔽 K.V (n + 1)
        (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K) (Finsupp.single g 1))) =
      regProj 𝔽 K.V n (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K) dg)
    rw [hdg, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact LinearMap.congr_fun (regProj_comp_nonRegBoundary_comp_regProj 𝔽 K.V n) _

/-- Natural transformation `(tcOSCToSSet ⋙ sSetToSimplicialModule 𝔽 ⋙ alternatingFaceMapComplex _)
⟶ (tcOSCToWkRPC ⋙ omegaFunctor 𝔽)`. -/
noncomputable def tcOSCAlternatingToOmegaNatTrans :
    (tcOSCToSSet.{u} ⋙ sSetToSimplicialModule.{u, v} 𝔽 ⋙
        alternatingFaceMapComplex (ModuleCat.{max u v} 𝔽)) ⟶
      (tcOSCToWkRPC.{u} ⋙ omegaFunctor.{u, v} 𝔽) where
  app K := tcOSCAlternatingToOmegaChainMap 𝔽 K
  naturality {K₁ K₂} f := by
    ext n : 2; refine Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring <| Subtype.ext ?_
    change regProj 𝔽 K₂.V n (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K₂)
        (Finsupp.lmapDomain 𝔽 𝔽 ((tcOSCToSSet.{u}.map f).app (op ⦋n⦌)) (Finsupp.single g 1))) =
      regPushforward 𝔽 f.toFun n
        (regProj 𝔽 K₁.V n (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K₁) (Finsupp.single g 1)))
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, tcOSCSimplexPath_map]
    rw [← LinearMap.comp_apply, regPushforward_comp_regProj]
    by_cases hreg : ((tcOSCSimplexPath K₁ g).map f.toFun).IsRegular
    · rw [regProj_single_of_isRegular 𝔽 hreg, regPushforward_single_of_isRegular 𝔽 f.toFun hreg]
    · have hirr := ElementaryPath.not_isRegular_iff_isIrregular.mp hreg
      rw [regProj_single_of_isIrregular 𝔽 hirr,
        regPushforward_single_of_isIrregular 𝔽 f.toFun hirr]

private lemma σ_comp_tcOSCAlternatingToOmega (K : TcOSC.{u}) {m : ℕ} (i : Fin (m + 1)) :
    (tcOSCSimplicialModule 𝔽 K).σ i ≫ (tcOSCAlternatingToOmegaChainMap 𝔽 K).f (m + 1) = 0 := by
  apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring <| Subtype.ext ?_
  change regProj 𝔽 K.V (m + 1) (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K)
      (Finsupp.lmapDomain 𝔽 𝔽 ((tcOSCToSSet.{u}.obj K).σ i) (Finsupp.single h 1))) = 0
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact regProj_single_of_isIrregular 𝔽 (tcOSCSimplexPath_σ_isIrregular K i h) 1

private lemma PInfty_comp_tcOSCAlternatingToOmega (K : TcOSC.{u}) (n : ℕ) :
    (PInfty : K[tcOSCSimplicialModule 𝔽 K] ⟶ _).f n ≫
        (tcOSCAlternatingToOmegaChainMap 𝔽 K).f n =
      (tcOSCAlternatingToOmegaChainMap 𝔽 K).f n := by
  have hq : (QInfty : K[tcOSCSimplicialModule 𝔽 K] ⟶ _).f n ≫
      (tcOSCAlternatingToOmegaChainMap 𝔽 K).f n = 0 := by
    rcases n with _ | m
    · rw [QInfty_f_0, zero_comp]
    · rw [← degeneraciesVanish_iff_QInfty_f_comp, degeneraciesVanish_succ_iff]
      exact σ_comp_tcOSCAlternatingToOmega 𝔽 K
  have hsum := PInfty_f_add_QInfty_f (X := tcOSCSimplicialModule 𝔽 K) n =≫
    (tcOSCAlternatingToOmegaChainMap 𝔽 K).f n
  rwa [Preadditive.add_comp, Category.id_comp, hq, add_zero] at hsum

/-- `tcOSCAlternatingToOmegaChainMap` vanishes on the degenerate subcomplex `D[σ(K)]`. -/
theorem tcOSCDegenerate_comp_alternatingToOmega (K : TcOSC.{u}) :
    inclusionOfDegenerateComplexMap (tcOSCSimplicialModule 𝔽 K) ≫
      tcOSCAlternatingToOmegaChainMap 𝔽 K = 0 := by
  let Y := tcOSCSimplicialModule 𝔽 K; ext n : 1
  have hp0 : (degenerateSubobject Y n).arrow ≫ ((PInfty (X := Y)).f n : Y _⦋n⦌ ⟶ Y _⦋n⦌) = 0 := by
    rw [degenerateSubobject_eq_kernelSubobject_PInfty, kernelSubobject_arrow_comp]
  change (inclusionOfDegenerateComplexMap Y).f n ≫ (tcOSCAlternatingToOmegaChainMap 𝔽 K).f n = 0
  erw [← PInfty_comp_tcOSCAlternatingToOmega 𝔽 K n, ← Category.assoc,
    inclusionOfDegenerateComplexMap_f, hp0, zero_comp]

/-- Degree-`n` linear section `Ω_n(K) →ₗ[𝔽] (σ(K)_n →₀ 𝔽)` sending each `n`-simplex of `K` to
its corresponding non-degenerate `n`-simplex in `tcOSCToSSet.obj K`. -/
noncomputable def tcOSCOmegaToAlternatingLinear (K : TcOSC.{u}) (n : ℕ) :
    omegaSubmodule 𝔽 K.complex.toPathComplex n →ₗ[𝔽] ((tcOSCToSSet.{u}.obj K) _⦋n⦌ →₀ 𝔽) :=
  (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexToSSet K)).comp (oscOmegaEquiv 𝔽 K.complex n).toLinearMap

@[simp] lemma tcOSCOmegaToAlternatingLinear_oscOmegaBasis (K : TcOSC.{u}) (n : ℕ)
    (p : K.complex.simplices n) :
    tcOSCOmegaToAlternatingLinear 𝔽 K n (oscOmegaBasis 𝔽 K.complex n p) =
      Finsupp.single (tcOSCSimplexToSSet K p) 1 := by
  have hb : oscOmegaBasis 𝔽 K.complex n p =
      (oscOmegaEquiv 𝔽 K.complex n).symm (Finsupp.single p 1) :=
    Subtype.ext (by rw [coe_oscOmegaBasis_apply, oscOmegaEquiv_symm_single])
  rw [tcOSCOmegaToAlternatingLinear, LinearMap.comp_apply, hb, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Chain map `Ω(K) ⟶ K[σ(K)]` embedding ordered simplices into the alternating face map
complex of `tcOSCToSSet.obj K`. -/
noncomputable def tcOSCOmegaToAlternatingChainMap (K : TcOSC.{u}) :
    (omegaFunctor.{u, v} 𝔽).obj (tcOSCToWkRPC.{u}.obj K) ⟶
      (alternatingFaceMapComplex (ModuleCat.{max u v} 𝔽)).obj (tcOSCSimplicialModule 𝔽 K) where
  f n := ModuleCat.ofHom (tcOSCOmegaToAlternatingLinear 𝔽 K n)
  comm' i j hij := by
    rcases hij with rfl; let n := j
    let A := (alternatingFaceMapComplex (ModuleCat.{max u v} 𝔽)).obj (tcOSCSimplicialModule 𝔽 K)
    change ModuleCat.ofHom (tcOSCOmegaToAlternatingLinear 𝔽 K (n + 1)) ≫ A.d (n + 1) n =
      (omegaChainComplex 𝔽 K.complex.toPathComplex).d (n + 1) n ≫
        ModuleCat.ofHom (tcOSCOmegaToAlternatingLinear 𝔽 K n)
    rw [omegaChainComplex_d]; apply ModuleCat.hom_ext
    refine (oscOmegaBasis 𝔽 K.complex (n + 1)).ext fun p ↦ ?_
    change (A.d (n + 1) n).hom
        (tcOSCOmegaToAlternatingLinear 𝔽 K (n + 1) (oscOmegaBasis 𝔽 K.complex (n + 1) p)) =
      tcOSCOmegaToAlternatingLinear 𝔽 K n
        (omegaBoundary 𝔽 K.complex.toPathComplex n (oscOmegaBasis 𝔽 K.complex (n + 1) p))
    rw [sSetAlternatingD_apply 𝔽 (tcOSCToSSet.{u}.obj K) n,
      tcOSCOmegaToAlternatingLinear_oscOmegaBasis, omegaBoundary_oscOmegaBasis, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, tcOSCOmegaToAlternatingLinear_oscOmegaBasis, Finsupp.mapDomain_single,
      tcOSCSimplexToSSet_δ]

private lemma σ_comp_PInftyToNormalizedMooreComplex
    (Y : SimplicialObject (ModuleCat.{max u v} 𝔽)) {m : ℕ} (i : Fin (m + 1)) :
    Y.σ i ≫ (PInftyToNormalizedMooreComplex Y).f (m + 1) = 0 := by
  apply (cancel_mono ((inclusionOfMooreComplexMap Y).f (m + 1))).mp
  have hcomp : (PInftyToNormalizedMooreComplex Y).f (m + 1) ≫
      (inclusionOfMooreComplexMap Y).f (m + 1) = PInfty.f (m + 1) :=
    congrArg (fun φ ↦ φ.f (m + 1))
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Y)
  erw [Category.assoc, hcomp, zero_comp]; exact σ_comp_PInfty Y i

private lemma PInftyToNormalizedMooreComplex_single_eq_zero_of_isIrregular
    (K : TcOSC.{u}) {n : ℕ} (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌)
    (hg : (tcOSCSimplexPath K g).IsIrregular) :
    (PInftyToNormalizedMooreComplex (tcOSCSimplicialModule 𝔽 K)).f n (Finsupp.single g 1) = 0 := by
  cases n with
  | zero => exact absurd hg (fun ⟨_, hi, _⟩ ↦ Nat.not_lt_zero _ hi)
  | succ m =>
    obtain ⟨i, h, rfl⟩ := (isDegenerateTcOSCSimplex_iff_isIrregular K g).mpr hg
    let Y := tcOSCSimplicialModule 𝔽 K
    have h0 := ConcreteCategory.congr_hom (σ_comp_PInftyToNormalizedMooreComplex 𝔽 Y i)
      (Finsupp.single h (1 : 𝔽))
    have hσ : (Y.σ i) (Finsupp.single h (1 : 𝔽)) =
        Finsupp.single ((tcOSCToSSet.{u}.obj K).σ i h) (1 : 𝔽) := Finsupp.mapDomain_single
    exact (congrArg ((PInftyToNormalizedMooreComplex Y).f (m + 1)) hσ.symm).trans h0

private lemma tcOSCOmegaToAlternating_comp_alternatingToOmega (K : TcOSC.{u}) :
    tcOSCOmegaToAlternatingChainMap 𝔽 K ≫ tcOSCAlternatingToOmegaChainMap 𝔽 K = 𝟙 _ := by
  ext n : 2; refine (oscOmegaBasis 𝔽 K.complex n).ext fun p ↦ Subtype.ext ?_
  change regProj 𝔽 K.V n (Finsupp.lmapDomain 𝔽 𝔽 (tcOSCSimplexPath K)
      (tcOSCOmegaToAlternatingLinear 𝔽 K n (oscOmegaBasis 𝔽 K.complex n p))) =
    (oscOmegaBasis 𝔽 K.complex n p : ElementaryPath K.V n →₀ 𝔽)
  rw [tcOSCOmegaToAlternatingLinear_oscOmegaBasis, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, tcOSCSimplexPath_tcOSCSimplexToSSet,
    regProj_single_of_isRegular 𝔽 (K.complex.isSimplicial p.2).isRegular, coe_oscOmegaBasis_apply]

private lemma tcOSCAlternatingToOmega_comp_omegaToAlternating_PInfty (K : TcOSC.{u}) :
    tcOSCAlternatingToOmegaChainMap 𝔽 K ≫ tcOSCOmegaToAlternatingChainMap 𝔽 K ≫
        PInftyToNormalizedMooreComplex (tcOSCSimplicialModule 𝔽 K) =
      PInftyToNormalizedMooreComplex (tcOSCSimplicialModule 𝔽 K) := by
  let Y := tcOSCSimplicialModule 𝔽 K
  let compMap := tcOSCAlternatingToOmegaChainMap 𝔽 K ≫ tcOSCOmegaToAlternatingChainMap 𝔽 K
  ext n : 2; refine Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
  let u : K[Y].X n := Finsupp.single g (1 : 𝔽)
  change (PInftyToNormalizedMooreComplex Y).f n ((compMap.f n) u) =
    (PInftyToNormalizedMooreComplex Y).f n u
  by_cases hg : (tcOSCSimplexPath K g).IsRegular
  · have hmem := (tcOSCSimplexPath_mem_simplices_iff_isRegular K g).mpr hg
    have hbasis : tcOSCAlternatingToOmegaLinear 𝔽 K n (Finsupp.single g 1) =
        oscOmegaBasis 𝔽 K.complex n ⟨tcOSCSimplexPath K g, hmem⟩ := Subtype.ext (by simp [hg])
    have hu : (compMap.f n) u = u := by
      change tcOSCOmegaToAlternatingLinear 𝔽 K n
        (tcOSCAlternatingToOmegaLinear 𝔽 K n (Finsupp.single g 1)) = Finsupp.single g 1
      rw [hbasis, tcOSCOmegaToAlternatingLinear_oscOmegaBasis,
        tcOSCSimplexToSSet_tcOSCSimplexPath]
    rw [hu]
  · have hirr := ElementaryPath.not_isRegular_iff_isIrregular.mp hg
    have h0 : tcOSCAlternatingToOmegaLinear 𝔽 K n (Finsupp.single g 1) = 0 :=
      Subtype.ext (by simp [hirr])
    have hu : (compMap.f n) u = 0 := by
      change tcOSCOmegaToAlternatingLinear 𝔽 K n
        (tcOSCAlternatingToOmegaLinear 𝔽 K n (Finsupp.single g 1)) = 0
      rw [h0, map_zero]
    rw [hu, map_zero]
    exact (PInftyToNormalizedMooreComplex_single_eq_zero_of_isIrregular 𝔽 K g hirr).symm

/-- Natural transformation `(tcOSCToSSet ⋙ sSetNormalizedMooreFunctor 𝔽) ⟶
(tcOSCToWkRPC ⋙ omegaFunctor 𝔽)` restricting `tcOSCAlternatingToOmegaNatTrans` along
`inclusionOfMooreComplex`. -/
noncomputable def tcOSCNormalizedMooreToOmegaNatTrans :
    (tcOSCToSSet.{u} ⋙ sSetNormalizedMooreFunctor.{u, v} 𝔽) ⟶
      (tcOSCToWkRPC.{u} ⋙ omegaFunctor.{u, v} 𝔽) :=
  Functor.whiskerLeft (tcOSCToSSet.{u} ⋙ sSetToSimplicialModule.{u, v} 𝔽)
    (inclusionOfMooreComplex (ModuleCat.{max u v} 𝔽)) ≫ tcOSCAlternatingToOmegaNatTrans 𝔽

/-- Component chain map `Ω(K) ⟶ N(σ(K))` embedding OSC regular chains via `PInfty`. -/
noncomputable def tcOSCOmegaToNormalizedMooreChainMap (K : TcOSC.{u}) :
    (tcOSCToWkRPC.{u} ⋙ omegaFunctor.{u, v} 𝔽).obj K ⟶
      (tcOSCToSSet.{u} ⋙ sSetNormalizedMooreFunctor.{u, v} 𝔽).obj K :=
  tcOSCOmegaToAlternatingChainMap 𝔽 K ≫
    PInftyToNormalizedMooreComplex (tcOSCSimplicialModule 𝔽 K)

private lemma tcOSCOmegaToNormalizedMoore_comp_app (K : TcOSC.{u}) :
    tcOSCOmegaToNormalizedMooreChainMap 𝔽 K ≫
      (tcOSCNormalizedMooreToOmegaNatTrans 𝔽).app K = 𝟙 _ := by
  let Y := tcOSCSimplicialModule 𝔽 K
  ext n : 1
  have hmid : (tcOSCOmegaToAlternatingChainMap 𝔽 K ≫ PInftyToNormalizedMooreComplex Y) ≫
      (inclusionOfMooreComplexMap Y ≫ tcOSCAlternatingToOmegaChainMap 𝔽 K) =
      tcOSCOmegaToAlternatingChainMap 𝔽 K ≫ PInfty ≫ tcOSCAlternatingToOmegaChainMap 𝔽 K := by
    erw [Category.assoc, ← Category.assoc (PInftyToNormalizedMooreComplex Y),
      PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
  change ((tcOSCOmegaToAlternatingChainMap 𝔽 K ≫ PInftyToNormalizedMooreComplex Y) ≫
      (inclusionOfMooreComplexMap Y ≫ tcOSCAlternatingToOmegaChainMap 𝔽 K)).f n = _
  rw [hmid]
  change (tcOSCOmegaToAlternatingChainMap 𝔽 K).f n ≫
      (PInfty.f n ≫ (tcOSCAlternatingToOmegaChainMap 𝔽 K).f n) = _
  rw [PInfty_comp_tcOSCAlternatingToOmega 𝔽 K n]
  exact congrArg (fun φ ↦ φ.f n) (tcOSCOmegaToAlternating_comp_alternatingToOmega 𝔽 K)

private lemma tcOSCNormalizedMooreToOmega_comp_app (K : TcOSC.{u}) :
    (tcOSCNormalizedMooreToOmegaNatTrans 𝔽).app K ≫
      tcOSCOmegaToNormalizedMooreChainMap 𝔽 K = 𝟙 _ := by
  let Y := tcOSCSimplicialModule 𝔽 K
  change (inclusionOfMooreComplexMap Y ≫ tcOSCAlternatingToOmegaChainMap 𝔽 K) ≫
      (tcOSCOmegaToAlternatingChainMap 𝔽 K ≫ PInftyToNormalizedMooreComplex Y) = 𝟙 _
  rw [Category.assoc, tcOSCAlternatingToOmega_comp_omegaToAlternating_PInfty 𝔽 K]
  exact (splitMonoInclusionOfMooreComplexMap Y).id

/-- Natural transformation `(tcOSCToWkRPC ⋙ omegaFunctor 𝔽) ⟶
(tcOSCToSSet ⋙ sSetNormalizedMooreFunctor 𝔽)` embedding OSC regular chains via `PInfty`. -/
noncomputable def tcOSCOmegaToNormalizedMooreNatTrans :
    (tcOSCToWkRPC.{u} ⋙ omegaFunctor.{u, v} 𝔽) ⟶
      (tcOSCToSSet.{u} ⋙ sSetNormalizedMooreFunctor.{u, v} 𝔽) where
  app K := tcOSCOmegaToNormalizedMooreChainMap 𝔽 K
  naturality {K₁ K₂} f := by
    let F := tcOSCToWkRPC.{u} ⋙ omegaFunctor.{u, v} 𝔽
    let G := tcOSCToSSet.{u} ⋙ sSetNormalizedMooreFunctor.{u, v} 𝔽
    let η := tcOSCNormalizedMooreToOmegaNatTrans 𝔽
    let ψ := tcOSCOmegaToNormalizedMooreChainMap 𝔽
    change F.map f ≫ ψ K₂ = ψ K₁ ≫ G.map f
    rw [← Category.id_comp (F.map f), ← tcOSCOmegaToNormalizedMoore_comp_app 𝔽 K₁,
      Category.assoc (ψ K₁), ← η.naturality f, Category.assoc, Category.assoc,
      tcOSCNormalizedMooreToOmega_comp_app 𝔽 K₂, Category.comp_id]

/-- Natural isomorphism `Ω ≅ N ∘ σ` identifying `tcOSCToWkRPC ⋙ omegaFunctor 𝔽` with
`tcOSCToSSet ⋙ sSetNormalizedMooreFunctor 𝔽` on `TcOSC`. -/
noncomputable def tcOSCOmegaIsoNormalizedMoore :
    tcOSCToWkRPC.{u} ⋙ omegaFunctor.{u, v} 𝔽 ≅
      tcOSCToSSet.{u} ⋙ sSetNormalizedMooreFunctor.{u, v} 𝔽 where
  hom := tcOSCOmegaToNormalizedMooreNatTrans 𝔽
  inv := tcOSCNormalizedMooreToOmegaNatTrans 𝔽
  hom_inv_id := by ext K : 2; exact tcOSCOmegaToNormalizedMoore_comp_app 𝔽 K
  inv_hom_id := by ext K : 2; exact tcOSCNormalizedMooreToOmega_comp_app 𝔽 K

/-- Natural isomorphism `(H_k ∘ Ω) ≅ (H_k ∘ N ∘ σ)` on `TcOSC` in every homology degree `k`. -/
noncomputable def tcOSCPathHomologyIsoMooreHomology (k : ℕ) :
    tcOSCToWkRPC.{u} ⋙ pathHomologyFunctor.{u, v} 𝔽 k ≅
      tcOSCToSSet.{u} ⋙ sSetMooreHomologyFunctor.{u, v} 𝔽 k :=
  Functor.isoWhiskerRight (tcOSCOmegaIsoNormalizedMoore.{u, v} 𝔽)
    (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k)

/-- Natural isomorphism `(H ∘ Ω) ≅ (H ∘ N ∘ σ)` of graded homology functors on `TcOSC`. -/
noncomputable def tcOSCGradedPathHomologyIsoMooreGradedHomology :
    tcOSCToWkRPC.{u} ⋙ gradedPathHomologyFunctor.{u, v} 𝔽 ≅
      tcOSCToSSet.{u} ⋙ sSetMooreGradedHomologyFunctor.{u, v} 𝔽 :=
  Functor.isoWhiskerRight (tcOSCOmegaIsoNormalizedMoore.{u, v} 𝔽)
    (HomologicalComplex.gradedHomologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ))

/-- Concrete degree-`0` normalized Moore homology dimension formula for the directed flag complex
of any digraph `G` with finitely many weakly connected components:
`finrank_𝔽 H_0(N(σ(dFl G))) = Fintype.card G.WCC`. -/
theorem finrank_sSetMooreHomology_zero_dFl {V : Type u} (G : Digraph V) [Fintype G.WCC] :
    Module.finrank 𝔽
        ((sSetMooreHomologyFunctor.{u, v} 𝔽 0).obj (tcOSCToSSet.{u}.obj ⟨V, dFl G⟩)) =
      Fintype.card G.WCC := by
  have heq := (((tcOSCPathHomologyIsoMooreHomology.{u, v} 𝔽 0).app ⟨V, dFl G⟩).toLinearEquiv).symm
  dsimp only [Functor.comp_obj] at heq
  rw [heq.finrank_eq]; exact finrank_dFl_homology_zero 𝔽 G

end ChainIso

end OmegaIsoNormalizedMoore

end Papers.arxiv_2411_04572
