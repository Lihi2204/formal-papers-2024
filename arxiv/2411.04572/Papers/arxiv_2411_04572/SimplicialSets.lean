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

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2411_04572.DigraphComplexes
public import Papers.arxiv_2411_04572.OSCHomotopy

/-!
# Simplicial Set Embedding, Cylinder Isomorphism, and Path Pairs of Sets

Formalization of Section 4.3 (combinatorial simplicial-set perspective) of Chaplin, Harrington, and
Tillmann (`arXiv:2411.04572v1`), proved under standard Lean axioms.

## Main declarations

- `ordinalOSC`, `ordinalTcObj`, `ordinalDigraph`, `dFl_ordinalDigraph`,
  `allowedPathComplex_ordinalDigraph`, `isTriangleCollapsingSimplicialMorphism_ordinalOSC_iff`,
  `OscSimplexCat`, `oscSimplexCatEquivSimplexCategory`.
- `tcOSCToSSet`, `ordinalTcHomEquiv`, `instFaithfulTcOSCToSSet`, `instFullTcOSCToSSet`.
- `binaryProductUniqueUpToUniqueIso`, `tcOSCToSSetOrdinalIsoStdSimplex`, `sSetCylFunctor`,
  `sysSSet`, `sysSSet_oneStep_iff_nonempty_homotopy`.
- `oscCylCompTcOSCToSSetIso`, `oscCylFunctor_ι₀_comp_tcOSCToSSet`,
  `oscCylFunctor_ι₁_comp_tcOSCToSSet`, `sysSSet_pullback_tcOSCToSSet`.
- `minimalPathComplex`, `minimalWkRPCObj`, `PathIndexingCat`, `PathSet`, `sSetToPathSet`,
  `PathSetPair`, `sSetToPathSetPair`, `allRegularPathComplex`, `wkRPCToPathSetPair`,
  `tcOSCToWkRPC_comp_wkRPCToPathSetPair_ne`.

## Source correspondence

- `ms.tex` (`arXiv:2411.04572v1`), Section 4.3 (`sec:sset`,
  lines 1212–1316 and 1326–1422): Definitions 4.12, 4.14, 4.16, 4.18, 4.22, Remarks 4.13 and 4.17,
  Lemmas 4.15 and 4.20, and Corollary 4.21.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

universe u v u₁ v₁

/-! ### Ordinals, ordinal digraphs, and the simplex category -/

/-- The top `n`-simplex `(0, 1, …, n)` on `Fin (n + 1)`. -/
@[expose] def ordinalTopSimplex (n : ℕ) : ElementaryPath (Fin (n + 1)) n := ⟨id⟩
@[simp, grind =] lemma ordinalTopSimplex_apply (n : ℕ) (i : Fin (n + 1)) :
    ordinalTopSimplex n i = i := rfl

/-- The `n`-th ordinal ordered simplicial complex `[n]` on `Fin (n + 1)` of strictly increasing
sequences. -/
@[expose] def ordinalOSC (n : ℕ) : OrderedSimplicialComplex (Fin (n + 1)) where
  simplices _ := {p | StrictMono p}
  isSimplicial hp := hp.injective
  singleton_mem _ a b hab :=
    absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm ▸ hab) (lt_irrefl _)
  deleteVertex_mem i hp := hp.comp (Fin.strictMono_succAbove i)
@[simp, grind =] theorem mem_ordinalOSC_simplices {n k : ℕ} {p : ElementaryPath (Fin (n + 1)) k} :
    p ∈ (ordinalOSC n).simplices k ↔ StrictMono p := .rfl
theorem ordinalTopSimplex_mem_ordinalOSC (n : ℕ) :
    ordinalTopSimplex n ∈ (ordinalOSC n).simplices n := strictMono_id
theorem ordinalOSC_eq_sInf (n : ℕ) :
    ordinalOSC n =
      sInf {K : OrderedSimplicialComplex (Fin (n + 1)) | ordinalTopSimplex n ∈ K.simplices n} :=
  le_antisymm (OrderedSimplicialComplex.le_sInf fun K hK _ p hp ↦
      K.mem_of_isFace hK ⟨OrderEmbedding.ofStrictMono p hp, ElementaryPath.ext fun _ ↦ rfl⟩)
    (OrderedSimplicialComplex.sInf_le (ordinalTopSimplex_mem_ordinalOSC n))

/-- The transitive tournament digraph `G_n` on `Fin (n + 1)` with an edge `i → j` iff `i < j`. -/
@[expose] def ordinalDigraph (n : ℕ) : Digraph (Fin (n + 1)) where Adj i j := i < j
@[simp, grind =] theorem ordinalDigraph_adj_iff {n : ℕ} {i j : Fin (n + 1)} :
    (ordinalDigraph n).Adj i j ↔ i < j := .rfl
theorem isLoopless_ordinalDigraph (n : ℕ) : (ordinalDigraph n).IsLoopless := lt_irrefl
theorem dFl_ordinalDigraph (n : ℕ) : dFl (ordinalDigraph n) = ordinalOSC n :=
  OrderedSimplicialComplex.ext fun _ _ ↦
    mem_dFl_simplices_of_isLoopless (isLoopless_ordinalDigraph n)
theorem allowedPathComplex_ordinalDigraph (n : ℕ) :
    allowedPathComplex (ordinalDigraph n) = (ordinalOSC n).toPathComplex :=
  PathComplex.ext fun _ _ ↦ Fin.strictMono_iff_lt_succ.symm
theorem isWeakDigraphMap_ordinalDigraph_iff {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} :
    IsWeakDigraphMap (ordinalDigraph m) (ordinalDigraph n) f ↔ Monotone f :=
  ⟨fun hf _ _ hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (hf h).elim le_of_eq le_of_lt,
    fun hf _ _ hab ↦ (eq_or_lt_of_le (hf hab.le)).imp id id⟩
theorem isTriangleCollapsingSimplicialMorphism_ordinalOSC_iff_isWeakDigraphMap {m n : ℕ}
    {f : Fin (m + 1) → Fin (n + 1)} :
    IsTriangleCollapsingSimplicialMorphism (ordinalOSC m) (ordinalOSC n) f ↔
      IsWeakDigraphMap (ordinalDigraph m) (ordinalDigraph n) f := by
  rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism,
    ← allowedPathComplex_ordinalDigraph, ← allowedPathComplex_ordinalDigraph,
    ← isWeakDigraphMap_iff_isWeakPathMorphism_allowedPathComplex]
theorem isTriangleCollapsingSimplicialMorphism_ordinalOSC_iff {m n : ℕ}
    {f : Fin (m + 1) → Fin (n + 1)} :
    IsTriangleCollapsingSimplicialMorphism (ordinalOSC m) (ordinalOSC n) f ↔ Monotone f :=
  isTriangleCollapsingSimplicialMorphism_ordinalOSC_iff_isWeakDigraphMap.trans
    isWeakDigraphMap_ordinalDigraph_iff

/-- Universe-lifted `n`-th ordinal ordered simplicial complex on `ULift.{u} (Fin (n + 1))`. -/
@[expose] def ordinalULiftOSC (n : ℕ) : OrderedSimplicialComplex (ULift.{u} (Fin (n + 1))) where
  simplices k := {p | p.map ULift.down ∈ (ordinalOSC n).simplices k}
  isSimplicial hp _ _ hab := hp.injective (congrArg ULift.down hab)
  singleton_mem v := (ordinalOSC n).singleton_mem v.down
  deleteVertex_mem i hp := (ordinalOSC n).deleteVertex_mem i hp
@[simp, grind =] theorem mem_ordinalULiftOSC_simplices {n k : ℕ}
    {p : ElementaryPath (ULift.{u} (Fin (n + 1))) k} :
    p ∈ (ordinalULiftOSC.{u} n).simplices k ↔ StrictMono (fun i ↦ (p i).down) := .rfl
/-- Bundled object `[n]` in `TcOSC.{u}`. -/
@[expose] def ordinalTcObj (n : ℕ) : TcOSC.{u} := ⟨ULift.{u} (Fin (n + 1)), ordinalULiftOSC.{u} n⟩
theorem isTriangleCollapsing_ordinalULiftOSC_iff {m : ℕ} {V : Type v}
    {K : OrderedSimplicialComplex V} {g : ULift.{u} (Fin (m + 1)) → V} :
    IsTriangleCollapsingSimplicialMorphism (ordinalULiftOSC.{u} m) K g ↔
      IsTriangleCollapsingSimplicialMorphism (ordinalOSC m) K (g ∘ ULift.up) := by
  rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism,
    ← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
  exact ⟨fun hg k p hp ↦ by simpa [ElementaryPath.map_comp] using hg k (p.map ULift.up) hp,
    fun hg k p hp ↦ (show p.map g = (p.map ULift.down).map (g ∘ ULift.up) from
      ElementaryPath.ext fun _ ↦ rfl) ▸ hg k (p.map ULift.down) hp⟩

/-- Equivalence between `ordinalTcObj n ⟶ K` in `TcOSC` and triangle-collapsing simplicial
morphisms `ordinalOSC n → K.complex`. -/
@[expose] def ordinalTcHomEquiv (n : ℕ) (K : TcOSC.{u}) :
    (ordinalTcObj.{u} n ⟶ K) ≃
      {f : Fin (n + 1) → K.V //
        IsTriangleCollapsingSimplicialMorphism (ordinalOSC n) K.complex f} where
  toFun g := ⟨g.toFun ∘ ULift.up,
    isTriangleCollapsing_ordinalULiftOSC_iff.mp g.isTriangleCollapsingSimplicialMorphism⟩
  invFun f := ⟨f.1 ∘ ULift.down, isTriangleCollapsing_ordinalULiftOSC_iff.mpr f.2⟩
  left_inv _ := TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
  right_inv _ := Subtype.ext rfl
@[simp, grind =] lemma ordinalTcHomEquiv_apply_coe (n : ℕ) (K : TcOSC.{u})
    (g : ordinalTcObj.{u} n ⟶ K) (i : Fin (n + 1)) :
    (ordinalTcHomEquiv n K g).1 i = g.toFun (ULift.up i) := rfl
@[simp, grind =] lemma ordinalTcHomEquiv_symm_toFun (n : ℕ) (K : TcOSC.{u})
    (f : {f : Fin (n + 1) → K.V //
      IsTriangleCollapsingSimplicialMorphism (ordinalOSC n) K.complex f})
    (x : ULift.{u} (Fin (n + 1))) : ((ordinalTcHomEquiv n K).symm f).toFun x = f.1 x.down := rfl

theorem isTriangleCollapsing_ordinalULiftOSC_iff_monotone {m n : ℕ}
    {g : ULift.{u} (Fin (m + 1)) → ULift.{u} (Fin (n + 1))} :
    IsTriangleCollapsingSimplicialMorphism (ordinalULiftOSC.{u} m) (ordinalULiftOSC.{u} n) g ↔
      Monotone (ULift.down ∘ g ∘ ULift.up) := by
  rw [isTriangleCollapsing_ordinalULiftOSC_iff,
    ← isTriangleCollapsingSimplicialMorphism_ordinalOSC_iff,
    ← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism,
    ← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
  exact ⟨fun hg k p hp ↦ (hg k p hp).imp (·.map ULift.down) fun h ↦ h,
    fun hg k p hp ↦ (hg k p hp).imp (·.map ULift.up) fun h ↦ h⟩

/-- Fully faithful embedding `SimplexCategory ⥤ TcOSC.{u}` sending `⦋n⦌` to `ordinalTcObj n`. -/
@[expose] def simplexCategoryToTcOSC : SimplexCategory ⥤ TcOSC.{u} where
  obj Δ := ordinalTcObj.{u} Δ.len
  map θ := ⟨fun x ↦ ULift.up (θ.toOrderHom x.down),
    isTriangleCollapsing_ordinalULiftOSC_iff_monotone.mpr θ.toOrderHom.monotone⟩
  map_id _ := TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
  map_comp _ _ := TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
lemma simplexCategoryToTcOSC_obj (Δ : SimplexCategory) :
    simplexCategoryToTcOSC.{u}.obj Δ = ordinalTcObj.{u} Δ.len := rfl
@[simp, grind =] lemma simplexCategoryToTcOSC_map_toFun {Δ₁ Δ₂ : SimplexCategory} (θ : Δ₁ ⟶ Δ₂)
    (x : ULift.{u} (Fin (Δ₁.len + 1))) :
    (simplexCategoryToTcOSC.{u}.map θ).toFun x = ULift.up (θ.toOrderHom x.down) := rfl

/-- Equivalence between `SimplexCategory` morphisms and `TcOSC` morphisms on ordinals. -/
@[expose] def simplexCategoryHomEquivOrdinalTcHom (Δ₁ Δ₂ : SimplexCategory) :
    (Δ₁ ⟶ Δ₂) ≃ (ordinalTcObj.{u} Δ₁.len ⟶ ordinalTcObj.{u} Δ₂.len) where
  toFun θ := simplexCategoryToTcOSC.{u}.map θ
  invFun g := SimplexCategory.Hom.mk ⟨ULift.down ∘ g.toFun ∘ ULift.up,
    isTriangleCollapsing_ordinalULiftOSC_iff_monotone.mp g.isTriangleCollapsingSimplicialMorphism⟩
  left_inv _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  right_inv _ := TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
instance instFaithfulSimplexCategoryToTcOSC : simplexCategoryToTcOSC.{u}.Faithful where
  map_injective {Δ₁ Δ₂} _ _ h := (simplexCategoryHomEquivOrdinalTcHom.{u} Δ₁ Δ₂).injective h
instance instFullSimplexCategoryToTcOSC : simplexCategoryToTcOSC.{u}.Full where
  map_surjective {Δ₁ Δ₂} g := ⟨(simplexCategoryHomEquivOrdinalTcHom.{u} Δ₁ Δ₂).symm g,
    (simplexCategoryHomEquivOrdinalTcHom.{u} Δ₁ Δ₂).apply_symm_apply g⟩

/-- Object predicate identifying the ordinal complexes inside `TcOSC.{u}`. -/
@[expose] def isOrdinalTcObj : ObjectProperty TcOSC.{u} := fun X ↦ ∃ n : ℕ, X = ordinalTcObj.{u} n
/-- The full subcategory of `TcOSC.{u}` spanned by the ordinals `{[n]}_{n ≥ 0}`. -/
abbrev OscSimplexCat : Type (u + 1) := isOrdinalTcObj.{u}.FullSubcategory
/-- Full subcategory inclusion functor `OscSimplexCat ⥤ TcOSC`. -/
abbrev oscSimplexCatInclusion : OscSimplexCat.{u} ⥤ TcOSC.{u} := isOrdinalTcObj.{u}.ι
/-- Canonical lift of `simplexCategoryToTcOSC` into `OscSimplexCat`. -/
@[expose] def simplexCategoryToOscSimplexCat : SimplexCategory ⥤ OscSimplexCat.{u} :=
  isOrdinalTcObj.{u}.lift simplexCategoryToTcOSC.{u} (fun Δ ↦ ⟨Δ.len, rfl⟩)
instance instFaithfulSimplexCategoryToOscSimplexCat :
    simplexCategoryToOscSimplexCat.{u}.Faithful :=
  Functor.Faithful.of_comp_iso (isOrdinalTcObj.{u}.liftCompιIso _ _)
instance instFullSimplexCategoryToOscSimplexCat : simplexCategoryToOscSimplexCat.{u}.Full :=
  Functor.Full.of_comp_faithful_iso (isOrdinalTcObj.{u}.liftCompιIso _ _)
instance instEssSurjSimplexCategoryToOscSimplexCat :
    simplexCategoryToOscSimplexCat.{u}.EssSurj where
  mem_essImage X := let ⟨n, hn⟩ := X.property
    ⟨⦋n⦌, ⟨eqToIso (ObjectProperty.FullSubcategory.ext hn.symm)⟩⟩
instance instIsEquivalenceSimplexCategoryToOscSimplexCat :
    simplexCategoryToOscSimplexCat.{u}.IsEquivalence where
/-- Categorical equivalence between `OscSimplexCat` and Mathlib's `SimplexCategory`. -/
noncomputable def oscSimplexCatEquivSimplexCategory : OscSimplexCat.{u} ≌ SimplexCategory :=
  simplexCategoryToOscSimplexCat.{u}.asEquivalence.symm

/-! ### Restricted Yoneda embedding `TcOSC ⥤ SSet` -/

/-- Restricted Yoneda embedding `σ : TcOSC ⥤ SSet` sending `K` to `Δ ↦ Hom_{TcOSC}([Δ], K)`. -/
@[expose] def tcOSCToSSet : TcOSC.{u} ⥤ SSet.{u} where
  obj K := simplexCategoryToTcOSC.{u}.op ⋙ yoneda.obj K
  map f := Functor.whiskerLeft simplexCategoryToTcOSC.{u}.op (yoneda.map f)
lemma tcOSCToSSet_obj_obj (K : TcOSC.{u}) (Δ : SimplexCategoryᵒᵖ) :
    (tcOSCToSSet.{u}.obj K).obj Δ = (ordinalTcObj.{u} Δ.unop.len ⟶ K) := rfl
@[simp, grind =] lemma tcOSCToSSet_obj_map_apply (K : TcOSC.{u}) {Δ₁ Δ₂ : SimplexCategoryᵒᵖ}
    (θ : Δ₁ ⟶ Δ₂) (g : (tcOSCToSSet.{u}.obj K).obj Δ₁) :
    (tcOSCToSSet.{u}.obj K).map θ g = simplexCategoryToTcOSC.{u}.map θ.unop ≫ g := rfl
@[simp, grind =] lemma tcOSCToSSet_map_app_apply {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂)
    (Δ : SimplexCategoryᵒᵖ) (g : (tcOSCToSSet.{u}.obj K₁).obj Δ) :
    (tcOSCToSSet.{u}.map f).app Δ g = g ≫ f := rfl
@[simp] lemma tcOSCToSSet_δ_toFun (K : TcOSC.{u}) {n : ℕ} (i : Fin (n + 2))
    (g : (tcOSCToSSet.{u}.obj K) _⦋n + 1⦌) (j : Fin (n + 1)) :
    TcOSC.Hom.toFun ((tcOSCToSSet.{u}.obj K).δ i g) (ULift.up j) =
      TcOSC.Hom.toFun g (ULift.up (i.succAbove j)) := rfl
@[simp] lemma tcOSCToSSet_σ_toFun (K : TcOSC.{u}) {n : ℕ} (i : Fin (n + 1))
    (g : (tcOSCToSSet.{u}.obj K) _⦋n⦌) (j : Fin (n + 2)) :
    TcOSC.Hom.toFun ((tcOSCToSSet.{u}.obj K).σ i g) (ULift.up j) =
      TcOSC.Hom.toFun g (ULift.up (i.predAbove j)) := rfl

private lemma isTriangleCollapsingSimplicialMorphism_const {V₁ : Type u} {V₂ : Type v}
    (K₁ : OrderedSimplicialComplex V₁) (K₂ : OrderedSimplicialComplex V₂) (v : V₂) :
    IsTriangleCollapsingSimplicialMorphism K₁ K₂ (fun _ ↦ v) :=
  isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mp fun k _ _ ↦
    match k with | 0 => .inr (K₂.zero_mem _) | m + 1 => .inl ⟨0, Nat.le_add_left 1 m, rfl⟩
private lemma simplexHom_of_simplex (K : TcOSC.{u}) {k : ℕ} {p : ElementaryPath K.V k}
    (hp : p ∈ K.complex.simplices k) :
    IsStrongSimplicialMorphism (ordinalULiftOSC.{u} k) K.complex (fun x ↦ p x.down) :=
  fun _ q hq ↦ K.complex.mem_of_isFace hp
    ⟨OrderEmbedding.ofStrictMono (fun i ↦ (q i).down) hq, ElementaryPath.ext fun _ ↦ rfl⟩

instance instFaithfulTcOSCToSSet : tcOSCToSSet.{u}.Faithful where
  map_injective {K₁ K₂} _ _ h := TcOSC.Hom.ext (funext fun v ↦ by
    let gv : ordinalTcObj.{u} 0 ⟶ K₁ :=
      ⟨fun _ ↦ v, isTriangleCollapsingSimplicialMorphism_const _ K₁.complex v⟩
    exact congrArg (fun g : ordinalTcObj.{u} 0 ⟶ K₂ ↦ g.toFun (ULift.up 0))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) gv))

instance instFullTcOSCToSSet : tcOSCToSSet.{u}.Full where
  map_surjective {K₁ K₂} η := by
    let vHom (v : K₁.V) : ordinalTcObj.{u} 0 ⟶ K₁ :=
      ⟨fun _ ↦ v, isTriangleCollapsingSimplicialMorphism_const _ K₁.complex v⟩
    let fFun (v : K₁.V) : K₂.V := (η.app (op ⦋0⦌) (vHom v)).toFun (ULift.up 0)
    have hnat (Δ : SimplexCategoryᵒᵖ) (g : ordinalTcObj.{u} Δ.unop.len ⟶ K₁)
        (x : ULift.{u} (Fin (Δ.unop.len + 1))) : (η.app Δ g).toFun x = fFun (g.toFun x) := by
      rcases x with ⟨i⟩; let ι : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ.unop i
      have harg : (tcOSCToSSet.{u}.obj K₁).map ι.op g = vHom (g.toFun (ULift.up i)) :=
        TcOSC.Hom.ext (funext fun ⟨j⟩ ↦ by rw [Fin.eq_zero j]; rfl)
      exact congrArg (fun q : ordinalTcObj.{u} 0 ⟶ K₂ ↦ q.toFun (ULift.up 0))
        ((NatTrans.naturality_apply η ι.op g).symm.trans (congrArg (η.app (op ⦋0⦌)) harg))
    have htc : IsTriangleCollapsingSimplicialMorphism K₁.complex K₂.complex fFun := by
      rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
      intro k p hp
      let gp : ordinalTcObj.{u} k ⟶ K₁ :=
        ⟨fun x ↦ p x.down, (simplexHom_of_simplex K₁ hp).isTriangleCollapsingSimplicialMorphism⟩
      have hgp := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
        (isTriangleCollapsing_ordinalULiftOSC_iff.mp
          (η.app (op ⦋k⦌) gp).isTriangleCollapsingSimplicialMorphism)
      exact (ElementaryPath.ext fun i ↦ hnat (op ⦋k⦌) gp (ULift.up i) :
          (ordinalTopSimplex k).map ((η.app (op ⦋k⦌) gp).toFun ∘ ULift.up) = p.map fFun) ▸
        hgp k (ordinalTopSimplex k) (ordinalTopSimplex_mem_ordinalOSC k)
    exact ⟨⟨fFun, htc⟩, SSet.hom_ext fun Δ ↦ by
      ext g; exact TcOSC.Hom.ext (funext fun x ↦ (hnat Δ g x).symm)⟩

/-! ### Categorical binary products, standard simplices, and simplicial left homotopies -/

/-- Canonical isomorphism between the apexes of any two binary product cones in a category. -/
def binaryProductUniqueIso {C : Type u₁} [Category.{v₁} C] {G H : C}
    {s₁ s₂ : Limits.BinaryFan G H} (h₁ : Limits.IsLimit s₁) (h₂ : Limits.IsLimit s₂) :
    s₁.pt ≅ s₂.pt := h₁.conePointUniqueUpToIso h₂
theorem binaryProductUniqueUpToUniqueIso {C : Type u₁} [Category.{v₁} C] {G H : C}
    {s₁ s₂ : Limits.BinaryFan G H} (h₁ : Limits.IsLimit s₁) (h₂ : Limits.IsLimit s₂) :
    ∃! e : s₁.pt ≅ s₂.pt, e.hom ≫ s₂.fst = s₁.fst ∧ e.hom ≫ s₂.snd = s₁.snd :=
  ⟨binaryProductUniqueIso h₁ h₂,
    ⟨h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨.left⟩,
      h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨.right⟩⟩,
    fun _ ⟨he₁, he₂⟩ ↦ Iso.ext (Limits.BinaryFan.IsLimit.hom_ext h₂
      (he₁.trans (h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨.left⟩).symm)
      (he₂.trans (h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨.right⟩).symm))⟩

/-- Natural isomorphism identifying `simplexCategoryToTcOSC ⋙ tcOSCToSSet` with
`SSet.stdSimplex`. -/
def simplexCategoryCompTcOSCToSSetIsoStdSimplex :
    simplexCategoryToTcOSC.{u} ⋙ tcOSCToSSet.{u} ≅ SSet.stdSimplex.{u} where
  hom :=
    { app Δ := { app m := ↾fun g ↦ SSet.stdSimplex.objEquiv.symm
                   ((simplexCategoryHomEquivOrdinalTcHom.{u} m.unop Δ).symm g)
                 naturality _ _ _ := by
                   ext _; exact SSet.stdSimplex.objEquiv.injective
                     (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) }
      naturality _ _ _ := SSet.hom_ext fun _ ↦ by
        ext _; exact SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) }
  inv :=
    { app Δ := { app m := ↾fun α ↦
                   simplexCategoryHomEquivOrdinalTcHom.{u} m.unop Δ (SSet.stdSimplex.objEquiv α)
                 naturality _ _ _ := by ext _; exact TcOSC.Hom.ext rfl }
      naturality _ _ _ := SSet.hom_ext fun _ ↦ by ext _; exact TcOSC.Hom.ext rfl }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ by
    ext _; exact TcOSC.Hom.ext (funext fun ⟨_⟩ ↦ rfl))
  inv_hom_id := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ by
    ext _; exact SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
/-- Canonical isomorphism `σ([n]) ≅ Δ[n]` in `SSet.{u}` for every `n : ℕ`. -/
def tcOSCToSSetOrdinalIsoStdSimplex (n : ℕ) :
    tcOSCToSSet.{u}.obj (ordinalTcObj.{u} n) ≅ SSet.stdSimplex.{u}.obj (SimplexCategory.mk n) :=
  simplexCategoryCompTcOSCToSSetIsoStdSimplex.{u}.app ⦋n⦌

/-- Cartesian cylinder functor `X ↦ X ⊗ Δ[1]` on `SSet.{u}` with inclusions `SSet.ι₀`, `SSet.ι₁`
and projection `CartesianMonoidalCategory.fst`. -/
@[expose] noncomputable def sSetCylFunctor : CylinderFunctor SSet.{u} where
  cyl := { obj X := X ⊗ Δ[1], map f := f ▷ Δ[1]
           map_id X := id_whiskerRight X Δ[1], map_comp f g := comp_whiskerRight f g Δ[1] }
  ι₀ := { app _ := SSet.ι₀, naturality _ _ f := (SSet.ι₀_comp f).symm }
  ι₁ := { app _ := SSet.ι₁, naturality _ _ f := (SSet.ι₁_comp f).symm }
  ρ := { app X := fst X Δ[1], naturality _ _ f := whiskerRight_fst f Δ[1] }
  ι₀_ρ := NatTrans.ext (funext fun X ↦ SSet.ι₀_fst X)
  ι₁_ρ := NatTrans.ext (funext fun X ↦ SSet.ι₁_fst X)
/-- Isomorphism `Cyl(S) ≅ S ⊗ σ([1])` identifying `X ⊗ Δ[1]` with the product against `σ([1])`. -/
noncomputable def sSetCylObjIsoProdOrdinalOne (S : SSet.{u}) :
    sSetCylFunctor.{u}.cyl.obj S ≅ S ⊗ tcOSCToSSet.{u}.obj (ordinalTcObj.{u} 1) :=
  whiskerLeftIso S (tcOSCToSSetOrdinalIsoStdSimplex.{u} 1).symm
/-- System of one-step left homotopies on `SSet.{u}` induced by `sSetCylFunctor`. -/
@[expose] noncomputable def sysSSet : OneStepSystem SSet.{u} := sSetCylFunctor.{u}.toOneStepSystem

/-- Equivalence between `sSetCylFunctor` one-step homotopies and Mathlib's `SSet.Homotopy`. -/
noncomputable def sSetOneStepHomotopyEquiv {X Y : SSet.{u}} (f g : X ⟶ Y) :
    {F : X ⊗ Δ[1] ⟶ Y // sSetCylFunctor.{u}.IsOneStepHomotopy f g F} ≃ SSet.Homotopy f g where
  toFun F := { h := F.1, h₀ := F.2.1, h₁ := F.2.2
               rel := SSet.hom_ext fun _ ↦ by ext z; exact False.elim z.1.2 }
  invFun H := ⟨H.h, H.h₀, H.h₁⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := SSet.RelativeMorphism.Homotopy.ext rfl
theorem sysSSet_oneStep_iff_nonempty_homotopy {X Y : SSet.{u}} (f g : X ⟶ Y) :
    sysSSet.{u}.OneStep f g ↔ Nonempty (SSet.Homotopy f g) :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨sSetOneStepHomotopyEquiv f g ⟨F, hF⟩⟩,
    fun ⟨H⟩ ↦ ⟨((sSetOneStepHomotopyEquiv f g).symm H).1,
      ((sSetOneStepHomotopyEquiv f g).symm H).2⟩⟩

/-! ### Cylinder compatibility and pullback of one-step homotopies -/

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 :=
  Fin.ext (by have := x.isLt; have := Fin.val_ne_of_ne h; omega)
private lemma fin2_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 :=
  Fin.ext (by have := x.isLt; have := Fin.val_ne_of_ne h; omega)

private lemma monotone_snd_of_mem_oscCyl_aux {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {q : ElementaryPath (V × Fin 2) k} (hq : q ∈ (oscCyl K).simplices k) :
    Monotone (fun m : Fin (k + 1) ↦ (q m).2) := fun a b hab ↦ by
  have hab' : a.1 ≤ b.1 := hab
  rcases mem_oscCyl_iff.mp hq with hcyl | ⟨_, _, i, rfl⟩
  · cases hcyl with
    | left _ | right _ => exact le_rfl
    | @step _ _ _ i =>
      dsimp only [ElementaryPath.cylStep_apply]
      by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1 <;> simp [ha, hb]; omega
  · dsimp only [ElementaryPath.cylJump_apply]
    by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1 <;> simp [ha, hb]; omega

theorem isTriangleCollapsingSimplicialMorphism_snd_oscCyl {V : Type u}
    (K : OrderedSimplicialComplex V) :
    IsTriangleCollapsingSimplicialMorphism (oscCyl K) (ordinalOSC 1) Prod.snd := by
  rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
  intro k q hq
  by_cases hreg : (q.map Prod.snd).IsRegular
  · exact .inr (Fin.strictMono_iff_lt_succ.mpr fun i ↦ lt_of_le_of_ne
      (monotone_snd_of_mem_oscCyl_aux (K := K) hq Fin.castSucc_lt_succ.le)
      (ElementaryPath.isRegular_iff_forall_fin.mp hreg i))
  · exact .inl (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)
/-- Second-coordinate projection morphism `overline{Cyl(K)} ⟶ [1]` in `TcOSC`. -/
@[expose] def oscCylProjOrdinalOne (K : TcOSC.{u}) :
    oscCylFunctor.{u}.cyl.obj K ⟶ ordinalTcObj.{u} 1 where
  toFun x := ULift.up x.2
  isTriangleCollapsingSimplicialMorphism :=
    isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mp
      fun k q hq ↦ (isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
        (isTriangleCollapsingSimplicialMorphism_snd_oscCyl K.complex) k q hq).imp
          (·.map ULift.up) fun h ↦ h

private lemma exists_fin_cutoff_of_monotone_fin2 {k : ℕ} {β : Fin (k + 1) → Fin 2}
    (hβ : Monotone β) (h0 : β 0 = 0) (h1 : β (Fin.last k) = 1) :
    ∃ i : Fin k, ∀ j : Fin (k + 1), β j = if j.1 ≤ i.1 then 0 else 1 := by
  induction k with
  | zero => exact absurd (h0.symm.trans h1) Fin.zero_ne_one
  | succ l ih =>
    by_cases hb1 : β 1 = 1
    · refine ⟨0, fun j ↦ Fin.cases (by simp [h0]) (fun j' ↦ ?_) j⟩
      have hge : (β 1).1 ≤ (β j'.succ).1 :=
        hβ (Fin.le_def.mpr (Nat.succ_le_succ (Nat.zero_le j'.1)))
      rw [hb1] at hge; have := (β j'.succ).isLt
      simpa using Fin.ext (by dsimp at hge ⊢; omega)
    · obtain ⟨i', hi'⟩ := ih (hβ.comp Fin.strictMono_succ.monotone) (fin2_eq_zero_of_ne_one hb1) h1
      exact ⟨i'.succ, fun j ↦ Fin.cases (by simp [h0])
        (fun j' ↦ by simpa [Fin.val_succ, Nat.succ_le_succ_iff] using hi' j') j⟩

private lemma isStrongSimplicialMorphism_graph_oscCyl {n : ℕ} {α : Fin (n + 1) → Fin 2}
    (hα : Monotone α) :
    IsStrongSimplicialMorphism (ordinalOSC n) (oscCyl (ordinalOSC n)) (fun i ↦ (i, α i)) := by
  intro k r hr; let β (j : Fin (k + 1)) : Fin 2 := α (r j)
  have hβ : Monotone β := hα.comp hr.monotone
  by_cases hβ0 : β (Fin.last k) = 0
  · have hall0 (j : Fin (k + 1)) : β j = 0 :=
      le_antisymm (hβ0 ▸ hβ (Fin.le_last j)) (Fin.zero_le _)
    exact (ElementaryPath.ext fun j ↦ Prod.ext rfl (hall0 j) :
        r.map (fun i ↦ (i, α i)) = r.cylLeft) ▸ cylLeft_mem_oscCyl_iff.mpr hr
  · by_cases hβ1 : β 0 = 1
    · have hall1 (j : Fin (k + 1)) : β j = 1 :=
        le_antisymm (Fin.le_last _) (hβ1 ▸ hβ (Fin.zero_le j))
      exact (ElementaryPath.ext fun j ↦ Prod.ext rfl (hall1 j) :
          r.map (fun i ↦ (i, α i)) = r.cylRight) ▸ cylRight_mem_oscCyl_iff.mpr hr
    · obtain ⟨i, hi⟩ := exists_fin_cutoff_of_monotone_fin2 hβ
        (fin2_eq_zero_of_ne_one hβ1) (fin2_eq_one_of_ne_zero hβ0)
      exact (ElementaryPath.ext fun j ↦ Prod.ext rfl (hi j) :
          r.map (fun i ↦ (i, α i)) = r.cylJump i) ▸ cylJump_mem_oscCyl hr i

theorem isTriangleCollapsingSimplicialMorphism_prodMk_oscCyl {V : Type u}
    {K : OrderedSimplicialComplex V} {n : ℕ} {f : Fin (n + 1) → V} {α : Fin (n + 1) → Fin 2}
    (hf : IsTriangleCollapsingSimplicialMorphism (ordinalOSC n) K f) (hα : Monotone α) :
    IsTriangleCollapsingSimplicialMorphism (ordinalOSC n) (oscCyl K) (fun i ↦ (f i, α i)) :=
  hf.oscCyl.comp
    (isStrongSimplicialMorphism_graph_oscCyl hα).isTriangleCollapsingSimplicialMorphism

/-- Natural isomorphism `σ(overline{Cyl(K)}) ≅ Cyl(σ(K))` between
`oscCylFunctor.cyl ⋙ tcOSCToSSet` and `tcOSCToSSet ⋙ sSetCylFunctor.cyl`. -/
noncomputable def oscCylCompTcOSCToSSetIso :
    oscCylFunctor.{u}.cyl ⋙ tcOSCToSSet.{u} ≅ tcOSCToSSet.{u} ⋙ sSetCylFunctor.{u}.cyl where
  hom := { app K := { app Δ := ↾fun q ↦ (q ≫ oscCylFunctor.ρ.app K,
                        SSet.stdSimplex.objMk ⟨fun i ↦ (q.toFun (ULift.up i)).2,
                          ((simplexCategoryHomEquivOrdinalTcHom.{u} Δ.unop ⦋1⦌).symm
                            (q ≫ oscCylProjOrdinalOne K)).toOrderHom.monotone⟩)
                      naturality _ _ _ := by
                        ext _; exact Prod.ext (TcOSC.Hom.ext rfl)
                          (SSet.stdSimplex.objEquiv.injective
                            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))) }
           naturality _ _ _ := SSet.hom_ext fun _ ↦ by
             ext _; exact Prod.ext (TcOSC.Hom.ext rfl) (SSet.stdSimplex.objEquiv.injective
               (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))) }
  inv := { app K := { app _ := ↾fun z ↦ ⟨fun x ↦
                        (z.1.toFun x, (SSet.stdSimplex.objEquiv z.2).toOrderHom x.down),
                        isTriangleCollapsing_ordinalULiftOSC_iff.mpr
                          (isTriangleCollapsingSimplicialMorphism_prodMk_oscCyl
                            (ordinalTcHomEquiv _ K z.1).2
                            (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone)⟩
                      naturality _ _ _ := by ext _; exact TcOSC.Hom.ext rfl }
           naturality _ _ _ := SSet.hom_ext fun _ ↦ by ext _; exact TcOSC.Hom.ext rfl }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ by
    ext _; exact TcOSC.Hom.ext (funext fun _ ↦ Prod.ext rfl rfl))
  inv_hom_id := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ by
    ext _; exact Prod.ext (TcOSC.Hom.ext rfl)
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))

theorem oscCylFunctor_ι₀_comp_tcOSCToSSet (K : TcOSC.{u}) :
    tcOSCToSSet.{u}.map (oscCylFunctor.ι₀.app K) ≫ oscCylCompTcOSCToSSetIso.{u}.hom.app K =
      sSetCylFunctor.{u}.ι₀.app (tcOSCToSSet.{u}.obj K) := by
  have _ := K.complex
  exact SSet.hom_ext fun _ ↦ by
    ext _; exact Prod.ext (TcOSC.Hom.ext rfl) (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
theorem oscCylFunctor_ι₁_comp_tcOSCToSSet (K : TcOSC.{u}) :
    tcOSCToSSet.{u}.map (oscCylFunctor.ι₁.app K) ≫ oscCylCompTcOSCToSSetIso.{u}.hom.app K =
      sSetCylFunctor.{u}.ι₁.app (tcOSCToSSet.{u}.obj K) := by
  have _ := K.complex
  exact SSet.hom_ext fun _ ↦ by
    ext _; exact Prod.ext (TcOSC.Hom.ext rfl) (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
theorem whiskerRight_oscCylFunctor_ι₀_comp_hom :
    Functor.whiskerRight oscCylFunctor.{u}.ι₀ tcOSCToSSet.{u} ≫ oscCylCompTcOSCToSSetIso.{u}.hom =
      Functor.whiskerLeft tcOSCToSSet.{u} sSetCylFunctor.{u}.ι₀ :=
  NatTrans.ext (funext oscCylFunctor_ι₀_comp_tcOSCToSSet)
theorem whiskerRight_oscCylFunctor_ι₁_comp_hom :
    Functor.whiskerRight oscCylFunctor.{u}.ι₁ tcOSCToSSet.{u} ≫ oscCylCompTcOSCToSSetIso.{u}.hom =
      Functor.whiskerLeft tcOSCToSSet.{u} sSetCylFunctor.{u}.ι₁ :=
  NatTrans.ext (funext oscCylFunctor_ι₁_comp_tcOSCToSSet)

theorem isOneStepHomotopy_tcOSCToSSet {K₁ K₂ : TcOSC.{u}} {f g : K₁ ⟶ K₂}
    {F : oscCylFunctor.{u}.cyl.obj K₁ ⟶ K₂} (hF : oscCylFunctor.IsOneStepHomotopy f g F) :
    sSetCylFunctor.{u}.IsOneStepHomotopy (tcOSCToSSet.map f) (tcOSCToSSet.map g)
      (oscCylCompTcOSCToSSetIso.{u}.inv.app K₁ ≫ tcOSCToSSet.map F) :=
  ⟨by rw [← oscCylFunctor_ι₀_comp_tcOSCToSSet, Category.assoc, Iso.hom_inv_id_app_assoc,
        ← Functor.map_comp, hF.1],
   by rw [← oscCylFunctor_ι₁_comp_tcOSCToSSet, Category.assoc, Iso.hom_inv_id_app_assoc,
        ← Functor.map_comp, hF.2]⟩
theorem isOneStepHomotopy_preimage_tcOSCToSSet {K₁ K₂ : TcOSC.{u}} {f g : K₁ ⟶ K₂}
    {F : sSetCylFunctor.{u}.cyl.obj (tcOSCToSSet.{u}.obj K₁) ⟶ tcOSCToSSet.{u}.obj K₂}
    (hF : sSetCylFunctor.{u}.IsOneStepHomotopy (tcOSCToSSet.map f) (tcOSCToSSet.map g) F) :
    oscCylFunctor.{u}.IsOneStepHomotopy f g
      (tcOSCToSSet.{u}.preimage (oscCylCompTcOSCToSSetIso.{u}.hom.app K₁ ≫ F)) :=
  ⟨tcOSCToSSet.{u}.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc,
        oscCylFunctor_ι₀_comp_tcOSCToSSet, hF.1]),
   tcOSCToSSet.{u}.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc,
        oscCylFunctor_ι₁_comp_tcOSCToSSet, hF.2])⟩

/-- Pulling back `sysSSet` along `tcOSCToSSet` recovers `sysTcOSC`. -/
theorem sysSSet_pullback_tcOSCToSSet :
    sysSSet.{u}.pullback tcOSCToSSet.{u} = sysTcOSC.{u} := by
  apply OneStepSystem.ext_oneStep; intro K₁ K₂ f g
  have h1 : (sysSSet.{u}.pullback tcOSCToSSet.{u}).OneStep f g ↔
      sSetCylFunctor.{u}.toOneStepSystem.OneStep (tcOSCToSSet.map f) (tcOSCToSSet.map g) :=
    OneStepSystem.pullback_oneStep_iff_of_refl (fun ⦃_ _⦄ ↦ sSetCylFunctor.oneStep_refl)
  rw [h1, CylinderFunctor.toOneStepSystem_oneStep_iff]
  change (∃ F, _) ↔ ∃ F, oscCylFunctor.IsOneStepHomotopy f g F
  exact ⟨fun ⟨_, hF⟩ ↦ ⟨_, isOneStepHomotopy_preimage_tcOSCToSSet hF⟩,
    fun ⟨_, hF⟩ ↦ ⟨_, isOneStepHomotopy_tcOSCToSSet hF⟩⟩
theorem tcOSCToSSet_homotopic_iff {K₁ K₂ : TcOSC.{u}} {f g : K₁ ⟶ K₂} :
    sysTcOSC.{u}.Homotopic f g ↔
      sysSSet.{u}.Homotopic (tcOSCToSSet.{u}.map f) (tcOSCToSSet.{u}.map g) := by
  rw [← sysSSet_pullback_tcOSCToSSet, OneStepSystem.pullback_homotopic_iff_of_full]
theorem tcOSCToSSet_objHomotopyEquiv_iff {K₁ K₂ : TcOSC.{u}} :
    sysTcOSC.{u}.ObjHomotopyEquiv K₁ K₂ ↔
      sysSSet.{u}.ObjHomotopyEquiv (tcOSCToSSet.{u}.obj K₁) (tcOSCToSSet.{u}.obj K₂) := by
  rw [← sysSSet_pullback_tcOSCToSSet, OneStepSystem.pullback_objHomotopyEquiv_iff_of_full]

/-! ### Path sets, path pairs of sets, and comparison of embeddings -/

/-- The minimal path complex `P_n` on `Fin (n + 1)` containing the top path `0 … n`. -/
@[expose] def minimalPathComplex (n : ℕ) : PathComplex (Fin (n + 1)) where
  paths _ := {p | p.IsSubpath (ordinalTopSimplex n)}
  singleton_mem v := ⟨v.1, by omega, fun i ↦ Fin.ext (by rw [Fin.eq_zero i]; simp)⟩
  dropFirst_mem hp := (ElementaryPath.dropFirst_isSubpath _).trans hp
  dropLast_mem hp := (ElementaryPath.dropLast_isSubpath _).trans hp
@[simp, grind =] theorem mem_minimalPathComplex_paths {n k : ℕ}
    {p : ElementaryPath (Fin (n + 1)) k} :
    p ∈ (minimalPathComplex n).paths k ↔ p.IsSubpath (ordinalTopSimplex n) := .rfl
theorem mem_minimalPathComplex_iff_succ_eq {n k : ℕ} {p : ElementaryPath (Fin (n + 1)) k} :
    p ∈ (minimalPathComplex n).paths k ↔ ∀ i : Fin k, (p i.succ).1 = (p i.castSucc).1 + 1 := by
  refine ⟨fun ⟨d, _, hp⟩ i ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg Fin.val (hp i.succ); have h0 := congrArg Fin.val (hp i.castSucc)
    simp only [ordinalTopSimplex_apply, Fin.val_succ, Fin.val_castSucc] at h1 h0; omega
  · have hval : ∀ j : Fin (k + 1), (p j).1 = (p 0).1 + j.1 := fun ⟨m, hm⟩ ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (p ⟨m + 1, hm⟩).1 = (p ⟨m, by omega⟩).1 + 1 := h ⟨m, by omega⟩
        have hprev := ih (by omega); dsimp at hprev ⊢; omega
    have hlast := hval (Fin.last k); have := (p (Fin.last k)).isLt
    exact ⟨(p 0).1, by simp only [Fin.val_last] at hlast; omega, fun j ↦ Fin.ext (hval j)⟩
theorem ordinalTopSimplex_mem_minimalPathComplex (n : ℕ) :
    ordinalTopSimplex n ∈ (minimalPathComplex n).paths n := ElementaryPath.isSubpath_refl _
@[simp] theorem minimalPathComplex_le_iff {n : ℕ} {P : PathComplex (Fin (n + 1))} :
    minimalPathComplex n ≤ P ↔ ordinalTopSimplex n ∈ P.paths n :=
  ⟨fun h ↦ h n _ (ordinalTopSimplex_mem_minimalPathComplex n),
    fun htop _ _ hp ↦ P.mem_of_isSubpath htop hp⟩
theorem minimalPathComplex_le_ordinalOSC (n : ℕ) :
    minimalPathComplex n ≤ (ordinalOSC n).toPathComplex :=
  minimalPathComplex_le_iff.mpr (ordinalTopSimplex_mem_ordinalOSC n)
theorem isRegular_minimalPathComplex (n : ℕ) : (minimalPathComplex n).IsRegular :=
  PathComplex.IsRegular.mono (minimalPathComplex_le_ordinalOSC n)
    (ordinalOSC n).isRegular_toPathComplex
theorem monotone_of_isWeakPathMorphism_minimalPathComplex {m n : ℕ}
    {f : Fin (m + 1) → Fin (n + 1)}
    (hf : IsWeakPathMorphism (minimalPathComplex m) (minimalPathComplex n) f) : Monotone f := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  have hmem : ElementaryPath.pair i.castSucc i.succ ∈ (minimalPathComplex m).paths 1 :=
    mem_minimalPathComplex_iff_succ_eq.mpr fun j ↦ by rw [Fin.eq_zero j]; rfl
  rcases hf 1 _ hmem with hirr | hsub
  · exact le_of_eq (ElementaryPath.isIrregular_pair_iff.mp (ElementaryPath.map_pair _ _ _ ▸ hirr))
  · have hstep : (f i.succ).1 = (f i.castSucc).1 + 1 :=
      (mem_minimalPathComplex_iff_succ_eq.mp (ElementaryPath.map_pair f _ _ ▸ hsub)) 0
    exact Fin.le_def.mpr (by omega)

/-- Universe-lifted minimal path complex `P_n` on `ULift.{u} (Fin (n + 1))`. -/
@[expose] def minimalULiftPathComplex (n : ℕ) : PathComplex (ULift.{u} (Fin (n + 1))) where
  paths k := {p | p.map ULift.down ∈ (minimalPathComplex n).paths k}
  singleton_mem v := (minimalPathComplex n).singleton_mem v.down
  dropFirst_mem hp := (minimalPathComplex n).dropFirst_mem hp
  dropLast_mem hp := (minimalPathComplex n).dropLast_mem hp
theorem isRegular_minimalULiftPathComplex (n : ℕ) : (minimalULiftPathComplex.{u} n).IsRegular :=
  fun _ _ hp ↦ (isRegular_minimalPathComplex n hp).map_of_injective ULift.up_injective
/-- Bundled object `P_n` in `WkRPC.{u}`. -/
@[expose] def minimalWkRPCObj (n : ℕ) : WkRPC.{u} :=
  ⟨ULift.{u} (Fin (n + 1)), minimalULiftPathComplex.{u} n, isRegular_minimalULiftPathComplex.{u} n⟩

/-- Small skeletal indexing category `Π` of minimal path complexes `{P_n}_{n ≥ 0}`. -/
structure PathIndexingCat : Type where
  /-- Length `n` of `P_n`. -/
  len : ℕ
namespace PathIndexingCat
/-- Morphisms `P_m ⟶ P_n` in `PathIndexingCat` are weak path morphisms `P_m → P_n`. -/
@[ext] structure Hom (a b : PathIndexingCat) : Type where
  /-- Underlying vertex map `Fin (a.len + 1) → Fin (b.len + 1)`. -/
  toFun : Fin (a.len + 1) → Fin (b.len + 1)
  /-- Weak path morphism condition `P_{a.len} → P_{b.len}`. -/
  isWeakPathMorphism :
    IsWeakPathMorphism (minimalPathComplex a.len) (minimalPathComplex b.len) toFun
instance instSmallCategory : SmallCategory PathIndexingCat where
  Hom := Hom
  id a := ⟨id, isWeakPathMorphism_id (minimalPathComplex a.len)⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isWeakPathMorphism.comp f.isWeakPathMorphism⟩
@[simp, grind =] lemma id_toFun (a : PathIndexingCat) : Hom.toFun (𝟙 a) = id := rfl
@[simp, grind =] lemma comp_toFun {a b c : PathIndexingCat} (f : a ⟶ b) (g : b ⟶ c) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl
end PathIndexingCat

/-- Full and faithful functor `PathIndexingCat ⥤ WkRPC.{u}` sending `⟨n⟩` to `minimalWkRPCObj n`. -/
@[expose] def pathIndexingCatToWkRPC : PathIndexingCat ⥤ WkRPC.{u} where
  obj a := minimalWkRPCObj.{u} a.len
  map f := ⟨ULift.up ∘ f.toFun ∘ ULift.down, fun k p hp ↦
    (f.isWeakPathMorphism k (p.map ULift.down) hp).imp (·.map ULift.up) fun h ↦ h⟩
  map_id _ := WkRPC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
  map_comp _ _ := WkRPC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)
instance instFaithfulPathIndexingCatToWkRPC : pathIndexingCatToWkRPC.{u}.Faithful where
  map_injective h := PathIndexingCat.Hom.ext (funext fun i ↦
    ULift.up_injective (congrFun (congrArg WkRPC.Hom.toFun h) (ULift.up i)))
instance instFullPathIndexingCatToWkRPC : pathIndexingCatToWkRPC.{u}.Full where
  map_surjective g := ⟨⟨ULift.down ∘ g.toFun ∘ ULift.up, fun k p hp ↦
    (g.isWeakPathMorphism k (p.map ULift.up) hp).imp (·.map ULift.down) fun h ↦ h⟩,
      WkRPC.Hom.ext (funext fun ⟨_⟩ ↦ rfl)⟩

/-- Inclusion functor `Π ⥤ Δ` induced on objects by `P_n ↪ [n]`. -/
@[expose] def pathIndexingCatToSimplexCategory : PathIndexingCat ⥤ SimplexCategory where
  obj a := ⦋a.len⦌
  map f := SimplexCategory.Hom.mk ⟨f.toFun,
    monotone_of_isWeakPathMorphism_minimalPathComplex f.isWeakPathMorphism⟩
  map_id _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  map_comp _ _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
/-- Subcomplex inclusion morphism `P_n ↪ [n]` in `WkRPC.{u}`. -/
@[expose] def minimalToOrdinalHom (n : ℕ) :
    minimalWkRPCObj.{u} n ⟶ tcOSCToWkRPC.{u}.obj (ordinalTcObj.{u} n) :=
  ⟨id, fun k p hp ↦ .inr (minimalPathComplex_le_ordinalOSC n k (p.map ULift.down) hp)⟩
/-- The category of path sets `Fun(Πᵒᵖ, Type u)`. -/
abbrev PathSet : Type (u + 1) := PathIndexingCatᵒᵖ ⥤ Type u
/-- Restriction functor `SSet ⥤ PathSet` along `Π ⥤ Δ`. -/
@[expose] def sSetToPathSet : SSet.{u} ⥤ PathSet.{u} where
  obj S := pathIndexingCatToSimplexCategory.op ⋙ S
  map f := Functor.whiskerLeft pathIndexingCatToSimplexCategory.op f

/-- A path pair of sets `(S, P)`: a simplicial set `S` with a path subpresheaf `P ⊆ S|_{Πᵒᵖ}`. -/
structure PathSetPair : Type (u + 1) where
  /-- Ambient simplicial set `S`. -/
  simplicialSet : SSet.{u}
  /-- Distinguished path subpresheaf `P` of `sSetToPathSet.obj S`. -/
  pathSubfunctor : Subfunctor (sSetToPathSet.obj simplicialSet)
namespace PathSetPair
/-- A morphism `(S₁, P₁) ⟶ (S₂, P₂)` in `PathSetPair` is a simplicial map preserving `P`. -/
@[ext] structure Hom (X Y : PathSetPair.{u}) : Type u where
  /-- Underlying morphism of simplicial sets `S₁ ⟶ S₂`. -/
  map : X.simplicialSet ⟶ Y.simplicialSet
  /-- Subpresheaf preservation `f(P₁) ⊆ P₂`. -/
  image_le : ∀ a : PathIndexingCatᵒᵖ,
    X.pathSubfunctor.obj a ⊆ (sSetToPathSet.map map).app a ⁻¹' Y.pathSubfunctor.obj a
instance instLargeCategory : LargeCategory PathSetPair.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.simplicialSet, fun _ _ hx ↦ by rw [Set.mem_preimage, sSetToPathSet.map_id]; exact hx⟩
  comp f g := ⟨f.map ≫ g.map, fun a _ hx ↦ by
    rw [Set.mem_preimage, sSetToPathSet.map_comp]; exact g.image_le a (f.image_le a hx)⟩
@[simp, grind =] lemma id_map (X : PathSetPair.{u}) : Hom.map (𝟙 X) = 𝟙 X.simplicialSet := rfl
@[simp, grind =] lemma comp_map {X Y Z : PathSetPair.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.map (f ≫ g) = f.map ≫ g.map := rfl
end PathSetPair

/-- Full and faithful embedding `ι : SSet ⥤ PathSetPair` sending `S` to `(S, S)`. -/
@[expose] def sSetToPathSetPair : SSet.{u} ⥤ PathSetPair.{u} where
  obj S := ⟨S, ⊤⟩
  map f := ⟨f, fun _ _ _ ↦ trivial⟩
instance instFaithfulSSetToPathSetPair : sSetToPathSetPair.{u}.Faithful where
  map_injective h := congrArg PathSetPair.Hom.map h
instance instFullSSetToPathSetPair : sSetToPathSetPair.{u}.Full where
  map_surjective f := ⟨f.map, PathSetPair.Hom.ext rfl⟩

/-- The regular path complex `ℛ(V)` of all regular paths on `V`, bundled in `WkRPC`. -/
@[expose] def allRegularPathComplex (V : Type u) : WkRPC.{u} where
  V := V
  complex := { paths _ := {p | p.IsRegular}, singleton_mem := ElementaryPath.isRegular_singleton
               dropFirst_mem := ElementaryPath.IsRegular.dropFirst
               dropLast_mem := ElementaryPath.IsRegular.dropLast }
  isRegular _ _ hp := hp
theorem isWeakPathMorphism_into_allRegularPathComplex {W : Type v} (P : PathComplex W)
    (V : Type u) (f : W → V) :
    IsWeakPathMorphism P (allRegularPathComplex V).complex f := fun k p (_ : p ∈ P.paths k) ↦ by
  by_cases h : (p.map f).IsRegular
  · exact .inr h
  · exact .inl (ElementaryPath.not_isRegular_iff_isIrregular.mp h)
/-- Endofunctor `P ↦ ℛ(P)` on `WkRPC` replacing `P` by all regular paths on `P.V`. -/
@[expose] def allRegularEndofunctor : WkRPC.{u} ⥤ WkRPC.{u} where
  obj P := allRegularPathComplex P.V
  map f := ⟨f.toFun, isWeakPathMorphism_into_allRegularPathComplex _ _ f.toFun⟩
/-- Simplicial set `Δ ↦ Hom_{WkRPC}([Δ], ℛ(P))` associated to `P : WkRPC`. -/
@[expose] def wkRPCToAmbientSSet : WkRPC.{u} ⥤ SSet.{u} where
  obj P := (simplexCategoryToTcOSC.{u} ⋙ tcOSCToWkRPC.{u}).op ⋙
    yoneda.obj (allRegularPathComplex P.V)
  map f := Functor.whiskerLeft (simplexCategoryToTcOSC.{u} ⋙ tcOSCToWkRPC.{u}).op
    (yoneda.map (allRegularEndofunctor.map f))
/-- Embedding `σ : WkRPC ⥤ PathSetPair` sending `P` into `PathSetPair`. -/
@[expose] def wkRPCToPathSetPair : WkRPC.{u} ⥤ PathSetPair.{u} where
  obj P := { simplicialSet := wkRPCToAmbientSSet.{u}.obj P
             pathSubfunctor := {
               obj a := {g : tcOSCToWkRPC.{u}.obj (ordinalTcObj.{u} a.unop.len) ⟶
                   allRegularPathComplex P.V |
                 IsWeakPathMorphism (minimalULiftPathComplex.{u} a.unop.len) P.complex g.toFun}
               map {_ b} θ _ hg := hg.comp (pathIndexingCatToWkRPC.{u}.map θ.unop :
                 minimalWkRPCObj.{u} b.unop.len ⟶ _).isWeakPathMorphism } }
  map f := { map := wkRPCToAmbientSSet.{u}.map f
             image_le _ _ hg := f.isWeakPathMorphism.comp hg }

instance instFaithfulWkRPCToPathSetPair : wkRPCToPathSetPair.{u}.Faithful where
  map_injective {P₁ P₂} _ _ h := WkRPC.Hom.ext (funext fun v ↦ by
    let gv : tcOSCToWkRPC.{u}.obj (ordinalTcObj.{u} 0) ⟶ allRegularPathComplex P₁.V :=
      ⟨fun _ ↦ v, isWeakPathMorphism_into_allRegularPathComplex _ _ _⟩
    exact congrArg (fun g : _ ⟶ allRegularPathComplex P₂.V ↦ g.toFun (ULift.up 0))
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg PathSetPair.Hom.map h) (op ⦋0⦌)) gv))

instance instFullWkRPCToPathSetPair : wkRPCToPathSetPair.{u}.Full where
  map_surjective {P₁ P₂} η := by
    let vHom (v : P₁.V) : tcOSCToWkRPC.{u}.obj (ordinalTcObj.{u} 0) ⟶
        allRegularPathComplex P₁.V :=
      ⟨fun _ ↦ v, isWeakPathMorphism_into_allRegularPathComplex _ _ _⟩
    let fFun (v : P₁.V) : P₂.V := (η.map.app (op ⦋0⦌) (vHom v)).toFun (ULift.up 0)
    have hnat (Δ : SimplexCategoryᵒᵖ)
        (g : tcOSCToWkRPC.{u}.obj (ordinalTcObj.{u} Δ.unop.len) ⟶ allRegularPathComplex P₁.V)
        (x : ULift.{u} (Fin (Δ.unop.len + 1))) : (η.map.app Δ g).toFun x = fFun (g.toFun x) := by
      rcases x with ⟨i⟩; let ι : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ.unop i
      have harg : ((wkRPCToPathSetPair.{u}.obj P₁).simplicialSet).map ι.op g =
          vHom (g.toFun (ULift.up i)) :=
        WkRPC.Hom.ext (funext fun ⟨j⟩ ↦ by rw [Fin.eq_zero j]; rfl)
      exact congrArg (fun q ↦ q.toFun (ULift.up 0))
        ((NatTrans.naturality_apply η.map ι.op g).symm.trans (congrArg (η.map.app (op ⦋0⦌)) harg))
    have hwk : IsWeakPathMorphism P₁.complex P₂.complex fFun := fun k p hp ↦ by
      let gp : tcOSCToWkRPC.{u}.obj (ordinalTcObj.{u} k) ⟶ allRegularPathComplex P₁.V :=
        ⟨fun x ↦ p x.down, isWeakPathMorphism_into_allRegularPathComplex _ _ _⟩
      have hgp_mem : IsWeakPathMorphism (minimalULiftPathComplex.{u} k) P₁.complex gp.toFun :=
        fun _ _ ⟨d, hd, hsub⟩ ↦ .inr (P₁.complex.mem_of_isSubpath hp
          ⟨d, hd, fun j ↦ congrArg p (hsub j)⟩)
      exact (ElementaryPath.ext fun i ↦ hnat (op ⦋k⦌) gp (ULift.up i) :
          ((ordinalTopSimplex k).map ULift.up).map (η.map.app (op ⦋k⦌) gp).toFun = p.map fFun) ▸
        η.image_le (op ⟨k⟩) hgp_mem k _ (ordinalTopSimplex_mem_minimalPathComplex k)
    exact ⟨⟨fFun, hwk⟩, PathSetPair.Hom.ext (SSet.hom_ext fun Δ ↦ by
      ext g; exact WkRPC.Hom.ext (funext fun x ↦ (hnat Δ g x).symm))⟩

theorem not_nonempty_tcOSCToWkRPC_comp_wkRPCToPathSetPair_iso :
    ¬ Nonempty (tcOSCToWkRPC.{u} ⋙ wkRPCToPathSetPair.{u} ≅
        tcOSCToSSet.{u} ⋙ sSetToPathSetPair.{u}) := by
  rintro ⟨e⟩
  let K : TcOSC.{u} := (tcOSCSkeleton.{u} 0).obj ⟨ULift.{u} Bool, ⊤⟩
  let φ := (e.app K).hom.map; let ψ := (e.app K).inv.map
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    change ((e.app K).hom ≫ (e.app K).inv).map = _; rw [(e.app K).hom_inv_id]; rfl
  have hdeg (y : (tcOSCToSSet.{u}.obj K).obj (op ⦋1⦌)) :
      (tcOSCToSSet.{u}.obj K).δ 0 y = (tcOSCToSSet.{u}.obj K).δ 1 y := by
    refine TcOSC.Hom.ext (funext fun ⟨j⟩ ↦ ?_); rw [Fin.eq_zero j]
    rcases (ordinalTcHomEquiv 1 K y).2.1 1 (ElementaryPath.pair 0 1)
        (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by rw [Fin.eq_zero i]; decide) with hns | ⟨_, hle⟩
    · by_contra hne
      exact hns (ElementaryPath.map_pair (ordinalTcHomEquiv 1 K y).1 0 1 ▸
        ElementaryPath.isSimplicial_pair_iff.mpr (Ne.symm hne))
    · omega
  let x : (wkRPCToAmbientSSet.{u}.obj (tcOSCToWkRPC.{u}.obj K)).obj (op ⦋1⦌) :=
    ⟨fun i ↦ ULift.up (decide (i.down = 1)), isWeakPathMorphism_into_allRegularPathComplex _ _ _⟩
  have heqφ := (SSet.δ_naturality_apply φ (0 : Fin 2) x).trans
    ((hdeg (φ.app (op ⦋1⦌) x)).trans (SSet.δ_naturality_apply φ (1 : Fin 2) x).symm)
  have hret (z) : ψ.app (op ⦋0⦌) (φ.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hφψ (op ⦋0⦌)) z
  exact Bool.noConfusion (congrArg (fun g ↦ (g.toFun (ULift.up 0)).down)
    ((hret _).symm.trans ((congrArg (ψ.app (op ⦋0⦌)) heqφ).trans (hret _))))

/-- Non-commutativity `σ ∘ ι ≠ ι ∘ σ` between the two embeddings of `TcOSC` into `PathSetPair`. -/
theorem tcOSCToWkRPC_comp_wkRPCToPathSetPair_ne :
    tcOSCToWkRPC.{u} ⋙ wkRPCToPathSetPair.{u} ≠ tcOSCToSSet.{u} ⋙ sSetToPathSetPair.{u} :=
  fun h ↦ not_nonempty_tcOSCToWkRPC_comp_wkRPCToPathSetPair_iso.{u} ⟨eqToIso h⟩

end Papers.arxiv_2411_04572
