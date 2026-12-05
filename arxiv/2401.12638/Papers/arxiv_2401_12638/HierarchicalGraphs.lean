module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Castelnovo, Marino Miculan, "On The
   Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive Categories", arXiv:2401.12638,
   https://arxiv.org/abs/2401.12638, DOI: https://doi.org/10.46298/lmcs-21(1:22)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12638.DirectedAcyclicGraphs
public import Papers.arxiv_2401_12638.TreeOrders

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# `SGraph`-Graphs, `DAG`-Graphs, and Hypergraphical Variants

This module formalizes `SGraphGraphs`, `DAGGraphs`, and their hypergraphical variants over
`listPairFunctor` (`Example 2.19` / `\label{ex:2}`, `main.tex:533-554`) of `arXiv:2401.12638`
under standard Lean axioms, together with `not_isMNAdhesive_comma_sgraphEdgeForget` showing that
the hierarchy forgetful functor on `SimpleDirectedGraph` must project to vertices
(`sgraphVertexForget`) rather than edges (`sgraphEdgeForget`).

## Main declarations

- `Papers.arxiv_2401_12638.SGraphGraphs`, `isMNAdhesive_comma_sgraph`,
  `isMNAdhesive_sgraphGraphs`: $(\mathrm{reg}\downarrow\mathrm{Mono},
  \mathrm{Mono}\downarrow\top)$-adhesivity for simple-graph hierarchies.
- `Papers.arxiv_2401_12638.DAGGraphs`, `isMNAdhesive_comma_dag`, `isMNAdhesive_dagGraphs`,
  `isMNAdhesive_comma_dagEdgeForget`, `not_isMNAdhesive_comma_sgraphEdgeForget`:
  $(\mathrm{dcl}_d\downarrow\mathrm{Mono}, \mathrm{Mono}\downarrow\top)$-adhesivity for DAG
  hierarchies and failure on `sgraphEdgeForget`.
- `Papers.arxiv_2401_12638.listPairFunctor`, `HGraphHyp`, `adhesive_hGraphHyp`, `SGraphHyp`,
  `isMNAdhesive_sgraphHyp`, `DAGHyp`, `isMNAdhesive_dagHyp`: hypergraphical variants.

## Source correspondence

- Example `\label{ex:2}` (`main.tex:533-551`): `SGraphGraphs`, `isMNAdhesive_sgraphGraphs`,
  `DAGGraphs`, `isMNAdhesive_dagGraphs`
- Hypergraphical variant (`main.tex:553-554`): `listPairFunctor`, `HGraphHyp`,
  `adhesive_hGraphHyp`, `SGraphHyp`, `isMNAdhesive_sgraphHyp`, `DAGHyp`, `isMNAdhesive_dagHyp`
-/

public section

universe u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. `SGraph`-Graphs and `DAG`-Graphs (`Example 2.19` / `\label{ex:2}`) -/

section SGraphGraphsAndDAGGraphs

private def mkGraph {V E : Type u} (s t : E → V) : DirectedGraph.{u} where
  obj | .zero => E | .one => V
  map {X Y} f := match X, Y, f with
    | .zero, .one, .left => ↾s | .zero, .one, .right => ↾t | _, _, .id _ => 𝟙 _
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> simp <;> rfl

private def mkSimpleGraph {V E : Type u} (s t : E → V)
    (h : ∀ e₁ e₂, s e₁ = s e₂ → t e₁ = t e₂ → e₁ = e₂) : SimpleDirectedGraph.{u} :=
  ⟨mkGraph s t, mem_simpleDirectedGraphProperty_iff.mpr (graphHasSimpleEdges_iff.mpr h)⟩

private def mkGraphHom {G H : DirectedGraph.{u}} (fE : G.obj .zero → H.obj .zero)
    (fV : G.obj .one → H.obj .one)
    (hs : ∀ e, fV (G.map .left e) = H.map .left (fE e))
    (ht : ∀ e, fV (G.map .right e) = H.map .right (fE e)) : G ⟶ H where
  app | .zero => ↾fE | .one => ↾fV
  naturality {X Y} f := by cases f <;> [ext e; ext e; simp] <;> [exact hs _; exact ht _]

private lemma gsrc {G H : DirectedGraph.{u}} (f : G ⟶ H) (e : G.obj .zero) :
    H.map .left (f.app .zero e) = f.app .one (G.map .left e) :=
  (NatTrans.naturality_apply f .left e).symm

private lemma gtgt {G H : DirectedGraph.{u}} (f : G ⟶ H) (e : G.obj .zero) :
    H.map .right (f.app .zero e) = f.app .one (G.map .right e) :=
  (NatTrans.naturality_apply f .right e).symm

private lemma sgraph_mono_of_mono_vertex {G H : SimpleDirectedGraph.{u}} (f : G ⟶ H)
    (hf : Mono (f.hom.app .one)) : Mono f.hom := by
  have hinjV := (mono_iff_injective _).mp hf
  rw [NatTrans.mono_iff_mono_app]; rintro (_ | _)
  · rw [mono_iff_injective]; intro e₁ e₂ he
    have hG := G.property
    rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hG
    exact hG e₁ e₂ (hinjV (by rw [← gsrc, he, gsrc])) (hinjV (by rw [← gtgt, he, gtgt]))
  · exact hf

/-- The category of `SimpleDirectedGraph`-graphs (`Example \label{ex:2}`, `main.tex:533-544`). -/
abbrev SGraphGraphs : Type (u + 1) := Comma (sgraphVertexForget.{u}) (pairFunctor.{u})

/-- General `Comma sgraphVertexForget R` is `(reg ↓ Mono, Mono ↓ ⊤)`-adhesive whenever `R`
preserves pullbacks. -/
theorem isMNAdhesive_comma_sgraph (R : Type u ⥤ Type u)
    [PreservesLimitsOfShape WalkingCospan R] :
    IsMNAdhesive
      (commaMorphismProperty (sgraphVertexForget.{u}) R
        (MorphismProperty.regularMono _) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (sgraphVertexForget.{u}) R
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma_repaired (sgraphVertexForget.{u}) R isMNAdhesive_sgraph_reg_mono
    (adhesive_iff_isMNAdhesive.mp inferInstance)

/-- `SGraphGraphs` is `(reg ↓ Mono, Mono ↓ ⊤)`-adhesive (`Example \label{ex:2}`,
`main.tex:540-544`). -/
theorem isMNAdhesive_sgraphGraphs :
    IsMNAdhesive
      (commaMorphismProperty (sgraphVertexForget.{u}) (pairFunctor.{u})
        (MorphismProperty.regularMono _) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (sgraphVertexForget.{u}) (pairFunctor.{u})
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma_sgraph (pairFunctor.{u})

/-- The category of `DirectedAcyclicGraph`-graphs (`Example \label{ex:2}`, `main.tex:533-549`). -/
abbrev DAGGraphs : Type (u + 1) := Comma (dagVertexForget.{u}) (pairFunctor.{u})

/-- General `Comma dagVertexForget R` is `(dcl_d ↓ Mono, Mono ↓ ⊤)`-adhesive whenever `R`
preserves pullbacks. -/
theorem isMNAdhesive_comma_dag (R : Type u ⥤ Type u)
    [PreservesLimitsOfShape WalkingCospan R] :
    IsMNAdhesive
      (commaMorphismProperty (dagVertexForget.{u}) R
        (downwardClosedDAG.{u}) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (dagVertexForget.{u}) R
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma (dagVertexForget.{u}) R isMNAdhesive_dag
    (adhesive_iff_isMNAdhesive.mp inferInstance) dag_vertex_pushout_of_cocone

/-- `DAGGraphs` is `(dcl_d ↓ Mono, Mono ↓ ⊤)`-adhesive (`Example \label{ex:2}`,
`main.tex:546-549`). -/
theorem isMNAdhesive_dagGraphs :
    IsMNAdhesive
      (commaMorphismProperty (dagVertexForget.{u}) (pairFunctor.{u})
        (downwardClosedDAG.{u}) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (dagVertexForget.{u}) (pairFunctor.{u})
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma_dag (pairFunctor.{u})

/-- The comma category over `dagEdgeForget` is also `(dcl_d ↓ Mono, Mono ↓ ⊤)`-adhesive. -/
theorem isMNAdhesive_comma_dagEdgeForget (R : Type u ⥤ Type u)
    [PreservesLimitsOfShape WalkingCospan R] :
    IsMNAdhesive
      (commaMorphismProperty (dagEdgeForget.{u}) R
        (downwardClosedDAG.{u}) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (dagEdgeForget.{u}) R
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma (dagEdgeForget.{u}) R isMNAdhesive_dag
    (adhesive_iff_isMNAdhesive.mp inferInstance) dag_edge_pushout_of_cocone

private lemma sgraph_hom_ext_local {G H : SimpleDirectedGraph.{u}} {f g : G ⟶ H}
    (h0 : ∀ e, f.hom.app .zero e = g.hom.app .zero e)
    (h1 : ∀ v, f.hom.app .one v = g.hom.app .one v) : f = g :=
  InducedCategory.Hom.ext <| NatTrans.ext <| funext fun j ↦ by
    cases j with
    | zero => exact ConcreteCategory.hom_ext _ _ h0
    | one => exact ConcreteCategory.hom_ext _ _ h1

/-- Unlike `sgraphVertexForget` and `dagEdgeForget`, replacing `U_{\dgr}` in `Example \label{ex:2}`
by the edge forgetful functor `sgraphEdgeForget` fails `(reg ↓ Mono, Mono ↓ ⊤)`-adhesivity
because `reg ↓ Mono` is not stable under pushouts. -/
theorem not_isMNAdhesive_comma_sgraphEdgeForget :
    ¬ IsMNAdhesive
      (commaMorphismProperty (sgraphEdgeForget.{0}) (pairFunctor.{0})
        (MorphismProperty.regularMono _) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (sgraphEdgeForget.{0}) (pairFunctor.{0})
        (MorphismProperty.monomorphisms _) ⊤) := by
  intro hComma
  let Ag : SimpleDirectedGraph.{0} :=
    mkSimpleGraph (V := Bool) (E := Empty) Empty.elim Empty.elim (fun e ↦ Empty.elim e)
  let Bg : SimpleDirectedGraph.{0} :=
    mkSimpleGraph (V := Option Bool) (E := Bool) some (fun _ ↦ none)
      (fun _ _ h _ ↦ Option.some.inj h)
  let Cg : SimpleDirectedGraph.{0} :=
    mkSimpleGraph (V := PUnit) (E := Empty) Empty.elim Empty.elim (fun e ↦ Empty.elim e)
  let Dg : SimpleDirectedGraph.{0} :=
    mkSimpleGraph (V := Option PUnit) (E := PUnit) (fun _ ↦ some .unit) (fun _ ↦ none)
      (fun _ _ _ _ ↦ rfl)
  let mg : Ag ⟶ Bg := ObjectProperty.homMk
    (mkGraphHom Empty.elim some (fun e ↦ Empty.elim e) (fun e ↦ Empty.elim e))
  let fg : Ag ⟶ Cg := ObjectProperty.homMk
    (mkGraphHom Empty.elim (fun _ ↦ PUnit.unit)
      (fun e ↦ Empty.elim e) (fun e ↦ Empty.elim e))
  let pg : Cg ⟶ Dg := ObjectProperty.homMk
    (mkGraphHom Empty.elim some (fun e ↦ Empty.elim e) (fun e ↦ Empty.elim e))
  let qg : Bg ⟶ Dg := ObjectProperty.homMk
    (mkGraphHom (fun _ ↦ PUnit.unit) (Option.map fun _ ↦ PUnit.unit)
      (fun _ ↦ rfl) (fun _ ↦ rfl))
  let A : Comma (sgraphEdgeForget.{0}) (pairFunctor.{0}) := ⟨Ag, Bool, ↾Empty.elim⟩
  let B : Comma (sgraphEdgeForget.{0}) (pairFunctor.{0}) := ⟨Bg, Bool, ↾fun e ↦ (e, e)⟩
  let C₀ : Comma (sgraphEdgeForget.{0}) (pairFunctor.{0}) := ⟨Cg, Bool, ↾Empty.elim⟩
  let D : Comma (sgraphEdgeForget.{0}) (pairFunctor.{0}) := ⟨Dg, PUnit, ↾fun _ ↦ (.unit, .unit)⟩
  let f : A ⟶ C₀ := ⟨fg, 𝟙 Bool, by ext e; exact Empty.elim e⟩
  let m : A ⟶ B := ⟨mg, 𝟙 Bool, by ext e; exact Empty.elim e⟩
  let p : C₀ ⟶ D := ⟨pg, ↾fun _ ↦ PUnit.unit, by ext e; exact Empty.elim e⟩
  let q : B ⟶ D := ⟨qg, ↾fun _ ↦ PUnit.unit, rfl⟩
  have hm_mem : commaMorphismProperty (sgraphEdgeForget.{0}) (pairFunctor.{0})
      (MorphismProperty.regularMono _) (MorphismProperty.monomorphisms _) m := by
    rw [mem_commaMorphismProperty_iff]
    refine ⟨(regularMono_sgraph_iff_inducedSubgraph mg).mpr ?_, inferInstance⟩
    rw [mem_inducedSubgraphSGraph_iff]
    exact ⟨sgraph_mono_of_mono_vertex mg ((mono_iff_injective _).mpr fun _ _ h ↦ Option.some.inj h),
      fun _ _ ⟨_, hb⟩ ↦ by cases hb⟩
  have hpo : IsPushout f m p q := by
    have hs_data (s : PushoutCocone f m) :
        (∀ b : Bool, s.inr.left.hom.app .one (some b) = s.inl.left.hom.app .one .unit) ∧
        (s.inr.left.hom.app .zero (false : B.left.obj.obj .zero) =
          s.inr.left.hom.app .zero (true : B.left.obj.obj .zero)) ∧
        (∀ b : Bool, s.inr.right b = s.inl.right b) ∧
        (s.inl.right false = s.inl.right true) := by
      have heqV (b : Bool) : s.inr.left.hom.app .one (some b) = s.inl.left.hom.app .one .unit :=
        ConcreteCategory.congr_hom (congrArg (fun k : A ⟶ s.pt ↦ k.left.hom.app .one)
          s.condition.symm) b
      have heqE : s.inr.left.hom.app .zero (false : B.left.obj.obj .zero) =
          s.inr.left.hom.app .zero (true : B.left.obj.obj .zero) := by
        have hS := s.pt.left.property
        rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hS
        exact hS _ _ ((gsrc s.inr.left.hom false).trans
            (((heqV false).trans (heqV true).symm).trans (gsrc s.inr.left.hom true).symm))
          ((gtgt s.inr.left.hom false).trans (gtgt s.inr.left.hom true).symm)
      have heqR_fac (b : Bool) : s.inr.right b = s.inl.right b :=
        ConcreteCategory.congr_hom (congrArg (fun k : A ⟶ s.pt ↦ k.right) s.condition.symm) b
      have hw (b : Bool) : s.pt.hom (s.inr.left.hom.app .zero (b : B.left.obj.obj .zero)) =
          (s.inr.right b, s.inr.right b) :=
        ConcreteCategory.congr_hom s.inr.w (b : sgraphEdgeForget.obj B.left)
      have hfst : s.inr.right false = s.inr.right true :=
        congrArg Prod.fst ((hw false).symm.trans ((congrArg s.pt.hom heqE).trans (hw true)))
      exact ⟨heqV, heqE, heqR_fac, (heqR_fac false).symm.trans (hfst.trans (heqR_fac true))⟩
    let desc (s : PushoutCocone f m) : D ⟶ s.pt :=
      { left := ObjectProperty.homMk (mkGraphHom
          (fun _ ↦ s.inr.left.hom.app .zero (false : B.left.obj.obj .zero))
          (fun o ↦ match o with
            | some _ => s.inl.left.hom.app .one .unit
            | none => s.inr.left.hom.app .one none)
          (fun _ ↦ ((gsrc s.inr.left.hom false).trans ((hs_data s).1 false)).symm)
          (fun _ ↦ (gtgt s.inr.left.hom false).symm))
        right := ↾fun _ ↦ s.inl.right false
        w := ConcreteCategory.hom_ext _ _ fun _ ↦ by
          change s.pt.hom (s.inr.left.hom.app .zero (false : B.left.obj.obj .zero)) =
            (s.inl.right false, s.inl.right false)
          have hw : s.pt.hom (s.inr.left.hom.app .zero (false : B.left.obj.obj .zero)) =
              (s.inr.right false, s.inr.right false) :=
            ConcreteCategory.congr_hom s.inr.w (false : sgraphEdgeForget.obj B.left)
          rw [hw, (hs_data s).2.2.1 false] }
    refine ⟨⟨CommaMorphism.ext (sgraph_hom_ext_local (fun e ↦ Empty.elim e) (fun _ ↦ rfl))
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩, ⟨PushoutCocone.IsColimit.mk _ desc
      (fun s ↦ CommaMorphism.ext (sgraph_hom_ext_local (fun e ↦ Empty.elim e) (fun _ ↦ rfl))
        (ConcreteCategory.hom_ext _ _ fun x ↦ by
          cases x <;> [rfl; exact (hs_data s).2.2.2]))
      (fun s ↦ CommaMorphism.ext
        (sgraph_hom_ext_local (fun x ↦ by cases x <;> [rfl; exact (hs_data s).2.1])
          fun x ↦ by cases x with | none => rfl | some b => exact ((hs_data s).1 b).symm)
        (ConcreteCategory.hom_ext _ _ fun x ↦ by
          cases x <;> [exact ((hs_data s).2.2.1 false).symm;
            exact (hs_data s).2.2.2.trans ((hs_data s).2.2.1 true).symm]))
      (fun s u hu1 hu2 ↦ CommaMorphism.ext
        (sgraph_hom_ext_local
          (fun _ ↦ ConcreteCategory.congr_hom
            (congrArg (fun k : B ⟶ s.pt ↦ k.left.hom.app .zero) hu2)
            (false : B.left.obj.obj .zero))
          (fun x ↦ match x with
            | none => ConcreteCategory.congr_hom
                (congrArg (fun k : B ⟶ s.pt ↦ k.left.hom.app .one) hu2) (none : Option Bool)
            | some _ => ConcreteCategory.congr_hom
                (congrArg (fun k : C₀ ⟶ s.pt ↦ k.left.hom.app .one) hu1) .unit))
        (ConcreteCategory.hom_ext _ _ fun _ ↦
          ConcreteCategory.congr_hom (congrArg (fun k : C₀ ⟶ s.pt ↦ k.right) hu1) false))⟩⟩
  have hp_mono : Mono p.right :=
    (mem_commaMorphismProperty_iff.mp (hComma.preadhesive.pushout_left.of_isPushout hpo hm_mem)).2
  exact Bool.false_ne_true (((mono_iff_injective p.right).mp hp_mono) rfl)

end SGraphGraphsAndDAGGraphs

/-! ### 2. Hypergraphical Variants (`Example`, `main.tex:553-554`) -/

section HypergraphicalExamples

/-- Endofunctor `X ↦ List X × List X` on `Type u` (`X^\star × X^\star`, `main.tex:553-554`). -/
@[expose] def listPairFunctor : Type u ⥤ Type u where
  obj X := List X × List X
  map f := ↾Prod.map (List.map f) (List.map f)
  map_id _ := by ext ⟨l₁, l₂⟩ <;> simp
  map_comp _ _ := by ext ⟨l₁, l₂⟩ <;> simp

lemma listPairFunctor_def :
    listPairFunctor.{u} =
      { obj := fun X ↦ List X × List X, map := fun f ↦ ↾Prod.map (List.map f) (List.map f) } :=
  rfl

@[simp]
theorem listPairFunctor_obj (X : Type u) : listPairFunctor.obj X = (List X × List X) := rfl

@[simp]
theorem listPairFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    listPairFunctor.map f = ↾Prod.map (List.map f) (List.map f) := rfl

private lemma type_preservesPullbacks_of_isPullback (F : Type u ⥤ Type u)
    (hpb : ∀ ⦃A B C₀ D : Type u⦄ {t : A ⟶ B} {l : A ⟶ C₀} {r : B ⟶ D} {b : C₀ ⟶ D},
      IsPullback t l r b → IsPullback (F.map t) (F.map l) (F.map r) (F.map b)) :
    PreservesLimitsOfShape WalkingCospan F where
  preservesLimit {K} := by
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    have _ : PreservesLimit (cospan f g) F :=
      (IsPullback.of_hasPullback f g).preservesLimit_cospan_iff.mpr
        (hpb (IsPullback.of_hasPullback f g))
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

private lemma list_map_isPullback {A B C₀ D : Type u} {t : A ⟶ B} {l : A ⟶ C₀}
    {r : B ⟶ D} {b : C₀ ⟶ D} (H : IsPullback t l r b) :
    IsPullback (↾List.map t) (↾List.map l) (↾List.map r) (↾List.map b) := by
  rw [Types.isPullback_iff] at H ⊢
  refine ⟨ConcreteCategory.hom_ext _ _ fun xs ↦ by
    change List.map r (List.map t xs) = List.map b (List.map l xs)
    simp only [List.map_map]
    exact congrArg (List.map · xs) (funext (ConcreteCategory.congr_hom H.1)),
    ?_, ?_⟩
  · intro xs ys ⟨ht, hl⟩
    change List.map t xs = List.map t ys at ht; change List.map l xs = List.map l ys at hl
    induction xs generalizing ys with
    | nil => cases ys with | nil => rfl | cons _ _ => simp at ht
    | cons x xs ih =>
      cases ys with
      | nil => simp at ht
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at ht hl
        exact congrArg₂ List.cons (H.2.1 _ _ ⟨ht.1, hl.1⟩) (ih ys ht.2 hl.2)
  · intro bs cs hbc
    change List.map r bs = List.map b cs at hbc
    induction bs generalizing cs with
    | nil => cases cs with | nil => exact ⟨[], rfl, rfl⟩ | cons _ _ => simp at hbc
    | cons b₁ bs ih =>
      cases cs with
      | nil => simp at hbc
      | cons c₁ cs =>
        simp only [List.map_cons, List.cons.injEq] at hbc
        obtain ⟨a₁, ha1b, ha1c⟩ := H.2.2 _ _ hbc.1
        obtain ⟨as, hasb, hasc⟩ := ih cs hbc.2
        exact ⟨a₁ :: as, congrArg₂ List.cons ha1b hasb, congrArg₂ List.cons ha1c hasc⟩

instance : PreservesLimitsOfShape WalkingCospan (listPairFunctor.{u}) :=
  type_preservesPullbacks_of_isPullback listPairFunctor fun {A B C₀ D t l r b} H ↦ by
    have HL := (Types.isPullback_iff _ _ _ _).mp (list_map_isPullback H)
    rw [Types.isPullback_iff]
    refine ⟨ConcreteCategory.hom_ext _ _ (fun ⟨xs₁, xs₂⟩ ↦ by
        simpa using Prod.ext
          (ConcreteCategory.congr_hom HL.1 xs₁) (ConcreteCategory.congr_hom HL.1 xs₂)),
      fun ⟨xs₁, xs₂⟩ ⟨ys₁, ys₂⟩ ⟨h1, h2⟩ ↦ Prod.ext
        (HL.2.1 _ _ ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩)
        (HL.2.1 _ _ ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩),
      fun ⟨bs₁, bs₂⟩ ⟨cs₁, cs₂⟩ hbc ↦
        let ⟨xs₁, hx1b, hx1c⟩ := HL.2.2 _ _ (congrArg Prod.fst hbc)
        let ⟨xs₂, hx2b, hx2c⟩ := HL.2.2 _ _ (congrArg Prod.snd hbc)
        ⟨(xs₁, xs₂), Prod.ext hx1b hx2b, Prod.ext hx1c hx2c⟩⟩

/-- Hypergraphical hierarchical graphs `Comma treeForget listPairFunctor` (`main.tex:553-554`). -/
abbrev HGraphHyp : Type (u + 1) := Comma (treeForget.{u}) (listPairFunctor.{u})

/-- `HGraphHyp` is adhesive (`main.tex:553-554`). -/
theorem adhesive_hGraphHyp : Adhesive (HGraphHyp.{u}) :=
  adhesive_comma_treeOrder (listPairFunctor.{u})

/-- Hypergraphical `SimpleDirectedGraph`-graphs (`main.tex:553-554`). -/
abbrev SGraphHyp : Type (u + 1) := Comma (sgraphVertexForget.{u}) (listPairFunctor.{u})

/-- `SGraphHyp` is `(reg ↓ Mono, Mono ↓ ⊤)`-adhesive (`main.tex:553-554`). -/
theorem isMNAdhesive_sgraphHyp :
    IsMNAdhesive
      (commaMorphismProperty (sgraphVertexForget.{u}) (listPairFunctor.{u})
        (MorphismProperty.regularMono _) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (sgraphVertexForget.{u}) (listPairFunctor.{u})
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma_sgraph (listPairFunctor.{u})

/-- Hypergraphical `DirectedAcyclicGraph`-graphs (`main.tex:553-554`). -/
abbrev DAGHyp : Type (u + 1) := Comma (dagVertexForget.{u}) (listPairFunctor.{u})

/-- `DAGHyp` is `(dcl_d ↓ Mono, Mono ↓ ⊤)`-adhesive (`main.tex:553-554`). -/
theorem isMNAdhesive_dagHyp :
    IsMNAdhesive
      (commaMorphismProperty (dagVertexForget.{u}) (listPairFunctor.{u})
        (downwardClosedDAG.{u}) (MorphismProperty.monomorphisms _))
      (commaMorphismProperty (dagVertexForget.{u}) (listPairFunctor.{u})
        (MorphismProperty.monomorphisms _) ⊤) :=
  isMNAdhesive_comma_dag (listPairFunctor.{u})

end HypergraphicalExamples

end Papers.arxiv_2401_12638
