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

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Logic.Relation
public import Papers.arxiv_2401_12638.Constructions

import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# Directed Graphs, Simple Directed Graphs, and Downward-Closed Monomorphisms

This module formalizes directed multigraphs, simple directed graphs, the object and morphism
properties for DAGs and downward-closed monomorphisms, regular monomorphisms as induced
subgraphs, pushouts and forgetful functors on `SimpleDirectedGraph`, and $(\mathrm{reg},
\mathrm{Mono})$- and $(\mathrm{Mono}, \mathrm{reg})$-adhesivity of `SimpleDirectedGraph`
(`main.tex:518-524`) of `arXiv:2401.12638` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12638.DirectedGraph`, `adhesive_directedGraph`
- `Papers.arxiv_2401_12638.SimpleDirectedGraph`, `inducedSubgraphSGraph`,
  `regularMono_sgraph_iff_inducedSubgraph`, `sgraphVertexForget`, `sgraphEdgeForget`,
  `isMNAdhesive_sgraph_reg_mono`, `isMNAdhesive_sgraph_mono_reg`
- `Papers.arxiv_2401_12638.DirectedAcyclicGraph`, `downwardClosedDirectedGraph`,
  `downwardClosedSimpleDirectedGraph`, `downwardClosedDAG`
-/

public section

universe u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Directed Graphs, Simple Graphs, and Downward-Closed Monomorphisms -/

section Graphs

/-- The category of directed multigraphs, `WalkingParallelPair ⥤ Type u` (`.zero` = edges,
`.one` = vertices, `.left` = source, `.right` = target). -/
abbrev DirectedGraph : Type (u + 1) := WalkingParallelPair ⥤ Type u

/-- `DirectedGraph` is adhesive. -/
theorem adhesive_directedGraph : Adhesive (DirectedGraph.{u}) :=
  inferInstance

private def mkGraph {V E : Type u} (s t : E → V) : DirectedGraph.{u} where
  obj | .zero => E | .one => V
  map {X Y} f := match X, Y, f with
    | .zero, .one, .left => ↾s | .zero, .one, .right => ↾t | _, _, .id _ => 𝟙 _
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> simp <;> rfl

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

private lemma graphHom_ext {P : ObjectProperty (DirectedGraph.{u})}
    {G H : P.FullSubcategory} {f g : G ⟶ H}
    (h0 : ∀ e, f.hom.app .zero e = g.hom.app .zero e)
    (h1 : ∀ v, f.hom.app .one v = g.hom.app .one v) : f = g :=
  InducedCategory.Hom.ext <| NatTrans.ext <| funext fun j ↦ by
    cases j <;> [exact ConcreteCategory.hom_ext _ _ h0; exact ConcreteCategory.hom_ext _ _ h1]

private def singleArrowGraph : DirectedGraph.{u} :=
  mkGraph (E := PUnit.{u + 1}) (fun _ ↦ ULift.up false) (fun _ ↦ ULift.up true)

private lemma graph_mono_one_of_fullSub {P : ObjectProperty (DirectedGraph.{u})}
    (hP : P (mkGraph (E := PEmpty.{u + 1}) (V := PUnit.{u + 1}) PEmpty.elim PEmpty.elim))
    {G H : P.FullSubcategory} (f : G ⟶ H) [hf : Mono f] : Mono (f.hom.app .one) :=
  (mono_iff_injective _).mpr fun v₁ v₂ hv ↦ by
    let P₀ : P.FullSubcategory := ⟨mkGraph PEmpty.elim PEmpty.elim, hP⟩
    let u (v : G.obj.obj .one) : P₀ ⟶ G := ObjectProperty.homMk
      (mkGraphHom PEmpty.elim (fun _ ↦ v) (fun e ↦ PEmpty.elim e) (fun e ↦ PEmpty.elim e))
    exact congrArg (fun k : P₀ ⟶ G ↦ k.hom.app .one .unit)
      (hf.right_cancellation (u v₁) (u v₂)
        (graphHom_ext (fun e ↦ PEmpty.elim e) (fun _ ↦ hv)))

/-- A directed graph is *simple* if at most one edge exists between any ordered pair of
vertices. -/
def graphHasSimpleEdges (G : DirectedGraph.{u}) : Prop :=
  ∀ e₁ e₂ : G.obj .zero,
    G.map .left e₁ = G.map .left e₂ → G.map .right e₁ = G.map .right e₂ → e₁ = e₂

lemma graphHasSimpleEdges_def (G : DirectedGraph.{u}) :
    graphHasSimpleEdges G = ∀ e₁ e₂ : G.obj .zero,
      G.map .left e₁ = G.map .left e₂ → G.map .right e₁ = G.map .right e₂ → e₁ = e₂ := by rfl

@[simp] theorem graphHasSimpleEdges_iff {G : DirectedGraph.{u}} :
    graphHasSimpleEdges G ↔ ∀ e₁ e₂ : G.obj .zero,
      G.map .left e₁ = G.map .left e₂ → G.map .right e₁ = G.map .right e₂ → e₁ = e₂ := by rfl

/-- Object property selecting simple directed graphs in `DirectedGraph`. -/
def simpleDirectedGraphProperty : ObjectProperty (DirectedGraph.{u}) := graphHasSimpleEdges

lemma simpleDirectedGraphProperty_def :
    simpleDirectedGraphProperty.{u} = graphHasSimpleEdges := by rfl

@[simp] theorem mem_simpleDirectedGraphProperty_iff {G : DirectedGraph.{u}} :
    simpleDirectedGraphProperty G ↔ graphHasSimpleEdges G := by rfl

/-- The full subcategory of simple directed graphs. -/
abbrev SimpleDirectedGraph : Type (u + 1) := simpleDirectedGraphProperty.{u}.FullSubcategory

/-- Directed adjacency relation `u → v` in a directed graph `G`. -/
def graphStep (G : DirectedGraph.{u}) (u v : G.obj .one) : Prop :=
  ∃ e : G.obj .zero, G.map .left e = u ∧ G.map .right e = v

lemma graphStep_def (G : DirectedGraph.{u}) (u v : G.obj .one) :
    graphStep G u v = ∃ e : G.obj .zero, G.map .left e = u ∧ G.map .right e = v := by rfl

@[simp] theorem graphStep_iff {G : DirectedGraph.{u}} {u v : G.obj .one} :
    graphStep G u v ↔ ∃ e : G.obj .zero, G.map .left e = u ∧ G.map .right e = v := by rfl

/-- A directed graph is *acyclic* if it contains no nonempty directed cycle (`k ≥ 1`). -/
def graphIsAcyclic (G : DirectedGraph.{u}) : Prop :=
  ∀ v : G.obj .one, ¬ Relation.TransGen (graphStep G) v v

lemma graphIsAcyclic_def (G : DirectedGraph.{u}) :
    graphIsAcyclic G = ∀ v : G.obj .one, ¬ Relation.TransGen (graphStep G) v v := by rfl

@[simp] theorem graphIsAcyclic_iff {G : DirectedGraph.{u}} :
    graphIsAcyclic G ↔ ∀ v : G.obj .one, ¬ Relation.TransGen (graphStep G) v v := by rfl

/-- Object property selecting directed acyclic graphs in `DirectedGraph`. -/
def dagProperty : ObjectProperty (DirectedGraph.{u}) := graphIsAcyclic

lemma dagProperty_def : dagProperty.{u} = graphIsAcyclic := by rfl

@[simp] theorem mem_dagProperty_iff {G : DirectedGraph.{u}} :
    dagProperty G ↔ graphIsAcyclic G := by rfl

/-- The full subcategory of directed acyclic graphs. -/
abbrev DirectedAcyclicGraph : Type (u + 1) := dagProperty.{u}.FullSubcategory

/-- A monomorphism `f : G ⟶ H` in `DirectedGraph` is *downward closed* (`\rta`) if every edge of
`H` whose target lies in the image of `f` on vertices already lies in the image of `f` on
edges. -/
def downwardClosedDirectedGraph : MorphismProperty (DirectedGraph.{u}) :=
  fun _ H f ↦ Mono f ∧ ∀ e : H.obj .zero,
    H.map .right e ∈ Set.range (f.app .one) → e ∈ Set.range (f.app .zero)

lemma downwardClosedDirectedGraph_def :
    downwardClosedDirectedGraph.{u} = fun (_ H : DirectedGraph.{u}) (f : _ ⟶ H) ↦
      Mono f ∧ ∀ e : H.obj .zero,
        H.map .right e ∈ Set.range (f.app .one) → e ∈ Set.range (f.app .zero) := by rfl

@[simp] theorem mem_downwardClosedDirectedGraph_iff {G H : DirectedGraph.{u}} {f : G ⟶ H} :
    downwardClosedDirectedGraph f ↔ Mono f ∧ ∀ e : H.obj .zero,
      H.map .right e ∈ Set.range (f.app .one) → e ∈ Set.range (f.app .zero) := by rfl

/-- Downward-closed monomorphisms in `SimpleDirectedGraph` (`\rt`). -/
def downwardClosedSimpleDirectedGraph : MorphismProperty (SimpleDirectedGraph.{u}) :=
  fun _ _ f ↦ downwardClosedDirectedGraph f.hom

lemma downwardClosedSimpleDirectedGraph_def :
    downwardClosedSimpleDirectedGraph.{u} =
      fun _ _ f ↦ downwardClosedDirectedGraph f.hom := by rfl

@[simp] theorem mem_downwardClosedSimpleDirectedGraph_iff
    {G H : SimpleDirectedGraph.{u}} {f : G ⟶ H} :
    downwardClosedSimpleDirectedGraph f ↔ downwardClosedDirectedGraph f.hom := by rfl

/-- Downward-closed monomorphisms in `DirectedAcyclicGraph` (`\rtd`). -/
def downwardClosedDAG : MorphismProperty (DirectedAcyclicGraph.{u}) :=
  fun _ _ f ↦ downwardClosedDirectedGraph f.hom

lemma downwardClosedDAG_def :
    downwardClosedDAG.{u} = fun _ _ f ↦ downwardClosedDirectedGraph f.hom := by rfl

@[simp] theorem mem_downwardClosedDAG_iff {G H : DirectedAcyclicGraph.{u}} {f : G ⟶ H} :
    downwardClosedDAG f ↔ downwardClosedDirectedGraph f.hom := by rfl

private def mkSimpleGraph {V E : Type u} (s t : E → V)
    (h : ∀ e₁ e₂, s e₁ = s e₂ → t e₁ = t e₂ → e₁ = e₂) : SimpleDirectedGraph.{u} :=
  ⟨mkGraph s t, mem_simpleDirectedGraphProperty_iff.mpr h⟩

instance : simpleDirectedGraphProperty.{u}.IsClosedUnderIsomorphisms where
  of_iso {G H} e hG := by
    rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hG ⊢
    intro e₁ e₂ hs ht
    have hinj := ((isIso_iff_bijective (e.hom.app .one)).mp inferInstance).1
    have hinv (x) : e.hom.app .zero (e.inv.app .zero x) = x :=
      congrArg (fun φ : H ⟶ H ↦ φ.app .zero x) e.inv_hom_id
    rw [← hinv e₁, ← hinv e₂]
    exact congrArg (e.hom.app .zero) (hG _ _
      (hinj (by rw [← gsrc, ← gsrc, hinv, hinv, hs]))
      (hinj (by rw [← gtgt, ← gtgt, hinv, hinv, ht])))

instance : simpleDirectedGraphProperty.{u}.IsClosedUnderLimitsOfShape WalkingCospan :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' fun _ h ↦ by
    rcases h with ⟨F, hF⟩
    rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff]
    intro e₁ e₂ hs ht
    let hc := isLimitOfPreserves ((evaluation _ _).obj .zero) (limit.isLimit F)
    have hmorph : (↾fun _ : PUnit.{u + 1} ↦ e₁) = (↾fun _ : PUnit.{u + 1} ↦ e₂) :=
      hc.hom_ext fun j ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        have hj := mem_simpleDirectedGraphProperty_iff.mp (hF j)
        rw [graphHasSimpleEdges_iff] at hj
        exact hj _ _
          (by
            change (F.obj j).map .left (((limit.cone F).π.app j).app .zero e₁) =
              (F.obj j).map .left (((limit.cone F).π.app j).app .zero e₂)
            rw [gsrc, gsrc]; exact congrArg (((limit.cone F).π.app j).app .one) hs)
          (by
            change (F.obj j).map .right (((limit.cone F).π.app j).app .zero e₁) =
              (F.obj j).map .right (((limit.cone F).π.app j).app .zero e₂)
            rw [gtgt, gtgt]; exact congrArg (((limit.cone F).π.app j).app .one) ht)
    exact congrArg (fun φ : PUnit.{u + 1} ⟶ (limit F).obj .zero ↦ φ PUnit.unit) hmorph

private lemma sgraph_mono_of_mono_vertex {G H : SimpleDirectedGraph.{u}} (f : G ⟶ H)
    (hf : Mono (f.hom.app .one)) : Mono f.hom := by
  have hinjV := (mono_iff_injective _).mp hf
  rw [NatTrans.mono_iff_mono_app]; rintro (_ | _)
  · rw [mono_iff_injective]; intro e₁ e₂ he
    have hG := G.property
    rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hG
    exact hG e₁ e₂ (hinjV (by rw [← gsrc, he, gsrc])) (hinjV (by rw [← gtgt, he, gtgt]))
  · exact hf

private lemma sgraph_mono_iff {G H : SimpleDirectedGraph.{u}} (f : G ⟶ H) :
    Mono f ↔ Mono f.hom :=
  ⟨fun _ ↦ sgraph_mono_of_mono_vertex f (graph_mono_one_of_fullSub (fun e ↦ PEmpty.elim e) f),
    fun hf ↦ simpleDirectedGraphProperty.ι.mono_of_mono_map hf⟩

/-- Induced-subgraph characterization of regular monomorphisms in `SimpleDirectedGraph`:
a monomorphism whose edge image contains every edge of `H` having both endpoints in the image
of `f` on vertices. -/
def inducedSubgraphSGraph : MorphismProperty (SimpleDirectedGraph.{u}) :=
  fun _ H f ↦ Mono f.hom ∧ ∀ e : H.obj.obj .zero,
    H.obj.map .left e ∈ Set.range (f.hom.app .one) →
    H.obj.map .right e ∈ Set.range (f.hom.app .one) →
    e ∈ Set.range (f.hom.app .zero)

lemma inducedSubgraphSGraph_def :
    inducedSubgraphSGraph.{u} = fun (_ H : SimpleDirectedGraph.{u}) (f : _ ⟶ H) ↦
      Mono f.hom ∧ ∀ e : H.obj.obj .zero,
        H.obj.map .left e ∈ Set.range (f.hom.app .one) →
        H.obj.map .right e ∈ Set.range (f.hom.app .one) →
        e ∈ Set.range (f.hom.app .zero) := by rfl

@[simp] theorem mem_inducedSubgraphSGraph_iff {G H : SimpleDirectedGraph.{u}} {f : G ⟶ H} :
    inducedSubgraphSGraph f ↔ Mono f.hom ∧ ∀ e : H.obj.obj .zero,
      H.obj.map .left e ∈ Set.range (f.hom.app .one) →
      H.obj.map .right e ∈ Set.range (f.hom.app .one) →
      e ∈ Set.range (f.hom.app .zero) := by rfl

/-- Regular monomorphisms in `SimpleDirectedGraph` coincide with induced subgraphs. -/
theorem regularMono_sgraph_iff_inducedSubgraph {G H : SimpleDirectedGraph.{u}} (f : G ⟶ H) :
    MorphismProperty.regularMono (SimpleDirectedGraph.{u}) f ↔ inducedSubgraphSGraph f := by
  rw [MorphismProperty.regularMono_iff, mem_inducedSubgraphSGraph_iff]
  constructor
  · rintro ⟨⟨r⟩⟩; have _ : Mono f := r.mono
    refine ⟨(sgraph_mono_iff f).mp inferInstance, fun e ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ?_⟩
    have hZ := r.Z.property
    rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hZ
    have heq : r.left.hom.app .zero e = r.right.hom.app .zero e := hZ _ _
      (by simpa [gsrc, ← hv₁] using congrArg (fun k : G ⟶ r.Z ↦ k.hom.app .one v₁) r.w)
      (by simpa [gtgt, ← hv₂] using congrArg (fun k : G ⟶ r.Z ↦ k.hom.app .one v₂) r.w)
    let P : SimpleDirectedGraph.{u} := ⟨singleArrowGraph, fun _ _ _ _ ↦ rfl⟩
    let k : P ⟶ H := ObjectProperty.homMk (mkGraphHom (fun _ ↦ e)
      (fun b ↦ if b.down then H.obj.map .right e else H.obj.map .left e)
      (fun _ ↦ rfl) (fun _ ↦ rfl))
    have hk : k ≫ r.left = k ≫ r.right := graphHom_ext (fun _ ↦ heq) (fun b ↦ by
      rcases b with ⟨_ | _⟩
      · change r.left.hom.app .one (H.obj.map .left e) =
          r.right.hom.app .one (H.obj.map .left e)
        rw [← hv₁]; exact congrArg (fun m : G ⟶ r.Z ↦ m.hom.app .one v₁) r.w
      · change r.left.hom.app .one (H.obj.map .right e) =
          r.right.hom.app .one (H.obj.map .right e)
        rw [← hv₂]; exact congrArg (fun m : G ⟶ r.Z ↦ m.hom.app .one v₂) r.w)
    exact ⟨(Fork.IsLimit.lift r.isLimit k hk).hom.app .zero .unit,
      congrArg (fun m : P ⟶ H ↦ m.hom.app .zero .unit)
        (Fork.IsLimit.lift_ι r.isLimit : Fork.IsLimit.lift r.isLimit k hk ≫ f = k)⟩
  · rintro ⟨hf, hind⟩
    have hinjV : Function.Injective (f.hom.app .one) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f.hom).mp hf .one)
    have hinjE : Function.Injective (f.hom.app .zero) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f.hom).mp hf .zero)
    let VZ := Types.Pushout (f.hom.app .one) (f.hom.app .one)
    let Z : SimpleDirectedGraph.{u} := mkSimpleGraph (Prod.fst : VZ × VZ → VZ) Prod.snd
      (fun _ _ hs ht ↦ Prod.ext hs ht)
    let p₁V := Types.Pushout.inl (f.hom.app .one) (f.hom.app .one)
    let p₂V := Types.Pushout.inr (f.hom.app .one) (f.hom.app .one)
    let p₁ : H ⟶ Z := ObjectProperty.homMk (mkGraphHom
      (fun e ↦ (p₁V (H.obj.map .left e), p₁V (H.obj.map .right e)))
      p₁V (fun _ ↦ rfl) (fun _ ↦ rfl))
    let p₂ : H ⟶ Z := ObjectProperty.homMk (mkGraphHom
      (fun e ↦ (p₂V (H.obj.map .left e), p₂V (H.obj.map .right e)))
      p₂V (fun _ ↦ rfl) (fun _ ↦ rfl))
    have hc := ConcreteCategory.congr_hom
      (Types.Pushout.condition (f.hom.app .one) (f.hom.app .one))
    have hw : f ≫ p₁ = f ≫ p₂ := graphHom_ext
      (fun x ↦ Prod.ext
        (by
          change p₁V (H.obj.map .left (f.hom.app .zero x)) =
            p₂V (H.obj.map .left (f.hom.app .zero x))
          rw [gsrc]; exact hc _)
        (by
          change p₁V (H.obj.map .right (f.hom.app .zero x)) =
            p₂V (H.obj.map .right (f.hom.app .zero x))
          rw [gtgt]; exact hc _)) hc
    have _ : Mono (f.hom.app .one) := (mono_iff_injective _).mpr hinjV
    have hinl_inr := Types.Pushout.inl_eq_inr_iff (f.hom.app .one) (f.hom.app .one)
    have hV (s : Fork p₁ p₂) (v : s.pt.obj.obj .one) :
        ∃ a, f.hom.app .one a = s.ι.hom.app .one v :=
      let ⟨a, ha, _⟩ := (hinl_inr _ _).mp
        (congrArg (fun m : _ ⟶ Z ↦ m.hom.app .one v) s.condition); ⟨a, ha⟩
    have hE (s : Fork p₁ p₂) (e : s.pt.obj.obj .zero) :
        ∃ a, f.hom.app .zero a = s.ι.hom.app .zero e :=
      hind (s.ι.hom.app .zero e) (by rw [gsrc]; exact ⟨_, (hV s _).choose_spec⟩)
        (by rw [gtgt]; exact ⟨_, (hV s _).choose_spec⟩)
    refine ⟨⟨⟨Z, p₁, p₂, hw, Fork.IsLimit.mk _ (fun s ↦ ObjectProperty.homMk (mkGraphHom
        (fun e ↦ (hE s e).choose) (fun v ↦ (hV s v).choose)
        (fun e ↦ hinjV ((hV s _).choose_spec.trans ((gsrc s.ι.hom e).symm.trans
          ((congrArg (H.obj.map .left) (hE s e).choose_spec.symm).trans
            (gsrc f.hom (hE s e).choose)))))
        (fun e ↦ hinjV ((hV s _).choose_spec.trans ((gtgt s.ι.hom e).symm.trans
          ((congrArg (H.obj.map .right) (hE s e).choose_spec.symm).trans
            (gtgt f.hom (hE s e).choose)))))))
      (fun s ↦ graphHom_ext (fun x ↦ (hE s x).choose_spec) (fun x ↦ (hV s x).choose_spec))
      (fun s m hm ↦ graphHom_ext
        (fun x ↦ hinjE ((congrArg (fun k : s.pt ⟶ H ↦ k.hom.app .zero x) hm).trans
          (hE s x).choose_spec.symm))
        (fun x ↦ hinjV ((congrArg (fun k : s.pt ⟶ H ↦ k.hom.app .one x) hm).trans
          (hV s x).choose_spec.symm)))⟩⟩⟩

private noncomputable def sgraphPushoutCocone {A B C₀ : SimpleDirectedGraph.{u}}
    (f : A ⟶ B) (g : A ⟶ C₀) : PushoutCocone f g :=
  let fV := f.hom.app .one; let gV := g.hom.app .one
  let VD := Types.Pushout fV gV
  let inlV : B.obj.obj .one → VD := Types.Pushout.inl fV gV
  let inrV : C₀.obj.obj .one → VD := Types.Pushout.inr fV gV
  let ED := { p : VD × VD //
    (∃ e, inlV (B.obj.map .left e) = p.1 ∧ inlV (B.obj.map .right e) = p.2) ∨
    (∃ e, inrV (C₀.obj.map .left e) = p.1 ∧ inrV (C₀.obj.map .right e) = p.2) }
  let D := mkSimpleGraph (fun e : ED ↦ e.1.1) (fun e : ED ↦ e.1.2)
    (fun _ _ hs ht ↦ Subtype.ext (Prod.ext hs ht))
  let inl : B ⟶ D := ObjectProperty.homMk (mkGraphHom
    (fun e ↦ ⟨(inlV (B.obj.map .left e), inlV (B.obj.map .right e)), Or.inl ⟨e, rfl, rfl⟩⟩)
    inlV (fun _ ↦ rfl) (fun _ ↦ rfl))
  let inr : C₀ ⟶ D := ObjectProperty.homMk (mkGraphHom
    (fun e ↦ ⟨(inrV (C₀.obj.map .left e), inrV (C₀.obj.map .right e)), Or.inr ⟨e, rfl, rfl⟩⟩)
    inrV (fun _ ↦ rfl) (fun _ ↦ rfl))
  PushoutCocone.mk inl inr (by
    have hc := ConcreteCategory.congr_hom (Types.Pushout.condition fV gV)
    ext j x; cases j with
    | zero =>
      apply Subtype.ext; apply Prod.ext
      · change inlV (B.obj.map .left (f.hom.app .zero x)) =
          inrV (C₀.obj.map .left (g.hom.app .zero x))
        rw [gsrc, gsrc]; exact hc _
      · change inlV (B.obj.map .right (f.hom.app .zero x)) =
          inrV (C₀.obj.map .right (g.hom.app .zero x))
        rw [gtgt, gtgt]; exact hc _
    | one => exact hc x)

private noncomputable def isColimitSGraphPushoutCocone {A B C₀ : SimpleDirectedGraph.{u}}
    (f : A ⟶ B) (g : A ⟶ C₀) : IsColimit (sgraphPushoutCocone f g) := by
  dsimp only [sgraphPushoutCocone]
  let fV := f.hom.app .one; let gV := g.hom.app .one
  let inlV : B.obj.obj .one → Types.Pushout fV gV := Types.Pushout.inl fV gV
  let inrV : C₀.obj.obj .one → Types.Pushout fV gV := Types.Pushout.inr fV gV
  let colV := Types.Pushout.isColimitCocone fV gV
  let descV (s : PushoutCocone f g) : Types.Pushout fV gV ⟶ s.pt.obj.obj .one :=
    colV.desc (PushoutCocone.mk (s.inl.hom.app .one) (s.inr.hom.app .one) (by
      ext x; exact congrArg (fun k : A ⟶ s.pt ↦ k.hom.app .one x) s.condition))
  have hV1 (s : PushoutCocone f g) (x) : descV s (inlV x) = s.inl.hom.app .one x :=
    ConcreteCategory.congr_hom (colV.fac _ WalkingSpan.left) x
  have hV2 (s : PushoutCocone f g) (x) : descV s (inrV x) = s.inr.hom.app .one x :=
    ConcreteCategory.congr_hom (colV.fac _ WalkingSpan.right) x
  let ED := { p : Types.Pushout fV gV × Types.Pushout fV gV //
    (∃ e, inlV (B.obj.map .left e) = p.1 ∧ inlV (B.obj.map .right e) = p.2) ∨
    (∃ e, inrV (C₀.obj.map .left e) = p.1 ∧ inrV (C₀.obj.map .right e) = p.2) }
  let descE (s : PushoutCocone f g) (e : ED) : s.pt.obj.obj .zero := by
    classical
    exact if h : ∃ eB, inlV (B.obj.map .left eB) = e.1.1 ∧ inlV (B.obj.map .right eB) = e.1.2
      then s.inl.hom.app .zero h.choose else s.inr.hom.app .zero ((e.2.resolve_left h).choose)
  have hsrc (s : PushoutCocone f g) (e : ED) :
      descV s e.1.1 = s.pt.obj.map .left (descE s e) := by
    dsimp only [descE]; split_ifs with h
    · exact (congrArg (descV s) h.choose_spec.1).symm.trans (by rw [hV1, gsrc])
    · exact (congrArg (descV s) (e.2.resolve_left h).choose_spec.1).symm.trans
        (by rw [hV2, gsrc])
  have htgt (s : PushoutCocone f g) (e : ED) :
      descV s e.1.2 = s.pt.obj.map .right (descE s e) := by
    dsimp only [descE]; split_ifs with h
    · exact (congrArg (descV s) h.choose_spec.2).symm.trans (by rw [hV1, gtgt])
    · exact (congrArg (descV s) (e.2.resolve_left h).choose_spec.2).symm.trans
        (by rw [hV2, gtgt])
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ ObjectProperty.homMk (mkGraphHom (descE s) (descV s) (hsrc s) (htgt s)))
    (fun s ↦ by
      have hS := s.pt.property
      rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hS
      ext j x; cases j with
      | zero =>
        change descE s ⟨(inlV _, inlV _), _⟩ = s.inl.hom.app .zero x
        exact hS _ _ (by rw [← hsrc s _, hV1, gsrc]) (by rw [← htgt s _, hV1, gtgt])
      | one => exact hV1 s x)
    (fun s ↦ by
      have hS := s.pt.property
      rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hS
      ext j x; cases j with
      | zero =>
        change descE s ⟨(inrV _, inrV _), _⟩ = s.inr.hom.app .zero x
        exact hS _ _ (by rw [← hsrc s _, hV2, gsrc]) (by rw [← htgt s _, hV2, gtgt])
      | one => exact hV2 s x)
    (fun s m hm1 hm2 ↦ by
      have hmV : m.hom.app .one = descV s := PushoutCocone.IsColimit.hom_ext colV
        (congrArg (fun k : _ ⟶ s.pt ↦ k.hom.app .one) hm1)
        (congrArg (fun k : _ ⟶ s.pt ↦ k.hom.app .one) hm2)
      have hS := s.pt.property
      rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hS
      ext j x; cases j with
      | zero =>
        change m.hom.app .zero x = descE s x
        exact hS _ _ (by rw [gsrc, hmV]; exact hsrc s x) (by rw [gtgt, hmV]; exact htgt s x)
      | one => exact congrArg (fun φ : _ ⟶ s.pt.obj.obj .one ↦ φ x) hmV)

instance : HasPushouts (SimpleDirectedGraph.{u}) where
  has_colimit F := by
    have _ : HasPushout (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd) :=
      ⟨⟨⟨sgraphPushoutCocone _ _, isColimitSGraphPushoutCocone _ _⟩⟩⟩
    exact hasColimit_of_iso (diagramIsoSpan F)

/-- `SimpleDirectedGraph` vertex forgetful functor `G ↦ V_G`. -/
@[expose] def sgraphVertexForget : SimpleDirectedGraph.{u} ⥤ Type u :=
  simpleDirectedGraphProperty.ι ⋙ (evaluation _ _).obj .one

lemma sgraphVertexForget_def :
    sgraphVertexForget.{u} = simpleDirectedGraphProperty.ι ⋙ (evaluation _ _).obj .one := by rfl

@[simp]
theorem sgraphVertexForget_obj (G : SimpleDirectedGraph.{u}) :
    sgraphVertexForget.obj G = G.obj.obj .one := by rfl

@[simp]
theorem sgraphVertexForget_map {G H : SimpleDirectedGraph.{u}} (f : G ⟶ H) :
    sgraphVertexForget.map f = f.hom.app .one := by rfl

/-- `SimpleDirectedGraph` edge forgetful functor `G ↦ E_G`. -/
@[expose] def sgraphEdgeForget : SimpleDirectedGraph.{u} ⥤ Type u :=
  simpleDirectedGraphProperty.ι ⋙ (evaluation _ _).obj .zero

lemma sgraphEdgeForget_def :
    sgraphEdgeForget.{u} = simpleDirectedGraphProperty.ι ⋙ (evaluation _ _).obj .zero := by rfl

@[simp]
theorem sgraphEdgeForget_obj (G : SimpleDirectedGraph.{u}) :
    sgraphEdgeForget.obj G = G.obj.obj .zero := by rfl

@[simp]
theorem sgraphEdgeForget_map {G H : SimpleDirectedGraph.{u}} (f : G ⟶ H) :
    sgraphEdgeForget.map f = f.hom.app .zero := by rfl

instance : PreservesLimitsOfShape WalkingCospan (sgraphVertexForget.{u}) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (simpleDirectedGraphProperty.ι ⋙ (evaluation _ _).obj .one))

instance : PreservesLimitsOfShape WalkingCospan (sgraphEdgeForget.{u}) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (simpleDirectedGraphProperty.ι ⋙ (evaluation _ _).obj .zero))

instance : PreservesColimitsOfShape WalkingSpan (sgraphVertexForget.{u}) where
  preservesColimit {K} := by
    let f := K.map WalkingSpan.Hom.fst; let g := K.map WalkingSpan.Hom.snd
    have _ : PreservesColimit (span f g) sgraphVertexForget :=
      (IsPushout.of_isColimit (isColimitSGraphPushoutCocone f g)).preservesColimit_span_iff.mpr
        (IsPushout.of_isColimit (Types.Pushout.isColimitCocone
          (f.hom.app .one) (g.hom.app .one)))
    exact preservesColimit_of_iso_diagram sgraphVertexForget (diagramIsoSpan K).symm

private lemma directedGraph_isPushout_of_eval {A B C₀ D : DirectedGraph.{u}}
    {f : A ⟶ B} {g : A ⟶ C₀} {inl : B ⟶ D} {inr : C₀ ⟶ D} (hw : f ≫ inl = g ≫ inr)
    (H0 : IsPushout (f.app .zero) (g.app .zero) (inl.app .zero) (inr.app .zero))
    (H1 : IsPushout (f.app .one) (g.app .one) (inl.app .one) (inr.app .one)) :
    IsPushout f g inl inr := by
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ by
    have w0 : f.app .zero ≫ s.inl.app .zero = g.app .zero ≫ s.inr.app .zero :=
      congrArg (fun k : A ⟶ s.pt ↦ k.app .zero) s.condition
    have w1 : f.app .one ≫ s.inl.app .one = g.app .one ≫ s.inr.app .one :=
      congrArg (fun k : A ⟶ s.pt ↦ k.app .one) s.condition
    let d0 := H0.desc (s.inl.app .zero) (s.inr.app .zero) w0
    let d1 := H1.desc (s.inl.app .one) (s.inr.app .one) w1
    have h0l : inl.app .zero ≫ d0 = s.inl.app .zero := H0.inl_desc _ _ w0
    have h0r : inr.app .zero ≫ d0 = s.inr.app .zero := H0.inr_desc _ _ w0
    have h1l : inl.app .one ≫ d1 = s.inl.app .one := H1.inl_desc _ _ w1
    have h1r : inr.app .one ≫ d1 = s.inr.app .one := H1.inr_desc _ _ w1
    refine mkGraphHom d0 d1
      (fun e ↦ congrArg (fun φ : D.obj .zero ⟶ s.pt.obj .one ↦ φ e)
        (show D.map .left ≫ d1 = d0 ≫ s.pt.map .left from H0.hom_ext
          (by rw [← inl.naturality_assoc, h1l, s.inl.naturality, reassoc_of% h0l])
          (by rw [← inr.naturality_assoc, h1r, s.inr.naturality, reassoc_of% h0r])))
      (fun e ↦ congrArg (fun φ : D.obj .zero ⟶ s.pt.obj .one ↦ φ e)
        (show D.map .right ≫ d1 = d0 ≫ s.pt.map .right from H0.hom_ext
          (by rw [← inl.naturality_assoc, h1l, s.inl.naturality, reassoc_of% h0l])
          (by rw [← inr.naturality_assoc, h1r, s.inr.naturality, reassoc_of% h0r]))))
    (fun _ ↦ NatTrans.ext <| funext fun j ↦ by
      cases j <;> [exact H0.inl_desc _ _ _; exact H1.inl_desc _ _ _])
    (fun _ ↦ NatTrans.ext <| funext fun j ↦ by
      cases j <;> [exact H0.inr_desc _ _ _; exact H1.inr_desc _ _ _])
    (fun s m hm1 hm2 ↦ NatTrans.ext <| funext fun j ↦ by
      cases j
      · exact H0.hom_ext ((congrArg (fun k : B ⟶ s.pt ↦ k.app .zero) hm1).trans
          (H0.inl_desc _ _ _).symm) ((congrArg (fun k : C₀ ⟶ s.pt ↦ k.app .zero) hm2).trans
          (H0.inr_desc _ _ _).symm)
      · exact H1.hom_ext ((congrArg (fun k : B ⟶ s.pt ↦ k.app .one) hm1).trans
          (H1.inl_desc _ _ _).symm) ((congrArg (fun k : C₀ ⟶ s.pt ↦ k.app .one) hm2).trans
          (H1.inr_desc _ _ _).symm))⟩⟩

private lemma sgraph_preservesColimit_span {A B C₀ : SimpleDirectedGraph.{u}}
    (f : A ⟶ B) (g : A ⟶ C₀) (hf : Mono f) (hg : Mono g)
    (hind : inducedSubgraphSGraph f ∨ inducedSubgraphSGraph g) :
    PreservesColimit (span f g) simpleDirectedGraphProperty.ι := by
  let C := sgraphPushoutCocone f g
  have hc := isColimitSGraphPushoutCocone f g
  refine (IsPushout.of_isColimit hc).preservesColimit_span_iff.mpr
    (directedGraph_isPushout_of_eval (congrArg InducedCategory.Hom.hom C.condition) ?_ ?_)
  · have hf' := (sgraph_mono_iff f).mp hf; have hg' := (sgraph_mono_iff g).mp hg
    have hinj_fV : Function.Injective (f.hom.app .one) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f.hom).mp hf' .one)
    have hinj_gV : Function.Injective (g.hom.app .one) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app g.hom).mp hg' .one)
    have _ : Mono (f.hom.app .one) := (mono_iff_injective _).mpr hinj_fV
    have _ : Mono (g.hom.app .one) := (mono_iff_injective _).mpr hinj_gV
    have H1 := IsPushout.of_isColimit (Types.Pushout.isColimitCocone
      (f.hom.app .one) (g.hom.app .one))
    have hinj_inlV :
        Function.Injective (Types.Pushout.inl (f.hom.app .one) (g.hom.app .one)) :=
      (mono_iff_injective _).mp (Adhesive.mono_of_isPushout_of_mono_right H1)
    have hinj_inrV :
        Function.Injective (Types.Pushout.inr (f.hom.app .one) (g.hom.app .one)) :=
      (mono_iff_injective _).mp (Adhesive.mono_of_isPushout_of_mono_left H1)
    have hB := B.property; rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hB
    have hC := C₀.property; rw [mem_simpleDirectedGraphProperty_iff, graphHasSimpleEdges_iff] at hC
    have hinl_inr := Types.Pushout.inl_eq_inr_iff (f.hom.app .one) (g.hom.app .one)
    have hCw : (f.hom.app .zero ≫ C.inl.hom.app .zero) =
        (g.hom.app .zero ≫ C.inr.hom.app .zero) :=
      congrArg (fun k : A ⟶ C.pt ↦ k.hom.app .zero) C.condition
    dsimp only [C, sgraphPushoutCocone] at hCw ⊢
    let fV := f.hom.app .one; let gV := g.hom.app .one
    let inlV := Types.Pushout.inl fV gV; let inrV := Types.Pushout.inr fV gV
    let ED := { p : Types.Pushout fV gV × Types.Pushout fV gV //
      (∃ e, inlV (B.obj.map .left e) = p.1 ∧ inlV (B.obj.map .right e) = p.2) ∨
      (∃ e, inrV (C₀.obj.map .left e) = p.1 ∧ inrV (C₀.obj.map .right e) = p.2) }
    let descE (s : PushoutCocone (f.hom.app .zero) (g.hom.app .zero)) (e : ED) : s.pt := by
      classical
      exact if h : ∃ eB, inlV (B.obj.map .left eB) = e.1.1 ∧ inlV (B.obj.map .right eB) = e.1.2
        then s.inl h.choose else s.inr (e.2.resolve_left h).choose
    have h_inl (s : PushoutCocone (f.hom.app .zero) (g.hom.app .zero)) (eB) :
        descE s ⟨(inlV (B.obj.map .left eB), inlV (B.obj.map .right eB)), Or.inl ⟨eB, rfl, rfl⟩⟩ =
          s.inl eB := by
      dsimp only [descE]; split_ifs with h
      · exact congrArg s.inl (hB _ _ (hinj_inlV h.choose_spec.1) (hinj_inlV h.choose_spec.2))
      · exact False.elim (h ⟨eB, rfl, rfl⟩)
    have h_inr (s : PushoutCocone (f.hom.app .zero) (g.hom.app .zero)) (eC) :
        descE s ⟨(inrV (C₀.obj.map .left eC), inrV (C₀.obj.map .right eC)),
          Or.inr ⟨eC, rfl, rfl⟩⟩ = s.inr eC := by
      dsimp only [descE]; split_ifs with h
      · have ⟨hsB, htB⟩ := h.choose_spec
        obtain ⟨a₁, ha1f, ha1g⟩ := (hinl_inr _ _).mp hsB
        obtain ⟨a₂, ha2f, ha2g⟩ := (hinl_inr _ _).mp htB
        rcases hind with hf_ind | hg_ind
        · rw [mem_inducedSubgraphSGraph_iff] at hf_ind
          obtain ⟨eA, heA⟩ := hf_ind.2 h.choose ⟨a₁, ha1f⟩ ⟨a₂, ha2f⟩
          have ha1 : A.obj.map .left eA = a₁ := hinj_fV (by rw [← gsrc, heA, ha1f])
          have ha2 : A.obj.map .right eA = a₂ := hinj_fV (by rw [← gtgt, heA, ha2f])
          have heC : g.hom.app .zero eA = eC :=
            hC _ _ (by rw [gsrc, ha1, ha1g]) (by rw [gtgt, ha2, ha2g])
          rw [← heA, ← heC]; exact ConcreteCategory.congr_hom s.condition eA
        · rw [mem_inducedSubgraphSGraph_iff] at hg_ind
          obtain ⟨eA, heA⟩ := hg_ind.2 eC ⟨a₁, ha1g⟩ ⟨a₂, ha2g⟩
          have ha1 : A.obj.map .left eA = a₁ := hinj_gV (by rw [← gsrc, heA, ha1g])
          have ha2 : A.obj.map .right eA = a₂ := hinj_gV (by rw [← gtgt, heA, ha2g])
          have heB : f.hom.app .zero eA = h.choose :=
            hB _ _ (by rw [gsrc, ha1, ha1f]) (by rw [gtgt, ha2, ha2f])
          rw [← heB, ← heA]; exact ConcreteCategory.congr_hom s.condition eA
      · let e0 : ED := ⟨(inrV (C₀.obj.map .left eC), inrV (C₀.obj.map .right eC)),
          Or.inr ⟨eC, rfl, rfl⟩⟩
        have hs := (e0.2.resolve_left h).choose_spec
        exact congrArg s.inr (hC _ _ (hinj_inrV hs.1) (hinj_inrV hs.2))
    refine ⟨⟨hCw⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ↾descE s)
      (fun s ↦ by ext eB; exact h_inl s eB) (fun s ↦ by ext eC; exact h_inr s eC)
      (fun s m hm1 hm2 ↦ by
        ext e; rcases e with ⟨⟨u, v⟩, ⟨eB, hu, hv⟩ | ⟨eC, hu, hv⟩⟩
        · have he_eq : (⟨(u, v), Or.inl ⟨eB, hu, hv⟩⟩ : ED) =
              ⟨(inlV (B.obj.map .left eB), inlV (B.obj.map .right eB)),
                Or.inl ⟨eB, rfl, rfl⟩⟩ := Subtype.ext (Prod.ext hu.symm hv.symm)
          rw [he_eq]; exact (ConcreteCategory.congr_hom hm1 eB).trans (h_inl s eB).symm
        · have he_eq : (⟨(u, v), Or.inr ⟨eC, hu, hv⟩⟩ : ED) =
              ⟨(inrV (C₀.obj.map .left eC), inrV (C₀.obj.map .right eC)),
                Or.inr ⟨eC, rfl, rfl⟩⟩ := Subtype.ext (Prod.ext hu.symm hv.symm)
          rw [he_eq]; exact (ConcreteCategory.congr_hom hm2 eC).trans (h_inr s eC).symm)⟩⟩
  · exact IsPushout.of_isColimit
      (Types.Pushout.isColimitCocone (f.hom.app .one) (g.hom.app .one))

private lemma regularMono_sgraph_comp :
    (MorphismProperty.regularMono (SimpleDirectedGraph.{u})).IsStableUnderComposition where
  comp_mem {A B C₀} f g hf hg := by
    rw [regularMono_sgraph_iff_inducedSubgraph, mem_inducedSubgraphSGraph_iff] at hf hg ⊢
    have _ : Mono f.hom := hf.1; have _ : Mono g.hom := hg.1
    have hinj_gV : Function.Injective (g.hom.app .one) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app g.hom).mp hg.1 .one)
    refine ⟨by change Mono (f.hom ≫ g.hom); infer_instance, fun e ⟨a₁, ha1⟩ ⟨a₂, ha2⟩ ↦ ?_⟩
    change g.hom.app .one (f.hom.app .one a₁) = _ at ha1
    change g.hom.app .one (f.hom.app .one a₂) = _ at ha2
    obtain ⟨eB, heB⟩ := hg.2 e ⟨f.hom.app .one a₁, ha1⟩ ⟨f.hom.app .one a₂, ha2⟩
    obtain ⟨eA, heA⟩ := hf.2 eB ⟨a₁, hinj_gV (by rw [← gsrc, heB, ha1])⟩
      ⟨a₂, hinj_gV (by rw [← gtgt, heB, ha2])⟩
    exact ⟨eA, by change g.hom.app .zero (f.hom.app .zero eA) = e; rw [heA, heB]⟩

private lemma regularMono_sgraph_pullback :
    (MorphismProperty.regularMono (SimpleDirectedGraph.{u})).IsStableUnderBaseChange where
  of_isPullback sq hr := ⟨⟨regularOfIsPullbackSndOfRegular hr.regularMono.some sq.w sq.isLimit⟩⟩

private lemma regularMono_sgraph_pushout :
    (MorphismProperty.regularMono (SimpleDirectedGraph.{u})).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} H hf := by
    rw [regularMono_sgraph_iff_inducedSubgraph, mem_inducedSubgraphSGraph_iff] at hf
    have _ : Mono (f.hom.app .one) := (NatTrans.mono_iff_mono_app f.hom).mp hf.1 .one
    let C := sgraphPushoutCocone g f
    have hc := isColimitSGraphPushoutCocone g f
    have hC_ind : inducedSubgraphSGraph C.inl := by
      have H1 := IsPushout.of_isColimit (Types.Pushout.isColimitCocone
        (g.hom.app .one) (f.hom.app .one))
      have _ : Mono (C.inl.hom.app .one) := Adhesive.mono_of_isPushout_of_mono_right H1
      have hpb := (Types.isPullback_iff _ _ _ _).mp
        (Adhesive.isPullback_of_isPushout_of_mono_right H1)
      refine ⟨sgraph_mono_of_mono_vertex C.inl inferInstance, fun e ⟨b₁, hb1⟩ ⟨b₂, hb2⟩ ↦ ?_⟩
      rcases e with ⟨⟨u, v⟩, ⟨eB, hu, hv⟩ | ⟨eA', hu, hv⟩⟩
      · exact ⟨eB, Subtype.ext (Prod.ext hu hv)⟩
      · dsimp only [C, sgraphPushoutCocone] at hb1 hb2
        obtain ⟨a₁, ha1g, ha1f⟩ := hpb.2.2 b₁ (A'.obj.map .left eA') (hb1.trans hu.symm)
        obtain ⟨a₂, ha2g, ha2f⟩ := hpb.2.2 b₂ (A'.obj.map .right eA') (hb2.trans hv.symm)
        obtain ⟨eA, heA⟩ := hf.2 eA' ⟨a₁, ha1f⟩ ⟨a₂, ha2f⟩
        refine ⟨g.hom.app .zero eA, ?_⟩
        have hcond : C.inl.hom.app .zero (g.hom.app .zero eA) =
            C.inr.hom.app .zero (f.hom.app .zero eA) :=
          congrArg (fun k : A ⟶ C.pt ↦ k.hom.app .zero eA) C.condition
        rw [hcond, heA]
        exact Subtype.ext (Prod.ext hu hv)
    have hC_reg : MorphismProperty.regularMono (SimpleDirectedGraph.{u}) C.inl :=
      (regularMono_sgraph_iff_inducedSubgraph C.inl).mpr hC_ind
    let eIso : C.pt ≅ B' := hc.coconePointUniqueUpToIso H.isColimit
    have hfac : C.inl ≫ eIso.hom = f' := hc.comp_coconePointUniqueUpToIso_hom H.isColimit .left
    rw [← hfac]
    exact ((MorphismProperty.regularMono _).cancel_right_of_respectsIso C.inl eIso.hom).mpr hC_reg

private lemma mono_sgraph_pushout :
    (MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} H hf := by
    have _ : Mono (f.hom.app .one) :=
      (NatTrans.mono_iff_mono_app f.hom).mp ((sgraph_mono_iff f).mp hf) .one
    have _ : Mono (f'.hom.app .one) :=
      Adhesive.mono_of_isPushout_of_mono_right (H.map sgraphVertexForget)
    exact (sgraph_mono_iff f').mpr (sgraph_mono_of_mono_vertex f' inferInstance)

private lemma sgraph_reg_mono_setup :
    (MorphismProperty.regularMono (SimpleDirectedGraph.{u}) ≤
      MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})) ∧
    (MorphismProperty.isomorphisms (SimpleDirectedGraph.{u}) ≤
      MorphismProperty.regularMono (SimpleDirectedGraph.{u})) ∧
    (MorphismProperty.regularMono (SimpleDirectedGraph.{u})).HasOfPostcompProperty
      (MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})) := by
  let R := MorphismProperty.regularMono (SimpleDirectedGraph.{u})
  let M₀ := MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})
  have hR_le : R ≤ M₀ := fun _ _ _ h ↦ h.regularMono.some.mono
  have hiso_R : MorphismProperty.isomorphisms (SimpleDirectedGraph.{u}) ≤ R :=
    fun _ _ f (_ : IsIso f) ↦ ⟨⟨RegularMono.ofIso (asIso f)⟩⟩
  have hsysR : IsStableSystemOfMonos R :=
    ⟨hR_le, hiso_R, regularMono_sgraph_comp, regularMono_sgraph_pullback⟩
  exact ⟨hR_le, hiso_R, hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos hsysR⟩

/-- `SimpleDirectedGraph` is `regularMono, monomorphisms`-adhesive (`Example`, `main.tex:521`). -/
theorem isMNAdhesive_sgraph_reg_mono :
    IsMNAdhesive (MorphismProperty.regularMono (SimpleDirectedGraph.{u}))
      (MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})) := by
  let R := MorphismProperty.regularMono (SimpleDirectedGraph.{u})
  let M₀ := MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})
  obtain ⟨hR_le, hiso_R, hR_M0⟩ := sgraph_reg_mono_setup.{u}
  have _ := regularMono_sgraph_comp; have _ := regularMono_sgraph_pullback
  have _ := regularMono_sgraph_pushout; have _ := mono_sgraph_pushout
  have hR_R : R.HasOfPostcompProperty R := MorphismProperty.HasOfPostcompProperty.of_le R _ hR_le
  have hM0_R : M₀.HasOfPostcompProperty R :=
    MorphismProperty.HasOfPostcompProperty.of_le M₀ _ hR_le
  refine isMNAdhesive_fullSubcategory (adhesive_iff_isMNAdhesive.mp adhesive_directedGraph)
    simpleDirectedGraphProperty (M' := R) (N' := M₀)
    ⟨hR_le, hiso_R, fun _ _ _ (_ : IsIso _) ↦ inferInstance, inferInstance, inferInstance,
      hR_R, inferInstance, hM0_R, inferInstance, inferInstance, inferInstance, inferInstance⟩
    (fun _ _ _ hf ↦ (sgraph_mono_iff _).mp (hR_le _ hf)) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ ↦ inferInstance)
    (fun _ _ _ m n hm hn ↦ sgraph_preservesColimit_span n m hn (hR_le _ hm)
      (Or.inr ((regularMono_sgraph_iff_inducedSubgraph m).mp hm)))

/-- `SimpleDirectedGraph` is `monomorphisms, regularMono`-adhesive (`Example`, `main.tex:521`). -/
theorem isMNAdhesive_sgraph_mono_reg :
    IsMNAdhesive (MorphismProperty.monomorphisms (SimpleDirectedGraph.{u}))
      (MorphismProperty.regularMono (SimpleDirectedGraph.{u})) := by
  let R := MorphismProperty.regularMono (SimpleDirectedGraph.{u})
  let M₀ := MorphismProperty.monomorphisms (SimpleDirectedGraph.{u})
  obtain ⟨hR_le, hiso_R, hR_M0⟩ := sgraph_reg_mono_setup.{u}
  have _ := regularMono_sgraph_comp; have _ := regularMono_sgraph_pullback
  have _ := regularMono_sgraph_pushout; have _ := mono_sgraph_pushout
  have hR_R : R.HasOfPostcompProperty R := MorphismProperty.HasOfPostcompProperty.of_le R _ hR_le
  refine isMNAdhesive_fullSubcategory (adhesive_iff_isMNAdhesive.mp adhesive_directedGraph)
    simpleDirectedGraphProperty (M' := M₀) (N' := R)
    ⟨le_rfl, fun _ _ _ (_ : IsIso _) ↦ inferInstance, hiso_R, inferInstance, inferInstance,
      inferInstance, hR_R, hR_M0, inferInstance, inferInstance, inferInstance, inferInstance⟩
    (fun _ _ _ hf ↦ (sgraph_mono_iff _).mp hf) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ ↦ inferInstance)
    (fun _ _ _ m n hm hn ↦ sgraph_preservesColimit_span n m (hR_le _ hn) hm
      (Or.inl ((regularMono_sgraph_iff_inducedSubgraph n).mp hn)))

end Graphs

end Papers.arxiv_2401_12638
