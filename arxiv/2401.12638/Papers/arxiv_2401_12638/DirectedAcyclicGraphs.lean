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

public import Papers.arxiv_2401_12638.DirectedGraphs

import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# Directed Acyclic Graphs and $(\mathrm{dcl}_d, \mathrm{Mono})$-Adhesivity

This module formalizes closure of `DirectedAcyclicGraph` under isomorphisms and pullbacks,
pushouts along cocones, $(\mathrm{dcl}_d, \mathrm{Mono})$-adhesivity of `DirectedAcyclicGraph`
(`main.tex:522`), and the vertex and edge forgetful functors `dagVertexForget` and
`dagEdgeForget` (`main.tex:546-549`) of `arXiv:2401.12638` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12638.dag_pushout_of_cocone`: pushouts in `DirectedAcyclicGraph`
  admitting a cocone exist and are preserved by `dagProperty.ι`.
- `Papers.arxiv_2401_12638.isMNAdhesive_dag`: `DirectedAcyclicGraph` is
  `downwardClosedDAG, monomorphisms`-adhesive.
- `Papers.arxiv_2401_12638.dagVertexForget`, `dagEdgeForget`,
  `dag_vertex_pushout_of_cocone`, `dag_edge_pushout_of_cocone`: vertex and edge forgetful
  functors on `DirectedAcyclicGraph` and cocone-induced pushout preservation.

## Source correspondence

- Subsection 2.2 graphical example (`main.tex:518-524`): `isMNAdhesive_dag`
- Example `\label{ex:2}` (`main.tex:533-551`): `dagVertexForget`, `dagEdgeForget`
-/

public section

universe u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Directed Acyclic Graphs and $(\mathrm{dcl}_d, \mathrm{Mono})$-Adhesivity -/

section DAGs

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

private lemma type_pushout_surj {S X₁ X₂ D : Type u} {f : S ⟶ X₁} {g : S ⟶ X₂}
    {inl : X₁ ⟶ D} {inr : X₂ ⟶ D} (H : IsPushout f g inl inr) (d : D) :
    (∃ x₁, inl x₁ = d) ∨ (∃ x₂, inr x₂ = d) := by
  let e := H.isColimit.coconePointUniqueUpToIso (Types.Pushout.isColimitCocone f g)
  have he1 (x) : e.hom (inl x) = Types.Pushout.inl f g x := ConcreteCategory.congr_hom
    (H.isColimit.comp_coconePointUniqueUpToIso_hom
      (Types.Pushout.isColimitCocone f g) WalkingSpan.left) x
  have he2 (y) : e.hom (inr y) = Types.Pushout.inr f g y := ConcreteCategory.congr_hom
    (H.isColimit.comp_coconePointUniqueUpToIso_hom
      (Types.Pushout.isColimitCocone f g) WalkingSpan.right) y
  have hinj := ((isIso_iff_bijective e.hom).mp inferInstance).1
  obtain ⟨z, hz⟩ := Quot.exists_rep (e.hom d)
  cases z with
  | inl x => exact Or.inl ⟨x, hinj ((he1 x).trans hz)⟩
  | inr y => exact Or.inr ⟨y, hinj ((he2 y).trans hz)⟩

private lemma graphStep_map {G H : DirectedGraph.{u}} (φ : G ⟶ H) {u v : G.obj .one}
    (h : graphStep G u v) : graphStep H (φ.app .one u) (φ.app .one v) := by
  rw [graphStep_iff] at h ⊢; obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨φ.app .zero e, gsrc φ e, gtgt φ e⟩

instance : dagProperty.{u}.IsClosedUnderIsomorphisms where
  of_iso {G H} e hG := by
    rw [mem_dagProperty_iff, graphIsAcyclic_iff] at hG ⊢
    intro v hv
    exact hG (e.inv.app .one v) (Relation.TransGen.lift (e.inv.app .one)
      (fun _ _ h ↦ graphStep_map e.inv h) _ _ hv)

instance : dagProperty.{u}.IsClosedUnderLimitsOfShape WalkingCospan :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' fun _ h ↦ by
    rcases h with ⟨F, hF⟩
    rw [mem_dagProperty_iff, graphIsAcyclic_iff]; intro v hv
    have hL := hF .left; rw [mem_dagProperty_iff, graphIsAcyclic_iff] at hL
    exact hL _ (Relation.TransGen.lift (((limit.cone F).π.app .left).app .one)
      (fun _ _ h ↦ graphStep_map ((limit.cone F).π.app .left) h) _ _ hv)

private lemma dag_mono_iff {G H : DirectedAcyclicGraph.{u}} (f : G ⟶ H) :
    Mono f ↔ Mono f.hom := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ dagProperty.ι.mono_of_mono_map hf⟩
  rw [NatTrans.mono_iff_mono_app]; rintro (_ | _)
  · rw [mono_iff_injective]; intro e₁ e₂ he
    let E : DirectedAcyclicGraph.{u} := ⟨mkGraph (fun _ : PUnit.{u + 1} ↦ ULift.up false)
      (fun _ ↦ ULift.up true), by
      rw [mem_dagProperty_iff, graphIsAcyclic_iff]; intro v hv
      cases hv with
      | single hmid =>
        obtain ⟨_, h1, h2⟩ := (graphStep_iff).mp hmid
        exact Bool.false_ne_true (congrArg ULift.down (h1.trans h2.symm))
      | tail hrest hstep =>
        obtain ⟨_, h1, h2⟩ := (graphStep_iff).mp hstep
        cases hrest with
        | single h3 =>
          obtain ⟨_, h3a, _⟩ := (graphStep_iff).mp h3
          exact Bool.false_ne_true (congrArg ULift.down (h3a.trans h2.symm))
        | tail _ h3 =>
          obtain ⟨_, _, h3b⟩ := (graphStep_iff).mp h3
          exact Bool.false_ne_true (congrArg ULift.down (h1.trans h3b.symm))⟩
    let u₁ : E ⟶ G := ObjectProperty.homMk (mkGraphHom (fun _ ↦ e₁)
      (fun b ↦ if b.down then G.obj.map .right e₁ else G.obj.map .left e₁)
      (fun _ ↦ rfl) (fun _ ↦ rfl))
    let u₂ : E ⟶ G := ObjectProperty.homMk (mkGraphHom (fun _ ↦ e₂)
      (fun b ↦ if b.down then G.obj.map .right e₂ else G.obj.map .left e₂)
      (fun _ ↦ rfl) (fun _ ↦ rfl))
    have hcomp : u₁ ≫ f = u₂ ≫ f := by
      ext j x; cases j with
      | zero => exact he
      | one =>
        rcases x with ⟨_ | _⟩
        · change f.hom.app .one (G.obj.map .left e₁) = f.hom.app .one (G.obj.map .left e₂)
          rw [← gsrc, he, gsrc]
        · change f.hom.app .one (G.obj.map .right e₁) = f.hom.app .one (G.obj.map .right e₂)
          rw [← gtgt, he, gtgt]
    exact congrArg (fun k : E ⟶ G ↦ k.hom.app .zero .unit) (hf.right_cancellation _ _ hcomp)
  · rw [mono_iff_injective]; intro v₁ v₂ hv
    let P : DirectedAcyclicGraph.{u} :=
      ⟨mkGraph (fun _ : PEmpty.{u + 1} ↦ PUnit.unit) PEmpty.elim, by
        rw [mem_dagProperty_iff, graphIsAcyclic_iff]; intro _ h
        cases h with
        | single h1 => exact PEmpty.elim (graphStep_iff.mp h1).choose
        | tail _ h1 => exact PEmpty.elim (graphStep_iff.mp h1).choose⟩
    let u₁ : P ⟶ G := ObjectProperty.homMk
      (mkGraphHom PEmpty.elim (fun _ ↦ v₁) (fun e ↦ PEmpty.elim e) (fun e ↦ PEmpty.elim e))
    let u₂ : P ⟶ G := ObjectProperty.homMk
      (mkGraphHom PEmpty.elim (fun _ ↦ v₂) (fun e ↦ PEmpty.elim e) (fun e ↦ PEmpty.elim e))
    have hcomp : u₁ ≫ f = u₂ ≫ f := by
      ext j x; cases j with | zero => exact PEmpty.elim x | one => exact hv
    exact congrArg (fun k : P ⟶ G ↦ k.hom.app .one .unit) (hf.right_cancellation _ _ hcomp)

private lemma fullSub_isPushout_of_map (P : ObjectProperty DirectedGraph.{u})
    {A B C₀ D : P.FullSubcategory} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D}
    (H : IsPushout (P.ι.map f) (P.ι.map g) (P.ι.map h) (P.ι.map k)) : IsPushout f g h k :=
  ⟨⟨P.ι.map_injective (by simpa using H.w)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ P.ι.preimage (H.desc (P.ι.map s.inl) (P.ι.map s.inr) (by
      simpa only [← Functor.map_comp] using P.ι.congr_map s.condition)))
    (fun _ ↦ P.ι.map_injective (by rw [Functor.map_comp, P.ι.map_preimage]; exact H.inl_desc _ _ _))
    (fun _ ↦ P.ι.map_injective (by rw [Functor.map_comp, P.ι.map_preimage]; exact H.inr_desc _ _ _))
    (fun _ _ hm1 hm2 ↦ P.ι.map_injective (by
      rw [P.ι.map_preimage]; exact H.hom_ext
        (by rw [← Functor.map_comp]; exact (P.ι.congr_map hm1).trans (H.inl_desc _ _ _).symm)
        (by rw [← Functor.map_comp]; exact (P.ι.congr_map hm2).trans (H.inr_desc _ _ _).symm)))⟩⟩

/-- Every span in `DirectedAcyclicGraph` admitting a cocone in `DirectedAcyclicGraph` admits a
pushout in `DirectedAcyclicGraph` preserved by the inclusion `dagProperty.ι`. -/
theorem dag_pushout_of_cocone {A B C₀ : DirectedAcyclicGraph.{u}}
    (f : A ⟶ B) (g : A ⟶ C₀) (h : Nonempty (PushoutCocone f g)) :
    ∃ (D : DirectedAcyclicGraph.{u}) (inl : B ⟶ D) (inr : C₀ ⟶ D),
      IsPushout f g inl inr ∧ IsPushout (dagProperty.ι.map f) (dagProperty.ι.map g)
        (dagProperty.ι.map inl) (dagProperty.ι.map inr) := by
  obtain ⟨s⟩ := h
  let u : pushout f.hom g.hom ⟶ s.pt.obj :=
    pushout.desc s.inl.hom s.inr.hom (congrArg InducedCategory.Hom.hom s.condition)
  have hD : dagProperty (pushout f.hom g.hom) := by
    rw [mem_dagProperty_iff, graphIsAcyclic_iff]; intro v hv
    have hS := s.pt.property; rw [mem_dagProperty_iff, graphIsAcyclic_iff] at hS
    exact hS _ (Relation.TransGen.lift (u.app .one) (fun _ _ hst ↦ graphStep_map u hst) _ _ hv)
  let D : DirectedAcyclicGraph.{u} := ⟨pushout f.hom g.hom, hD⟩
  let inl : B ⟶ D := ObjectProperty.homMk (pushout.inl f.hom g.hom)
  let inr : C₀ ⟶ D := ObjectProperty.homMk (pushout.inr f.hom g.hom)
  have Hmap : IsPushout (dagProperty.ι.map f) (dagProperty.ι.map g)
      (dagProperty.ι.map inl) (dagProperty.ι.map inr) := IsPushout.of_hasPushout f.hom g.hom
  exact ⟨D, inl, inr, fullSub_isPushout_of_map dagProperty Hmap, Hmap⟩

private lemma downwardClosedDirectedGraph_comp :
    downwardClosedDirectedGraph.{u}.IsStableUnderComposition where
  comp_mem {A B C₀} f g hf hg := by
    rw [mem_downwardClosedDirectedGraph_iff] at hf hg ⊢
    have _ : Mono f := hf.1; have _ : Mono g := hg.1
    refine ⟨inferInstance, fun e ⟨a, ha⟩ ↦ ?_⟩
    change g.app .one (f.app .one a) = _ at ha
    obtain ⟨eB, rfl⟩ := hg.2 e ⟨f.app .one a, ha⟩
    have hinj_gV := (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app g).mp hg.1 .one)
    obtain ⟨eA, rfl⟩ := hf.2 eB ⟨a, hinj_gV (by rw [← gtgt, ha])⟩
    exact ⟨eA, rfl⟩

private lemma downwardClosedDirectedGraph_pullback :
    downwardClosedDirectedGraph.{u}.IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hm := by
    rw [mem_downwardClosedDirectedGraph_iff] at hm ⊢
    have _ : Mono g := hm.1
    refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hm.1,
      fun e ⟨y', hy'⟩ ↦ ?_⟩
    obtain ⟨eY, heY⟩ := hm.2 (f.app .zero e) ⟨f'.app .one y', by
      rw [gtgt, ← hy']
      exact ConcreteCategory.congr_hom (congrArg (fun k : Y' ⟶ S ↦ k.app .one) sq.w) y'⟩
    have hpb := (Types.isPullback_iff _ _ _ _).mp
      (sq.map ((evaluation WalkingParallelPair (Type u)).obj .zero))
    obtain ⟨eY', _, heY'⟩ := hpb.2.2 eY e heY
    exact ⟨eY', heY'⟩

private lemma downwardClosedDirectedGraph_pushout :
    downwardClosedDirectedGraph.{u}.IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} H hf := by
    rw [mem_downwardClosedDirectedGraph_iff] at hf ⊢
    have _ : Mono f := hf.1
    have _ : Mono (f.app .one) := (NatTrans.mono_iff_mono_app f).mp hf.1 .one
    have _ : Mono f' := Adhesive.mono_of_isPushout_of_mono_right H
    refine ⟨inferInstance, fun e ⟨vB, hvB⟩ ↦ ?_⟩
    rcases type_pushout_surj (H.map ((evaluation WalkingParallelPair (Type u)).obj .zero)) e with
      ⟨eB, rfl⟩ | ⟨eA', rfl⟩
    · exact ⟨eB, rfl⟩
    · have hpb := (Types.isPullback_iff _ _ _ _).mp
        (Adhesive.isPullback_of_isPushout_of_mono_right
          (H.map ((evaluation WalkingParallelPair (Type u)).obj .one)))
      obtain ⟨a, ha1, ha2⟩ := hpb.2.2 vB (A'.map .right eA') (hvB.trans (gtgt g' eA'))
      obtain ⟨eA, heA⟩ := hf.2 eA' ⟨a, ha2⟩
      exact ⟨g.app .zero eA, by
        rw [← heA]; exact ConcreteCategory.congr_hom
          (congrArg (fun k : A ⟶ B' ↦ k.app .zero) H.w) eA⟩

private lemma dag_mn_pushout_acyclic {A B C₀ : DirectedAcyclicGraph.{u}}
    (m : A ⟶ C₀) (n : A ⟶ B) (hm : downwardClosedDAG m) (hn : Mono n) :
    dagProperty (pushout n.hom m.hom) := by
  rw [mem_downwardClosedDAG_iff, mem_downwardClosedDirectedGraph_iff] at hm
  have _ : Mono m.hom := hm.1; have _ : Mono n.hom := (dag_mono_iff n).mp hn
  let D := pushout n.hom m.hom
  let inl : B.obj ⟶ D := pushout.inl n.hom m.hom; let inr : C₀.obj ⟶ D := pushout.inr n.hom m.hom
  have H := IsPushout.of_hasPushout n.hom m.hom
  have H1 := H.map ((evaluation WalkingParallelPair (Type u)).obj .one)
  have _ : Mono (m.hom.app .one) := (NatTrans.mono_iff_mono_app m.hom).mp hm.1 .one
  have _ : Mono (n.hom.app .one) := (NatTrans.mono_iff_mono_app n.hom).mp ‹Mono n.hom› .one
  have hinj_inlV : Function.Injective (inl.app .one) :=
    (mono_iff_injective _).mp (Adhesive.mono_of_isPushout_of_mono_right H1)
  have hinj_inrV : Function.Injective (inr.app .one) :=
    (mono_iff_injective _).mp (Adhesive.mono_of_isPushout_of_mono_left H1)
  have hdcl_inl := downwardClosedDirectedGraph_pushout.of_isPushout H
    (mem_downwardClosedDirectedGraph_iff.mpr hm)
  rw [mem_downwardClosedDirectedGraph_iff] at hdcl_inl
  have liftInl {u v : D.obj .one} (h : Relation.TransGen (graphStep D) u v) :
      v ∈ Set.range (inl.app .one) →
      ∃ b₁ b₂, inl.app .one b₁ = u ∧ inl.app .one b₂ = v ∧
        Relation.TransGen (graphStep B.obj) b₁ b₂ := by
    induction h using Relation.TransGen.head_induction_on with
    | single hst =>
      intro hv; obtain ⟨e, rfl, hve⟩ := (graphStep_iff).mp hst
      obtain ⟨eB, heB⟩ := hdcl_inl.2 e (hve ▸ hv)
      exact ⟨B.obj.map .left eB, B.obj.map .right eB,
        by rw [← gsrc, heB], by rw [← gtgt, heB, hve],
        Relation.TransGen.single (graphStep_iff.mpr ⟨eB, rfl, rfl⟩)⟩
    | @head a c hab hcb ih =>
      intro hv; obtain ⟨b₁, b₂, hb1, hb2, hpath⟩ := ih hv
      obtain ⟨e, rfl, hce⟩ := (graphStep_iff).mp hab
      obtain ⟨eB, heB⟩ := hdcl_inl.2 e (hce ▸ ⟨b₁, hb1⟩)
      have hb1_eq : B.obj.map .right eB = b₁ := hinj_inlV (by rw [← gtgt, heB, hce, hb1])
      exact ⟨B.obj.map .left eB, b₂, by rw [← gsrc, heB], hb2,
        Relation.TransGen.head (graphStep_iff.mpr ⟨eB, rfl, hb1_eq⟩) hpath⟩
  have liftInr {u v : D.obj .one} (h : Relation.TransGen (graphStep D) u v) :
      u ∉ Set.range (inl.app .one) →
      ∃ c₁ c₂, inr.app .one c₁ = u ∧ inr.app .one c₂ = v ∧
        Relation.TransGen (graphStep C₀.obj) c₁ c₂ := by
    induction h using Relation.TransGen.head_induction_on with
    | single hst =>
      intro hu; obtain ⟨e, hue, rfl⟩ := (graphStep_iff).mp hst
      rcases type_pushout_surj (H.map ((evaluation WalkingParallelPair (Type u)).obj .zero)) e
        with ⟨eB, heB⟩ | ⟨eC, heC⟩
      · change inl.app .zero eB = e at heB
        exact False.elim (hu ⟨B.obj.map .left eB, by rw [← gsrc, heB, hue]⟩)
      · change inr.app .zero eC = e at heC
        exact ⟨C₀.obj.map .left eC, C₀.obj.map .right eC,
          by rw [← gsrc, heC, hue], by rw [← gtgt, heC],
          Relation.TransGen.single (graphStep_iff.mpr ⟨eC, rfl, rfl⟩)⟩
    | @head a c hab hcb ih =>
      intro ha; obtain ⟨e, hae, hce⟩ := (graphStep_iff).mp hab
      rcases type_pushout_surj (H.map ((evaluation WalkingParallelPair (Type u)).obj .zero)) e
        with ⟨eB, heB⟩ | ⟨eC, heC⟩
      · change inl.app .zero eB = e at heB
        exact False.elim (ha ⟨B.obj.map .left eB, by rw [← gsrc, heB, hae]⟩)
      · change inr.app .zero eC = e at heC
        have hc : c ∉ Set.range (inl.app .one) := by
          rintro ⟨b', hb'⟩
          obtain ⟨eB, heB⟩ := hdcl_inl.2 e ⟨b', hb'.trans hce.symm⟩
          change inl.app .zero eB = e at heB
          exact ha ⟨B.obj.map .left eB, by rw [← gsrc, heB, hae]⟩
        obtain ⟨c₂, c₃, hc2, hc3, hpath⟩ := ih hc
        have hc2_eq : C₀.obj.map .right eC = c₂ :=
          hinj_inrV (by rw [← gtgt, heC, hce, hc2])
        exact ⟨C₀.obj.map .left eC, c₃,
          by rw [← gsrc, heC, hae], hc3,
          Relation.TransGen.head (graphStep_iff.mpr ⟨eC, rfl, hc2_eq⟩) hpath⟩
  rw [mem_dagProperty_iff, graphIsAcyclic_iff]; intro v hv
  by_cases hv_inl : v ∈ Set.range (inl.app .one)
  · obtain ⟨b₁, b₂, hb1, hb2, hpath⟩ := liftInl hv hv_inl
    have hB := B.property; rw [mem_dagProperty_iff, graphIsAcyclic_iff] at hB
    exact hB b₁ (hinj_inlV (hb1.trans hb2.symm) ▸ hpath)
  · obtain ⟨c₁, c₂, hc1, hc2, hpath⟩ := liftInr hv hv_inl
    have hC := C₀.property; rw [mem_dagProperty_iff, graphIsAcyclic_iff] at hC
    exact hC c₁ (hinj_inrV (hc1.trans hc2.symm) ▸ hpath)

/-- `DirectedAcyclicGraph` is `downwardClosedDAG, monomorphisms`-adhesive (`Example`,
`main.tex:522`). -/
theorem isMNAdhesive_dag :
    IsMNAdhesive (downwardClosedDAG.{u})
      (MorphismProperty.monomorphisms (DirectedAcyclicGraph.{u})) := by
  let Dcl := downwardClosedDAG.{u}
  let M₀ := MorphismProperty.monomorphisms (DirectedAcyclicGraph.{u})
  have hsysD : IsStableSystemOfMonos downwardClosedDirectedGraph.{u} :=
    ⟨fun _ _ _ h ↦ (mem_downwardClosedDirectedGraph_iff.mp h).1,
      fun _ _ f (_ : IsIso f) ↦ mem_downwardClosedDirectedGraph_iff.mpr
        ⟨inferInstance, fun e _ ↦ ⟨(inv f).app .zero e,
          ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f) .zero) e⟩⟩,
      downwardClosedDirectedGraph_comp, downwardClosedDirectedGraph_pullback⟩
  have hD_M0 : Dcl.HasOfPostcompProperty M₀ := ⟨fun f g hg hfg ↦
    mem_downwardClosedDAG_iff.mpr <|
      (hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos hsysD).of_postcomp
        f.hom g.hom ((dag_mono_iff g).mp hg) (mem_downwardClosedDAG_iff.mp hfg)⟩
  have hdcl_push : Dcl.IsStableUnderCobaseChange := ⟨fun {A A' B B' f g f' g'} H hf ↦ by
    obtain ⟨D', inl', inr', H', Hmap⟩ := dag_pushout_of_cocone g f ⟨PushoutCocone.mk f' g' H.w⟩
    let e : D' ≅ B' := H'.isColimit.coconePointUniqueUpToIso H.isColimit
    have hinl : inl' ≫ e.hom = f' :=
      H'.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit .left
    dsimp only [Dcl]; rw [mem_downwardClosedDAG_iff, ← hinl]
    change downwardClosedDirectedGraph (dagProperty.ι.map inl' ≫ dagProperty.ι.map e.hom)
    have h1 := downwardClosedDirectedGraph_pushout.of_isPushout Hmap
      (mem_downwardClosedDAG_iff.mp hf)
    have _ : IsIso (dagProperty.ι.map e.hom) := inferInstance
    exact downwardClosedDirectedGraph_comp.comp_mem _ _ h1
      (mem_downwardClosedDirectedGraph_iff.mpr ⟨IsIso.mono_of_iso _, fun x _ ↦
        ⟨(inv (dagProperty.ι.map e.hom)).app .zero x, ConcreteCategory.congr_hom
          (NatTrans.congr_app (IsIso.inv_hom_id (dagProperty.ι.map e.hom)) .zero) x⟩⟩)⟩
  have hM0_push : M₀.IsStableUnderCobaseChange := ⟨fun {A A' B B' f g f' g'} H hf ↦ by
    obtain ⟨D', inl', inr', H', Hmap⟩ := dag_pushout_of_cocone g f ⟨PushoutCocone.mk f' g' H.w⟩
    let e : D' ≅ B' := H'.isColimit.coconePointUniqueUpToIso H.isColimit
    have hinl : inl' ≫ e.hom = f' :=
      H'.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit .left
    dsimp only [M₀]; change Mono f'; rw [← hinl]
    have _ : Mono (dagProperty.ι.map f) := (dag_mono_iff f).mp hf
    have _ : Mono inl' := (dag_mono_iff inl').mpr (Adhesive.mono_of_isPushout_of_mono_right Hmap)
    exact mono_comp inl' e.hom⟩
  have hpo_mn : ∀ ⦃A B C₀ : DirectedAcyclicGraph.{u}⦄ (m : A ⟶ B) (n : A ⟶ C₀),
      Dcl m → M₀ n → HasPushout n m ∧ PreservesColimit (span n m) dagProperty.ι := by
    intro A B C₀ m n hm hn
    let D : DirectedAcyclicGraph.{u} := ⟨pushout n.hom m.hom, dag_mn_pushout_acyclic m n hm hn⟩
    let inl : C₀ ⟶ D := ObjectProperty.homMk (pushout.inl n.hom m.hom)
    let inr : B ⟶ D := ObjectProperty.homMk (pushout.inr n.hom m.hom)
    have Hmap : IsPushout (dagProperty.ι.map n) (dagProperty.ι.map m)
        (dagProperty.ι.map inl) (dagProperty.ι.map inr) := IsPushout.of_hasPushout n.hom m.hom
    have Hdag := fullSub_isPushout_of_map dagProperty Hmap
    exact ⟨⟨⟨⟨_, Hdag.isColimit⟩⟩⟩, Hdag.preservesColimit_span_iff.mpr Hmap⟩
  refine isMNAdhesive_fullSubcategory (adhesive_iff_isMNAdhesive.mp adhesive_directedGraph)
    dagProperty (M' := Dcl) (N' := M₀)
    ⟨fun _ _ f hf ↦ (dag_mono_iff f).mpr
        (mem_downwardClosedDirectedGraph_iff.mp (mem_downwardClosedDAG_iff.mp hf)).1,
      fun _ _ f (_ : IsIso f) ↦ mem_downwardClosedDAG_iff.mpr
        (mem_downwardClosedDirectedGraph_iff.mpr ⟨inferInstance, fun e _ ↦
          ⟨(inv f.hom).app .zero e,
            ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f.hom) .zero) e⟩⟩),
      fun _ _ _ (_ : IsIso _) ↦ inferInstance,
      ⟨fun _ _ hf hg ↦ mem_downwardClosedDAG_iff.mpr
        (downwardClosedDirectedGraph_comp.comp_mem _ _ (mem_downwardClosedDAG_iff.mp hf)
          (mem_downwardClosedDAG_iff.mp hg))⟩,
      inferInstance,
      ⟨fun f g hg hfg ↦ hD_M0.of_postcomp f g
        ((dag_mono_iff g).mpr (mem_downwardClosedDirectedGraph_iff.mp
          (mem_downwardClosedDAG_iff.mp hg)).1) hfg⟩,
      inferInstance, ⟨fun f g _ (hfg : Mono (f ≫ g)) ↦ mono_of_mono f g⟩,
      ⟨fun sq hg ↦ mem_downwardClosedDAG_iff.mpr
        (downwardClosedDirectedGraph_pullback.of_isPullback (sq.map dagProperty.ι)
          (mem_downwardClosedDAG_iff.mp hg))⟩,
      hdcl_push, inferInstance, hM0_push⟩
    (fun _ _ _ hf ↦ (mem_downwardClosedDirectedGraph_iff.mp (mem_downwardClosedDAG_iff.mp hf)).1)
    (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ m n hm hn ↦ (hpo_mn m n hm hn).1)
    (fun _ _ _ m n hm hn ↦ (hpo_mn m n hm hn).2)

/-- `DirectedAcyclicGraph` vertex forgetful functor `G ↦ V_G`. -/
@[expose] def dagVertexForget : DirectedAcyclicGraph.{u} ⥤ Type u :=
  dagProperty.ι ⋙ (evaluation _ _).obj .one

lemma dagVertexForget_def :
    dagVertexForget.{u} = dagProperty.ι ⋙ (evaluation _ _).obj .one := by rfl

@[simp]
theorem dagVertexForget_obj (G : DirectedAcyclicGraph.{u}) :
    dagVertexForget.obj G = G.obj.obj .one := by rfl

@[simp]
theorem dagVertexForget_map {G H : DirectedAcyclicGraph.{u}} (f : G ⟶ H) :
    dagVertexForget.map f = f.hom.app .one := by rfl

/-- `DirectedAcyclicGraph` edge forgetful functor `G ↦ E_G`. -/
@[expose] def dagEdgeForget : DirectedAcyclicGraph.{u} ⥤ Type u :=
  dagProperty.ι ⋙ (evaluation _ _).obj .zero

lemma dagEdgeForget_def :
    dagEdgeForget.{u} = dagProperty.ι ⋙ (evaluation _ _).obj .zero := by rfl

@[simp]
theorem dagEdgeForget_obj (G : DirectedAcyclicGraph.{u}) :
    dagEdgeForget.obj G = G.obj.obj .zero := by rfl

@[simp]
theorem dagEdgeForget_map {G H : DirectedAcyclicGraph.{u}} (f : G ⟶ H) :
    dagEdgeForget.map f = f.hom.app .zero := by rfl

instance : PreservesLimitsOfShape WalkingCospan (dagVertexForget.{u}) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (dagProperty.ι ⋙ (evaluation _ _).obj .one))

instance : PreservesLimitsOfShape WalkingCospan (dagEdgeForget.{u}) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (dagProperty.ι ⋙ (evaluation _ _).obj .zero))

/-- Every span in `DirectedAcyclicGraph` admitting a cocone in `DirectedAcyclicGraph` admits a
pushout preserved by `dagVertexForget`. -/
theorem dag_vertex_pushout_of_cocone {A B C₀ : DirectedAcyclicGraph.{u}}
    (f : A ⟶ B) (g : A ⟶ C₀) (h : Nonempty (PushoutCocone f g)) :
    ∃ (D : DirectedAcyclicGraph.{u}) (inl : B ⟶ D) (inr : C₀ ⟶ D),
      IsPushout f g inl inr ∧ IsPushout (dagVertexForget.map f) (dagVertexForget.map g)
        (dagVertexForget.map inl) (dagVertexForget.map inr) :=
  let ⟨D, inl, inr, H, Hmap⟩ := dag_pushout_of_cocone f g h
  ⟨D, inl, inr, H, Hmap.map ((evaluation WalkingParallelPair (Type u)).obj .one)⟩

/-- Every span in `DirectedAcyclicGraph` admitting a cocone in `DirectedAcyclicGraph` admits a
pushout preserved by `dagEdgeForget`. -/
theorem dag_edge_pushout_of_cocone {A B C₀ : DirectedAcyclicGraph.{u}}
    (f : A ⟶ B) (g : A ⟶ C₀) (h : Nonempty (PushoutCocone f g)) :
    ∃ (D : DirectedAcyclicGraph.{u}) (inl : B ⟶ D) (inr : C₀ ⟶ D),
      IsPushout f g inl inr ∧ IsPushout (dagEdgeForget.map f) (dagEdgeForget.map g)
        (dagEdgeForget.map inl) (dagEdgeForget.map inr) :=
  let ⟨D, inl, inr, H, Hmap⟩ := dag_pushout_of_cocone f g h
  ⟨D, inl, inr, H, Hmap.map ((evaluation WalkingParallelPair (Type u)).obj .zero)⟩

end DAGs

end Papers.arxiv_2401_12638
