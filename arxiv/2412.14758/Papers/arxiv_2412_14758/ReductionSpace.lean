module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.CofreeComonad
public import Papers.arxiv_2412_14758.Denotational

/-!
# The Space of Reductions

Formalization of Section 3.2 (*The Space of Reductions*, `main.tex` lines 406–537) of Gheorghiu
and Pym, *"Semantic Foundations of Reductive Reasoning"* (`arXiv:2412.14758`), inside
`namespace Papers.arxiv_2412_14758`.

## Main declarations

- **Destructor & subgoals**: `redDestructor`, `mem_redDestructor_iff`, `subgoalsOf`,
  `mem_subgoalsOf_iff`, `subset_subgoalsOf_of_mem_redDestructor`.
- **Cofree comonad carrier**: `doubleFinsetFunctor`, `RedSpace`, `redSpaceHead`, `redSpaceTail`,
  `redSpaceMk`, `redSpace_ext`, `redSpaceComonad`.
- **Greatest-fixed-point reduction space**: `reductionSpaceStepOp`, `IsReductionSpaceFor`,
  `existsUnique_isReductionSpaceFor`, `reductionSpace`, `reductionSpace_head`,
  `reductionSpace_injective`, `reductionSpace_tail`, `reductionSpace_eq_mk`,
  `reductionSpace_tail_card`, `reductionSpace_bullet_existsUnique`.
- **Worrell `2ω` stages & coherence**: `redStageFinObj`, `redStageFinMap`, `redNabla`,
  `redNabla_finProj`, `redNabla_twoOmegaProj_succ`, `isReductionSpaceFor_redNabla`,
  `redNabla_eq_reductionSpace`.
- **Reduction trees, extraction & termination bridge**: `RedTree`, `IsReductionTree`,
  `FinReductionTree`, `FinReductionTree.toRedTree`, `FinReductionTree.isReductionTree`,
  `ChosenReachable`, `extractRedTree`, `extractRedTree_isReductionTree`,
  `extractRedTree_mem_reductionSpace_tail`, `reductionSpace_tail_of_isReductionTree`,
  `nonempty_finReductionTree_iff_reducesTo_empty`.
- **Witnesses**: `ex_fig_reduction_space`, `ex_infinite_coind_reduction_tree`, `figReductionTree`,
  `ex_fig_reduction_tree`.

## Source correspondence

- `main.tex` (lines 410–418 & 523): `redDestructor`, `subgoalsOf`.
- `main.tex` (Definition 6 `\label{def:reduction-space}` & `(*)`):
  `IsReductionSpaceFor`, `existsUnique_isReductionSpaceFor`, `reductionSpace`,
  `reductionSpace_head`, `reductionSpace_tail`, `reductionSpace_eq_mk`, `reductionSpace_tail_card`,
  `reductionSpace_bullet_existsUnique`.
- `main.tex` (Example 7, Figure 3 `\label{fig:reduction-space}`):
  `ex_fig_reduction_space`.
- `main.tex` (Definition 8, Example 9, Figure 4
  `\label{fig:reduction-tree}`, line 469): `RedTree`, `IsReductionTree`, `FinReductionTree`,
  `extractRedTree`, `nonempty_finReductionTree_iff_reducesTo_empty`,
  `ex_infinite_coind_reduction_tree`, `figReductionTree`, `ex_fig_reduction_tree`.
- `main.tex` (lines 471–534, Theorem 10 `\label{thm:coherence}`):
  `doubleFinsetFunctor`, `RedSpace`, `redSpaceComonad`, `redStageFinObj`, `redStageFinMap`,
  `redNabla`, `redNabla_finProj`, `redNabla_twoOmegaProj_succ`, `redNabla_eq_reductionSpace`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_14758
open CategoryTheory PaperLib.CategoryTheory PaperLib.CategoryTheory.CofreeComonad
  PaperLib.CategoryTheory.FinalSequence

/-! ### Collected Destructor and Immediate Subgoals -/

section Destructor
variable {Goals : Type u}
/-- Collected one-step destructor `∂` mapping `G` to all subgoal sets produced by `ρ ∈ R` at `G`. -/
noncomputable def redDestructor (R : Finset (ReductionOp Goals)) (G : Goals) :
    Finset (Finset Goals) :=
  @Finset.biUnion (ReductionOp Goals) (Finset Goals) (Classical.decEq _) R
    (fun ρ ↦ match ρ G with | none => ∅ | some T => {T})
/-- Definitional expansion of `redDestructor`. -/
lemma redDestructor_def (R : Finset (ReductionOp Goals)) (G : Goals) :
    redDestructor R G = @Finset.biUnion (ReductionOp Goals) (Finset Goals) (Classical.decEq _) R
      (fun ρ ↦ match ρ G with | none => ∅ | some T => {T}) := by rfl
/-- Membership characterization for `redDestructor R G`. -/
@[simp, grind =] theorem mem_redDestructor_iff {R : Finset (ReductionOp Goals)} {G : Goals}
    {T : Finset Goals} : T ∈ redDestructor R G ↔ ∃ ρ ∈ R, ρ G = some T := by
  classical
  simp only [redDestructor_def, Finset.mem_biUnion]
  refine ⟨fun ⟨ρ, hρ, hmem⟩ ↦ ?_, fun ⟨ρ, hρ, hρG⟩ ↦ ⟨ρ, hρ, hρG ▸ Finset.mem_singleton_self T⟩⟩
  cases hρG : ρ G with
  | none => rw [hρG] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
  | some T' => rw [hρG] at hmem; exact ⟨ρ, hρ, Finset.mem_singleton.mp hmem ▸ hρG⟩

/-- Union of all immediate subgoal sets reachable in one step from `G` under `R`. -/
noncomputable def subgoalsOf (R : Finset (ReductionOp Goals)) (G : Goals) : Finset Goals :=
  @Finset.biUnion (Finset Goals) Goals (Classical.decEq _) (redDestructor R G) id
/-- Definitional expansion of `subgoalsOf`. -/
lemma subgoalsOf_def (R : Finset (ReductionOp Goals)) (G : Goals) :
    subgoalsOf R G =
      @Finset.biUnion (Finset Goals) Goals (Classical.decEq _) (redDestructor R G) id := by rfl
/-- Membership characterization for `subgoalsOf R G`. -/
@[simp, grind =] theorem mem_subgoalsOf_iff {R : Finset (ReductionOp Goals)} {G G' : Goals} :
    G' ∈ subgoalsOf R G ↔ ∃ ρ ∈ R, ∃ T, ρ G = some T ∧ G' ∈ T := by
  classical
  simp only [subgoalsOf_def, Finset.mem_biUnion, mem_redDestructor_iff, id_eq]
  exact ⟨fun ⟨T, ⟨ρ, hρ, hρG⟩, hG'⟩ ↦ ⟨ρ, hρ, T, hρG, hG'⟩,
    fun ⟨ρ, hρ, T, hρG, hG'⟩ ↦ ⟨T, ⟨ρ, hρ, hρG⟩, hG'⟩⟩
/-- Every subgoal set `T ∈ redDestructor R G` is contained in `subgoalsOf R G`. -/
theorem subset_subgoalsOf_of_mem_redDestructor {R : Finset (ReductionOp Goals)} {G : Goals}
    {T : Finset Goals} (hT : T ∈ redDestructor R G) : T ⊆ subgoalsOf R G := fun _ hG' ↦
  let ⟨ρ, hρ, hρG⟩ := mem_redDestructor_iff.mp hT
  mem_subgoalsOf_iff.mpr ⟨ρ, hρ, T, hρG, hG'⟩
end Destructor

/-! ### Ambient And/Or Cofree Comonad Carrier -/

section AmbientCarrier
private lemma hom_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  TypeCat.Hom.ext (TypeCat.Fun.ext (funext h))
private lemma ofHom_eta {X Y : Type u} (ψ : X ⟶ Y) : TypeCat.ofHom (fun x ↦ ψ x) = ψ :=
  hom_ext fun _ ↦ rfl
private lemma finsetFunctor_map_subtype_attach {X : Type u} (S : Finset X) :
    finsetFunctor.map (TypeCat.ofHom (Subtype.val : { x : X // x ∈ S } → X)) S.attach = S := by
  refine Finset.ext fun x ↦ (mem_finsetFunctor_map_iff _ S.attach x).trans ?_
  simp only [TypeCat.ofHom_apply, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨y, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
private lemma finsetFunctor_map_attach_comp {X Y Z : Type u} (S : Finset X)
    (l : { x : X // x ∈ S } → Y) (p : Y ⟶ Z) (q : X ⟶ Z)
    (h : ∀ x : { x // x ∈ S }, p (l x) = q x.1) :
    finsetFunctor.map p (finsetFunctor.map (TypeCat.ofHom l) S.attach) = finsetFunctor.map q S := by
  change (finsetFunctor.map (TypeCat.ofHom l) ≫ finsetFunctor.map p) S.attach = _
  rw [← finsetFunctor.map_comp,
    show TypeCat.ofHom l ≫ p = TypeCat.ofHom (Subtype.val : { x : X // x ∈ S } → X) ≫ q from
      hom_ext h, finsetFunctor.map_comp]
  exact congrArg (finsetFunctor.map q) (finsetFunctor_map_subtype_attach S)
private lemma finsetFunctor_map_congr {X Y : Type u} {f g : X → Y} {S : Finset X}
    (h : ∀ x ∈ S, f x = g x) :
    finsetFunctor.map (TypeCat.ofHom f) S = finsetFunctor.map (TypeCat.ofHom g) S := by
  refine Finset.ext fun y ↦ (mem_finsetFunctor_map_iff (TypeCat.ofHom f) S y).trans
    (Iff.trans ?_ (mem_finsetFunctor_map_iff (TypeCat.ofHom g) S y).symm)
  simp only [TypeCat.ofHom_apply]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, (h x hx).symm.trans hfx⟩,
    fun ⟨x, hx, hgx⟩ ↦ ⟨x, hx, (h x hx).trans hgx⟩⟩
private lemma finsetFunctor_map_comp_eq_self {X Y : Type u} {f : X → Y} {g : Y → X} {S : Finset X}
    (hfg : ∀ x ∈ S, g (f x) = x) :
    finsetFunctor.map (TypeCat.ofHom g) (finsetFunctor.map (TypeCat.ofHom f) S) = S := by
  change (finsetFunctor.map (TypeCat.ofHom f) ≫ finsetFunctor.map (TypeCat.ofHom g)) S = S
  rw [← finsetFunctor.map_comp]
  have hid : finsetFunctor.map (TypeCat.ofHom (id : X → X)) S = S := by
    rw [show TypeCat.ofHom (id : X → X) = 𝟙 X from rfl, finsetFunctor.map_id]; rfl
  exact (finsetFunctor_map_congr (f := g ∘ f) (g := id) hfg).trans hid
private lemma finsetFunctor_map_injective {X Y : Type u} {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (finsetFunctor.map (TypeCat.ofHom f)) := fun S₁ S₂ hEq ↦
  Finset.ext fun x ↦ by
    have hEqMem : (f x ∈ (dsimp% finsetFunctor.map (TypeCat.ofHom f) S₁ : Finset Y)) ↔
        (f x ∈ (dsimp% finsetFunctor.map (TypeCat.ofHom f) S₂ : Finset Y)) :=
      Eq.to_iff (congrArg (fun U : Finset Y ↦ f x ∈ U) hEq)
    have hiff := (mem_finsetFunctor_map_iff (TypeCat.ofHom f) S₁ (f x)).symm.trans
      (hEqMem.trans (mem_finsetFunctor_map_iff (TypeCat.ofHom f) S₂ (f x)))
    simp only [TypeCat.ofHom_apply] at hiff
    exact ⟨fun hx₁ ↦ let ⟨_, hx₂, hfx⟩ := hiff.mp ⟨x, hx₁, rfl⟩; hf hfx ▸ hx₂,
      fun hx₂ ↦ let ⟨_, hx₁, hfx⟩ := hiff.mpr ⟨x, hx₂, rfl⟩; hf hfx ▸ hx₁⟩
private lemma card_finsetFunctor_map_of_injective {X Y : Type u} {f : X → Y}
    (hf : Function.Injective f) (S : Finset X) :
    (dsimp% finsetFunctor.map (TypeCat.ofHom f) S : Finset Y).card = S.card := by
  classical
  rw [show (dsimp% finsetFunctor.map (TypeCat.ofHom f) S : Finset Y) = Finset.image f S from
    finsetFunctor_map_apply (TypeCat.ofHom f) S]
  exact Finset.card_image_of_injective S hf

/-- Composite double finite powerset endofunctor `finsetFunctor ⋙ finsetFunctor` on `Type u`. -/
noncomputable abbrev doubleFinsetFunctor : Type u ⥤ Type u := finsetFunctor.{u} ⋙ finsetFunctor.{u}
private lemma mem_doubleFinsetFunctor_map_iff {X Y : Type u} (f : X ⟶ Y)
    (B : Finset (Finset X)) (C : Finset Y) :
    C ∈ (dsimp% doubleFinsetFunctor.map f B : Finset (Finset Y)) ↔
      ∃ S ∈ B, finsetFunctor.map f S = C :=
  mem_finsetFunctor_map_iff (finsetFunctor.map f) B C
private lemma doubleFinsetFunctor_map_congr {X Y : Type u} {f g : X → Y}
    {B : Finset (Finset X)} (h : ∀ S ∈ B, ∀ x ∈ S, f x = g x) :
    doubleFinsetFunctor.map (TypeCat.ofHom f) B = doubleFinsetFunctor.map (TypeCat.ofHom g) B :=
  Finset.ext fun C ↦ (mem_doubleFinsetFunctor_map_iff (TypeCat.ofHom f) B C).trans
    (Iff.trans ⟨fun ⟨S, hS, hSC⟩ ↦ ⟨S, hS, (finsetFunctor_map_congr (h S hS)).symm.trans hSC⟩,
      fun ⟨S, hS, hSC⟩ ↦ ⟨S, hS, (finsetFunctor_map_congr (h S hS)).trans hSC⟩⟩
      (mem_doubleFinsetFunctor_map_iff (TypeCat.ofHom g) B C).symm)

/-- Ambient carrier of coinductive and/or trees over `Goals` at stage `2ω`. -/
noncomputable abbrev RedSpace (Goals : Type u) : Type u := cofreeObj doubleFinsetFunctor.{u} Goals
/-- Root goal label of an and/or tree `z : RedSpace Goals`. -/
noncomputable def redSpaceHead {Goals : Type u} (z : RedSpace Goals) : Goals :=
  cofreeHead doubleFinsetFunctor hasFiniteSupport_finsetCompFinset Goals z
/-- Immediate `•`-branches of an and/or tree `z : RedSpace Goals`. -/
noncomputable def redSpaceTail {Goals : Type u} (z : RedSpace Goals) :
    Finset (Finset (RedSpace Goals)) :=
  cofreeTail doubleFinsetFunctor hasFiniteSupport_finsetCompFinset Goals z
/-- Constructs an and/or tree in `RedSpace Goals` from a root goal `G` and `•`-branch set `B`. -/
noncomputable def redSpaceMk {Goals : Type u} (G : Goals)
    (B : Finset (Finset (RedSpace Goals))) : RedSpace Goals :=
  twoOmegaStep (cofreeEndofunctor doubleFinsetFunctor Goals) Goals
    (cofreeStep0 doubleFinsetFunctor Goals) (G, B)
/-- Head of `redSpaceMk G B`. -/
@[simp, grind =] theorem redSpaceHead_mk {Goals : Type u} (G : Goals)
    (B : Finset (Finset (RedSpace Goals))) : redSpaceHead (redSpaceMk G B) = G :=
  cofreeHead_twoOmegaStep doubleFinsetFunctor hasFiniteSupport_finsetCompFinset Goals (G, B)
/-- Tail of `redSpaceMk G B`. -/
@[simp, grind =] theorem redSpaceTail_mk {Goals : Type u} (G : Goals)
    (B : Finset (Finset (RedSpace Goals))) : redSpaceTail (redSpaceMk G B) = B :=
  cofreeTail_twoOmegaStep doubleFinsetFunctor hasFiniteSupport_finsetCompFinset Goals (G, B)
/-- Eta-law reconstructing `z` from `redSpaceHead z` and `redSpaceTail z`. -/
@[simp, grind =] theorem redSpaceMk_head_tail {Goals : Type u} (z : RedSpace Goals) :
    redSpaceMk (redSpaceHead z) (redSpaceTail z) = z :=
  twoOmegaStep_cofreeHead_cofreeTail doubleFinsetFunctor hasFiniteSupport_finsetCompFinset Goals z
/-- Extensionality for `RedSpace Goals` by root label and `•`-branch set equality. -/
theorem redSpace_ext {Goals : Type u} {z₁ z₂ : RedSpace Goals}
    (hh : redSpaceHead z₁ = redSpaceHead z₂) (ht : redSpaceTail z₁ = redSpaceTail z₂) : z₁ = z₂ :=
  cofreeObj_eq_of_head_tail_eq doubleFinsetFunctor hasFiniteSupport_finsetCompFinset hh ht
/-- Cofree comonad on `Type u` over `doubleFinsetFunctor` sending `Goals` to `RedSpace Goals`. -/
noncomputable abbrev redSpaceComonad : Comonad (Type u) := cofreeComonadFinsetCompFinset.{u}
end AmbientCarrier

/-! ### Coinductive Greatest-Fixed-Point Reduction Space -/

section CoinductiveReductionSpace
variable {Goals : Type u}
/-- Monotone one-step destructor operator specifying the reduction space via `OrderHom.gfp`. -/
noncomputable def reductionSpaceStepOp (R : Finset (ReductionOp Goals)) :
    Set (Goals × RedSpace Goals) →o Set (Goals × RedSpace Goals) where
  toFun Q := { p | redSpaceHead p.2 = p.1 ∧ ∃ f : Goals → RedSpace Goals,
    (∀ G' ∈ subgoalsOf R p.1, (G', f G') ∈ Q) ∧
      redSpaceTail p.2 = doubleFinsetFunctor.map (TypeCat.ofHom f) (redDestructor R p.1) }
  monotone' _ _ hQ _ := fun ⟨hh, f, hf, ht⟩ ↦ ⟨hh, f, fun G' hG' ↦ hQ (hf G' hG'), ht⟩
/-- Membership characterization for `reductionSpaceStepOp R Q`. -/
@[simp, grind =] theorem mem_reductionSpaceStepOp_iff {R : Finset (ReductionOp Goals)}
    {Q : Set (Goals × RedSpace Goals)} {p : Goals × RedSpace Goals} :
    p ∈ reductionSpaceStepOp R Q ↔ redSpaceHead p.2 = p.1 ∧ ∃ f : Goals → RedSpace Goals,
      (∀ G' ∈ subgoalsOf R p.1, (G', f G') ∈ Q) ∧
        redSpaceTail p.2 = doubleFinsetFunctor.map (TypeCat.ofHom f) (redDestructor R p.1) :=
  Iff.rfl
/-- Coinductive specification of the reduction space as the greatest fixed point of
`reductionSpaceStepOp R`. -/
def IsReductionSpaceFor (R : Finset (ReductionOp Goals)) (G : Goals) (t : RedSpace Goals) : Prop :=
  (G, t) ∈ OrderHom.gfp (reductionSpaceStepOp R)
/-- Fixed-point unfolding characterization of `IsReductionSpaceFor R G t`. -/
theorem isReductionSpaceFor_iff {R : Finset (ReductionOp Goals)} {G : Goals} {t : RedSpace Goals} :
    IsReductionSpaceFor R G t ↔ redSpaceHead t = G ∧ ∃ f : Goals → RedSpace Goals,
      (∀ G' ∈ subgoalsOf R G, IsReductionSpaceFor R G' (f G')) ∧
        redSpaceTail t = doubleFinsetFunctor.map (TypeCat.ofHom f) (redDestructor R G) := by
  change (G, t) ∈ OrderHom.gfp _ ↔ (G, t) ∈ reductionSpaceStepOp R (OrderHom.gfp _)
  rw [(reductionSpaceStepOp R).map_gfp]

private theorem exists_isReductionSpaceFor (R : Finset (ReductionOp Goals)) (G : Goals) :
    ∃ t : RedSpace Goals, IsReductionSpaceFor R G t := by
  let c : Goals ⟶ RedSpace Goals := cofreeCorec doubleFinsetFunctor
    hasFiniteSupport_finsetCompFinset (𝟙 Goals) (TypeCat.ofHom (redDestructor R))
  have hpost : { p : Goals × RedSpace Goals | p.2 = c p.1 } ⊆
      reductionSpaceStepOp R { p | p.2 = c p.1 } := by
    rintro ⟨H, t⟩ (rfl : t = c H)
    refine ⟨cofreeCorec_head_apply _ _ _ _ H, fun H' ↦ c H', fun _ _ ↦ rfl, ?_⟩
    rw [ofHom_eta]; exact cofreeCorec_tail_apply _ _ _ _ H
  exact ⟨c G, OrderHom.le_gfp (reductionSpaceStepOp R) hpost rfl⟩
private theorem unique_isReductionSpaceFor {R : Finset (ReductionOp Goals)} {G : Goals}
    {t₁ t₂ : RedSpace Goals} (h₁ : IsReductionSpaceFor R G t₁) (h₂ : IsReductionSpaceFor R G t₂) :
    t₁ = t₂ := by
  let A : Type u := { p : Goals × RedSpace Goals // p ∈ OrderHom.gfp (reductionSpaceStepOp R) }
  have hunfold := fun a : A ↦ isReductionSpaceFor_iff.mp a.2
  let fWit : A → Goals → RedSpace Goals := fun a ↦ (hunfold a).2.choose
  have hfMem := fun a : A ↦ (hunfold a).2.choose_spec.1
  have hfTail := fun a : A ↦ (hunfold a).2.choose_spec.2
  let liftElem : (a : A) → (S : { S // S ∈ redDestructor R a.1.1 }) → { G' // G' ∈ S.1 } → A :=
    fun a S x ↦ ⟨(x.1, fWit a x.1), hfMem a x.1 (subset_subgoalsOf_of_mem_redDestructor S.2 x.2)⟩
  let liftSet : (a : A) → { S // S ∈ redDestructor R a.1.1 } → finsetFunctor.obj A :=
    fun a S ↦ finsetFunctor.map (TypeCat.ofHom (liftElem a S)) S.1.attach
  let next : A ⟶ doubleFinsetFunctor.obj A := TypeCat.ofHom fun a ↦
    finsetFunctor.map (TypeCat.ofHom (liftSet a)) (redDestructor R a.1.1).attach
  let obs : A ⟶ Goals := TypeCat.ofHom fun a : A ↦ a.1.1
  let projTree : A ⟶ RedSpace Goals := TypeCat.ofHom fun a : A ↦ a.1.2
  have hproj_head : projTree ≫ cofreeHead doubleFinsetFunctor
      hasFiniteSupport_finsetCompFinset Goals = obs := hom_ext fun a ↦ (hunfold a).1
  have hproj_tail : projTree ≫ cofreeTail doubleFinsetFunctor
      hasFiniteSupport_finsetCompFinset Goals = next ≫ doubleFinsetFunctor.map projTree :=
    hom_ext fun a ↦ (hfTail a).trans (finsetFunctor_map_attach_comp (redDestructor R a.1.1)
      (liftSet a) (finsetFunctor.map projTree) (finsetFunctor.map (TypeCat.ofHom (fWit a)))
      fun S ↦ finsetFunctor_map_attach_comp S.1 (liftElem a S) projTree (TypeCat.ofHom (fWit a))
        fun _ ↦ rfl).symm
  have hobs_coalg : obs ≫ TypeCat.ofHom (redDestructor R) =
      next ≫ doubleFinsetFunctor.map obs := hom_ext fun a ↦ by
    refine (by rw [finsetFunctor.map_id]; rfl : redDestructor R a.1.1 =
        finsetFunctor.map (𝟙 (finsetFunctor.obj Goals)) (redDestructor R a.1.1)).trans
      (finsetFunctor_map_attach_comp (redDestructor R a.1.1) (liftSet a) (finsetFunctor.map obs)
        (𝟙 (finsetFunctor.obj Goals)) fun S ↦ ?_).symm
    exact (finsetFunctor_map_attach_comp S.1 (liftElem a S) obs (𝟙 Goals) fun _ ↦ rfl).trans
      (by rw [finsetFunctor.map_id]; rfl)
  have hcorec := cofreeCorec_unique doubleFinsetFunctor hasFiniteSupport_finsetCompFinset obs next
    projTree hproj_head hproj_tail
  have hfus := comp_cofreeCorec doubleFinsetFunctor hasFiniteSupport_finsetCompFinset
    (𝟙 Goals) (TypeCat.ofHom (redDestructor R)) obs next hobs_coalg
  rw [Category.comp_id] at hfus
  change projTree ⟨(G, t₁), h₁⟩ = projTree ⟨(G, t₂), h₂⟩; rw [hcorec.trans hfus.symm]; rfl

/-- Every goal `G` admits a unique reduction space satisfying `IsReductionSpaceFor R G`. -/
theorem existsUnique_isReductionSpaceFor (R : Finset (ReductionOp Goals)) (G : Goals) :
    ∃! t : RedSpace Goals, IsReductionSpaceFor R G t :=
  let ⟨t, ht⟩ := exists_isReductionSpaceFor R G
  ⟨t, ht, fun _ ht' ↦ unique_isReductionSpaceFor ht' ht⟩
/-- The reduction space of `G` under `R`, chosen as the unique greatest-fixed-point witness for
`IsReductionSpaceFor R G`. -/
noncomputable def reductionSpace (R : Finset (ReductionOp Goals)) (G : Goals) : RedSpace Goals :=
  (existsUnique_isReductionSpaceFor R G).choose
/-- `reductionSpace R G` satisfies `IsReductionSpaceFor R G`. -/
theorem isReductionSpaceFor_reductionSpace (R : Finset (ReductionOp Goals)) (G : Goals) :
    IsReductionSpaceFor R G (reductionSpace R G) :=
  (existsUnique_isReductionSpaceFor R G).choose_spec.1
/-- `IsReductionSpaceFor R G t` holds if and only if `t = reductionSpace R G`. -/
theorem isReductionSpaceFor_iff_eq_reductionSpace {R : Finset (ReductionOp Goals)} {G : Goals}
    {t : RedSpace Goals} : IsReductionSpaceFor R G t ↔ t = reductionSpace R G :=
  ⟨(existsUnique_isReductionSpaceFor R G).choose_spec.2 t,
    fun h ↦ h ▸ isReductionSpaceFor_reductionSpace R G⟩
/-- The root of `reductionSpace R G` is labeled by `G`. -/
@[simp, grind =] theorem reductionSpace_head (R : Finset (ReductionOp Goals)) (G : Goals) :
    redSpaceHead (reductionSpace R G) = G :=
  (isReductionSpaceFor_iff.mp (isReductionSpaceFor_reductionSpace R G)).1
/-- The map `G ↦ reductionSpace R G` is injective. -/
theorem reductionSpace_injective (R : Finset (ReductionOp Goals)) :
    Function.Injective (reductionSpace R) :=
  fun _ _ hEq ↦ by simpa only [reductionSpace_head] using congrArg redSpaceHead hEq
/-- The `•`-branch set of `reductionSpace R G` equals `doubleFinsetFunctor.map (reductionSpace R)`
applied to `redDestructor R G`. -/
theorem reductionSpace_tail (R : Finset (ReductionOp Goals)) (G : Goals) :
    redSpaceTail (reductionSpace R G) =
      doubleFinsetFunctor.map (TypeCat.ofHom (reductionSpace R)) (redDestructor R G) := by
  obtain ⟨_, f, hf, htail⟩ := isReductionSpaceFor_iff.mp (isReductionSpaceFor_reductionSpace R G)
  exact htail.trans (doubleFinsetFunctor_map_congr fun _ hS G' hG' ↦
    isReductionSpaceFor_iff_eq_reductionSpace.mp
      (hf G' (subset_subgoalsOf_of_mem_redDestructor hS hG')))
/-- Membership characterization for `•`-branches in `redSpaceTail (reductionSpace R G)`. -/
@[simp, grind =] theorem mem_reductionSpace_tail_iff {R : Finset (ReductionOp Goals)} {G : Goals}
    {B : Finset (RedSpace Goals)} : B ∈ redSpaceTail (reductionSpace R G) ↔
      ∃ S ∈ redDestructor R G,
        (dsimp% finsetFunctor.map (TypeCat.ofHom (reductionSpace R)) S : Finset _) = B :=
  (Eq.to_iff (congrArg (B ∈ ·) (reductionSpace_tail R G))).trans
    (mem_doubleFinsetFunctor_map_iff (TypeCat.ofHom (reductionSpace R)) (redDestructor R G) B)
/-- Coinductive fixed-point unfolding equation for `reductionSpace R G`. -/
theorem reductionSpace_eq_mk (R : Finset (ReductionOp Goals)) (G : Goals) :
    reductionSpace R G = redSpaceMk G
      (doubleFinsetFunctor.map (TypeCat.ofHom (reductionSpace R)) (redDestructor R G)) := by
  conv_lhs => rw [← redSpaceMk_head_tail (reductionSpace R G)]
  rw [reductionSpace_head, reductionSpace_tail]
/-- The root of `reductionSpace R G` has `(redDestructor R G).card` immediate `•`-children. -/
theorem reductionSpace_tail_card (R : Finset (ReductionOp Goals)) (G : Goals) :
    (redSpaceTail (reductionSpace R G)).card = (redDestructor R G).card := by
  let g : Finset Goals → Finset (RedSpace Goals) := fun S ↦
    dsimp% finsetFunctor.map (TypeCat.ofHom (reductionSpace R)) S
  have hmap : (dsimp% doubleFinsetFunctor.map (TypeCat.ofHom (reductionSpace R))
      (redDestructor R G) : Finset _) =
    (dsimp% finsetFunctor.map (TypeCat.ofHom g) (redDestructor R G) : Finset _) :=
    congrArg (fun φ ↦ finsetFunctor.map φ (redDestructor R G)) (hom_ext fun _ ↦ rfl)
  exact (congrArg Finset.card (reductionSpace_tail R G)).trans ((congrArg Finset.card hmap).trans
    (card_finsetFunctor_map_of_injective
      (finsetFunctor_map_injective (reductionSpace_injective R)) (redDestructor R G)))
/-- Each `•`-branch `B ∈ redSpaceTail (reductionSpace R G)` corresponds to a unique subgoal set
`S ∈ redDestructor R G` whose children are `{ reductionSpace R G' | G' ∈ S }`. -/
theorem reductionSpace_bullet_existsUnique (R : Finset (ReductionOp Goals)) (G : Goals) :
    ∀ B ∈ redSpaceTail (reductionSpace R G), ∃! S : Finset Goals,
      S ∈ redDestructor R G ∧ B = finsetFunctor.map (TypeCat.ofHom (reductionSpace R)) S := by
  intro B hB; rcases mem_reductionSpace_tail_iff.mp hB with ⟨S, hS, hSB⟩
  exact ⟨S, ⟨hS, hSB.symm⟩, fun _ ⟨_, hS'B⟩ ↦
    finsetFunctor_map_injective (reductionSpace_injective R) (hS'B.symm.trans hSB.symm)⟩
end CoinductiveReductionSpace

/-! ### Worrell's Stage-`2ω` Sequence, Unfolding `∇`, and Coherence -/

section StagewiseApproximationsAndCoherence
/-- Finite-stage carrier `Y_n` of Worrell's final-sequence approximation for `RedSpace Goals`. -/
noncomputable abbrev redStageFinObj (Goals : Type u) (n : ℕ) : Type u :=
  finObj (cofreeEndofunctor doubleFinsetFunctor.{u} Goals) Goals n
/-- Base-stage identity `redStageFinObj Goals 0 = Goals`. -/
lemma redStageFinObj_zero (Goals : Type u) : redStageFinObj Goals 0 = Goals := rfl
/-- Successor-stage equation `redStageFinObj Goals (n + 1) = Goals × Finset (Finset Y_n)`. -/
lemma redStageFinObj_succ (Goals : Type u) (n : ℕ) :
    redStageFinObj Goals (n + 1) = (Goals × Finset (Finset (redStageFinObj Goals n))) := rfl
variable {Goals : Type u}
/-- Recursive finite-stage approximation `∂_n : Goals → redStageFinObj Goals n`. -/
noncomputable def redStageFinMap (R : Finset (ReductionOp Goals)) (n : ℕ) (G : Goals) :
    redStageFinObj Goals n :=
  cofreeNablaFin doubleFinsetFunctor.{u} (TypeCat.ofHom (redDestructor R)) n G
/-- Stage-`0` approximation `redStageFinMap R 0` is the identity on `Goals`. -/
@[simp, grind =] theorem redStageFinMap_zero (R : Finset (ReductionOp Goals)) (G : Goals) :
    redStageFinMap R 0 G = G := by
  unfold redStageFinMap
  rw [cofreeNablaFin_zero]
  rfl
/-- Recursive step `∂_{n+1}(G) = (G, doubleFinsetFunctor.map ∂_n (∂(G)))`. -/
@[simp, grind =] theorem redStageFinMap_succ (R : Finset (ReductionOp Goals)) (n : ℕ) (G : Goals) :
    redStageFinMap R (n + 1) G =
      (G, doubleFinsetFunctor.map (TypeCat.ofHom (redStageFinMap R n)) (redDestructor R G)) :=
  (cofreeNablaFin_succ_apply doubleFinsetFunctor.{u} (TypeCat.ofHom (redDestructor R)) n G).trans
    (congrArg (G, ·) (congrArg (fun φ ↦ doubleFinsetFunctor.map φ (redDestructor R G))
      (hom_ext fun _ ↦ rfl)))
/-- Stage-`2ω` limit unfolding `∇ : Goals → RedSpace Goals` of `redDestructor R`. -/
noncomputable def redNabla (R : Finset (ReductionOp Goals)) (G : Goals) : RedSpace Goals :=
  cofreeNabla doubleFinsetFunctor.{u} hasFiniteSupport_finsetCompFinset
    (TypeCat.ofHom (redDestructor R)) G
/-- Definitional expansion of `redNabla`. -/
lemma redNabla_def (R : Finset (ReductionOp Goals)) (G : Goals) :
    redNabla R G = cofreeNabla doubleFinsetFunctor.{u} hasFiniteSupport_finsetCompFinset
      (TypeCat.ofHom (redDestructor R)) G := by rfl
/-- Root label of `redNabla R G` is `G`. -/
@[simp, grind =] theorem redNabla_head (R : Finset (ReductionOp Goals)) (G : Goals) :
    redSpaceHead (redNabla R G) = G :=
  cofreeNabla_head_apply doubleFinsetFunctor hasFiniteSupport_finsetCompFinset
    (TypeCat.ofHom (redDestructor R)) G
/-- One-step tail unfolding equation for `redNabla R G`. -/
theorem redNabla_tail (R : Finset (ReductionOp Goals)) (G : Goals) :
    redSpaceTail (redNabla R G) =
      doubleFinsetFunctor.map (TypeCat.ofHom (redNabla R)) (redDestructor R G) :=
  (cofreeNabla_tail_apply doubleFinsetFunctor hasFiniteSupport_finsetCompFinset
    (TypeCat.ofHom (redDestructor R)) G).trans
    (congrArg (fun φ ↦ doubleFinsetFunctor.map φ (redDestructor R G)) (hom_ext fun _ ↦ rfl))
/-- Projecting `redNabla R G` to finite stage `n` recovers `redStageFinMap R n G`. -/
theorem redNabla_finProj (R : Finset (ReductionOp Goals)) (n : ℕ) (G : Goals) :
    cofreeFinProj doubleFinsetFunctor.{u} Goals n (redNabla R G) = redStageFinMap R n G :=
  ConcreteCategory.congr_hom (cofreeNabla_comp_finProj doubleFinsetFunctor
    hasFiniteSupport_finsetCompFinset (TypeCat.ofHom (redDestructor R)) n) G
/-- Above `ω`, projecting `redNabla R G` to stage `ω + (k + 1)` satisfies the recursive formula. -/
theorem redNabla_twoOmegaProj_succ (R : Finset (ReductionOp Goals)) (k : ℕ) (G : Goals) :
    twoOmegaProj (cofreeEndofunctor doubleFinsetFunctor.{u} Goals) Goals
        (cofreeStep0 doubleFinsetFunctor.{u} Goals) (k + 1) (redNabla R G) =
      (G, doubleFinsetFunctor.map (TypeCat.ofHom fun H ↦
        twoOmegaProj (cofreeEndofunctor doubleFinsetFunctor.{u} Goals) Goals
          (cofreeStep0 doubleFinsetFunctor.{u} Goals) k (redNabla R H)) (redDestructor R G)) :=
  (ConcreteCategory.congr_hom (cofreeNabla_comp_twoOmegaProj_succ doubleFinsetFunctor
    hasFiniteSupport_finsetCompFinset (TypeCat.ofHom (redDestructor R)) k) G).trans
    (congrArg (G, ·) (congrArg (fun φ ↦ doubleFinsetFunctor.map φ (redDestructor R G))
      (hom_ext fun _ ↦ rfl)))
/-- Coinductive verification that `redNabla R G` satisfies `IsReductionSpaceFor R G`. -/
theorem isReductionSpaceFor_redNabla (R : Finset (ReductionOp Goals)) (G : Goals) :
    IsReductionSpaceFor R G (redNabla R G) := by
  have hpost : { p : Goals × RedSpace Goals | p.2 = redNabla R p.1 } ⊆
      reductionSpaceStepOp R { p | p.2 = redNabla R p.1 } := by
    rintro ⟨H, t⟩ (rfl : t = redNabla R H)
    exact ⟨redNabla_head R H, redNabla R, fun _ _ ↦ rfl, redNabla_tail R H⟩
  exact OrderHom.le_gfp (reductionSpaceStepOp R) hpost rfl

/-- Coherence of Worrell's stage-`2ω` unfolding `redNabla` with `reductionSpace`. -/
theorem redNabla_eq_reductionSpace (R : Finset (ReductionOp Goals)) (G : Goals) :
    redNabla R G = reductionSpace R G :=
  isReductionSpaceFor_iff_eq_reductionSpace.mp (isReductionSpaceFor_redNabla R G)
end StagewiseApproximationsAndCoherence

/-! ### Coinductive and Well-Founded Reduction Trees, Extraction, and Termination Bridge -/

section ReductionTrees
/-- Coinductive goal-labeled trees over `Goals`, realized as `cofreeObj finsetFunctor Goals`. -/
noncomputable abbrev RedTree (Goals : Type u) : Type u := cofreeObj finsetFunctor.{u} Goals
variable {Goals : Type u}
/-- Root goal label of `t : RedTree Goals`. -/
noncomputable def redTreeHead (t : RedTree Goals) : Goals :=
  cofreeHead finsetFunctor hasFiniteSupport_finsetFunctor Goals t
/-- Finite set of immediate child subtrees of `t : RedTree Goals`. -/
noncomputable def redTreeTail (t : RedTree Goals) : Finset (RedTree Goals) :=
  cofreeTail finsetFunctor hasFiniteSupport_finsetFunctor Goals t
/-- Constructs a goal-labeled tree in `RedTree Goals` from a root goal `G` and child set `C`. -/
noncomputable def redTreeMk (G : Goals) (C : Finset (RedTree Goals)) : RedTree Goals :=
  twoOmegaStep (cofreeEndofunctor finsetFunctor Goals) Goals (cofreeStep0 finsetFunctor Goals)
    (G, C)
/-- Head of `redTreeMk G C`. -/
@[simp, grind =] theorem redTreeHead_mk (G : Goals) (C : Finset (RedTree Goals)) :
    redTreeHead (redTreeMk G C) = G :=
  cofreeHead_twoOmegaStep finsetFunctor hasFiniteSupport_finsetFunctor Goals (G, C)
/-- Tail of `redTreeMk G C`. -/
@[simp, grind =] theorem redTreeTail_mk (G : Goals) (C : Finset (RedTree Goals)) :
    redTreeTail (redTreeMk G C) = C :=
  cofreeTail_twoOmegaStep finsetFunctor hasFiniteSupport_finsetFunctor Goals (G, C)
/-- Eta-law reconstructing `t` from `redTreeHead t` and `redTreeTail t`. -/
@[simp, grind =] theorem redTreeMk_head_tail (t : RedTree Goals) :
    redTreeMk (redTreeHead t) (redTreeTail t) = t :=
  twoOmegaStep_cofreeHead_cofreeTail finsetFunctor hasFiniteSupport_finsetFunctor Goals t
/-- Extensionality for `RedTree Goals` by head and tail equality. -/
theorem redTree_ext {t₁ t₂ : RedTree Goals} (hh : redTreeHead t₁ = redTreeHead t₂)
    (ht : redTreeTail t₁ = redTreeTail t₂) : t₁ = t₂ :=
  cofreeObj_eq_of_head_tail_eq finsetFunctor hasFiniteSupport_finsetFunctor hh ht

/-- Monotone one-step operator defining coinductive reduction trees under `R` via `OrderHom.gfp`. -/
noncomputable def reductionTreeStepOp (R : Finset (ReductionOp Goals)) :
    Set (Goals × RedTree Goals) →o Set (Goals × RedTree Goals) where
  toFun Q := { p | redTreeHead p.2 = p.1 ∧ ∃ ρ ∈ R, ∃ S : Finset Goals, ρ p.1 = some S ∧
    ∃ f : Goals → RedTree Goals, (∀ G' ∈ S, (G', f G') ∈ Q) ∧
      redTreeTail p.2 = finsetFunctor.map (TypeCat.ofHom f) S }
  monotone' _ _ hQ _ := fun ⟨hh, ρ, hρ, S, hS, f, hf, ht⟩ ↦
    ⟨hh, ρ, hρ, S, hS, f, fun G' hG' ↦ hQ (hf G' hG'), ht⟩
/-- Coinductive reduction-tree predicate for `G` generated by `R`. -/
def IsReductionTree (R : Finset (ReductionOp Goals)) (G : Goals) (t : RedTree Goals) : Prop :=
  (G, t) ∈ OrderHom.gfp (reductionTreeStepOp R)
/-- Fixed-point unfolding characterization of `IsReductionTree R G t`. -/
theorem isReductionTree_iff {R : Finset (ReductionOp Goals)} {G : Goals} {t : RedTree Goals} :
    IsReductionTree R G t ↔ redTreeHead t = G ∧ ∃ ρ ∈ R, ∃ S : Finset Goals, ρ G = some S ∧
      ∃ f : Goals → RedTree Goals, (∀ G' ∈ S, IsReductionTree R G' (f G')) ∧
        redTreeTail t = finsetFunctor.map (TypeCat.ofHom f) S := by
  change (G, t) ∈ OrderHom.gfp _ ↔ (G, t) ∈ reductionTreeStepOp R (OrderHom.gfp _)
  rw [(reductionTreeStepOp R).map_gfp]

/-- Inductive (well-founded) reduction tree for `G` under `R`, closing all leaves to `∅`. -/
inductive FinReductionTree (R : Finset (ReductionOp Goals)) : Goals → Type u
  /-- Node applying `ρ ∈ R` with `ρ G = some S` and supplying reduction trees for all `G' ∈ S`. -/
  | node {G : Goals} {ρ : ReductionOp Goals} (hρ : ρ ∈ R) {S : Finset Goals}
      (hG : ρ G = some S) (children : ∀ G' ∈ S, FinReductionTree R G') : FinReductionTree R G
/-- Canonical embedding of `FinReductionTree R G` into `RedTree Goals`. -/
noncomputable def FinReductionTree.toRedTree {R : Finset (ReductionOp Goals)} :
    {G : Goals} → FinReductionTree R G → RedTree Goals
  | G, .node (S := S) _ _ children => redTreeMk G (finsetFunctor.map
      (TypeCat.ofHom fun x : { G' : Goals // G' ∈ S } ↦ (children x.1 x.2).toRedTree) S.attach)
/-- Root label of `t.toRedTree` is `G`. -/
@[simp, grind =] theorem FinReductionTree.toRedTree_head {R : Finset (ReductionOp Goals)}
    {G : Goals} (t : FinReductionTree R G) : redTreeHead t.toRedTree = G := by
  cases t with | node _ _ _ => dsimp only [FinReductionTree.toRedTree]; exact redTreeHead_mk G _
/-- Immediate child set of `(FinReductionTree.node hρ hG children).toRedTree`. -/
@[simp, grind =] theorem FinReductionTree.toRedTree_tail {R : Finset (ReductionOp Goals)}
    {G : Goals} {ρ : ReductionOp Goals} (hρ : ρ ∈ R) {S : Finset Goals} (hG : ρ G = some S)
    (children : ∀ G' ∈ S, FinReductionTree R G') :
    redTreeTail (FinReductionTree.node hρ hG children).toRedTree = finsetFunctor.map
      (TypeCat.ofHom fun x : { G' : Goals // G' ∈ S } ↦ (children x.1 x.2).toRedTree) S.attach := by
  dsimp only [FinReductionTree.toRedTree]; exact redTreeTail_mk G _
/-- Projecting child roots of `(FinReductionTree.node hρ hG children).toRedTree` recovers `S`. -/
theorem FinReductionTree.map_head_toRedTree_tail {R : Finset (ReductionOp Goals)} {G : Goals}
    {ρ : ReductionOp Goals} (hρ : ρ ∈ R) {S : Finset Goals} (hG : ρ G = some S)
    (children : ∀ G' ∈ S, FinReductionTree R G') :
    finsetFunctor.map (TypeCat.ofHom redTreeHead)
        (redTreeTail (FinReductionTree.node hρ hG children).toRedTree) = S :=
  (congrArg (finsetFunctor.map (TypeCat.ofHom redTreeHead))
    (FinReductionTree.toRedTree_tail hρ hG children)).trans
    ((finsetFunctor_map_attach_comp S (fun x ↦ (children x.1 x.2).toRedTree)
      (TypeCat.ofHom redTreeHead) (𝟙 Goals) fun _ ↦ FinReductionTree.toRedTree_head _).trans
      (by rw [finsetFunctor.map_id]; rfl))

/-- Every well-founded `FinReductionTree R G` embeds as a valid `IsReductionTree R G`. -/
theorem FinReductionTree.isReductionTree {R : Finset (ReductionOp Goals)} :
    ∀ {G : Goals} (t : FinReductionTree R G), IsReductionTree R G t.toRedTree
  | G, .node (ρ := ρ) hρ (S := S) hG children => by
    classical
    let f : Goals → RedTree Goals :=
      fun G' ↦ if h : G' ∈ S then (children G' h).toRedTree else redTreeMk G' ∅
    refine isReductionTree_iff.mpr ⟨FinReductionTree.toRedTree_head _, ρ, hρ, S, hG, f,
      fun G' hG' ↦ by simp only [f, hG', ↓reduceDIte]; exact (children G' hG').isReductionTree,
      (FinReductionTree.toRedTree_tail hρ hG children).trans (Finset.ext fun u ↦ ?_)⟩
    refine (mem_finsetFunctor_map_iff _ S.attach u).trans
      (Iff.trans ?_ (mem_finsetFunctor_map_iff (TypeCat.ofHom f) S u).symm)
    simp only [TypeCat.ofHom_apply, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨G', hG', hEq⟩ ↦ ⟨G', hG', (by simp [f, hG'] : f G' = _).trans hEq⟩,
      fun ⟨G', hG', hEq⟩ ↦ ⟨G', hG', (by simp [f, hG'] : _ = f G').trans hEq⟩⟩

/-- Reflexive-transitive subgoal reachability along `chooseSubgoals : Goals → Finset Goals`. -/
def ChosenReachable (chooseSubgoals : Goals → Finset Goals) : Goals → Goals → Prop :=
  Relation.ReflTransGen (fun G G' ↦ G' ∈ chooseSubgoals G)
/-- Extracts a goal-labeled tree in `RedTree Goals` by corecursively skipping `•`-nodes. -/
noncomputable def extractRedTree (chooseSubgoals : Goals → Finset Goals) (G : Goals) :
    RedTree Goals :=
  cofreeCorec finsetFunctor hasFiniteSupport_finsetFunctor (𝟙 Goals)
    (TypeCat.ofHom chooseSubgoals) G
/-- Root label of `extractRedTree chooseSubgoals G` is `G`. -/
@[simp, grind =] theorem extractRedTree_head (chooseSubgoals : Goals → Finset Goals) (G : Goals) :
    redTreeHead (extractRedTree chooseSubgoals G) = G :=
  cofreeCorec_head_apply finsetFunctor hasFiniteSupport_finsetFunctor (𝟙 Goals)
    (TypeCat.ofHom chooseSubgoals) G
/-- Tail unfolding equation for `extractRedTree`. -/
theorem extractRedTree_tail (chooseSubgoals : Goals → Finset Goals) (G : Goals) :
    redTreeTail (extractRedTree chooseSubgoals G) =
      finsetFunctor.map (TypeCat.ofHom (extractRedTree chooseSubgoals)) (chooseSubgoals G) :=
  (cofreeCorec_tail_apply finsetFunctor hasFiniteSupport_finsetFunctor (𝟙 Goals)
    (TypeCat.ofHom chooseSubgoals) G).trans
    (congrArg (fun φ ↦ finsetFunctor.map φ (chooseSubgoals G)) (hom_ext fun _ ↦ rfl))

/-- When `chooseSubgoals` selects a branch in `redDestructor R G` on all reachable goals from `G₀`,
`extractRedTree chooseSubgoals G₀` satisfies `IsReductionTree R G₀`. -/
theorem extractRedTree_isReductionTree {R : Finset (ReductionOp Goals)}
    {chooseSubgoals : Goals → Finset Goals} {G₀ : Goals}
    (hchoose : ∀ G, ChosenReachable chooseSubgoals G₀ G → chooseSubgoals G ∈ redDestructor R G) :
    IsReductionTree R G₀ (extractRedTree chooseSubgoals G₀) := by
  let Q : Set (Goals × RedTree Goals) :=
    { p | ChosenReachable chooseSubgoals G₀ p.1 ∧ p.2 = extractRedTree chooseSubgoals p.1 }
  have hpost : Q ⊆ reductionTreeStepOp R Q := by
    rintro ⟨G, t⟩ ⟨hreach, rfl : t = extractRedTree chooseSubgoals G⟩
    obtain ⟨ρ, hρ, hρG⟩ := mem_redDestructor_iff.mp (hchoose G hreach)
    exact ⟨extractRedTree_head _ G, ρ, hρ, chooseSubgoals G, hρG, extractRedTree chooseSubgoals,
      fun _ hG' ↦ ⟨hreach.tail hG', rfl⟩, extractRedTree_tail _ G⟩
  exact OrderHom.le_gfp (reductionTreeStepOp R) hpost ⟨Relation.ReflTransGen.refl, rfl⟩

/-- Every valid choice `chooseSubgoals G ∈ redDestructor R G` matches a `•`-branch in
`redSpaceTail (reductionSpace R G)` with identical immediate child roots. -/
theorem extractRedTree_mem_reductionSpace_tail {R : Finset (ReductionOp Goals)}
    {chooseSubgoals : Goals → Finset Goals} {G : Goals}
    (hG : chooseSubgoals G ∈ redDestructor R G) :
    let B : Finset _ :=
      dsimp% finsetFunctor.map (TypeCat.ofHom (reductionSpace R)) (chooseSubgoals G)
    B ∈ redSpaceTail (reductionSpace R G) ∧
      finsetFunctor.map (TypeCat.ofHom redTreeHead) (redTreeTail (extractRedTree chooseSubgoals G))
        = finsetFunctor.map (TypeCat.ofHom redSpaceHead) B :=
  ⟨mem_reductionSpace_tail_iff.mpr ⟨chooseSubgoals G, hG, rfl⟩,
    (congrArg (finsetFunctor.map (TypeCat.ofHom redTreeHead))
      (extractRedTree_tail chooseSubgoals G)).trans
      ((finsetFunctor_map_comp_eq_self fun H _ ↦ extractRedTree_head chooseSubgoals H).trans
        (finsetFunctor_map_comp_eq_self fun H _ ↦ reductionSpace_head R H).symm)⟩

/-- Every coinductive reduction tree `t` for `G` selects a `•`-branch in `reductionSpace R G` with
matching subgoal heads and valid child reduction trees. -/
theorem reductionSpace_tail_of_isReductionTree {R : Finset (ReductionOp Goals)} {G : Goals}
    {t : RedTree Goals} (ht : IsReductionTree R G t) :
    ∃ B ∈ redSpaceTail (reductionSpace R G),
      finsetFunctor.map (TypeCat.ofHom redSpaceHead) B =
        finsetFunctor.map (TypeCat.ofHom redTreeHead) (redTreeTail t) ∧
        ∀ u ∈ redTreeTail t, IsReductionTree R (redTreeHead u) u := by
  obtain ⟨_, ρ, hρ, S, hρG, f, hf, htail⟩ := isReductionTree_iff.mp ht
  have hfh : ∀ G' ∈ S, redTreeHead (f G') = G' := fun G' hG' ↦
    (isReductionTree_iff.mp (hf G' hG')).1
  refine ⟨dsimp% finsetFunctor.map (TypeCat.ofHom (reductionSpace R)) S,
    mem_reductionSpace_tail_iff.mpr ⟨S, mem_redDestructor_iff.mpr ⟨ρ, hρ, hρG⟩, rfl⟩,
    (finsetFunctor_map_comp_eq_self fun H _ ↦ reductionSpace_head R H).trans
      ((finsetFunctor_map_comp_eq_self hfh).symm.trans
        (congrArg (finsetFunctor.map (TypeCat.ofHom redTreeHead)) htail.symm)), fun u hu ↦ ?_⟩
  rcases (mem_finsetFunctor_map_iff (TypeCat.ofHom f) S u).mp (htail ▸ hu) with ⟨G', hG', rfl⟩
  exact (hfh G' hG').symm ▸ hf G' hG'

/-- `FinReductionTree R G` is nonempty if and only if `{G}` reduces to `∅`. -/
theorem nonempty_finReductionTree_iff_reducesTo_empty {R : Finset (ReductionOp Goals)} {G : Goals} :
    Nonempty (FinReductionTree R G) ↔ ReducesTo R {G} ∅ := by
  constructor
  · rintro ⟨t⟩; induction t with | @node G ρ hρ S hG _ ih =>
      classical
      exact (reducesTo_empty_of_forall_mem ih).head
        ⟨ρ, hρ, redStep_iff_erase_union.2 ⟨G, Finset.mem_singleton_self G, S, hG, by simp⟩⟩
  · intro hred
    let L : DeductiveSystem Goals := ⟨{ p | ∃ ρ ∈ R, ρ p.2 = some p.1 }⟩
    have hp := provable_of_reducesTo_empty (L := L) (fun _ ρ hρ _ hρH ↦ ⟨ρ, hρ, hρH⟩) hred G
      (Finset.mem_singleton_self G)
    clear hred; induction hp with | step hrule _ ih =>
      rcases hrule with ⟨ρ, hρ, hρH⟩
      exact ⟨.node hρ hρH fun G' hG' ↦ Classical.choice (ih G' hG')⟩
end ReductionTrees

/-! ### Concrete Sequent Reduction Spaces and Reduction Trees -/

section ConcreteWitnesses
/-- Concrete witness for the reduction space of `G = [φ, φ.imp φ] ▷ φ` under `ljImpAxOps`: root `G`,
two `•`-branches (`∅` from `axHeadOp`, and the self-similar branch from `impLeftOp` containing
`reductionSpace ljImpAxOps G` itself and `reductionSpace ljImpAxOps ([φ, φ, φ.imp φ] ▷ φ)`). -/
theorem ex_fig_reduction_space {α : Type u} [DecidableEq α] (φ : PropForm α) :
    let G : LJSequent α := [φ, φ.imp φ] ▷ φ
    let G' : LJSequent α := [φ, φ, φ.imp φ] ▷ φ
    let B : Finset _ :=
      dsimp% finsetFunctor.map (TypeCat.ofHom (reductionSpace ljImpAxOps)) ({G, G'} : Finset _)
    redSpaceHead (reductionSpace ljImpAxOps G) = G ∧
      (redSpaceTail (reductionSpace ljImpAxOps G)).card = 2 ∧
      (∅ : Finset (RedSpace (LJSequent α))) ∈ redSpaceTail (reductionSpace ljImpAxOps G) ∧
      B ∈ redSpaceTail (reductionSpace ljImpAxOps G) ∧ B.card = 2 ∧
      reductionSpace ljImpAxOps G ∈ B ∧ reductionSpace ljImpAxOps G' ∈ B := by
  intro G G' B
  have hdest : redDestructor ljImpAxOps G = {∅, {G, G'}} := by
    ext T
    simp only [mem_redDestructor_iff, mem_ljImpAxOps_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨axHeadOp, Or.inr rfl, by simp [G, h0]⟩)
      (fun h1 ↦ ⟨impLeftOp, Or.inl rfl, by simp [G, G', h1]⟩)⟩
    rintro ⟨ρ, rfl | rfl, hT⟩
    · simp only [G, impLeftOp_pair_imp, Option.some.injEq] at hT; exact Or.inr hT.symm
    · simp only [G, axHeadOp_cons, ↓reduceIte, Option.some.injEq] at hT; exact Or.inl hT.symm
  have hne_sets : (∅ : Finset (LJSequent α)) ≠ {G, G'} := fun hEq ↦
    Finset.notMem_empty G (hEq ▸ Finset.mem_insert_self G {G'})
  have hne_goals : G ≠ G' := fun hEq ↦ by
    have hlen := congrArg (fun H : LJSequent α ↦ H.antecedent.length) hEq; simp [G, G'] at hlen
  refine ⟨reductionSpace_head ljImpAxOps G,
    by rw [reductionSpace_tail_card, hdest, Finset.card_pair hne_sets],
    mem_reductionSpace_tail_iff.mpr ⟨∅, hdest ▸ Finset.mem_insert_self _ _, Finset.ext fun z ↦
      (mem_finsetFunctor_map_iff (TypeCat.ofHom (reductionSpace ljImpAxOps)) ∅ z).trans (by simp)⟩,
    mem_reductionSpace_tail_iff.mpr
      ⟨{G, G'}, hdest ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩,
    (card_finsetFunctor_map_of_injective (reductionSpace_injective ljImpAxOps)
      ({G, G'} : Finset _)).trans (Finset.card_pair hne_goals),
    (mem_finsetFunctor_map_iff (TypeCat.ofHom (reductionSpace ljImpAxOps)) ({G, G'} : Finset _) _)
      |>.mpr ⟨G, Finset.mem_insert_self G {G'}, rfl⟩,
    (mem_finsetFunctor_map_iff (TypeCat.ofHom (reductionSpace ljImpAxOps)) ({G, G'} : Finset _) _)
      |>.mpr ⟨G', Finset.mem_insert_of_mem (Finset.mem_singleton_self G'), rfl⟩⟩

private lemma lastImp?_cons_of_some {α : Type u} {Γ : List (PropForm α)} {a b : PropForm α}
    (h : lastImp? Γ = some (a, b)) (ψ : PropForm α) : lastImp? (ψ :: Γ) = some (a, b) := by
  change (match lastImp? Γ with
    | some p => some p | none => match ψ with | .imp c d => some (c, d) | _ => none) = some (a, b)
  rw [h]

/-- Under `{impLeftOp}` on `LJSequent ℕ`, `[(p ⊃ p)] ▷ p` (`p = 0`) admits an infinite coinductive
reduction tree while `FinReductionTree {impLeftOp} G` is empty. -/
theorem ex_infinite_coind_reduction_tree :
    let G : LJSequent ℕ := [(PropForm.var 0).imp (.var 0)] ▷ (.var 0)
    (∃ t : RedTree (LJSequent ℕ), IsReductionTree {impLeftOp} G t) ∧
      IsEmpty (FinReductionTree {impLeftOp} G) := by
  intro G
  let chooseImp : LJSequent ℕ → Finset (LJSequent ℕ) := fun H ↦ (impLeftOp H).getD ∅
  have hreach_last : ∀ H : LJSequent ℕ,
      ChosenReachable chooseImp G H → lastImp? H.antecedent = some (.var 0, .var 0) := by
    intro H hreach; induction hreach with
    | refl => rfl
    | tail _ hmem ih =>
      simp only [chooseImp, impLeftOp_def, ih, Option.getD_some, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      exact hmem.elim (fun hEq ↦ hEq ▸ ih) (fun hEq ↦ hEq ▸ lastImp?_cons_of_some ih (.var 0))
  refine ⟨⟨extractRedTree chooseImp G, extractRedTree_isReductionTree fun H hreach ↦ ?_⟩,
    ⟨fun t ↦ not_reducesTo_empty_impLeftOp {G} (Finset.singleton_nonempty G)
      (nonempty_finReductionTree_iff_reducesTo_empty.mp ⟨t⟩)⟩⟩
  exact mem_redDestructor_iff.mpr ⟨impLeftOp, Finset.mem_singleton_self _,
    by simp [chooseImp, impLeftOp_def, hreach_last H hreach]⟩

/-- Explicit well-founded reduction tree for `[φ, φ.imp ψ] ▷ ψ` under `ljImpAxOps`, applying
`impLeftOp` at the root and closing both subgoals to `∅` via `axHeadOp`. -/
def figReductionTree {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    FinReductionTree ljImpAxOps ([φ, φ.imp ψ] ▷ ψ) :=
  .node (mem_ljImpAxOps_iff.mpr (Or.inl rfl)) (impLeftOp_pair_imp φ φ ψ ψ) fun G' hG' ↦
    if h₁ : G' = [φ, φ.imp ψ] ▷ φ then
      h₁ ▸ .node (mem_ljImpAxOps_iff.mpr (Or.inr rfl)) (S := ∅) (by simp) fun _ hmem ↦ nomatch hmem
    else
      have h₂ : G' = [ψ, φ, φ.imp ψ] ▷ ψ :=
        (Finset.mem_insert.mp hG').elim (fun hEq ↦ False.elim (h₁ hEq)) Finset.mem_singleton.mp
      h₂ ▸ .node (mem_ljImpAxOps_iff.mpr (Or.inr rfl)) (S := ∅) (by simp) fun _ hmem ↦ nomatch hmem

private lemma toRedTree_tail_empty {Goals : Type u} {R : Finset (ReductionOp Goals)}
    {G : Goals} {ρ : ReductionOp Goals} (hρ : ρ ∈ R) (hG : ρ G = some ∅)
    (children : ∀ G' ∈ (∅ : Finset Goals), FinReductionTree R G') :
    redTreeTail (FinReductionTree.node hρ hG children).toRedTree = ∅ := by
  rw [FinReductionTree.toRedTree_tail]
  exact Finset.ext fun v ↦ (mem_finsetFunctor_map_iff _ (∅ : Finset Goals).attach v).trans (by simp)

/-- Verification of `figReductionTree φ ψ`: valid coinductive reduction tree with root
`[φ, φ.imp ψ] ▷ ψ`, subgoal set `{[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ}`, and leaf tails `∅`. -/
theorem ex_fig_reduction_tree {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    let t := (figReductionTree φ ψ).toRedTree
    IsReductionTree ljImpAxOps ([φ, φ.imp ψ] ▷ ψ) t ∧ redTreeHead t = [φ, φ.imp ψ] ▷ ψ ∧
      finsetFunctor.map (TypeCat.ofHom redTreeHead) (redTreeTail t) =
        ({[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ} : Finset (LJSequent α)) ∧
      ∀ u ∈ redTreeTail t, redTreeTail u = ∅ := by
  intro t
  have hne : ([φ, φ.imp ψ] ▷ φ) ≠ ([ψ, φ, φ.imp ψ] ▷ ψ) := fun hEq ↦ by
    have hlen := congrArg (fun H : LJSequent α ↦ H.antecedent.length) hEq; simp at hlen
  refine ⟨(figReductionTree φ ψ).isReductionTree, (figReductionTree φ ψ).toRedTree_head,
    FinReductionTree.map_head_toRedTree_tail _ _ _, fun u hu ↦ ?_⟩
  dsimp only [t, figReductionTree] at hu; rw [FinReductionTree.toRedTree_tail] at hu
  rcases (mem_finsetFunctor_map_iff _ _ u).mp hu with ⟨⟨G', hG'⟩, _, hEq⟩
  simp only [TypeCat.ofHom_apply] at hEq; rw [← hEq]
  rcases Finset.mem_insert.mp hG' with rfl | hmem
  · simp only [↓reduceDIte]; exact toRedTree_tail_empty _ _ _
  · obtain rfl : G' = [ψ, φ, φ.imp ψ] ▷ ψ := Finset.mem_singleton.mp hmem
    simp only [Ne.symm hne, ↓reduceDIte]; exact toRedTree_tail_empty _ _ _
end ConcreteWitnesses

end Papers.arxiv_2412_14758
