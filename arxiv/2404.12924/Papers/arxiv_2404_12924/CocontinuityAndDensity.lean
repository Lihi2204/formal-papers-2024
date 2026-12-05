module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Tataru, "Partial orders are the free
   conservative cocompletion of total orders", arXiv:2404.12924,
   https://arxiv.org/abs/2404.12924, DOI: https://doi.org/10.70930/tac/10wg15rg. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Papers.arxiv_2404_12924.Preliminaries

import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order

/-!
# Cocontinuity and Density of the Inclusion `Δ ↪ Pos`

Formalizes the first half of Section 3 of Calin Tataru's paper *"Partial orders are the free
conservative cocompletion of total orders"* (`arXiv:2404.12924`, `Posets.tex` lines 229–380),
inside `namespace Papers.arxiv_2404_12924`:

1. **Cocontinuity of `simplexToLinOrd`**: following David Gao's proof, any colimit cocone in
   `SimplexCategory` has a nonempty indexing category (`simplex_nonempty_of_isColimit`), jointly
   surjective legs (`simplex_jointly_surjective_of_isColimit`), and any cocone into `LinOrd.{u}`
   has a finite nonempty image via `OrderHom.retractOfInjective` (`prop:split-mono`), proving
   `PreservesColimitsOfSize.{v, w} simplexToLinOrd.{u}`.
2. **Cocontinuity of `linOrdToPartOrd` and `SimplexCategory.toPartOrd`**: via Szpilrajn
   factorization order reflection (`PartOrd.reflects_le_of_forall_factor`,
   `Order.linearOrderOfReflectsLe`), `linOrdToPartOrd.{u}` preserves colimits of size `{v, w}`
   for `[UnivLE.{w, u}]`, yielding `PreservesColimitsOfSize.{v, w} SimplexCategory.toPartOrd.{u}`
   (`prop:delta-cocontinuous`) and cocontinuity of `nonemptyFinLinOrdToPartOrd.{0}`.
3. **Density of `SimplexCategory.toPartOrd` and continuity of the poset nerve**: every poset
   `P : PartOrd.{u}` is canonically the colimit of its finite chains
   (`instIsDenseSimplexToPartOrd`, `prop:delta-dense`); via Ulmer's theorem
   (`CategoryTheory.Functor.Dense`), `PartOrd.nerveFunctor.{u}` is naturally isomorphic to
   `Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{u}`, hence is fully faithful and lands in
   continuous simplicial sets.

## Main declarations

- `Papers.arxiv_2404_12924.simplex_jointly_surjective_of_isColimit`: colimit cocones in
  `SimplexCategory` are jointly surjective.
- `Papers.arxiv_2404_12924.instPreservesColimitsOfSizeSimplexToLinOrd`: cocontinuity of
  `Δ ↪ Tos`.
- `Papers.arxiv_2404_12924.instPreservesColimitsOfSizeLinOrdToPartOrd`: cocontinuity of
  `Tos ↪ Pos`.
- `Papers.arxiv_2404_12924.instPreservesColimitsOfSizeSimplexToPartOrd`,
  `Papers.arxiv_2404_12924.instPreservesColimitsOfShapeNonemptyFinLinOrdToPartOrd`:
  cocontinuity of `Δ ↪ Pos`.
- `Papers.arxiv_2404_12924.instIsDenseSimplexToPartOrd`,
  `Papers.arxiv_2404_12924.instIsDenseNonemptyFinLinOrdToPartOrd`: density of `Δ ↪ Pos`.
- `Papers.arxiv_2404_12924.partOrdNerveIsoRestrictedYoneda`,
  `Papers.arxiv_2404_12924.instFullPartOrdNerveFunctor`,
  `Papers.arxiv_2404_12924.instFaithfulPartOrdNerveFunctor`,
  `Papers.arxiv_2404_12924.isContinuousOfSize_partOrdNerveFunctor_obj`,
  `Papers.arxiv_2404_12924.partOrdNerveFunctor_δ_obj`,
  `Papers.arxiv_2404_12924.partOrdNerveFunctor_σ_obj`: full faithfulness, continuity, and
  explicit simplicial formulas for `PartOrd.nerveFunctor`.

## Source correspondence

Corresponds to `Posets.tex` (`arXiv:2404.12924`, lines 229–380):
- `\label{prop:split-mono}`: `OrderHom.exists_retraction_of_injective`,
  `LinOrd.exists_isSplitMono_of_injective`, `NonemptyFinLinOrd.exists_isSplitMono_of_injective`.
- Proposition (cocontinuity of `Δ ↪ Tos`): `instPreservesColimitsOfSizeSimplexToLinOrd`.
- Proposition (cocontinuity of `Tos ↪ Pos`): `instPreservesColimitsOfSizeLinOrdToPartOrd`.
- `\label{prop:delta-cocontinuous}`: `instPreservesColimitsOfSizeSimplexToPartOrd`,
  `instPreservesColimitsOfShapeNonemptyFinLinOrdToPartOrd`.
- `\label{prop:delta-dense}`: `instIsDenseSimplexToPartOrd`,
  `instIsDenseNonemptyFinLinOrdToPartOrd`.
- Continuity & full faithfulness of `N` and explicit chain formulas:
  `partOrdNerveIsoRestrictedYoneda`, `instFullPartOrdNerveFunctor`,
  `instFaithfulPartOrdNerveFunctor`, `isContinuousOfSize_partOrdNerveFunctor_obj`,
  `partOrdNerveFunctor_δ_obj`, `partOrdNerveFunctor_σ_obj`.

## Formalization Notes

None for lines 229–380.
-/

public section

namespace Papers.arxiv_2404_12924

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Simplicial Papers.arxiv_2404_12924

universe w v u

section SimplexColimitsInLinOrd

/-- Every colimit cocone in `SimplexCategory` has jointly surjective legs on `Fin (c.pt.len + 1)`.
-/
theorem simplex_jointly_surjective_of_isColimit {J : Type w} [Category.{v} J]
    {D : J ⥤ SimplexCategory} {c : Cocone D} (hc : IsColimit c) (a : Fin (c.pt.len + 1)) :
    ∃ (j : J) (x : Fin ((D.obj j).len + 1)), (c.ι.app j).toOrderHom x = a := by
  by_contra hmiss
  push Not at hmiss
  let f₀ : c.pt ⟶ ⦋1⦌ := SimplexCategory.toMk₁ a.castSucc
  let f₁ : c.pt ⟶ ⦋1⦌ := SimplexCategory.toMk₁ a.succ
  have heq : f₀ = f₁ := hc.hom_ext fun j ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      have hxne : (c.ι.app j).toOrderHom x ≠ a := hmiss j x
      change SimplexCategory.toMk₁ a.castSucc ((c.ι.app j).toOrderHom x) =
        SimplexCategory.toMk₁ a.succ ((c.ι.app j).toOrderHom x)
      rw [SimplexCategory.toMk₁_apply, SimplexCategory.toMk₁_apply]
      have hiff : ((c.ι.app j).toOrderHom x).castSucc < a.castSucc ↔
          ((c.ι.app j).toOrderHom x).castSucc < a.succ := by
        simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hxne ·)⟩
      simp only [hiff]))
  exact absurd (SimplexCategory.toMk₁_injective heq) (Fin.castSucc_lt_succ.ne)

/-- Image finiteness and order isomorphism used in David Gao's proof of cocontinuity of
`Δ ↪ Tos`. -/
private noncomputable def toLinOrdImIso {J : Type w} [Category.{v} J]
    {D : J ⥤ SimplexCategory} {c : Cocone D} (hc : IsColimit c)
    (s : Cocone (D ⋙ simplexToLinOrd.{u})) :
    Σ (Im : Set s.pt) (_ : Fintype Im), Im ≃o Fin (Fintype.card Im - 1 + 1) := by
  classical
  have hJ : Nonempty J := simplex_nonempty_of_isColimit hc
  let Im : Set s.pt :=
    { t : s.pt | ∃ (j : J) (x : (D ⋙ simplexToLinOrd.{u}).obj j), s.ι.app j x = t }
  let toIm (j : J) (i : Fin ((D.obj j).len + 1)) : Im :=
    ⟨s.ι.app j (ULift.up i), j, ULift.up i, rfl⟩
  have htoImNat {j₁ j₂ : J} (f : j₁ ⟶ j₂) (i : Fin ((D.obj j₁).len + 1)) :
      toIm j₂ ((D.map f).toOrderHom i) = toIm j₁ i :=
    Subtype.ext (ConcreteCategory.congr_hom (s.w f) (ULift.up i))
  have hIm_card : ∀ S : Finset s.pt, S.Nonempty → (↑S ⊆ Im) → S.card ≤ c.pt.len + 1 := by
    intro S hSne hS
    let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    let incl : S →o Im := ⟨fun x ↦ ⟨x.1, hS x.2⟩, fun _ _ h ↦ h⟩
    have hincl : Function.Injective incl := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : Im ↦ z.1) h)
    let r : Im →o S := OrderHom.retractOfInjective incl
    have hk : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel hSne.card_pos).symm
    let e' : S ≃o Fin (S.card - 1 + 1) := (S.orderIsoOfFin hk).symm
    let cS : Cocone D :=
      { pt := ⦋S.card - 1⦌
        ι :=
          { app j := SimplexCategory.Hom.mk
              { toFun := fun i ↦ e' (r (toIm j i))
                monotone' := fun i₁ i₂ hi ↦
                  e'.monotone (r.monotone ((s.ι.app j).hom.monotone hi)) }
            naturality {j₁ j₂} f := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
              (funext fun i ↦ congrArg (fun t ↦ e' (r t)) (htoImNat f i))) } }
    let uS : c.pt ⟶ ⦋S.card - 1⦌ := hc.desc cS
    have huS : Function.Surjective uS.toOrderHom := by
      intro z
      obtain ⟨⟨t, htS⟩, rfl⟩ := e'.surjective z
      obtain ⟨j, ⟨i⟩, rfl⟩ := hS htS
      refine ⟨(c.ι.app j).toOrderHom i, ?_⟩
      have hfac := congrArg (fun f : D.obj j ⟶ cS.pt ↦ f.toOrderHom i) (hc.fac cS j)
      change uS.toOrderHom ((c.ι.app j).toOrderHom i) =
        e' (r (incl ⟨s.ι.app j (ULift.up i), htS⟩)) at hfac
      rwa [OrderHom.retractOfInjective_apply_self incl hincl] at hfac
    simpa [← hk] using Fintype.card_le_of_surjective uS.toOrderHom huS
  have hIm_fin : Im.Finite := by
    by_contra hinf
    have _ : Infinite Im := Set.infinite_coe_iff.mpr hinf
    obtain ⟨T, hTcard⟩ := Infinite.exists_subset_card_eq Im (c.pt.len + 2)
    let S : Finset s.pt := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_map, hTcard]
      omega)
    have hSsub : ↑S ⊆ Im := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_map] at hx
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := hx
      exact hy
    have hle := hIm_card S hSne hSsub
    rw [Finset.card_map, hTcard] at hle
    omega
  have _ : Fintype Im := hIm_fin.fintype
  have hIm_ne : Nonempty Im := by
    obtain ⟨j₀⟩ := hJ
    exact ⟨toIm j₀ 0⟩
  have hk : Fintype.card Im = Fintype.card Im - 1 + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  exact ⟨Im, inferInstance, (Fintype.orderIsoFinOfCardEq Im hk).symm⟩

private noncomputable def toLinOrdDescData {J : Type w} [Category.{v} J]
    {D : J ⥤ SimplexCategory} {c : Cocone D} (hc : IsColimit c)
    (s : Cocone (D ⋙ simplexToLinOrd.{u})) :
    { desc : simplexToLinOrd.{u}.obj c.pt ⟶ s.pt //
      (∀ j, (simplexToLinOrd.{u}.mapCocone c).ι.app j ≫ desc = s.ι.app j) ∧
      (∀ m : simplexToLinOrd.{u}.obj c.pt ⟶ s.pt,
        (∀ j, (simplexToLinOrd.{u}.mapCocone c).ι.app j ≫ m = s.ι.app j) → m = desc) } :=
  let aux := toLinOrdImIso hc s
  let _ := aux.2.1
  let eIm := aux.2.2
  let cIm : Cocone D :=
    { pt := ⦋Fintype.card aux.1 - 1⦌
      ι :=
        { app j := SimplexCategory.Hom.mk
            { toFun := fun i ↦ eIm ⟨s.ι.app j (ULift.up i), j, ULift.up i, rfl⟩
              monotone' := fun _ _ hi ↦ eIm.monotone ((s.ι.app j).hom.monotone hi) }
          naturality {_ _} f := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
            congrArg eIm (Subtype.ext (ConcreteCategory.congr_hom (s.w f) (ULift.up i))))) } }
  let vIm : c.pt ⟶ cIm.pt := hc.desc cIm
  let desc : simplexToLinOrd.{u}.obj c.pt ⟶ s.pt := LinOrd.ofHom
    { toFun := fun x ↦ (eIm.symm (vIm.toOrderHom x.down)).1
      monotone' := fun _ _ hxy ↦ eIm.symm.monotone (vIm.toOrderHom.monotone hxy) }
  ⟨desc,
    (fun j ↦ by
      ext ⟨i⟩
      have hfac := congrArg (fun f : D.obj j ⟶ cIm.pt ↦ f.toOrderHom i) (hc.fac cIm j)
      change (eIm.symm ((c.ι.app j ≫ vIm).toOrderHom i)).1 = s.ι.app j (ULift.up i)
      rw [hfac]
      exact congrArg Subtype.val (eIm.symm_apply_apply _)),
    (fun m hm ↦ by
      refine LinOrd.hom_ext (OrderHom.ext _ _ (funext fun ⟨x⟩ ↦ ?_))
      obtain ⟨j, i, rfl⟩ := simplex_jointly_surjective_of_isColimit hc x
      have h1 : m (ULift.up ((c.ι.app j).toOrderHom i)) = s.ι.app j (ULift.up i) :=
        ConcreteCategory.congr_hom (hm j) (ULift.up i)
      have hfac := congrArg (fun f : D.obj j ⟶ cIm.pt ↦ f.toOrderHom i) (hc.fac cIm j)
      change m (ULift.up ((c.ι.app j).toOrderHom i)) =
        (eIm.symm ((c.ι.app j ≫ vIm).toOrderHom i)).1
      have heval : (cIm.ι.app j).toOrderHom i = eIm ⟨s.ι.app j (ULift.up i), j, ULift.up i, rfl⟩ :=
        rfl
      rw [h1, hfac, heval]
      exact (congrArg Subtype.val
        (eIm.symm_apply_apply ⟨s.ι.app j (ULift.up i), j, ULift.up i, rfl⟩)).symm)⟩

/-- **Cocontinuity of `Δ ↪ Tos`** (David Gao's proof): `simplexToLinOrd.{u}` preserves all
colimits of arbitrary shape `J : Type w` (`[Category.{v} J]`). -/
scoped instance instPreservesColimitsOfSizeSimplexToLinOrd :
    PreservesColimitsOfSize.{v, w} simplexToLinOrd.{u} where
  preservesColimitsOfShape :=
    { preservesColimit :=
        { preserves := fun hc ↦
            ⟨{ desc := fun s ↦ (toLinOrdDescData hc s).1
               fac := fun s ↦ (toLinOrdDescData hc s).2.1
               uniq := fun s ↦ (toLinOrdDescData hc s).2.2 }⟩ } }

end SimplexColimitsInLinOrd

section LinOrdInPartOrd

/-- **Cocontinuity of `Tos ↪ Pos`**: `linOrdToPartOrd.{u}` preserves colimits of every shape
`J` with `[Small.{u} J]`. -/
scoped instance instPreservesColimitsOfShapeLinOrdToPartOrd (J : Type w) [Category.{v} J]
    [Small.{u} J] :
    PreservesColimitsOfShape J linOrdToPartOrd.{u} where
  preservesColimit {D} :=
    { preserves := fun {c} hc ↦ by
        let p : Cocone (D ⋙ linOrdToPartOrd.{u}) := colimit.cocone (D ⋙ linOrdToPartOrd.{u})
        let hcP : IsColimit p := colimit.isColimit (D ⋙ linOrdToPartOrd.{u})
        let uMap : p.pt ⟶ linOrdToPartOrd.obj c.pt := hcP.desc (linOrdToPartOrd.mapCocone c)
        have hfacLin : ∀ (L : LinOrd.{u}) (i : p.pt ⟶ PartOrd.of L),
            Function.Bijective i → ∃ v : linOrdToPartOrd.obj c.pt ⟶ PartOrd.of L,
              i = uMap ≫ v := by
          intro L i _
          let cL : Cocone D :=
            { pt := L
              ι :=
                { app j := LinOrd.ofHom (p.ι.app j ≫ i).hom
                  naturality {j₁ j₂} f := by
                    ext x
                    exact ConcreteCategory.congr_hom (p.w f =≫ i) x } }
          let vLin : c.pt ⟶ L := hc.desc cL
          refine ⟨linOrdToPartOrd.map vLin, hcP.hom_ext fun j ↦ ?_⟩
          have hj := hc.fac cL j
          have hup := hcP.fac (linOrdToPartOrd.mapCocone c) j
          change p.ι.app j ≫ i = p.ι.app j ≫ (uMap ≫ linOrdToPartOrd.map vLin)
          rw [← Category.assoc, hup]
          ext x
          exact (ConcreteCategory.congr_hom hj x).symm
        have huRefl : ∀ x y : p.pt, uMap x ≤ uMap y → x ≤ y :=
          PartOrd.reflects_le_of_forall_factor uMap hfacLin
        let uHom : p.pt →o c.pt := ⟨fun x ↦ uMap x, uMap.hom.monotone⟩
        let instLin : LinearOrder p.pt :=
          Order.linearOrderOfReflectsLe uHom huRefl
        let pLin : LinOrd.{u} := @LinOrd.of p.pt instLin
        let cPLin : Cocone D :=
          { pt := pLin
            ι :=
              { app j := LinOrd.ofHom (p.ι.app j).hom
                naturality {j₁ j₂} f := by
                  ext x
                  exact ConcreteCategory.congr_hom (p.w f) x } }
        let wLin : c.pt ⟶ pLin := hc.desc cPLin
        let wPart : linOrdToPartOrd.obj c.pt ⟶ p.pt := PartOrd.ofHom wLin.hom
        have hwu : wPart ≫ uMap = 𝟙 (linOrdToPartOrd.obj c.pt) := by
          have hlin : wLin ≫ LinOrd.ofHom uHom = 𝟙 c.pt := by
            refine hc.hom_ext fun j ↦ ?_
            have h1 := hc.fac cPLin j
            have h2 := hcP.fac (linOrdToPartOrd.mapCocone c) j
            ext x
            have h1x := ConcreteCategory.congr_hom h1 x
            have h2x := ConcreteCategory.congr_hom h2 x
            exact (congrArg uMap h1x).trans h2x
          ext x
          exact ConcreteCategory.congr_hom hlin x
        have huw : uMap ≫ wPart = 𝟙 p.pt := by
          refine hcP.hom_ext fun j ↦ ?_
          have h1 := hcP.fac (linOrdToPartOrd.mapCocone c) j
          have h2 := hc.fac cPLin j
          ext x
          have h1x := ConcreteCategory.congr_hom h1 x
          have h2x := ConcreteCategory.congr_hom h2 x
          exact (congrArg wPart h1x).trans h2x
        let iso : p.pt ≅ linOrdToPartOrd.obj c.pt := ⟨uMap, wPart, huw, hwu⟩
        let coneIso : p ≅ linOrdToPartOrd.mapCocone c :=
          Cocone.ext iso fun j ↦ hcP.fac (linOrdToPartOrd.mapCocone c) j
        exact ⟨IsColimit.ofIsoColimit hcP coneIso⟩ }

/-- **Cocontinuity of `Tos ↪ Pos`**: `linOrdToPartOrd.{u}` preserves colimits of size `{v, w}`
whenever `[UnivLE.{w, u}]`. -/
scoped instance instPreservesColimitsOfSizeLinOrdToPartOrd [UnivLE.{w, u}] :
    PreservesColimitsOfSize.{v, w} linOrdToPartOrd.{u} where
  preservesColimitsOfShape := instPreservesColimitsOfShapeLinOrdToPartOrd _

end LinOrdInPartOrd

section SimplexInPartOrd

private abbrev toLinPartOrdComp : SimplexCategory ⥤ PartOrd.{u} :=
  simplexToLinOrd.{u} ⋙ linOrdToPartOrd.{u}

/-- **Cocontinuity of `Δ ↪ Pos`**: `SimplexCategory.toPartOrd.{u}` preserves colimits of every
shape `J` with `[Small.{u} J]`. -/
scoped instance instPreservesColimitsOfShapeSimplexToPartOrd (J : Type w) [Category.{v} J]
    [Small.{u} J] :
    PreservesColimitsOfShape J SimplexCategory.toPartOrd.{u} := by
  have _ : PreservesColimitsOfShape J toLinPartOrdComp.{u} :=
    Limits.comp_preservesColimitsOfShape simplexToLinOrd.{u} linOrdToPartOrd.{u}
  exact preservesColimitsOfShape_of_natIso toLinOrdCompToPartOrdIso.{u}

/-- **Cocontinuity of `Δ ↪ Pos`**: `SimplexCategory.toPartOrd.{u}` preserves all colimits of size
`{v, w}` whenever `[UnivLE.{w, u}]`. -/
scoped instance instPreservesColimitsOfSizeSimplexToPartOrd [UnivLE.{w, u}] :
    PreservesColimitsOfSize.{v, w} SimplexCategory.toPartOrd.{u} where
  preservesColimitsOfShape := instPreservesColimitsOfShapeSimplexToPartOrd _

private instance instIsDenseToLinPartOrdComp : toLinPartOrdComp.{u}.IsDense where
  isDenseAt P :=
    let ptHom (x : P) : toLinPartOrdComp.{u}.obj ⦋0⦌ ⟶ P :=
      PartOrd.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩
    let edgeHom {x y : P} (hxy : x ≤ y) : toLinPartOrdComp.{u}.obj ⦋1⦌ ⟶ P :=
      PartOrd.ofHom
        ⟨fun i ↦ if i.down = 0 then x else y, fun ⟨i⟩ ⟨j⟩ hij ↦ by
          fin_cases i <;> fin_cases j
          · exact le_rfl
          · exact hxy
          · exact absurd (ULift.up_le.mp hij) (by decide)
          · exact le_rfl⟩
    ⟨{ desc s := PartOrd.ofHom
        { toFun := fun x ↦ s.ι.app (CostructuredArrow.mk (ptHom x)) (ULift.up 0)
          monotone' := fun x y hxy ↦ by
            let j0 : CostructuredArrow toLinPartOrdComp.{u} P := CostructuredArrow.mk (ptHom x)
            let j1 : CostructuredArrow toLinPartOrdComp.{u} P := CostructuredArrow.mk (ptHom y)
            let j01 : CostructuredArrow toLinPartOrdComp.{u} P :=
              CostructuredArrow.mk (edgeHom hxy)
            let φ0 : j0 ⟶ j01 := CostructuredArrow.homMk (SimplexCategory.δ (1 : Fin 2)) (by
              ext ⟨i⟩
              fin_cases i
              rfl)
            let φ1 : j1 ⟶ j01 := CostructuredArrow.homMk (SimplexCategory.δ (0 : Fin 2)) (by
              ext ⟨i⟩
              fin_cases i
              rfl)
            have hw0 := ConcreteCategory.congr_hom (s.w φ0) (ULift.up (0 : Fin 1))
            have hw1 := ConcreteCategory.congr_hom (s.w φ1) (ULift.up (0 : Fin 1))
            change s.ι.app j0 (ULift.up 0) ≤ s.ι.app j1 (ULift.up 0)
            rw [← hw0, ← hw1]
            exact (s.ι.app j01).hom.monotone (ULift.up_le.mpr (by decide : (0 : Fin 2) ≤ 1)) }
       fac s j := by
        ext ⟨i⟩
        let j0 : CostructuredArrow toLinPartOrdComp.{u} P :=
          CostructuredArrow.mk (ptHom (j.hom (ULift.up i)))
        let φ : j0 ⟶ j :=
          CostructuredArrow.homMk (SimplexCategory.const ⦋0⦌ j.left i) (by
            ext ⟨k⟩
            fin_cases k
            rfl)
        exact (ConcreteCategory.congr_hom (s.w φ) (ULift.up (0 : Fin 1))).symm
       uniq s m hm := by
        ext x
        exact ConcreteCategory.congr_hom (hm (CostructuredArrow.mk (ptHom x))) (ULift.up 0) }⟩

/-- **Density of `Δ ↪ Pos`**: `SimplexCategory.toPartOrd.{u} : SimplexCategory ⥤ PartOrd.{u}` is
dense for every universe `u`. -/
scoped instance instIsDenseSimplexToPartOrd : SimplexCategory.toPartOrd.{u}.IsDense :=
  @Functor.IsDense.of_iso _ _ _ _ toLinPartOrdComp.{u} SimplexCategory.toPartOrd.{u}
    toLinOrdCompToPartOrdIso.{u} instIsDenseToLinPartOrdComp.{u}

/-- `nonemptyFinLinOrdToPartOrd.{0} : NonemptyFinLinOrd.{0} ⥤ PartOrd.{0}` preserves all small
colimits. -/
scoped instance instPreservesColimitsOfShapeNonemptyFinLinOrdToPartOrd (J : Type v)
    [Category.{w} J] [Small.{0} J] :
    PreservesColimitsOfShape J nonemptyFinLinOrdToPartOrd.{0} := by
  let _ : PreservesColimitsOfShape J
      (SimplexCategory.skeletalEquivalence.inverse ⋙ SimplexCategory.toPartOrd.{0}) :=
    Limits.comp_preservesColimitsOfShape _ _
  let e : (SimplexCategory.skeletalEquivalence.inverse ⋙ SimplexCategory.toPartOrd.{0}) ≅
      nonemptyFinLinOrdToPartOrd.{0} :=
    Functor.isoWhiskerLeft _ skeletalFunctorCompToPartOrdIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight SimplexCategory.skeletalEquivalence.counitIso
        nonemptyFinLinOrdToPartOrd.{0} ≪≫
      Functor.leftUnitor _
  exact preservesColimitsOfShape_of_natIso e

/-- `nonemptyFinLinOrdToPartOrd.{0}` is dense. -/
scoped instance instIsDenseNonemptyFinLinOrdToPartOrd :
    nonemptyFinLinOrdToPartOrd.{0}.IsDense where
  isDenseAt P :=
    let ptObj : NonemptyFinLinOrd.{0} := NonemptyFinLinOrd.of (Fin 1)
    let edgeObj : NonemptyFinLinOrd.{0} := NonemptyFinLinOrd.of (Fin 2)
    let ptHom (x : P) : nonemptyFinLinOrdToPartOrd.{0}.obj ptObj ⟶ P :=
      PartOrd.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩
    let edgeHom {x y : P} (hxy : x ≤ y) : nonemptyFinLinOrdToPartOrd.{0}.obj edgeObj ⟶ P :=
      PartOrd.ofHom
        ⟨fun i ↦ if i = 0 then x else y, fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · exact le_rfl
          · exact hxy
          · exact absurd hij (by decide)
          · exact le_rfl⟩
    ⟨{ desc s := PartOrd.ofHom
        { toFun := fun x ↦ s.ι.app (CostructuredArrow.mk (ptHom x)) (0 : Fin 1)
          monotone' := fun x y hxy ↦ by
            let j0 : CostructuredArrow nonemptyFinLinOrdToPartOrd.{0} P :=
              CostructuredArrow.mk (ptHom x)
            let j1 : CostructuredArrow nonemptyFinLinOrdToPartOrd.{0} P :=
              CostructuredArrow.mk (ptHom y)
            let j01 : CostructuredArrow nonemptyFinLinOrdToPartOrd.{0} P :=
              CostructuredArrow.mk (edgeHom hxy)
            let δ1 : ptObj ⟶ edgeObj :=
              NonemptyFinLinOrd.ofHom ⟨fun _ ↦ (0 : Fin 2), fun _ _ _ ↦ le_rfl⟩
            let δ0 : ptObj ⟶ edgeObj :=
              NonemptyFinLinOrd.ofHom ⟨fun _ ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩
            let φ0 : j0 ⟶ j01 := CostructuredArrow.homMk δ1 (by
              refine PartOrd.ext fun (i : Fin 1) ↦ ?_
              fin_cases i
              rfl)
            let φ1 : j1 ⟶ j01 := CostructuredArrow.homMk δ0 (by
              refine PartOrd.ext fun (i : Fin 1) ↦ ?_
              fin_cases i
              rfl)
            have hw0 := ConcreteCategory.congr_hom (s.w φ0) (0 : Fin 1)
            have hw1 := ConcreteCategory.congr_hom (s.w φ1) (0 : Fin 1)
            change s.ι.app j0 (0 : Fin 1) ≤ s.ι.app j1 (0 : Fin 1)
            rw [← hw0, ← hw1]
            exact (s.ι.app j01).hom.monotone (by decide : (0 : Fin 2) ≤ 1) }
       fac s j := by
        refine PartOrd.ext fun i ↦ ?_
        let j0 : CostructuredArrow nonemptyFinLinOrdToPartOrd.{0} P :=
          CostructuredArrow.mk (ptHom (j.hom i))
        let ci : ptObj ⟶ j.left :=
          NonemptyFinLinOrd.ofHom ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩
        let φ : j0 ⟶ j :=
          CostructuredArrow.homMk ci (by
            refine PartOrd.ext fun (k : Fin 1) ↦ ?_
            fin_cases k
            rfl)
        exact (ConcreteCategory.congr_hom (s.w φ) (0 : Fin 1)).symm
       uniq s m hm := by
        refine PartOrd.ext fun x ↦ ?_
        exact ConcreteCategory.congr_hom (hm (CostructuredArrow.mk (ptHom x))) (0 : Fin 1) }⟩

end SimplexInPartOrd

section PosetNerve

/-- Equivalence between `ComposableArrows P n` (chains `Fin (n + 1) →o P`) and
`SimplexCategory.toPartOrd.{u}.obj ⦋n⦌ ⟶ P`. -/
def partOrdComposableArrowsEquivHom (P : PartOrd.{u}) (n : SimplexCategory) :
    ComposableArrows P n.len ≃ (SimplexCategory.toPartOrd.{u}.obj n ⟶ P) where
  toFun c := PartOrd.ofHom
    ⟨fun i ↦ c.obj i.down, fun _ _ h ↦ leOfHom (c.map (homOfLE h))⟩
  invFun f :=
    Monotone.functor (f := fun i : Fin (n.len + 1) ↦ f (ULift.up i)) fun _ _ h ↦ f.hom.monotone h
  left_inv c := by
    apply ComposableArrows.ext (fun _ ↦ rfl)
    subsingleton
  right_inv f := by
    ext i
    rfl

/-- Canonical natural isomorphism `PartOrd.nerveFunctor.{u} ≅
Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{u}`. -/
def partOrdNerveIsoRestrictedYoneda :
    PartOrd.nerveFunctor.{u} ≅ Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{u} :=
  NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun n ↦ Equiv.toIso (partOrdComposableArrowsEquivHom P n.unop))
      fun {n m} f ↦ by
        ext c
        exact PartOrd.ext fun i ↦ rfl)
    fun {P Q} g ↦ by
      ext n c
      exact PartOrd.ext fun i ↦ rfl

/-- `PartOrd.nerveFunctor.{u}` is full (by Ulmer's lemma and density of
`SimplexCategory.toPartOrd.{u}`). -/
scoped instance instFullPartOrdNerveFunctor : (PartOrd.nerveFunctor.{u}).Full :=
  Functor.Full.of_iso partOrdNerveIsoRestrictedYoneda.{u}.symm

/-- `PartOrd.nerveFunctor.{u}` is faithful (by Ulmer's lemma and density of
`SimplexCategory.toPartOrd.{u}`). -/
scoped instance instFaithfulPartOrdNerveFunctor : (PartOrd.nerveFunctor.{u}).Faithful :=
  Functor.Faithful.of_iso partOrdNerveIsoRestrictedYoneda.{u}.symm

/-- The nerve of every poset `P : PartOrd.{u}` sends all colimits of size `{v, w}` (with
`[UnivLE.{w, u}]`) in `SimplexCategory` to limits in `Type u`. -/
theorem isContinuousOfSize_partOrdNerveFunctor_obj [UnivLE.{w, u}] (P : PartOrd.{u}) :
    Presheaf.IsContinuousOfSize.{v, w, u} SimplexCategory (PartOrd.nerveFunctor.{u}.obj P) := by
  have hiso : (Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{u}).obj P ≅
      PartOrd.nerveFunctor.{u}.obj P :=
    partOrdNerveIsoRestrictedYoneda.{u}.symm.app P
  refine (Presheaf.IsContinuousOfSize.{v, w, u} SimplexCategory).prop_of_iso hiso ?_
  rw [Presheaf.isContinuousOfSize_iff]
  intro J _ D c hc
  have hpres : IsColimit (SimplexCategory.toPartOrd.{u}.mapCocone c) :=
    isColimitOfPreserves SimplexCategory.toPartOrd.{u} hc
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  refine ⟨fun f₁ f₂ hf ↦ hpres.hom_ext fun j ↦ ?_, fun s ↦ ?_⟩
  · exact congrFun (congrArg Subtype.val hf) (op j)
  · let c' : Cocone (D ⋙ SimplexCategory.toPartOrd.{u}) :=
      { pt := P
        ι :=
          { app j := s.val (op j)
            naturality {j₁ j₂} α := by
              have h := s.property α.op
              exact h } }
    exact ⟨hpres.desc c', Subtype.ext (funext fun ⟨j⟩ ↦ hpres.fac c' j)⟩

/-- Explicit vertex action of face maps on chains in `PartOrd.nerveFunctor.{u}.obj P`: `d_i` drops
the `i`-th vertex via `i.succAbove`. -/
theorem partOrdNerveFunctor_δ_obj (P : PartOrd.{u}) {n : ℕ} (i : Fin (n + 2))
    (x : (PartOrd.nerveFunctor.{u}.obj P) _⦋n + 1⦌) (j : Fin (n + 1)) :
    ((PartOrd.nerveFunctor.{u}.obj P).δ i x).obj j = x.obj (i.succAbove j) :=
  CategoryTheory.nerve.δ_obj i x j

/-- Explicit vertex action of degeneracy maps on chains in `PartOrd.nerveFunctor.{u}.obj P`: `s_i`
duplicates the `i`-th vertex via `i.predAbove`. -/
theorem partOrdNerveFunctor_σ_obj (P : PartOrd.{u}) {n : ℕ} (i : Fin (n + 1))
    (x : (PartOrd.nerveFunctor.{u}.obj P) _⦋n⦌) (j : Fin (n + 2)) :
    ((PartOrd.nerveFunctor.{u}.obj P).σ i x).obj j = x.obj (i.predAbove j) :=
  CategoryTheory.nerve.σ_obj i x j

end PosetNerve

end Papers.arxiv_2404_12924
