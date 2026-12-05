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

public import Papers.arxiv_2404_12924.ContinuousSimplicialSets

import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Main Theorem: Posets as the Free Conservative Cocompletion of `Δ`

Formalizes the main theorem and concluding universal-property results of Calin Tataru's paper
*"Partial orders are the free conservative cocompletion of total orders"* (`arXiv:2404.12924`,
`Posets.tex` lines 65–67 and 627–643), together with intended-domain witnesses and compiling
errata counterexamples inside `namespace Papers.arxiv_2404_12924`:

1. **Cocontinuity of the pointwise Left Kan extension**: given any small-cocomplete category
   `E : Type u₃` (`[Category.{v₃} E] [HasColimitsOfSize.{0, 0} E]`) and any small-cocontinuous
   functor `F : SimplexCategory ⥤ E`, the pointwise left Kan extension
   `G := SimplexCategory.toPartOrd.{0}.leftKanExtension F : PartOrd.{0} ⥤ E` preserves all
   small colimits (`instPreservesColimitsOfSizePartOrdCocontinuousExtension`). This is proved by
   identifying `(Presheaf.restrictedYoneda F).obj e : SSet.{v₃}` with the nerve of its
   reconstructed poset `Rₑ : PartOrd.{v₃}` (`nervePosetIsoOfIsContinuous`) and establishing a
   natural bijection `(G.obj P ⟶ e) ≃ (PartOrd.uliftFunctor.{v₃, 0}.obj P ⟶ Rₑ)`.
2. **Free conservative cocompletion (`Pos` of `Δ`)**:
   - `isFreeConservativeCocompletionFor_simplexToPartOrd`: `SimplexCategory.toPartOrd.{0}` is a
     free conservative `{0, 0}`-cocompletion into any small-cocomplete category `E : Type u₃`
     (`Category.{v₃} E`).
   - `partOrdCocontinuousExtensionCompIso`, `partOrdCocontinuousExtensionObjIsoColimit`, and
     `partOrdCocontinuousExtensionUniq`: explicit extension isomorphism, Kelly's comma-category
     colimit formula `colimit (CostructuredArrow.proj SimplexCategory.toPartOrd.{0} P ⋙ F)`, and
     essential uniqueness via density of `SimplexCategory.toPartOrd`.
   - `isFreeConservativeCocompletionFor_nonemptyFinLinOrdToPartOrd`: transfer across
     `SimplexCategory.skeletalEquivalence` to the non-skeletal category `NonemptyFinLinOrd.{0}`.
   - `partOrdEquivalenceContinuousPresheaf_via_universal_property`: comparison equivalence with
     `Presheaf.ContinuousPresheaf SimplexCategory`.
3. **Intended-domain non-vacuity and compiled-source discrepancies**: concrete witnesses on
   `PartOrd.of (Bool × Bool)` and `PartOrd.of (Fin 3)`, plus compiling counterexamples and sharp
   repaired statements for the four compiled discrepancies in `Posets.tex`
   (`README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2404_12924.partOrdCocontinuousExtension`,
  `Papers.arxiv_2404_12924.partOrdCocontinuousExtensionCompIso`,
  `Papers.arxiv_2404_12924.instPreservesColimitsOfSizePartOrdCocontinuousExtension`,
  `Papers.arxiv_2404_12924.partOrdCocontinuousExtension_isCocontinuousExtension`,
  `Papers.arxiv_2404_12924.partOrdCocontinuousExtensionObjIsoColimit`,
  `Papers.arxiv_2404_12924.partOrdCocontinuousExtensionUniq`: explicit cocontinuous Left Kan
  extension and Kelly colimit formula.
- `Papers.arxiv_2404_12924.isFreeConservativeCocompletionFor_simplexToPartOrd`,
  `Papers.arxiv_2404_12924.isFreeConservativeCocompletionFor_nonemptyFinLinOrdToPartOrd`: main
  theorem that `Pos` is the free conservative cocompletion of `Δ` (both skeletal and non-skeletal).
- `Papers.arxiv_2404_12924.partOrdEquivalenceContinuousPresheaf_via_universal_property`:
  comparison equivalence between `PartOrd.{0}` and `Presheaf.ContinuousPresheaf SimplexCategory`.
- `Papers.arxiv_2404_12924.partOrdCocontinuousExtensionToPartOrdBoolProdIso`: intended-domain
  instantiation witness on `Bool × Bool`.
- `Papers.arxiv_2404_12924.errata_simplicial_identity_137_counterexample`,
  `Papers.arxiv_2404_12924.errata_simplicial_identity_139_counterexample`,
  `Papers.arxiv_2404_12924.errata_transitivity_diagram_474_counterexample`,
  `Papers.arxiv_2404_12924.errata_nerve_chains_432_counterexample`,
  `Papers.arxiv_2404_12924.errata_reflexivity_map_579_counterexample`: compiling counterexamples
  for `README.md#formalization-notes`.

## Source correspondence

Corresponds to `Posets.tex` (`arXiv:2404.12924`, lines 65–67
and 627–643, plus compiled errata at lines 137, 139, 432, 474, 481, 579):
- Theorem (Introduction) & Corollary (`\Pos` is the free conservative cocompletion of `\Delta`):
  `isFreeConservativeCocompletionFor_simplexToPartOrd`,
  `isFreeConservativeCocompletionFor_nonemptyFinLinOrdToPartOrd`.
- Universal property & Left Kan extension formula
  (`\widetilde{F}(P) \cong \colim(i \downarrow P \to \Delta \to \cat C)`):
  `partOrdCocontinuousExtension`, `partOrdCocontinuousExtensionCompIso`,
  `instPreservesColimitsOfSizePartOrdCocontinuousExtension`,
  `partOrdCocontinuousExtensionObjIsoColimit`, `partOrdCocontinuousExtensionUniq`.

## Formalization Notes

Four compiled discrepancies in `Posets.tex` (`arXiv:2404.12924`) are witnessed by compiling
counterexamples in Section `CompiledSourceErrata` and paired with sharp repaired statements in
`README.md#formalization-notes`:
1. Lines 137 and 139: transposed indices in `\sigma_j \delta_i = \delta_j \sigma_{i - 1}`
   (`i < j`) and `\sigma_j \delta_i = \delta_{j - 1} \sigma_i` (`i > j + 1`).
2. Line 432: writes `X_0^n` rather than `X_0^{n + 1}` for length-`n`
   chains `(x_0, \dots, x_n)`.
3. Lines 474 and 481: rightmost vertical edge in the `⦋2⦌`/`X_2`
   diagrams is printed as `\delta_1` (`d_1`) instead of `\delta_0` (`d_0`).
4. Line 579: writes `(x_0, \dots, x_{n+2}) \mapsto
   (x_1, \dots, x_i, x_i, \dots, x_{n+2})` on `X_{n+1} → X_{n+2}`, starting at `x_1` instead of
   `x_0` and shifting the endpoint index by `+1`.
-/

public section

namespace Papers.arxiv_2404_12924

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Simplicial Papers.arxiv_2404_12924

universe v₃ u₃

section LeftKanExtensionHelpers

private instance instHasPointwiseLeftKanExtensionToPartOrd {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E] (F : SimplexCategory ⥤ E) :
    SimplexCategory.toPartOrd.{0}.HasPointwiseLeftKanExtension F :=
  fun _ ↦ HasColimitsOfShape.has_colimit _

private lemma isContinuousOfSize_restrictedYoneda_obj {E : Type u₃} [Category.{v₃} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] (e : E) :
    Presheaf.IsContinuousOfSize.{0, 0, v₃} SimplexCategory
      ((Presheaf.restrictedYoneda F).obj e) := by
  rw [Presheaf.isContinuousOfSize_iff]
  intro J _ D c hc
  have hpres : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  refine ⟨fun f₁ f₂ hf ↦ hpres.hom_ext fun j ↦ ?_, fun s ↦ ?_⟩
  · exact congrFun (congrArg Subtype.val hf) (op j)
  · let c' : Cocone (D ⋙ F) :=
      { pt := e
        ι :=
          { app j := s.val (op j)
            naturality {j₁ j₂} α := by
              have h := s.property α.op
              simpa using h } }
    exact ⟨hpres.desc c', Subtype.ext (funext fun ⟨j⟩ ↦ hpres.fac c' j)⟩

private def toPartOrdUliftIso :
    SimplexCategory.toPartOrd.{0} ⋙ PartOrd.uliftFunctor.{v₃, 0} ≅
      SimplexCategory.toPartOrd.{v₃} :=
  Functor.isoWhiskerRight toLinOrdCompToPartOrdIso.{0}.symm PartOrd.uliftFunctor.{v₃, 0} ≪≫
    (NatIso.ofComponents
      (F := (simplexToLinOrd.{0} ⋙ linOrdToPartOrd.{0}) ⋙ PartOrd.uliftFunctor.{v₃, 0})
      (G := simplexToLinOrd.{v₃} ⋙ linOrdToPartOrd.{v₃})
      (fun n ↦ PartOrd.Iso.mk
        ⟨⟨fun x ↦ ULift.up x.down.down, fun x ↦ ULift.up (ULift.up x.down),
          fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun {_ _} ↦ Iff.rfl⟩)
      (fun _ ↦ by ext ⟨⟨_⟩⟩; rfl)) ≪≫
    toLinOrdCompToPartOrdIso.{v₃}

private noncomputable def homToReEquiv {E : Type u₃} [Category.{v₃} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] (e : E)
    (n : SimplexCategory) :
    (PartOrd.uliftFunctor.{v₃, 0}.obj (SimplexCategory.toPartOrd.{0}.obj n) ⟶
        posetOfContinuous ((Presheaf.restrictedYoneda F).obj e)
          (isContinuousOfSize_restrictedYoneda_obj F e)) ≃
      (F.obj n ⟶ e) :=
  let X_e := (Presheaf.restrictedYoneda F).obj e
  let hXe := isContinuousOfSize_restrictedYoneda_obj F e
  let R_e := posetOfContinuous X_e hXe
  let isoE : (Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{v₃}).obj R_e ≅ X_e :=
    (partOrdNerveIsoRestrictedYoneda.{v₃}.app R_e).symm ≪≫
      nervePosetIsoOfIsContinuous X_e hXe
  { toFun := fun φ ↦ (Iso.toEquiv (isoE.app (op n))) (toPartOrdUliftIso.inv.app n ≫ φ)
    invFun := fun u ↦ toPartOrdUliftIso.hom.app n ≫ (Iso.toEquiv (isoE.app (op n))).symm u
    left_inv := fun φ ↦ by
      dsimp only
      rw [Equiv.symm_apply_apply, ← Category.assoc, toPartOrdUliftIso.hom_inv_id_app]
      exact Category.id_comp φ
    right_inv := fun u ↦ by
      dsimp only
      rw [← Category.assoc, toPartOrdUliftIso.inv_hom_id_app]
      have hid : 𝟙 (SimplexCategory.toPartOrd.{v₃}.obj n) ≫
          (isoE.app (op n)).toEquiv.symm u = (isoE.app (op n)).toEquiv.symm u :=
        Category.id_comp _
      exact (congrArg (isoE.app (op n)).toEquiv hid).trans
        ((isoE.app (op n)).toEquiv.apply_symm_apply u) }

private lemma homToReEquiv_natural {E : Type u₃} [Category.{v₃} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] (e : E)
    {n m : SimplexCategory} (α : n ⟶ m)
    (φ : PartOrd.uliftFunctor.{v₃, 0}.obj (SimplexCategory.toPartOrd.{0}.obj m) ⟶
      posetOfContinuous ((Presheaf.restrictedYoneda F).obj e)
        (isContinuousOfSize_restrictedYoneda_obj F e)) :
    homToReEquiv F e n
        (PartOrd.uliftFunctor.{v₃, 0}.map (SimplexCategory.toPartOrd.{0}.map α) ≫ φ) =
      F.map α ≫ homToReEquiv F e m φ := by
  let X_e := (Presheaf.restrictedYoneda F).obj e
  let hXe := isContinuousOfSize_restrictedYoneda_obj F e
  let R_e := posetOfContinuous X_e hXe
  let isoE : (Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{v₃}).obj R_e ≅ X_e :=
    (partOrdNerveIsoRestrictedYoneda.{v₃}.app R_e).symm ≪≫
      nervePosetIsoOfIsContinuous X_e hXe
  dsimp only [homToReEquiv, Equiv.coe_fn_mk, Iso.toEquiv_fun]
  change (isoE.hom.app (op n)) ((toPartOrdUliftIso.inv.app n ≫
      (SimplexCategory.toPartOrd.{0} ⋙ PartOrd.uliftFunctor.{v₃, 0}).map α) ≫ φ) = _
  rw [← toPartOrdUliftIso.inv.naturality α]
  have hnat := congrArg (fun k : ((Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{v₃}).obj
      R_e).obj (op m) ⟶ X_e.obj (op n) ↦ k (toPartOrdUliftIso.inv.app m ≫ φ))
    (isoE.hom.naturality α.op)
  change (isoE.hom.app (op n)) ((SimplexCategory.toPartOrd.{v₃}.map α ≫
      toPartOrdUliftIso.inv.app m) ≫ φ) =
    F.map α ≫ (isoE.hom.app (op m)) (toPartOrdUliftIso.inv.app m ≫ φ)
  rw [Category.assoc]
  exact hnat

private def partOrdPtHom {Q : PartOrd.{0}} (x : Q) :
    SimplexCategory.toPartOrd.{0}.obj ⦋0⦌ ⟶ Q :=
  PartOrd.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩

private def partOrdEdgeHom {Q : PartOrd.{0}} {x y : Q} (hxy : x ≤ y) :
    SimplexCategory.toPartOrd.{0}.obj ⦋1⦌ ⟶ Q :=
  (toLinOrdCompToPartOrdIso.{0}.inv.app ⦋1⦌) ≫
    PartOrd.ofHom ⟨fun i ↦ if i.down = 0 then x else y, fun ⟨i⟩ ⟨j⟩ hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hxy
      · exact absurd (ULift.up_le.mp hij) (by decide)
      · exact le_rfl⟩

private def partOrdZeroPt :
    PartOrd.uliftFunctor.{v₃, 0}.obj (SimplexCategory.toPartOrd.{0}.obj ⦋0⦌) :=
  ULift.up ((toLinOrdCompToPartOrdIso.{0}.hom.app ⦋0⦌) (ULift.up 0))

private noncomputable def leftKanToRe {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] (e : E)
    {Q : PartOrd.{0}} (f : (SimplexCategory.toPartOrd.{0}.leftKanExtension F).obj Q ⟶ e) :
    PartOrd.uliftFunctor.{v₃, 0}.obj Q ⟶
      posetOfContinuous ((Presheaf.restrictedYoneda F).obj e)
        (isContinuousOfSize_restrictedYoneda_obj F e) :=
  let I := SimplexCategory.toPartOrd.{0}
  let G := I.leftKanExtension F
  let R_e : PartOrd.{v₃} := posetOfContinuous ((Presheaf.restrictedYoneda F).obj e)
    (isContinuousOfSize_restrictedYoneda_obj F e)
  @PartOrd.ofHom (PartOrd.uliftFunctor.{v₃, 0}.obj Q) R_e _ _
    (@OrderHom.mk (PartOrd.uliftFunctor.{v₃, 0}.obj Q) R_e _ _
      (fun ⟨x⟩ ↦
        ((homToReEquiv F e ⦋0⦌).symm
          ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom x) ≫ f))
            partOrdZeroPt.{v₃})
      (fun a b hab ↦ by
        rcases a with ⟨x⟩
        rcases b with ⟨y⟩
        have hxy : x ≤ y := hab
        let φ0 : I.obj ⦋0⦌ ⟶ I.obj ⦋1⦌ := I.map (SimplexCategory.δ (1 : Fin 2))
        let φ1 : I.obj ⦋0⦌ ⟶ I.obj ⦋1⦌ := I.map (SimplexCategory.δ (0 : Fin 2))
        have hw0 : φ0 ≫ partOrdEdgeHom hxy = partOrdPtHom x := by
          ext z
          change (if ((φ0 ≫ toLinOrdCompToPartOrdIso.{0}.inv.app ⦋1⦌)
              z).down = 0 then x else y) = x
          have hnat := ConcreteCategory.congr_hom
            (toLinOrdCompToPartOrdIso.{0}.inv.naturality (SimplexCategory.δ (1 : Fin 2))) z
          change ((φ0 ≫ toLinOrdCompToPartOrdIso.{0}.inv.app ⦋1⦌) z) = _ at hnat
          rw [hnat]
          change (if ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((toLinOrdCompToPartOrdIso.{0}.inv.app ⦋0⦌) z).down) = 0
              then x else y) = x
          rw [Fin.eq_zero ((toLinOrdCompToPartOrdIso.{0}.inv.app ⦋0⦌) z).down]
          rfl
        have hw1 : φ1 ≫ partOrdEdgeHom hxy = partOrdPtHom y := by
          ext z
          change (if ((φ1 ≫ toLinOrdCompToPartOrdIso.{0}.inv.app ⦋1⦌)
              z).down = 0 then x else y) = y
          have hnat := ConcreteCategory.congr_hom
            (toLinOrdCompToPartOrdIso.{0}.inv.naturality (SimplexCategory.δ (0 : Fin 2))) z
          change ((φ1 ≫ toLinOrdCompToPartOrdIso.{0}.inv.app ⦋1⦌) z) = _ at hnat
          rw [hnat]
          change (if ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((toLinOrdCompToPartOrdIso.{0}.inv.app ⦋0⦌) z).down) = 0
              then x else y) = y
          rw [Fin.eq_zero ((toLinOrdCompToPartOrdIso.{0}.inv.app ⦋0⦌) z).down]
          rfl
        let uE : F.obj ⦋1⦌ ⟶ e :=
          (I.leftKanExtensionUnit F).app ⦋1⦌ ≫ G.map (partOrdEdgeHom hxy) ≫ f
        let u0 : F.obj ⦋0⦌ ⟶ e :=
          (I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom x) ≫ f
        let u1 : F.obj ⦋0⦌ ⟶ e :=
          (I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom y) ≫ f
        have hu0 : F.map (SimplexCategory.δ (1 : Fin 2)) ≫ uE = u0 := by
          dsimp [uE, u0]
          rw [← Category.assoc, (I.leftKanExtensionUnit F).naturality]
          change ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map φ0) ≫
            G.map (partOrdEdgeHom hxy) ≫ f = _
          rw [Category.assoc, ← G.map_comp_assoc, hw0]
        have hu1 : F.map (SimplexCategory.δ (0 : Fin 2)) ≫ uE = u1 := by
          dsimp [uE, u1]
          rw [← Category.assoc, (I.leftKanExtensionUnit F).naturality]
          change ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map φ1) ≫
            G.map (partOrdEdgeHom hxy) ≫ f = _
          rw [Category.assoc, ← G.map_comp_assoc, hw1]
        have hφ0 : PartOrd.uliftFunctor.{v₃, 0}.map φ0 ≫ (homToReEquiv F e ⦋1⦌).symm uE =
            (homToReEquiv F e ⦋0⦌).symm u0 := by
          apply (homToReEquiv F e ⦋0⦌).injective
          rw [homToReEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hu0]
        have hφ1 : PartOrd.uliftFunctor.{v₃, 0}.map φ1 ≫ (homToReEquiv F e ⦋1⦌).symm uE =
            (homToReEquiv F e ⦋0⦌).symm u1 := by
          apply (homToReEquiv F e ⦋0⦌).injective
          rw [homToReEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hu1]
        have hle : PartOrd.uliftFunctor.{v₃, 0}.map φ0 partOrdZeroPt.{v₃} ≤
            PartOrd.uliftFunctor.{v₃, 0}.map φ1 partOrdZeroPt.{v₃} := by
          change φ0 (partOrdZeroPt.{v₃}.down) ≤ φ1 (partOrdZeroPt.{v₃}.down)
          have h0 := ConcreteCategory.congr_hom
            (toLinOrdCompToPartOrdIso.{0}.hom.naturality (SimplexCategory.δ (1 : Fin 2)))
            (ULift.up 0)
          have h1 := ConcreteCategory.congr_hom
            (toLinOrdCompToPartOrdIso.{0}.hom.naturality (SimplexCategory.δ (0 : Fin 2)))
            (ULift.up 0)
          change (I.map (SimplexCategory.δ (1 : Fin 2))) (partOrdZeroPt.{v₃}.down) =
            (toLinOrdCompToPartOrdIso.{0}.hom.app ⦋1⦌) (ULift.up 0) at h0
          change (I.map (SimplexCategory.δ (0 : Fin 2))) (partOrdZeroPt.{v₃}.down) =
            (toLinOrdCompToPartOrdIso.{0}.hom.app ⦋1⦌) (ULift.up 1) at h1
          dsimp [φ0, φ1]
          rw [h0, h1]
          exact (toLinOrdCompToPartOrdIso.{0}.hom.app ⦋1⦌).hom.monotone
            ((ULift.up_le.{0, 0}).mpr (by decide : (0 : Fin 2) ≤ 1))
        have hmono := ((homToReEquiv F e ⦋1⦌).symm uE).hom.monotone hle
        rw [← ConcreteCategory.comp_apply, hφ0, ← ConcreteCategory.comp_apply, hφ1] at hmono
        exact hmono))

private noncomputable def leftKanInvCocone {E : Type u₃} [Category.{v₃} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] (e : E)
    (P : PartOrd.{0})
    (g : PartOrd.uliftFunctor.{v₃, 0}.obj P ⟶
      posetOfContinuous ((Presheaf.restrictedYoneda F).obj e)
        (isContinuousOfSize_restrictedYoneda_obj F e)) :
    Cocone (CostructuredArrow.proj SimplexCategory.toPartOrd.{0} P ⋙ F) where
  pt := e
  ι :=
    { app := fun j ↦
        homToReEquiv F e j.left (PartOrd.uliftFunctor.{v₃, 0}.map j.hom ≫ g)
      naturality := fun {j₁ j₂} α ↦ by
        dsimp only [Functor.const_obj_map, Functor.comp_map, CostructuredArrow.proj_map]
        rw [← homToReEquiv_natural F e α.left, ← Category.assoc, ← Functor.map_comp,
          CostructuredArrow.w α]
        exact (Category.comp_id _).symm }

private noncomputable def leftKanHomEquiv {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F]
    (e : E) (P : PartOrd.{0}) :
    ((SimplexCategory.toPartOrd.{0}.leftKanExtension F).obj P ⟶ e) ≃
      (PartOrd.uliftFunctor.{v₃, 0}.obj P ⟶
        posetOfContinuous ((Presheaf.restrictedYoneda F).obj e)
          (isContinuousOfSize_restrictedYoneda_obj F e)) :=
  let I := SimplexCategory.toPartOrd.{0}
  let G := I.leftKanExtension F
  { toFun := leftKanToRe F e
    invFun := fun g ↦
      (I.leftKanExtensionObjIsoColimit F P).hom ≫
        colimit.desc (CostructuredArrow.proj I P ⋙ F) (leftKanInvCocone F e P g)
    left_inv := fun f ↦ by
      dsimp only
      have hcol : colimit.desc (CostructuredArrow.proj I P ⋙ F)
            (leftKanInvCocone F e P (leftKanToRe F e f)) =
          (I.leftKanExtensionObjIsoColimit F P).inv ≫ f := by
        refine colimit.hom_ext fun j ↦ ?_
        have hdesc : colimit.ι (CostructuredArrow.proj I P ⋙ F) j ≫
              colimit.desc (CostructuredArrow.proj I P ⋙ F)
                (leftKanInvCocone F e P (leftKanToRe F e f)) =
            (leftKanInvCocone F e P (leftKanToRe F e f)).ι.app j :=
          colimit.ι_desc _ _
        rw [hdesc]
        dsimp only [leftKanInvCocone]
        rw [Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc]
        apply (homToReEquiv F e j.left).symm.injective
        rw [Equiv.symm_apply_apply]
        ext x
        rcases x with ⟨i⟩
        let x₀ : Fin (j.left.len + 1) :=
          ((toLinOrdCompToPartOrdIso.{0}.inv.app j.left) i).down
        let αhom : ⦋0⦌ ⟶ j.left := SimplexCategory.const ⦋0⦌ j.left x₀
        have hmap : I.map αhom partOrdZeroPt.{v₃}.down = i := by
          have hnat := ConcreteCategory.congr_hom
            (toLinOrdCompToPartOrdIso.{0}.hom.naturality αhom) (ULift.up 0)
          change (toLinOrdCompToPartOrdIso.{0}.hom.app j.left) (ULift.up x₀) =
            I.map αhom partOrdZeroPt.{v₃}.down at hnat
          have hinv := ConcreteCategory.congr_hom
            (NatTrans.congr_app toLinOrdCompToPartOrdIso.{0}.inv_hom_id j.left) i
          dsimp only [NatTrans.comp_app, NatTrans.id_app, Iso.inv_hom_id_app] at hinv
          rw [← hnat]
          exact hinv
        have hcomm : I.map αhom ≫ j.hom = partOrdPtHom (j.hom i) := by
          ext z
          have hz : z = partOrdZeroPt.{v₃}.down := by
            have hz0 : (toLinOrdCompToPartOrdIso.{0}.inv.app ⦋0⦌) z =
                (toLinOrdCompToPartOrdIso.{0}.inv.app ⦋0⦌) partOrdZeroPt.{v₃}.down :=
              ULift.ext (Fin.eq_zero _)
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app toLinOrdCompToPartOrdIso.{0}.inv_hom_id ⦋0⦌) z
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app toLinOrdCompToPartOrdIso.{0}.inv_hom_id ⦋0⦌)
              partOrdZeroPt.{v₃}.down
            dsimp only [NatTrans.comp_app, NatTrans.id_app, Iso.inv_hom_id_app] at h1 h2
            exact h1.symm.trans ((congrArg
              (toLinOrdCompToPartOrdIso.{0}.hom.app ⦋0⦌) hz0).trans h2)
          subst hz
          change j.hom (I.map αhom partOrdZeroPt.{v₃}.down) = j.hom i
          rw [hmap]
        have hu : F.map αhom ≫ ((I.leftKanExtensionUnit F).app j.left ≫ G.map j.hom ≫ f) =
            (I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom (j.hom i)) ≫ f := by
          rw [← Category.assoc, (I.leftKanExtensionUnit F).naturality]
          change ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (I.map αhom)) ≫
            G.map j.hom ≫ f = _
          rw [Category.assoc, ← G.map_comp_assoc, hcomm]
        have hφ : PartOrd.uliftFunctor.{v₃, 0}.map (I.map αhom) ≫
              (homToReEquiv F e j.left).symm
                ((I.leftKanExtensionUnit F).app j.left ≫ G.map j.hom ≫ f) =
            (homToReEquiv F e ⦋0⦌).symm ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫
              G.map (partOrdPtHom (j.hom i)) ≫ f) := by
          apply (homToReEquiv F e ⦋0⦌).injective
          rw [homToReEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hu]
        have heval := ConcreteCategory.congr_hom hφ partOrdZeroPt.{v₃}
        change ((homToReEquiv F e ⦋0⦌).symm ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫
            G.map (partOrdPtHom (j.hom i)) ≫ f)) partOrdZeroPt.{v₃} =
          ((homToReEquiv F e j.left).symm
            ((I.leftKanExtensionUnit F).app j.left ≫ G.map j.hom ≫ f)) (ULift.up i)
        exact heval.symm.trans (congrArg ((homToReEquiv F e j.left).symm
          ((I.leftKanExtensionUnit F).app j.left ≫ G.map j.hom ≫ f)) (ULift.ext hmap))
      rw [hcol, Iso.hom_inv_id_assoc]
    right_inv := fun g ↦ by
      ext x
      rcases x with ⟨x⟩
      change ((homToReEquiv F e ⦋0⦌).symm
          ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom x) ≫
            (I.leftKanExtensionObjIsoColimit F P).hom ≫
              colimit.desc (CostructuredArrow.proj I P ⋙ F) (leftKanInvCocone F e P g)))
          partOrdZeroPt.{v₃} =
        g (ULift.up x)
      have hι : (I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom x) ≫
            (I.leftKanExtensionObjIsoColimit F P).hom =
          colimit.ι (CostructuredArrow.proj I P ⋙ F)
            (CostructuredArrow.mk (partOrdPtHom x)) :=
        Functor.ι_leftKanExtensionObjIsoColimit_hom I F P (CostructuredArrow.mk (partOrdPtHom x))
      have hdesc : colimit.ι (CostructuredArrow.proj I P ⋙ F)
            (CostructuredArrow.mk (partOrdPtHom x)) ≫
          colimit.desc (CostructuredArrow.proj I P ⋙ F) (leftKanInvCocone F e P g) =
          (leftKanInvCocone F e P g).ι.app (CostructuredArrow.mk (partOrdPtHom x)) :=
        colimit.ι_desc _ _
      have hcomp : (I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom x) ≫
            (I.leftKanExtensionObjIsoColimit F P).hom ≫
              colimit.desc (CostructuredArrow.proj I P ⋙ F) (leftKanInvCocone F e P g) =
          (leftKanInvCocone F e P g).ι.app (CostructuredArrow.mk (partOrdPtHom x)) := by
        calc
          _ = ((I.leftKanExtensionUnit F).app ⦋0⦌ ≫ G.map (partOrdPtHom x) ≫
                (I.leftKanExtensionObjIsoColimit F P).hom) ≫
                  colimit.desc (CostructuredArrow.proj I P ⋙ F) (leftKanInvCocone F e P g) := by
                simp only [Category.assoc]
          _ = _ := by rw [hι, hdesc]
      refine (congrArg (fun k ↦ ((homToReEquiv F e ⦋0⦌).symm k) partOrdZeroPt.{v₃})
        hcomp).trans ?_
      dsimp only [leftKanInvCocone]
      change ((homToReEquiv F e ⦋0⦌).symm ((homToReEquiv F e ⦋0⦌)
          (PartOrd.uliftFunctor.{v₃, 0}.map (partOrdPtHom x) ≫ g))) partOrdZeroPt.{v₃} =
        g (ULift.up x)
      rw [Equiv.symm_apply_apply]
      rfl }

private lemma leftKanHomEquiv_naturality {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] (e : E)
    {P Q : PartOrd.{0}} (φ : P ⟶ Q)
    (f : (SimplexCategory.toPartOrd.{0}.leftKanExtension F).obj Q ⟶ e) :
    leftKanHomEquiv F e P ((SimplexCategory.toPartOrd.{0}.leftKanExtension F).map φ ≫ f) =
      PartOrd.uliftFunctor.{v₃, 0}.map φ ≫ leftKanHomEquiv F e Q f := by
  ext x
  rcases x with ⟨x⟩
  have hpt : partOrdPtHom x ≫ φ = partOrdPtHom (φ x) := rfl
  change ((homToReEquiv F e ⦋0⦌).symm ((SimplexCategory.toPartOrd.{0}.leftKanExtensionUnit F).app
      ⦋0⦌ ≫ (SimplexCategory.toPartOrd.{0}.leftKanExtension F).map (partOrdPtHom x) ≫
      (SimplexCategory.toPartOrd.{0}.leftKanExtension F).map φ ≫ f)) partOrdZeroPt.{v₃} =
    ((homToReEquiv F e ⦋0⦌).symm ((SimplexCategory.toPartOrd.{0}.leftKanExtensionUnit F).app
      ⦋0⦌ ≫ (SimplexCategory.toPartOrd.{0}.leftKanExtension F).map (partOrdPtHom (φ x)) ≫ f))
      partOrdZeroPt.{v₃}
  rw [← (SimplexCategory.toPartOrd.{0}.leftKanExtension F).map_comp_assoc, hpt]

end LeftKanExtensionHelpers

section MainTheorem

/-- Canonical cocontinuous extension `PartOrd.{0} ⥤ E` of a small-cocontinuous functor
`F : SimplexCategory ⥤ E` into any small-cocomplete category `E`, constructed as the pointwise
left Kan extension along `SimplexCategory.toPartOrd.{0}` (`Posets.tex` lines 632–643). -/
noncomputable def partOrdCocontinuousExtension {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E] (F : SimplexCategory ⥤ E) : PartOrd.{0} ⥤ E :=
  SimplexCategory.toPartOrd.{0}.leftKanExtension F

private noncomputable def leftKanUliftCocone {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E]
    (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F]
    {J : Type 0} [Category.{0} J] {D : J ⥤ PartOrd.{0}}
    (s : Cocone (D ⋙ partOrdCocontinuousExtension F)) :
    Cocone (D ⋙ PartOrd.uliftFunctor.{v₃, 0}) where
  pt := posetOfContinuous ((Presheaf.restrictedYoneda F).obj s.pt)
    (isContinuousOfSize_restrictedYoneda_obj F s.pt)
  ι :=
    { app j := leftKanHomEquiv F s.pt (D.obj j) (s.ι.app j)
      naturality {j₁ j₂} α := by
        dsimp
        have hnat := leftKanHomEquiv_naturality F s.pt (D.map α) (s.ι.app j₂)
        rw [Category.comp_id, ← hnat]
        exact congrArg (leftKanHomEquiv F s.pt (D.obj j₁)) (s.w α) }

/-- Compatibility isomorphism
`SimplexCategory.toPartOrd.{0} ⋙ partOrdCocontinuousExtension F ≅ F` (from full faithfulness of
`SimplexCategory.toPartOrd.{0}`). -/
noncomputable def partOrdCocontinuousExtensionCompIso {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E] (F : SimplexCategory ⥤ E) :
    SimplexCategory.toPartOrd.{0} ⋙ partOrdCocontinuousExtension F ≅ F :=
  have : IsIso (SimplexCategory.toPartOrd.{0}.leftKanExtensionUnit F) :=
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      SimplexCategory.toPartOrd.{0} F).isIso_hom
  (asIso (SimplexCategory.toPartOrd.{0}.leftKanExtensionUnit F)).symm

/-- Kelly's pointwise Left Kan extension colimit formula (`Posets.tex` line 641):
`(partOrdCocontinuousExtension F).obj P ≅
  colimit (CostructuredArrow.proj SimplexCategory.toPartOrd.{0} P ⋙ F)` for every poset
`P : PartOrd.{0}`. -/
noncomputable def partOrdCocontinuousExtensionObjIsoColimit {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E] (F : SimplexCategory ⥤ E) (P : PartOrd.{0}) :
    (partOrdCocontinuousExtension F).obj P ≅
      colimit (CostructuredArrow.proj SimplexCategory.toPartOrd.{0} P ⋙ F) :=
  SimplexCategory.toPartOrd.{0}.leftKanExtensionObjIsoColimit F P

/-- Whenever `F : SimplexCategory ⥤ E` preserves small colimits into a small-cocomplete category
`E`, `partOrdCocontinuousExtension F` preserves small colimits. -/
scoped instance instPreservesColimitsOfSizePartOrdCocontinuousExtension {E : Type u₃}
    [Category.{v₃} E] [HasColimitsOfSize.{0, 0} E] (F : SimplexCategory ⥤ E)
    [PreservesColimitsOfSize.{0, 0} F] :
    PreservesColimitsOfSize.{0, 0} (partOrdCocontinuousExtension F) where
  preservesColimitsOfShape :=
    { preservesColimit :=
        { preserves := fun {c} hc ↦
            ⟨{ desc := fun s ↦
                (leftKanHomEquiv F s.pt c.pt).symm
                  ((isColimitOfPreserves PartOrd.uliftFunctor.{v₃, 0} hc).desc
                    (leftKanUliftCocone F s))
               fac := fun s j ↦ by
                let hc' : IsColimit (PartOrd.uliftFunctor.{v₃, 0}.mapCocone c) :=
                  isColimitOfPreserves PartOrd.uliftFunctor.{v₃, 0} hc
                apply (leftKanHomEquiv F s.pt _).injective
                let f₀ : (SimplexCategory.toPartOrd.{0}.leftKanExtension F).obj c.pt ⟶ s.pt :=
                  (leftKanHomEquiv F s.pt c.pt).symm (hc'.desc (leftKanUliftCocone F s))
                have hnat := leftKanHomEquiv_naturality F s.pt (c.ι.app j) f₀
                dsimp only [Functor.const_obj_obj] at hnat
                dsimp only [Functor.mapCocone_ι_app, partOrdCocontinuousExtension]
                change leftKanHomEquiv F s.pt _
                    ((SimplexCategory.toPartOrd.{0}.leftKanExtension F).map (c.ι.app j) ≫ f₀) =
                  leftKanHomEquiv F s.pt _ (s.ι.app j)
                rw [hnat]
                have happ : leftKanHomEquiv F s.pt c.pt f₀ =
                    hc'.desc (leftKanUliftCocone F s) :=
                  Equiv.apply_symm_apply (leftKanHomEquiv F s.pt c.pt) _
                rw [happ]
                exact hc'.fac (leftKanUliftCocone F s) j
               uniq := fun s m hm ↦ by
                let hc' : IsColimit (PartOrd.uliftFunctor.{v₃, 0}.mapCocone c) :=
                  isColimitOfPreserves PartOrd.uliftFunctor.{v₃, 0} hc
                dsimp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app,
                  partOrdCocontinuousExtension] at m hm ⊢
                apply (leftKanHomEquiv F s.pt c.pt).injective
                have happ : leftKanHomEquiv F s.pt c.pt
                    ((leftKanHomEquiv F s.pt c.pt).symm (hc'.desc (leftKanUliftCocone F s))) =
                    hc'.desc (leftKanUliftCocone F s) :=
                  Equiv.apply_symm_apply (leftKanHomEquiv F s.pt c.pt) _
                rw [happ]
                refine hc'.hom_ext fun j ↦ ?_
                have hfac : (PartOrd.uliftFunctor.{v₃, 0}.mapCocone c).ι.app j ≫
                      hc'.desc (leftKanUliftCocone F s) =
                    (leftKanUliftCocone F s).ι.app j :=
                  hc'.fac (leftKanUliftCocone F s) j
                have hnat := leftKanHomEquiv_naturality F s.pt (c.ι.app j) m
                dsimp only [Functor.const_obj_obj] at hnat
                have hlhs : (PartOrd.uliftFunctor.{v₃, 0}.mapCocone c).ι.app j ≫
                      leftKanHomEquiv F s.pt c.pt m =
                    (leftKanUliftCocone F s).ι.app j := by
                  change PartOrd.uliftFunctor.{v₃, 0}.map (c.ι.app j) ≫
                      leftKanHomEquiv F s.pt c.pt m = _
                  exact hnat.symm.trans (congrArg (leftKanHomEquiv F s.pt _) (hm j))
                exact hlhs.trans hfac.symm }⟩ } }

/-- `partOrdCocontinuousExtension F` is a small-cocontinuous extension of `F` along
`SimplexCategory.toPartOrd.{0}`. -/
theorem partOrdCocontinuousExtension_isCocontinuousExtension {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{0, 0} E] (F : SimplexCategory ⥤ E) [PreservesColimitsOfSize.{0, 0} F] :
    Functor.IsCocontinuousExtension.{0, 0} SimplexCategory.toPartOrd.{0} F
      (partOrdCocontinuousExtension F) :=
  (Functor.isCocontinuousExtension_iff _ _ _).mpr
    ⟨inferInstance, ⟨partOrdCocontinuousExtensionCompIso F⟩⟩

/-- Essential uniqueness of small-cocontinuous extensions along `SimplexCategory.toPartOrd.{0}`,
via density of `SimplexCategory.toPartOrd.{0}` (`prop:delta-dense`). -/
noncomputable def partOrdCocontinuousExtensionUniq {E : Type u₃} [Category.{v₃} E]
    {F : SimplexCategory ⥤ E} {G₁ G₂ : PartOrd.{0} ⥤ E}
    (h₁ : Functor.IsCocontinuousExtension.{0, 0} SimplexCategory.toPartOrd.{0} F G₁)
    (h₂ : Functor.IsCocontinuousExtension.{0, 0} SimplexCategory.toPartOrd.{0} F G₂) :
    G₁ ≅ G₂ :=
  let p₁ := (Functor.isCocontinuousExtension_iff _ _ _).mp h₁
  let p₂ := (Functor.isCocontinuousExtension_iff _ _ _).mp h₂
  let _ := p₁.1
  let _ := p₂.1
  Functor.IsDense.natIsoOfCompIsoOfPreservesColimit SimplexCategory.toPartOrd.{0}
    (p₁.2.some ≪≫ p₂.2.some.symm)

/-- **Main Theorem (`Pos` is the free conservative cocompletion of `Δ`)**: for every target
universe pair `(v₃, u₃)`, `SimplexCategory.toPartOrd.{0} : SimplexCategory ⥤ PartOrd.{0}`
exhibits `PartOrd.{0}` as the free conservative `{0, 0}`-cocompletion of `SimplexCategory`. -/
theorem isFreeConservativeCocompletionFor_simplexToPartOrd :
    IsFreeConservativeCocompletionFor.{0, 0, v₃, u₃} SimplexCategory.toPartOrd.{0} := by
  rw [Limits.isFreeConservativeCocompletionFor_iff]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun E _ _ F _ ↦ ?_⟩
  refine ⟨⟨partOrdCocontinuousExtension F,
    partOrdCocontinuousExtension_isCocontinuousExtension F⟩, fun G₁ G₂ h₁ h₂ ↦ ?_⟩
  exact ⟨partOrdCocontinuousExtensionUniq h₁ h₂⟩

/-- **Main Theorem (non-skeletal `Δ`)**: `nonemptyFinLinOrdToPartOrd.{0}` exhibits `PartOrd.{0}`
as the free conservative `{0, 0}`-cocompletion of `NonemptyFinLinOrd.{0}`. -/
theorem isFreeConservativeCocompletionFor_nonemptyFinLinOrdToPartOrd :
    IsFreeConservativeCocompletionFor.{0, 0, v₃, u₃} nonemptyFinLinOrdToPartOrd.{0} := by
  rw [Limits.isFreeConservativeCocompletionFor_iff]
  let _ : PreservesColimitsOfSize.{0, 0} nonemptyFinLinOrdToPartOrd.{0} :=
    ⟨fun {_ _} ↦ inferInstance⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun E _ _ F _ ↦ ?_⟩
  let e := SimplexCategory.skeletalEquivalence
  let hiso := skeletalFunctorCompToPartOrdIso
  have hFpres : PreservesColimitsOfSize.{0, 0} (e.functor ⋙ F) := inferInstance
  obtain ⟨_, _, _, _, huniv⟩ := (Limits.isFreeConservativeCocompletionFor_iff _).mp
    isFreeConservativeCocompletionFor_simplexToPartOrd.{v₃, u₃}
  obtain ⟨⟨G, hG⟩, _⟩ := huniv E (e.functor ⋙ F)
  obtain ⟨hGpres, ⟨hGiso⟩⟩ := (Functor.isCocontinuousExtension_iff _ _ _).mp hG
  have hIG : nonemptyFinLinOrdToPartOrd.{0} ⋙ G ≅ F :=
    Functor.isoWhiskerRight (Functor.leftUnitor _).symm _ ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight e.counitIso.symm _) _ ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft e.inverse (Functor.isoWhiskerRight hiso G ≪≫ hGiso) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso F ≪≫
      Functor.leftUnitor F
  refine ⟨⟨G, (Functor.isCocontinuousExtension_iff _ _ _).mpr ⟨hGpres, ⟨hIG⟩⟩⟩,
    fun G₁ G₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨h₁pres, ⟨e₁⟩⟩ := (Functor.isCocontinuousExtension_iff _ _ _).mp h₁
  obtain ⟨h₂pres, ⟨e₂⟩⟩ := (Functor.isCocontinuousExtension_iff _ _ _).mp h₂
  have e₁' : SimplexCategory.toPartOrd.{0} ⋙ G₁ ≅ e.functor ⋙ F :=
    Functor.isoWhiskerRight hiso.symm G₁ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor e₁
  have e₂' : SimplexCategory.toPartOrd.{0} ⋙ G₂ ≅ e.functor ⋙ F :=
    Functor.isoWhiskerRight hiso.symm G₂ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor e₂
  exact ⟨partOrdCocontinuousExtensionUniq
    ((Functor.isCocontinuousExtension_iff _ _ _).mpr ⟨h₁pres, ⟨e₁'⟩⟩)
    ((Functor.isCocontinuousExtension_iff _ _ _).mpr ⟨h₂pres, ⟨e₂'⟩⟩)⟩

/-- Universal-property comparison equivalence between `PartOrd.{0}` and
`Presheaf.ContinuousPresheaf SimplexCategory` (deduced from the main theorem and Kelly's
characterization of free conservative cocompletions). -/
theorem partOrdEquivalenceContinuousPresheaf_via_universal_property :
    ∃ e : PartOrd.{0} ≌ Presheaf.ContinuousPresheaf SimplexCategory,
      Nonempty (SimplexCategory.toPartOrd.{0} ⋙ e.functor ≅
        Presheaf.continuousYoneda SimplexCategory) := by
  have hCont :=
    simplexColimitCoconeFamily.isFreeConservativeCocompletionFor_of_eq_isContinuous
      simplexColimitCoconeFamily_isContinuous_eq
  exact Equivalence.ofFreeConservativeCocompletion
    SimplexCategory.toPartOrd.{0} (Presheaf.continuousYoneda SimplexCategory)
    isFreeConservativeCocompletionFor_simplexToPartOrd.{0, 1}
    isFreeConservativeCocompletionFor_simplexToPartOrd.{0, 1}
    hCont hCont

end MainTheorem

section IntendedDomainWitnesses

/-- Intended-domain non-vacuity witness: extending `SimplexCategory.toPartOrd.{0}` along itself
recovers `PartOrd.of (Bool × Bool)` up to canonical isomorphism (a genuinely nonlinear poset with
incomparable elements `(true, false)` and `(false, true)`). -/
noncomputable def partOrdCocontinuousExtensionToPartOrdBoolProdIso :
    (partOrdCocontinuousExtension SimplexCategory.toPartOrd.{0}).obj (PartOrd.of (Bool × Bool)) ≅
      PartOrd.of (Bool × Bool) :=
  (partOrdCocontinuousExtensionUniq
    (partOrdCocontinuousExtension_isCocontinuousExtension SimplexCategory.toPartOrd.{0})
    ((Functor.isCocontinuousExtension_iff _ _ _).mpr
      ⟨inferInstance, ⟨Functor.rightUnitor SimplexCategory.toPartOrd.{0}⟩⟩)).app
    (PartOrd.of (Bool × Bool))

/-- Witness that the comma category `CostructuredArrow SimplexCategory.toPartOrd.{0}
(PartOrd.of (Bool × Bool))` is inhabited by nontrivial chains. -/
theorem nonempty_costructuredArrow_boolProd :
    Nonempty (CostructuredArrow SimplexCategory.toPartOrd.{0} (PartOrd.of (Bool × Bool))) :=
  ⟨CostructuredArrow.mk (Y := ⦋0⦌) (PartOrd.ofHom
    ⟨fun (_ : SimplexCategory.toPartOrd.{0}.obj ⦋0⦌) ↦ (false, false), fun _ _ _ ↦ le_rfl⟩)⟩

end IntendedDomainWitnesses

section CompiledSourceErrata

/-- **Erratum 1 (`Posets.tex` line 137)**: refutes `\sigma_j \delta_i = \delta_j \sigma_{i - 1}`
for `i < j` in `SimplexCategory` at `n = 3`, `i = 1`, `j = 2` (`δ 1 ≫ σ 2 ≠ σ 0 ≫ δ 2`),
paired with the sharp simplicial identity `SimplexCategory.δ_comp_σ_of_le`
(`δ i.castSucc ≫ σ j.succ = σ j ≫ δ i` for `i ≤ j.castSucc`). -/
theorem errata_simplicial_identity_137_counterexample :
    ∃ (f : ⦋3⦌ ⟶ ⦋3⦌),
      f = SimplexCategory.δ (1 : Fin 5) ≫ SimplexCategory.σ (2 : Fin 4) ∧
        f ≠ SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) :=
  ⟨SimplexCategory.δ (1 : Fin 5) ≫ SimplexCategory.σ (2 : Fin 4), rfl, by decide⟩

/-- **Erratum 1b (`Posets.tex` line 139)**: refutes `\sigma_j \delta_i = \delta_{j - 1} \sigma_i`
for `i > j + 1` in `SimplexCategory` at `n = 4`, `j = 1`, `i = 3` (`δ 3 ≫ σ 1 ≠ σ 3 ≫ δ 0`),
paired with the sharp simplicial identity `SimplexCategory.δ_comp_σ_of_gt`
(`δ i.succ ≫ σ j.castSucc = σ j ≫ δ i` for `j.castSucc < i`). -/
theorem errata_simplicial_identity_139_counterexample :
    ∃ (f : ⦋4⦌ ⟶ ⦋4⦌),
      f = SimplexCategory.δ (3 : Fin 6) ≫ SimplexCategory.σ (1 : Fin 5) ∧
        f ≠ SimplexCategory.σ (3 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) :=
  ⟨SimplexCategory.δ (3 : Fin 6) ≫ SimplexCategory.σ (1 : Fin 5), rfl, by decide⟩

/-- **Erratum 3 (`Posets.tex` lines 474 and 481)**: in the `⦋2⦌` diagram for `lma:transitivity`,
the rightmost vertical edge printed as `\delta_1` fails to commute with the middle edge
(`δ 1 ≫ δ 0 ≠ δ 0 ≫ δ 1` in `SimplexCategory`), whereas `\delta_0` commutes
(`δ 0 ≫ δ 0 = δ 0 ≫ δ 1`). -/
theorem errata_transitivity_diagram_474_counterexample :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) ≠
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) ∧
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) :=
  ⟨by decide, by decide⟩

/-- **Erratum 2 (`Posets.tex` line 432)**: for the nerve of `Bool`,
`(N Bool)_0` has cardinality `2`, not `|(Bool)^0| = 1`; the sharp statement uses `X_0^{n + 1}`
(`SSetChain X n` via `ssetSimplexEquivChain`). -/
theorem errata_nerve_chains_432_counterexample :
    Presheaf.IsContinuous SimplexCategory (PartOrd.nerveFunctor.{0}.obj (PartOrd.of Bool)) ∧
      ¬ Nonempty ((PartOrd.nerveFunctor.{0}.obj (PartOrd.of Bool)) _⦋0⦌ ≃
        (Fin 0 → (PartOrd.nerveFunctor.{0}.obj (PartOrd.of Bool)) _⦋0⦌)) := by
  refine ⟨isContinuousOfSize_partOrdNerveFunctor_obj _, ?_⟩
  rintro ⟨e⟩
  let cF : (PartOrd.nerveFunctor.{0}.obj (PartOrd.of Bool)) _⦋0⦌ :=
    Monotone.functor (f := fun _ : Fin 1 ↦ false) fun _ _ _ ↦ le_rfl
  let cT : (PartOrd.nerveFunctor.{0}.obj (PartOrd.of Bool)) _⦋0⦌ :=
    Monotone.functor (f := fun _ : Fin 1 ↦ true) fun _ _ _ ↦ le_rfl
  have heq : cF = cT := e.injective (Subsingleton.elim _ _)
  exact Bool.false_ne_true (congrArg (fun d : ComposableArrows (PartOrd.of Bool) 0 ↦ d.obj 0) heq)

/-- **Erratum 4 (`Posets.tex` line 579)**: in the proof of `\label{lma:reflexivity}`,
`s_0 : X_1 → X_2` on the nerve of `Fin 3` maps `(0, 1)` to `(0, 0, 1)` (preserving the initial
vertex `x_0 = 0`, rather than dropping `x_0` to start at `x_1 = 1`). -/
theorem errata_reflexivity_map_579_counterexample :
    ∃ e : (PartOrd.nerveFunctor.{0}.obj (PartOrd.of (Fin 3))) _⦋1⦌,
      ((PartOrd.nerveFunctor.{0}.obj (PartOrd.of (Fin 3))).σ (0 : Fin 2) e).obj 0 ≠
        e.obj 1 := by
  let P := PartOrd.of (Fin 3)
  let e : (PartOrd.nerveFunctor.{0}.obj P) _⦋1⦌ :=
    Monotone.functor (f := ![0, 1]) (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  refine ⟨e, ?_⟩
  have h0 : ((PartOrd.nerveFunctor.{0}.obj P).σ (0 : Fin 2) e).obj 0 = (0 : Fin 3) :=
    partOrdNerveFunctor_σ_obj P (0 : Fin 2) e 0
  rw [h0]
  decide

end CompiledSourceErrata

end Papers.arxiv_2404_12924
