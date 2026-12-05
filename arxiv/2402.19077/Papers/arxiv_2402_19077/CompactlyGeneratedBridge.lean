module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Linckelmann, "The operad of Latin
   hypercubes", arXiv:2402.19077 (v2), https://arxiv.org/abs/2402.19077v2, DOI:
   https://doi.org/10.1017/S0017089525000047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19077.InternalHomLift
public import Papers.arxiv_2402_19077.InternalLatinSuboperad

/-!
# Compactly Generated Remark 4.4 Bridge and Subobject Comparison

Connects the general Section 4 pullback framework
(`Papers.arxiv_2402_19077.InternalLatinSuboperad`) with the topological specialization
(`Papers.arxiv_2402_19077.InternalHomLift`) in `CompactlyGenerated.{u, w}` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
proves faithfulness of `Hom(𝟙, -)`, refutes `HasBAutLift (CompactlyGenerated.{0, 0})` via the
sequential fan `seqFanCG` (`Remark \label{Rem-thm4}`, Sentence 2), proves the sharp positive
`HasBAutLiftOn` theorem for compact Hausdorff spaces, and establishes the canonical isomorphism
`bCLPullback X d ≅ bCL X d` over `(ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X`.

## Main declarations

- `Papers.arxiv_2402_19077.instFaithfulCoyonedaUnitCG`: faithfulness of global points in
  `CompactlyGenerated.{u, w}`.
- `Papers.arxiv_2402_19077.not_hasBAutLiftOn_seqFanCG`,
  `Papers.arxiv_2402_19077.not_hasBAutLift_compactlyGenerated`: formal disproof of
  `HasBAutLift` in general `CompactlyGenerated.{0, 0}` (`Remark \label{Rem-thm4}`, Sentence 2).
- `Papers.arxiv_2402_19077.hasBAutLiftOn_of_compact_t2`,
  `Papers.arxiv_2402_19077.bCLPullbackSuboperadOfCompactT2`,
  `Papers.arxiv_2402_19077.bCLPullbackIsoBCLOfCompactT2`: sharp `HasBAutLiftOn` and
  `bCLPullback X d ≅ bCL X d` comparison for compact Hausdorff spaces.

## Source correspondence

Corresponds to `arXiv:2402.19077v2` (`main.tex`, `lines 574–740`,
especially `Theorem \label{thm4}` and `Remark \label{Rem-thm4}` Sentence 2 at `line 736`).
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits MonoidalCategory Topology

universe u w

section BridgeHelpers

private def bridgePUnitCG : CompactlyGenerated.{u, w} := CompactlyGenerated.of PUnit.{w + 1}

private def bridgeIsTerminalPUnitCG : IsTerminal bridgePUnitCG.{u, w} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ InducedCategory.homMk (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩))
    (fun _ m ↦ InducedCategory.hom_ext (TopCat.ext fun y ↦
      @Subsingleton.elim PUnit.{w + 1} inferInstance (m y) PUnit.unit))

private noncomputable def bridgeUnitIsoCG : (𝟙_ CompactlyGenerated.{u, w}) ≅ bridgePUnitCG.{u, w} :=
  IsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
    bridgeIsTerminalPUnitCG.{u, w}

private noncomputable def bridgeUnitPtCG : (𝟙_ CompactlyGenerated.{u, w}) :=
  bridgeUnitIsoCG.{u, w}.inv PUnit.unit

private noncomputable def bridgeConstGlobalCG {Z : CompactlyGenerated.{u, w}} (z : Z) :
    (𝟙_ CompactlyGenerated.{u, w}) ⟶ Z :=
  InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const (𝟙_ CompactlyGenerated.{u, w}) z))

private lemma uCompactlyGeneratedSpace_of_compact_t2 (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : UCompactlyGeneratedSpace.{u} K :=
  (isGeneratedBy_compHaus_iff K).mp
    (inferInstanceAs (IsGeneratedBy (fun M : CompHaus.{u} ↦ M) (CompHaus.of K)))

private noncomputable def cgFinProdIso (X : CompactlyGenerated.{u, u}) [CompactSpace X]
    [T2Space X] (d : ℕ) :
    have : UCompactlyGeneratedSpace.{u} (Fin d → X) := uCompactlyGeneratedSpace_of_compact_t2 _
    CompactlyGenerated.of.{u, u} (Fin d → X) ≅
      (∏ᶜ fun _ : Fin d ↦ X : CompactlyGenerated.{u, u}) := by
  have : UCompactlyGeneratedSpace.{u} (Fin d → X) := uCompactlyGeneratedSpace_of_compact_t2 _
  refine {
    hom := Pi.lift fun i ↦ CompactlyGenerated.ofHom ⟨fun f ↦ f i, continuous_apply i⟩
    inv := CompactlyGenerated.ofHom
      ⟨fun p i ↦ (Pi.π (fun _ : Fin d ↦ X) i) p,
        continuous_pi fun i ↦ (Pi.π (fun _ : Fin d ↦ X) i).hom.hom.continuous⟩
    hom_inv_id := by
      apply InducedCategory.hom_ext; apply TopCat.ext; intro f; funext i
      exact ConcreteCategory.congr_hom
        (Pi.lift_comp_π (fun i ↦ CompactlyGenerated.ofHom ⟨fun g : Fin d → X ↦ g i,
          continuous_apply i⟩) i) f
    inv_hom_id := by
      apply Pi.hom_ext; intro i
      rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      rfl
  }

end BridgeHelpers

section RemarkFourFourBridge

/-- The global-point functor `coyoneda.obj (Opposite.op (𝟙_ CompactlyGenerated.{u, w}))` is
faithful. -/
scoped instance instFaithfulCoyonedaUnitCG :
    Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ CompactlyGenerated.{u, w}))) where
  map_injective {A B} {_f _g} h :=
    InducedCategory.hom_ext <| TopCat.ext fun a ↦
      congrArg (fun φ : (𝟙_ CompactlyGenerated.{u, w} ⟶ A) ⟶ (𝟙_ CompactlyGenerated.{u, w} ⟶ B) ↦
        ((φ (bridgeConstGlobalCG.{u, w} a) : (𝟙_ CompactlyGenerated.{u, w} ⟶ B))
          bridgeUnitPtCG.{u, w})) h

/-- Disproof of the `bAut`-lifting property (`HasBAutLiftOn`) on `seqFanCG` in
`CompactlyGenerated.{0, 0}` (refuting Sentence 2 of `Remark \label{Rem-thm4}`, `main.tex:736`). -/
theorem not_hasBAutLiftOn_seqFanCG : ¬ HasBAutLiftOn seqFanCG := by
  intro h
  obtain ⟨ζ', hζ'⟩ := h onePointNatCG seqFanFam isIso_uncurry'_comp_seqFanFam
  refine no_inv_seqFanFam ⟨ζ' ≫ bAutInvHom seqFanCG, fun p ↦ ?_⟩
  let q : (𝟙_ CompactlyGenerated.{0, 0}) ⟶ bAut seqFanCG := p ≫ ζ'
  let σ := bAutGlobalPointEquiv seqFanCG q
  have h1 : MonoidalClosed.uncurry' (p ≫ seqFanFam) = σ.asIso.hom := by
    rw [← hζ', ← Category.assoc]
    exact (congrArg MonoidalClosed.uncurry'
      (bAutGlobalPointEquiv_comp_bAutHom seqFanCG q)).trans (MonoidalClosed.uncurry'_curry' _)
  have h2 : MonoidalClosed.uncurry' (p ≫ ζ' ≫ bAutInvHom seqFanCG) = σ.asIso.inv := by
    rw [← Category.assoc]
    exact (congrArg MonoidalClosed.uncurry'
      (bAutGlobalPointEquiv_comp_bAutInvHom seqFanCG q)).trans (MonoidalClosed.uncurry'_curry' _)
  rw [h1, h2, Iso.hom_inv_id]

/-- Disproof of `HasBAutLift (CompactlyGenerated.{0, 0})`, refuting Sentence 2 of
`Remark \label{Rem-thm4}` (`main.tex:736`) on general compactly generated topological spaces. -/
theorem not_hasBAutLift_compactlyGenerated : ¬ HasBAutLift (CompactlyGenerated.{0, 0}) :=
  fun h ↦ not_hasBAutLiftOn_seqFanCG (h seqFanCG)

/-- Sharp positive form of Sentence 2 of `Remark \label{Rem-thm4}` (`main.tex:736`):
every compact Hausdorff object `Y : CompactlyGenerated.{u, w}` satisfies `HasBAutLiftOn Y`. -/
theorem hasBAutLiftOn_of_compact_t2 (Y : CompactlyGenerated.{u, w})
    [CompactSpace Y] [T2Space Y] : HasBAutLiftOn Y := by
  intro Z ζ hζ
  obtain ⟨ζInv, hinv⟩ := exists_inv_hom_of_compact_t2 ζ hζ
  have hcomm : CartesianMonoidalCategory.lift ζ ζInv ≫ bAutNu Y =
      CartesianMonoidalCategory.toUnit Z ≫ bAutIota Y := by
    apply (coyoneda.obj (Opposite.op (𝟙_ CompactlyGenerated.{u, w}))).map_injective
    apply ConcreteCategory.hom_ext
    intro p
    change p ≫ CartesianMonoidalCategory.lift ζ ζInv ≫ bAutNu Y =
      p ≫ CartesianMonoidalCategory.toUnit Z ≫ bAutIota Y
    have hleft : p ≫ CartesianMonoidalCategory.lift ζ ζInv =
        CartesianMonoidalCategory.lift
          (MonoidalClosed.curry' (MonoidalClosed.uncurry' (p ≫ ζ)))
          (MonoidalClosed.curry' (MonoidalClosed.uncurry' (p ≫ ζInv))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, MonoidalClosed.curry'_uncurry']
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, MonoidalClosed.curry'_uncurry']
    rw [← Category.assoc p, hleft, lift_curry'_comp_bAutNu, (hinv p).1, (hinv p).2,
      ← bAutIota_def, ← Category.assoc p,
      CartesianMonoidalCategory.toUnit_unique (p ≫ CartesianMonoidalCategory.toUnit Z)
        (𝟙 (𝟙_ CompactlyGenerated.{u, w})), Category.id_comp]
  refine ⟨(isPullback_bAut Y).lift (CartesianMonoidalCategory.lift ζ ζInv)
    (CartesianMonoidalCategory.toUnit Z) hcomm, ?_⟩
  rw [bAutHom_def, (isPullback_bAut Y).lift_fst_assoc, CartesianMonoidalCategory.lift_fst]

/-- For a compact Hausdorff object `X : CompactlyGenerated.{u, u}`, the general pullback suboperad
`bCLPullbackSuboperadOfLift` instantiates unconditionally (`Theorem \label{thm4}`). -/
@[expose] noncomputable def bCLPullbackSuboperadOfCompactT2 (X : CompactlyGenerated.{u, u})
    [CompactSpace X] [T2Space X] : InternalPosSuboperad (ihomEndOperad X) :=
  bCLPullbackSuboperadOfLift X fun d ↦ by
    let P : CompactlyGenerated.{u, u} := ∏ᶜ fun _ : Fin (d : ℕ) ↦ X
    let e := CompactlyGenerated.homeoOfIso (cgFinProdIso X (d : ℕ))
    have : CompactSpace P := e.compactSpace
    have : T2Space P := e.t2Space
    exact hasBAutLiftOn_of_compact_t2 P

/-- Canonical isomorphism `bCLPullback X d ≅ bCL X d` commuting with inclusions into
`(ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X` whenever `X : CompactlyGenerated.{u, u}` is compact
Hausdorff and `0 < d`. -/
noncomputable def bCLPullbackIsoBCLOfCompactT2 (X : CompactlyGenerated.{u, u})
    [CompactSpace X] [T2Space X] {d : ℕ} (hd : 0 < d) :
    bCLPullback X d ≅ bCL X d := by
  let P : CompactlyGenerated.{u, u} := ∏ᶜ fun _ : Fin d ↦ X
  let B : CompactlyGenerated.{u, u} := bCLPullback X d
  let e := CompactlyGenerated.homeoOfIso (cgFinProdIso X d)
  have : CompactSpace P := e.compactSpace
  have : T2Space P := e.t2Space
  have hL : HasBAutLiftOn P := hasBAutLiftOn_of_compact_t2 P
  let toBCL : B ⟶ bCL X d :=
    liftToBCL (bCLPullbackInclusion X d) fun p ↦ by
      rw [bCLPullbackGlobalPointEquiv_comp_bCLPullbackInclusion X hd p,
        MonoidalClosed.uncurry'_curry']
      exact (bCLPullbackGlobalPointEquiv X hd p).2
  have htoBCL : toBCL ≫ bCLInclusion X d = bCLPullbackInclusion X d :=
    liftToBCL_comp_bCLInclusion _ _
  let ψ : ∀ i : Fin d,
      { ζ' : bCL X d ⟶ bAut P //
        ζ' ≫ bAutHom P = bCLInclusion X d ≫ ihomGammaComponent X d i } := fun i ↦ by
    have hEx := hL (bCL X d) (bCLInclusion X d ≫ ihomGammaComponent X d i) fun p ↦ by
      have hcur : p ≫ bCLInclusion X d ≫ ihomGammaComponent X d i =
          MonoidalClosed.curry' (gammaComponent X d i (bCLGlobalPointEquiv X d p).1) := by
        rw [← Category.assoc p, bCLGlobalPointEquiv_comp_bCLInclusion,
          curry'_comp_ihomGammaComponent]
      rw [hcur, MonoidalClosed.uncurry'_curry']
      exact (mem_latinHomSet_iff_forall_isIso_gammaComponent hd _).mp
        (bCLGlobalPointEquiv X d p).2 i
    exact ⟨Classical.choose hEx, Classical.choose_spec hEx⟩
  let toPullback : bCL X d ⟶ B :=
    (isPullback_bCLPullback X d).lift (bCLInclusion X d) (Pi.lift fun i ↦ (ψ i).1) <| by
      apply Pi.hom_ext; intro i
      simp only [Category.assoc, ihomGamma_comp_π, bAutTupleIncl_comp_π, Pi.lift_comp_π_assoc]
      exact (ψ i).2.symm
  have htoPullback : toPullback ≫ bCLPullbackInclusion X d = bCLInclusion X d :=
    (isPullback_bCLPullback X d).lift_fst _ _ _
  refine {
    hom := toBCL
    inv := toPullback
    hom_inv_id := by
      rw [← cancel_mono (bCLPullbackInclusion X d), Category.assoc, htoPullback, htoBCL,
        Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (bCLInclusion X d), Category.assoc, htoBCL, htoPullback,
        Category.id_comp]
  }

/-- `bCLPullbackIsoBCLOfCompactT2` commutes with the inclusions into `(ihom _).obj X`. -/
@[reassoc (attr := simp)]
theorem bCLPullbackIsoBCLOfCompactT2_hom_comp (X : CompactlyGenerated.{u, u})
    [CompactSpace X] [T2Space X] {d : ℕ} (hd : 0 < d) :
    (bCLPullbackIsoBCLOfCompactT2 X hd).hom ≫ bCLInclusion X d = bCLPullbackInclusion X d :=
  liftToBCL_comp_bCLInclusion _ _

/-- The inverse of `bCLPullbackIsoBCLOfCompactT2` commutes with the inclusions into
`(ihom _).obj X`. -/
@[reassoc (attr := simp)]
theorem bCLPullbackIsoBCLOfCompactT2_inv_comp (X : CompactlyGenerated.{u, u})
    [CompactSpace X] [T2Space X] {d : ℕ} (hd : 0 < d) :
    (bCLPullbackIsoBCLOfCompactT2 X hd).inv ≫ bCLPullbackInclusion X d = bCLInclusion X d :=
  (isPullback_bCLPullback X d).lift_fst _ _ _

end RemarkFourFourBridge

end Papers.arxiv_2402_19077
