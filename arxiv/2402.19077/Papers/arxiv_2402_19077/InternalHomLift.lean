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

public import PaperLib.Topology.Convenient.CartesianClosed
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2402_19077.InternalOperad

/-!
# Compactly Generated Latin Operad, Internal-Hom Subobject Lift, and Remark 4.4

Formalizes the specialization of `cartesianLatinSuboperad` to `CompactlyGenerated.{u, w}`, the
Section 4 internal-Hom subobject lift `bCL X d` of `latinHomSet X d` inside
`(ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X` bundled into `bCLInternalSuboperad`, non-vacuity and
proper-inclusion witnesses on `CompactlyGenerated.of ℝ`, and the analysis of Sentence 2 of
`Remark \label{Rem-thm4}` (`arXiv:2402.19077v2`, `main.tex:736`)
via the countable sequential fan counterexample `SeqFan` and the sharp compact Hausdorff
global-point inversion theorem, using standard Lean axioms.

## Main declarations

- `compactlyGeneratedLatinSuboperad`, `compactlyGeneratedLatinSuboperad_arity_pos`,
  `compactlyGeneratedLatinSuboperad_arity_zero`: positive-arity Latin suboperad on
  `CompactlyGenerated.{u, w}`.
- `bCLCarrierSet`, `bCL`, `bCLInclusion`, `instMonoBCLInclusion`, `bCLGlobalPointEquiv`,
  `bCLGlobalPointEquiv_comp_bCLInclusion`, `bCLUnit`, `bCLUnit_comp_bCLInclusion`, `bCLReindex`,
  `bCLReindex_comp_bCLInclusion`, `bCLPartialComp`, `bCLPartialComp_comp_bCLInclusion`,
  `liftToBCL`, `liftToBCL_comp_bCLInclusion`, `bCLInternalSuboperad`: internal-Hom lift
  `\bCL(X^d, X) ↪ \bHom(X^d, X)` and bundled `InternalPosSuboperad (ihomEndOperad X)` in
  `CompactlyGenerated.{u, w}`.
- `realSubHom`, `realSubHom_mem_compactlyGeneratedLatinSuboperad`, `nonempty_bCL_real_two`,
  `isEmpty_bCL_zero`, `realSubHom_mem_bCLInternalSuboperad`, `nonempty_bCLInternalSuboperad_two`,
  `realZeroHom`, `realZeroHom_notMem_latinHomSet`, `not_isIso_bCLInclusion_real_two`: non-vacuity
  and proper-inclusion witnesses on `CompactlyGenerated.of ℝ`.
- `seqFanTopSpace`, `SeqFan`, `seqFanCG`, `onePointNatCG`, `seqFanShift`, `seqFanFam`,
  `no_inv_seqFanFam`, `exists_inv_hom_of_compact_t2`: sequential fan counterexample to
  unconstrained global-point inversion in `CompactlyGenerated.{0, 0}` and sharp inversion theorem
  for compact Hausdorff `Y` in `CompactlyGenerated.{u, w}`.

## Source correspondence

Corresponds to `main.tex` (namespace `Papers.arxiv_2402_19077`):
- Theorem `\label{thm1}` (`lines 217-220, 230-232`): `compactlyGeneratedLatinSuboperad`,
  `compactlyGeneratedLatinSuboperad_arity_pos`, `compactlyGeneratedLatinSuboperad_arity_zero`.
- Section 4 (`lines 551-740`): `bCL`, `bCLInclusion`, `instMonoBCLInclusion`,
  `bCLGlobalPointEquiv`, `bCLUnit`, `bCLReindex`, `bCLPartialComp`,
  `bCLPartialComp_comp_bCLInclusion`, `liftToBCL`, `liftToBCL_comp_bCLInclusion`,
  `bCLInternalSuboperad`.
- Remark `\label{Rem-thm4}`, Sentence 2 (`line 736`): `SeqFan`, `seqFanShift`, `seqFanFam`,
  `no_inv_seqFanFam`, `exists_inv_hom_of_compact_t2`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u w

/-! ### 1. Compactly generated topological Latin suboperad -/

section CompactlyGeneratedOperad

/-- Positive-arity Latin suboperad on `X : CompactlyGenerated.{u, w}`. -/
noncomputable def compactlyGeneratedLatinSuboperad (X : CompactlyGenerated.{u, w}) :
    Operad.Suboperad
      (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat CompactlyGenerated.{u, w})) :=
  cartesianLatinSuboperad X

/-- Unfolding characterization of `compactlyGeneratedLatinSuboperad`. -/
lemma compactlyGeneratedLatinSuboperad_def (X : CompactlyGenerated.{u, w}) :
    compactlyGeneratedLatinSuboperad X = cartesianLatinSuboperad X := by rfl

/-- For `0 < d`, `(compactlyGeneratedLatinSuboperad X).arity d` equals `latinHomSet X d`. -/
theorem compactlyGeneratedLatinSuboperad_arity_pos (X : CompactlyGenerated.{u, w})
    {d : ℕ} (hd : 0 < d) :
    (compactlyGeneratedLatinSuboperad X).arity d = latinHomSet X d :=
  cartesianLatinSuboperad_arity_pos X hd

/-- In arity `0`, `(compactlyGeneratedLatinSuboperad X).arity 0` is empty. -/
@[simp]
theorem compactlyGeneratedLatinSuboperad_arity_zero (X : CompactlyGenerated.{u, w}) :
    (compactlyGeneratedLatinSuboperad X).arity 0 = ∅ :=
  cartesianLatinSuboperad_arity_zero X

end CompactlyGeneratedOperad

/-! ### 2. Internal-Hom subobject lift `\bCL(X^d, X)` in `CompactlyGenerated` -/

section CompactlyGeneratedSubobject

private def punitCG : CompactlyGenerated.{u, w} := CompactlyGenerated.of PUnit.{w + 1}

private def isTerminalPUnitCG : IsTerminal punitCG.{u, w} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ InducedCategory.homMk (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩))
    (fun _ m ↦ InducedCategory.hom_ext (TopCat.ext fun y ↦
      @Subsingleton.elim PUnit.{w + 1} inferInstance (m y) PUnit.unit))

private noncomputable def unitIsoPUnitCG : (𝟙_ CompactlyGenerated.{u, w}) ≅ punitCG.{u, w} :=
  IsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit isTerminalPUnitCG.{u, w}

private noncomputable def unitPtCG : (𝟙_ CompactlyGenerated.{u, w}) :=
  unitIsoPUnitCG.{u, w}.inv PUnit.unit

private lemma unitCG_eq_unitPt (t : 𝟙_ CompactlyGenerated.{u, w}) : t = unitPtCG.{u, w} := by
  apply (CompactlyGenerated.homeoOfIso unitIsoPUnitCG.{u, w}).injective
  exact @Subsingleton.elim PUnit.{w + 1} inferInstance _ _

private noncomputable def constGlobalCG {Z : CompactlyGenerated.{u, w}} (z : Z) :
    (𝟙_ CompactlyGenerated.{u, w}) ⟶ Z :=
  InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const (𝟙_ CompactlyGenerated.{u, w}) z))

private lemma eq_constGlobalCG {Z : CompactlyGenerated.{u, w}}
    (g : 𝟙_ CompactlyGenerated.{u, w} ⟶ Z) :
    g = constGlobalCG.{u, w} (g unitPtCG.{u, w}) :=
  InducedCategory.hom_ext (TopCat.ext fun t ↦ by rw [unitCG_eq_unitPt t]; rfl)

private lemma constGlobalCG_comp {Z₁ Z₂ : CompactlyGenerated.{u, w}} (z : Z₁) (φ : Z₁ ⟶ Z₂) :
    constGlobalCG.{u, w} z ≫ φ = constGlobalCG.{u, w} (φ z) := by
  rw [eq_constGlobalCG (constGlobalCG z ≫ φ)]; rfl

private noncomputable def ihomPointToHom (X : CompactlyGenerated.{u, w}) (d : ℕ)
    (p : (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X) : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X :=
  MonoidalClosed.uncurry' (constGlobalCG.{u, w} p)

private lemma curry'_ihomPointToHom (X : CompactlyGenerated.{u, w}) (d : ℕ)
    (p : (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X) :
    MonoidalClosed.curry' (ihomPointToHom X d p) = constGlobalCG.{u, w} p :=
  MonoidalClosed.curry'_uncurry' _

private lemma ihomPointToHom_curry'_unitPt (X : CompactlyGenerated.{u, w}) (d : ℕ)
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    ihomPointToHom X d ((MonoidalClosed.curry' f) unitPtCG.{u, w}) = f := by
  dsimp only [ihomPointToHom]
  rw [← eq_constGlobalCG (MonoidalClosed.curry' f), MonoidalClosed.uncurry'_curry']

/-- Underlying subset of `(ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X` cut out by `latinHomSet X d`. -/
def bCLCarrierSet (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    Set ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X) :=
  {p | ihomPointToHom X d p ∈ latinHomSet X d}

/-- The internal-Hom Latin hypercube object `\bCL(X^d, X)` in `CompactlyGenerated.{u, w}`,
obtained via `CompactlyGenerated.topToCompactlyGenerated` on the subspace `bCLCarrierSet X d`. -/
@[expose] noncomputable def bCL (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    CompactlyGenerated.{u, w} :=
  CompactlyGenerated.topToCompactlyGenerated.{u, w}.obj (TopCat.of ↥(bCLCarrierSet X d))

/-- Unfolding characterization of `bCL`. -/
lemma bCL_def (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    bCL X d =
      CompactlyGenerated.topToCompactlyGenerated.{u, w}.obj (TopCat.of ↥(bCLCarrierSet X d)) := by
  rfl

/-- Canonical inclusion morphism `\bCL(X^d, X) ⟶ \bHom(X^d, X)` in `CompactlyGenerated.{u, w}`. -/
noncomputable def bCLInclusion (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    bCL X d ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X :=
  CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.{u, w}.preimage
    (CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d)) ≫
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- Image of `bCLInclusion` under `compactlyGeneratedToTop`. -/
lemma compactlyGeneratedToTop_map_bCLInclusion (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map (bCLInclusion X d) =
      CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d)) ≫
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :=
  CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.{u, w}.map_preimage _

/-- `bCLInclusion X d` is a monomorphism in `CompactlyGenerated.{u, w}`. -/
instance instMonoBCLInclusion (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    Mono (bCLInclusion X d) := by
  refine ⟨fun {Y} g₁ g₂ hg ↦ ?_⟩
  apply (CompactlyGenerated.adj.{u, w}.homEquiv Y (TopCat.of ↥(bCLCarrierSet X d))).symm.injective
  have hmap := congrArg (CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map) hg
  rw [Functor.map_comp, Functor.map_comp, compactlyGeneratedToTop_map_bCLInclusion] at hmap
  have htop : CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map g₁ ≫
      CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d)) =
      CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map g₂ ≫
        CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d)) :=
    TopCat.ext fun y ↦ Subtype.ext (ConcreteCategory.congr_hom hmap y)
  exact (Adjunction.homEquiv_counit CompactlyGenerated.adj.{u, w} Y _ g₁).trans
    (htop.trans (Adjunction.homEquiv_counit CompactlyGenerated.adj.{u, w} Y _ g₂).symm)

private lemma bCLInclusion_apply_mem (X : CompactlyGenerated.{u, w}) (d : ℕ) (q : bCL X d) :
    bCLInclusion X d q ∈ bCLCarrierSet X d := by
  have h : (CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map (bCLInclusion X d)) q =
      ((CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d))) q).1 := by
    rw [compactlyGeneratedToTop_map_bCLInclusion]; rfl
  exact h ▸ ((CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d))) q).2

private noncomputable def liftTopToBCL (X : CompactlyGenerated.{u, w}) (d : ℕ)
    {Y : CompactlyGenerated.{u, w}}
    (u : CompactlyGenerated.compactlyGeneratedToTop.{u, w}.obj Y ⟶
      TopCat.of ↥(bCLCarrierSet X d)) : Y ⟶ bCL X d :=
  (CompactlyGenerated.adj.{u, w}.homEquiv Y (TopCat.of ↥(bCLCarrierSet X d))) u

private lemma liftTopToBCL_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) (d : ℕ)
    {Y : CompactlyGenerated.{u, w}}
    (u : CompactlyGenerated.compactlyGeneratedToTop.{u, w}.obj Y ⟶
      TopCat.of ↥(bCLCarrierSet X d))
    (target : Y ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X)
    (htarget : ∀ y, (u y).1 = (CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map target) y) :
    liftTopToBCL X d u ≫ bCLInclusion X d = target := by
  apply CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map_injective
  rw [Functor.map_comp, compactlyGeneratedToTop_map_bCLInclusion]
  have hcounit : CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map (liftTopToBCL X d u) ≫
      CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d)) = u :=
    (Adjunction.homEquiv_counit CompactlyGenerated.adj.{u, w} Y _ (liftTopToBCL X d u)).symm.trans
      ((CompactlyGenerated.adj.{u, w}.homEquiv Y _).symm_apply_apply u)
  apply TopCat.ext; intro y
  have hy := ConcreteCategory.congr_hom hcounit y
  change (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    ((CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map (liftTopToBCL X d u) ≫
      CompactlyGenerated.adj.{u, w}.counit.app (TopCat.of ↥(bCLCarrierSet X d))) y) = _
  rw [hy]; exact htarget y

private noncomputable def liftGlobalToBCL (X : CompactlyGenerated.{u, w}) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (hf : f ∈ latinHomSet X d) :
    (𝟙_ CompactlyGenerated.{u, w}) ⟶ bCL X d :=
  let m := CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map (MonoidalClosed.curry' f)
  have hm : ∀ t, m t ∈ bCLCarrierSet X d := fun t ↦ by
    rw [unitCG_eq_unitPt t]
    change ihomPointToHom X d ((MonoidalClosed.curry' f) unitPtCG.{u, w}) ∈ latinHomSet X d
    rw [ihomPointToHom_curry'_unitPt]; exact hf
  liftTopToBCL X d (TopCat.ofHom ⟨fun t ↦ ⟨m t, hm t⟩, m.hom.continuous.subtype_mk hm⟩)

private lemma liftGlobalToBCL_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (hf : f ∈ latinHomSet X d) :
    liftGlobalToBCL X f hf ≫ bCLInclusion X d = MonoidalClosed.curry' f :=
  liftTopToBCL_comp_bCLInclusion X d _ (MonoidalClosed.curry' f) fun _ ↦ rfl

/-- Canonical bijection between global points `𝟙_ CompactlyGenerated.{u, w} ⟶ bCL X d` and
`latinHomSet X d`. -/
noncomputable def bCLGlobalPointEquiv (X : CompactlyGenerated.{u, w}) (d : ℕ) :
    ((𝟙_ CompactlyGenerated.{u, w}) ⟶ bCL X d) ≃ latinHomSet X d where
  toFun pt :=
    ⟨MonoidalClosed.uncurry' (pt ≫ bCLInclusion X d), by
      have hmem := bCLInclusion_apply_mem X d (pt unitPtCG.{u, w})
      rwa [eq_constGlobalCG (pt ≫ bCLInclusion X d)]⟩
  invFun f := liftGlobalToBCL X f.1 f.2
  left_inv pt := by
    rw [← cancel_mono (bCLInclusion X d), liftGlobalToBCL_comp_bCLInclusion,
      MonoidalClosed.curry'_uncurry']
  right_inv f := Subtype.ext <| by
    dsimp only; rw [liftGlobalToBCL_comp_bCLInclusion, MonoidalClosed.uncurry'_curry']

/-- Postcomposing a global point `pt : 𝟙_ CompactlyGenerated.{u, w} ⟶ bCL X d` with
`bCLInclusion X d` yields `MonoidalClosed.curry' (bCLGlobalPointEquiv X d pt).1`. -/
@[reassoc]
theorem bCLGlobalPointEquiv_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) (d : ℕ)
    (pt : (𝟙_ CompactlyGenerated.{u, w}) ⟶ bCL X d) :
    pt ≫ bCLInclusion X d = MonoidalClosed.curry' (bCLGlobalPointEquiv X d pt).1 :=
  (MonoidalClosed.curry'_uncurry' (pt ≫ bCLInclusion X d)).symm

/-- Postcomposing `(bCLGlobalPointEquiv X d).symm f` with `bCLInclusion X d` yields
`MonoidalClosed.curry' f.1`. -/
@[reassoc (attr := simp)]
theorem bCLGlobalPointEquiv_symm_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) (d : ℕ)
    (f : latinHomSet X d) :
    (bCLGlobalPointEquiv X d).symm f ≫ bCLInclusion X d = MonoidalClosed.curry' f.1 :=
  liftGlobalToBCL_comp_bCLInclusion X f.1 f.2

private lemma pi_zero_mem_latinHomSet (X : CompactlyGenerated.{u, w}) :
    Pi.π (fun _ : Fin 1 ↦ X) 0 ∈ latinHomSet X 1 := by
  rw [isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot]
  refine ⟨Nat.zero_lt_one, fun s ↦ ?_⟩
  have hid : replaceSlot X (Pi.π (fun _ : Fin 1 ↦ X) 0) s = 𝟙 (∏ᶜ fun _ : Fin 1 ↦ X) := by
    apply Pi.hom_ext; intro j
    rw [Subsingleton.elim j 0, Subsingleton.elim s 0, replaceSlot_comp_π_self, Category.id_comp]
  rw [hid]; infer_instance

/-- Lifted unit morphism `𝟙_ CompactlyGenerated.{u, w} ⟶ \bCL(X^1, X)`. -/
noncomputable def bCLUnit (X : CompactlyGenerated.{u, w}) :
    (𝟙_ CompactlyGenerated.{u, w}) ⟶ bCL X 1 :=
  (bCLGlobalPointEquiv X 1).symm ⟨Pi.π (fun _ : Fin 1 ↦ X) 0, pi_zero_mem_latinHomSet X⟩

/-- `bCLUnit` commutes with `bCLInclusion` and `ihomUnit`. -/
@[reassoc (attr := simp)]
theorem bCLUnit_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) :
    bCLUnit X ≫ bCLInclusion X 1 = ihomUnit X := by
  rw [ihomUnit_def]; exact bCLGlobalPointEquiv_symm_comp_bCLInclusion X 1 _

private lemma bCLReindex_image_mem (X : CompactlyGenerated.{u, w}) {d d' : ℕ} (e : Fin d' ≃ Fin d)
    (q : bCL X d) : (bCLInclusion X d ≫ ihomReindex X e) q ∈ bCLCarrierSet X d' := by
  have hmem : ihomPointToHom X d (bCLInclusion X d q) ∈ latinHomSet X d :=
    bCLInclusion_apply_mem X d q
  have hpt : constGlobalCG.{u, w} q ≫ bCLInclusion X d =
      MonoidalClosed.curry' (ihomPointToHom X d (bCLInclusion X d q)) := by
    rw [constGlobalCG_comp, curry'_ihomPointToHom]
  change ihomPointToHom X d' _ ∈ latinHomSet X d'; dsimp only [ihomPointToHom]
  rw [← constGlobalCG_comp, ← Category.assoc, hpt, curry'_comp_ihomReindex,
    MonoidalClosed.uncurry'_curry']
  rw [← isCategoricalLatinOp_fin_iff_mem_latinHomSet] at hmem ⊢
  exact hmem.reindex e

/-- Lifted coordinate-reindexing morphism `\bCL(X^d, X) ⟶ \bCL(X^{d'}, X)` induced by a
bijection `e : Fin d' ≃ Fin d`. -/
noncomputable def bCLReindex (X : CompactlyGenerated.{u, w}) {d d' : ℕ} (e : Fin d' ≃ Fin d) :
    bCL X d ⟶ bCL X d' :=
  let m := CompactlyGenerated.compactlyGeneratedToTop.{u,
    w}.map (bCLInclusion X d ≫ ihomReindex X e)
  liftTopToBCL X d' (TopCat.ofHom ⟨fun q ↦ ⟨m q, bCLReindex_image_mem X e q⟩,
    m.hom.continuous.subtype_mk (bCLReindex_image_mem X e)⟩)

/-- `bCLReindex` commutes with `bCLInclusion` and `ihomReindex`. -/
@[reassoc (attr := simp)]
theorem bCLReindex_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) {d d' : ℕ}
    (e : Fin d' ≃ Fin d) :
    bCLReindex X e ≫ bCLInclusion X d' = bCLInclusion X d ≫ ihomReindex X e :=
  liftTopToBCL_comp_bCLInclusion X d' _ (bCLInclusion X d ≫ ihomReindex X e) fun _ ↦ rfl

private lemma bCLPartialComp_image_mem (X : CompactlyGenerated.{u, w}) (d e : ℕ) (i : Fin d)
    (p : (bCL X d ⊗ bCL X e : CompactlyGenerated.{u, w})) :
    (((bCLInclusion X d ⊗ₘ bCLInclusion X e) ≫ ihomPartialComp X d e i) p) ∈
      bCLCarrierSet X (d + e - 1) := by
  let q₁ : bCL X d := CartesianMonoidalCategory.fst (bCL X d) (bCL X e) p
  let q₂ : bCL X e := CartesianMonoidalCategory.snd (bCL X d) (bCL X e) p
  have hpt : constGlobalCG.{u, w} p ≫ (bCLInclusion X d ⊗ₘ bCLInclusion X e) =
      CartesianMonoidalCategory.lift
        (MonoidalClosed.curry' (ihomPointToHom X d (bCLInclusion X d q₁)))
        (MonoidalClosed.curry' (ihomPointToHom X e (bCLInclusion X e q₂))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
        constGlobalCG_comp, constGlobalCG_comp, CartesianMonoidalCategory.lift_fst,
        curry'_ihomPointToHom]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
        constGlobalCG_comp, constGlobalCG_comp, CartesianMonoidalCategory.lift_snd,
        curry'_ihomPointToHom]
  change ihomPointToHom X (d + e - 1) _ ∈ latinHomSet X (d + e - 1); dsimp only [ihomPointToHom]
  rw [← constGlobalCG_comp, ← Category.assoc, hpt, lift_curry'_comp_ihomPartialComp,
    MonoidalClosed.uncurry'_curry']
  exact cartesianPartialCompFin_mem_latinHomSet X i
    (bCLInclusion_apply_mem X d q₁) (bCLInclusion_apply_mem X e q₂)

/-- Lifted internal partial composition `\bCL(X^d, X) ⊗ \bCL(X^e, X) ⟶ \bCL(X^{d + e - 1}, X)`
in `CompactlyGenerated.{u, w}`. -/
noncomputable def bCLPartialComp (X : CompactlyGenerated.{u, w}) (d e : ℕ) (i : Fin d) :
    bCL X d ⊗ bCL X e ⟶ bCL X (d + e - 1) :=
  let m := CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map
    ((bCLInclusion X d ⊗ₘ bCLInclusion X e) ≫ ihomPartialComp X d e i)
  liftTopToBCL X (d + e - 1)
    (TopCat.ofHom ⟨fun p ↦ ⟨m p, bCLPartialComp_image_mem X d e i p⟩,
      m.hom.continuous.subtype_mk (bCLPartialComp_image_mem X d e i)⟩)

/-- `bCLPartialComp` commutes with `bCLInclusion` and `ihomPartialComp`. -/
@[reassoc (attr := simp)]
theorem bCLPartialComp_comp_bCLInclusion (X : CompactlyGenerated.{u, w}) (d e : ℕ) (i : Fin d) :
    bCLPartialComp X d e i ≫ bCLInclusion X (d + e - 1) =
      (bCLInclusion X d ⊗ₘ bCLInclusion X e) ≫ ihomPartialComp X d e i :=
  liftTopToBCL_comp_bCLInclusion X (d + e - 1) _
    ((bCLInclusion X d ⊗ₘ bCLInclusion X e) ≫ ihomPartialComp X d e i) fun _ ↦ rfl

/-- The arity-`0` internal-Hom subobject `bCL X 0` is empty. -/
theorem isEmpty_bCL_zero (X : CompactlyGenerated.{u, w}) : IsEmpty (bCL X 0) :=
  ⟨fun q ↦ by
    have hmem := bCLInclusion_apply_mem X 0 q
    simp [bCLCarrierSet] at hmem⟩

/-- Universal lifting property of `bCL X d`: any morphism
`target : Y ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X` whose global points uncurry into
`latinHomSet X d` factors through `bCLInclusion X d`. -/
noncomputable def liftToBCL {X Y : CompactlyGenerated.{u, w}} {d : ℕ}
    (target : Y ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X)
    (htarget : ∀ p : (𝟙_ CompactlyGenerated.{u, w}) ⟶ Y,
      MonoidalClosed.uncurry' (p ≫ target) ∈ latinHomSet X d) :
    Y ⟶ bCL X d :=
  let m := CompactlyGenerated.compactlyGeneratedToTop.{u, w}.map target
  have hm : ∀ y : Y, m y ∈ bCLCarrierSet X d := fun y ↦ by
    change ihomPointToHom X d (target y) ∈ latinHomSet X d
    dsimp only [ihomPointToHom]
    rw [← constGlobalCG_comp]
    exact htarget (constGlobalCG.{u, w} y)
  liftTopToBCL X d (TopCat.ofHom ⟨fun y ↦ ⟨m y, hm y⟩, m.hom.continuous.subtype_mk hm⟩)

/-- `liftToBCL` commutes with `bCLInclusion`. -/
@[reassoc (attr := simp)]
theorem liftToBCL_comp_bCLInclusion {X Y : CompactlyGenerated.{u, w}} {d : ℕ}
    (target : Y ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X)
    (htarget : ∀ p : (𝟙_ CompactlyGenerated.{u, w}) ⟶ Y,
      MonoidalClosed.uncurry' (p ≫ target) ∈ latinHomSet X d) :
    liftToBCL target htarget ≫ bCLInclusion X d = target :=
  liftTopToBCL_comp_bCLInclusion X d _ target fun _ ↦ rfl

/-- Unconditional internal positive-arity Latin suboperad `bCLInternalSuboperad X` inside
`ihomEndOperad X` for any `X : CompactlyGenerated.{u, w}`, built directly from the subspace
subobjects `bCL X d` without any global-point inversion assumption. -/
@[expose] noncomputable def bCLInternalSuboperad (X : CompactlyGenerated.{u, w}) :
    InternalPosSuboperad (ihomEndOperad X) where
  subObj d := bCL X (d : ℕ)
  incl d := bCLInclusion X (d : ℕ)
  mono_incl d := instMonoBCLInclusion X (d : ℕ)
  unitLift := bCLUnit X
  unitLift_comp := bCLUnit_comp_bCLInclusion X
  reindexLift e := bCLReindex X e
  reindexLift_comp e := bCLReindex_comp_bCLInclusion X e
  partialCompLift d e i := bCLPartialComp X (d : ℕ) (e : ℕ) i
  partialCompLift_comp d e i := bCLPartialComp_comp_bCLInclusion X (d : ℕ) (e : ℕ) i

/-- Subobject component of `bCLInternalSuboperad X` at positive arity `d`. -/
@[simp]
lemma bCLInternalSuboperad_subObj (X : CompactlyGenerated.{u, w}) (d : ℕ+) :
    (bCLInternalSuboperad X).subObj d = bCL X (d : ℕ) := by rfl

/-- Inclusion component of `bCLInternalSuboperad X` at positive arity `d`. -/
@[simp]
lemma bCLInternalSuboperad_incl (X : CompactlyGenerated.{u, w}) (d : ℕ+) :
    (bCLInternalSuboperad X).incl d = bCLInclusion X (d : ℕ) := by rfl

/-- Lifted unit of `bCLInternalSuboperad X`. -/
@[simp]
lemma bCLInternalSuboperad_unitLift (X : CompactlyGenerated.{u, w}) :
    (bCLInternalSuboperad X).unitLift = bCLUnit X := by rfl

/-- Lifted reindexing of `bCLInternalSuboperad X`. -/
@[simp]
lemma bCLInternalSuboperad_reindexLift (X : CompactlyGenerated.{u, w}) {d d' : ℕ+}
    (e : Fin d' ≃ Fin d) :
    (bCLInternalSuboperad X).reindexLift e = bCLReindex X e := by rfl

/-- Lifted partial composition of `bCLInternalSuboperad X`. -/
@[simp]
lemma bCLInternalSuboperad_partialCompLift (X : CompactlyGenerated.{u, w}) (d e : ℕ+)
    (i : Fin d) :
    (bCLInternalSuboperad X).partialCompLift d e i = bCLPartialComp X (d : ℕ) (e : ℕ) i := by rfl

end CompactlyGeneratedSubobject

/-! ### 3. Intended-domain non-vacuity and proper-inclusion witnesses on `ℝ` -/

section Witnesses

private def realAddHomCG {P : CompactlyGenerated.{0, 0}}
    (f g : P ⟶ CompactlyGenerated.of.{0, 0} ℝ) : P ⟶ CompactlyGenerated.of.{0, 0} ℝ :=
  InducedCategory.homMk (TopCat.ofHom ⟨fun x ↦ f x + g x,
    f.hom.hom.continuous.add g.hom.hom.continuous⟩)

private def realSubHomCG {P : CompactlyGenerated.{0, 0}}
    (f g : P ⟶ CompactlyGenerated.of.{0, 0} ℝ) : P ⟶ CompactlyGenerated.of.{0, 0} ℝ :=
  InducedCategory.homMk (TopCat.ofHom ⟨fun x ↦ f x - g x,
    f.hom.hom.continuous.sub g.hom.hom.continuous⟩)

private lemma comp_realAddHomCG {Q P : CompactlyGenerated.{0, 0}} (h : Q ⟶ P)
    (f g : P ⟶ CompactlyGenerated.of.{0, 0} ℝ) :
    h ≫ realAddHomCG f g = realAddHomCG (h ≫ f) (h ≫ g) :=
  InducedCategory.hom_ext (TopCat.ext fun _ ↦ rfl)

private lemma comp_realSubHomCG {Q P : CompactlyGenerated.{0, 0}} (h : Q ⟶ P)
    (f g : P ⟶ CompactlyGenerated.of.{0, 0} ℝ) :
    h ≫ realSubHomCG f g = realSubHomCG (h ≫ f) (h ≫ g) :=
  InducedCategory.hom_ext (TopCat.ext fun _ ↦ rfl)

/-- Continuous binary subtraction `(x, y) ↦ x - y` on `CompactlyGenerated.of.{0, 0} ℝ`. -/
noncomputable def realSubHom :
    (∏ᶜ fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ) ⟶ CompactlyGenerated.of.{0, 0} ℝ :=
  realSubHomCG
    (Pi.π (fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ) 0)
    (Pi.π (fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ) 1)

/-- Continuous subtraction on `CompactlyGenerated.of.{0, 0} ℝ` belongs to
`(compactlyGeneratedLatinSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).arity 2`. -/
theorem realSubHom_mem_compactlyGeneratedLatinSuboperad :
    realSubHom ∈ (compactlyGeneratedLatinSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).arity 2 := by
  let R := CompactlyGenerated.of.{0, 0} ℝ
  let F : Fin 2 → CompactlyGenerated.{0, 0} := fun _ ↦ R
  have hmem : realSubHom ∈ latinHomSet R 2 := by
    rw [isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot]
    refine ⟨by decide, fun s ↦ ?_⟩
    cases s using Fin.cases with
    | zero =>
      let inv₀ : (∏ᶜ F) ⟶ ∏ᶜ F := Pi.lift ![realAddHomCG (Pi.π F 0) (Pi.π F 1), Pi.π F 1]
      refine ⟨⟨inv₀, ?_, ?_⟩⟩
      · apply Pi.hom_ext; intro j; cases j using Fin.cases with
        | zero =>
          rw [Category.assoc, Pi.lift_comp_π, Matrix.cons_val_zero, comp_realAddHomCG,
            replaceSlot_comp_π_self, replaceSlot_comp_π_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
            Category.id_comp]
          exact InducedCategory.hom_ext (TopCat.ext fun _ ↦ sub_add_cancel _ _)
        | succ j =>
          rw [Subsingleton.elim j 0, Category.assoc, Pi.lift_comp_π]
          change replaceSlot R realSubHom 0 ≫ Pi.π F 1 = 𝟙 _ ≫ Pi.π F 1
          rw [replaceSlot_comp_π_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Category.id_comp]
      · apply Pi.hom_ext; intro j; cases j using Fin.cases with
        | zero =>
          rw [Category.assoc, replaceSlot_comp_π_self, realSubHom, comp_realSubHomCG,
            Category.id_comp, Pi.lift_comp_π, Pi.lift_comp_π]
          exact InducedCategory.hom_ext (TopCat.ext fun _ ↦ add_sub_cancel_right _ _)
        | succ j =>
          rw [Subsingleton.elim j 0]
          change inv₀ ≫ replaceSlot R realSubHom 0 ≫ Pi.π F 1 = 𝟙 _ ≫ Pi.π F 1
          rw [replaceSlot_comp_π_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Category.id_comp]
          exact Pi.lift_comp_π _ 1
    | succ s =>
      rw [Subsingleton.elim s 0]; change IsIso (replaceSlot R realSubHom 1)
      refine ⟨⟨replaceSlot R realSubHom 1, ?_, ?_⟩⟩ <;>
      · apply Pi.hom_ext; intro j; cases j using Fin.cases with
        | zero =>
          rw [Category.assoc, replaceSlot_comp_π_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
            replaceSlot_comp_π_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), Category.id_comp]
        | succ j =>
          rw [Subsingleton.elim j 0]
          change replaceSlot R realSubHom 1 ≫ replaceSlot R realSubHom 1 ≫ Pi.π F 1 = 𝟙 _ ≫ Pi.π F 1
          rw [replaceSlot_comp_π_self, realSubHom, comp_realSubHomCG,
            replaceSlot_comp_π_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), replaceSlot_comp_π_self,
            Category.id_comp]
          exact InducedCategory.hom_ext (TopCat.ext fun _ ↦ sub_sub_self _ _)
  rwa [compactlyGeneratedLatinSuboperad_arity_pos R (by decide)]

/-- The internal-Hom subobject `bCL (CompactlyGenerated.of.{0, 0} ℝ) 2` is nonempty. -/
theorem nonempty_bCL_real_two : Nonempty (bCL (CompactlyGenerated.of.{0, 0} ℝ) 2) := by
  have hf : realSubHom ∈ latinHomSet (CompactlyGenerated.of.{0, 0} ℝ) 2 := by
    rw [← compactlyGeneratedLatinSuboperad_arity_pos _ (by decide)]
    exact realSubHom_mem_compactlyGeneratedLatinSuboperad
  exact ⟨((bCLGlobalPointEquiv (CompactlyGenerated.of.{0, 0} ℝ) 2).symm
    ⟨realSubHom, hf⟩) unitPtCG.{0, 0}⟩

/-- Continuous binary subtraction `realSubHom` lifts to a global point of the bundled internal
suboperad `(bCLInternalSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).subObj 2`. -/
theorem realSubHom_mem_bCLInternalSuboperad :
    ∃ pt : (𝟙_ CompactlyGenerated.{0, 0}) ⟶
      (bCLInternalSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).subObj 2,
      pt ≫ (bCLInternalSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).incl 2 =
        MonoidalClosed.curry' realSubHom := by
  have hf : realSubHom ∈ latinHomSet (CompactlyGenerated.of.{0, 0} ℝ) 2 := by
    rw [← compactlyGeneratedLatinSuboperad_arity_pos _ (by decide)]
    exact realSubHom_mem_compactlyGeneratedLatinSuboperad
  exact ⟨(bCLGlobalPointEquiv (CompactlyGenerated.of.{0, 0} ℝ) 2).symm ⟨realSubHom, hf⟩,
    bCLGlobalPointEquiv_symm_comp_bCLInclusion (CompactlyGenerated.of.{0, 0} ℝ) 2 ⟨realSubHom, hf⟩⟩

/-- The arity-`2` subobject `(bCLInternalSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).subObj 2` is
nonempty. -/
theorem nonempty_bCLInternalSuboperad_two :
    Nonempty ((bCLInternalSuboperad (CompactlyGenerated.of.{0, 0} ℝ)).subObj 2) :=
  nonempty_bCL_real_two

/-- Constant binary `0` morphism `(x, y) ↦ 0` on `CompactlyGenerated.of.{0, 0} ℝ`. -/
noncomputable def realZeroHom :
    (∏ᶜ fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ) ⟶ CompactlyGenerated.of.{0, 0} ℝ :=
  InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const
    ((∏ᶜ fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ : CompactlyGenerated.{0, 0}).toTop)
    (0 : ℝ)))

/-- Unfolding characterization of `realZeroHom`. -/
lemma realZeroHom_def :
    realZeroHom = (InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const
      ((∏ᶜ fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ : CompactlyGenerated.{0, 0}).toTop)
      (0 : ℝ))) :
      (∏ᶜ fun _ : Fin 2 ↦ CompactlyGenerated.of.{0, 0} ℝ) ⟶ CompactlyGenerated.of.{0, 0} ℝ) := by
  rfl

/-- Constant `0` on `CompactlyGenerated.of.{0, 0} ℝ` does not belong to `latinHomSet _ 2`. -/
theorem realZeroHom_notMem_latinHomSet :
    realZeroHom ∉ latinHomSet (CompactlyGenerated.of.{0, 0} ℝ) 2 := by
  let R := CompactlyGenerated.of.{0, 0} ℝ
  intro hmem
  rw [isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot] at hmem
  have : IsIso (replaceSlot R realZeroHom 0) := hmem.2 0
  let zConst : R ⟶ R := InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const R (0 : ℝ)))
  let p₀ : R ⟶ ∏ᶜ fun _ : Fin 2 ↦ R := Pi.lift ![zConst, zConst]
  let p₁ : R ⟶ ∏ᶜ fun _ : Fin 2 ↦ R := Pi.lift ![𝟙 R, zConst]
  have heq : p₀ ≫ replaceSlot R realZeroHom 0 = p₁ ≫ replaceSlot R realZeroHom 0 := by
    apply Pi.hom_ext; intro j; fin_cases j
    · change p₀ ≫ replaceSlot R realZeroHom 0 ≫ Pi.π (fun _ : Fin 2 ↦ R) 0 =
        p₁ ≫ replaceSlot R realZeroHom 0 ≫ Pi.π (fun _ : Fin 2 ↦ R) 0
      rw [replaceSlot_comp_π_self, realZeroHom_def]
      exact InducedCategory.hom_ext (TopCat.ext fun _ ↦ rfl)
    · change p₀ ≫ replaceSlot R realZeroHom 0 ≫ Pi.π (fun _ : Fin 2 ↦ R) 1 =
        p₁ ≫ replaceSlot R realZeroHom 0 ≫ Pi.π (fun _ : Fin 2 ↦ R) 1
      rw [replaceSlot_comp_π_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Pi.lift_comp_π, Pi.lift_comp_π]; rfl
  have hp : p₀ = p₁ := (cancel_mono (replaceSlot R realZeroHom 0)).mp heq
  have hval := congrArg
    (fun φ : R ⟶ ∏ᶜ fun _ : Fin 2 ↦ R ↦ (φ ≫ Pi.π (fun _ : Fin 2 ↦ R) 0) (1 : ℝ)) hp
  have h0 : (p₀ ≫ Pi.π (fun _ : Fin 2 ↦ R) 0) (1 : ℝ) = (0 : ℝ) := by rw [Pi.lift_comp_π]; rfl
  have h1 : (p₁ ≫ Pi.π (fun _ : Fin 2 ↦ R) 0) (1 : ℝ) = (1 : ℝ) := by rw [Pi.lift_comp_π]; rfl
  rw [h0, h1] at hval; exact zero_ne_one hval

/-- The monomorphic inclusion `bCLInclusion (CompactlyGenerated.of.{0, 0} ℝ) 2` is not an
isomorphism, as witnessed by the constant `0` map. -/
theorem not_isIso_bCLInclusion_real_two :
    ¬ IsIso (bCLInclusion (CompactlyGenerated.of.{0, 0} ℝ) 2) := by
  let R := CompactlyGenerated.of.{0, 0} ℝ; intro hiso
  let q : bCL R 2 := (MonoidalClosed.curry' realZeroHom ≫ inv (bCLInclusion R 2)) unitPtCG.{0, 0}
  have hq : bCLInclusion R 2 q ∈ bCLCarrierSet R 2 := bCLInclusion_apply_mem R 2 q
  have hq_eq : bCLInclusion R 2 q = (MonoidalClosed.curry' realZeroHom) unitPtCG.{0, 0} := by
    change ((MonoidalClosed.curry' realZeroHom ≫ inv (bCLInclusion R 2)) ≫
      bCLInclusion R 2) unitPtCG.{0, 0} = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hq_eq] at hq
  change ihomPointToHom R 2 ((MonoidalClosed.curry' realZeroHom) unitPtCG.{0, 0}) ∈
    latinHomSet R 2 at hq
  rw [ihomPointToHom_curry'_unitPt] at hq; exact realZeroHom_notMem_latinHomSet hq

end Witnesses

/-! ### 4. Remark 4.4 (`main.tex:736`): sequential fan and compact Hausdorff inversion -/

section RemarkFourFour

open Topology

/-- Sequential fan topology on `Option (ℕ × ℕ)`: a subset `U` is open iff whenever `none ∈ U`,
for every branch `n : ℕ` only finitely many points `some (n, m)` lie outside `U`. -/
@[instance_reducible]
def seqFanTopSpace : TopologicalSpace (Option (ℕ × ℕ)) where
  IsOpen U := none ∈ U → ∀ n : ℕ, {m : ℕ | some (n, m) ∉ U}.Finite
  isOpen_univ _ _ := by simp
  isOpen_inter U V hU hV hnone n := by
    have hsub : {m : ℕ | some (n, m) ∉ U ∩ V} ⊆
        {m : ℕ | some (n, m) ∉ U} ∪ {m : ℕ | some (n, m) ∉ V} := fun m hm ↦ by
      simp only [Set.mem_inter_iff, not_and] at hm; exact by_cases (fun h ↦ Or.inr (hm h)) Or.inl
    exact ((hU hnone.1 n).union (hV hnone.2 n)).subset hsub
  isOpen_sUnion S hS hnone n := by
    rcases hnone with ⟨U, hUS, hUnone⟩
    exact (hS U hUS hUnone n).subset fun _ hm hU ↦ hm ⟨U, hUS, hU⟩

/-- Characterization of open sets for `seqFanTopSpace`. -/
theorem isOpen_seqFanTopSpace_iff (U : Set (Option (ℕ × ℕ))) :
    @IsOpen _ seqFanTopSpace U ↔ (none ∈ U → ∀ n : ℕ, {m : ℕ | some (n, m) ∉ U}.Finite) := Iff.rfl

/-- Countable sequential fan `SeqFan`: the one-point cone over countably many countable
discrete branches `ℕ × ℕ`, realized as a wrapper around `Option (ℕ × ℕ)`. -/
@[ext]
structure SeqFan : Type where
  /-- Underlying `Option (ℕ × ℕ)` coordinate. -/
  val : Option (ℕ × ℕ)

instance instTopologicalSpaceSeqFan : TopologicalSpace SeqFan :=
  TopologicalSpace.induced SeqFan.val seqFanTopSpace

/-- Characterization of open sets in `SeqFan`. -/
theorem isOpen_seqFan_iff (U : Set SeqFan) :
    IsOpen U ↔ (⟨none⟩ ∈ U → ∀ n : ℕ, {m : ℕ | ⟨some (n, m)⟩ ∉ U}.Finite) := by
  constructor
  · rintro ⟨V, hV, rfl⟩ hnone n; exact hV hnone n
  · intro hU; refine ⟨SeqFan.val '' U, ?_, ?_⟩
    · intro ⟨⟨x⟩, hx, hxq⟩ n; cases hxq
      have hsub : {m : ℕ | some (n, m) ∉ SeqFan.val '' U} = {m : ℕ | ⟨some (n, m)⟩ ∉ U} := by
        ext m; exact ⟨fun h hx' ↦ h ⟨⟨some (n, m)⟩, hx', rfl⟩,
          fun h ⟨⟨y⟩, hy, hyq⟩ ↦ h (by cases hyq; exact hy)⟩
      rw [hsub]; exact hU hx n
    · ext ⟨x⟩; exact ⟨fun ⟨⟨y⟩, hy, hyx⟩ ↦ by cases hyx; exact hy, fun hx ↦ ⟨⟨x⟩, hx, rfl⟩⟩

private lemma isOpen_seqFan_of_notMem {U : Set SeqFan} (h : ⟨none⟩ ∉ U) : IsOpen U :=
  (isOpen_seqFan_iff U).mpr fun hmem ↦ (h hmem).elim

private lemma isOpen_seqFan_compl_singleton_some (n m : ℕ) :
    IsOpen ({(⟨some (n, m)⟩ : SeqFan)}ᶜ : Set SeqFan) := by
  rw [isOpen_seqFan_iff]; intro _ n'
  have hsub : {m' : ℕ | (⟨some (n', m')⟩ : SeqFan) ∉
      ({(⟨some (n, m)⟩ : SeqFan)}ᶜ : Set SeqFan)} ⊆ {m} := fun m' hm' ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_not,
      SeqFan.ext_iff, Option.some.injEq, Prod.mk.injEq] at hm'
    exact hm'.2
  exact (Set.finite_singleton m).subset hsub

instance instT2SpaceSeqFan : T2Space SeqFan where
  t2 x y hxy := by
    rcases x with ⟨_ | ⟨n₁, m₁⟩⟩ <;> rcases y with ⟨_ | ⟨n₂, m₂⟩⟩
    · exact (hxy rfl).elim
    · exact ⟨{⟨some (n₂, m₂)⟩}ᶜ, {⟨some (n₂, m₂)⟩}, isOpen_seqFan_compl_singleton_some n₂ m₂,
        isOpen_seqFan_of_notMem (by simp), by simp, rfl, disjoint_compl_left⟩
    · exact ⟨{⟨some (n₁, m₁)⟩}, {⟨some (n₁, m₁)⟩}ᶜ, isOpen_seqFan_of_notMem (by simp),
        isOpen_seqFan_compl_singleton_some n₁ m₁, rfl, by simp, disjoint_compl_right⟩
    · exact ⟨{⟨some (n₁, m₁)⟩}, {⟨some (n₂, m₂)⟩}, isOpen_seqFan_of_notMem (by simp),
        isOpen_seqFan_of_notMem (by simp), rfl, rfl, Set.disjoint_singleton.mpr hxy⟩

private def seqFanBranchMap (n : ℕ) (z : OnePoint ℕ) : SeqFan :=
  z.elim ⟨none⟩ fun m ↦ ⟨some (n, m)⟩

private lemma continuous_seqFanBranchMap (n : ℕ) : Continuous (seqFanBranchMap n) := by
  rw [continuous_def]; intro U hU; rw [OnePoint.isOpen_def]
  refine ⟨fun hinf ↦ ?_, isOpen_discrete _⟩
  have hfin : {m : ℕ | ⟨some (n, m)⟩ ∉ U}.Finite := (isOpen_seqFan_iff U).mp hU hinf n
  change IsCompact {m : ℕ | ⟨some (n, m)⟩ ∉ U}; exact hfin.isCompact

instance instUCompactlyGeneratedSpaceSeqFan : UCompactlyGeneratedSpace.{0} SeqFan := by
  refine uCompactlyGeneratedSpace_of_isOpen fun U hU ↦ ?_; rw [isOpen_seqFan_iff]; intro hnone n
  let c : C(CompHaus.of (OnePoint ℕ), SeqFan) := ⟨seqFanBranchMap n, continuous_seqFanBranchMap n⟩
  have hcomp : IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' (c ⁻¹' U))ᶜ :=
    ((OnePoint.isOpen_iff_of_mem' hnone).mp (hU (CompHaus.of (OnePoint ℕ)) c)).1
  exact hcomp.finite_of_discrete

/-- The countable sequential fan viewed in `CompactlyGenerated.{0, 0}`. -/
@[expose] noncomputable def seqFanCG : CompactlyGenerated.{0, 0} := CompactlyGenerated.of SeqFan

/-- The one-point compactification `OnePoint ℕ` viewed in `CompactlyGenerated.{0, 0}`. -/
@[expose] noncomputable def onePointNatCG : CompactlyGenerated.{0, 0} :=
  CompactlyGenerated.of (OnePoint ℕ)

private def seqFanShiftFun (k : ℕ) (y : SeqFan) : SeqFan :=
  ⟨match y.val with
   | none => none
   | some (0, m) => if m < k then some (0, m) else some (0, m + 1)
   | some (n + 1, m) =>
     if n = k then match m with | 0 => some (0, k) | m' + 1 => some (k + 1, m')
     else some (n + 1, m)⟩

private def seqFanShiftInvFun (k : ℕ) (y : SeqFan) : SeqFan :=
  ⟨match y.val with
   | none => none
   | some (0, m) =>
     if m < k then some (0, m) else if m = k then some (k + 1, 0) else some (0, m - 1)
   | some (n + 1, m) => if n = k then some (k + 1, m + 1) else some (n + 1, m)⟩

private lemma seqFanShiftFun_left_inv (k : ℕ) (y : SeqFan) :
    seqFanShiftInvFun k (seqFanShiftFun k y) = y := by
  rcases y with ⟨_ | ⟨_ | n, m⟩⟩
  · rfl
  · by_cases hlt : m < k
    · simp [seqFanShiftFun, seqFanShiftInvFun, hlt]
    · have h1 : ¬ m + 1 < k := by omega
      have h2 : m + 1 ≠ k := by omega
      simp [seqFanShiftFun, seqFanShiftInvFun, hlt, h1, h2]
  · by_cases hnk : n = k
    · subst hnk; cases m <;> simp [seqFanShiftFun, seqFanShiftInvFun]
    · simp [seqFanShiftFun, seqFanShiftInvFun, hnk]

private lemma seqFanShiftFun_right_inv (k : ℕ) (y : SeqFan) :
    seqFanShiftFun k (seqFanShiftInvFun k y) = y := by
  rcases y with ⟨_ | ⟨_ | n, m⟩⟩
  · rfl
  · by_cases hlt : m < k
    · simp [seqFanShiftFun, seqFanShiftInvFun, hlt]
    · by_cases heq : m = k
      · subst heq; simp [seqFanShiftFun, seqFanShiftInvFun]
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
        have hlt' : ¬ m' < k := by omega
        simp [seqFanShiftFun, seqFanShiftInvFun, hlt, heq, hlt']
  · by_cases hnk : n = k
    · subst hnk; simp [seqFanShiftFun, seqFanShiftInvFun]
    · simp [seqFanShiftFun, seqFanShiftInvFun, hnk]

private lemma continuous_seqFanShiftFun (k : ℕ) : Continuous (seqFanShiftFun k) := by
  rw [continuous_def]; intro U hU; rw [isOpen_seqFan_iff] at hU ⊢; intro hnone n
  have hnoneU : ⟨none⟩ ∈ U := hnone
  rcases n with _ | n
  · have hsub : {m : ℕ | ⟨some (0, m)⟩ ∉ seqFanShiftFun k ⁻¹' U} ⊆
        Set.Iio k ∪ Nat.succ ⁻¹' {m' : ℕ | ⟨some (0, m')⟩ ∉ U} := fun m hm ↦ by
      by_cases hmk : m < k
      · exact Or.inl hmk
      · exact Or.inr (by simpa [seqFanShiftFun, hmk] using hm)
    exact ((Set.finite_Iio k).union ((hU hnoneU 0).preimage Nat.succ_injective.injOn)).subset hsub
  · by_cases hnk : n = k
    · subst hnk
      have hsub : {m : ℕ | ⟨some (n + 1, m)⟩ ∉ seqFanShiftFun n ⁻¹' U} ⊆
          {0} ∪ Nat.succ '' {m' : ℕ | ⟨some (n + 1, m')⟩ ∉ U} := fun m hm ↦ by
        cases m with
        | zero => exact Or.inl rfl
        | succ m' => exact Or.inr ⟨m', by simpa [seqFanShiftFun] using hm, rfl⟩
      exact ((Set.finite_singleton 0).union ((hU hnoneU (n + 1)).image Nat.succ)).subset hsub
    · have heq : {m : ℕ | ⟨some (n + 1, m)⟩ ∉ seqFanShiftFun k ⁻¹' U} =
          {m : ℕ | ⟨some (n + 1, m)⟩ ∉ U} := by ext m; simp [seqFanShiftFun, hnk]
      rw [heq]; exact hU hnoneU (n + 1)

private lemma continuous_seqFanShiftInvFun (k : ℕ) : Continuous (seqFanShiftInvFun k) := by
  rw [continuous_def]; intro U hU; rw [isOpen_seqFan_iff] at hU ⊢; intro hnone n
  have hnoneU : ⟨none⟩ ∈ U := hnone
  rcases n with _ | n
  · have hsub : {m : ℕ | ⟨some (0, m)⟩ ∉ seqFanShiftInvFun k ⁻¹' U} ⊆
        Set.Iic k ∪ Nat.succ '' {m' : ℕ | ⟨some (0, m')⟩ ∉ U} := fun m hm ↦ by
      by_cases hmk : m ≤ k
      · exact Or.inl hmk
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
        have h1 : ¬ m' + 1 < k := by omega
        have h2 : m' + 1 ≠ k := by omega
        exact Or.inr ⟨m', by simpa [seqFanShiftInvFun, h1, h2] using hm, rfl⟩
    exact ((Set.finite_Iic k).union ((hU hnoneU 0).image Nat.succ)).subset hsub
  · by_cases hnk : n = k
    · subst hnk
      have heq : {m : ℕ | ⟨some (n + 1, m)⟩ ∉ seqFanShiftInvFun n ⁻¹' U} =
          Nat.succ ⁻¹' {m' : ℕ | ⟨some (n + 1, m')⟩ ∉ U} := by ext m; simp [seqFanShiftInvFun]
      rw [heq]; exact (hU hnoneU (n + 1)).preimage Nat.succ_injective.injOn
    · have heq : {m : ℕ | ⟨some (n + 1, m)⟩ ∉ seqFanShiftInvFun k ⁻¹' U} =
          {m : ℕ | ⟨some (n + 1, m)⟩ ∉ U} := by ext m; simp [seqFanShiftInvFun, hnk]
      rw [heq]; exact hU hnoneU (n + 1)

private def seqFanShiftHomeo (k : ℕ) : SeqFan ≃ₜ SeqFan where
  toFun := seqFanShiftFun k; invFun := seqFanShiftInvFun k
  left_inv := seqFanShiftFun_left_inv k; right_inv := seqFanShiftFun_right_inv k
  continuous_toFun := continuous_seqFanShiftFun k
  continuous_invFun := continuous_seqFanShiftInvFun k

/-- Family of automorphisms `OnePoint ℕ → (seqFanCG ≅ seqFanCG)` shifting `some (k + 1, 0)` into
branch `0` at `some (0, k)` for finite `k`, and acting as the identity at `OnePoint.infty`. -/
noncomputable def seqFanShift (z : OnePoint ℕ) : seqFanCG ≅ seqFanCG :=
  z.elim (Iso.refl seqFanCG) fun k ↦ CompactlyGenerated.isoOfHomeo (seqFanShiftHomeo k)

/-- At `OnePoint.infty`, `seqFanShift` is the identity isomorphism on `seqFanCG`. -/
@[simp] theorem seqFanShift_infty : seqFanShift OnePoint.infty = Iso.refl seqFanCG := by rfl

/-- At `OnePoint.some k`, `(seqFanShift (OnePoint.some k)).hom` fixes `⟨none⟩`. -/
@[simp] theorem seqFanShift_some_hom_none (k : ℕ) :
    (seqFanShift (OnePoint.some k)).hom ⟨none⟩ = ⟨none⟩ := by rfl

/-- At `OnePoint.some k`, `(seqFanShift (OnePoint.some k)).hom` fixes `⟨some (0, m)⟩` when `m < k`.
-/
theorem seqFanShift_some_hom_zero_lt {k m : ℕ} (hm : m < k) :
    (seqFanShift (OnePoint.some k)).hom ⟨some (0, m)⟩ = ⟨some (0, m)⟩ := by
  change seqFanShiftFun k ⟨some (0, m)⟩ = ⟨some (0, m)⟩; simp [seqFanShiftFun, hm]

/-- At `OnePoint.some k`, `(seqFanShift (OnePoint.some k)).hom` shifts `⟨some (0, m)⟩` to
`⟨some (0, m + 1)⟩` when `k ≤ m`. -/
theorem seqFanShift_some_hom_zero_le {k m : ℕ} (hm : k ≤ m) :
    (seqFanShift (OnePoint.some k)).hom ⟨some (0, m)⟩ = ⟨some (0, m + 1)⟩ := by
  change seqFanShiftFun k ⟨some (0, m)⟩ = ⟨some (0, m + 1)⟩
  simp [seqFanShiftFun, not_lt.mpr hm]

/-- At `OnePoint.some k`, `(seqFanShift (OnePoint.some k)).hom` maps `⟨some (k + 1, 0)⟩` to
`⟨some (0, k)⟩`. -/
@[simp] theorem seqFanShift_some_hom_succ_zero (k : ℕ) :
    (seqFanShift (OnePoint.some k)).hom ⟨some (k + 1, 0)⟩ = ⟨some (0, k)⟩ := by
  change seqFanShiftFun k ⟨some (k + 1, 0)⟩ = ⟨some (0, k)⟩; simp [seqFanShiftFun]

/-- At `OnePoint.some k`, `(seqFanShift (OnePoint.some k)).hom` maps `⟨some (k + 1, m + 1)⟩` to
`⟨some (k + 1, m)⟩`. -/
@[simp] theorem seqFanShift_some_hom_succ_succ (k m : ℕ) :
    (seqFanShift (OnePoint.some k)).hom ⟨some (k + 1, m + 1)⟩ = ⟨some (k + 1, m)⟩ := by
  change seqFanShiftFun k ⟨some (k + 1, m + 1)⟩ = ⟨some (k + 1, m)⟩; simp [seqFanShiftFun]

/-- At `OnePoint.some k`, `(seqFanShift (OnePoint.some k)).hom` fixes `⟨some (n, m)⟩` on all
branches `n ≠ 0` with `n ≠ k + 1`. -/
theorem seqFanShift_some_hom_other {k n : ℕ} (m : ℕ) (hn0 : n ≠ 0) (hnk : n ≠ k + 1) :
    (seqFanShift (OnePoint.some k)).hom ⟨some (n, m)⟩ = ⟨some (n, m)⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨n', rfl⟩
  change seqFanShiftFun k ⟨some (n' + 1, m)⟩ = ⟨some (n' + 1, m)⟩
  simp [seqFanShiftFun, show n' ≠ k by omega]

private def seqFanShiftEval (p : SeqFan × OnePoint ℕ) : SeqFan :=
  p.2.elim p.1 fun k ↦ seqFanShiftFun k p.1

private lemma continuous_seqFanShiftEval : Continuous seqFanShiftEval := by
  rw [continuous_def]; intro U hU; rw [isOpen_prod_iff]; intro y₀ z₀ hyz
  induction z₀ using OnePoint.rec with
  | infty =>
    have hy₀ : y₀ ∈ U := hyz
    rcases y₀ with ⟨_ | ⟨n, m⟩⟩
    · have hfin : ∀ r : ℕ, {j : ℕ | ⟨some (r, j)⟩ ∉ U}.Finite := (isOpen_seqFan_iff U).mp hU hy₀
      choose B hB using fun r ↦ (hfin r).bddAbove
      let M : ℕ → ℕ := fun r ↦ B r + 1
      have hM : ∀ r j, M r ≤ j → ⟨some (r, j)⟩ ∈ U := fun r j hj ↦ by
        by_contra hnot; have hle := hB r hnot; change B r + 1 ≤ j at hj; omega
      let V : Set SeqFan :=
        {y | match y.val with
          | none => True | some (0, _) => y ∈ U | some (r + 1, j) => M (r + 1) + 1 ≤ j}
      let W : Set (OnePoint ℕ) := (((↑) : ℕ → OnePoint ℕ) '' Set.Iio (M 0))ᶜ
      refine ⟨V, W, ?_, OnePoint.isOpen_compl_image_coe.mpr
          ⟨isClosed_discrete _, (Set.finite_Iio (M 0)).isCompact⟩,
          trivial, OnePoint.infty_notMem_image_coe, ?_⟩
      · rw [isOpen_seqFan_iff]; intro _ r; rcases r with _ | r
        · exact hfin 0
        · have heqV : {j : ℕ | (⟨some (r + 1, j)⟩ : SeqFan) ∉ V} = Set.Iio (M (r + 1) + 1) := by
            ext j; simp [V]
          rw [heqV]; exact Set.finite_Iio _
      · rintro ⟨y, z⟩ ⟨hyV, hzW⟩
        induction z using OnePoint.rec with
        | infty =>
          change y ∈ U; rcases y with ⟨_ | ⟨_ | r, j⟩⟩
          · exact hy₀
          · exact hyV
          · exact hM (r + 1) j (by change M (r + 1) + 1 ≤ j at hyV; omega)
        | coe k =>
          have hk : M 0 ≤ k := by by_contra hlt; exact hzW ⟨k, not_le.mp hlt, rfl⟩
          change seqFanShiftFun k y ∈ U; rcases y with ⟨_ | ⟨_ | r, j⟩⟩
          · exact hy₀
          · dsimp only [seqFanShiftFun]; by_cases hjk : j < k
            · simp only [hjk, ↓reduceIte]; exact hyV
            · simp only [hjk, ↓reduceIte]; exact hM 0 (j + 1) (by omega)
          · change M (r + 1) + 1 ≤ j at hyV; dsimp only [seqFanShiftFun]
            by_cases hrk : r = k
            · subst hrk
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
              simp only [↓reduceIte]; exact hM (r + 1) j' (by omega)
            · simp only [hrk, ↓reduceIte]; exact hM (r + 1) j (by omega)
    · let K := max n m + 1
      let W : Set (OnePoint ℕ) := (((↑) : ℕ → OnePoint ℕ) '' Set.Iio K)ᶜ
      refine ⟨{⟨some (n, m)⟩}, W, isOpen_seqFan_of_notMem (by simp),
        OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete _, (Set.finite_Iio K).isCompact⟩,
        rfl, OnePoint.infty_notMem_image_coe, ?_⟩
      rintro ⟨y, z⟩ ⟨hyV, hzW⟩; rcases hyV with rfl
      induction z using OnePoint.rec with
      | infty => exact hy₀
      | coe k =>
        have hk : max n m < k := by
          by_contra hle; exact hzW ⟨k, Nat.lt_succ_of_le (not_lt.mp hle), rfl⟩
        change seqFanShiftFun k ⟨some (n, m)⟩ ∈ U; rcases n with _ | n'
        · have hmk : m < k := lt_of_le_of_lt (le_max_right _ _) hk
          simpa [seqFanShiftFun, hmk] using hy₀
        · have hnk : n' ≠ k := by have : n' + 1 < k := lt_of_le_of_lt (le_max_left _ _) hk; omega
          simpa [seqFanShiftFun, hnk] using hy₀
  | coe k =>
    refine ⟨seqFanShiftFun k ⁻¹' U, {OnePoint.some k},
      (seqFanShiftHomeo k).continuous.isOpen_preimage U hU,
      by simpa using OnePoint.isOpen_image_coe.mpr (isOpen_discrete {k}), hyz, rfl, ?_⟩
    rintro ⟨_, _⟩ ⟨hy, rfl⟩; exact hy

private lemma continuous_seqFanShift_eval :
    Continuous (fun p : seqFanCG × onePointNatCG ↦ (seqFanShift p.2).hom p.1) := by
  change Continuous (fun p : SeqFan × OnePoint ℕ ↦ ((seqFanShift p.2).hom p.1 : SeqFan))
  have heq : (fun p : SeqFan × OnePoint ℕ ↦ ((seqFanShift p.2).hom p.1 : SeqFan)) =
      seqFanShiftEval := by ext ⟨_, z⟩; cases z using OnePoint.rec <;> rfl
  rw [heq]; exact continuous_seqFanShiftEval

private noncomputable def cgProdIso (A B : CompactlyGenerated.{u, w})
    [UCompactlyGeneratedSpace.{u} (A × B)] :
    CompactlyGenerated.of.{u, w} (A × B : Type w) ≅ A ⊗ B where
  hom := CartesianMonoidalCategory.lift
    (CompactlyGenerated.ofHom (X := (A × B : Type w)) ⟨Prod.fst, continuous_fst⟩)
    (CompactlyGenerated.ofHom (X := (A × B : Type w)) ⟨Prod.snd, continuous_snd⟩)
  inv := CompactlyGenerated.ofHom (Y := (A × B : Type w))
    ⟨fun p ↦ (CartesianMonoidalCategory.fst A B p, CartesianMonoidalCategory.snd A B p),
      (CartesianMonoidalCategory.fst A B).hom.hom.continuous.prodMk
        (CartesianMonoidalCategory.snd A B).hom.hom.continuous⟩
  hom_inv_id := by
    let p₁ : CompactlyGenerated.of.{u, w} (A × B : Type w) ⟶ A :=
      CompactlyGenerated.ofHom (X := (A × B : Type w)) ⟨Prod.fst, continuous_fst⟩
    let p₂ : CompactlyGenerated.of.{u, w} (A × B : Type w) ⟶ B :=
      CompactlyGenerated.ofHom (X := (A × B : Type w)) ⟨Prod.snd, continuous_snd⟩
    apply InducedCategory.hom_ext; apply TopCat.ext; intro p; apply Prod.ext
    · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst p₁ p₂) p
    · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd p₁ p₂) p
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]; rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]; rfl

private lemma constGlobalCG_pair_comp_cgProdIso {A B : CompactlyGenerated.{u, w}}
    [UCompactlyGeneratedSpace.{u} (A × B)] (a : A) (b : B) :
    constGlobalCG.{u, w} (Z := CompactlyGenerated.of.{u, w} (A × B : Type w)) (a, b) ≫
        (cgProdIso A B).hom =
      constGlobalCG.{u, w} a ≫
        CartesianMonoidalCategory.lift (𝟙 A)
          (CartesianMonoidalCategory.toUnit A ≫ constGlobalCG.{u, w} b) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, cgProdIso]
    simp only [CartesianMonoidalCategory.lift_fst, Category.assoc, Category.comp_id]; rfl
  · rw [Category.assoc, cgProdIso]; simp only [CartesianMonoidalCategory.lift_snd, Category.assoc]
    have hunit : constGlobalCG.{u, w} a ≫ CartesianMonoidalCategory.toUnit A =
        𝟙 (𝟙_ CompactlyGenerated.{u, w}) := CartesianMonoidalCategory.toUnit_unique _ _
    rw [← Category.assoc (constGlobalCG.{u, w} a), hunit, Category.id_comp]; rfl

private lemma uncurry'_constGlobalCG_eq_cgProdIso {A B D : CompactlyGenerated.{u, w}}
    [UCompactlyGeneratedSpace.{u} (A × B)] (f : B ⟶ (ihom A).obj D) (b : B) (a : A) :
    (MonoidalClosed.uncurry' (constGlobalCG.{u, w} b ≫ f)) a =
      ((cgProdIso A B).hom ≫ MonoidalClosed.uncurry f) (a, b) := by
  have hlift : (ρ_ A).inv ≫ A ◁ constGlobalCG.{u, w} b =
      CartesianMonoidalCategory.lift (𝟙 A)
        (CartesianMonoidalCategory.toUnit A ≫ constGlobalCG.{u, w} b) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hun : MonoidalClosed.uncurry' (constGlobalCG.{u, w} b ≫ f) =
      CartesianMonoidalCategory.lift (𝟙 A)
          (CartesianMonoidalCategory.toUnit A ≫ constGlobalCG.{u, w} b) ≫
        MonoidalClosed.uncurry f := by
    dsimp only [MonoidalClosed.uncurry']
    rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, hlift]
  rw [hun]
  have hpt : constGlobalCG.{u, w} a ≫
      CartesianMonoidalCategory.lift (𝟙 A)
        (CartesianMonoidalCategory.toUnit A ≫ constGlobalCG.{u, w} b) ≫ MonoidalClosed.uncurry f =
      constGlobalCG.{u, w} (Z := CompactlyGenerated.of.{u, w} (A × B : Type w)) (a, b) ≫
        (cgProdIso A B).hom ≫ MonoidalClosed.uncurry f := by
    rw [← Category.assoc, ← constGlobalCG_pair_comp_cgProdIso, Category.assoc]
  exact congrArg (fun φ : (𝟙_ CompactlyGenerated.{u, w}) ⟶ D ↦ φ unitPtCG.{u, w}) hpt

local instance instUCompactlyGeneratedSpaceSeqFanOnePoint :
    UCompactlyGeneratedSpace.{0} (seqFanCG × onePointNatCG) :=
  Topology.uCompactlyGeneratedSpace_prod_of_compactSpace_right (OnePoint ℕ)

private noncomputable def seqFanShiftHom :
    CompactlyGenerated.of.{0, 0} (seqFanCG × onePointNatCG) ⟶ seqFanCG :=
  CompactlyGenerated.ofHom
    ⟨fun p : seqFanCG × onePointNatCG ↦ (seqFanShift p.2).hom p.1, continuous_seqFanShift_eval⟩

private noncomputable def seqFanUncurry : seqFanCG ⊗ onePointNatCG ⟶ seqFanCG :=
  (cgProdIso seqFanCG onePointNatCG).inv ≫ seqFanShiftHom

/-- Family morphism `onePointNatCG ⟶ \bHom(seqFanCG, seqFanCG)` whose evaluation at every global
point is an isomorphism (`seqFanShift`), yet whose pointwise inverse family fails to be continuous.
-/
noncomputable def seqFanFam : onePointNatCG ⟶ (ihom seqFanCG).obj seqFanCG :=
  MonoidalClosed.curry seqFanUncurry

private lemma uncurry'_constGlobalCG_seqFan_apply
    (f : onePointNatCG ⟶ (ihom seqFanCG).obj seqFanCG) (z : onePointNatCG) (y : seqFanCG) :
    (MonoidalClosed.uncurry' (constGlobalCG.{0, 0} z ≫ f)) y =
      ((cgProdIso seqFanCG onePointNatCG).hom ≫ MonoidalClosed.uncurry f) (y, z) :=
  uncurry'_constGlobalCG_eq_cgProdIso f z y

private lemma uncurry'_constGlobalCG_seqFanFam (z : OnePoint ℕ) :
    MonoidalClosed.uncurry' (constGlobalCG.{0, 0} (Z := onePointNatCG) z ≫ seqFanFam) =
      (seqFanShift z).hom := by
  apply InducedCategory.hom_ext; apply TopCat.ext; intro y
  refine (uncurry'_constGlobalCG_seqFan_apply seqFanFam z y).trans ?_
  dsimp only [seqFanFam, seqFanUncurry]
  rw [MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]; rfl

/-- Every global point `p : 𝟙_ CompactlyGenerated.{0, 0} ⟶ onePointNatCG` pulls `seqFanFam` back
to `(seqFanShift (p t)).hom` for any `t : 𝟙_ CompactlyGenerated.{0, 0}`. -/
theorem uncurry'_comp_seqFanFam (p : (𝟙_ CompactlyGenerated.{0, 0}) ⟶ onePointNatCG)
    (t : 𝟙_ CompactlyGenerated.{0, 0}) :
    MonoidalClosed.uncurry' (p ≫ seqFanFam) = (seqFanShift (p t)).hom := by
  rw [eq_constGlobalCG p, unitCG_eq_unitPt t]; exact uncurry'_constGlobalCG_seqFanFam _

/-- Every global point of `seqFanFam` uncurries to an isomorphism of `seqFanCG`. -/
theorem isIso_uncurry'_comp_seqFanFam (p : (𝟙_ CompactlyGenerated.{0, 0}) ⟶ onePointNatCG) :
    IsIso (MonoidalClosed.uncurry' (p ≫ seqFanFam)) := by
  rw [uncurry'_comp_seqFanFam p unitPtCG.{0, 0}]; infer_instance

/-- Negative counterexample to Sentence 2 of `Remark \label{Rem-thm4}` (`main.tex:736`):
although every global point of `seqFanFam` uncurries to an isomorphism in
`CompactlyGenerated.{0, 0}`, there is no morphism `ζInv : onePointNatCG ⟶ \bHom(seqFanCG, seqFanCG)`
whose global points are right inverses to those of `seqFanFam`. -/
theorem no_inv_seqFanFam :
    ¬ ∃ ζInv : onePointNatCG ⟶ (ihom seqFanCG).obj seqFanCG,
      ∀ p : (𝟙_ CompactlyGenerated.{0, 0}) ⟶ onePointNatCG,
        MonoidalClosed.uncurry' (p ≫ seqFanFam) ≫ MonoidalClosed.uncurry' (p ≫ ζInv) =
          𝟙 seqFanCG := by
  rintro ⟨ζInv, hinv⟩
  let gInv : CompactlyGenerated.of.{0, 0} (seqFanCG × onePointNatCG) ⟶ seqFanCG :=
    (cgProdIso seqFanCG onePointNatCG).hom ≫ MonoidalClosed.uncurry ζInv
  let gFun : SeqFan × OnePoint ℕ → SeqFan := gInv
  have hinfty : gFun (⟨none⟩, OnePoint.infty) = ⟨none⟩ := by
    have h1 := hinv (constGlobalCG.{0, 0} (Z := onePointNatCG) OnePoint.infty)
    rw [uncurry'_constGlobalCG_seqFanFam, seqFanShift_infty, Iso.refl_hom, Category.id_comp] at h1
    exact (uncurry'_constGlobalCG_seqFan_apply ζInv OnePoint.infty ⟨none⟩).symm.trans
      (congrArg (fun φ : seqFanCG ⟶ seqFanCG ↦ φ (⟨none⟩ : SeqFan)) h1)
  have hshift_k : ∀ k : ℕ, gFun (⟨some (0, k)⟩, OnePoint.some k) = ⟨some (k + 1, 0)⟩ := fun k ↦ by
    have hk := hinv (constGlobalCG.{0, 0} (Z := onePointNatCG) (OnePoint.some k))
    rw [uncurry'_constGlobalCG_seqFanFam] at hk
    have hval := congrArg (fun φ : seqFanCG ⟶ seqFanCG ↦ φ (⟨some (k + 1, 0)⟩ : SeqFan)) hk
    change (MonoidalClosed.uncurry' (constGlobalCG.{0, 0} (Z := onePointNatCG)
      (OnePoint.some k) ≫ ζInv)) ((seqFanShift (OnePoint.some k)).hom ⟨some (k + 1, 0)⟩) =
        ⟨some (k + 1, 0)⟩ at hval
    rw [seqFanShift_some_hom_succ_zero] at hval
    exact (uncurry'_constGlobalCG_seqFan_apply ζInv (OnePoint.some k) ⟨some (0, k)⟩).symm.trans hval
  let U₀ : Set SeqFan :=
    {y | match y.val with
      | none => True | some (0, _) => True | some (_ + 1, 0) => False | some (_ + 1, _ + 1) => True}
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_seqFan_iff]; intro _ n; rcases n with _ | n
    · simp [U₀]
    · have heq : {m : ℕ | (⟨some (n + 1, m)⟩ : SeqFan) ∉ U₀} = {0} := by
        ext m; cases m <;> simp [U₀]
      rw [heq]; exact Set.finite_singleton 0
  have hmem0 : (⟨none⟩, OnePoint.infty) ∈ gFun ⁻¹' U₀ := by rw [Set.mem_preimage, hinfty]; trivial
  rcases isOpen_prod_iff.mp (hU₀_open.preimage gInv.hom.hom.continuous) (⟨none⟩ : SeqFan)
      OnePoint.infty hmem0 with ⟨V, W, hV_open, hW_open, hV_none, hW_inf, hVW⟩
  have hV_fin : {k : ℕ | ⟨some (0, k)⟩ ∉ V}.Finite := (isOpen_seqFan_iff V).mp hV_open hV_none 0
  have hW_fin : {k : ℕ | OnePoint.some k ∉ W}.Finite :=
    ((OnePoint.isOpen_iff_of_mem' hW_inf).mp hW_open).1.finite_of_discrete
  rcases (hV_fin.union hW_fin).bddAbove with ⟨B, hB⟩
  have hkV : ⟨some (0, B + 1)⟩ ∈ V := by by_contra h; have := hB (Or.inl h); omega
  have hkW : OnePoint.some (B + 1) ∈ W := by by_contra h; have := hB (Or.inr h); omega
  have hmemk : gFun (⟨some (0, B + 1)⟩, OnePoint.some (B + 1)) ∈ U₀ := hVW ⟨hkV, hkW⟩
  rw [hshift_k (B + 1)] at hmemk; exact hmemk

private lemma uncurry'_constGlobalCG_apply {X Y Z : CompactlyGenerated.{u, w}}
    (f : Z ⟶ (ihom X).obj Y) (z : Z) (x : X) :
    (MonoidalClosed.uncurry' (constGlobalCG.{u, w} z ≫ f)) x =
      (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
        (Y := ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) X Y) (f z)) x := by
  let e := CompactlyGenerated.equivGeneratedByTopCat.{u, w}.symm
  let instM : e.inverse.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.inverse
  let adj := e.symm.toAdjunction
  let H := adj.toEquivalence
  have hun := MonoidalClosed.ofEquiv_uncurry_def e.inverse adj (constGlobalCG.{u, w} z ≫ f)
  let p : (X ⊗ 𝟙_ CompactlyGenerated.{u, w} : CompactlyGenerated.{u, w}) := (ρ_ X).inv x
  let compIso := (Iso.compInverseIso (H := H)
    (Functor.Monoidal.commTensorLeft e.inverse X)).inv.app (𝟙_ CompactlyGenerated.{u, w})
  let q : (H.inverse.obj (e.inverse.obj X ⊗ e.inverse.obj (𝟙_ CompactlyGenerated.{u, w}))).toTop :=
    compIso p
  have hcomp_eq : compIso =
      H.unitIso.hom.app (X ⊗ 𝟙_ CompactlyGenerated.{u, w}) ≫
        H.inverse.map (Functor.OplaxMonoidal.δ e.inverse X (𝟙_ CompactlyGenerated.{u, w})) :=
    (Iso.compInverseIso_inv_app (H := H)
      (Functor.Monoidal.commTensorLeft e.inverse X) (𝟙_ CompactlyGenerated.{u, w})).trans
      (by simp)
  have hfst_map :
      compIso ≫ H.inverse.map (CartesianMonoidalCategory.fst (e.inverse.obj X)
          (e.inverse.obj (𝟙_ CompactlyGenerated.{u, w}))) =
        CartesianMonoidalCategory.fst X (𝟙_ CompactlyGenerated.{u, w}) ≫ H.unitIso.hom.app X := by
    refine (congrArg (· ≫ H.inverse.map _) hcomp_eq).trans ((Category.assoc _ _ _).trans ?_)
    have h1 : H.inverse.map (Functor.OplaxMonoidal.δ e.inverse X (𝟙_ CompactlyGenerated.{u, w})) ≫
        H.inverse.map (CartesianMonoidalCategory.fst (e.inverse.obj X)
          (e.inverse.obj (𝟙_ CompactlyGenerated.{u, w}))) =
        H.inverse.map (e.inverse.map
          (CartesianMonoidalCategory.fst X (𝟙_ CompactlyGenerated.{u, w}))) := by
      refine (Functor.map_comp H.inverse _ _).symm.trans (congrArg H.inverse.map ?_)
      rw [Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory,
        CartesianMonoidalCategory.prodComparison_fst]
    exact (congrArg (H.unitIso.hom.app _ ≫ ·) h1).trans
      (H.unitIso.hom.naturality
        (CartesianMonoidalCategory.fst X (𝟙_ CompactlyGenerated.{u, w}))).symm
  have hunitX : ∀ x₀ : X, (H.unitIso.hom.app X) x₀ = x₀ := fun x₀ ↦
    (congrArg (fun φ : X ⟶ H.inverse.obj (H.functor.obj X) ↦ φ x₀)
      (Adjunction.toEquivalence_unitIso_hom_app adj X)).trans rfl
  let q' : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K)
      (e.inverse.obj X × e.inverse.obj (𝟙_ CompactlyGenerated.{u, w})) := q
  have hq1 : (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) q').1 = x := by
    have hq_fst : (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) q').1 =
        (compIso ≫ H.inverse.map (CartesianMonoidalCategory.fst (e.inverse.obj X)
          (e.inverse.obj (𝟙_ CompactlyGenerated.{u, w})))) p :=
      (GeneratedByTopCat.fst_hom_apply (e.inverse.obj X)
        (e.inverse.obj (𝟙_ CompactlyGenerated.{u, w})) q').symm
    rw [hq_fst, hfst_map]
    exact (hunitX ((CartesianMonoidalCategory.fst X (𝟙_ CompactlyGenerated.{u, w})) p)).trans
      (congrArg (fun φ : X ⟶ X ↦ φ x) (CartesianMonoidalCategory.rightUnitor_inv_fst X))
  have hcounit₁ : adj.counit.app ((ihom (e.inverse.obj X)).obj (H.symm.inverse.obj Y)) =
      𝟙 ((ihom (e.inverse.obj X)).obj (H.symm.inverse.obj Y)) := by
    rw [Equivalence.toAdjunction_counit, Equivalence.symm_counit]; rfl
  have hcounit₂ : H.symm.toAdjunction.counit.app Y = 𝟙 Y := by
    rw [Equivalence.toAdjunction_counit, Equivalence.symm_counit]
    have hid : 𝟙 ((H.functor ⋙ H.inverse).obj Y) = H.unitIso.hom.app Y :=
      ((Adjunction.toEquivalence_unitIso_hom_app adj Y).trans rfl).symm
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ H.unitIso.inv.app Y) hid).trans (H.unitIso.hom_inv_id_app Y))
  have hinner : (adj.homEquiv (𝟙_ CompactlyGenerated.{u, w})
      ((ihom (e.inverse.obj X)).obj (H.symm.inverse.obj Y))).symm (constGlobalCG.{u, w} z ≫ f) =
      e.inverse.map (constGlobalCG.{u, w} z ≫ f) := by
    refine (Adjunction.homEquiv_counit _ _ _ _).trans ?_
    exact (congrArg (e.inverse.map (constGlobalCG.{u, w} z ≫ f) ≫ ·) hcounit₁).trans
      (Category.comp_id _)
  have houter : (H.symm.toAdjunction.homEquiv
      ((e.inverse ⋙ tensorLeft (e.inverse.obj X)).obj (𝟙_ CompactlyGenerated.{u, w})) Y).symm
        (MonoidalClosed.uncurry (e.inverse.map (constGlobalCG.{u, w} z ≫ f))) =
      H.inverse.map (MonoidalClosed.uncurry (e.inverse.map (constGlobalCG.{u, w} z ≫ f))) :=
    (Adjunction.homEquiv_counit _ _ _ _).trans
      ((congrArg (_ ≫ ·) hcounit₂).trans (Category.comp_id _))
  have hunc_eq : MonoidalClosed.uncurry (constGlobalCG.{u, w} z ≫ f) = compIso ≫
      H.inverse.map (MonoidalClosed.uncurry (e.inverse.map (constGlobalCG.{u, w} z ≫ f))) :=
    hun.trans (congrArg (compIso ≫ ·)
      ((congrArg (fun g ↦ (H.symm.toAdjunction.homEquiv _ Y).symm (MonoidalClosed.uncurry g))
        hinner).trans houter))
  have hval : (MonoidalClosed.uncurry' (constGlobalCG.{u, w} z ≫ f)) x =
      (MonoidalClosed.uncurry (e.inverse.map (constGlobalCG.{u, w} z ≫ f))).hom q' :=
    congrArg (fun φ : (X ⊗ 𝟙_ CompactlyGenerated.{u, w}) ⟶ Y ↦ φ p) hunc_eq
  have hunc : (MonoidalClosed.uncurry (e.inverse.map (constGlobalCG.{u, w} z ≫ f))).hom q' =
      (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
        (Y := ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) X Y)
        ((e.inverse.map (constGlobalCG.{u, w} z ≫ f)).hom
          (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) q').2))
        (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) q').1 := rfl
  rw [hval, hunc, hq1]; rfl

/-- Sharp positive version of Sentence 2 of `Remark \label{Rem-thm4}` (`main.tex:736`):
when `Y : CompactlyGenerated.{u, w}` is compact Hausdorff (`[CompactSpace Y] [T2Space Y]`), any
morphism `ζ : Z ⟶ \bHom(Y, Y)` whose global points uncurry to isomorphisms admits a global
pointwise-inverse morphism `ζInv : Z ⟶ \bHom(Y, Y)`. -/
theorem exists_inv_hom_of_compact_t2 {Y Z : CompactlyGenerated.{u, w}}
    [CompactSpace Y] [T2Space Y] (ζ : Z ⟶ (ihom Y).obj Y)
    (hζ : ∀ p : (𝟙_ CompactlyGenerated.{u, w}) ⟶ Z, IsIso (MonoidalClosed.uncurry' (p ≫ ζ))) :
    ∃ ζInv : Z ⟶ (ihom Y).obj Y,
      ∀ p : (𝟙_ CompactlyGenerated.{u, w}) ⟶ Z,
        MonoidalClosed.uncurry' (p ≫ ζ) ≫ MonoidalClosed.uncurry' (p ≫ ζInv) = 𝟙 Y ∧
        MonoidalClosed.uncurry' (p ≫ ζInv) ≫ MonoidalClosed.uncurry' (p ≫ ζ) = 𝟙 Y := by
  let isoZ : ∀ z : Z, Y ≃ₜ Y := fun z ↦ CompactlyGenerated.homeoOfIso
    (@asIso _ _ _ _ (MonoidalClosed.uncurry' (constGlobalCG.{u, w} z ≫ ζ))
      (hζ (constGlobalCG.{u, w} z)))
  let invMap : Z → WithGeneratedByTopology (fun M : CompHaus.{u} ↦ M)
      (ContinuousMapGeneratedBy (fun M : CompHaus.{u} ↦ M) Y Y) := fun z ↦
    (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M)).symm
      (ContinuousMap.toContinuousMapGeneratedByCompHaus.{u, w, w}
        ⟨(isoZ z).symm, (isoZ z).symm.continuous⟩)
  have hinv_cont : Continuous invMap := by
    refine continuous_from_uCompactlyGeneratedSpace invMap fun K c ↦ ?_
    have : IsGeneratedBy (fun M : CompHaus.{u} ↦ M) K := inferInstance
    have : UCompactlyGeneratedSpace.{u} (Y × K) := uCompactlyGeneratedSpace_prod_compHaus_right K
    have : IsGeneratedBy (fun M : CompHaus.{u} ↦ M) (Y × K) :=
      (isGeneratedBy_compHaus_iff _).mpr inferInstance
    let ζc : C(K, WithGeneratedByTopology (fun M : CompHaus.{u} ↦ M)
        (ContinuousMapGeneratedBy (fun M : CompHaus.{u} ↦ M) Y Y)) :=
      ⟨ζ.hom.hom ∘ c, ζ.hom.hom.continuous.comp c.continuous⟩
    let evK : C(WithGeneratedByTopology (fun M : CompHaus.{u} ↦ M) (Y × K), Y) :=
      (ContinuousMap.generatedByCurryEquiv (X := fun M : CompHaus.{u} ↦ M)).symm ζc
    have hF_cont : Continuous (fun p : Y × K ↦ (isoZ (c p.2) p.1, p.2)) := by
      refine Continuous.prodMk ?_ continuous_snd
      have heq : (fun p : Y × K ↦ isoZ (c p.2) p.1) = evK ∘ (WithGeneratedByTopology.equiv
          (X := fun M : CompHaus.{u} ↦ M) (Y := Y × K)).symm := by
        ext ⟨y, k⟩
        change (MonoidalClosed.uncurry' (constGlobalCG.{u, w} (c k) ≫ ζ)) y =
          evK (WithGeneratedByTopology.equiv.symm (y, k))
        rw [uncurry'_constGlobalCG_apply]; dsimp only [evK]
        rw [ContinuousMap.generatedByCurryEquiv_symm_apply]; rfl
      rw [heq]
      exact evK.continuous.comp
        (IsGeneratedBy.homeomorph (X := fun M : CompHaus.{u} ↦ M) (Y := Y × K)).symm.continuous
    let Fequiv : Y × K ≃ Y × K :=
      { toFun := fun p ↦ (isoZ (c p.2) p.1, p.2), invFun := fun p ↦ ((isoZ (c p.2)).symm p.1, p.2),
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hG_cont : Continuous (fun p : Y × K ↦ (isoZ (c p.2)).symm p.1) :=
      continuous_fst.comp (hF_cont.continuous_symm_of_equiv_compact_to_t2 (f := Fequiv))
    let curried := (ContinuousMap.generatedByCurryEquiv (X := fun M : CompHaus.{u} ↦ M))
      ⟨(fun p : Y × K ↦ (isoZ (c p.2)).symm p.1) ∘
        WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M),
        hG_cont.comp WithGeneratedByTopology.continuous_equiv⟩
    have heq : invMap ∘ c = curried := by
      ext k; apply (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M)).injective; ext y
      change (isoZ (c k)).symm y =
        (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M) (curried k)) y
      rw [ContinuousMap.generatedByCurryEquiv_apply_apply]; rfl
    rw [heq]; exact curried.continuous
  let ζInv : Z ⟶ (ihom Y).obj Y := CompactlyGenerated.ofHom ⟨invMap, hinv_cont⟩
  have hinv_pt : ∀ z y,
      (MonoidalClosed.uncurry' (constGlobalCG.{u, w} z ≫ ζInv)) y = (isoZ z).symm y :=
    fun z y ↦ by rw [uncurry'_constGlobalCG_apply]; rfl
  refine ⟨ζInv, fun p ↦ ?_⟩
  rw [eq_constGlobalCG p]; let z := p unitPtCG.{u, w}
  constructor
  · apply InducedCategory.hom_ext; apply TopCat.ext; intro y
    change (MonoidalClosed.uncurry' (constGlobalCG.{u, w} z ≫ ζInv)) ((isoZ z) y) = y
    rw [hinv_pt]; exact (isoZ z).symm_apply_apply y
  · apply InducedCategory.hom_ext; apply TopCat.ext; intro y
    change (isoZ z) ((MonoidalClosed.uncurry' (constGlobalCG.{u, w} z ≫ ζInv)) y) = y
    rw [hinv_pt]; exact (isoZ z).apply_symm_apply y

end RemarkFourFour

end Papers.arxiv_2402_19077
