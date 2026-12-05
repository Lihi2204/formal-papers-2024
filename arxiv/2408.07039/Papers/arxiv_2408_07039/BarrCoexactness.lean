module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abbadini, Dirk Hofmann,
   "Barr-coexactness for metric compact Hausdorff spaces", arXiv:2408.07039,
   https://arxiv.org/abs/2408.07039, DOI: https://doi.org/10.70930/tac/9suljz7r. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07039.Defs
public import Papers.arxiv_2408_07039.CategoryStructure
public import Papers.arxiv_2408_07039.QuotientSubmetric
public import Papers.arxiv_2408_07039.Pushouts
public import Papers.arxiv_2408_07039.Coregularity
public import Papers.arxiv_2408_07039.IdempotentRelation
public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian

/-!
# Barr-Coexactness for Separated Metric Compact Hausdorff Spaces

This module formalizes Section 5 of Abbadini–Hofmann (*Barr-coexactness for metric compact
Hausdorff spaces*, arXiv:2408.07039) under standard Lean axioms (building on Lemma 5.13 and
Remark 5.14 in `IdempotentRelation.lean` and Example 5.17 in `BarrExactTransfer.lean`):

* **Binary corelations and binary continuous submetrics**: `BinaryCorelation`, `BinarySubmetric`,
  and their reflexivity, symmetry, transitivity, equivalence, and effectiveness predicates.
* **Lemma 5.4 (`l:refl`) & Remark 5.5 (`r:reflexive-is-emb`)**: characterization of reflexive
  binary continuous submetrics (`BinarySubmetric.isReflexive_iff`,
  `BinarySubmetric.dist_same_of_isReflexive`).
* **Lemma 5.6 (`l:symm`)**: characterization of symmetric binary continuous submetrics
  (`BinarySubmetric.isSymmetric_iff`).
* **Lemma 5.7 (`l:transitive`)**: characterization of transitive reflexive binary continuous
  submetrics (`BinarySubmetric.isTransitive_iff_of_isReflexive`).
* **Theorem 5.8 (`t:equivalence`)**: characterization of equivalence continuous submetrics
  (`BinarySubmetric.isEquivalence_iff`).
* **Remark 5.9**: `MetCHSepᵒᵖ` is not Mal'tsev (`exists_reflexive_not_symmetric_binarySubmetric`).
* **Lemma 5.11 (`l:cokernel-inclusion`)**: kernel metric of the pushout of a closed subspace
  embedding along itself (`kernelMetric_pushout_closedSubspaceIncl_eq`).
* **Lemma 5.12 (`l:effective-char`)**: characterization of effective equivalence continuous
  submetrics (`BinarySubmetric.isEffective_iff`).
* **Theorem 5.15 (`t:effective-equiv`)**: every equivalence corelation in `MetCHSep` is effective
  (`BinaryCorelation.isEffective_of_isEquivalence`, `BinarySubmetric.isEffective_of_isEquivalence`).
* **Theorem 5.16 (`d:thm:3`)**: `MetCHSep` is Barr-coexact, i.e., `IsBarrExact MetCHSepᵒᵖ`
  (`isBarrExact_metCHSep_op`).
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory CategoryTheory.Limits Topology Set
open scoped ENNReal

universe u

/-! ### Binary points, binary corelations, and binary continuous submetrics -/

/-- Element `(x, i)` of the binary coproduct `X + X`, encoding `0` as `false` (`Sum.inl`) and
`1` as `true` (`Sum.inr`) (Section 5 notation). -/
@[expose] def binPt (X : MetCHSep.{u}) (x : X) (i : Bool) : MetCHSep.coprodObj X X :=
  if i then Sum.inr x else Sum.inl x

/-- Extensionality for morphisms out of `MetCHSep.coprodObj X₁ X₂`. -/
private theorem coprod_hom_ext {X₁ X₂ Y : MetCHSep.{u}} {f g : MetCHSep.coprodObj X₁ X₂ ⟶ Y}
    (h₁ : MetCHSep.coprodInl X₁ X₂ ≫ f = MetCHSep.coprodInl X₁ X₂ ≫ g)
    (h₂ : MetCHSep.coprodInr X₁ X₂ ≫ f = MetCHSep.coprodInr X₁ X₂ ≫ g) : f = g :=
  (MetCHSep.binaryCofanIsColimit X₁ X₂).hom_ext fun j => by
    cases j with
    | mk b => cases b <;> assumption

/-- Elimination principle for elements of `MetCHSep.coprodObj X X` via `binPt`. -/
private theorem coprod_forall {X : MetCHSep.{u}} (P : MetCHSep.coprodObj X X → Prop)
    (h : ∀ (x : X) (i : Bool), P (binPt X x i)) : ∀ z, P z := fun z => by
  cases z with
  | inl x => exact h x false
  | inr x => exact h x true

/-- `MetCHSep.coprodInl X X x = binPt X x false`. -/
theorem coprodInl_eq_binPt (X : MetCHSep.{u}) (x : X) :
    MetCHSep.coprodInl X X x = binPt X x false :=
  MetCHSep.coprodInl_apply X X x

/-- `MetCHSep.coprodInr X X x = binPt X x true`. -/
theorem coprodInr_eq_binPt (X : MetCHSep.{u}) (x : X) :
    MetCHSep.coprodInr X X x = binPt X x true :=
  MetCHSep.coprodInr_apply X X x

/-- Evaluation of `MetCHSep.coprodDesc` on `binPt X x false`. -/
@[simp]
theorem coprodDesc_binPt_false {X Y : MetCHSep.{u}} (f₁ f₂ : X ⟶ Y) (x : X) :
    MetCHSep.coprodDesc f₁ f₂ (binPt X x false) = f₁ x :=
  MetCHSep.coprodDesc_apply_inl f₁ f₂ x

/-- Evaluation of `MetCHSep.coprodDesc` on `binPt X x true`. -/
@[simp]
theorem coprodDesc_binPt_true {X Y : MetCHSep.{u}} (f₁ f₂ : X ⟶ Y) (x : X) :
    MetCHSep.coprodDesc f₁ f₂ (binPt X x true) = f₂ x :=
  MetCHSep.coprodDesc_apply_inr f₁ f₂ x

/-- Distance on `X + X` between `(x, i)` and `(y, i)` equals `X.dist x y`. -/
@[simp]
theorem coprodObj_dist_binPt_same (X : MetCHSep.{u}) (x y : X) (i : Bool) :
    (MetCHSep.coprodObj X X).dist (binPt X x i) (binPt X y i) = X.dist x y := by
  cases i <;> rfl

/-- Distance on `X + X` between `(x, i)` and `(y, !i)` equals `⊤`. -/
@[simp]
theorem coprodObj_dist_binPt_not (X : MetCHSep.{u}) (x y : X) (i : Bool) :
    (MetCHSep.coprodObj X X).dist (binPt X x i) (binPt X y (!i)) = ⊤ := by
  cases i <;> rfl

/-- A binary corelation on `X` is a quotient object `X + X ↠ S` in `MetCHSep`. -/
abbrev BinaryCorelation (X : MetCHSep.{u}) := QuotObj (MetCHSep.coprodObj X X)

/-- A binary continuous submetric on `X` is a continuous submetric on `X + X` (Section 5). -/
abbrev BinarySubmetric (X : MetCHSep.{u}) := ContinuousSubmetric (MetCHSep.coprodObj X X)

namespace BinaryCorelation

/-- First leg `q₀ : X ⟶ S` of a binary corelation `q : X + X ↠ S`. -/
def leg₀ {X : MetCHSep.{u}} (q : BinaryCorelation X) : X ⟶ q.cod :=
  MetCHSep.coprodInl X X ≫ q.hom

/-- Second leg `q₁ : X ⟶ S` of a binary corelation `q : X + X ↠ S`. -/
def leg₁ {X : MetCHSep.{u}} (q : BinaryCorelation X) : X ⟶ q.cod :=
  MetCHSep.coprodInr X X ≫ q.hom

/-- Evaluation of `leg₀ q` at `x` equals `q.hom (binPt X x false)`. -/
@[simp]
theorem leg₀_apply {X : MetCHSep.{u}} (q : BinaryCorelation X) (x : X) :
    leg₀ q x = q.hom (binPt X x false) := by
  change q.hom (MetCHSep.coprodInl X X x) = q.hom (binPt X x false)
  rw [coprodInl_eq_binPt]

/-- Evaluation of `leg₁ q` at `x` equals `q.hom (binPt X x true)`. -/
@[simp]
theorem leg₁_apply {X : MetCHSep.{u}} (q : BinaryCorelation X) (x : X) :
    leg₁ q x = q.hom (binPt X x true) := by
  change q.hom (MetCHSep.coprodInr X X x) = q.hom (binPt X x true)
  rw [coprodInr_eq_binPt]

/-- Reconstructing `q.hom` as the copairing of its two legs. -/
theorem coprodDesc_legs {X : MetCHSep.{u}} (q : BinaryCorelation X) :
    MetCHSep.coprodDesc (leg₀ q) (leg₁ q) = q.hom :=
  coprod_hom_ext (MetCHSep.coprodDesc_inl _ _) (MetCHSep.coprodDesc_inr _ _)

/-- Reflexivity of a binary corelation `q : X + X ↠ S` (Section 5 diagram). -/
def IsReflexive {X : MetCHSep.{u}} (q : BinaryCorelation X) : Prop :=
  ∃ d : q.cod ⟶ X, q.hom ≫ d = MetCHSep.coprodDesc (𝟙 X) (𝟙 X)

/-- Symmetry of a binary corelation `q : X + X ↠ S` (Section 5 diagram). -/
def IsSymmetric {X : MetCHSep.{u}} (q : BinaryCorelation X) : Prop :=
  ∃ s : q.cod ⟶ q.cod, q.hom ≫ s = MetCHSep.coprodDesc (leg₁ q) (leg₀ q)

/-- Transitivity of a binary corelation `q : X + X ↠ S` (Section 5 diagram): for every pushout
`P` of `q₁ : X ⟶ S` (left) and `q₀ : X ⟶ S` (top) with injections `l₀, l₁ : S ⟶ P`, the
copairing `[l₀ ∘ q₀, l₁ ∘ q₁] : X + X ⟶ P` factors through `q.hom`. -/
def IsTransitive {X : MetCHSep.{u}} (q : BinaryCorelation X) : Prop :=
  ∀ {P : MetCHSep.{u}} {l₀ l₁ : q.cod ⟶ P},
    IsPushout (leg₁ q) (leg₀ q) l₀ l₁ →
      ∃ t : q.cod ⟶ P, q.hom ≫ t = MetCHSep.coprodDesc (leg₀ q ≫ l₀) (leg₁ q ≫ l₁)

/-- Erratum witness for the Section 5 transitivity diagram (`main.tex:997-1000`): if the pushout
legs are swapped (`IsPushout (leg₀ q) (leg₁ q) l₀ l₁`, giving `leg₀ q ≫ l₀ = leg₁ q ≫ l₁`), then
for every reflexive binary corelation `q`, the copairing `[leg₀ q ≫ l₀, leg₁ q ≫ l₁]` factors
trivially through `q.hom` via `d ≫ leg₀ q ≫ l₀`. Thus the literal swapped diagram holds vacuously
on all reflexive binary corelations (even non-transitive ones). -/
theorem swappedTransitivity_of_isReflexive {X : MetCHSep.{u}} {q : BinaryCorelation X}
    (hq : IsReflexive q) {P : MetCHSep.{u}} {l₀ l₁ : q.cod ⟶ P}
    (hpo : IsPushout (leg₀ q) (leg₁ q) l₀ l₁) :
    ∃ t : q.cod ⟶ P, q.hom ≫ t = MetCHSep.coprodDesc (leg₀ q ≫ l₀) (leg₁ q ≫ l₁) := by
  obtain ⟨d, hd⟩ := hq
  refine ⟨d ≫ leg₀ q ≫ l₀, coprod_hom_ext ?_ ?_⟩
  · calc MetCHSep.coprodInl X X ≫ (q.hom ≫ (d ≫ leg₀ q ≫ l₀))
        = (MetCHSep.coprodInl X X ≫ (q.hom ≫ d)) ≫ (leg₀ q ≫ l₀) := by simp [Category.assoc]
      _ = (MetCHSep.coprodInl X X ≫ MetCHSep.coprodDesc (𝟙 X) (𝟙 X)) ≫ (leg₀ q ≫ l₀) := by
            rw [hd]
      _ = leg₀ q ≫ l₀ := by rw [MetCHSep.coprodDesc_inl, Category.id_comp]
      _ = MetCHSep.coprodInl X X ≫ MetCHSep.coprodDesc (leg₀ q ≫ l₀) (leg₁ q ≫ l₁) :=
            (MetCHSep.coprodDesc_inl _ _).symm
  · calc MetCHSep.coprodInr X X ≫ (q.hom ≫ (d ≫ leg₀ q ≫ l₀))
        = (MetCHSep.coprodInr X X ≫ (q.hom ≫ d)) ≫ (leg₀ q ≫ l₀) := by simp [Category.assoc]
      _ = (MetCHSep.coprodInr X X ≫ MetCHSep.coprodDesc (𝟙 X) (𝟙 X)) ≫ (leg₀ q ≫ l₀) := by
            rw [hd]
      _ = leg₀ q ≫ l₀ := by rw [MetCHSep.coprodDesc_inr, Category.id_comp]
      _ = leg₁ q ≫ l₁ := hpo.w
      _ = MetCHSep.coprodInr X X ≫ MetCHSep.coprodDesc (leg₀ q ≫ l₀) (leg₁ q ≫ l₁) :=
            (MetCHSep.coprodDesc_inr _ _).symm

/-- An equivalence corelation is a reflexive, symmetric, and transitive binary corelation. -/
def IsEquivalence {X : MetCHSep.{u}} (q : BinaryCorelation X) : Prop :=
  IsReflexive q ∧ IsSymmetric q ∧ IsTransitive q

/-- An equivalence corelation `q` is effective if it is the cokernel pair (pushout along itself)
of the equalizer inclusion `{x : X | leg₀ q x = leg₁ q x} ↪ X` (Section 5). -/
def IsEffective {X : MetCHSep.{u}} (q : BinaryCorelation X) : Prop :=
  IsPushout
    (X.closedSubspaceIncl {x : X | leg₀ q x = leg₁ q x}
      (isClosed_eq (leg₀ q).continuous (leg₁ q).continuous))
    (X.closedSubspaceIncl {x : X | leg₀ q x = leg₁ q x}
      (isClosed_eq (leg₀ q).continuous (leg₁ q).continuous))
    (leg₀ q) (leg₁ q)

/-- Transport of `IsReflexive` along an isomorphism of quotient objects. -/
theorem isReflexive_of_iso {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    (e : q.cod ≅ q'.cod) (he : q.hom ≫ e.hom = q'.hom) (hq : IsReflexive q) :
    IsReflexive q' := by
  obtain ⟨d, hd⟩ := hq
  refine ⟨e.inv ≫ d, ?_⟩
  rw [← he, Category.assoc, Iso.hom_inv_id_assoc, hd]

/-- Helper: leg₀ commutes with an isomorphism of quotient objects. -/
private theorem leg₀_comp_of_hom_comp {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    {f : q.cod ⟶ q'.cod} (hf : q.hom ≫ f = q'.hom) :
    leg₀ q ≫ f = leg₀ q' := by
  change (MetCHSep.coprodInl X X ≫ q.hom) ≫ f = MetCHSep.coprodInl X X ≫ q'.hom
  rw [Category.assoc, hf]

/-- Helper: leg₁ commutes with an isomorphism of quotient objects. -/
private theorem leg₁_comp_of_hom_comp {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    {f : q.cod ⟶ q'.cod} (hf : q.hom ≫ f = q'.hom) :
    leg₁ q ≫ f = leg₁ q' := by
  change (MetCHSep.coprodInr X X ≫ q.hom) ≫ f = MetCHSep.coprodInr X X ≫ q'.hom
  rw [Category.assoc, hf]

/-- Transport of `IsSymmetric` along an isomorphism of quotient objects. -/
theorem isSymmetric_of_iso {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    (e : q.cod ≅ q'.cod) (he : q.hom ≫ e.hom = q'.hom) (hq : IsSymmetric q) :
    IsSymmetric q' := by
  have he₀ : leg₀ q ≫ e.hom = leg₀ q' := leg₀_comp_of_hom_comp he
  have he₁ : leg₁ q ≫ e.hom = leg₁ q' := leg₁_comp_of_hom_comp he
  obtain ⟨s, hs⟩ := hq
  refine ⟨e.inv ≫ s ≫ e.hom, ?_⟩
  rw [← he, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hs]
  refine coprod_hom_ext ?_ ?_
  · rw [← Category.assoc, MetCHSep.coprodDesc_inl, MetCHSep.coprodDesc_inl, he₁]
  · rw [← Category.assoc, MetCHSep.coprodDesc_inr, MetCHSep.coprodDesc_inr, he₀]

/-- Transport of `IsTransitive` along an isomorphism of quotient objects. -/
theorem isTransitive_of_iso {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    (e : q.cod ≅ q'.cod) (he : q.hom ≫ e.hom = q'.hom) (hq : IsTransitive q) :
    IsTransitive q' := by
  have he₀ : leg₀ q ≫ e.hom = leg₀ q' := leg₀_comp_of_hom_comp he
  have he₁ : leg₁ q ≫ e.hom = leg₁ q' := leg₁_comp_of_hom_comp he
  intro P l₀ l₁ hpo'
  have hw : leg₁ q ≫ (e.hom ≫ l₀) = leg₀ q ≫ (e.hom ≫ l₁) := by
    rw [← Category.assoc, ← Category.assoc, he₁, he₀, hpo'.w]
  have hpo : IsPushout (leg₁ q) (leg₀ q) (e.hom ≫ l₀) (e.hom ≫ l₁) := by
    refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw
      (fun s => hpo'.desc (e.inv ≫ s.inl) (e.inv ≫ s.inr) (by
        rw [← he₁, ← he₀, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
          Iso.hom_inv_id_assoc, s.condition]))
      (fun s => by
        rw [Category.assoc, hpo'.inl_desc, Iso.hom_inv_id_assoc])
      (fun s => by
        rw [Category.assoc, hpo'.inr_desc, Iso.hom_inv_id_assoc])
      (fun s m hm₁ hm₂ => hpo'.hom_ext
        (by rw [hpo'.inl_desc, ← Iso.cancel_iso_hom_left e, Iso.hom_inv_id_assoc, ← Category.assoc,
          hm₁])
        (by rw [hpo'.inr_desc, ← Iso.cancel_iso_hom_left e, Iso.hom_inv_id_assoc, ← Category.assoc,
          hm₂]))⟩⟩
  obtain ⟨t, ht⟩ := hq hpo
  refine ⟨e.inv ≫ t, ?_⟩
  rw [← he, Category.assoc, Iso.hom_inv_id_assoc, ht]
  refine coprod_hom_ext ?_ ?_
  · rw [MetCHSep.coprodDesc_inl, MetCHSep.coprodDesc_inl, ← Category.assoc, he₀]
  · rw [MetCHSep.coprodDesc_inr, MetCHSep.coprodDesc_inr, ← Category.assoc, he₁]

/-- Transport of `IsEquivalence` along an isomorphism of quotient objects. -/
theorem isEquivalence_of_iso {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    (e : q.cod ≅ q'.cod) (he : q.hom ≫ e.hom = q'.hom) (hq : IsEquivalence q) :
    IsEquivalence q' :=
  ⟨isReflexive_of_iso e he hq.1, isSymmetric_of_iso e he hq.2.1,
    isTransitive_of_iso e he hq.2.2⟩

/-- Transport of `IsEffective` along an isomorphism of quotient objects. -/
theorem isEffective_of_iso {X : MetCHSep.{u}} {q q' : BinaryCorelation X}
    (e : q.cod ≅ q'.cod) (he : q.hom ≫ e.hom = q'.hom) (hq : IsEffective q) :
    IsEffective q' := by
  have he₀ : leg₀ q ≫ e.hom = leg₀ q' := leg₀_comp_of_hom_comp he
  have he₁ : leg₁ q ≫ e.hom = leg₁ q' := leg₁_comp_of_hom_comp he
  let A := {x : X | leg₀ q x = leg₁ q x}
  let A' := {x : X | leg₀ q' x = leg₁ q' x}
  have hA : IsClosed A := isClosed_eq (leg₀ q).continuous (leg₁ q).continuous
  have hA' : IsClosed A' := isClosed_eq (leg₀ q').continuous (leg₁ q').continuous
  have hset : ∀ x : X, x ∈ A ↔ x ∈ A' := fun x => by
    change leg₀ q x = leg₁ q x ↔ leg₀ q' x = leg₁ q' x
    have h0 : leg₀ q' x = e.hom (leg₀ q x) := (congrArg (fun k : X ⟶ q'.cod => k x) he₀).symm
    have h1 : leg₁ q' x = e.hom (leg₁ q x) := (congrArg (fun k : X ⟶ q'.cod => k x) he₁).symm
    rw [h0, h1]
    constructor
    · intro h; exact congrArg e.hom h
    · intro h
      have hinv := congrArg e.inv h
      have hli : ∀ z : q.cod, e.inv (e.hom z) = z := fun z =>
        congrArg (fun k : q.cod ⟶ q.cod => k z) e.hom_inv_id
      simpa [hli] using hinv
  let eqIsoInv : X.closedSubspace A hA ⟶ X.closedSubspace A' hA' :=
    X.closedSubspaceLift A' hA' (X.closedSubspaceIncl A hA) fun a => by
      rw [X.closedSubspaceIncl_apply A hA a]
      exact (hset a.1).mp a.2
  have heq₂ : eqIsoInv ≫ X.closedSubspaceIncl A' hA' = X.closedSubspaceIncl A hA :=
    X.closedSubspaceLift_comp_incl A' hA' _ _
  have hcomm : X.closedSubspaceIncl A' hA' ≫ leg₀ q' =
      X.closedSubspaceIncl A' hA' ≫ leg₁ q' :=
    MetCHSep.Hom.ext fun a => by
      change leg₀ q' (X.closedSubspaceIncl A' hA' a) = leg₁ q' (X.closedSubspaceIncl A' hA' a)
      rw [X.closedSubspaceIncl_apply A' hA' a]
      exact a.2
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk hcomm
    (fun s => e.inv ≫ hq.desc s.inl s.inr (by
      rw [← heq₂, Category.assoc, Category.assoc, s.condition]))
    (fun s => by
      rw [← he₀, Category.assoc, Iso.hom_inv_id_assoc, hq.inl_desc])
    (fun s => by
      rw [← he₁, Category.assoc, Iso.hom_inv_id_assoc, hq.inr_desc])
    (fun s m hm₁ hm₂ => by
      rw [← Iso.cancel_iso_hom_left e, Iso.hom_inv_id_assoc]
      refine hq.hom_ext ?_ ?_
      · rw [hq.inl_desc, ← Category.assoc, he₀, hm₁]
      · rw [hq.inr_desc, ← Category.assoc, he₁, hm₂])⟩⟩

end BinaryCorelation

/-! ### Lemmas 5.4, 5.6, 5.7 & Theorem 5.8: Characterizing equivalence submetrics -/

namespace BinarySubmetric

/-- Reflexivity of a binary continuous submetric `γ` (Definition in Section 5). -/
def IsReflexive {X : MetCHSep.{u}} (γ : BinarySubmetric X) : Prop :=
  BinaryCorelation.IsReflexive γ.toQuotObj

/-- Definitional unfolding of `BinarySubmetric.IsReflexive`. -/
theorem isReflexive_def {X : MetCHSep.{u}} (γ : BinarySubmetric X) :
    IsReflexive γ ↔ BinaryCorelation.IsReflexive γ.toQuotObj := Iff.rfl

/-- Symmetry of a binary continuous submetric `γ` (Definition in Section 5). -/
def IsSymmetric {X : MetCHSep.{u}} (γ : BinarySubmetric X) : Prop :=
  BinaryCorelation.IsSymmetric γ.toQuotObj

/-- Transitivity of a binary continuous submetric `γ` (Definition in Section 5). -/
def IsTransitive {X : MetCHSep.{u}} (γ : BinarySubmetric X) : Prop :=
  BinaryCorelation.IsTransitive γ.toQuotObj

/-- Definitional unfolding of `BinarySubmetric.IsTransitive`. -/
theorem isTransitive_def {X : MetCHSep.{u}} (γ : BinarySubmetric X) :
    IsTransitive γ ↔ BinaryCorelation.IsTransitive γ.toQuotObj := Iff.rfl

/-- Equivalence property of a binary continuous submetric `γ` (Definition in Section 5). -/
def IsEquivalence {X : MetCHSep.{u}} (γ : BinarySubmetric X) : Prop :=
  BinaryCorelation.IsEquivalence γ.toQuotObj

/-- Effectiveness of a binary continuous submetric `γ` (Section 5). -/
def IsEffective {X : MetCHSep.{u}} (γ : BinarySubmetric X) : Prop :=
  BinaryCorelation.IsEffective γ.toQuotObj

/-- Lemma 5.4 (`l:refl`): a binary continuous submetric `γ` on `X` is reflexive if and only if
`d_X(x, y) ≤ γ((x, i), (y, j))` for all `x, y ∈ X` and `i, j ∈ {0, 1}`. -/
theorem isReflexive_iff {X : MetCHSep.{u}} (γ : BinarySubmetric X) :
    IsReflexive γ ↔ ∀ (x y : X) (i j : Bool), X.dist x y ≤ γ (binPt X x i) (binPt X y j) := by
  change (∃ d : γ.quot ⟶ X, γ.proj ≫ d = MetCHSep.coprodDesc (𝟙 X) (𝟙 X)) ↔ _
  rw [ContinuousSubmetric.exists_factor_proj_iff]
  have hkm : ∀ (x y : X) (i j : Bool),
      (kernelMetric (MetCHSep.coprodDesc (𝟙 X) (𝟙 X))).dist (binPt X x i) (binPt X y j) =
        X.dist x y := by
    intro x y i j
    cases i <;> cases j
    · rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_false,
        MetCHSep.id_apply, MetCHSep.id_apply]
    · rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_true,
        MetCHSep.id_apply, MetCHSep.id_apply]
    · rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_false,
        MetCHSep.id_apply, MetCHSep.id_apply]
    · rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_true,
        MetCHSep.id_apply, MetCHSep.id_apply]
  constructor
  · intro h x y i j
    have hij := h (binPt X x i) (binPt X y j)
    rw [hkm] at hij
    exact hij
  · intro h
    refine coprod_forall _ fun x i => coprod_forall _ fun y j => ?_
    rw [hkm]
    exact h x y i j

/-- Remark 5.5 (`r:reflexive-is-emb`): any reflexive binary continuous submetric `γ` on `X`
satisfies `γ((x, i), (y, i)) = d_X(x, y)` for all `x, y ∈ X` and `i ∈ {0, 1}`. -/
theorem dist_same_of_isReflexive {X : MetCHSep.{u}} {γ : BinarySubmetric X}
    (hγ : IsReflexive γ) (x y : X) (i : Bool) :
    γ (binPt X x i) (binPt X y i) = X.dist x y :=
  le_antisymm
    (by simpa using γ.le_dist (binPt X x i) (binPt X y i))
    ((isReflexive_iff γ).mp hγ x y i i)

/-- The first leg `q₀ : X ⟶ γ.quot` of a reflexive binary continuous submetric is an embedding. -/
theorem isEmbedding_leg₀_of_isReflexive {X : MetCHSep.{u}} {γ : BinarySubmetric X}
    (hγ : IsReflexive γ) :
    MetCHSep.IsEmbedding (BinaryCorelation.leg₀ γ.toQuotObj) :=
  MetCHSep.isEmbedding_of_dist_eq fun x y => by
    rw [BinaryCorelation.leg₀_apply, BinaryCorelation.leg₀_apply]
    exact (γ.quot_dist_proj _ _).trans (dist_same_of_isReflexive hγ x y false)

/-- The second leg `q₁ : X ⟶ γ.quot` of a reflexive binary continuous submetric is an embedding. -/
theorem isEmbedding_leg₁_of_isReflexive {X : MetCHSep.{u}} {γ : BinarySubmetric X}
    (hγ : IsReflexive γ) :
    MetCHSep.IsEmbedding (BinaryCorelation.leg₁ γ.toQuotObj) :=
  MetCHSep.isEmbedding_of_dist_eq fun x y => by
    rw [BinaryCorelation.leg₁_apply, BinaryCorelation.leg₁_apply]
    exact (γ.quot_dist_proj _ _).trans (dist_same_of_isReflexive hγ x y true)

/-- Lemma 5.6 (`l:symm`): a binary continuous submetric `γ` on `X` is symmetric if and only if
`γ((x, i), (y, j)) = γ((x, !i), (y, !j))` for all `x, y ∈ X` and `i, j ∈ {0, 1}`. -/
theorem isSymmetric_iff {X : MetCHSep.{u}} (γ : BinarySubmetric X) :
    IsSymmetric γ ↔
      ∀ (x y : X) (i j : Bool), γ (binPt X x i) (binPt X y j) = γ (binPt X x (!i)) (binPt X y (!j))
    := by
  let q₀ : X ⟶ γ.quot := MetCHSep.coprodInl X X ≫ γ.proj
  let q₁ : X ⟶ γ.quot := MetCHSep.coprodInr X X ≫ γ.proj
  let swapHom : MetCHSep.coprodObj X X ⟶ γ.quot := MetCHSep.coprodDesc q₁ q₀
  change (∃ s : γ.quot ⟶ γ.quot, γ.proj ≫ s = swapHom) ↔ _
  rw [ContinuousSubmetric.exists_factor_proj_iff]
  have hq₀ : ∀ x : X, q₀ x = γ.proj (binPt X x false) := fun x => by
    change γ.proj (MetCHSep.coprodInl X X x) = γ.proj (binPt X x false)
    rw [coprodInl_eq_binPt]
  have hq₁ : ∀ x : X, q₁ x = γ.proj (binPt X x true) := fun x => by
    change γ.proj (MetCHSep.coprodInr X X x) = γ.proj (binPt X x true)
    rw [coprodInr_eq_binPt]
  have hkm : ∀ (x y : X) (i j : Bool),
      (kernelMetric swapHom).dist (binPt X x i) (binPt X y j) =
        γ (binPt X x (!i)) (binPt X y (!j)) := by
    intro x y i j
    rw [kernelMetric_apply]
    dsimp only [swapHom]
    cases i <;> cases j
    · rw [coprodDesc_binPt_false, coprodDesc_binPt_false, hq₁, hq₁, Bool.not_false]
      exact γ.quot_dist_proj _ _
    · rw [coprodDesc_binPt_false, coprodDesc_binPt_true, hq₁, hq₀, Bool.not_false, Bool.not_true]
      exact γ.quot_dist_proj _ _
    · rw [coprodDesc_binPt_true, coprodDesc_binPt_false, hq₀, hq₁, Bool.not_true, Bool.not_false]
      exact γ.quot_dist_proj _ _
    · rw [coprodDesc_binPt_true, coprodDesc_binPt_true, hq₀, hq₀, Bool.not_true]
      exact γ.quot_dist_proj _ _
  constructor
  · intro h x y i j
    refine le_antisymm ?_ ?_
    · have h1 := h (binPt X x (!i)) (binPt X y (!j))
      rw [hkm, Bool.not_not, Bool.not_not] at h1
      exact h1
    · have h2 := h (binPt X x i) (binPt X y j)
      rw [hkm] at h2
      exact h2
  · intro h
    refine coprod_forall _ fun x i => coprod_forall _ fun y j => ?_
    rw [hkm]
    exact (h x y i j).ge

/-- Lemma 5.7 (`l:transitive`): a reflexive binary continuous submetric `γ` on `X` is transitive
if and only if for all `x, y ∈ X` and `i ∈ {0, 1}`,
`γ((x, i), (y, !i)) = ⨅ z, (γ((x, i), (z, !i)) + γ((z, i), (y, !i)))`. -/
theorem isTransitive_iff_of_isReflexive {X : MetCHSep.{u}} {γ : BinarySubmetric X}
    (hγ : IsReflexive γ) :
    IsTransitive γ ↔
      ∀ (x y : X) (i : Bool),
        γ (binPt X x i) (binPt X y (!i)) =
          ⨅ z : X, (γ (binPt X x i) (binPt X z (!i)) + γ (binPt X z i) (binPt X y (!i))) := by
  let q₀ := BinaryCorelation.leg₀ γ.toQuotObj
  let q₁ := BinaryCorelation.leg₁ γ.toQuotObj
  have he₀ : MetCHSep.IsEmbedding q₀ := isEmbedding_leg₀_of_isReflexive hγ
  have he₁ : MetCHSep.IsEmbedding q₁ := isEmbedding_leg₁_of_isReflexive hγ
  have hle_iInf : ∀ (x y : X) (i : Bool),
      γ (binPt X x i) (binPt X y (!i)) ≤
        ⨅ z : X, (γ (binPt X x i) (binPt X z (!i)) + γ (binPt X z i) (binPt X y (!i))) := by
    intro x y i
    refine le_iInf fun z => ?_
    calc γ (binPt X x i) (binPt X y (!i))
        ≤ γ (binPt X x i) (binPt X z (!i)) + γ (binPt X z (!i)) (binPt X y (!i)) :=
          γ.dist_triangle _ _ _
      _ = γ (binPt X x i) (binPt X z (!i)) + X.dist z y := by
          rw [dist_same_of_isReflexive hγ z y (!i)]
      _ ≤ γ (binPt X x i) (binPt X z (!i)) + γ (binPt X z i) (binPt X y (!i)) :=
          add_le_add_right ((isReflexive_iff γ).mp hγ z y i (!i)) _
  have hrew01 : ∀ x y z : X,
      γ.toQuotObj.cod.dist (q₀ x) (q₁ z) + γ.toQuotObj.cod.dist (q₀ z) (q₁ y) =
        γ (binPt X x false) (binPt X z true) + γ (binPt X z false) (binPt X y true) :=
    fun x y z => by
      change γ.toQuotObj.cod.dist (BinaryCorelation.leg₀ γ.toQuotObj x)
          (BinaryCorelation.leg₁ γ.toQuotObj z) +
        γ.toQuotObj.cod.dist (BinaryCorelation.leg₀ γ.toQuotObj z)
          (BinaryCorelation.leg₁ γ.toQuotObj y) = _
      rw [BinaryCorelation.leg₀_apply, BinaryCorelation.leg₁_apply,
        BinaryCorelation.leg₀_apply, BinaryCorelation.leg₁_apply]
      exact congrArg₂ (· + ·) (γ.quot_dist_proj _ _) (γ.quot_dist_proj _ _)
  have hrew10 : ∀ x y z : X,
      γ.toQuotObj.cod.dist (q₁ x) (q₀ z) + γ.toQuotObj.cod.dist (q₁ z) (q₀ y) =
        γ (binPt X x true) (binPt X z false) + γ (binPt X z true) (binPt X y false) :=
    fun x y z => by
      change γ.toQuotObj.cod.dist (BinaryCorelation.leg₁ γ.toQuotObj x)
          (BinaryCorelation.leg₀ γ.toQuotObj z) +
        γ.toQuotObj.cod.dist (BinaryCorelation.leg₁ γ.toQuotObj z)
          (BinaryCorelation.leg₀ γ.toQuotObj y) = _
      rw [BinaryCorelation.leg₁_apply, BinaryCorelation.leg₀_apply,
        BinaryCorelation.leg₁_apply, BinaryCorelation.leg₀_apply]
      exact congrArg₂ (· + ·) (γ.quot_dist_proj _ _) (γ.quot_dist_proj _ _)
  constructor
  · intro htr x y i
    let P := pushoutObj q₀ he₀ q₁
    let l₀ : γ.toQuotObj.cod ⟶ P := pushoutInl q₀ he₀ q₁
    let l₁ : γ.toQuotObj.cod ⟶ P := pushoutInr q₀ he₀ q₁
    have hpo : IsPushout q₁ q₀ l₀ l₁ := isPushout_pushoutObj q₀ he₀ q₁
    obtain ⟨t, ht⟩ := htr hpo
    have hkm : kernelMetric (MetCHSep.coprodDesc (q₀ ≫ l₀) (q₁ ≫ l₁)) ≤ γ :=
      (ContinuousSubmetric.exists_factor_proj_iff γ _).mp ⟨t, ht⟩
    refine le_antisymm (hle_iInf x y i) ?_
    cases i with
    | false =>
      have h01 := hkm (binPt X x false) (binPt X y true)
      rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_true,
        MetCHSep.comp_apply, MetCHSep.comp_apply, isPushout_emb_dist_left_right he₀ hpo] at h01
      simpa only [Bool.not_false, hrew01] using h01
    | true =>
      have h10 := hkm (binPt X x true) (binPt X y false)
      rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_false,
        MetCHSep.comp_apply, MetCHSep.comp_apply, isPushout_emb_dist_right_left he₀ hpo] at h10
      simpa only [Bool.not_true, hrew10] using h10
  · intro hEq P l₀ l₁ hpo
    have hpo' : IsPushout q₁ q₀ l₀ l₁ := hpo
    change ∃ t : γ.quot ⟶ P, γ.proj ≫ t = MetCHSep.coprodDesc (q₀ ≫ l₀) (q₁ ≫ l₁)
    rw [ContinuousSubmetric.exists_factor_proj_iff]
    refine coprod_forall _ fun x i => coprod_forall _ fun y j => ?_
    cases i <;> cases j
    · rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_false,
        MetCHSep.comp_apply, MetCHSep.comp_apply, isPushout_emb_dist_left he₀ hpo']
      have h := BinaryCorelation.leg₀_apply γ.toQuotObj
      change γ.quot.dist (BinaryCorelation.leg₀ γ.toQuotObj x)
        (BinaryCorelation.leg₀ γ.toQuotObj y) ≤ _
      rw [h x, h y]
      exact (γ.quot_dist_proj _ _).le
    · rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_true,
        MetCHSep.comp_apply, MetCHSep.comp_apply, isPushout_emb_dist_left_right he₀ hpo']
      simpa only [Bool.not_false, hrew01] using (hEq x y false).ge
    · rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_false,
        MetCHSep.comp_apply, MetCHSep.comp_apply, isPushout_emb_dist_right_left he₀ hpo']
      simpa only [Bool.not_true, hrew10] using (hEq x y true).ge
    · rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_true,
        MetCHSep.comp_apply, MetCHSep.comp_apply, isPushout_emb_dist_right he₁ hpo']
      have h := BinaryCorelation.leg₁_apply γ.toQuotObj
      change γ.quot.dist (BinaryCorelation.leg₁ γ.toQuotObj x)
        (BinaryCorelation.leg₁ γ.toQuotObj y) ≤ _
      rw [h x, h y]
      exact (γ.quot_dist_proj _ _).le

/-- Theorem 5.8 (`t:equivalence`): characterization of equivalence binary continuous submetrics. -/
theorem isEquivalence_iff {X : MetCHSep.{u}} (γ : BinarySubmetric X) :
    IsEquivalence γ ↔
      (∀ (x y : X) (i j : Bool),
        X.dist x y ≤ γ (binPt X x i) (binPt X y j) ∧
        γ (binPt X x i) (binPt X y j) = γ (binPt X x (!i)) (binPt X y (!j))) ∧
      (∀ (x y : X) (i : Bool),
        γ (binPt X x i) (binPt X y (!i)) =
          ⨅ z : X, (γ (binPt X x i) (binPt X z (!i)) + γ (binPt X z i) (binPt X y (!i)))) := by
  constructor
  · rintro ⟨hr, hs, ht⟩
    refine ⟨fun x y i j => ⟨(isReflexive_iff γ).mp hr x y i j, (isSymmetric_iff γ).mp hs x y i j⟩,
      (isTransitive_iff_of_isReflexive hr).mp ht⟩
  · rintro ⟨hrs, ht⟩
    have hr : IsReflexive γ := (isReflexive_iff γ).mpr fun x y i j => (hrs x y i j).1
    have hs : IsSymmetric γ := (isSymmetric_iff γ).mpr fun x y i j => (hrs x y i j).2
    exact ⟨hr, hs, (isTransitive_iff_of_isReflexive hr).mpr ht⟩

end BinarySubmetric

/-! ### Remark 5.9: `MetCHSepᵒᵖ` is not a Mal'tsev category -/

/-- The one-point separated metric compact Hausdorff space `{*}`. -/
@[expose] def punitMetCHSep : MetCHSep.{u} where
  toCompHaus := CompHaus.of PUnit.{u + 1}
  dist _ _ := 0
  dist_self _ := rfl
  dist_triangle _ _ _ := by simp
  continuous_dist := continuous_const
  separated _ _ _ _ := rfl

/-- The reflexive non-symmetric binary continuous submetric on `{*}` from Remark 5.9:
`γ((*,0),(*,0)) = γ((*,0),(*,1)) = γ((*,1),(*,1)) = 0` and `γ((*,1),(*,0)) = ⊤`. -/
def nonSymmReflBinarySubmetric : BinarySubmetric punitMetCHSep.{u} where
  dist
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => ⊤
  dist_self
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  dist_triangle z₁ z₂ z₃ := by
    cases z₁ <;> cases z₂ <;> cases z₃ <;> simp
  continuous_dist := by
    rw [continuous_toUpper_iff_isClosed_sublevel]
    intro v
    have hfin : Set.Finite
        ({p : (PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) |
          (match p.1, p.2 with
            | Sum.inl _, Sum.inl _ => (0 : ℝ≥0∞)
            | Sum.inl _, Sum.inr _ => 0
            | Sum.inr _, Sum.inr _ => 0
            | Sum.inr _, Sum.inl _ => ⊤) ≤ v}) :=
      Set.Finite.subset Set.finite_univ (Set.subset_univ _)
    exact hfin.isClosed
  le_dist z₁ z₂ := by
    cases z₁ <;> cases z₂
    · exact le_rfl
    · exact bot_le
    · rw [MetCHSep.coprodObj_dist_inr_inl]
    · exact le_rfl

/-- Remark 5.9: `MetCHSepᵒᵖ` is not a Mal'tsev category, witnessed by a reflexive binary continuous
submetric on `{*}` that is not symmetric (hence not an equivalence). -/
theorem exists_reflexive_not_symmetric_binarySubmetric :
    ∃ (X : MetCHSep.{u}) (γ : BinarySubmetric X),
      BinarySubmetric.IsReflexive γ ∧ ¬ BinarySubmetric.IsSymmetric γ := by
  refine ⟨punitMetCHSep.{u}, nonSymmReflBinarySubmetric.{u}, ?_, ?_⟩
  · rw [BinarySubmetric.isReflexive_iff]
    intro x y i j
    exact bot_le
  · rw [BinarySubmetric.isSymmetric_iff]
    intro h
    have h01 := h PUnit.unit PUnit.unit false true
    change (0 : ℝ≥0∞) = ⊤ at h01
    exact ENNReal.zero_ne_top h01

/-! ### Lemmas 5.11 (`l:cokernel-inclusion`) & 5.12 (`l:effective-char`) -/

/-- Notation 5.10: for a closed subset `A` of `X`, the binary distance `γ^A` on `X + X`
given by `γ^A((x,i),(y,i)) = d_X(x,y)` and `γ^A((x,i),(y,!i)) = ⨅ a ∈ A, (d_X(x,a) + d_X(a,y))`.
-/
noncomputable def closedSubspaceBinaryDist (X : MetCHSep.{u}) (A : Set X) :
    MetCHSep.coprodObj X X → MetCHSep.coprodObj X X → ℝ≥0∞
  | Sum.inl x, Sum.inl y => X.dist x y
  | Sum.inr x, Sum.inr y => X.dist x y
  | Sum.inl x, Sum.inr y => ⨅ a : A, (X.dist x a.1 + X.dist a.1 y)
  | Sum.inr x, Sum.inl y => ⨅ a : A, (X.dist x a.1 + X.dist a.1 y)

/-- Evaluation of `closedSubspaceBinaryDist` on same-side points `(x, i), (y, i)`. -/
@[simp]
theorem closedSubspaceBinaryDist_same (X : MetCHSep.{u}) (A : Set X) (x y : X) (i : Bool) :
    closedSubspaceBinaryDist X A (binPt X x i) (binPt X y i) = X.dist x y := by
  cases i <;> rfl

/-- Evaluation of `closedSubspaceBinaryDist` on opposite-side points `(x, i), (y, !i)`. -/
@[simp]
theorem closedSubspaceBinaryDist_not (X : MetCHSep.{u}) (A : Set X) (x y : X) (i : Bool) :
    closedSubspaceBinaryDist X A (binPt X x i) (binPt X y (!i)) =
      ⨅ a : A, (X.dist x a.1 + X.dist a.1 y) := by
  cases i <;> rfl

/-- Lemma 5.11 (`l:cokernel-inclusion`): for any closed subspace `A ⊆ X`, the kernel metric of the
pushout `X ⟶ P ← X` of the inclusion `A ↪ X` along itself equals `γ^A`. -/
theorem kernelMetric_pushout_closedSubspaceIncl_eq (X : MetCHSep.{u}) (A : Set X) (hA : IsClosed A)
    {P : MetCHSep.{u}} {l₀ l₁ : X ⟶ P}
    (hpo : IsPushout (X.closedSubspaceIncl A hA) (X.closedSubspaceIncl A hA) l₀ l₁)
    (z₁ z₂ : MetCHSep.coprodObj X X) :
    (kernelMetric (MetCHSep.coprodDesc l₀ l₁)).dist z₁ z₂ =
      closedSubspaceBinaryDist X A z₁ z₂ := by
  have hinc : MetCHSep.IsEmbedding (X.closedSubspaceIncl A hA) :=
    X.isEmbedding_closedSubspaceIncl A hA
  revert z₁ z₂
  refine coprod_forall _ fun x i => coprod_forall _ fun y j => ?_
  cases i <;> cases j
  · rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_false,
      closedSubspaceBinaryDist_same]
    exact isPushout_emb_dist_left hinc hpo x y
  · rw [kernelMetric_apply, coprodDesc_binPt_false, coprodDesc_binPt_true,
      isPushout_emb_dist_left_right hinc hpo x y]
    change _ = closedSubspaceBinaryDist X A (binPt X x false) (binPt X y (!false))
    rw [closedSubspaceBinaryDist_not]
    refine iInf_congr fun a => ?_
    rw [X.closedSubspaceIncl_apply A hA a]
  · rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_false,
      isPushout_emb_dist_right_left hinc hpo x y]
    change _ = closedSubspaceBinaryDist X A (binPt X x true) (binPt X y (!true))
    rw [closedSubspaceBinaryDist_not]
    refine iInf_congr fun a => ?_
    rw [X.closedSubspaceIncl_apply A hA a]
  · rw [kernelMetric_apply, coprodDesc_binPt_true, coprodDesc_binPt_true,
      closedSubspaceBinaryDist_same]
    exact isPushout_emb_dist_right hinc hpo x y

/-- Helper: reindexing an infimum over two equal subsets of `X`. -/
private theorem iInf_subtype_congr_set {X : Type*} {A B : Set X} (h : A = B) (f : X → ℝ≥0∞) :
    (⨅ a : A, f a.1) = ⨅ b : B, f b.1 :=
  le_antisymm
    (le_iInf fun b => iInf_le (fun a : A => f a.1) ⟨b.1, h ▸ b.2⟩)
    (le_iInf fun a => iInf_le (fun b : B => f b.1) ⟨a.1, h ▸ a.2⟩)

/-- Lemma 5.12 (`l:effective-char`): an equivalence binary continuous submetric `γ` on `X` is
effective if and only if for all `x, y ∈ X` and `i ∈ {0, 1}`,
`γ((x, i), (y, !i)) = ⨅ a ∈ A, (d_X(x, a) + d_X(a, y))`, where
`A = {a : X | γ((a, 0), (a, 1)) = 0}`. -/
theorem BinarySubmetric.isEffective_iff {X : MetCHSep.{u}} {γ : BinarySubmetric X}
    (hγ : BinarySubmetric.IsEquivalence γ) :
    BinarySubmetric.IsEffective γ ↔
      ∀ (x y : X) (i : Bool),
        γ (binPt X x i) (binPt X y (!i)) =
          ⨅ a : {a : X | γ (binPt X a false) (binPt X a true) = 0},
            (X.dist x a.1 + X.dist a.1 y) := by
  let q₀ : X ⟶ γ.quot := BinaryCorelation.leg₀ γ.toQuotObj
  let q₁ : X ⟶ γ.quot := BinaryCorelation.leg₁ γ.toQuotObj
  let A : Set X := {a : X | γ (binPt X a false) (binPt X a true) = 0}
  have hA_eq : {a : X | q₀ a = q₁ a} = A := by
    ext a
    simp only [mem_ofPred_eq, A]
    have h01 : γ.quot.dist (q₀ a) (q₁ a) = γ (binPt X a false) (binPt X a true) := by
      change γ.quot.dist (BinaryCorelation.leg₀ γ.toQuotObj a)
        (BinaryCorelation.leg₁ γ.toQuotObj a) = _
      rw [BinaryCorelation.leg₀_apply, BinaryCorelation.leg₁_apply,
        ContinuousSubmetric.toQuotObj_hom]
      exact γ.quot_dist_proj _ _
    have h10 : γ.quot.dist (q₁ a) (q₀ a) = γ (binPt X a true) (binPt X a false) := by
      change γ.quot.dist (BinaryCorelation.leg₁ γ.toQuotObj a)
        (BinaryCorelation.leg₀ γ.toQuotObj a) = _
      rw [BinaryCorelation.leg₁_apply, BinaryCorelation.leg₀_apply,
        ContinuousSubmetric.toQuotObj_hom]
      exact γ.quot_dist_proj _ _
    have hsymm : γ (binPt X a false) (binPt X a true) = γ (binPt X a true) (binPt X a false) :=
      (BinarySubmetric.isSymmetric_iff γ).mp hγ.2.1 a a false true
    constructor
    · intro h
      rw [← h01, h, γ.quot.dist_self]
    · intro h
      refine γ.quot.separated (q₀ a) (q₁ a) ?_ ?_
      · rw [h01, h]
      · rw [h10, ← hsymm, h]
  let eqSet : Set X := {a : X | q₀ a = q₁ a}
  have heqSet_closed : IsClosed eqSet := isClosed_eq q₀.continuous q₁.continuous
  let inc : X.closedSubspace eqSet heqSet_closed ⟶ X := X.closedSubspaceIncl eqSet heqSet_closed
  have hinc_emb : MetCHSep.IsEmbedding inc := X.isEmbedding_closedSubspaceIncl eqSet heqSet_closed
  let P := pushoutObj inc hinc_emb inc
  let l₀ : X ⟶ P := pushoutInl inc hinc_emb inc
  let l₁ : X ⟶ P := pushoutInr inc hinc_emb inc
  have hpoP : IsPushout inc inc l₀ l₁ := isPushout_pushoutObj inc hinc_emb inc
  have hP_surj : Function.Surjective (MetCHSep.coprodDesc l₀ l₁) := by
    have hdesc : MetCHSep.coprodDesc l₀ l₁ = (pushoutSubmetric inc hinc_emb inc).proj :=
      coprod_hom_ext
        (by
          rw [MetCHSep.coprodDesc_inl]
          refine MetCHSep.Hom.ext fun x => ?_
          rw [MetCHSep.comp_apply, coprodInl_eq_binPt]
          exact pushoutInl_apply inc hinc_emb inc x)
        (by
          rw [MetCHSep.coprodDesc_inr]
          refine MetCHSep.Hom.ext fun x => ?_
          rw [MetCHSep.comp_apply, coprodInr_eq_binPt]
          exact pushoutInr_apply inc hinc_emb inc x)
    rw [hdesc]
    exact (pushoutSubmetric inc hinc_emb inc).proj_surjective
  have hkmP : ∀ z₁ z₂ : MetCHSep.coprodObj X X,
      (kernelMetric (MetCHSep.coprodDesc l₀ l₁)).dist z₁ z₂ =
        closedSubspaceBinaryDist X eqSet z₁ z₂ :=
    kernelMetric_pushout_closedSubspaceIncl_eq X eqSet heqSet_closed hpoP
  constructor
  · intro heff x y i
    have heff' : IsPushout inc inc q₀ q₁ := heff
    let e : P ≅ γ.quot := hpoP.isColimit.coconePointUniqueUpToIso heff'.isColimit
    have he₀ : l₀ ≫ e.hom = q₀ :=
      hpoP.isColimit.comp_coconePointUniqueUpToIso_hom heff'.isColimit WalkingSpan.left
    have he₁ : l₁ ≫ e.hom = q₁ :=
      hpoP.isColimit.comp_coconePointUniqueUpToIso_hom heff'.isColimit WalkingSpan.right
    have hedesc : MetCHSep.coprodDesc l₀ l₁ ≫ e.hom = γ.proj :=
      coprod_hom_ext
        (by rw [← Category.assoc, MetCHSep.coprodDesc_inl, he₀]; rfl)
        (by rw [← Category.assoc, MetCHSep.coprodDesc_inr, he₁]; rfl)
    have hdist_eq : γ.dist (binPt X x i) (binPt X y (!i)) =
        (kernelMetric (MetCHSep.coprodDesc l₀ l₁)).dist (binPt X x i) (binPt X y (!i)) := by
      rw [← γ.quot_dist_proj, ← hedesc, kernelMetric_apply, MetCHSep.comp_apply,
        MetCHSep.comp_apply]
      refine le_antisymm (e.hom.dist_le _ _) ?_
      have hi1 : e.inv (e.hom (MetCHSep.coprodDesc l₀ l₁ (binPt X x i))) =
          MetCHSep.coprodDesc l₀ l₁ (binPt X x i) :=
        congrArg (fun k : P ⟶ P => k _) e.hom_inv_id
      have hi2 : e.inv (e.hom (MetCHSep.coprodDesc l₀ l₁ (binPt X y (!i)))) =
          MetCHSep.coprodDesc l₀ l₁ (binPt X y (!i)) :=
        congrArg (fun k : P ⟶ P => k _) e.hom_inv_id
      calc P.dist (MetCHSep.coprodDesc l₀ l₁ (binPt X x i))
            (MetCHSep.coprodDesc l₀ l₁ (binPt X y (!i)))
          = P.dist (e.inv (e.hom (MetCHSep.coprodDesc l₀ l₁ (binPt X x i))))
              (e.inv (e.hom (MetCHSep.coprodDesc l₀ l₁ (binPt X y (!i))))) := by rw [hi1, hi2]
        _ ≤ γ.quot.dist _ _ := e.inv.dist_le _ _
    change γ.dist (binPt X x i) (binPt X y (!i)) = _
    rw [hdist_eq, hkmP, closedSubspaceBinaryDist_not]
    exact iInf_subtype_congr_set hA_eq fun a => X.dist x a + X.dist a y
  · intro hformula
    have hkm_eq : kernelMetric (MetCHSep.coprodDesc l₀ l₁) = γ := by
      refine ContinuousSubmetric.ext (coprod_forall _ fun x i => coprod_forall _ fun y j => ?_)
      rw [hkmP]
      cases i <;> cases j
      · rw [closedSubspaceBinaryDist_same]
        exact (BinarySubmetric.dist_same_of_isReflexive hγ.1 x y false).symm
      · change closedSubspaceBinaryDist X eqSet (binPt X x false) (binPt X y (!false)) = _
        rw [closedSubspaceBinaryDist_not,
          iInf_subtype_congr_set hA_eq (fun a => X.dist x a + X.dist a y)]
        exact (hformula x y false).symm
      · change closedSubspaceBinaryDist X eqSet (binPt X x true) (binPt X y (!true)) = _
        rw [closedSubspaceBinaryDist_not,
          iInf_subtype_congr_set hA_eq (fun a => X.dist x a + X.dist a y)]
        exact (hformula x y true).symm
      · rw [closedSubspaceBinaryDist_same]
        exact (BinarySubmetric.dist_same_of_isReflexive hγ.1 x y true).symm
    let qP : BinaryCorelation X := ⟨P, MetCHSep.coprodDesc l₀ l₁, hP_surj⟩
    have hanti : AntisymmRel (· ≤ ·) qP γ.toQuotObj := by
      have h1 : qP ≤ γ.toQuotObj := by
        have hcomp := (toQuotObj_kernelMetric_antisymmRel qP).2
        have h2 : (kernelMetric qP.hom).toQuotObj ≤ γ.toQuotObj := by
          rw [← kernelMetric_le_iff_toQuotObj_le]
          change kernelMetric γ.proj ≤ kernelMetric (MetCHSep.coprodDesc l₀ l₁)
          rw [ContinuousSubmetric.kernelMetric_proj, hkm_eq]
        exact le_trans hcomp h2
      have h2 : γ.toQuotObj ≤ qP := by
        rw [← kernelMetric_le_iff_toQuotObj_le]
        change kernelMetric (MetCHSep.coprodDesc l₀ l₁) ≤ γ
        rw [hkm_eq]
      exact ⟨h1, h2⟩
    obtain ⟨e₀, he⟩ := (QuotObj.antisymmRel_iff_exists_iso qP γ.toQuotObj).mp hanti
    let e : P ≅ γ.quot := e₀
    have he₀ : l₀ ≫ e.hom = q₀ := by
      have h : MetCHSep.coprodInl X X ≫ MetCHSep.coprodDesc l₀ l₁ ≫ e.hom =
          MetCHSep.coprodInl X X ≫ γ.toQuotObj.hom :=
        congrArg (fun k : MetCHSep.coprodObj X X ⟶ γ.quot => MetCHSep.coprodInl X X ≫ k) he
      rw [← Category.assoc, MetCHSep.coprodDesc_inl] at h
      exact h
    have he₁ : l₁ ≫ e.hom = q₁ := by
      have h : MetCHSep.coprodInr X X ≫ MetCHSep.coprodDesc l₀ l₁ ≫ e.hom =
          MetCHSep.coprodInr X X ≫ γ.toQuotObj.hom :=
        congrArg (fun k : MetCHSep.coprodObj X X ⟶ γ.quot => MetCHSep.coprodInr X X ≫ k) he
      rw [← Category.assoc, MetCHSep.coprodDesc_inr] at h
      exact h
    have hcomm : inc ≫ q₀ = inc ≫ q₁ :=
      MetCHSep.Hom.ext fun a => by
        change q₀ (X.closedSubspaceIncl eqSet heqSet_closed a) =
          q₁ (X.closedSubspaceIncl eqSet heqSet_closed a)
        rw [X.closedSubspaceIncl_apply eqSet heqSet_closed a]
        exact a.2
    change IsPushout inc inc q₀ q₁
    refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk hcomm
      (fun s => e.inv ≫ hpoP.desc s.inl s.inr s.condition)
      (fun s => by
        calc q₀ ≫ e.inv ≫ hpoP.desc s.inl s.inr s.condition
            = (l₀ ≫ e.hom) ≫ e.inv ≫ hpoP.desc s.inl s.inr s.condition := by rw [he₀]
          _ = l₀ ≫ hpoP.desc s.inl s.inr s.condition := by
              rw [Category.assoc, Iso.hom_inv_id_assoc]
          _ = s.inl := hpoP.inl_desc _ _ _)
      (fun s => by
        calc q₁ ≫ e.inv ≫ hpoP.desc s.inl s.inr s.condition
            = (l₁ ≫ e.hom) ≫ e.inv ≫ hpoP.desc s.inl s.inr s.condition := by rw [he₁]
          _ = l₁ ≫ hpoP.desc s.inl s.inr s.condition := by
              rw [Category.assoc, Iso.hom_inv_id_assoc]
          _ = s.inr := hpoP.inr_desc _ _ _)
      (fun s m hm₁ hm₂ => by
        have hle : e.hom ≫ m = hpoP.desc s.inl s.inr s.condition := by
          refine hpoP.hom_ext ?_ ?_
          · rw [hpoP.inl_desc, ← Category.assoc, he₀, hm₁]
          · rw [hpoP.inr_desc, ← Category.assoc, he₁, hm₂]
        calc m = e.inv ≫ e.hom ≫ m := by rw [Iso.inv_hom_id_assoc]
          _ = e.inv ≫ hpoP.desc s.inl s.inr s.condition := by rw [hle])⟩⟩

/-! ### Theorems 5.15 (`t:effective-equiv`) & 5.16 (`d:thm:3`): Barr-coexactness of `MetCHSep` -/

/-- Theorem 5.15 (`t:effective-equiv`, submetric form): every equivalence binary continuous
submetric on `X : MetCHSep` is effective. -/
theorem BinarySubmetric.isEffective_of_isEquivalence {X : MetCHSep.{u}} {γ : BinarySubmetric X}
    (hγ : BinarySubmetric.IsEquivalence γ) : BinarySubmetric.IsEffective γ := by
  have hchar := (BinarySubmetric.isEquivalence_iff γ).mp hγ
  let ρ : X → X → ℝ≥0∞ := fun x y => γ (binPt X x false) (binPt X y true)
  have h1 : ∀ x y : X, X.dist x y ≤ ρ x y := fun x y => (hchar.1 x y false true).1
  have h2 : ∀ x y z : X, ρ x y ≤ X.dist x z + ρ z y := fun x y z => by
    calc ρ x y ≤ γ (binPt X x false) (binPt X z false) + γ (binPt X z false) (binPt X y true) :=
          γ.dist_triangle _ _ _
      _ = X.dist x z + ρ z y := by
          rw [BinarySubmetric.dist_same_of_isReflexive hγ.1 x z false]
  have h3 : ∀ x y z : X, ρ x y ≤ ρ x z + X.dist z y := fun x y z => by
    calc ρ x y ≤ γ (binPt X x false) (binPt X z true) + γ (binPt X z true) (binPt X y true) :=
          γ.dist_triangle _ _ _
      _ = ρ x z + X.dist z y := by
          rw [BinarySubmetric.dist_same_of_isReflexive hγ.1 z y true]
  have h4 : Continuous (fun p : X × X => WithUpper.toUpper (ρ p.1 p.2)) :=
    γ.continuous_dist.comp (continuous_inl.prodMap continuous_inr)
  have h5 : ∀ x y : X, ρ x y = ⨅ z : X, (ρ x z + ρ z y) := fun x y => by
    simpa [ρ] using hchar.2 x y false
  have hidem := idempotent_continuous_eq_iInf_zero_diag ρ h4 h5
  have hρ_xa : ∀ (x : X) (a : {a : X | ρ a a = 0}), ρ x a.1 = X.dist x a.1 := fun x a =>
    le_antisymm
      (calc ρ x a.1 ≤ X.dist x a.1 + ρ a.1 a.1 := h2 x a.1 a.1
        _ = X.dist x a.1 := by rw [a.2, add_zero])
      (h1 x a.1)
  have hρ_ay : ∀ (a : {a : X | ρ a a = 0}) (y : X), ρ a.1 y = X.dist a.1 y := fun a y =>
    le_antisymm
      (calc ρ a.1 y ≤ ρ a.1 a.1 + X.dist a.1 y := h3 a.1 y a.1
        _ = X.dist a.1 y := by rw [a.2, zero_add])
      (h1 a.1 y)
  rw [BinarySubmetric.isEffective_iff hγ]
  intro x y i
  have hsymm : γ (binPt X x i) (binPt X y (!i)) = ρ x y := by
    cases i with
    | false => rfl
    | true => exact (hchar.1 x y true false).2
  rw [hsymm, hidem x y]
  refine iInf_congr fun a => ?_
  rw [hρ_xa x a, hρ_ay a y]

/-- Theorem 5.15 (`t:effective-equiv`, corelation form): every equivalence corelation in `MetCHSep`
is effective. -/
theorem BinaryCorelation.isEffective_of_isEquivalence {X : MetCHSep.{u}} {q : BinaryCorelation X}
    (hq : BinaryCorelation.IsEquivalence q) : BinaryCorelation.IsEffective q := by
  let γ : BinarySubmetric X := kernelMetric q.hom
  have hiso : IsIso (quotComparison q.hom) := isIso_quotComparison q
  let e : γ.toQuotObj.cod ≅ q.cod := @asIso _ _ _ _ (quotComparison q.hom) hiso
  have he : γ.toQuotObj.hom ≫ e.hom = q.hom := proj_comp_quotComparison q.hom
  have hγ_eq : BinarySubmetric.IsEquivalence γ :=
    BinaryCorelation.isEquivalence_of_iso e.symm
      (by rw [← he, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]) hq
  have hγ_eff : BinarySubmetric.IsEffective γ :=
    BinarySubmetric.isEffective_of_isEquivalence hγ_eq
  exact BinaryCorelation.isEffective_of_iso e he hγ_eff

/-- Theorem 5.16 (`d:thm:3`): the category `MetCHSep` is Barr-coexact, i.e., `MetCHSepᵒᵖ` is
Barr-exact. -/
theorem isBarrExact_metCHSep_op : IsBarrExact MetCHSep.{u}ᵒᵖ := by
  rw [isBarrExact_iff]
  refine ⟨⟨regular_metCHSep_op⟩, ?_⟩
  intro R X r₁ r₂ hrel
  let X₀ : MetCHSep.{u} := X.unop
  let S₀ : MetCHSep.{u} := R.unop
  let q₀ : X₀ ⟶ S₀ := r₁.unop
  let q₁ : X₀ ⟶ S₀ := r₂.unop
  have hepi : Epi (MetCHSep.coprodDesc q₀ q₁) := by
    refine ⟨fun {W} u v huv => ?_⟩
    have hu : q₀ ≫ u = q₀ ≫ v := by
      have h := congrArg (fun k : MetCHSep.coprodObj X₀ X₀ ⟶ W => MetCHSep.coprodInl X₀ X₀ ≫ k) huv
      simpa [← Category.assoc] using h
    have hv : q₁ ≫ u = q₁ ≫ v := by
      have h := congrArg (fun k : MetCHSep.coprodObj X₀ X₀ ⟶ W => MetCHSep.coprodInr X₀ X₀ ≫ k) huv
      simpa [← Category.assoc] using h
    have hop : u.op = v.op := hrel.hom_ext
      (show u.op ≫ r₁ = v.op ≫ r₁ by
        apply Quiver.Hom.unop_inj
        simpa [q₀] using hu)
      (show u.op ≫ r₂ = v.op ≫ r₂ by
        apply Quiver.Hom.unop_inj
        simpa [q₁] using hv)
    exact Quiver.Hom.op_inj hop
  have hsurj : Function.Surjective (MetCHSep.coprodDesc q₀ q₁) :=
    (epi_iff_surjective _).mp hepi
  let q : BinaryCorelation X₀ := ⟨S₀, MetCHSep.coprodDesc q₀ q₁, hsurj⟩
  have hq_leg₀ : BinaryCorelation.leg₀ q = q₀ := MetCHSep.coprodDesc_inl q₀ q₁
  have hq_leg₁ : BinaryCorelation.leg₁ q = q₁ := MetCHSep.coprodDesc_inr q₀ q₁
  have hq_refl : BinaryCorelation.IsReflexive q := by
    obtain ⟨δ, hδ₁, hδ₂⟩ := hrel.refl
    refine ⟨δ.unop, coprod_hom_ext ?_ ?_⟩
    · rw [← Category.assoc, MetCHSep.coprodDesc_inl, MetCHSep.coprodDesc_inl]
      simpa [q₀] using congrArg Quiver.Hom.unop hδ₁
    · rw [← Category.assoc, MetCHSep.coprodDesc_inr, MetCHSep.coprodDesc_inr]
      simpa [q₁] using congrArg Quiver.Hom.unop hδ₂
  have hq_symm : BinaryCorelation.IsSymmetric q := by
    obtain ⟨σ, hσ₁, hσ₂⟩ := hrel.symm
    refine ⟨σ.unop, coprod_hom_ext ?_ ?_⟩
    · rw [← Category.assoc, MetCHSep.coprodDesc_inl, MetCHSep.coprodDesc_inl, hq_leg₁]
      simpa [q₀, q₁] using congrArg Quiver.Hom.unop hσ₁
    · rw [← Category.assoc, MetCHSep.coprodDesc_inr, MetCHSep.coprodDesc_inr, hq_leg₀]
      simpa [q₀, q₁] using congrArg Quiver.Hom.unop hσ₂
  have hq_trans : BinaryCorelation.IsTransitive q := by
    intro P l₀ l₁ hpo
    have hab : l₀.op ≫ r₂ = l₁.op ≫ r₁ := by
      apply Quiver.Hom.unop_inj
      simpa [q₀, q₁, hq_leg₀, hq_leg₁] using hpo.w
    obtain ⟨c, hc₁, hc₂⟩ := hrel.trans l₀.op l₁.op hab
    refine ⟨c.unop, coprod_hom_ext ?_ ?_⟩
    · rw [← Category.assoc, MetCHSep.coprodDesc_inl, MetCHSep.coprodDesc_inl, hq_leg₀]
      simpa [q₀] using congrArg Quiver.Hom.unop hc₁
    · rw [← Category.assoc, MetCHSep.coprodDesc_inr, MetCHSep.coprodDesc_inr, hq_leg₁]
      simpa [q₁] using congrArg Quiver.Hom.unop hc₂
  have hq_eff : BinaryCorelation.IsEffective q :=
    BinaryCorelation.isEffective_of_isEquivalence ⟨hq_refl, hq_symm, hq_trans⟩
  let eqSet : Set X₀ := {x : X₀ | BinaryCorelation.leg₀ q x = BinaryCorelation.leg₁ q x}
  have heqSet_closed : IsClosed eqSet :=
    isClosed_eq (BinaryCorelation.leg₀ q).continuous (BinaryCorelation.leg₁ q).continuous
  let A : MetCHSep.{u} := X₀.closedSubspace eqSet heqSet_closed
  let i : A ⟶ X₀ := X₀.closedSubspaceIncl eqSet heqSet_closed
  have hpo : IsPushout i i q₀ q₁ := by
    have h : IsPushout i i (BinaryCorelation.leg₀ q) (BinaryCorelation.leg₁ q) := hq_eff
    rw [hq_leg₀, hq_leg₁] at h
    exact h
  refine ⟨Opposite.op A, i.op, ?_⟩
  exact hpo.flip.op

end Papers.arxiv_2408_07039
