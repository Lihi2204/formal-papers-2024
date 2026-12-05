module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiang Cao, Xiwei Wu, Yalun Liang, "A Coq
   Library of Sets for Teaching Denotational Semantics", arXiv:2404.05459,
   https://arxiv.org/abs/2404.05459, DOI: https://doi.org/10.4204/EPTCS.400.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Stream.Defs
public import Papers.arxiv_2404_05459.Sets
public import Papers.arxiv_2404_05459.SetsEle
import Mathlib.Data.Stream.Init

/-!
# Unified Relation Composition and Identity

This module formalizes the unified relation composition typeclass hierarchy (`Rels.PRE_RELS`,
`Rels.RELS`, `Rels.concat`) and identity relation (`Rels.id`) from Sections 1, 2.1, 2.2, 2.3, 3,
and 4.2 of Cao, Wu, and Liang, *"A Coq Library of Sets for Teaching Denotational Semantics"*
(`arXiv:2404.05459`, `main.tex`).

## Main definitions

- `Papers.arxiv_2404_05459.PreRels`: auxiliary composition class `concatAux : T₁ → T₂ → A → T`
  (`Rels.PRE_RELS`, §4.2 `main.tex:586-587`), instantiated inductively for unary/binary relations,
  finite-trace (`List E`) labeled relations, and infinite-trace (`Stream' E`) labeled relations.
- `Papers.arxiv_2404_05459.Rels`: unified composition `concat : T₁ → T₂ → T` (`Rels.RELS`,
  §4.2 `main.tex:588-589`) covering all five variants of §2.1 (`main.tex:224-262`).
- `Papers.arxiv_2404_05459.RelsId`: unified identity relation (`Rels.id`, §2.1
  `main.tex:265-275`) for binary and trace-labeled relations.
- `Papers.arxiv_2404_05459.IsPreRelsLawful`, `Papers.arxiv_2404_05459.IsPreRelsIndexedLawful`,
  and `Papers.arxiv_2404_05459.IsRelsAssoc`: algebraic property classes deriving monotonicity,
  congruence, empty absorption, union/indexed-union distributivity, and associativity uniformly
  across all relation composition variants (§2.2–§2.3, §4.2 `main.tex:622`).
- `Papers.arxiv_2404_05459.toSetRel`: canonical bridge from curried binary relations
  `A → B → Prop` to Mathlib's `SetRel A B`.

## Main results

- Exact membership characterizations for all five composition variants and both identity variants
  (§2.1, `main.tex:224-275`).
- Unified monotonicity, congruence, binary-union distributivity, and indexed-union distributivity
  laws (`rels_concat_mono`, `rels_concat_congr`, `rels_concat_union_distr_r`,
  `rels_concat_union_distr_l`, `rels_concat_indexedUnion_distr_r`,
  `rels_concat_indexedUnion_distr_l`; §2.2 `main.tex:318-333`, §2.3 `main.tex:348-350`).
- Unified and explicit associativity theorems (`rels_concat_assoc` and Cases 1–5; §2.2
  `main.tex:298-316`, §3 `main.tex:395-421`).
- Left and right unit laws for `RelsId.id` across all five variants.
- Compatibility of `toSetRel` with `SetRel.comp` and `SetRel.id`.
-/

public section

namespace Papers.arxiv_2404_05459

universe u u₀ u₁ u₂ u₃ u₄ u₅ v w

/-- Auxiliary relation-composition class (`Rels.PRE_RELS` in §4.2, `main.tex:586-587`). -/
class PreRels (A : Type u₀) (T₁ : Type u₁) (T₂ : Type u₂) (T : outParam (Type u₃)) where
  /-- Pointwise auxiliary combiner indexed by the intermediate state `A`. -/
  concatAux : T₁ → T₂ → A → T

/-- Unified relation-composition class (`Rels.RELS` in §4.2, `main.tex:588-589`). -/
class Rels (T₁ : Type u₁) (T₂ : Type u₂) (T : outParam (Type u₃)) where
  /-- Unified relation composition `R ∘ S` (`Rels.concat`). -/
  concat : T₁ → T₂ → T

/-- Unified identity-relation class (`Rels.id` in §2.1, `main.tex:265-275`). -/
class RelsId (T : Type u) where
  /-- Identity relation on `T`. -/
  id : T

/-- Base `PreRels` instance combining a unary relation `B → Prop` with a proposition `Prop`
(§4.2, `main.tex:620`). -/
instance instPreRelsBase {B : Type u₁} : PreRels B (B → Prop) Prop Prop where
  concatAux X Y b := X b ∧ Y

/-- Trace-labeled `PreRels` instance concatenating finite event traces `List E`
(§2.1 Cases 3–4, `main.tex:237-249`). -/
instance instPreRelsList {E : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃}
    {T : Type u₄} [Sets T] [SetsIndexed (List E) T] [PreRels B T₁ T₂ T] :
    PreRels B (List E → T₁) (List E → T₂) (List E → T) where
  concatAux X Y b l :=
    SetsIndexed.indexedUnion fun l₁ : List E ↦
      SetsIndexed.indexedUnion fun l₂ : List E ↦
        Sets.intersect (PreRels.concatAux (X l₁) (Y l₂) b)
          (Sets.propInj (l = l₁ ++ l₂))

/-- Stream-labeled `PreRels` instance prepending a finite trace `List E` onto an infinite trace
`Stream' E` (§2.1 Case 5, `main.tex:251-261`). -/
instance instPreRelsStream {E : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃}
    {T : Type u₄} [Sets T] [SetsIndexed (List E) T] [SetsIndexed (Stream' E) T]
    [PreRels B T₁ T₂ T] :
    PreRels B (List E → T₁) (Stream' E → T₂) (Stream' E → T) where
  concatAux X Y b l :=
    SetsIndexed.indexedUnion fun l₁ : List E ↦
      SetsIndexed.indexedUnion fun l₂ : Stream' E ↦
        Sets.intersect (PreRels.concatAux (X l₁) (Y l₂) b)
          (Sets.propInj (l = Stream'.appendStream' l₁ l₂))

/-- Right-codomain lifting `PreRels` instance adding a trailing argument `C`
(§4.2, `main.tex:598-604`). -/
instance (priority := low) instPreRelsLiftRight {B : Type u₁} {C : Type u₀}
    {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄} [PreRels B T₁ T₂ T] :
    PreRels B T₁ (C → T₂) (C → T) where
  concatAux X Y b c := PreRels.concatAux X (Y c) b

/-- Canonical `Rels` instance built from `PreRels` via `SetsIndexed.indexedUnion` over the
intermediate type `B` (§4.2, `main.tex:605-612`). -/
instance instRelsOfPreRels {A : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃}
    {T : Type u₄} [SetsIndexed B T] [PreRels B T₁ T₂ T] :
    Rels (A → T₁) (B → T₂) (A → T) where
  concat X Y a := SetsIndexed.indexedUnion fun b : B ↦ PreRels.concatAux (X a) (Y b) b

/-- Binary identity relation `RelsId (A → A → Prop)` (§2.1, `main.tex:267-270`). -/
instance instRelsIdBinary {A : Type u} : RelsId (A → A → Prop) where
  id a b := a = b

/-- Trace-labeled identity relation `RelsId (A → List E → A → Prop)` (§2.1,
`main.tex:271-274`). -/
instance instRelsIdTrace {A : Type u} {E : Type v} : RelsId (A → List E → A → Prop) where
  id a l b := a = b ∧ l = []

section IndexedUnionAux

/-- Commuting nested indexed unions in any lawful `Sets` type. -/
theorem sets_indexedUnion_comm {I : Type u₁} {J : Type u₂} {T : Type u}
    [Sets T] [IsSetsLawful T] [SetsIndexed I T] [IsSetsIndexedLawful I T]
    [SetsIndexed J T] [IsSetsIndexedLawful J T] (f : I → J → T) :
    Sets.equiv
      (SetsIndexed.indexedUnion fun i ↦ SetsIndexed.indexedUnion fun j ↦ f i j)
      (SetsIndexed.indexedUnion fun j ↦ SetsIndexed.indexedUnion fun i ↦ f i j) := by
  apply sets_included_antisymm
  · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun i ↦ ?_)
    refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun j ↦ ?_)
    exact IsSetsLawful.included_trans
      (IsSetsIndexedLawful.included_indexedUnion (fun i' ↦ f i' j) i)
      (IsSetsIndexedLawful.included_indexedUnion
        (fun j' ↦ SetsIndexed.indexedUnion fun i' ↦ f i' j') j)
  · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun j ↦ ?_)
    refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun i ↦ ?_)
    exact IsSetsLawful.included_trans
      (IsSetsIndexedLawful.included_indexedUnion (fun j' ↦ f i j') j)
      (IsSetsIndexedLawful.included_indexedUnion
        (fun i' ↦ SetsIndexed.indexedUnion fun j' ↦ f i' j') i)

/-- Indexed union distributes over binary union pointwise. -/
theorem sets_indexedUnion_union {I : Type u₁} {T : Type u}
    [Sets T] [IsSetsLawful T] [SetsIndexed I T] [IsSetsIndexedLawful I T]
    (f g : I → T) :
    Sets.equiv
      (SetsIndexed.indexedUnion fun i ↦ Sets.union (f i) (g i))
      (Sets.union (SetsIndexed.indexedUnion f) (SetsIndexed.indexedUnion g)) := by
  apply sets_included_antisymm
  · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun i ↦ ?_)
    exact sets_union_mono
      (IsSetsIndexedLawful.included_indexedUnion f i)
      (IsSetsIndexedLawful.included_indexedUnion g i)
  · refine IsSetsLawful.union_included ?_ ?_
    · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun i ↦ ?_)
      exact IsSetsLawful.included_trans (IsSetsLawful.included_union_left (f i) (g i))
        (IsSetsIndexedLawful.included_indexedUnion (fun j ↦ Sets.union (f j) (g j)) i)
    · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun i ↦ ?_)
      exact IsSetsLawful.included_trans (IsSetsLawful.included_union_right (f i) (g i))
        (IsSetsIndexedLawful.included_indexedUnion (fun j ↦ Sets.union (f j) (g j)) i)

/-- Indexed union of constant `Sets.empty` is equivalent to `Sets.empty`. -/
theorem sets_indexedUnion_empty {I : Type u₁} {T : Type u}
    [Sets T] [IsSetsLawful T] [SetsIndexed I T] [IsSetsIndexedLawful I T] :
    Sets.equiv (SetsIndexed.indexedUnion fun _ : I ↦ (Sets.empty : T)) Sets.empty :=
  sets_included_antisymm
    (IsSetsIndexedLawful.indexedUnion_included _ _ (fun _ ↦ IsSetsLawful.included_refl _))
    (IsSetsLawful.empty_included _)

end IndexedUnionAux

section PreRelsLawful

/-- Primary algebraic laws for `PreRels`, deriving monotonicity, congruence, empty absorption,
and binary-union distributivity uniformly for `Rels.concat` (§4.2, `main.tex:622`). -/
class IsPreRelsLawful (B : Type u₁) (T₁ : Type u₂) (T₂ : Type u₃) (T : Type u₄)
    [Sets T₁] [Sets T₂] [Sets T] [PreRels B T₁ T₂ T] : Prop where
  /-- Monotonicity of `concatAux` in both arguments. -/
  concatAux_mono :
    ∀ {x₁ x₂ : T₁} {y₁ y₂ : T₂} (b : B),
      Sets.included x₁ x₂ → Sets.included y₁ y₂ →
        Sets.included (PreRels.concatAux x₁ y₁ b) (PreRels.concatAux x₂ y₂ b)
  /-- Left absorption of `Sets.empty`. -/
  concatAux_empty_l :
    ∀ (y : T₂) (b : B),
      Sets.equiv (PreRels.concatAux (Sets.empty : T₁) y b) (Sets.empty : T)
  /-- Right absorption of `Sets.empty`. -/
  concatAux_empty_r :
    ∀ (x : T₁) (b : B),
      Sets.equiv (PreRels.concatAux x (Sets.empty : T₂) b) (Sets.empty : T)
  /-- Right distributivity of `concatAux` over binary union. -/
  concatAux_union_distr_r :
    ∀ (x₁ x₂ : T₁) (y : T₂) (b : B),
      Sets.equiv (PreRels.concatAux (Sets.union x₁ x₂) y b)
        (Sets.union (PreRels.concatAux x₁ y b) (PreRels.concatAux x₂ y b))
  /-- Left distributivity of `concatAux` over binary union. -/
  concatAux_union_distr_l :
    ∀ (x : T₁) (y₁ y₂ : T₂) (b : B),
      Sets.equiv (PreRels.concatAux x (Sets.union y₁ y₂) b)
        (Sets.union (PreRels.concatAux x y₁ b) (PreRels.concatAux x y₂ b))

/-- Indexed-union distributivity laws for `PreRels` over an arbitrary index type `I`. -/
class IsPreRelsIndexedLawful (I : Type v) (B : Type u₁) (T₁ : Type u₂) (T₂ : Type u₃)
    (T : Type u₄) [Sets T] [SetsIndexed I T₁] [SetsIndexed I T₂] [SetsIndexed I T]
    [PreRels B T₁ T₂ T] : Prop where
  /-- Right distributivity of `concatAux` over `SetsIndexed.indexedUnion`. -/
  concatAux_indexedUnion_distr_r :
    ∀ (xs : I → T₁) (y : T₂) (b : B),
      Sets.equiv (PreRels.concatAux (SetsIndexed.indexedUnion xs) y b)
        (SetsIndexed.indexedUnion fun i ↦ PreRels.concatAux (xs i) y b)
  /-- Left distributivity of `concatAux` over `SetsIndexed.indexedUnion`. -/
  concatAux_indexedUnion_distr_l :
    ∀ (x : T₁) (ys : I → T₂) (b : B),
      Sets.equiv (PreRels.concatAux x (SetsIndexed.indexedUnion ys) b)
        (SetsIndexed.indexedUnion fun i ↦ PreRels.concatAux x (ys i) b)

instance instIsPreRelsLawfulBase {B : Type u₁} :
    IsPreRelsLawful B (B → Prop) Prop Prop where
  concatAux_mono b hx hy h := ⟨hx b h.1, hy h.2⟩
  concatAux_empty_l _ _ := ⟨fun h ↦ h.1, False.elim⟩
  concatAux_empty_r _ _ := ⟨fun h ↦ h.2, False.elim⟩
  concatAux_union_distr_r _ _ _ _ :=
    ⟨fun ⟨h, hy⟩ ↦ h.elim (fun h₁ ↦ Or.inl ⟨h₁, hy⟩) (fun h₂ ↦ Or.inr ⟨h₂, hy⟩),
     fun h ↦ h.elim (fun ⟨h₁, hy⟩ ↦ ⟨Or.inl h₁, hy⟩) (fun ⟨h₂, hy⟩ ↦ ⟨Or.inr h₂, hy⟩)⟩
  concatAux_union_distr_l _ _ _ _ :=
    ⟨fun ⟨hx, h⟩ ↦ h.elim (fun h₁ ↦ Or.inl ⟨hx, h₁⟩) (fun h₂ ↦ Or.inr ⟨hx, h₂⟩),
     fun h ↦ h.elim (fun ⟨hx, h₁⟩ ↦ ⟨hx, Or.inl h₁⟩) (fun ⟨hx, h₂⟩ ↦ ⟨hx, Or.inr h₂⟩)⟩

instance instIsPreRelsIndexedLawfulBase {I : Type v} {B : Type u₁} :
    IsPreRelsIndexedLawful I B (B → Prop) Prop Prop where
  concatAux_indexedUnion_distr_r _ _ _ :=
    ⟨fun ⟨⟨i, hi⟩, hy⟩ ↦ ⟨i, hi, hy⟩, fun ⟨i, hi, hy⟩ ↦ ⟨⟨i, hi⟩, hy⟩⟩
  concatAux_indexedUnion_distr_l _ _ _ :=
    ⟨fun ⟨hx, ⟨i, hi⟩⟩ ↦ ⟨i, hx, hi⟩, fun ⟨i, hx, hi⟩ ↦ ⟨hx, ⟨i, hi⟩⟩⟩

instance (priority := low) instIsPreRelsLawfulLiftRight {B : Type u₁} {C : Type u₀}
    {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄}
    [Sets T₁] [Sets T₂] [Sets T] [PreRels B T₁ T₂ T] [IsPreRelsLawful B T₁ T₂ T] :
    IsPreRelsLawful B T₁ (C → T₂) (C → T) where
  concatAux_mono b hx hy c := IsPreRelsLawful.concatAux_mono b hx (hy c)
  concatAux_empty_l Y b c := IsPreRelsLawful.concatAux_empty_l (Y c) b
  concatAux_empty_r X b _ := IsPreRelsLawful.concatAux_empty_r X b
  concatAux_union_distr_r X₁ X₂ Y b c := IsPreRelsLawful.concatAux_union_distr_r X₁ X₂ (Y c) b
  concatAux_union_distr_l X Y₁ Y₂ b c := IsPreRelsLawful.concatAux_union_distr_l X (Y₁ c) (Y₂ c) b

instance (priority := low) instIsPreRelsIndexedLawfulLiftRight {I : Type v} {B : Type u₁}
    {C : Type u₀} {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄}
    [Sets T] [SetsIndexed I T₁] [SetsIndexed I T₂] [SetsIndexed I T]
    [PreRels B T₁ T₂ T] [IsPreRelsIndexedLawful I B T₁ T₂ T] :
    IsPreRelsIndexedLawful I B T₁ (C → T₂) (C → T) where
  concatAux_indexedUnion_distr_r xs Y b c :=
    IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_r xs (Y c) b
  concatAux_indexedUnion_distr_l X ys b c :=
    IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_l X (fun i ↦ ys i c) b

/-- Shared congruence helper for the trace/stream double-indexed-union pattern. -/
private theorem trace_concatAux_congr_aux {L₁ : Type u₀} {L₂ : Type u₅} {T : Type u₄}
    [Sets T] [IsSetsLawful T] [SetsIndexed L₁ T] [IsSetsIndexedLawful L₁ T]
    [SetsIndexed L₂ T] [IsSetsIndexedLawful L₂ T]
    (h k : L₁ → L₂ → T) (p : L₁ → L₂ → Prop)
    (heq : ∀ l₁ l₂, Sets.equiv (h l₁ l₂) (k l₁ l₂)) :
    Sets.equiv
      (SetsIndexed.indexedUnion fun l₁ ↦
        SetsIndexed.indexedUnion fun l₂ ↦
          Sets.intersect (h l₁ l₂) (Sets.propInj (p l₁ l₂)))
      (SetsIndexed.indexedUnion fun l₁ ↦
        SetsIndexed.indexedUnion fun l₂ ↦
          Sets.intersect (k l₁ l₂) (Sets.propInj (p l₁ l₂))) :=
  sets_indexedUnion_congr fun l₁ ↦
    sets_indexedUnion_congr fun l₂ ↦
      sets_intersect_congr (heq l₁ l₂) (sets_equiv_refl _)

private theorem trace_concatAux_empty_aux {L₁ : Type u₀} {L₂ : Type u₅} {T : Type u₄}
    [Sets T] [IsSetsLawful T] [SetsIndexed L₁ T] [IsSetsIndexedLawful L₁ T]
    [SetsIndexed L₂ T] [IsSetsIndexedLawful L₂ T]
    (f : L₁ → L₂ → T) (p : L₁ → L₂ → Prop)
    (hf : ∀ l₁ l₂, Sets.equiv (f l₁ l₂) Sets.empty) :
    Sets.equiv
      (SetsIndexed.indexedUnion fun l₁ ↦
        SetsIndexed.indexedUnion fun l₂ ↦
          Sets.intersect (f l₁ l₂) (Sets.propInj (p l₁ l₂)))
      Sets.empty :=
  sets_equiv_trans
    (trace_concatAux_congr_aux f (fun _ _ ↦ Sets.empty) p hf)
    (sets_equiv_trans
      (sets_indexedUnion_congr fun _ ↦
        sets_equiv_trans (sets_indexedUnion_congr fun _ ↦ sets_intersect_empty_l _)
          sets_indexedUnion_empty)
      sets_indexedUnion_empty)

private theorem trace_concatAux_union_aux {L₁ : Type u₀} {L₂ : Type u₅} {T : Type u₄}
    [Sets T] [IsSetsLawful T] [SetsIndexed L₁ T] [IsSetsIndexedLawful L₁ T]
    [SetsIndexed L₂ T] [IsSetsIndexedLawful L₂ T]
    (h f g : L₁ → L₂ → T) (p : L₁ → L₂ → Prop)
    (heq : ∀ l₁ l₂, Sets.equiv (h l₁ l₂) (Sets.union (f l₁ l₂) (g l₁ l₂))) :
    Sets.equiv
      (SetsIndexed.indexedUnion fun l₁ ↦
        SetsIndexed.indexedUnion fun l₂ ↦
          Sets.intersect (h l₁ l₂) (Sets.propInj (p l₁ l₂)))
      (Sets.union
        (SetsIndexed.indexedUnion fun l₁ ↦
          SetsIndexed.indexedUnion fun l₂ ↦
            Sets.intersect (f l₁ l₂) (Sets.propInj (p l₁ l₂)))
        (SetsIndexed.indexedUnion fun l₁ ↦
          SetsIndexed.indexedUnion fun l₂ ↦
            Sets.intersect (g l₁ l₂) (Sets.propInj (p l₁ l₂)))) :=
  sets_equiv_trans
    (trace_concatAux_congr_aux h (fun l₁ l₂ ↦ Sets.union (f l₁ l₂) (g l₁ l₂)) p heq)
    (sets_equiv_trans
      (sets_indexedUnion_congr fun _ ↦
        sets_equiv_trans (sets_indexedUnion_congr fun _ ↦ sets_intersect_union_distr_r _ _ _)
          (sets_indexedUnion_union _ _))
      (sets_indexedUnion_union _ _))

private theorem trace_concatAux_indexedUnion_aux {I : Type v} {L₁ : Type u₀} {L₂ : Type u₅}
    {T : Type u₄} [Sets T] [IsSetsLawful T] [SetsIndexed I T] [IsSetsIndexedLawful I T]
    [SetsIndexed L₁ T] [IsSetsIndexedLawful L₁ T]
    [SetsIndexed L₂ T] [IsSetsIndexedLawful L₂ T]
    (h : L₁ → L₂ → T) (f : I → L₁ → L₂ → T) (p : L₁ → L₂ → Prop)
    (heq : ∀ l₁ l₂, Sets.equiv (h l₁ l₂) (SetsIndexed.indexedUnion fun i ↦ f i l₁ l₂)) :
    Sets.equiv
      (SetsIndexed.indexedUnion fun l₁ ↦
        SetsIndexed.indexedUnion fun l₂ ↦
          Sets.intersect (h l₁ l₂) (Sets.propInj (p l₁ l₂)))
      (SetsIndexed.indexedUnion fun i ↦
        SetsIndexed.indexedUnion fun l₁ ↦
          SetsIndexed.indexedUnion fun l₂ ↦
            Sets.intersect (f i l₁ l₂) (Sets.propInj (p l₁ l₂))) :=
  sets_equiv_trans
    (trace_concatAux_congr_aux h (fun l₁ l₂ ↦ SetsIndexed.indexedUnion fun i ↦ f i l₁ l₂) p heq)
    (sets_equiv_trans
      (sets_indexedUnion_congr fun _ ↦
        sets_equiv_trans (sets_indexedUnion_congr fun _ ↦ sets_intersect_indexedUnion_distr_r _ _)
          (sets_indexedUnion_comm _))
      (sets_indexedUnion_comm _))

instance instIsPreRelsLawfulList {E : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃}
    {T : Type u₄} [Sets T₁] [Sets T₂] [Sets T] [IsSetsLawful T]
    [SetsIndexed (List E) T] [IsSetsIndexedLawful (List E) T]
    [PreRels B T₁ T₂ T] [IsPreRelsLawful B T₁ T₂ T] :
    IsPreRelsLawful B (List E → T₁) (List E → T₂) (List E → T) where
  concatAux_mono b hx hy _ :=
    sets_indexedUnion_mono fun l₁ ↦
      sets_indexedUnion_mono fun l₂ ↦
        sets_intersect_mono (IsPreRelsLawful.concatAux_mono b (hx l₁) (hy l₂))
          (IsSetsLawful.included_refl _)
  concatAux_empty_l Y b l :=
    trace_concatAux_empty_aux
      (fun _ l₂ ↦ PreRels.concatAux Sets.empty (Y l₂) b) (fun l₁ l₂ ↦ l = l₁ ++ l₂)
      (fun _ l₂ ↦ IsPreRelsLawful.concatAux_empty_l (Y l₂) b)
  concatAux_empty_r X b l :=
    trace_concatAux_empty_aux
      (fun l₁ _ ↦ PreRels.concatAux (X l₁) Sets.empty b) (fun l₁ l₂ ↦ l = l₁ ++ l₂)
      (fun l₁ _ ↦ IsPreRelsLawful.concatAux_empty_r (X l₁) b)
  concatAux_union_distr_r X₁ X₂ Y b l :=
    trace_concatAux_union_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (Sets.union (X₁ l₁) (X₂ l₁)) (Y l₂) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X₁ l₁) (Y l₂) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X₂ l₁) (Y l₂) b)
      (fun l₁ l₂ ↦ l = l₁ ++ l₂)
      (fun l₁ l₂ ↦ IsPreRelsLawful.concatAux_union_distr_r (X₁ l₁) (X₂ l₁) (Y l₂) b)
  concatAux_union_distr_l X Y₁ Y₂ b l :=
    trace_concatAux_union_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (Sets.union (Y₁ l₂) (Y₂ l₂)) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (Y₁ l₂) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (Y₂ l₂) b)
      (fun l₁ l₂ ↦ l = l₁ ++ l₂)
      (fun l₁ l₂ ↦ IsPreRelsLawful.concatAux_union_distr_l (X l₁) (Y₁ l₂) (Y₂ l₂) b)

instance instIsPreRelsIndexedLawfulList {I : Type v} {E : Type u₀} {B : Type u₁}
    {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄}
    [Sets T] [IsSetsLawful T] [SetsIndexed I T₁] [SetsIndexed I T₂] [SetsIndexed I T]
    [IsSetsIndexedLawful I T] [SetsIndexed (List E) T] [IsSetsIndexedLawful (List E) T]
    [PreRels B T₁ T₂ T] [IsPreRelsIndexedLawful I B T₁ T₂ T] :
    IsPreRelsIndexedLawful I B (List E → T₁) (List E → T₂) (List E → T) where
  concatAux_indexedUnion_distr_r xs Y b l :=
    trace_concatAux_indexedUnion_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (SetsIndexed.indexedUnion fun i ↦ xs i l₁) (Y l₂) b)
      (fun i l₁ l₂ ↦ PreRels.concatAux (xs i l₁) (Y l₂) b)
      (fun l₁ l₂ ↦ l = l₁ ++ l₂)
      (fun l₁ l₂ ↦
        IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_r (fun i ↦ xs i l₁) (Y l₂) b)
  concatAux_indexedUnion_distr_l X ys b l :=
    trace_concatAux_indexedUnion_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (SetsIndexed.indexedUnion fun i ↦ ys i l₂) b)
      (fun i l₁ l₂ ↦ PreRels.concatAux (X l₁) (ys i l₂) b)
      (fun l₁ l₂ ↦ l = l₁ ++ l₂)
      (fun l₁ l₂ ↦
        IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_l (X l₁) (fun i ↦ ys i l₂) b)

instance instIsPreRelsLawfulStream {E : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃}
    {T : Type u₄} [Sets T₁] [Sets T₂] [Sets T] [IsSetsLawful T]
    [SetsIndexed (List E) T] [IsSetsIndexedLawful (List E) T]
    [SetsIndexed (Stream' E) T] [IsSetsIndexedLawful (Stream' E) T]
    [PreRels B T₁ T₂ T] [IsPreRelsLawful B T₁ T₂ T] :
    IsPreRelsLawful B (List E → T₁) (Stream' E → T₂) (Stream' E → T) where
  concatAux_mono b hx hy _ :=
    sets_indexedUnion_mono fun l₁ ↦
      sets_indexedUnion_mono fun l₂ ↦
        sets_intersect_mono (IsPreRelsLawful.concatAux_mono b (hx l₁) (hy l₂))
          (IsSetsLawful.included_refl _)
  concatAux_empty_l Y b l :=
    trace_concatAux_empty_aux
      (fun _ l₂ ↦ PreRels.concatAux Sets.empty (Y l₂) b)
      (fun l₁ l₂ ↦ l = Stream'.appendStream' l₁ l₂)
      (fun _ l₂ ↦ IsPreRelsLawful.concatAux_empty_l (Y l₂) b)
  concatAux_empty_r X b l :=
    trace_concatAux_empty_aux
      (fun l₁ _ ↦ PreRels.concatAux (X l₁) Sets.empty b)
      (fun l₁ l₂ ↦ l = Stream'.appendStream' l₁ l₂)
      (fun l₁ _ ↦ IsPreRelsLawful.concatAux_empty_r (X l₁) b)
  concatAux_union_distr_r X₁ X₂ Y b l :=
    trace_concatAux_union_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (Sets.union (X₁ l₁) (X₂ l₁)) (Y l₂) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X₁ l₁) (Y l₂) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X₂ l₁) (Y l₂) b)
      (fun l₁ l₂ ↦ l = Stream'.appendStream' l₁ l₂)
      (fun l₁ l₂ ↦ IsPreRelsLawful.concatAux_union_distr_r (X₁ l₁) (X₂ l₁) (Y l₂) b)
  concatAux_union_distr_l X Y₁ Y₂ b l :=
    trace_concatAux_union_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (Sets.union (Y₁ l₂) (Y₂ l₂)) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (Y₁ l₂) b)
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (Y₂ l₂) b)
      (fun l₁ l₂ ↦ l = Stream'.appendStream' l₁ l₂)
      (fun l₁ l₂ ↦ IsPreRelsLawful.concatAux_union_distr_l (X l₁) (Y₁ l₂) (Y₂ l₂) b)

instance instIsPreRelsIndexedLawfulStream {I : Type v} {E : Type u₀} {B : Type u₁}
    {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄}
    [Sets T] [IsSetsLawful T] [SetsIndexed I T₁] [SetsIndexed I T₂] [SetsIndexed I T]
    [IsSetsIndexedLawful I T] [SetsIndexed (List E) T] [IsSetsIndexedLawful (List E) T]
    [SetsIndexed (Stream' E) T] [IsSetsIndexedLawful (Stream' E) T]
    [PreRels B T₁ T₂ T] [IsPreRelsIndexedLawful I B T₁ T₂ T] :
    IsPreRelsIndexedLawful I B (List E → T₁) (Stream' E → T₂) (Stream' E → T) where
  concatAux_indexedUnion_distr_r xs Y b l :=
    trace_concatAux_indexedUnion_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (SetsIndexed.indexedUnion fun i ↦ xs i l₁) (Y l₂) b)
      (fun i l₁ l₂ ↦ PreRels.concatAux (xs i l₁) (Y l₂) b)
      (fun l₁ l₂ ↦ l = Stream'.appendStream' l₁ l₂)
      (fun l₁ l₂ ↦
        IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_r (fun i ↦ xs i l₁) (Y l₂) b)
  concatAux_indexedUnion_distr_l X ys b l :=
    trace_concatAux_indexedUnion_aux
      (fun l₁ l₂ ↦ PreRels.concatAux (X l₁) (SetsIndexed.indexedUnion fun i ↦ ys i l₂) b)
      (fun i l₁ l₂ ↦ PreRels.concatAux (X l₁) (ys i l₂) b)
      (fun l₁ l₂ ↦ l = Stream'.appendStream' l₁ l₂)
      (fun l₁ l₂ ↦
        IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_l (X l₁) (fun i ↦ ys i l₂) b)

end PreRelsLawful

section UnifiedRelsLaws

variable {A : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄}
variable [Sets T₁] [Sets T₂] [Sets T] [IsSetsLawful T]
variable [SetsIndexed B T] [IsSetsIndexedLawful B T]
variable [PreRels B T₁ T₂ T]

/-- Unified monotonicity of `Rels.concat` w.r.t. `Sets.included` across all relation variants
(§2.3, `main.tex:348-350`). -/
theorem rels_concat_mono [IsPreRelsLawful B T₁ T₂ T]
    {X₁ X₂ : A → T₁} {Y₁ Y₂ : B → T₂}
    (hX : Sets.included X₁ X₂) (hY : Sets.included Y₁ Y₂) :
    Sets.included (Rels.concat X₁ Y₁) (Rels.concat X₂ Y₂) := fun a ↦
  sets_indexedUnion_mono fun b ↦ IsPreRelsLawful.concatAux_mono b (hX a) (hY b)

/-- Unified congruence of `Rels.concat` w.r.t. `Sets.equiv` across all relation variants
(§2.3, `main.tex:348-350`). -/
theorem rels_concat_congr [IsSetsLawful T₁] [IsSetsLawful T₂] [IsPreRelsLawful B T₁ T₂ T]
    {X₁ X₂ : A → T₁} {Y₁ Y₂ : B → T₂}
    (hX : Sets.equiv X₁ X₂) (hY : Sets.equiv Y₁ Y₂) :
    Sets.equiv (Rels.concat X₁ Y₁) (Rels.concat X₂ Y₂) :=
  sets_included_antisymm
    (rels_concat_mono (sets_equiv_included_l hX) (sets_equiv_included_l hY))
    (rels_concat_mono (sets_equiv_included_r hX) (sets_equiv_included_r hY))

/-- Unified left empty absorption for `Rels.concat`: `∅ ∘ Y == ∅`. -/
theorem rels_concat_empty_l [IsPreRelsLawful B T₁ T₂ T] (Y : B → T₂) :
    Sets.equiv (Rels.concat (Sets.empty : A → T₁) Y) Sets.empty := fun _ ↦
  sets_equiv_trans
    (sets_indexedUnion_congr fun b ↦ IsPreRelsLawful.concatAux_empty_l (Y b) b)
    sets_indexedUnion_empty

/-- Unified right empty absorption for `Rels.concat`: `X ∘ ∅ == ∅`. -/
theorem rels_concat_empty_r [IsPreRelsLawful B T₁ T₂ T] (X : A → T₁) :
    Sets.equiv (Rels.concat X (Sets.empty : B → T₂)) Sets.empty := fun a ↦
  sets_equiv_trans
    (sets_indexedUnion_congr fun b ↦ IsPreRelsLawful.concatAux_empty_r (X a) b)
    sets_indexedUnion_empty

/-- Unified right distributivity of `Rels.concat` over binary union
(`Rels_concat_union_distr_r` in §2.2, `main.tex:320-322`). -/
theorem rels_concat_union_distr_r [IsPreRelsLawful B T₁ T₂ T]
    (X₁ X₂ : A → T₁) (Y : B → T₂) :
    Sets.equiv (Rels.concat (Sets.union X₁ X₂) Y)
      (Sets.union (Rels.concat X₁ Y) (Rels.concat X₂ Y)) := fun a ↦
  sets_equiv_trans
    (sets_indexedUnion_congr fun b ↦
      IsPreRelsLawful.concatAux_union_distr_r (X₁ a) (X₂ a) (Y b) b)
    (sets_indexedUnion_union _ _)

/-- Unified left distributivity of `Rels.concat` over binary union
(`Rels_concat_union_distr_l` in §2.2, `main.tex:323-325`). -/
theorem rels_concat_union_distr_l [IsPreRelsLawful B T₁ T₂ T]
    (X : A → T₁) (Y₁ Y₂ : B → T₂) :
    Sets.equiv (Rels.concat X (Sets.union Y₁ Y₂))
      (Sets.union (Rels.concat X Y₁) (Rels.concat X Y₂)) := fun a ↦
  sets_equiv_trans
    (sets_indexedUnion_congr fun b ↦
      IsPreRelsLawful.concatAux_union_distr_l (X a) (Y₁ b) (Y₂ b) b)
    (sets_indexedUnion_union _ _)

end UnifiedRelsLaws

section UnifiedRelsIndexedLaws

variable {A : Type u₀} {B : Type u₁} {T₁ : Type u₂} {T₂ : Type u₃} {T : Type u₄}
variable [Sets T] [IsSetsLawful T]
variable [SetsIndexed B T] [IsSetsIndexedLawful B T]
variable [PreRels B T₁ T₂ T]

/-- Unified right distributivity of `Rels.concat` over indexed union
(`Rels_concat_indexed_union_distr_r` in §2.2, `main.tex:326-328`). -/
theorem rels_concat_indexedUnion_distr_r {I : Type v}
    [SetsIndexed I T₁] [SetsIndexed I T₂] [SetsIndexed I T] [IsSetsIndexedLawful I T]
    [IsPreRelsIndexedLawful I B T₁ T₂ T]
    (Xs : I → A → T₁) (Y : B → T₂) :
    Sets.equiv (Rels.concat (SetsIndexed.indexedUnion Xs) Y)
      (SetsIndexed.indexedUnion fun i ↦ Rels.concat (Xs i) Y) := fun a ↦
  sets_equiv_trans
    (sets_indexedUnion_congr fun b ↦
      IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_r (fun i ↦ Xs i a) (Y b) b)
    (sets_indexedUnion_comm _)

/-- Unified left distributivity of `Rels.concat` over indexed union
(`Rels_concat_indexed_union_distr_l` in §2.2, `main.tex:329-331`). -/
theorem rels_concat_indexedUnion_distr_l {I : Type v}
    [SetsIndexed I T₁] [SetsIndexed I T₂] [SetsIndexed I T] [IsSetsIndexedLawful I T]
    [IsPreRelsIndexedLawful I B T₁ T₂ T]
    (X : A → T₁) (Ys : I → B → T₂) :
    Sets.equiv (Rels.concat X (SetsIndexed.indexedUnion Ys))
      (SetsIndexed.indexedUnion fun i ↦ Rels.concat X (Ys i)) := fun a ↦
  sets_equiv_trans
    (sets_indexedUnion_congr fun b ↦
      IsPreRelsIndexedLawful.concatAux_indexedUnion_distr_l (X a) (fun i ↦ Ys i b) b)
    (sets_indexedUnion_comm _)

end UnifiedRelsIndexedLaws

section MembershipCharacterizations

/-- Membership in binary-binary composition (§2.1 Case 1, `main.tex:225-229`). -/
theorem mem_rels_concat_binary {A : Type u₁} {B : Type u₂} {C : Type u₃}
    (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :
    SetsEle.mem (a, c) (Rels.concat R S) ↔
      ∃ b : B, SetsEle.mem (a, b) R ∧ SetsEle.mem (b, c) S :=
  Iff.rfl

/-- Membership in binary-unary composition (§2.1 Case 2, `main.tex:231-235`). -/
theorem mem_rels_concat_unary {A : Type u₁} {B : Type u₂}
    (R : A → B → Prop) (S : B → Prop) (a : A) :
    SetsEle.mem a (Rels.concat R S) ↔
      ∃ b : B, SetsEle.mem (a, b) R ∧ SetsEle.mem b S :=
  Iff.rfl

/-- Membership in trace-labeled binary-binary composition (§2.1 Case 3, `main.tex:237-242`). -/
theorem mem_rels_concat_trace_binary {A : Type u₁} {B : Type u₂} {C : Type u₃} {E : Type u₀}
    (R : A → List E → B → Prop) (S : B → List E → C → Prop) (a : A) (l : List E) (c : C) :
    SetsEle.mem (a, l, c) (Rels.concat R S) ↔
      ∃ (b : B) (l₁ l₂ : List E),
        SetsEle.mem (a, l₁, b) R ∧ SetsEle.mem (b, l₂, c) S ∧ l = l₁ ++ l₂ := by
  change (∃ (b : B) (l₁ l₂ : List E), (R a l₁ b ∧ S b l₂ c) ∧ l = l₁ ++ l₂) ↔ _
  constructor
  · rintro ⟨b, l₁, l₂, ⟨hR, hS⟩, hl⟩
    exact ⟨b, l₁, l₂, hR, hS, hl⟩
  · rintro ⟨b, l₁, l₂, hR, hS, hl⟩
    exact ⟨b, l₁, l₂, ⟨hR, hS⟩, hl⟩

/-- Membership in trace-labeled binary-unary finite-trace composition (§2.1 Case 4,
`main.tex:244-249`, using the well-typed ternary/binary membership predicates). -/
theorem mem_rels_concat_trace_unary {A : Type u₁} {B : Type u₂} {E : Type u₀}
    (R : A → List E → B → Prop) (S : B → List E → Prop) (a : A) (l : List E) :
    SetsEle.mem (a, l) (Rels.concat R S) ↔
      ∃ (b : B) (l₁ l₂ : List E),
        SetsEle.mem (a, l₁, b) R ∧ SetsEle.mem (b, l₂) S ∧ l = l₁ ++ l₂ := by
  change (∃ (b : B) (l₁ l₂ : List E), (R a l₁ b ∧ S b l₂) ∧ l = l₁ ++ l₂) ↔ _
  constructor
  · rintro ⟨b, l₁, l₂, ⟨hR, hS⟩, hl⟩
    exact ⟨b, l₁, l₂, hR, hS, hl⟩
  · rintro ⟨b, l₁, l₂, hR, hS, hl⟩
    exact ⟨b, l₁, l₂, ⟨hR, hS⟩, hl⟩

/-- Membership in trace-labeled binary-stream composition (§2.1 Case 5, `main.tex:251-261`,
using Mathlib's `Stream'.appendStream'` for finite-prefix stream concatenation `+++`). -/
theorem mem_rels_concat_stream_unary {A : Type u₁} {B : Type u₂} {E : Type u₀}
    (R : A → List E → B → Prop) (S : B → Stream' E → Prop) (a : A) (l : Stream' E) :
    SetsEle.mem (a, l) (Rels.concat R S) ↔
      ∃ (b : B) (l₁ : List E) (l₂ : Stream' E),
        SetsEle.mem (a, l₁, b) R ∧ SetsEle.mem (b, l₂) S ∧ l = Stream'.appendStream' l₁ l₂ := by
  change (∃ (b : B) (l₁ : List E) (l₂ : Stream' E),
      (R a l₁ b ∧ S b l₂) ∧ l = Stream'.appendStream' l₁ l₂) ↔ _
  constructor
  · rintro ⟨b, l₁, l₂, ⟨hR, hS⟩, hl⟩
    exact ⟨b, l₁, l₂, hR, hS, hl⟩
  · rintro ⟨b, l₁, l₂, hR, hS, hl⟩
    exact ⟨b, l₁, l₂, ⟨hR, hS⟩, hl⟩

/-- Membership in the binary identity relation (§2.1, `main.tex:267-270`). -/
theorem mem_relsId_binary {A : Type u} (a b : A) :
    SetsEle.mem (a, b) (RelsId.id : A → A → Prop) ↔ a = b :=
  Iff.rfl

/-- Membership in the trace-labeled identity relation (§2.1, `main.tex:271-274`). -/
theorem mem_relsId_trace {A : Type u} {E : Type v} (a b : A) (l : List E) :
    SetsEle.mem (a, l, b) (RelsId.id : A → List E → A → Prop) ↔ a = b ∧ l = [] :=
  Iff.rfl

end MembershipCharacterizations

section AssociativityAndUnits

/-- Associativity of relation composition, Case 1: binary ∘ binary ∘ binary
(`Rels_concat_assoc` in §2.2 `main.tex:298-304` and §3 `main.tex:395-421`). -/
theorem rels_concat_assoc_binary {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    (R₁ : A → B → Prop) (R₂ : B → C → Prop) (R₃ : C → D → Prop) :
    Sets.equiv (Rels.concat (Rels.concat R₁ R₂) R₃) (Rels.concat R₁ (Rels.concat R₂ R₃)) := by
  intro a d
  change SetsEle.mem (a, d) (Rels.concat (Rels.concat R₁ R₂) R₃) ↔
    SetsEle.mem (a, d) (Rels.concat R₁ (Rels.concat R₂ R₃))
  constructor
  · rintro ⟨c, ⟨b, h₁, h₂⟩, h₃⟩
    exact ⟨b, h₁, ⟨c, h₂, h₃⟩⟩
  · rintro ⟨b, h₁, ⟨c, h₂, h₃⟩⟩
    exact ⟨c, ⟨b, h₁, h₂⟩, h₃⟩

/-- Associativity of relation composition, Case 2: binary ∘ binary ∘ unary
(`Rels_concat_assoc` Case 2 in §2.2, `main.tex:305-306`). -/
theorem rels_concat_assoc_unary {A : Type u₁} {B : Type u₂} {C : Type u₃}
    (R₁ : A → B → Prop) (R₂ : B → C → Prop) (S : C → Prop) :
    Sets.equiv (Rels.concat (Rels.concat R₁ R₂) S) (Rels.concat R₁ (Rels.concat R₂ S)) := by
  intro a
  constructor
  · rintro ⟨c, ⟨b, h₁, h₂⟩, h₃⟩
    exact ⟨b, h₁, ⟨c, h₂, h₃⟩⟩
  · rintro ⟨b, h₁, ⟨c, h₂, h₃⟩⟩
    exact ⟨c, ⟨b, h₁, h₂⟩, h₃⟩

/-- Associativity of relation composition, Case 3: trace-binary ∘ trace-binary ∘ trace-binary
(`Rels_concat_assoc` Case 3 in §2.2, `main.tex:307-309`). -/
theorem rels_concat_assoc_trace_binary {A : Type u₁} {B : Type u₂} {C : Type u₃}
    {D : Type u₄} {E : Type u₀}
    (R₁ : A → List E → B → Prop) (R₂ : B → List E → C → Prop) (R₃ : C → List E → D → Prop) :
    Sets.equiv (Rels.concat (Rels.concat R₁ R₂) R₃) (Rels.concat R₁ (Rels.concat R₂ R₃)) := by
  intro a l d
  constructor
  · rintro ⟨c, l₁₂, l₃, ⟨⟨b, l₁, l₂, ⟨h₁, h₂⟩, hl₁₂⟩, h₃⟩, hl⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop] at hl hl₁₂
    refine ⟨b, l₁, l₂ ++ l₃, ⟨h₁, ⟨c, l₂, l₃, ⟨h₂, h₃⟩, rfl⟩⟩, ?_⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop]
    rw [hl, hl₁₂, List.append_assoc]
  · rintro ⟨b, l₁, l₂₃, ⟨h₁, ⟨c, l₂, l₃, ⟨h₂, h₃⟩, hl₂₃⟩⟩, hl⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop] at hl hl₂₃
    refine ⟨c, l₁ ++ l₂, l₃, ⟨⟨b, l₁, l₂, ⟨h₁, h₂⟩, rfl⟩, h₃⟩, ?_⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop]
    rw [hl, hl₂₃, List.append_assoc]

/-- Associativity of relation composition, Case 4: trace-binary ∘ trace-binary ∘ trace-unary
(`Rels_concat_assoc` Case 4 in §2.2, `main.tex:310-312`). -/
theorem rels_concat_assoc_trace_unary {A : Type u₁} {B : Type u₂} {C : Type u₃} {E : Type u₀}
    (R₁ : A → List E → B → Prop) (R₂ : B → List E → C → Prop) (S : C → List E → Prop) :
    Sets.equiv (Rels.concat (Rels.concat R₁ R₂) S) (Rels.concat R₁ (Rels.concat R₂ S)) := by
  intro a l
  constructor
  · rintro ⟨c, l₁₂, l₃, ⟨⟨b, l₁, l₂, ⟨h₁, h₂⟩, hl₁₂⟩, h₃⟩, hl⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop] at hl hl₁₂
    refine ⟨b, l₁, l₂ ++ l₃, ⟨h₁, ⟨c, l₂, l₃, ⟨h₂, h₃⟩, rfl⟩⟩, ?_⟩
    simp only [sets_propInj_prop]
    rw [hl, hl₁₂, List.append_assoc]
  · rintro ⟨b, l₁, l₂₃, ⟨h₁, ⟨c, l₂, l₃, ⟨h₂, h₃⟩, hl₂₃⟩⟩, hl⟩
    simp only [sets_propInj_prop] at hl hl₂₃
    refine ⟨c, l₁ ++ l₂, l₃, ⟨⟨b, l₁, l₂, ⟨h₁, h₂⟩, rfl⟩, h₃⟩, ?_⟩
    simp only [sets_propInj_prop]
    rw [hl, hl₂₃, List.append_assoc]

/-- Associativity of relation composition, Case 5: trace-binary ∘ trace-binary ∘ stream-unary
(`Rels_concat_assoc` Case 5 in §2.2, `main.tex:313-315`). -/
theorem rels_concat_assoc_stream_unary {A : Type u₁} {B : Type u₂} {C : Type u₃} {E : Type u₀}
    (R₁ : A → List E → B → Prop) (R₂ : B → List E → C → Prop) (S : C → Stream' E → Prop) :
    Sets.equiv (Rels.concat (Rels.concat R₁ R₂) S) (Rels.concat R₁ (Rels.concat R₂ S)) := by
  intro a l
  constructor
  · rintro ⟨c, l₁₂, s₃, ⟨⟨b, l₁, l₂, ⟨h₁, h₂⟩, hl₁₂⟩, h₃⟩, hl⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop] at hl hl₁₂
    refine ⟨b, l₁, Stream'.appendStream' l₂ s₃, ⟨h₁, ⟨c, l₂, s₃, ⟨h₂, h₃⟩, rfl⟩⟩, ?_⟩
    simp only [sets_propInj_prop]
    rw [hl, hl₁₂, Stream'.append_append_stream]
  · rintro ⟨b, l₁, s₂₃, ⟨h₁, ⟨c, l₂, s₃, ⟨h₂, h₃⟩, hs₂₃⟩⟩, hl⟩
    simp only [sets_propInj_prop] at hl hs₂₃
    refine ⟨c, l₁ ++ l₂, s₃, ⟨⟨b, l₁, l₂, ⟨h₁, h₂⟩, rfl⟩, h₃⟩, ?_⟩
    simp only [sets_propInj_prop]
    rw [hl, hs₂₃, Stream'.append_append_stream]

/-- Unified associativity class packaging `Rels_concat_assoc` across all five supported
relation composition variants (§2.2, `main.tex:298-316`). -/
class IsRelsAssoc (T₁ : Type u₁) (T₂ : Type u₂) (T₃ : Type u₃)
    {T₁₂ : Type u₄} {T₂₃ : Type u₅} {T : Type u}
    [Sets T] [Rels T₁ T₂ T₁₂] [Rels T₂ T₃ T₂₃] [Rels T₁₂ T₃ T] [Rels T₁ T₂₃ T] : Prop where
  /-- Associativity `(x ∘ y) ∘ z == x ∘ (y ∘ z)`. -/
  concat_assoc :
    ∀ (x : T₁) (y : T₂) (z : T₃),
      Sets.equiv (Rels.concat (Rels.concat x y) z) (Rels.concat x (Rels.concat y z))

instance instIsRelsAssocBinary {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} :
    IsRelsAssoc (A → B → Prop) (B → C → Prop) (C → D → Prop) where
  concat_assoc := rels_concat_assoc_binary

instance instIsRelsAssocUnary {A : Type u₁} {B : Type u₂} {C : Type u₃} :
    IsRelsAssoc (A → B → Prop) (B → C → Prop) (C → Prop) where
  concat_assoc := rels_concat_assoc_unary

instance instIsRelsAssocTraceBinary {A : Type u₁} {B : Type u₂} {C : Type u₃}
    {D : Type u₄} {E : Type u₀} :
    IsRelsAssoc (A → List E → B → Prop) (B → List E → C → Prop) (C → List E → D → Prop) where
  concat_assoc := rels_concat_assoc_trace_binary

instance instIsRelsAssocTraceUnary {A : Type u₁} {B : Type u₂} {C : Type u₃} {E : Type u₀} :
    IsRelsAssoc (A → List E → B → Prop) (B → List E → C → Prop) (C → List E → Prop) where
  concat_assoc := rels_concat_assoc_trace_unary

instance instIsRelsAssocStreamUnary {A : Type u₁} {B : Type u₂} {C : Type u₃} {E : Type u₀} :
    IsRelsAssoc (A → List E → B → Prop) (B → List E → C → Prop) (C → Stream' E → Prop) where
  concat_assoc := rels_concat_assoc_stream_unary

/-- Unified `Rels_concat_assoc` theorem covering all five variants of §2.2
(`main.tex:298-316`). -/
theorem rels_concat_assoc {T₁ : Type u₁} {T₂ : Type u₂} {T₃ : Type u₃}
    {T₁₂ : Type u₄} {T₂₃ : Type u₅} {T : Type u}
    [Sets T] [Rels T₁ T₂ T₁₂] [Rels T₂ T₃ T₂₃] [Rels T₁₂ T₃ T] [Rels T₁ T₂₃ T]
    [IsRelsAssoc T₁ T₂ T₃] (x : T₁) (y : T₂) (z : T₃) :
    Sets.equiv (Rels.concat (Rels.concat x y) z) (Rels.concat x (Rels.concat y z)) :=
  IsRelsAssoc.concat_assoc x y z

/-- Left unit law of binary `RelsId.id` for binary composition. -/
theorem rels_concat_id_l_binary {A : Type u₁} {B : Type u₂} (R : A → B → Prop) :
    Sets.equiv (Rels.concat (RelsId.id : A → A → Prop) R) R := by
  intro a b
  constructor
  · rintro ⟨a', rfl, h⟩
    exact h
  · intro h
    exact ⟨a, rfl, h⟩

/-- Right unit law of binary `RelsId.id` for binary composition. -/
theorem rels_concat_id_r_binary {A : Type u₁} {B : Type u₂} (R : A → B → Prop) :
    Sets.equiv (Rels.concat R (RelsId.id : B → B → Prop)) R := by
  intro a b
  constructor
  · rintro ⟨b', h, rfl⟩
    exact h
  · intro h
    exact ⟨b, h, rfl⟩

/-- Left unit law of binary `RelsId.id` for binary-unary composition. -/
theorem rels_concat_id_l_unary {A : Type u₁} (S : A → Prop) :
    Sets.equiv (Rels.concat (RelsId.id : A → A → Prop) S) S := by
  intro a
  constructor
  · rintro ⟨a', rfl, h⟩
    exact h
  · intro h
    exact ⟨a, rfl, h⟩

/-- Left unit law of trace-labeled `RelsId.id` for trace-binary composition. -/
theorem rels_concat_id_l_trace_binary {A : Type u₁} {B : Type u₂} {E : Type u₀}
    (R : A → List E → B → Prop) :
    Sets.equiv (Rels.concat (RelsId.id : A → List E → A → Prop) R) R := by
  intro a l b
  constructor
  · rintro ⟨a', l₁, l₂, ⟨⟨rfl, rfl⟩, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨a, [], l, ⟨⟨rfl, rfl⟩, h⟩, rfl⟩

/-- Right unit law of trace-labeled `RelsId.id` for trace-binary composition. -/
theorem rels_concat_id_r_trace_binary {A : Type u₁} {B : Type u₂} {E : Type u₀}
    (R : A → List E → B → Prop) :
    Sets.equiv (Rels.concat R (RelsId.id : B → List E → B → Prop)) R := by
  intro a l b
  constructor
  · rintro ⟨b', l₁, l₂, ⟨h, ⟨rfl, rfl⟩⟩, rfl⟩
    simpa only [List.append_nil] using h
  · intro h
    exact ⟨b, l, [], ⟨h, ⟨rfl, rfl⟩⟩, (List.append_nil l).symm⟩

/-- Left unit law of trace-labeled `RelsId.id` for finite-trace binary-unary composition. -/
theorem rels_concat_id_l_trace_unary {A : Type u₁} {E : Type u₀} (S : A → List E → Prop) :
    Sets.equiv (Rels.concat (RelsId.id : A → List E → A → Prop) S) S := by
  intro a l
  constructor
  · rintro ⟨a', l₁, l₂, ⟨⟨rfl, rfl⟩, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨a, [], l, ⟨⟨rfl, rfl⟩, h⟩, rfl⟩

/-- Left unit law of trace-labeled `RelsId.id` for stream-trace binary-unary composition. -/
theorem rels_concat_id_l_stream_unary {A : Type u₁} {E : Type u₀} (S : A → Stream' E → Prop) :
    Sets.equiv (Rels.concat (RelsId.id : A → List E → A → Prop) S) S := by
  intro a l
  constructor
  · rintro ⟨a', l₁, l₂, ⟨⟨rfl, rfl⟩, h⟩, hl⟩
    rw [Stream'.nil_append_stream] at hl
    exact hl ▸ h
  · intro h
    exact ⟨a, [], l, ⟨⟨rfl, rfl⟩, h⟩, (Stream'.nil_append_stream l).symm⟩

end AssociativityAndUnits

section MathlibBridge

/-- Convert a curried binary relation `A → B → Prop` to Mathlib's uncurried `SetRel A B`. -/
def toSetRel {A : Type u₁} {B : Type u₂} (R : A → B → Prop) : SetRel A B :=
  {p : A × B | R p.1 p.2}

/-- Membership characterization of `toSetRel`. -/
theorem mem_toSetRel_iff {A : Type u₁} {B : Type u₂} (R : A → B → Prop) (a : A) (b : B) :
    (a, b) ∈ toSetRel R ↔ SetsEle.mem (a, b) R :=
  Iff.rfl

/-- Curried binary `Rels.concat` corresponds directly to Mathlib's `SetRel.comp`. -/
theorem toSetRel_concat {A : Type u₁} {B : Type u₂} {C : Type u₃}
    (R : A → B → Prop) (S : B → C → Prop) :
    toSetRel (Rels.concat R S) = SetRel.comp (toSetRel R) (toSetRel S) := by
  ext ⟨a, c⟩
  rfl

/-- Curried binary `RelsId.id` corresponds directly to Mathlib's `SetRel.id`. -/
theorem toSetRel_id {A : Type u} :
    toSetRel (RelsId.id : A → A → Prop) = (SetRel.id : SetRel A A) := by
  ext ⟨a, b⟩
  rfl

/-- Curried binary `Sets.union` corresponds to `Set.union` on `SetRel`. -/
theorem toSetRel_union {A : Type u₁} {B : Type u₂} (R S : A → B → Prop) :
    toSetRel (Sets.union R S) = toSetRel R ∪ toSetRel S := by
  ext ⟨a, b⟩
  rfl

/-- Curried binary `Sets.intersect` corresponds to `Set.inter` on `SetRel`. -/
theorem toSetRel_intersect {A : Type u₁} {B : Type u₂} (R S : A → B → Prop) :
    toSetRel (Sets.intersect R S) = toSetRel R ∩ toSetRel S := by
  ext ⟨a, b⟩
  rfl

/-- Curried binary `Sets.equiv` coincides with equality of `SetRel` objects. -/
theorem toSetRel_eq_iff {A : Type u₁} {B : Type u₂} (R S : A → B → Prop) :
    toSetRel R = toSetRel S ↔ Sets.equiv R S := by
  constructor
  · intro h a b
    have hmem := congrArg (fun X : SetRel A B ↦ (a, b) ∈ X) h
    exact (eq_iff_iff.mp hmem)
  · intro h
    ext ⟨a, b⟩
    exact h a b

end MathlibBridge

end Papers.arxiv_2404_05459

end
