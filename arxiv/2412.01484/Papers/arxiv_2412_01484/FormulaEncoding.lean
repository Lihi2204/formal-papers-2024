module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.NominalRenaming
public import Papers.arxiv_2412_01484.Semantics
public import Mathlib.Basic.Countable.Defs

import Papers.arxiv_2412_01484.Coincidence
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Encodable.Basic

/-!
# Countable Formula Encoding and Signature Morphisms

This module establishes countability of `ObjAtom`, `TenseAtom`, and `Form` over countable
signatures (`instCountableObjAtom`, `instCountableTenseAtom`, `instCountableForm`), along with
functorial signature morphisms (`Form.mapSymbols`), partial signature restriction
(`Form.restrictSymbols`), semantic pullbacks and pushforwards (`sat_mapSymbols`), closed-tableau
lifting (`ClosedTab.mapSymbols`), and finite-symbol reductions (`FinitePred`, `FiniteCons`) used in
tableau completeness and Craig interpolation.

## Main declarations

- `Papers.arxiv_2412_01484.instCountableObjAtom`,
  `Papers.arxiv_2412_01484.instCountableTenseAtom`,
  `Papers.arxiv_2412_01484.instCountableForm`: `Countable` instances over countable vocabularies.
- `Papers.arxiv_2412_01484.Form.mapSymbols`,
  `Papers.arxiv_2412_01484.Form.restrictSymbols`: signature morphisms and partial inverse maps.
- `Papers.arxiv_2412_01484.sat_mapSymbols`, `Papers.arxiv_2412_01484.valid_mapSymbols`,
  `Papers.arxiv_2412_01484.ClosedTab.mapSymbols`: semantic and proof-theoretic transport.
- `Papers.arxiv_2412_01484.FinitePred`, `Papers.arxiv_2412_01484.FiniteCons`,
  `Papers.arxiv_2412_01484.exists_inj_nat_to_nom`: countable finite-signature restriction.

## Source correspondence

- `main.tex`: countable enumeration of formulas
  and finite-language restriction for arbitrary signatures.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂ u' v' w'

/-! ### Countability of `ObjAtom`, `TenseAtom`, and `Form` -/

section CountableEncoding

private def encodeNatList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeNatList l) + 1

private lemma encodeNatList_injective : Function.Injective encodeNatList := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encodeNatList] at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [encodeNatList] at h
    | cons b l₂ =>
      simp only [encodeNatList, Nat.succ.injEq, Nat.pair_eq_pair] at h
      rw [h.1, ih h.2]

private def encodeObjAtom {Cons : Type v} (eC : Encodable Cons) : ObjAtom Cons → ℕ
  | .fvar a => Nat.pair 0 a
  | .cons c => Nat.pair 1 (@Encodable.encode Cons eC c)
  | .bvar x => Nat.pair 2 x

private lemma encodeObjAtom_injective {Cons : Type v} (eC : Encodable Cons) :
    Function.Injective (encodeObjAtom eC) := by
  intro a b h
  cases a <;> cases b <;> simp only [encodeObjAtom] at h
  · rw [(Nat.pair_eq_pair.mp h).2]
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · rw [(@Encodable.encode_inj Cons eC _ _).mp (Nat.pair_eq_pair.mp h).2]
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · rw [(Nat.pair_eq_pair.mp h).2]

private def encodeTenseAtom {Nom : Type w} (eN : Encodable Nom) : TenseAtom Nom → ℕ
  | .tvar x => Nat.pair 0 x
  | .nom j => Nat.pair 1 (@Encodable.encode Nom eN j)

private lemma encodeTenseAtom_injective {Nom : Type w} (eN : Encodable Nom) :
    Function.Injective (encodeTenseAtom eN) := by
  intro a b h
  cases a <;> cases b <;> simp only [encodeTenseAtom] at h
  · rw [(Nat.pair_eq_pair.mp h).2]
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  · rw [(@Encodable.encode_inj Nom eN _ _).mp (Nat.pair_eq_pair.mp h).2]

private def encodeForm {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (eP : ∀ n, Encodable (Pred n)) (eC : Encodable Cons) (eN : Encodable Nom) :
    Form Pred Cons Nom → ℕ
  | .bot => Nat.pair 0 0
  | .pred (n := n) P args =>
    Nat.pair 1 (Nat.pair n (Nat.pair (@Encodable.encode (Pred n) (eP n) P)
      (encodeNatList (List.ofFn fun i ↦ encodeObjAtom eC (args i)))))
  | .eq η₁ η₂ => Nat.pair 2 (Nat.pair (encodeObjAtom eC η₁) (encodeObjAtom eC η₂))
  | .tenseAtom ξ => Nat.pair 3 (encodeTenseAtom eN ξ)
  | .tenseIota x φ => Nat.pair 4 (Nat.pair x (encodeForm eP eC eN φ))
  | .neg φ => Nat.pair 5 (encodeForm eP eC eN φ)
  | .and φ ψ => Nat.pair 6 (Nat.pair (encodeForm eP eC eN φ) (encodeForm eP eC eN ψ))
  | .future φ => Nat.pair 7 (encodeForm eP eC eN φ)
  | .past φ => Nat.pair 8 (encodeForm eP eC eN φ)
  | .ex x φ => Nat.pair 9 (Nat.pair x (encodeForm eP eC eN φ))
  | .lambdaAtom x ψ η =>
    Nat.pair 10 (Nat.pair x (Nat.pair (encodeForm eP eC eN ψ) (encodeObjAtom eC η)))
  | .lambdaIota x ψ y φ =>
    Nat.pair 11 (Nat.pair x (Nat.pair (encodeForm eP eC eN ψ)
      (Nat.pair y (encodeForm eP eC eN φ))))
  | .atAtom ξ φ => Nat.pair 12 (Nat.pair (encodeTenseAtom eN ξ) (encodeForm eP eC eN φ))
  | .atIota x θ φ =>
    Nat.pair 13 (Nat.pair x (Nat.pair (encodeForm eP eC eN θ) (encodeForm eP eC eN φ)))
  | .down x φ => Nat.pair 14 (Nat.pair x (encodeForm eP eC eN φ))

private lemma encodeForm_injective {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (eP : ∀ n, Encodable (Pred n)) (eC : Encodable Cons) (eN : Encodable Nom) :
    Function.Injective (encodeForm eP eC eN) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | bot =>
    cases ψ <;> simp only [encodeForm] at h
    · rfl
    all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | pred P args =>
    cases ψ with
    | pred P' args' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rcases h with ⟨_, hn, hP, hargs⟩
      subst hn
      have hPeq := (@Encodable.encode_inj _ (eP _) _ _).mp hP
      have hlist := encodeNatList_injective hargs
      have hfn := List.ofFn_injective hlist
      have hargseq : args = args' := funext fun i ↦
        encodeObjAtom_injective eC (congrFun hfn i)
      rw [hPeq, hargseq]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | eq η₁ η₂ =>
    cases ψ with
    | eq η₁' η₂' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [encodeObjAtom_injective eC h.2.1, encodeObjAtom_injective eC h.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | tenseAtom ξ =>
    cases ψ with
    | tenseAtom ξ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [encodeTenseAtom_injective eN h.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | tenseIota x φ ih =>
    cases ψ with
    | tenseIota x' φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [h.2.1, ih h.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | neg φ ih =>
    cases ψ with
    | neg φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [ih h.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [ih₁ h.2.1, ih₂ h.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | future φ ih =>
    cases ψ with
    | future φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [ih h.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | past φ ih =>
    cases ψ with
    | past φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [ih h.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | ex x φ ih =>
    cases ψ with
    | ex x' φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [h.2.1, ih h.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | lambdaAtom x ψ₀ η ih =>
    cases ψ with
    | lambdaAtom x' ψ₀' η' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [h.2.1, ih h.2.2.1, encodeObjAtom_injective eC h.2.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | lambdaIota x ψ₀ y φ ih₁ ih₂ =>
    cases ψ with
    | lambdaIota x' ψ₀' y' φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [h.2.1, ih₁ h.2.2.1, h.2.2.2.1, ih₂ h.2.2.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | atAtom ξ φ ih =>
    cases ψ with
    | atAtom ξ' φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [encodeTenseAtom_injective eN h.2.1, ih h.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | atIota x θ φ ih₁ ih₂ =>
    cases ψ with
    | atIota x' θ' φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [h.2.1, ih₁ h.2.2.1, ih₂ h.2.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | down x φ ih =>
    cases ψ with
    | down x' φ' =>
      simp only [encodeForm, Nat.pair_eq_pair] at h
      rw [h.2.1, ih h.2.2]
    | _ => simp only [encodeForm] at h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)

instance instCountableObjAtom {Cons : Type v} [Countable Cons] : Countable (ObjAtom Cons) := by
  classical
  have eC : Encodable Cons := (nonempty_encodable Cons).some
  exact (encodeObjAtom_injective eC).countable

instance instCountableTenseAtom {Nom : Type w} [Countable Nom] : Countable (TenseAtom Nom) := by
  classical
  have eN : Encodable Nom := (nonempty_encodable Nom).some
  exact (encodeTenseAtom_injective eN).countable

instance instCountableForm {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] :
    Countable (Form Pred Cons Nom) := by
  classical
  have eP : ∀ n, Encodable (Pred n) := fun n ↦ (nonempty_encodable (Pred n)).some
  have eC : Encodable Cons := (nonempty_encodable Cons).some
  have eN : Encodable Nom := (nonempty_encodable Nom).some
  exact (encodeForm_injective eP eC eN).countable

end CountableEncoding

/-! ### Functorial Signature Morphisms and Partial Restriction -/

section SignatureMorphisms

/-- Map constants inside an `ObjAtom`. -/
def ObjAtom.map {Cons₁ : Type v} {Cons₂ : Type v'} (fC : Cons₁ → Cons₂) :
    ObjAtom Cons₁ → ObjAtom Cons₂
  | .fvar a => .fvar a
  | .cons c => .cons (fC c)
  | .bvar x => .bvar x

/-- Partially restrict constants inside an `ObjAtom`. -/
def ObjAtom.restrict {Cons₁ : Type v} {Cons₂ : Type v'} (gC : Cons₂ → Option Cons₁) :
    ObjAtom Cons₂ → Option (ObjAtom Cons₁)
  | .fvar a => some (.fvar a)
  | .cons c => (gC c).map .cons
  | .bvar x => some (.bvar x)

/-- Map nominals inside a `TenseAtom`. -/
def TenseAtom.map {Nom₁ : Type w} {Nom₂ : Type w'} (fN : Nom₁ → Nom₂) :
    TenseAtom Nom₁ → TenseAtom Nom₂
  | .tvar x => .tvar x
  | .nom j => .nom (fN j)

/-- Partially restrict nominals inside a `TenseAtom`. -/
def TenseAtom.restrict {Nom₁ : Type w} {Nom₂ : Type w'} (gN : Nom₂ → Option Nom₁) :
    TenseAtom Nom₂ → Option (TenseAtom Nom₁)
  | .tvar x => some (.tvar x)
  | .nom j => (gN j).map .nom

/-- Functorially map non-logical symbols of a formula along `(fP, fC, fN)`. -/
def Form.mapSymbols {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
    {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
    (fP : ∀ {n : ℕ}, Pred₁ n → Pred₂ n) (fC : Cons₁ → Cons₂) (fN : Nom₁ → Nom₂) :
    Form Pred₁ Cons₁ Nom₁ → Form Pred₂ Cons₂ Nom₂
  | .bot => .bot
  | .pred P args => .pred (fP P) (fun i ↦ (args i).map fC)
  | .eq η₁ η₂ => .eq (η₁.map fC) (η₂.map fC)
  | .tenseAtom ξ => .tenseAtom (ξ.map fN)
  | .tenseIota x φ => .tenseIota x (φ.mapSymbols fP fC fN)
  | .neg φ => .neg (φ.mapSymbols fP fC fN)
  | .and φ ψ => .and (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN)
  | .future φ => .future (φ.mapSymbols fP fC fN)
  | .past φ => .past (φ.mapSymbols fP fC fN)
  | .ex x φ => .ex x (φ.mapSymbols fP fC fN)
  | .lambdaAtom x ψ η => .lambdaAtom x (ψ.mapSymbols fP fC fN) (η.map fC)
  | .lambdaIota x ψ y φ => .lambdaIota x (ψ.mapSymbols fP fC fN) y (φ.mapSymbols fP fC fN)
  | .atAtom ξ φ => .atAtom (ξ.map fN) (φ.mapSymbols fP fC fN)
  | .atIota x θ φ => .atIota x (θ.mapSymbols fP fC fN) (φ.mapSymbols fP fC fN)
  | .down x φ => .down x (φ.mapSymbols fP fC fN)

private def restrictTuple {Cons₁ : Type v} {Cons₂ : Type v'} (gC : Cons₂ → Option Cons₁) :
    ∀ {n : ℕ}, (Fin n → ObjAtom Cons₂) → Option (Fin n → ObjAtom Cons₁)
  | 0, _ => some Fin.elim0
  | _ + 1, args =>
    Option.bind ((args 0).restrict gC) fun hd ↦
      Option.map (Fin.cons hd) (restrictTuple gC (fun i ↦ args i.succ))

private lemma restrictTuple_spec {Cons₁ : Type v} {Cons₂ : Type v'}
    (fC : Cons₁ → Cons₂) (gC : Cons₂ → Option Cons₁) :
    ∀ {n : ℕ} (args : Fin n → ObjAtom Cons₂),
      (∀ i c, c ∈ (args i).consSet → ∃ c₀, gC c = some c₀ ∧ fC c₀ = c) →
      ∃ args₀ : Fin n → ObjAtom Cons₁,
        restrictTuple gC args = some args₀ ∧ (fun i ↦ (args₀ i).map fC) = args
  | 0, args, _ =>
    ⟨Fin.elim0, rfl, funext fun i ↦ i.elim0⟩
  | _ + 1, args, h => by
    have h0 : ∃ hd : ObjAtom Cons₁,
        (args 0).restrict gC = some hd ∧ hd.map fC = args 0 := by
      cases harg : args 0 with
      | fvar a => exact ⟨.fvar a, rfl, by simp [ObjAtom.map]⟩
      | bvar x => exact ⟨.bvar x, rfl, by simp [ObjAtom.map]⟩
      | cons c =>
        rcases h 0 c (by simp [harg]) with ⟨c₀, hg, hf⟩
        exact ⟨.cons c₀, by simp [ObjAtom.restrict, hg], by simp [ObjAtom.map, hf]⟩
    have htl : ∃ tl : Fin _ → ObjAtom Cons₁,
        restrictTuple gC (fun i ↦ args i.succ) = some tl ∧
          (fun i ↦ (tl i).map fC) = (fun i ↦ args i.succ) :=
      restrictTuple_spec fC gC (fun i ↦ args i.succ) fun i c hc ↦ h i.succ c hc
    rcases h0 with ⟨hd, hhd1, hhd2⟩
    rcases htl with ⟨tl, htl1, htl2⟩
    refine ⟨Fin.cons hd tl, ?_, ?_⟩
    · simp [restrictTuple, hhd1, htl1]
    · funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hhd2]
      · simp [congrFun htl2 j]

/-- Partially restrict non-logical symbols of a formula along `(gP, gC, gN)`. -/
def Form.restrictSymbols {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
    {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
    (gP : ∀ {n : ℕ}, Pred₂ n → Option (Pred₁ n))
    (gC : Cons₂ → Option Cons₁) (gN : Nom₂ → Option Nom₁) :
    Form Pred₂ Cons₂ Nom₂ → Option (Form Pred₁ Cons₁ Nom₁)
  | .bot => some .bot
  | .pred P args =>
    Option.bind (gP P) fun P' ↦ Option.map (.pred P') (restrictTuple gC args)
  | .eq η₁ η₂ =>
    Option.bind (η₁.restrict gC) fun η₁' ↦ Option.map (.eq η₁') (η₂.restrict gC)
  | .tenseAtom ξ => Option.map .tenseAtom (ξ.restrict gN)
  | .tenseIota x φ => (φ.restrictSymbols gP gC gN).map (.tenseIota x)
  | .neg φ => (φ.restrictSymbols gP gC gN).map .neg
  | .and φ ψ =>
    Option.bind (φ.restrictSymbols gP gC gN) fun φ' ↦
      Option.map (.and φ') (ψ.restrictSymbols gP gC gN)
  | .future φ => (φ.restrictSymbols gP gC gN).map .future
  | .past φ => (φ.restrictSymbols gP gC gN).map .past
  | .ex x φ => (φ.restrictSymbols gP gC gN).map (.ex x)
  | .lambdaAtom x ψ η =>
    Option.bind (ψ.restrictSymbols gP gC gN) fun ψ' ↦
      Option.map (.lambdaAtom x ψ') (η.restrict gC)
  | .lambdaIota x ψ y φ =>
    Option.bind (ψ.restrictSymbols gP gC gN) fun ψ' ↦
      Option.map (.lambdaIota x ψ' y) (φ.restrictSymbols gP gC gN)
  | .atAtom ξ φ =>
    Option.bind (ξ.restrict gN) fun ξ' ↦
      Option.map (.atAtom ξ') (φ.restrictSymbols gP gC gN)
  | .atIota x θ φ =>
    Option.bind (θ.restrictSymbols gP gC gN) fun θ' ↦
      Option.map (.atIota x θ') (φ.restrictSymbols gP gC gN)
  | .down x φ => (φ.restrictSymbols gP gC gN).map (.down x)

lemma Form.restrictSymbols_spec {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
    {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
    (fP : ∀ {n : ℕ}, Pred₁ n → Pred₂ n) (fC : Cons₁ → Cons₂) (fN : Nom₁ → Nom₂)
    (gP : ∀ {n : ℕ}, Pred₂ n → Option (Pred₁ n))
    (gC : Cons₂ → Option Cons₁) (gN : Nom₂ → Option Nom₁)
    (φ : Form Pred₂ Cons₂ Nom₂)
    (hP : ∀ {n} (P : Pred₂ n), (⟨n, P⟩ : Σ m, Pred₂ m) ∈ φ.preds →
      ∃ P₀, gP P = some P₀ ∧ fP P₀ = P)
    (hC : ∀ c ∈ φ.consSet, ∃ c₀, gC c = some c₀ ∧ fC c₀ = c)
    (hN : ∀ j ∈ φ.noms, ∃ j₀, gN j = some j₀ ∧ fN j₀ = j) :
    ∃ φ₀ : Form Pred₁ Cons₁ Nom₁,
      φ.restrictSymbols gP gC gN = some φ₀ ∧ φ₀.mapSymbols fP fC fN = φ := by
  have hAtObj : ∀ η : ObjAtom Cons₂,
      (∀ c ∈ η.consSet, ∃ c₀, gC c = some c₀ ∧ fC c₀ = c) →
      ∃ η₀, η.restrict gC = some η₀ ∧ η₀.map fC = η := by
    intro η hη; cases η with
    | fvar a => exact ⟨.fvar a, rfl, rfl⟩
    | bvar x => exact ⟨.bvar x, rfl, rfl⟩
    | cons c =>
      rcases hη c (by simp) with ⟨c₀, hg, hf⟩
      exact ⟨.cons c₀, by simp [ObjAtom.restrict, hg], by simp [ObjAtom.map, hf]⟩
  have hAtT : ∀ ξ : TenseAtom Nom₂,
      (∀ j ∈ ξ.nomSet, ∃ j₀, gN j = some j₀ ∧ fN j₀ = j) →
      ∃ ξ₀, ξ.restrict gN = some ξ₀ ∧ ξ₀.map fN = ξ := by
    intro ξ hξ; cases ξ with
    | tvar x => exact ⟨.tvar x, rfl, rfl⟩
    | nom j =>
      rcases hξ j (by simp) with ⟨j₀, hg, hf⟩
      exact ⟨.nom j₀, by simp [TenseAtom.restrict, hg], by simp [TenseAtom.map, hf]⟩
  induction φ with
  | bot => exact ⟨.bot, rfl, rfl⟩
  | pred P args =>
    rcases hP P (by simp) with ⟨P₀, hgP, hfP⟩
    rcases restrictTuple_spec fC gC args fun i c hc ↦
      hC c (by simp only [Form.consSet_pred, Set.mem_iUnion]; exact ⟨i, hc⟩) with
      ⟨args₀, hga, hfa⟩
    exact ⟨.pred P₀ args₀, by simp [Form.restrictSymbols, hgP, hga],
      by simp [Form.mapSymbols, hfP, hfa]⟩
  | eq η₁ η₂ =>
    rcases hAtObj η₁ (fun c hc ↦ hC c (by simp [hc])) with ⟨η₁', h₁, hf₁⟩
    rcases hAtObj η₂ (fun c hc ↦ hC c (by simp [hc])) with ⟨η₂', h₂, hf₂⟩
    exact ⟨.eq η₁' η₂', by simp [Form.restrictSymbols, h₁, h₂],
      by simp [Form.mapSymbols, hf₁, hf₂]⟩
  | tenseAtom ξ =>
    rcases hAtT ξ (fun j hj ↦ hN j (by simpa using hj)) with ⟨ξ₀, hg, hf⟩
    exact ⟨.tenseAtom ξ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩
  | tenseIota x φ ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simpa using h)) with ⟨φ₀, hg, hf⟩
    exact ⟨.tenseIota x φ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩
  | neg φ ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simpa using h)) with ⟨φ₀, hg, hf⟩
    exact ⟨.neg φ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩
  | and φ ψ ih₁ ih₂ =>
    rcases ih₁ (fun P h ↦ hP P (by simp [h])) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simp [h])) with ⟨φ₀, hg₁, hf₁⟩
    rcases ih₂ (fun P h ↦ hP P (by simp [h])) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simp [h])) with ⟨ψ₀, hg₂, hf₂⟩
    exact ⟨.and φ₀ ψ₀, by simp [Form.restrictSymbols, hg₁, hg₂],
      by simp [Form.mapSymbols, hf₁, hf₂]⟩
  | future φ ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simpa using h)) with ⟨φ₀, hg, hf⟩
    exact ⟨.future φ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩
  | past φ ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simpa using h)) with ⟨φ₀, hg, hf⟩
    exact ⟨.past φ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩
  | ex x φ ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simpa using h)) with ⟨φ₀, hg, hf⟩
    exact ⟨.ex x φ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩
  | lambdaAtom x ψ η ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simpa using h)) with ⟨ψ₀, hg₁, hf₁⟩
    rcases hAtObj η (fun c hc ↦ hC c (by simp [hc])) with ⟨η₀, hg₂, hf₂⟩
    exact ⟨.lambdaAtom x ψ₀ η₀, by simp [Form.restrictSymbols, hg₁, hg₂],
      by simp [Form.mapSymbols, hf₁, hf₂]⟩
  | lambdaIota x ψ y φ ih₁ ih₂ =>
    rcases ih₁ (fun P h ↦ hP P (by simp [h])) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simp [h])) with ⟨ψ₀, hg₁, hf₁⟩
    rcases ih₂ (fun P h ↦ hP P (by simp [h])) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simp [h])) with ⟨φ₀, hg₂, hf₂⟩
    exact ⟨.lambdaIota x ψ₀ y φ₀, by simp [Form.restrictSymbols, hg₁, hg₂],
      by simp [Form.mapSymbols, hf₁, hf₂]⟩
  | atAtom ξ φ ih =>
    rcases hAtT ξ (fun j hj ↦ hN j (by simp [hj])) with ⟨ξ₀, hg₁, hf₁⟩
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simp [h])) with ⟨φ₀, hg₂, hf₂⟩
    exact ⟨.atAtom ξ₀ φ₀, by simp [Form.restrictSymbols, hg₁, hg₂],
      by simp [Form.mapSymbols, hf₁, hf₂]⟩
  | atIota x θ φ ih₁ ih₂ =>
    rcases ih₁ (fun P h ↦ hP P (by simp [h])) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simp [h])) with ⟨θ₀, hg₁, hf₁⟩
    rcases ih₂ (fun P h ↦ hP P (by simp [h])) (fun c h ↦ hC c (by simp [h]))
      (fun j h ↦ hN j (by simp [h])) with ⟨φ₀, hg₂, hf₂⟩
    exact ⟨.atIota x θ₀ φ₀, by simp [Form.restrictSymbols, hg₁, hg₂],
      by simp [Form.mapSymbols, hf₁, hf₂]⟩
  | down x φ ih =>
    rcases ih (fun P h ↦ hP P (by simpa using h)) (fun c h ↦ hC c (by simpa using h))
      (fun j h ↦ hN j (by simpa using h)) with ⟨φ₀, hg, hf⟩
    exact ⟨.down x φ₀, by simp [Form.restrictSymbols, hg], by simp [Form.mapSymbols, hf]⟩

section MapSimp

variable {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
  {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
  (fP : ∀ {n : ℕ}, Pred₁ n → Pred₂ n) (fC : Cons₁ → Cons₂) (fN : Nom₁ → Nom₂)

@[simp] lemma ObjAtom.map_fvar (a : ℕ) : (ObjAtom.fvar a).map fC = .fvar a := by
  simp [ObjAtom.map]
@[simp] lemma ObjAtom.map_cons (c : Cons₁) : (ObjAtom.cons c).map fC = .cons (fC c) := by
  simp [ObjAtom.map]
@[simp] lemma ObjAtom.map_bvar (x : ℕ) : (ObjAtom.bvar x).map fC = .bvar x := by
  simp [ObjAtom.map]
@[simp] lemma TenseAtom.map_tvar (x : ℕ) : (TenseAtom.tvar x).map fN = .tvar x := by
  simp [TenseAtom.map]
@[simp] lemma TenseAtom.map_nom (j : Nom₁) : (TenseAtom.nom j).map fN = .nom (fN j) := by
  simp [TenseAtom.map]

@[simp] lemma ObjAtom.isFreeOrCons_map (η : ObjAtom Cons₁) :
    (η.map fC).isFreeOrCons = η.isFreeOrCons := by
  cases η <;> simp [ObjAtom.map]

@[simp] lemma ObjAtom.bvarSet_map (η : ObjAtom Cons₁) :
    (η.map fC).bvarSet = η.bvarSet := by
  cases η <;> simp [ObjAtom.map]

@[simp] lemma ObjAtom.fvarSet_map (η : ObjAtom Cons₁) :
    (η.map fC).fvarSet = η.fvarSet := by
  cases η <;> simp [ObjAtom.map]

@[simp] lemma ObjAtom.consSet_map (η : ObjAtom Cons₁) :
    (η.map fC).consSet = fC '' η.consSet := by
  cases η <;> simp [ObjAtom.map]

@[simp] lemma TenseAtom.tvarSet_map (ξ : TenseAtom Nom₁) :
    (ξ.map fN).tvarSet = ξ.tvarSet := by
  cases ξ <;> simp [TenseAtom.map]

@[simp] lemma TenseAtom.nomSet_map (ξ : TenseAtom Nom₁) :
    (ξ.map fN).nomSet = fN '' ξ.nomSet := by
  cases ξ <;> simp [TenseAtom.map]

@[simp] lemma Form.mapSymbols_bot :
    (.bot : Form Pred₁ Cons₁ Nom₁).mapSymbols fP fC fN = .bot := by simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_pred {n : ℕ} (P : Pred₁ n) (args : Fin n → ObjAtom Cons₁) :
    (Form.pred P args).mapSymbols fP fC fN = .pred (fP P) (fun i ↦ (args i).map fC) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_eq (η₁ η₂ : ObjAtom Cons₁) :
    (Form.eq η₁ η₂ : Form Pred₁ Cons₁ Nom₁).mapSymbols fP fC fN =
      .eq (η₁.map fC) (η₂.map fC) := by simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_tenseAtom (ξ : TenseAtom Nom₁) :
    (Form.tenseAtom ξ : Form Pred₁ Cons₁ Nom₁).mapSymbols fP fC fN = .tenseAtom (ξ.map fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_tenseIota (x : ℕ) (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.tenseIota x φ).mapSymbols fP fC fN = .tenseIota x (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_neg (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.neg φ).mapSymbols fP fC fN = .neg (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_and (φ ψ : Form Pred₁ Cons₁ Nom₁) :
    (Form.and φ ψ).mapSymbols fP fC fN =
      .and (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN) := by simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_future (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.future φ).mapSymbols fP fC fN = .future (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_past (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.past φ).mapSymbols fP fC fN = .past (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_ex (x : ℕ) (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.ex x φ).mapSymbols fP fC fN = .ex x (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_lambdaAtom (x : ℕ) (ψ : Form Pred₁ Cons₁ Nom₁) (η : ObjAtom Cons₁) :
    (Form.lambdaAtom x ψ η).mapSymbols fP fC fN =
      .lambdaAtom x (ψ.mapSymbols fP fC fN) (η.map fC) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_lambdaIota (x : ℕ) (ψ : Form Pred₁ Cons₁ Nom₁)
    (y : ℕ) (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.lambdaIota x ψ y φ).mapSymbols fP fC fN =
      .lambdaIota x (ψ.mapSymbols fP fC fN) y (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_atAtom (ξ : TenseAtom Nom₁) (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.atAtom ξ φ).mapSymbols fP fC fN = .atAtom (ξ.map fN) (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
lemma Form.mapSymbols_atNom (j : Nom₁) (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.atNom j φ).mapSymbols fP fC fN = .atNom (fN j) (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_atIota (x : ℕ) (θ φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.atIota x θ φ).mapSymbols fP fC fN =
      .atIota x (θ.mapSymbols fP fC fN) (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_down (x : ℕ) (φ : Form Pred₁ Cons₁ Nom₁) :
    (Form.down x φ).mapSymbols fP fC fN = .down x (φ.mapSymbols fP fC fN) := by
  simp [Form.mapSymbols]
@[simp] lemma Form.mapSymbols_neq (η₁ η₂ : ObjAtom Cons₁) :
    (Form.neq η₁ η₂ : Form Pred₁ Cons₁ Nom₁).mapSymbols fP fC fN =
      .neq (η₁.map fC) (η₂.map fC) := by
  simp [Form.neq_def]
@[simp] lemma Form.mapSymbols_top :
    (.top : Form Pred₁ Cons₁ Nom₁).mapSymbols fP fC fN = .top := by
  simp [Form.top_def]
@[simp] lemma Form.mapSymbols_or (φ ψ : Form Pred₁ Cons₁ Nom₁) :
    (Form.or φ ψ).mapSymbols fP fC fN =
      .or (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN) := by
  simp [Form.or_def]
@[simp] lemma Form.mapSymbols_imp (φ ψ : Form Pred₁ Cons₁ Nom₁) :
    (Form.imp φ ψ).mapSymbols fP fC fN =
      .imp (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN) := by
  simp [Form.imp_def, Form.or_def]

lemma Form.mapSymbols_eq_atNom {θ₀ : Form Pred₁ Cons₁ Nom₁} {j : Nom₂}
    {χ : Form Pred₂ Cons₂ Nom₂} (h : θ₀.mapSymbols fP fC fN = .atNom j χ) :
    ∃ n₀ χ₀, θ₀ = .atNom n₀ χ₀ ∧ fN n₀ = j ∧ χ₀.mapSymbols fP fC fN = χ := by
  cases θ₀ with
  | atAtom ξ₀ χ₀ =>
    cases ξ₀ with
    | nom n₀ =>
      rw [Form.mapSymbols_atNom] at h
      injection h with h1 hχ₀
      injection h1 with hn₀
      exact ⟨n₀, χ₀, rfl, hn₀, hχ₀⟩
    | tvar x =>
      rw [Form.mapSymbols_atAtom, TenseAtom.map_tvar] at h
      cases h
  | bot | pred _ _ | eq _ _ | tenseAtom _ | tenseIota _ _ | neg _ | and _ _ | future _
  | past _ | ex _ _ | lambdaAtom _ _ _ | lambdaIota _ _ _ _ | atIota _ _ _ | down _ _ =>
    simp [Form.mapSymbols] at h

lemma Form.mapSymbols_eq_neg_atNom {θ₀ : Form Pred₁ Cons₁ Nom₁} {j : Nom₂}
    {χ : Form Pred₂ Cons₂ Nom₂} (h : θ₀.mapSymbols fP fC fN = .neg (.atNom j χ)) :
    ∃ n₀ χ₀, θ₀ = .neg (.atNom n₀ χ₀) ∧ fN n₀ = j ∧ χ₀.mapSymbols fP fC fN = χ := by
  cases θ₀ with
  | neg ψ₀ =>
    rw [Form.mapSymbols_neg] at h
    injection h with hψ₀
    rcases Form.mapSymbols_eq_atNom fP fC fN hψ₀ with ⟨n₀, χ₀, rfl, hn₀, hχ₀⟩
    exact ⟨n₀, χ₀, rfl, hn₀, hχ₀⟩
  | bot | pred _ _ | eq _ _ | tenseAtom _ | tenseIota _ _ | and _ _ | future _
  | past _ | ex _ _ | lambdaAtom _ _ _ | lambdaIota _ _ _ _ | atAtom _ _ | atIota _ _ _
  | down _ _ =>
    simp [Form.mapSymbols] at h

lemma ObjAtom.map_injective (hfC : Function.Injective fC) :
    Function.Injective (ObjAtom.map fC) := by
  intro a b h
  cases a <;> cases b <;> simp only [ObjAtom.map_fvar, ObjAtom.map_cons, ObjAtom.map_bvar] at h
  all_goals first
    | (injection h with h1; subst h1; rfl)
    | (injection h with h1; exact congrArg ObjAtom.cons (hfC h1))
    | cases h

lemma TenseAtom.map_injective (hfN : Function.Injective fN) :
    Function.Injective (TenseAtom.map fN) := by
  intro a b h
  cases a <;> cases b <;> simp only [TenseAtom.map_tvar, TenseAtom.map_nom] at h
  all_goals first
    | (injection h with h1; subst h1; rfl)
    | (injection h with h1; exact congrArg TenseAtom.nom (hfN h1))
    | cases h

lemma Form.mapSymbols_injective (hfP : ∀ {n : ℕ}, Function.Injective (@fP n))
    (hfC : Function.Injective fC) (hfN : Function.Injective fN) :
    Function.Injective (Form.mapSymbols (Pred₁ := Pred₁) (Cons₁ := Cons₁) (Nom₁ := Nom₁)
      (Pred₂ := Pred₂) (Cons₂ := Cons₂) (Nom₂ := Nom₂) fP fC fN) := by
  intro φ₁ φ₂ h
  induction φ₁ generalizing φ₂ with
  | bot =>
    cases φ₂ with
    | bot => rfl
    | _ => simp [Form.mapSymbols] at h
  | pred P₁ args₁ =>
    cases φ₂ with
    | pred P₂ args₂ =>
      rw [Form.mapSymbols_pred, Form.mapSymbols_pred] at h
      injection h with hn hP hargs
      subst hn
      congr 1
      · exact hfP (eq_of_heq hP)
      · funext i
        exact ObjAtom.map_injective fC hfC (congrFun (eq_of_heq hargs) i)
    | _ => simp [Form.mapSymbols] at h
  | eq a₁ b₁ =>
    cases φ₂ with
    | eq a₂ b₂ =>
      rw [Form.mapSymbols_eq, Form.mapSymbols_eq] at h
      injection h with h1 h2
      exact congrArg₂ Form.eq (ObjAtom.map_injective fC hfC h1) (ObjAtom.map_injective fC hfC h2)
    | _ => simp [Form.mapSymbols] at h
  | tenseAtom ξ₁ =>
    cases φ₂ with
    | tenseAtom ξ₂ =>
      rw [Form.mapSymbols_tenseAtom, Form.mapSymbols_tenseAtom] at h
      exact congrArg Form.tenseAtom (TenseAtom.map_injective fN hfN (Form.tenseAtom.inj h))
    | _ => simp [Form.mapSymbols] at h
  | tenseIota x₁ ψ₁ ih =>
    cases φ₂ with
    | tenseIota x₂ ψ₂ =>
      rw [Form.mapSymbols_tenseIota, Form.mapSymbols_tenseIota] at h
      injection h with h1 h2
      subst h1
      exact congrArg _ (ih h2)
    | _ => simp [Form.mapSymbols] at h
  | neg ψ₁ ih =>
    cases φ₂ with
    | neg ψ₂ =>
      rw [Form.mapSymbols_neg, Form.mapSymbols_neg] at h
      exact congrArg _ (ih (Form.neg.inj h))
    | _ => simp [Form.mapSymbols] at h
  | and a₁ b₁ iha ihb =>
    cases φ₂ with
    | and a₂ b₂ =>
      rw [Form.mapSymbols_and, Form.mapSymbols_and] at h
      injection h with h1 h2
      exact congrArg₂ Form.and (iha h1) (ihb h2)
    | _ => simp [Form.mapSymbols] at h
  | future ψ₁ ih =>
    cases φ₂ with
    | future ψ₂ =>
      rw [Form.mapSymbols_future, Form.mapSymbols_future] at h
      exact congrArg _ (ih (Form.future.inj h))
    | _ => simp [Form.mapSymbols] at h
  | past ψ₁ ih =>
    cases φ₂ with
    | past ψ₂ =>
      rw [Form.mapSymbols_past, Form.mapSymbols_past] at h
      exact congrArg _ (ih (Form.past.inj h))
    | _ => simp [Form.mapSymbols] at h
  | ex x₁ ψ₁ ih =>
    cases φ₂ with
    | ex x₂ ψ₂ =>
      rw [Form.mapSymbols_ex, Form.mapSymbols_ex] at h
      injection h with h1 h2
      subst h1
      exact congrArg _ (ih h2)
    | _ => simp [Form.mapSymbols] at h
  | lambdaAtom x₁ ψ₁ η₁ ih =>
    cases φ₂ with
    | lambdaAtom x₂ ψ₂ η₂ =>
      rw [Form.mapSymbols_lambdaAtom, Form.mapSymbols_lambdaAtom] at h
      injection h with h1 h2 h3
      subst h1
      exact congrArg₂ (Form.lambdaAtom x₁) (ih h2) (ObjAtom.map_injective fC hfC h3)
    | _ => simp [Form.mapSymbols] at h
  | lambdaIota x₁ ψ₁ y₁ χ₁ ihψ ihχ =>
    cases φ₂ with
    | lambdaIota x₂ ψ₂ y₂ χ₂ =>
      rw [Form.mapSymbols_lambdaIota, Form.mapSymbols_lambdaIota] at h
      injection h with h1 h2 h3 h4
      subst h1; subst h3
      exact congrArg₂ (fun a b ↦ Form.lambdaIota x₁ a y₁ b) (ihψ h2) (ihχ h4)
    | _ => simp [Form.mapSymbols] at h
  | atAtom ξ₁ ψ₁ ih =>
    cases φ₂ with
    | atAtom ξ₂ ψ₂ =>
      rw [Form.mapSymbols_atAtom, Form.mapSymbols_atAtom] at h
      injection h with h1 h2
      exact congrArg₂ Form.atAtom (TenseAtom.map_injective fN hfN h1) (ih h2)
    | _ => simp [Form.mapSymbols] at h
  | atIota x₁ θ₁ ψ₁ ihθ ihψ =>
    cases φ₂ with
    | atIota x₂ θ₂ ψ₂ =>
      rw [Form.mapSymbols_atIota, Form.mapSymbols_atIota] at h
      injection h with h1 h2 h3
      subst h1
      exact congrArg₂ (Form.atIota x₁) (ihθ h2) (ihψ h3)
    | _ => simp [Form.mapSymbols] at h
  | down x₁ ψ₁ ih =>
    cases φ₂ with
    | down x₂ ψ₂ =>
      rw [Form.mapSymbols_down, Form.mapSymbols_down] at h
      injection h with h1 h2
      subst h1
      exact congrArg _ (ih h2)
    | _ => simp [Form.mapSymbols] at h

lemma Form.mapSymbols_eq_tenseAtom_nom {θ₀ : Form Pred₁ Cons₁ Nom₁} {j : Nom₂}
    (h : θ₀.mapSymbols fP fC fN = .tenseAtom (.nom j)) :
    ∃ n₀, θ₀ = .tenseAtom (.nom n₀) ∧ fN n₀ = j := by
  cases θ₀ with
  | tenseAtom ξ₀ =>
    cases ξ₀ with
    | nom n₀ =>
      rw [Form.mapSymbols_tenseAtom, TenseAtom.map_nom] at h
      injection h with h1
      injection h1 with hn₀
      exact ⟨n₀, rfl, hn₀⟩
    | tvar x =>
      rw [Form.mapSymbols_tenseAtom, TenseAtom.map_tvar] at h
      cases h
  | bot | pred _ _ | eq _ _ | tenseIota _ _ | neg _ | and _ _ | future _
  | past _ | ex _ _ | lambdaAtom _ _ _ | lambdaIota _ _ _ _ | atAtom _ _ | atIota _ _ _
  | down _ _ =>
    simp [Form.mapSymbols] at h

lemma Form.mapSymbols_eq_eq_cons {θ₀ : Form Pred₁ Cons₁ Nom₁} {c₁ c₂ : Cons₂}
    (h : θ₀.mapSymbols fP fC fN = .eq (.cons c₁) (.cons c₂)) :
    ∃ d₁ d₂, θ₀ = .eq (.cons d₁) (.cons d₂) ∧ fC d₁ = c₁ ∧ fC d₂ = c₂ := by
  cases θ₀ with
  | eq a b =>
    rw [Form.mapSymbols_eq] at h
    injection h with ha hb
    cases a with
    | cons d₁ =>
      cases b with
      | cons d₂ =>
        rw [ObjAtom.map_cons] at ha hb
        exact ⟨d₁, d₂, rfl, ObjAtom.cons.inj ha, ObjAtom.cons.inj hb⟩
      | _ => simp [ObjAtom.map] at hb
    | _ => simp [ObjAtom.map] at ha
  | bot | pred _ _ | tenseAtom _ | tenseIota _ _ | neg _ | and _ _ | future _
  | past _ | ex _ _ | lambdaAtom _ _ _ | lambdaIota _ _ _ _ | atAtom _ _ | atIota _ _ _
  | down _ _ =>
    simp [Form.mapSymbols] at h

lemma Form.mapSymbols_eq_pred1 {θ₀ : Form Pred₁ Cons₁ Nom₁} {p : Pred₂ 1} {c : Cons₂}
    (h : θ₀.mapSymbols fP fC fN = .pred (n := 1) p (fun _ ↦ .cons c)) :
    ∃ (p₀ : Pred₁ 1) (c₀ : Cons₁),
      θ₀ = .pred (n := 1) p₀ (fun _ ↦ .cons c₀) ∧ fP p₀ = p ∧ fC c₀ = c := by
  cases θ₀ with
  | pred q args =>
    rw [Form.mapSymbols_pred] at h
    injection h with hn hP hargs
    subst hn
    have hP' : fP q = p := eq_of_heq hP
    have hargs' : (fun i ↦ (args i).map fC) = fun _ ↦ .cons c := eq_of_heq hargs
    have h0 := congrFun hargs' 0
    cases harg0 : args 0 with
    | fvar a => simp [harg0] at h0
    | bvar x => simp [harg0] at h0
    | cons c₀ =>
      simp only [harg0, ObjAtom.map_cons, ObjAtom.cons.injEq] at h0
      refine ⟨q, c₀, ?_, hP', h0⟩
      congr 1
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact harg0
  | bot | eq _ _ | tenseAtom _ | tenseIota _ _ | neg _ | and _ _ | future _
  | past _ | ex _ _ | lambdaAtom _ _ _ | lambdaIota _ _ _ _ | atAtom _ _ | atIota _ _ _
  | down _ _ =>
    simp [Form.mapSymbols] at h

@[simp] lemma Form.freeBVars_mapSymbols (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).freeBVars = φ.freeBVars := by
  induction φ <;> simp [Form.mapSymbols, *]

@[simp] lemma Form.freeTVars_mapSymbols (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).freeTVars = φ.freeTVars := by
  induction φ <;> simp [Form.mapSymbols, *]

@[simp] lemma Form.fvars_mapSymbols (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).fvars = φ.fvars := by
  induction φ <;> simp [Form.mapSymbols, *]

@[simp] lemma Form.consSet_mapSymbols (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).consSet = fC '' φ.consSet := by
  induction φ <;> simp [Form.mapSymbols, Set.image_union, Set.image_iUnion, *]

@[simp] lemma Form.noms_mapSymbols (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).noms = fN '' φ.noms := by
  induction φ <;> simp [Form.mapSymbols, Set.image_union, *]

@[simp] lemma Form.preds_mapSymbols (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).preds = (fun p ↦ ⟨p.1, fP p.2⟩) '' φ.preds := by
  induction φ <;> simp [Form.mapSymbols, Set.image_union, *]

lemma Form.noFreeBinders_mapSymbols_iff (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.mapSymbols fP fC fN).NoFreeBinders ↔ φ.NoFreeBinders := by
  simp [Form.noFreeBinders_iff]

lemma Form.substBVar_mapSymbols (x : ℕ) (η : ObjAtom Cons₁) (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.substBVar x η).mapSymbols fP fC fN =
      (φ.mapSymbols fP fC fN).substBVar x (η.map fC) := by
  have hAt : ∀ a : ObjAtom Cons₁,
      (a.substBVar x η).map fC = (a.map fC).substBVar x (η.map fC) := by
    intro a; cases a with
    | fvar _ | cons _ => simp [ObjAtom.map]
    | bvar y => by_cases hy : y = x <;> simp [ObjAtom.map, hy]
  induction φ with
  | bot | tenseAtom _ => simp [Form.mapSymbols]
  | pred _ _ => simp [Form.mapSymbols, hAt]
  | eq _ _ => simp [Form.mapSymbols, hAt]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [Form.mapSymbols, ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [Form.mapSymbols, ih₁, ih₂]
  | ex y _ ih => by_cases hy : y = x <;> simp [Form.mapSymbols, hy, ih]
  | lambdaAtom y _ _ ih => by_cases hy : y = x <;> simp [Form.mapSymbols, hy, ih, hAt]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases hy : y = x <;> by_cases hz : z = x <;> simp [Form.mapSymbols, hy, hz, ih₁, ih₂]

lemma Form.substTVar_mapSymbols (x : ℕ) (ξ : TenseAtom Nom₁) (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.substTVar x ξ).mapSymbols fP fC fN =
      (φ.mapSymbols fP fC fN).substTVar x (ξ.map fN) := by
  have hAt : ∀ a : TenseAtom Nom₁,
      (a.substTVar x ξ).map fN = (a.map fN).substTVar x (ξ.map fN) := by
    intro a; cases a with
    | nom _ => simp [TenseAtom.map]
    | tvar y => by_cases hy : y = x <;> simp [TenseAtom.map, hy]
  induction φ with
  | bot | pred _ _ | eq _ _ => simp [Form.mapSymbols]
  | tenseAtom _ => simp [Form.mapSymbols, hAt]
  | tenseIota y _ ih | down y _ ih => by_cases hy : y = x <;> simp [Form.mapSymbols, hy, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih =>
    simp [Form.mapSymbols, ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [Form.mapSymbols, ih₁, ih₂]
  | atAtom _ _ ih => simp [Form.mapSymbols, hAt, ih]
  | atIota y _ _ ih₁ ih₂ => by_cases hy : y = x <;> simp [Form.mapSymbols, hy, ih₁, ih₂]

lemma Form.IsObjRepl.mapSymbols {b₁ b₂ : ObjAtom Cons₁} {φ φ' : Form Pred₁ Cons₁ Nom₁}
    (h : IsObjRepl b₁ b₂ φ φ') :
    IsObjRepl (b₁.map fC) (b₂.map fC) (φ.mapSymbols fP fC fN) (φ'.mapSymbols fP fC fN) := by
  have hAt : ∀ a a' : ObjAtom Cons₁, a' = a ∨ (a = b₁ ∧ a' = b₂) →
      a'.map fC = a.map fC ∨ (a.map fC = b₁.map fC ∧ a'.map fC = b₂.map fC) := by
    rintro a a' (rfl | ⟨rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  induction h with
  | bot => exact .bot
  | pred _ hargs => exact .pred _ fun i ↦ hAt _ _ (hargs i)
  | eq h₁ h₂ => exact .eq (hAt _ _ h₁) (hAt _ _ h₂)
  | tenseAtom _ => exact .tenseAtom _
  | tenseIota x _ ih => exact .tenseIota x ih
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | future _ ih => exact .future ih
  | past _ ih => exact .past ih
  | ex x _ ih => exact .ex x ih
  | lambdaAtom x _ hη ih => exact .lambdaAtom x ih (hAt _ _ hη)
  | lambdaIota x y _ _ ih₁ ih₂ => exact .lambdaIota x y ih₁ ih₂
  | atAtom _ _ ih => exact .atAtom _ ih
  | atIota x _ _ ih₁ ih₂ => exact .atIota x ih₁ ih₂
  | down x _ ih => exact .down x ih

end MapSimp

end SignatureMorphisms

/-! ### Semantic and Tableau Transport -/

section MorphismTransport

variable {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
  {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
  (fP : ∀ {n : ℕ}, Pred₁ n → Pred₂ n) (fC : Cons₁ → Cons₂) (fN : Nom₁ → Nom₂)

/-- Pull back a `TenseModel` along `(fP, fC, fN)`. -/
@[expose] def TenseModel.pullback (M : TenseModel.{u', v', w', u₁, u₂} Pred₂ Cons₂ Nom₂) :
    TenseModel.{u, v, w, u₁, u₂} Pred₁ Cons₁ Nom₁ where
  frame := M.frame
  interpNom j := M.interpNom (fN j)
  interpCons c := M.interpCons (fC c)
  interpPred P t := M.interpPred (fP P) t

theorem sat_mapSymbols {M : TenseModel.{u', v', w', u₁, u₂} Pred₂ Cons₂ Nom₂}
    {t : M.frame.Time} {v : Assignment M.frame} (φ : Form Pred₁ Cons₁ Nom₁) :
    Sat (M.pullback fP fC fN) t v φ ↔ Sat M t v (φ.mapSymbols fP fC fN) := by
  have hObj : ∀ (w : Assignment M.frame) (η : ObjAtom Cons₁),
      evalObjAtom (M.pullback fP fC fN) w η = evalObjAtom M w (η.map fC) := by
    intro w η; cases η <;> simp [TenseModel.pullback, ObjAtom.map]
  have hTense : ∀ (w : Assignment M.frame) (ξ : TenseAtom Nom₁),
      evalTenseAtom (M.pullback fP fC fN) w ξ = evalTenseAtom M w (ξ.map fN) := by
    intro w ξ; cases ξ <;> simp [TenseModel.pullback, TenseAtom.map]
  induction φ generalizing t v with
  | bot =>
    rw [Form.mapSymbols]
    exact (sat_bot (M.pullback fP fC fN) t v).trans (sat_bot M t v).symm
  | pred P args =>
    rw [Form.mapSymbols]
    refine (sat_pred (M.pullback fP fC fN) t v P args).trans ?_
    have hfun : (fun i ↦ evalObjAtom (M.pullback fP fC fN) v (args i)) =
        (fun i ↦ evalObjAtom M v ((args i).map fC)) := funext fun i ↦ hObj v (args i)
    rw [hfun]
    exact (sat_pred M t v (fP P) fun i ↦ (args i).map fC).symm
  | eq η₁ η₂ =>
    rw [Form.mapSymbols]
    refine (sat_eq (M.pullback fP fC fN) t v η₁ η₂).trans ?_
    rw [hObj, hObj]
    exact (sat_eq M t v (η₁.map fC) (η₂.map fC)).symm
  | tenseAtom ξ =>
    rw [Form.mapSymbols]
    refine (sat_tenseAtom (M.pullback fP fC fN) t v ξ).trans ?_
    rw [hTense]
    exact (sat_tenseAtom M t v (ξ.map fN)).symm
  | tenseIota x φ' ih =>
    rw [Form.mapSymbols]
    refine (sat_tenseIota (M.pullback fP fC fN) t v x φ').trans ?_
    exact (and_congr ih (forall_congr' fun s ↦ imp_congr ih Iff.rfl)).trans
      (sat_tenseIota M t v x (φ'.mapSymbols fP fC fN)).symm
  | neg φ' ih =>
    rw [Form.mapSymbols]
    exact (sat_neg (M.pullback fP fC fN) t v φ').trans
      ((not_congr ih).trans (sat_neg M t v (φ'.mapSymbols fP fC fN)).symm)
  | and φ' ψ' ih₁ ih₂ =>
    rw [Form.mapSymbols]
    exact (sat_and (M.pullback fP fC fN) t v φ' ψ').trans
      ((and_congr ih₁ ih₂).trans
        (sat_and M t v (φ'.mapSymbols fP fC fN) (ψ'.mapSymbols fP fC fN)).symm)
  | future φ' ih =>
    rw [Form.mapSymbols]
    exact (sat_future (M.pullback fP fC fN) t v φ').trans
      ((exists_congr fun s ↦ and_congr Iff.rfl ih).trans
        (sat_future M t v (φ'.mapSymbols fP fC fN)).symm)
  | past φ' ih =>
    rw [Form.mapSymbols]
    exact (sat_past (M.pullback fP fC fN) t v φ').trans
      ((exists_congr fun s ↦ and_congr Iff.rfl ih).trans
        (sat_past M t v (φ'.mapSymbols fP fC fN)).symm)
  | ex x φ' ih =>
    rw [Form.mapSymbols]
    exact (sat_ex (M.pullback fP fC fN) t v x φ').trans
      ((exists_congr fun o ↦ ih).trans (sat_ex M t v x (φ'.mapSymbols fP fC fN)).symm)
  | lambdaAtom x ψ' η ih =>
    rw [Form.mapSymbols]
    refine (sat_lambdaAtom (M.pullback fP fC fN) t v x ψ' η).trans ?_
    rw [hObj]
    exact ih.trans (sat_lambdaAtom M t v x (ψ'.mapSymbols fP fC fN) (η.map fC)).symm
  | lambdaIota x ψ' y φ' ih₁ ih₂ =>
    rw [Form.mapSymbols]
    exact (sat_lambdaIota (M.pullback fP fC fN) t v x y ψ' φ').trans
      ((exists_congr fun o ↦
        and_congr ih₂ (and_congr ih₁ (forall_congr' fun o' ↦ imp_congr ih₂ Iff.rfl))).trans
        (sat_lambdaIota M t v x y (ψ'.mapSymbols fP fC fN) (φ'.mapSymbols fP fC fN)).symm)
  | atAtom ξ φ' ih =>
    rw [Form.mapSymbols]
    refine (sat_atAtom (M.pullback fP fC fN) t v ξ φ').trans ?_
    rw [hTense]
    exact ih.trans (sat_atAtom M t v (ξ.map fN) (φ'.mapSymbols fP fC fN)).symm
  | atIota x θ' φ' ih₁ ih₂ =>
    rw [Form.mapSymbols]
    refine (sat_atIota (M.pullback fP fC fN) t v x θ' φ').trans ?_
    refine (exists_congr fun s ↦ and_congr ?_ ih₂).trans
      (sat_atIota M t v x (θ'.mapSymbols fP fC fN) (φ'.mapSymbols fP fC fN)).symm
    exact (sat_tenseIota (M.pullback fP fC fN) s v x θ').trans
      ((and_congr ih₁ (forall_congr' fun r ↦ imp_congr ih₁ Iff.rfl)).trans
        (sat_tenseIota M s v x (θ'.mapSymbols fP fC fN)).symm)
  | down x φ' ih =>
    rw [Form.mapSymbols]
    exact (sat_down (M.pullback fP fC fN) t v x φ').trans
      (ih.trans (sat_down M t v x (φ'.mapSymbols fP fC fN)).symm)

theorem valid_mapSymbols {φ : Form Pred₁ Cons₁ Nom₁}
    (h : Valid.{u, v, w, u₁, u₂} φ) :
    Valid.{u', v', w', u₁, u₂} (φ.mapSymbols fP fC fN) := by
  rw [valid_iff] at h ⊢
  intro M v t
  exact (sat_mapSymbols fP fC fN φ).mp (h (M.pullback fP fC fN) v t)

/-- Extend a model `M₁` along injective symbol maps `(fP, fC, fN)` into `(Pred₂, Cons₂, Nom₂)`. -/
@[expose] noncomputable def TenseModel.pushforward
    (M : TenseModel.{u, v, w, u₁, u₂} Pred₁ Cons₁ Nom₁) :
    TenseModel.{u', v', w', u₁, u₂} Pred₂ Cons₂ Nom₂ := by
  classical
  exact
    { frame := M.frame
      interpNom j :=
        if h : ∃ j₀, fN j₀ = j then M.interpNom h.choose else M.frame.nonemptyTime.some
      interpCons c :=
        if h : ∃ c₀, fC c₀ = c then M.interpCons h.choose else M.frame.nonemptyObj.some
      interpPred P t :=
        if h : ∃ P₀, fP P₀ = P then M.interpPred h.choose t else ∅ }

theorem sat_pushforward_mapSymbols
    (hfP : ∀ {n : ℕ}, Function.Injective (@fP n))
    (hfC : Function.Injective fC) (hfN : Function.Injective fN)
    {M : TenseModel.{u, v, w, u₁, u₂} Pred₁ Cons₁ Nom₁}
    {t : M.frame.Time} {v : Assignment M.frame} (φ : Form Pred₁ Cons₁ Nom₁) :
    Sat (M.pushforward fP fC fN) t v (φ.mapSymbols fP fC fN) ↔ Sat M t v φ := by
  classical
  refine (sat_mapSymbols fP fC fN (M := M.pushforward fP fC fN) φ).symm.trans ?_
  refine sat_model_coincidence (F := M.frame) (fun j _ ↦ ?_) (fun c _ ↦ ?_) (fun n P _ s ↦ ?_)
  · change (if h : ∃ j₀, fN j₀ = fN j then M.interpNom h.choose else _) = M.interpNom j
    split_ifs with hex
    · exact congrArg M.interpNom (hfN hex.choose_spec)
    · exact absurd ⟨j, rfl⟩ hex
  · change (if h : ∃ c₀, fC c₀ = fC c then M.interpCons h.choose else _) = M.interpCons c
    split_ifs with hex
    · exact congrArg M.interpCons (hfC hex.choose_spec)
    · exact absurd ⟨c, rfl⟩ hex
  · change (if h : ∃ P₀, fP P₀ = fP P then M.interpPred h.choose s else ∅) = M.interpPred P s
    split_ifs with hex
    · exact congrArg (fun p ↦ M.interpPred p s) (hfP hex.choose_spec)
    · exact absurd ⟨P, rfl⟩ hex

private lemma branchFVars_image_mapSymbols (B : Set (Form Pred₁ Cons₁ Nom₁)) :
    BranchFVars ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) = BranchFVars B := by
  ext a; simp [mem_branchFVars_iff]

private lemma branchNoms_image_mapSymbols (B : Set (Form Pred₁ Cons₁ Nom₁)) :
    BranchNoms ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) = fN '' BranchNoms B := by
  ext k; simp only [mem_branchNoms_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, hk⟩
    rw [Form.noms_mapSymbols] at hk
    rcases hk with ⟨j, hj, rfl⟩
    exact ⟨j, ⟨φ, hφ, hj⟩, rfl⟩
  · rintro ⟨j, ⟨φ, hφ, hj⟩, rfl⟩
    exact ⟨_, ⟨φ, hφ, rfl⟩, by simp only [Form.noms_mapSymbols]; exact ⟨j, hj, rfl⟩⟩

private lemma mem_branchObjAtoms_image_mapSymbols {B : Set (Form Pred₁ Cons₁ Nom₁)}
    {b : ObjAtom Cons₁} (hb : b ∈ BranchObjAtoms B) :
    b.map fC ∈ BranchObjAtoms ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) := by
  rw [mem_branchObjAtoms_iff] at hb
  rcases hb with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
  · rw [ObjAtom.map_fvar, mem_branchObjAtoms_fvar, branchFVars_image_mapSymbols]; exact ha
  · rcases mem_branchCons_iff.mp hc with ⟨φ, hφ, hcφ⟩
    exact mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr
      ⟨_, ⟨φ, hφ, rfl⟩, by simp only [Form.consSet_mapSymbols]; exact ⟨c, hcφ, rfl⟩⟩)

private lemma Form.substBVar_fvar_mapSymbols (x a : ℕ) (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.substBVar x (.fvar a)).mapSymbols fP fC fN =
      (φ.mapSymbols fP fC fN).substBVar x (.fvar a) := by
  simpa using Form.substBVar_mapSymbols fP fC fN x (.fvar a) φ

private lemma Form.substTVar_nom_mapSymbols (x : ℕ) (j : Nom₁) (φ : Form Pred₁ Cons₁ Nom₁) :
    (φ.substTVar x (.nom j)).mapSymbols fP fC fN =
      (φ.mapSymbols fP fC fN).substTVar x (.nom (fN j)) := by
  simpa using Form.substTVar_mapSymbols fP fC fN x (.nom j) φ

private lemma ruleStep_mapSymbols (hfN : Function.Injective fN) {v : CalculusVariant}
    {B : Set (Form Pred₁ Cons₁ Nom₁)} {cs : List (Set (Form Pred₁ Cons₁ Nom₁))}
    (h : RuleStep v B cs) :
    RuleStep v ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B)
      (cs.map fun C ↦ (fun φ ↦ Form.mapSymbols fP fC fN φ) '' C) := by
  have hmem {φ : Form Pred₁ Cons₁ Nom₁} (hφ : φ ∈ B) :
      φ.mapSymbols fP fC fN ∈ (fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' B := ⟨φ, hφ, rfl⟩
  have hnotFVar {a : ℕ} (ha : a ∉ BranchFVars B) :
      a ∉ BranchFVars ((fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' B) := by
    rwa [branchFVars_image_mapSymbols]
  have hnotNom {i : Nom₁} (hi : i ∉ BranchNoms B) :
      fN i ∉ BranchNoms ((fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' B) := by
    rw [branchNoms_image_mapSymbols]
    rintro ⟨j, hj, hij⟩
    exact hi (hfN hij ▸ hj)
  have hmemNom {j : Nom₁} (hj : j ∈ BranchNoms B) :
      fN j ∈ BranchNoms ((fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' B) := by
    rw [branchNoms_image_mapSymbols]; exact ⟨j, hj, rfl⟩
  have hmap2 (φ₁ φ₂ : Form Pred₁ Cons₁ Nom₁) :
      [{φ₁.mapSymbols fP fC fN, φ₂.mapSymbols fP fC fN}] =
        [{φ₁, φ₂}].map fun C ↦ (fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' C := by
    simp only [List.map_cons, List.map_nil, Set.image_insert_eq, Set.image_singleton]
  have hmap3 (C₁ C₂ C₃ : Set (Form Pred₁ Cons₁ Nom₁)) :
      [(fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' C₁,
       (fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' C₂,
       (fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' C₃] =
        [C₁, C₂, C₃].map fun C ↦ (fun ψ ↦ Form.mapSymbols fP fC fN ψ) '' C := by
    simp only [List.map_cons, List.map_nil]
  cases h with
  | close φ h₁ h₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_bot] using
      RuleStep.close v _ (φ.mapSymbols fP fC fN) (hmem h₁) (by simpa using hmem h₂)
  | closeAt j hat h₁ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_bot] using
      RuleStep.closeAt v _ (fN j) hat (by simpa using hmem h₁)
  | negElim j φ h₁ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom] using
      RuleStep.negElim v _ (fN j) (φ.mapSymbols fP fC fN) (by simpa using hmem h₁)
  | negNeg j φ h₁ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom] using
      RuleStep.negNeg v _ (fN j) (φ.mapSymbols fP fC fN) (by simpa using hmem h₁)
  | conj j φ ψ h₁ =>
    rw [← hmap2]
    simpa only [Form.mapSymbols_atNom] using
      RuleStep.conj v _ (fN j) (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN)
        (by simpa using hmem h₁)
  | negConj j φ ψ h₁ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom] using
      RuleStep.negConj v _ (fN j) (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN)
        (by simpa using hmem h₁)
  | ex j x a φ h₁ ha =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      ← Form.substBVar_fvar_mapSymbols] using
      RuleStep.ex v _ (fN j) x a (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols] using hmem h₁) (hnotFVar ha)
  | negEx j x b φ h₁ hb =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom, ← Form.substBVar_mapSymbols] using
      RuleStep.negEx v _ (fN j) x (b.map fC) (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols] using hmem h₁) (mem_branchObjAtoms_image_mapSymbols fP fC fN hb)
  | future j i φ h₁ hi =>
    rw [← hmap2]
    simpa only [Form.mapSymbols_atNom, Form.mapSymbols, TenseAtom.map] using
      RuleStep.future v _ (fN j) (fN i) (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols] using hmem h₁) (hnotNom hi)
  | negFuture j₁ j₂ φ h₁ h₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom] using
      RuleStep.negFuture v _ (fN j₁) (fN j₂) (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols] using hmem h₁)
        (by simpa [Form.mapSymbols, TenseAtom.map] using hmem h₂)
  | past j i φ h₁ hi =>
    rw [← hmap2]
    simpa only [Form.mapSymbols_atNom, Form.mapSymbols, TenseAtom.map] using
      RuleStep.past v _ (fN j) (fN i) (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols] using hmem h₁) (hnotNom hi)
  | negPast j₁ j₂ φ h₁ h₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom] using
      RuleStep.negPast v _ (fN j₁) (fN j₂) (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols] using hmem h₁)
        (by simpa [Form.mapSymbols, TenseAtom.map] using hmem h₂)
  | gl j₁ j₂ φ h₁ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom] using
      RuleStep.gl v _ (fN j₁) (fN j₂) (φ.mapSymbols fP fC fN) (by simpa using hmem h₁)
  | negGl j₁ j₂ φ h₁ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom] using
      RuleStep.negGl v _ (fN j₁) (fN j₂) (φ.mapSymbols fP fC fN) (by simpa using hmem h₁)
  | refJ j hj =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      Form.mapSymbols, TenseAtom.map] using
      RuleStep.refJ v _ (fN j) (hmemNom hj)
  | nomRule j₁ j₂ φ h₁ h₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom] using
      RuleStep.nomRule v _ (fN j₁) (fN j₂) (φ.mapSymbols fP fC fN)
        (by simpa [Form.mapSymbols, TenseAtom.map] using hmem h₁) (by simpa using hmem h₂)
  | bridge j₁ j₂ j₃ h₁ h₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      Form.mapSymbols, TenseAtom.map] using
      RuleStep.bridge v _ (fN j₁) (fN j₂) (fN j₃)
        (by simpa [Form.mapSymbols, TenseAtom.map] using hmem h₁)
        (by simpa [Form.mapSymbols, TenseAtom.map] using hmem h₂)
  | down j x φ h₁ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      ← Form.substTVar_nom_mapSymbols] using
      RuleStep.down v _ (fN j) x (φ.mapSymbols fP fC fN) h₁'
  | negDown j x φ h₁ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom, ← Form.substTVar_nom_mapSymbols] using
      RuleStep.negDown v _ (fN j) x (φ.mapSymbols fP fC fN) h₁'
  | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_eq] using
      RuleStep.eqRule v _ (fN j) (b₁.map fC) (b₂.map fC) (by simpa using hmem h₁)
        (by simpa using hb₁) (by simpa using hb₂)
  | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neq] using
      RuleStep.negEq v _ (fN j) (b₁.map fC) (b₂.map fC) (by simpa using hmem h₁)
        (by simpa using hb₁) (by simpa using hb₂)
  | iota1O j x y a ψ φ h₁ ha =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    rw [← hmap2]
    simpa only [Form.mapSymbols_atNom, ← Form.substBVar_fvar_mapSymbols] using
      RuleStep.iota1O v _ (fN j) x y a (ψ.mapSymbols fP fC fN) (φ.mapSymbols fP fC fN)
        h₁' (hnotFVar ha)
  | iota2O j x y b₁ b₂ ψ φ hv h₁ h₂ hb₁ h₃ hb₂ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    have h₂' := hmem h₂
    rw [Form.mapSymbols_atNom, Form.substBVar_mapSymbols] at h₂'
    have h₃' := hmem h₃
    rw [Form.mapSymbols_atNom, Form.substBVar_mapSymbols] at h₃'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_eq] using
      RuleStep.iota2O v _ (fN j) x y (b₁.map fC) (b₂.map fC)
        (ψ.mapSymbols fP fC fN) (φ.mapSymbols fP fC fN) hv h₁' h₂'
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb₁) h₃'
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb₂)
  | iota2OPrime j x y b₁ b₂ ψ φ hv h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    rw [← hmap3]
    simpa only [Set.image_singleton, Form.mapSymbols_neg, Form.mapSymbols_atNom,
      Form.mapSymbols_eq, ← Form.substBVar_mapSymbols] using
      RuleStep.iota2OPrime v _ (fN j) x y (b₁.map fC) (b₂.map fC)
        (ψ.mapSymbols fP fC fN) (φ.mapSymbols fP fC fN) hv h₁'
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb₁)
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb₂)
  | negIotaO j x y a b ψ φ h₁ hb ha =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    rw [← hmap3]
    simpa only [Set.image_singleton, Set.image_insert_eq, Form.mapSymbols_neg,
      Form.mapSymbols_atNom, Form.mapSymbols_neq, ObjAtom.map_fvar,
      ← Form.substBVar_fvar_mapSymbols, ← Form.substBVar_mapSymbols] using
      RuleStep.negIotaO v _ (fN j) x y a (b.map fC)
        (ψ.mapSymbols fP fC fN) (φ.mapSymbols fP fC fN) h₁'
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb) (hnotFVar ha)
  | iota1T j x φ h₁ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      ← Form.substTVar_nom_mapSymbols] using
      RuleStep.iota1T v _ (fN j) x (φ.mapSymbols fP fC fN) h₁'
  | iota2T j₁ j₂ x φ hv h₁ h₂ hj₂ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    have h₂' := hmem h₂
    rw [Form.mapSymbols_atNom, Form.substTVar_nom_mapSymbols] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      Form.mapSymbols, TenseAtom.map] using
      RuleStep.iota2T v _ (fN j₁) (fN j₂) x (φ.mapSymbols fP fC fN) hv h₁' h₂' (hmemNom hj₂)
  | iota2TPrime j₁ j₂ x φ hv h₁ hj₂ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom, Form.mapSymbols, TenseAtom.map,
      ← Form.substTVar_nom_mapSymbols] using
      RuleStep.iota2TPrime v _ (fN j₁) (fN j₂) x (φ.mapSymbols fP fC fN) hv h₁' (hmemNom hj₂)
  | negIotaT j i x φ h₁ hi =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Set.image_insert_eq,
      Form.mapSymbols_neg, Form.mapSymbols_atNom, Form.mapSymbols, TenseAtom.map,
      ← Form.substTVar_nom_mapSymbols] using
      RuleStep.negIotaT v _ (fN j) (fN i) x (φ.mapSymbols fP fC fN) h₁' (hnotNom hi)
  | atIotaT j i x φ ψ h₁ hi =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    rw [← hmap2]
    simpa only [Form.mapSymbols_atNom, Form.mapSymbols, TenseAtom.map_nom] using
      RuleStep.atIotaT v _ (fN j) (fN i) x
        (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN) h₁' (hnotNom hi)
  | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom, Form.mapSymbols, TenseAtom.map_nom] using
      RuleStep.negAtIotaT v _ (fN j₁) (fN j₂) x
        (φ.mapSymbols fP fC fN) (ψ.mapSymbols fP fC fN) h₁' (hmemNom hj₂)
  | lambdaRule j x b ψ h₁ hb =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_atNom,
      ← Form.substBVar_mapSymbols] using
      RuleStep.lambdaRule v _ (fN j) x (b.map fC) (ψ.mapSymbols fP fC fN)
        h₁' (mem_branchObjAtoms_image_mapSymbols fP fC fN hb)
  | negLambda j x b ψ h₁ hb =>
    have h₁' := hmem h₁
    simp only [Form.mapSymbols] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg,
      Form.mapSymbols_atNom, ← Form.substBVar_mapSymbols] using
      RuleStep.negLambda v _ (fN j) x (b.map fC) (ψ.mapSymbols fP fC fN)
        h₁' (mem_branchObjAtoms_image_mapSymbols fP fC fN hb)
  | refObj b hb =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_eq] using
      RuleStep.refObj v _ (b.map fC) (mem_branchObjAtoms_image_mapSymbols fP fC fN hb)
  | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton] using
      RuleStep.replRule v _ (b₁.map fC) (b₂.map fC)
        (φ.mapSymbols fP fC fN) (φ'.mapSymbols fP fC fN)
        (hmem h₁) (by simpa using hmem h₂)
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb₁)
        (mem_branchObjAtoms_image_mapSymbols fP fC fN hb₂)
        (hrepl.mapSymbols fP fC fN)
  | ned a ha =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_eq,
      ObjAtom.map_fvar] using
      RuleStep.ned v _ a (hnotFVar ha)
  | cut φ hv =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.mapSymbols_neg] using
      RuleStep.cut v _ (φ.mapSymbols fP fC fN) hv

/-- Lift a closed tableau along a signature morphism `(fP, fC, fN)` with injective `fN`. -/
theorem ClosedTab.mapSymbols (hfN : Function.Injective fN) {v : CalculusVariant}
    {B : Set (Form Pred₁ Cons₁ Nom₁)} (h : ClosedTab v B) :
    ClosedTab v ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) := by
  induction h with
  | closed B hbot =>
    exact .closed _ ⟨.bot, hbot, rfl⟩
  | step B cs hstep _ ih =>
    refine .step _ _ (ruleStep_mapSymbols fP fC fN hfN hstep) fun D hD ↦ ?_
    rw [List.mem_map] at hD
    rcases hD with ⟨C, hC, rfl⟩
    rw [← Set.image_union]
    exact ih C hC

end MorphismTransport

/-! ### Finite-Signature Restriction Helpers -/

section FiniteSignature

/-- Finite-type restriction of predicates to indices in `LP`. -/
abbrev FinitePred {Pred : ℕ → Type u} (LP : List (Σ n, Pred n)) (n : ℕ) : Type :=
  {k : Fin LP.length // (LP[k]).1 = n}

/-- Finite-type restriction of constants to indices in `LC`. -/
abbrev FiniteCons {Cons : Type v} (LC : List Cons) : Type :=
  Fin LC.length

/-- Embed `FinitePred LP n` back into `Pred n`. -/
def toFinitePred {Pred : ℕ → Type u} (LP : List (Σ n, Pred n)) {n : ℕ}
    (p : FinitePred LP n) : Pred n :=
  cast (congrArg Pred p.2) (LP[p.1]).2

/-- Embed `FiniteCons LC` back into `Cons`. -/
def toFiniteCons {Cons : Type v} (LC : List Cons) (c : FiniteCons LC) : Cons :=
  LC[c]

lemma toFiniteCons_def {Cons : Type v} (LC : List Cons) (c : FiniteCons LC) :
    toFiniteCons LC c = LC[c] := by simp [toFiniteCons]

lemma sigma_toFinitePred {Pred : ℕ → Type u} (LP : List (Σ n, Pred n)) {n : ℕ}
    (p : FinitePred LP n) : (⟨n, toFinitePred LP p⟩ : Σ m, Pred m) = LP[p.1] := by
  rcases p with ⟨k, hk⟩
  cases hk
  rfl

lemma toFinitePred_injective {Pred : ℕ → Type u} {LP : List (Σ n, Pred n)} (hnd : LP.Nodup)
    {n : ℕ} : Function.Injective (toFinitePred LP (n := n)) := by
  intro p₁ p₂ h
  have hs : (⟨n, toFinitePred LP p₁⟩ : Σ m, Pred m) = ⟨n, toFinitePred LP p₂⟩ :=
    congrArg (Sigma.mk n) h
  rw [sigma_toFinitePred, sigma_toFinitePred] at hs
  exact Subtype.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hs))

lemma toFiniteCons_injective {Cons : Type v} {LC : List Cons} (hnd : LC.Nodup) :
    Function.Injective (toFiniteCons LC) := by
  intro c₁ c₂ h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- Given any finite set `S : Finset Nom` inside an infinite nominal type `Nom`, there is an
injection `ℕ → Nom` whose range covers `S`. -/
theorem exists_inj_nat_to_nom {Nom : Type w} [Infinite Nom] (S : Finset Nom) :
    ∃ f : ℕ → Nom, Function.Injective f ∧ ∀ j ∈ S, ∃ n : ℕ, f n = j := by
  classical
  let L : List Nom := S.toList
  have hnd : L.Nodup := S.nodup_toList
  let T : Set Nom := (S : Set Nom)ᶜ
  have hinf : T.Infinite := S.finite_toSet.infinite_compl
  let g : ℕ ↪ T := hinf.natEmbedding
  let f : ℕ → Nom := fun n ↦ if h : n < L.length then L[n] else (g (n - L.length)).1
  refine ⟨f, fun n₁ n₂ heq ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases h₁ : n₁ < L.length <;> by_cases h₂ : n₂ < L.length
    · simp only [f, h₁, h₂, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp heq
    · simp only [f, h₁, h₂, ↓reduceDIte] at heq
      have hmem : L[n₁] ∈ S := S.mem_toList.mp (List.getElem_mem h₁)
      exact absurd hmem (heq ▸ (g (n₂ - L.length)).2)
    · simp only [f, h₁, h₂, ↓reduceDIte] at heq
      have hmem : L[n₂] ∈ S := S.mem_toList.mp (List.getElem_mem h₂)
      exact absurd hmem (heq.symm ▸ (g (n₁ - L.length)).2)
    · simp only [f, h₁, h₂, ↓reduceDIte] at heq
      have hsub := g.injective (Subtype.ext heq)
      omega
  · rcases List.mem_iff_getElem.mp (S.mem_toList.mpr hj) with ⟨n, hn, rfl⟩
    exact ⟨n, by simp only [f, show n < L.length from hn, ↓reduceDIte]; rfl⟩

end FiniteSignature

end Papers.arxiv_2412_01484
