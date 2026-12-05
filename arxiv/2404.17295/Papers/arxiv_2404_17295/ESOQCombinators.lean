module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula
public import Papers.arxiv_2404_17295.DependenceLogic
public import Papers.arxiv_2404_17295.MtLogic
public import Papers.arxiv_2404_17295.ExistentialSecondOrder
public import Papers.arxiv_2404_17295.GeneralizedQuantifiers
public import Papers.arxiv_2404_17295.ESOQLogic

/-!
# Combinators for `ESO(Q)` Translations of `mt(Q)` and `D(Q)`

Binary, quantifier, and generalized-quantifier combinators on `ESOQFormula` together with
their semantic characterization lemmas for `mt(Q) ≤ ESO(Q)` and `D(Q) ≤ ESO(Q)`.
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w uq u' v

public section

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

private def esoQAppendRel {as₁ as₂ : List ℕ}
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop) :
    ∀ k : Fin (as₁ ++ as₂).length, (Fin (as₁ ++ as₂)[k] → M) → Prop := fun k a ↦
  if h : k.val < as₁.length then
    Rs₁ ⟨k.val, h⟩ (a ∘ Fin.cast (List.getElem_append_left h).symm)
  else
    have hk : k.val - as₁.length < as₂.length := by
      have hlen : k.val < as₁.length + as₂.length := by simpa using k.isLt
      omega
    Rs₂ ⟨k.val - as₁.length, hk⟩
      (a ∘ Fin.cast (List.getElem_append_right (Nat.le_of_not_lt h)).symm)

private def qFinLeft {as₁ as₂ : List ℕ} (i : Fin as₁.length) : Fin (as₁ ++ as₂).length :=
  ⟨i.val, by simp [Nat.lt_add_right _ i.isLt]⟩

private def qFinRight {as₁ as₂ : List ℕ} (j : Fin as₂.length) : Fin (as₁ ++ as₂).length :=
  ⟨as₁.length + j.val, by simp [Nat.add_lt_add_left j.isLt]⟩

private lemma getElem_qFinLeft {as₁ as₂ : List ℕ} (i : Fin as₁.length) :
    as₁[i] = (as₁ ++ as₂)[qFinLeft (as₂ := as₂) i] := (List.getElem_append_left i.isLt).symm

private lemma getElem_qFinRight {as₁ as₂ : List ℕ} (j : Fin as₂.length) :
    as₂[j] = (as₁ ++ as₂)[qFinRight (as₁ := as₁) j] := by
  simp [qFinRight, List.getElem_append_right (Nat.le_add_right as₁.length j.val)]

@[simp] private lemma esoQAppendRel_left {as₁ as₂ : List ℕ}
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop) (i : Fin as₁.length)
    (a : Fin as₁[i] → M) :
    esoQAppendRel Rs₁ Rs₂ (qFinLeft i) (a ∘ Fin.cast (getElem_qFinLeft i).symm) = Rs₁ i a := by
  simp only [esoQAppendRel, qFinLeft, i.isLt, ↓reduceDIte]; rfl

@[simp] private lemma esoQAppendRel_right {as₁ as₂ : List ℕ}
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop) (j : Fin as₂.length)
    (a : Fin as₂[j] → M) :
    esoQAppendRel Rs₁ Rs₂ (qFinRight j) (a ∘ Fin.cast (getElem_qFinRight j).symm) = Rs₂ j a := by
  have hnot : ¬ (as₁.length + j.val < as₁.length) := by omega
  simp only [esoQAppendRel, qFinRight, hnot, ↓reduceDIte]
  have hfn : ∀ (k : Fin as₂.length) (_ : k = j)
      (h1 : as₂[k] = (as₁ ++ as₂)[as₁.length + j.val])
      (h2 : (as₁ ++ as₂)[as₁.length + j.val] = as₂[j]),
      Rs₂ k ((a ∘ Fin.cast h2) ∘ Fin.cast h1) = Rs₂ j a := by rintro _ rfl _ _; rfl
  exact hfn _ (Fin.ext (Nat.add_sub_cancel_left _ _)) _ _

private lemma qComp_finCast_eq_iff {k : ℕ} (h : k = k) (P : (Fin k → M) → Prop) (a : Fin k → M) :
    P (a ∘ Fin.cast h) ↔ P a :=
  iff_of_eq (congrArg P (funext fun _ ↦ rfl))

private def esoQBinIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₁).length → Fin (n :: n :: n :: (as₁ ++ as₂)).length :=
  Fin.cases 1 fun i ↦ (qFinLeft i).succ.succ.succ

private def esoQBinIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₂).length → Fin (n :: n :: n :: (as₁ ++ as₂)).length :=
  Fin.cases 2 fun j ↦ (qFinRight j).succ.succ.succ

private lemma getElem_esoQBinIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) (i : Fin (n :: as₁).length) :
    (n :: as₁)[i] = (n :: n :: n :: (as₁ ++ as₂))[esoQBinIdx₁ as₁ as₂ i] :=
  Fin.cases rfl (fun k ↦ getElem_qFinLeft k) i

private lemma getElem_esoQBinIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) (j : Fin (n :: as₂).length) :
    (n :: as₂)[j] = (n :: n :: n :: (as₁ ++ as₂))[esoQBinIdx₂ as₁ as₂ j] :=
  Fin.cases rfl (fun k ↦ getElem_qFinRight k) j

/-- Internal conjunction/disjunction combinator on `ESOQFormula`. -/
def esoQBinOp (isAnd : Bool) {n : ℕ} (Θ₁ Θ₂ : ESOQFormula L arity n) :
    ESOQFormula L arity n :=
  let as := n :: n :: (Θ₁.arities ++ Θ₂.arities)
  let r0 : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl (id : Fin n → Fin n)
  let r1 : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl (id : Fin n → Fin n)
  let r2 : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 2 rfl (id : Fin n → Fin n)
  { arities := as
    body := .and
      (.and (esoQAllN (esoQIff r0 (if isAnd then .and r1 r2 else .or r1 r2)))
        (esoQMapRel (esoQBinIdx₁ _ _) (getElem_esoQBinIdx₁ _ _) Θ₁.body))
      (esoQMapRel (esoQBinIdx₂ _ _) (getElem_esoQBinIdx₂ _ _) Θ₂.body) }

lemma realize_esoQBinOp (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] (isAnd : Bool) {n : ℕ} (Θ₁ Θ₂ : ESOQFormula L arity n)
    (R : Set (Fin n → M)) :
    (esoQBinOp isAnd Θ₁ Θ₂).Realize Q M R ↔
      ∃ R₁ R₂ : Set (Fin n → M),
        (∀ a : Fin n → M, a ∈ R ↔ if isAnd then a ∈ R₁ ∧ a ∈ R₂ else a ∈ R₁ ∨ a ∈ R₂) ∧
          Θ₁.Realize Q M R₁ ∧ Θ₂.Realize Q M R₂ := by
  let as := n :: n :: (Θ₁.arities ++ Θ₂.arities)
  let f₁ := esoQBinIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let f₂ := esoQBinIdx₂ (n := n) Θ₁.arities Θ₂.arities
  let hf₁ := getElem_esoQBinIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let hf₂ := getElem_esoQBinIdx₂ (n := n) Θ₁.arities Θ₂.arities
  let r0 : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl (id : Fin n → Fin n)
  let r1 : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl (id : Fin n → Fin n)
  let r2 : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 2 rfl (id : Fin n → Fin n)
  constructor
  · rintro ⟨Rs, hbody⟩
    dsimp only [esoQBinOp] at Rs hbody
    change (ESOQMatrix.and
      (ESOQMatrix.and (esoQAllN (esoQIff r0 (if isAnd then .and r1 r2 else .or r1 r2)))
        (esoQMapRel f₁ hf₁ Θ₁.body))
      (esoQMapRel f₂ hf₂ Θ₂.body)).Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) Fin.elim0 at hbody
    rw [ESOQMatrix.realize_and, ESOQMatrix.realize_and, realize_esoQAllN] at hbody
    obtain ⟨⟨hlink, h1⟩, h2⟩ := hbody
    let idx0 : Fin as.length := ⟨0, Nat.zero_lt_succ _⟩
    let idx1 : Fin as.length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    let R₁ : Set (Fin n → M) := { a | Rs idx0 a }
    let R₂ : Set (Fin n → M) := { a | Rs idx1 a }
    refine ⟨R₁, R₂, fun a ↦ ?_,
      ⟨fun i a ↦ Rs (qFinLeft i).succ.succ (a ∘ Fin.cast (getElem_qFinLeft i).symm),
        (realize_esoQMapRel Q f₁ hf₁ (esoConsRel (fun a ↦ a ∈ R) Rs)
          (esoConsRel (fun a ↦ a ∈ R₁) _)
          (fun i a ↦ by
            cases i using Fin.cases with
            | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R₁) a
            | succ _ => exact Iff.rfl) Fin.elim0 Θ₁.body).mp h1⟩,
      ⟨fun j a ↦ Rs (qFinRight j).succ.succ (a ∘ Fin.cast (getElem_qFinRight j).symm),
        (realize_esoQMapRel Q f₂ hf₂ (esoConsRel (fun a ↦ a ∈ R) Rs)
          (esoConsRel (fun a ↦ a ∈ R₂) _)
          (fun j a ↦ by
            cases j using Fin.cases with
            | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R₂) a
            | succ _ => exact Iff.rfl) Fin.elim0 Θ₂.body).mp h2⟩⟩
    have ha := (realize_esoQIff Q _ a _ _).mp (hlink a)
    have h0 : r0.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) a ↔ a ∈ R :=
      (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ R) Rs) 0 rfl id a).trans Iff.rfl
    have h1a : r1.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) a ↔ a ∈ R₁ :=
      (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ R) Rs) 1 rfl id a).trans Iff.rfl
    have h2a : r2.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) a ↔ a ∈ R₂ :=
      (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ R) Rs) 2 rfl id a).trans Iff.rfl
    cases isAnd
    · simp only [Bool.false_eq_true, ↓reduceIte, ESOQMatrix.realize_or, h0, h1a, h2a] at ha
      exact ha
    · simp only [↓reduceIte, ESOQMatrix.realize_and, h0, h1a, h2a] at ha
      exact ha
  · rintro ⟨R₁, R₂, hlink, ⟨Rs₁, h1⟩, ⟨Rs₂, h2⟩⟩
    let Rs : ∀ k : Fin as.length, (Fin as[k] → M) → Prop :=
      esoConsRel (fun a ↦ a ∈ R₁) (esoConsRel (fun a ↦ a ∈ R₂) (esoQAppendRel Rs₁ Rs₂))
    refine ⟨Rs, ?_⟩
    dsimp only [esoQBinOp]
    change (ESOQMatrix.and
      (ESOQMatrix.and (esoQAllN (esoQIff r0 (if isAnd then .and r1 r2 else .or r1 r2)))
        (esoQMapRel f₁ hf₁ Θ₁.body))
      (esoQMapRel f₂ hf₂ Θ₂.body)).Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) Fin.elim0
    rw [ESOQMatrix.realize_and, ESOQMatrix.realize_and, realize_esoQAllN]
    refine ⟨⟨fun a ↦ (realize_esoQIff Q _ a _ _).mpr ?_,
      (realize_esoQMapRel Q f₁ hf₁ (esoConsRel (fun a ↦ a ∈ R) Rs)
        (esoConsRel (fun a ↦ a ∈ R₁) Rs₁) (fun i a ↦ by
          cases i using Fin.cases with
          | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R₁) a
          | succ k => exact iff_of_eq (esoQAppendRel_left Rs₁ Rs₂ k a))
        Fin.elim0 Θ₁.body).mpr h1⟩,
      (realize_esoQMapRel Q f₂ hf₂ (esoConsRel (fun a ↦ a ∈ R) Rs)
        (esoConsRel (fun a ↦ a ∈ R₂) Rs₂) (fun j a ↦ by
          cases j using Fin.cases with
          | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R₂) a
          | succ k => exact iff_of_eq (esoQAppendRel_right Rs₁ Rs₂ k a))
        Fin.elim0 Θ₂.body).mpr h2⟩
    have h0 : r0.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) a ↔ a ∈ R :=
      (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ R) Rs) 0 rfl id a).trans Iff.rfl
    have h1a : r1.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) a ↔ a ∈ R₁ :=
      (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ R) Rs) 1 rfl id a).trans Iff.rfl
    have h2a : r2.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) a ↔ a ∈ R₂ :=
      (realize_esoQRelAtom Q (esoConsRel (fun a ↦ a ∈ R) Rs) 2 rfl id a).trans Iff.rfl
    have ha := hlink a
    cases isAnd
    · simp only [Bool.false_eq_true, ↓reduceIte, ESOQMatrix.realize_or, h0, h1a, h2a]
      exact ha
    · simp only [↓reduceIte, ESOQMatrix.realize_and, h0, h1a, h2a]
      exact ha

private def esoQExtIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₁).length → Fin (n :: (as₁ ++ as₂)).length :=
  Fin.cases 0 fun i ↦ (qFinLeft i).succ

private def esoQExtIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₂).length → Fin (n :: (as₁ ++ as₂)).length :=
  Fin.cases 0 fun j ↦ (qFinRight j).succ

private lemma getElem_esoQExtIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) (i : Fin (n :: as₁).length) :
    (n :: as₁)[i] = (n :: (as₁ ++ as₂))[esoQExtIdx₁ as₁ as₂ i] :=
  Fin.cases rfl (fun k ↦ getElem_qFinLeft k) i

private lemma getElem_esoQExtIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) (j : Fin (n :: as₂).length) :
    (n :: as₂)[j] = (n :: (as₁ ++ as₂))[esoQExtIdx₂ as₁ as₂ j] :=
  Fin.cases rfl (fun k ↦ getElem_qFinRight k) j

/-- External conjunction/disjunction combinator on `ESOQFormula`. -/
def esoQExtOp (isAnd : Bool) {n : ℕ} (Θ₁ Θ₂ : ESOQFormula L arity n) :
    ESOQFormula L arity n :=
  let b₁ := esoQMapRel (esoQExtIdx₁ _ _) (getElem_esoQExtIdx₁ _ _) Θ₁.body
  let b₂ := esoQMapRel (esoQExtIdx₂ _ _) (getElem_esoQExtIdx₂ _ _) Θ₂.body
  { arities := Θ₁.arities ++ Θ₂.arities, body := if isAnd then .and b₁ b₂ else .or b₁ b₂ }

lemma realize_esoQExtOp (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] (isAnd : Bool) {n : ℕ} (Θ₁ Θ₂ : ESOQFormula L arity n)
    (R : Set (Fin n → M)) :
    (esoQExtOp isAnd Θ₁ Θ₂).Realize Q M R ↔
      if isAnd then Θ₁.Realize Q M R ∧ Θ₂.Realize Q M R
      else Θ₁.Realize Q M R ∨ Θ₂.Realize Q M R := by
  let f₁ := esoQExtIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let f₂ := esoQExtIdx₂ (n := n) Θ₁.arities Θ₂.arities
  let hf₁ := getElem_esoQExtIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let hf₂ := getElem_esoQExtIdx₂ (n := n) Θ₁.arities Θ₂.arities
  have emb₁ : ∀ Rs₁ Rs₂,
      (esoQMapRel f₁ hf₁ Θ₁.body).Realize Q M
        (esoConsRel (fun a ↦ a ∈ R) (esoQAppendRel Rs₁ Rs₂)) Fin.elim0 ↔
      Θ₁.body.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs₁) Fin.elim0 := fun Rs₁ Rs₂ ↦
    realize_esoQMapRel Q f₁ hf₁ _ _ (fun i a ↦ by
      cases i using Fin.cases with
      | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R) a
      | succ k => exact iff_of_eq (esoQAppendRel_left Rs₁ Rs₂ k a)) Fin.elim0 Θ₁.body
  have emb₂ : ∀ Rs₁ Rs₂,
      (esoQMapRel f₂ hf₂ Θ₂.body).Realize Q M
        (esoConsRel (fun a ↦ a ∈ R) (esoQAppendRel Rs₁ Rs₂)) Fin.elim0 ↔
      Θ₂.body.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs₂) Fin.elim0 := fun Rs₁ Rs₂ ↦
    realize_esoQMapRel Q f₂ hf₂ _ _ (fun j a ↦ by
      cases j using Fin.cases with
      | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R) a
      | succ k => exact iff_of_eq (esoQAppendRel_right Rs₁ Rs₂ k a)) Fin.elim0 Θ₂.body
  have fwd : ∀ Rs,
      ((esoQMapRel f₁ hf₁ Θ₁.body).Realize Q M
          (esoConsRel (fun a ↦ a ∈ R) Rs) Fin.elim0 → Θ₁.Realize Q M R) ∧
      ((esoQMapRel f₂ hf₂ Θ₂.body).Realize Q M
          (esoConsRel (fun a ↦ a ∈ R) Rs) Fin.elim0 → Θ₂.Realize Q M R) := fun Rs ↦
    ⟨fun h ↦ ⟨fun i a ↦ Rs (qFinLeft i) (a ∘ Fin.cast (getElem_qFinLeft i).symm),
        (realize_esoQMapRel Q f₁ hf₁ _ _ (fun i a ↦ by
          cases i using Fin.cases with
          | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R) a
          | succ _ => exact Iff.rfl) Fin.elim0 Θ₁.body).mp h⟩,
      fun h ↦ ⟨fun j a ↦ Rs (qFinRight j) (a ∘ Fin.cast (getElem_qFinRight j).symm),
        (realize_esoQMapRel Q f₂ hf₂ _ _ (fun j a ↦ by
          cases j using Fin.cases with
          | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R) a
          | succ _ => exact Iff.rfl) Fin.elim0 Θ₂.body).mp h⟩⟩
  cases isAnd <;> simp only [esoQExtOp, ESOQFormula.realize_iff, Bool.false_eq_true, ↓reduceIte,
    ESOQMatrix.realize_and, ESOQMatrix.realize_or]
  · exact ⟨fun ⟨Rs, h⟩ ↦ h.imp (fwd Rs).1 (fwd Rs).2,
      fun h ↦ h.elim
        (fun ⟨Rs₁, h1⟩ ↦ ⟨@esoQAppendRel _ _ Θ₂.arities Rs₁ (fun _ _ ↦ False),
          Or.inl ((emb₁ _ _).mpr h1)⟩)
        (fun ⟨Rs₂, h2⟩ ↦ ⟨@esoQAppendRel _ Θ₁.arities _ (fun _ _ ↦ False) Rs₂,
          Or.inr ((emb₂ _ _).mpr h2)⟩)⟩
  · exact ⟨fun ⟨Rs, h1, h2⟩ ↦ ⟨(fwd Rs).1 h1, (fwd Rs).2 h2⟩,
      fun ⟨⟨Rs₁, h1⟩, ⟨Rs₂, h2⟩⟩ ↦
        ⟨esoQAppendRel Rs₁ Rs₂, (emb₁ _ _).mpr h1, (emb₂ _ _).mpr h2⟩⟩

/-- Second-order quantifier-pairing combinator linking `R₀` and `R₁`. -/
def esoQQuantPair {n m : ℕ} (Θ : ESOQFormula L arity m)
    (link : ESOQMatrix L arity (n :: m :: Θ.arities) 0) : ESOQFormula L arity n :=
  { arities := m :: Θ.arities
    body := .and link (esoQMapRel Fin.succ (fun _ ↦ rfl) Θ.body) }

lemma realize_esoQQuantPair_iff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {n m : ℕ} (P : Set (Fin m → M) → Prop) (Θ : ESOQFormula L arity m)
    (R : Set (Fin n → M)) (link : ESOQMatrix L arity (n :: m :: Θ.arities) 0)
    (hlink : ∀ (R_Y : Set (Fin m → M))
      (Rs' : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop),
      link.Realize Q M
        (esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')) Fin.elim0 ↔ P R_Y) :
    (esoQQuantPair Θ link).Realize Q M R ↔ ∃ R_Y : Set (Fin m → M), P R_Y ∧ Θ.Realize Q M R_Y := by
  constructor
  · rintro ⟨Rs, hl, hsub⟩
    let Rs0 : ∀ i : Fin (m :: Θ.arities).length, (Fin (m :: Θ.arities)[i] → M) → Prop := Rs
    let R_Y : Set (Fin m → M) := { a | Rs0 0 a }
    have hRs : Rs0 = esoConsRel (fun a ↦ a ∈ R_Y) (fun i ↦ Rs0 i.succ) := by
      funext i a; cases i using Fin.cases <;> rfl
    refine ⟨R_Y, (hlink R_Y (fun i ↦ Rs0 i.succ)).mp (hRs ▸ hl), ⟨fun i ↦ Rs0 i.succ,
      (realize_esoQMapRel Q (as₁ := m :: Θ.arities) (as₂ := n :: m :: Θ.arities)
        Fin.succ (fun _ ↦ rfl) (esoConsRel (fun a ↦ a ∈ R) Rs0)
        (esoConsRel (fun a ↦ a ∈ R_Y) fun i ↦ Rs0 i.succ) (fun i a ↦ by
          cases i using Fin.cases with
          | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R_Y) a
          | succ _ => exact Iff.rfl) Fin.elim0 Θ.body).mp hsub⟩⟩
  · rintro ⟨R_Y, hl, Rs', hsub⟩
    refine ⟨esoConsRel (fun a ↦ a ∈ R_Y) Rs', (hlink R_Y Rs').mpr hl,
      (realize_esoQMapRel Q (as₁ := m :: Θ.arities) (as₂ := n :: m :: Θ.arities)
        Fin.succ (fun _ ↦ rfl)
        (esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs'))
        (esoConsRel (fun a ↦ a ∈ R_Y) Rs') (fun i a ↦ by
          cases i using Fin.cases with
          | zero => exact qComp_finCast_eq_iff rfl (fun x ↦ x ∈ R_Y) a
          | succ _ => exact Iff.rfl) Fin.elim0 Θ.body).mpr hsub⟩

/-- Quantifier combinator when the bound variable occurs in `xs`. -/
def esoQQuantMem (isAll : Bool) {n : ℕ} (j : Fin n) (Θ : ESOQFormula L arity n) :
    ESOQFormula L arity n :=
  let as := n :: Θ.arities
  let ts : Fin n → Fin (n + 1) := fun i ↦ if i = j then Fin.last n else i.castSucc
  let rY := esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl ts
  let rX := esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl ts
  esoQQuantPair Θ (esoQAllN (esoQIff (if isAll then .all rY else .ex rY) (.ex rX)))

lemma realize_esoQQuantMem (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] (isAll : Bool) {n : ℕ} (j : Fin n) (Θ : ESOQFormula L arity n)
    (R : Set (Fin n → M)) :
    (esoQQuantMem isAll j Θ).Realize Q M R ↔
      ∃ R_Y : Set (Fin n → M),
        (∀ a : Fin n → M,
          (if isAll then ∀ b : M, Function.update a j b ∈ R_Y
           else ∃ b : M, Function.update a j b ∈ R_Y) ↔
            ∃ b : M, Function.update a j b ∈ R) ∧
        Θ.Realize Q M R_Y := by
  classical
  let as := n :: Θ.arities
  let ts : Fin n → Fin (n + 1) := fun i ↦ if i = j then Fin.last n else i.castSucc
  let rY := esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl ts
  let rX := esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl ts
  refine realize_esoQQuantPair_iff Q _ Θ R _ fun R_Y Rs' ↦ ?_
  rw [realize_esoQAllN]; refine forall_congr' fun a ↦ ?_
  let S := esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')
  have hts : ∀ (b : M),
      (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ M) a b (ts (i.cast rfl))) =
        Function.update a j b := fun b ↦ funext fun i ↦ by
    by_cases h : i = j <;> simp [ts, h]
  have h0 : ∀ b : M, rX.Realize Q M S (Fin.snoc a b) ↔ Function.update a j b ∈ R := fun b ↦
    (realize_esoQRelAtom Q S 0 rfl ts (Fin.snoc a b)).trans (iff_of_eq (congrArg (S 0) (hts b)))
  have h1 : ∀ b : M, rY.Realize Q M S (Fin.snoc a b) ↔ Function.update a j b ∈ R_Y := fun b ↦
    (realize_esoQRelAtom Q S 1 rfl ts (Fin.snoc a b)).trans (iff_of_eq (congrArg (S 1) (hts b)))
  cases isAll
  · change (esoQIff rY.ex rX.ex).Realize Q M S a ↔ _
    simp only [Bool.false_eq_true, ↓reduceIte, realize_esoQIff, ESOQMatrix.realize_ex]
    exact iff_congr (exists_congr h1) (exists_congr h0)
  · change (esoQIff rY.all rX.ex).Realize Q M S a ↔ _
    simp only [↓reduceIte, realize_esoQIff, ESOQMatrix.realize_all, ESOQMatrix.realize_ex]
    exact iff_congr (forall_congr' h1) (exists_congr h0)

/-- Quantifier combinator when the bound variable is fresh to `xs`. -/
def esoQQuantNotMem (isAll : Bool) {n : ℕ} (Θ : ESOQFormula L arity (n + 1)) :
    ESOQFormula L arity n :=
  let as := (n + 1) :: Θ.arities
  let rY : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl id
  let rX : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl id
  esoQQuantPair Θ (esoQAllN (esoQIff (if isAll then .all rY else .ex rY) rX))

lemma realize_esoQQuantNotMem (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] (isAll : Bool) {n : ℕ} (Θ : ESOQFormula L arity (n + 1))
    (R : Set (Fin n → M)) :
    (esoQQuantNotMem isAll Θ).Realize Q M R ↔
      ∃ R_Y : Set (Fin (n + 1) → M),
        (∀ a : Fin n → M,
          (if isAll then ∀ b : M, Fin.snoc a b ∈ R_Y else ∃ b : M, Fin.snoc a b ∈ R_Y) ↔
            a ∈ R) ∧
        Θ.Realize Q M R_Y := by
  let as := (n + 1) :: Θ.arities
  let rY : ESOQMatrix L arity (n :: as) (n + 1) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 1 rfl id
  let rX : ESOQMatrix L arity (n :: as) n :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: as) 0 rfl id
  refine realize_esoQQuantPair_iff Q _ Θ R _ fun R_Y Rs' ↦ ?_
  rw [realize_esoQAllN]; refine forall_congr' fun a ↦ ?_
  let S := esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')
  have h0 : rX.Realize Q M S a ↔ a ∈ R := (realize_esoQRelAtom Q S 0 rfl id a).trans Iff.rfl
  have h1 : ∀ b : M, rY.Realize Q M S (Fin.snoc a b) ↔ Fin.snoc a b ∈ R_Y := fun b ↦
    (realize_esoQRelAtom Q S 1 rfl id (Fin.snoc a b)).trans Iff.rfl
  cases isAll
  · change (esoQIff rY.ex rX).Realize Q M S a ↔ _
    rw [realize_esoQIff, ESOQMatrix.realize_ex]
    exact iff_congr (exists_congr h1) h0
  · change (esoQIff rY.all rX).Realize Q M S a ↔ _
    rw [realize_esoQIff, ESOQMatrix.realize_all]
    exact iff_congr (forall_congr' h1) h0

private lemma bool_quant_congr {α : Type*} {b : Bool} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    (if b then ∀ x, P x else ∃ x, P x) ↔ (if b then ∀ x, Q x else ∃ x, Q x) := by
  cases b <;> simp [h]

private lemma mem_teamQuant_iff_of_mem [DecidableEq V] (isAll : Bool) {x : V} {Z : DomTeam V M}
    (hxZ : x ∈ Z.dom) (s : V → Option M) :
    s ∈ (if isAll then Z.teamAll x else Z.teamEx x) ↔
      HasDom s (Z.dom.erase x) ∧
        (if isAll then ∀ b : M, Function.update s x (some b) ∈ Z
         else ∃ b : M, Function.update s x (some b) ∈ Z) := by
  cases isAll <;> simp [DomTeam.mem_teamEx_iff_of_mem hxZ, DomTeam.mem_teamAll_iff_of_mem hxZ]

lemma quant_eq_iff_relOf_mem [DecidableEq V] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {X Y : DomTeam V M} (hX : X.dom = tupleFinset xs)
    (hY : Y.dom = tupleFinset xs) (j : Fin n) (isAll : Bool) :
    (if isAll then Y.teamAll (xs j) else Y.teamEx (xs j)) = X.teamEx (xs j) ↔
      ∀ a : Fin n → M,
        (if isAll then ∀ b : M, Function.update a j b ∈ Y.relOf xs
         else ∃ b : M, Function.update a j b ∈ Y.relOf xs) ↔
          (∃ b : M, Function.update a j b ∈ X.relOf xs) := by
  have hxX : xs j ∈ X.dom := hX ▸ mem_tupleFinset_iff.mpr ⟨j, rfl⟩
  have hxY : xs j ∈ Y.dom := hY ▸ mem_tupleFinset_iff.mpr ⟨j, rfl⟩
  have hdom_op : ∀ Z : DomTeam V M, (if isAll then Z.teamAll (xs j) else Z.teamEx (xs j)).dom =
      Z.dom.erase (xs j) := fun Z ↦ by cases isAll <;> simp
  constructor
  · intro h a
    let s := restrictAssign (assignOfTuple xs a) ((tupleFinset xs).erase (xs j))
    have hmem := iff_of_eq (congrArg (fun T ↦ s ∈ T) h)
    have hds : HasDom s ((tupleFinset xs).erase (xs j)) := by
      have hsub := Finset.inter_eq_right.mpr (Finset.erase_subset (xs j) (tupleFinset xs))
      rw [← hsub]; exact hasDom_restrictAssign (hasDom_assignOfTuple xs a) _
    rw [mem_teamQuant_iff_of_mem isAll hxY, DomTeam.mem_teamEx_iff_of_mem hxX, hX, hY] at hmem
    have hmem' :
        (if isAll then ∀ b : M, Function.update s (xs j) (some b) ∈ Y
         else ∃ b : M, Function.update s (xs j) (some b) ∈ Y) ↔
          ∃ b : M, Function.update s (xs j) (some b) ∈ X :=
      ⟨fun hb ↦ (hmem.mp ⟨hds, hb⟩).2, fun hb ↦ (hmem.mpr ⟨hds, hb⟩).2⟩
    simpa [s, update_restrict_assignOfTuple hxs, ← mem_relOf_iff_assignOfTuple hxs hY,
      ← mem_relOf_iff_assignOfTuple hxs hX] using hmem'
  · intro h
    refine DomTeam.ext (by simp [hdom_op, hX, hY]) fun s ↦ ?_
    rw [mem_teamQuant_iff_of_mem isAll hxY, DomTeam.mem_teamEx_iff_of_mem hxX, hX, hY]
    refine and_congr_right fun hds ↦ ?_
    let s' := Function.update s (xs j) (some (Classical.arbitrary M))
    have hds' : HasDom s' (tupleFinset xs) := fun v ↦ by
      by_cases hv : v = xs j <;> simp [s', hv, hds v, Finset.mem_erase]
    have hupd : ∀ b : M, Function.update s (xs j) (some b) =
        assignOfTuple xs (Function.update (fun i ↦ toTotal s' (xs i)) j b) := fun b ↦ by
      rw [← assignOfTuple_update hxs, ← eq_assignOfTuple hxs hds']
      funext v; by_cases hv : v = xs j <;> simp [s', hv]
    refine (bool_quant_congr fun b ↦ by
      rw [hupd b, ← mem_relOf_iff_assignOfTuple hxs hY]).trans
        ((h _).trans (exists_congr fun b ↦ by
          rw [hupd b, ← mem_relOf_iff_assignOfTuple hxs hX]))

lemma quant_eq_iff_relOf_notMem [DecidableEq V] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    {x : V} (hxs : Function.Injective xs) (hx : x ∉ tupleFinset xs)
    {X Y : DomTeam V M} (hX : X.dom = tupleFinset xs)
    (hY : Y.dom = tupleFinset (Fin.snoc xs x)) (isAll : Bool) :
    (if isAll then Y.teamAll x else Y.teamEx x) = X.teamEx x ↔
      ∀ a : Fin n → M,
        (if isAll then ∀ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)
         else ∃ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)) ↔ a ∈ X.relOf xs := by
  have hxX : x ∉ X.dom := hX ▸ hx
  have hxY : x ∈ Y.dom := by rw [hY, tupleFinset_snoc]; exact Finset.mem_insert_self x _
  have hYerase : Y.dom.erase x = tupleFinset xs := by
    rw [hY, tupleFinset_snoc, Finset.erase_insert hx]
  have hsnoc := snoc_injective hxs hx
  have hdom_op : (if isAll then Y.teamAll x else Y.teamEx x).dom = Y.dom.erase x := by
    cases isAll <;> simp
  have hP : ∀ a : Fin n → M,
      (if isAll then ∀ b : M, Function.update (assignOfTuple xs a) x (some b) ∈ Y
       else ∃ b : M, Function.update (assignOfTuple xs a) x (some b) ∈ Y) ↔
      (if isAll then ∀ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)
       else ∃ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)) := fun a ↦
    bool_quant_congr fun b ↦ by
      rw [assignOfTuple_snoc hxs hx, ← mem_relOf_iff_assignOfTuple hsnoc hY]
  rw [DomTeam.teamEx_of_notMem hxX]
  constructor
  · intro h a
    have hmem := iff_of_eq (congrArg (fun T ↦ assignOfTuple xs a ∈ T) h)
    rw [mem_teamQuant_iff_of_mem isAll hxY, hYerase] at hmem
    simp only [hasDom_assignOfTuple xs a, true_and, hP a,
      ← mem_relOf_iff_assignOfTuple hxs hX] at hmem
    exact hmem
  · intro h
    refine DomTeam.ext (by simp [hdom_op, hYerase, hX]) fun s ↦ ?_
    rw [mem_teamQuant_iff_of_mem isAll hxY, hYerase]
    refine ⟨fun ⟨hds, hb⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have hseq := eq_assignOfTuple hxs hds; rw [hseq] at hb ⊢
      exact (mem_relOf_iff_assignOfTuple hxs hX _).mp ((h _).mp ((hP _).mp hb))
    · have hds : HasDom s (tupleFinset xs) := hX ▸ X.mem_dom s hs
      have hseq := eq_assignOfTuple hxs hds; rw [hseq] at hs
      refine ⟨hds, ?_⟩; rw [hseq]
      exact (hP _).mpr ((h _).mpr ((mem_relOf_iff_assignOfTuple hxs hX _).mpr hs))

/-- Combined variable-index map from `ws ∪ zs` for `ys`. -/
noncomputable def gqCombineIdx [DecidableEq V] {p k m : ℕ}
    (ws : Fin p → V) (zs : Fin k → V) (ys : Fin m → V)
    (hys : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs) : Fin m → Fin (p + k) :=
  fun j ↦
    let _ := Classical.dec (∃ u : Fin p, ws u = ys j)
    if h : ∃ u : Fin p, ws u = ys j then Fin.castAdd k h.choose
    else
      have hv : ∃ v : Fin k, zs v = ys j := by
        rcases Finset.mem_union.mp (hys (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)) with hw | hz
        · exact absurd (mem_tupleFinset_iff.mp hw) h
        · exact mem_tupleFinset_iff.mp hz
      Fin.natAdd p hv.choose

lemma gqCombineIdx_spec [DecidableEq V] {p k m : ℕ}
    {ws : Fin p → V} {zs : Fin k → V} {ys : Fin m → V}
    (hws : Function.Injective ws) (hzs : Function.Injective zs)
    (hys : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs)
    (hdisj : Disjoint (tupleFinset ws) (tupleFinset zs))
    (a : Fin p → M) (c : Fin k → M) (j : Fin m) :
    (∀ u : Fin p, ys j = ws u → Fin.append a c (gqCombineIdx ws zs ys hys j) = a u) ∧
    (∀ v : Fin k, ys j = zs v → Fin.append a c (gqCombineIdx ws zs ys hys j) = c v) := by
  classical
  constructor
  · intro u hu
    have hex : ∃ u' : Fin p, ws u' = ys j := ⟨u, hu.symm⟩
    simp only [gqCombineIdx, hex, ↓reduceDIte, Fin.append_left]
    rw [hws (hex.choose_spec.trans hu)]
  · intro v hv
    have hnot : ¬ ∃ u' : Fin p, ws u' = ys j := fun ⟨u', hu'⟩ ↦
      Finset.disjoint_left.mp hdisj (mem_tupleFinset_iff.mpr ⟨u', rfl⟩)
        (hu' ▸ hv ▸ mem_tupleFinset_iff.mpr ⟨v, rfl⟩)
    simp only [gqCombineIdx, hnot, ↓reduceDIte]
    have hv' : ∃ v' : Fin k, zs v' = ys j := ⟨v, hv.symm⟩
    change Fin.append a c (Fin.natAdd p hv'.choose) = c v
    rw [Fin.append_right, hzs (hv'.choose_spec.trans hv)]

/-- `ESOQMatrix` linking `Y.teamGQ (Q i) zs` and `X.teamExList zs`. -/
noncomputable def gqLinkMatrix [DecidableEq V] (i : ι) {n m p : ℕ}
    (xs : Fin n → V) (ys : Fin m → V) (zs : Fin (arity i) → V) (ws : Fin p → V)
    (hwsX : tupleFinset ws ⊆ tupleFinset xs)
    (hysWZ : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs)
    (as : List ℕ) : ESOQMatrix L arity (n :: m :: as) 0 :=
  let idxX : Fin p → Fin n := liftIndex ws xs hwsX
  let idxY : Fin m → Fin (p + arity i) := gqCombineIdx ws zs ys hysWZ
  let lhs : ESOQMatrix L arity (n :: m :: as) p :=
    .gq i (esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 1 rfl idxY)
  let eqW : List (ESOQMatrix L arity (n :: m :: as) (p + n)) :=
    List.ofFn fun u : Fin p ↦
      .atom (.eq (.var (Fin.castAdd n u)) (.var (Fin.natAdd p (idxX u))))
  let rX : ESOQMatrix L arity (n :: m :: as) (p + n) :=
    esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 0 rfl (fun j ↦ Fin.natAdd p j)
  let rhs : ESOQMatrix L arity (n :: m :: as) p :=
    esoQExN (k := n) (esoQAndList (rX :: eqW))
  esoQAllN (esoQIff lhs rhs)

lemma realize_gqLinkMatrix (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] [Nonempty M] [DecidableEq V] (i : ι) {n m p : ℕ}
    {xs : Fin n → V} {ys : Fin m → V} {zs : Fin (arity i) → V} {ws : Fin p → V}
    (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hzs : Function.Injective zs) (hws : Function.Injective ws)
    (hws_eq : tupleFinset ws = tupleFinset xs \ tupleFinset zs)
    (hys_eq : tupleFinset ys = tupleFinset xs ∪ tupleFinset zs)
    {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    (X Y : DomTeam V M) (hX : X.dom = tupleFinset xs) (hY : Y.dom = tupleFinset ys) :
    let hwsX : tupleFinset ws ⊆ tupleFinset xs := by rw [hws_eq]; exact Finset.sdiff_subset
    let hysWZ : tupleFinset ys ⊆ tupleFinset ws ∪ tupleFinset zs := by
      rw [hys_eq, hws_eq, Finset.sdiff_union_self_eq_union]
    (gqLinkMatrix (L := L) i xs ys zs ws hwsX hysWZ as).Realize Q M
      (esoConsRel (fun a ↦ a ∈ X.relOf xs) (esoConsRel (fun a ↦ a ∈ Y.relOf ys) Rs))
      Fin.elim0 ↔
      Y.teamGQ (Q i) zs = X.teamExList (tupleList zs) := by
  intro hwsX hysWZ
  have hdisj : Disjoint (tupleFinset ws) (tupleFinset zs) := by
    rw [hws_eq]; exact Finset.sdiff_disjoint
  have hexDom : (X.teamExList (tupleList zs)).dom = tupleFinset ws := by
    rw [DomTeam.teamExList_dom_eq, tupleList_toFinset, hX, hws_eq]
  have hGQDom : (Y.teamGQ (Q i) zs).dom = tupleFinset ws := by
    rw [DomTeam.teamGQ_dom, hY, hys_eq, hws_eq]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hysY : ∀ j : Fin (arity i), zs j ∈ Y.dom := fun j ↦ by
    rw [hY, hys_eq]; exact Finset.mem_union_right _ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)
  let S := esoConsRel (fun a ↦ a ∈ X.relOf xs) (esoConsRel (fun a ↦ a ∈ Y.relOf ys) Rs)
  have hlhs : ∀ a : Fin p → M,
      (ESOQMatrix.gq (L := L) (arity := arity) (as := n :: m :: as) i
        (esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 1 rfl
          (gqCombineIdx ws zs ys hysWZ))).Realize Q M S a ↔
        assignOfTuple ws a ∈ Y.teamGQ (Q i) zs := by
    intro a
    rw [ESOQMatrix.realize_gq, DomTeam.mem_teamGQ_iff]
    have hd_a : HasDom (assignOfTuple ws a) (Y.dom \ tupleFinset zs) := by
      have heq : Y.dom \ tupleFinset zs = tupleFinset ws := by
        rw [hY, hys_eq, hws_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [heq]; exact hasDom_assignOfTuple ws a
    refine (iff_of_eq (congrArg ((Q i).mem M) (Set.ext fun c ↦ ?_))).trans
      (and_iff_right hd_a).symm
    simp only [Set.mem_ofPred_eq, realize_esoQRelAtom, Fin.cast_refl, id_eq]
    have h1 : S 1 (fun j : Fin m ↦ Fin.append a c (gqCombineIdx ws zs ys hysWZ j)) ↔
        (fun j : Fin m ↦ Fin.append a c (gqCombineIdx ws zs ys hysWZ j)) ∈ Y.relOf ys := by
      change esoConsRel (fun a ↦ a ∈ X.relOf xs) (esoConsRel (fun a ↦ a ∈ Y.relOf ys) Rs)
        (Fin.succ 0) _ ↔ _
      rw [esoConsRel_succ, esoConsRel_zero]
    exact h1.trans ((mem_relOf_iff_assignOfTuple hys hY _).trans (by
      rw [DomTeam.mem_fiberTuple_iff_of_inj hzs hysY hd_a]
      suffices hassign :
          assignOfTuple ys (fun j ↦ Fin.append a c (gqCombineIdx ws zs ys hysWZ j)) =
            updateTupleOpt (assignOfTuple ws a) zs c by rw [hassign]
      refine assignOfTuple_eq_of_eq hys (by
        have hu : tupleFinset ys = tupleFinset ws ∪ tupleFinset zs := by
          rw [hys_eq, hws_eq, Finset.sdiff_union_self_eq_union]
        rw [hu]; exact hasDom_updateTupleOpt (hasDom_assignOfTuple ws a) zs c) fun j ↦ ?_
      rcases Finset.mem_union.mp (hysWZ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)) with hw | hz
      · obtain ⟨u, hu⟩ := mem_tupleFinset_iff.mp hw
        have hnot : ys j ∉ tupleFinset zs := fun hm ↦
          Finset.disjoint_left.mp hdisj (hu ▸ hw) hm
        rw [(gqCombineIdx_spec hws hzs hysWZ hdisj a c j).1 u hu.symm]
        change updateTuple (assignOfTuple ws a) zs (fun i ↦ some (c i)) (ys j) = some (a u)
        rw [updateTuple_apply_of_notMem _ _ hnot, ← hu, assignOfTuple_apply hws]
      · obtain ⟨v, hv⟩ := mem_tupleFinset_iff.mp hz
        rw [(gqCombineIdx_spec hws hzs hysWZ hdisj a c j).2 v hv.symm]
        change updateTuple (assignOfTuple ws a) zs (fun i ↦ some (c i)) (ys j) = some (c v)
        rw [← hv, updateTuple_apply_of_inj _ hzs]))
  have hrhs : ∀ a : Fin p → M,
      (esoQExN (k := n) (esoQAndList
        (esoQRelAtom (L := L) (arity := arity) (as := n :: m :: as) 0 rfl
            (fun j ↦ Fin.natAdd p j) ::
          List.ofFn fun u : Fin p ↦
            .atom (.eq (.var (Fin.castAdd n u))
              (.var (Fin.natAdd p (liftIndex ws xs hwsX u))))))).Realize Q M S a ↔
        assignOfTuple ws a ∈ X.teamExList (tupleList zs) := by
    intro a
    rw [realize_esoQExN, DomTeam.mem_teamExList_iff, tupleList_toFinset, hX, ← hws_eq]
    simp only [hasDom_assignOfTuple ws a, true_and]
    constructor
    · rintro ⟨b, hb⟩
      rw [realize_esoQAndList Q S] at hb
      have hb0 := hb _ List.mem_cons_self
      simp only [realize_esoQRelAtom, Fin.cast_refl] at hb0
      have hbmem : assignOfTuple xs b ∈ X := by
        have hb0' : S 0 (fun j : Fin n ↦ Fin.append a b (Fin.natAdd p j)) := hb0
        simp only [esoConsRel_zero, S] at hb0'
        have hb0'' : b ∈ X.relOf xs := by simpa [Fin.append_right] using hb0'
        exact (mem_relOf_iff_assignOfTuple hxs hX b).mp hb0''
      refine ⟨assignOfTuple xs b, hbmem, fun v hv ↦ ?_⟩
      obtain ⟨u, rfl⟩ := mem_tupleFinset_iff.mp hv
      have heq := hb _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨u, rfl⟩))
      simp only [ESOQMatrix.realize_atom, Atom.realize_eq, Term.realize_var, Fin.append_left,
        Fin.append_right] at heq
      rw [assignOfTuple_apply hws]
      conv_rhs => rw [← liftIndex_spec ws xs hwsX u]
      rw [assignOfTuple_apply hxs, heq]
    · rintro ⟨s', hs'X, hs'eq⟩
      have hds' : HasDom s' (tupleFinset xs) := hX ▸ X.mem_dom s' hs'X
      let b : Fin n → M := fun j ↦ toTotal s' (xs j)
      refine ⟨b, (realize_esoQAndList Q S _ _).mpr ?_⟩
      intro Φ hΦ; rcases List.mem_cons.mp hΦ with rfl | hΦ
      · simp only [realize_esoQRelAtom, Fin.cast_refl]
        have hmem : b ∈ X.relOf xs := by
          rw [mem_relOf_iff_assignOfTuple hxs hX, ← eq_assignOfTuple hxs hds']; exact hs'X
        change S 0 (fun j : Fin n ↦ Fin.append a b (Fin.natAdd p j))
        simpa [esoConsRel_zero, S, Fin.append_right] using hmem
      · obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hΦ
        simp only [ESOQMatrix.realize_atom, Atom.realize_eq, Term.realize_var, Fin.append_left,
          Fin.append_right]
        have heqv := hs'eq (ws u) (mem_tupleFinset_iff.mpr ⟨u, rfl⟩)
        rw [assignOfTuple_apply hws] at heqv
        have hto : some (b (liftIndex ws xs hwsX u)) = s' (ws u) := by
          dsimp [b]; rw [liftIndex_spec ws xs hwsX u]
          exact some_toTotal_of_mem_dom hds' (hwsX (mem_tupleFinset_iff.mpr ⟨u, rfl⟩))
        exact Option.some.inj (heqv.trans hto.symm)
  simp only [gqLinkMatrix, realize_esoQAllN, realize_esoQIff]
  constructor
  · intro h
    refine DomTeam.ext (hGQDom.trans hexDom.symm) fun s ↦ ?_
    by_cases hds : HasDom s (tupleFinset ws)
    · rw [eq_assignOfTuple hws hds, ← hlhs, ← hrhs]; exact h _
    · exact ⟨fun hs ↦ absurd (hGQDom ▸ (Y.teamGQ (Q i) zs).mem_dom s hs) hds,
        fun hs ↦ absurd (hexDom ▸ (X.teamExList (tupleList zs)).mem_dom s hs) hds⟩
  · intro h a
    have h1 := hlhs a; have h2 := hrhs a
    change (ESOQMatrix.gq i _).Realize Q M S a ↔ _ at h1
    change (esoQExN _).Realize Q M S a ↔ _ at h2
    exact h1.trans ((by rw [h] : assignOfTuple ws a ∈ Y.teamGQ (Q i) zs ↔
      assignOfTuple ws a ∈ X.teamExList (tupleList zs)).trans h2.symm)

end

end Papers.arxiv_2404_17295

