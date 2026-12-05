module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "ProofCloud: A Proof Retrieval
   Engine for Verified Proofs in Higher Order Logic", arXiv:2412.20947,
   https://arxiv.org/abs/2412.20947. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2412_20947.HOLSyntax

import Mathlib.Data.List.Basic

/-!
# Dedukti ($\lambda\Pi$-Calculus Modulo) Core, Confluence, and Typing

Formalizes the $\lambda\Pi$-calculus Modulo (Dedukti) logical framework with the Cousineau–Dowek /
Holide rewrite rule `term (arr A B) ⇝ Π _ : term A. term B` referenced in Section 4.2
(`main.tex:1294-1314`) of `arXiv:2412.20947` (*ProofCloud: A Proof Retrieval Engine for Verified
Proofs in Higher Order Logic* by Shuai Wang).

## Main definitions

- `Papers.arxiv_2412_20947.DkVar`, `Papers.arxiv_2412_20947.DkConst`,
  `Papers.arxiv_2412_20947.DkTerm`: locally nameless / de Bruijn $\lambda\Pi$-calculus Modulo
  terms with Holide 1 and Holide 2 constants (`Sym`, `Trans`, `ProveHyp`).
- `Papers.arxiv_2412_20947.DkParRed`, `Papers.arxiv_2412_20947.DkConv`: parallel
  $\beta$-plus-Holide reduction and its equivalence closure `≡_{βΣ}`.
- `Papers.arxiv_2412_20947.DkHasType`: $\lambda\Pi$-calculus Modulo typing judgment.

## Main results

- `Papers.arxiv_2412_20947.dkConv_church_rosser`: Church–Rosser / confluence theorem for
  $\beta$-reduction combined with the Holide rewrite rule `term (arr A B) ⇝ Π _ : term A. term B`
  via Takahashi's complete development.
- `Papers.arxiv_2412_20947.dkConv_pi_inj`: injectivity of `Π`-types modulo `DkConv`.
- `Papers.arxiv_2412_20947.dkConv_normal_eq`: distinct normal forms are non-convertible, yielding
  sharp non-convertibility lemmas used to verify the Section 4.2 formalization-note witnesses.
-/

public section

namespace Papers.arxiv_2412_20947

/-- Free variable namespace in Dedukti terms, keeping HOL type variables, HOL term variables,
and HOL proof hypothesis variables disjoint. -/
inductive DkVar : Type where
  /-- Translated HOL type variable `α : type`. -/
  | tyVar (α : TyVar)
  /-- Translated HOL term variable `x : term |A|`. -/
  | tmVar (x : VarId)
  /-- Translated HOL hypothesis variable `h_φ : proof |φ|`. -/
  | hypVar (φ : Tm)
  /-- Auxiliary named free variable. -/
  | aux (n : Nat)
  deriving DecidableEq

/-- Constants of the Holide 1 (OpenTheory v5) and Holide 2 (OpenTheory v6) Dedukti signatures
(Section 4.2, `main.tex:1297-1314`). -/
inductive DkConst : Type where
  /-- Dedukti encoding sort `type : Type`. -/
  | dkType
  /-- Dedukti term family `term : type → Type`. -/
  | dkTerm
  /-- Dedukti proof family `proof : term bool → Type`. -/
  | dkProof
  /-- Encoded HOL boolean type `bool : type`. -/
  | dkBool
  /-- Encoded HOL function type constructor `arr : type → type → type`. -/
  | dkArr
  /-- Encoded HOL polymorphic equality `eq : Π α : type. term α → term α → term bool`. -/
  | dkEq
  /-- Encoded HOL Hilbert choice `choice : Π α : type. (term α → term bool) → term α`. -/
  | dkChoice
  /-- Encoded custom HOL type operator `p` of arity `n`. -/
  | dkCustomTyOp (name : String) (arity : Nat)
  /-- Encoded custom HOL term constant `c` at type `A`. -/
  | dkCustomConst (name : String) (ty : Ty)
  /-- Base Holide 1 combinator for `refl`. -/
  | dkRefl
  /-- Base Holide 1 combinator for `eqMp`. -/
  | dkEqMp
  /-- Base Holide 1 combinator for `absThm`. -/
  | dkAbsThm
  /-- Base Holide 1 combinator for `appThm`. -/
  | dkAppThm
  /-- Base Holide 1 combinator for `deductAntisym`. -/
  | dkDeductAntisym
  /-- Holide 2 new constant `Sym` (`main.tex:1302, 1310`). -/
  | dkSym
  /-- Holide 2 new constant `Trans` (`main.tex:1303, 1311`). -/
  | dkTrans
  /-- Holide 2 new constant `ProveHyp` (`main.tex:1304, 1313`). -/
  | dkProveHyp
  deriving DecidableEq

/-- Dedukti ($\lambda\Pi$-calculus Modulo) preterms using de Bruijn indices for bound variables
and `DkVar` for free variables. -/
inductive DkTerm : Type where
  /-- Sort `Type`. -/
  | sortType
  /-- Sort `Kind`. -/
  | sortKind
  /-- De Bruijn bound variable `k`. -/
  | bvar (k : Nat)
  /-- Named free variable `x`. -/
  | fvar (x : DkVar)
  /-- Signature constant `c`. -/
  | const (c : DkConst)
  /-- Application `f a`. -/
  | app (f a : DkTerm)
  /-- Typed lambda abstraction `λ _ : dom. body`. -/
  | lam (dom body : DkTerm)
  /-- Dependent product `Π _ : dom. cod`. -/
  | pi (dom cod : DkTerm)
  deriving DecidableEq

/-- Helper: `term A` in Dedukti. -/
abbrev dkTermApp (A : DkTerm) : DkTerm := .app (.const .dkTerm) A

/-- Helper: `proof p` in Dedukti. -/
abbrev dkProofApp (p : DkTerm) : DkTerm := .app (.const .dkProof) p

/-- Helper: `arr A B` in Dedukti. -/
abbrev dkArrApp (A B : DkTerm) : DkTerm := .app (.app (.const .dkArr) A) B

/-- Helper: `eq A x y` in Dedukti. -/
abbrev dkEqApp (A x y : DkTerm) : DkTerm := .app (.app (.app (.const .dkEq) A) x) y

/-- Helper: left-associated application of `f` to a list of arguments. -/
@[expose] def dkApps (f : DkTerm) : List DkTerm → DkTerm
  | [] => f
  | a :: as => dkApps (.app f a) as

/-- De Bruijn index shift `shift d c M`, incrementing bound variables `≥ c` by `d`. -/
@[expose] def DkTerm.shift (d c : Nat) : DkTerm → DkTerm
  | .sortType => .sortType
  | .sortKind => .sortKind
  | .bvar k => if k < c then .bvar k else .bvar (k + d)
  | .fvar x => .fvar x
  | .const cs => .const cs
  | .app f a => .app (f.shift d c) (a.shift d c)
  | .lam dom body => .lam (dom.shift d c) (body.shift d (c + 1))
  | .pi dom cod => .pi (dom.shift d c) (cod.shift d (c + 1))

/-- Non-dependent function type `A → B` in Dedukti (shifting `B` by `1` under the binder). -/
abbrev dkArrow (A B : DkTerm) : DkTerm := .pi A (B.shift 1 0)

/-- Capture-avoiding de Bruijn substitution `M.substBVar k u`, replacing `bvar k` by `u` and
decrementing `bvar j` for `j > k`. -/
@[expose] def DkTerm.substBVar (M : DkTerm) (k : Nat) (u : DkTerm) : DkTerm :=
  match M with
  | .sortType => .sortType
  | .sortKind => .sortKind
  | .bvar j =>
    if j == k then u
    else if k < j then .bvar (j - 1)
    else .bvar j
  | .fvar x => .fvar x
  | .const cs => .const cs
  | .app f a => .app (f.substBVar k u) (a.substBVar k u)
  | .lam dom body => .lam (dom.substBVar k u) (body.substBVar (k + 1) (u.shift 1 0))
  | .pi dom cod => .pi (dom.substBVar k u) (cod.substBVar (k + 1) (u.shift 1 0))

/-- Close free variable `x` into de Bruijn index `k`. -/
@[expose] def DkTerm.closeVar (M : DkTerm) (k : Nat) (x : DkVar) : DkTerm :=
  match M with
  | .sortType => .sortType
  | .sortKind => .sortKind
  | .bvar j => .bvar j
  | .fvar y => if y == x then .bvar k else .fvar y
  | .const cs => .const cs
  | .app f a => .app (f.closeVar k x) (a.closeVar k x)
  | .lam dom body => .lam (dom.closeVar k x) (body.closeVar (k + 1) x)
  | .pi dom cod => .pi (dom.closeVar k x) (cod.closeVar (k + 1) x)

/-- Substitute free variable `x` with term `u` (shifting `u` under binders). -/
@[expose] def DkTerm.substFVar (M : DkTerm) (x : DkVar) (u : DkTerm) : DkTerm :=
  match M with
  | .sortType => .sortType
  | .sortKind => .sortKind
  | .bvar j => .bvar j
  | .fvar y => if y == x then u else .fvar y
  | .const cs => .const cs
  | .app f a => .app (f.substFVar x u) (a.substFVar x u)
  | .lam dom body => .lam (dom.substFVar x u) (body.substFVar x (u.shift 1 0))
  | .pi dom cod => .pi (dom.substFVar x u) (cod.substFVar x (u.shift 1 0))

/-- Predicate asserting a Dedukti term has no loose de Bruijn indices `≥ k`. -/
@[expose] def DkTerm.closedAt (k : Nat) : DkTerm → Bool
  | .sortType => true
  | .sortKind => true
  | .bvar j => decide (j < k)
  | .fvar _ => true
  | .const _ => true
  | .app f a => f.closedAt k && a.closedAt k
  | .lam dom body => dom.closedAt k && body.closedAt (k + 1)
  | .pi dom cod => dom.closedAt k && cod.closedAt (k + 1)

theorem DkTerm.shift_zero (c : Nat) (M : DkTerm) : M.shift 0 c = M := by
  induction M generalizing c with
  | sortType => rfl
  | sortKind => rfl
  | bvar k => simp [DkTerm.shift]
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.shift, ihf, iha]
  | lam d b ihd ihb => simp [DkTerm.shift, ihd, ihb]
  | pi d c' ihd ihc => simp [DkTerm.shift, ihd, ihc]

theorem DkTerm.shift_eq_of_closedAt {d c k : Nat} {M : DkTerm}
    (h : M.closedAt k = true) (hck : k ≤ c) : M.shift d c = M := by
  induction M generalizing c k with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.closedAt, decide_eq_true_eq] at h
    have hjc : j < c := Nat.lt_of_lt_of_le h hck
    simp [DkTerm.shift, hjc]
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [DkTerm.shift, ihf h.1 hck, iha h.2 hck]
  | lam dom body ihd ihb =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [DkTerm.shift, ihd h.1 hck, ihb h.2 (Nat.add_le_add_right hck 1)]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [DkTerm.shift, ihd h.1 hck, ihc h.2 (Nat.add_le_add_right hck 1)]

theorem DkTerm.shift_shift_comm (d₁ d₂ c₁ c₂ : Nat) (h : c₁ ≤ c₂) (M : DkTerm) :
    (M.shift d₁ c₁).shift d₂ (c₂ + d₁) = (M.shift d₂ c₂).shift d₁ c₁ := by
  induction M generalizing c₁ c₂ with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    by_cases hj1 : j < c₁
    · have hj2 : j < c₂ := Nat.lt_of_lt_of_le hj1 h
      have hj3 : j < c₂ + d₁ := by omega
      simp [DkTerm.shift, hj1, hj2, hj3]
    · by_cases hj2 : j < c₂
      · have hj3 : j + d₁ < c₂ + d₁ := by omega
        simp [DkTerm.shift, hj1, hj2, hj3]
      · have hj3 : ¬ (j + d₁ < c₂ + d₁) := by omega
        have hj4 : ¬ (j + d₂ < c₁) := by omega
        simp only [DkTerm.shift, hj1, hj2, hj3, hj4, ↓reduceIte]
        congr 1
        omega
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.shift, ihf _ _ h, iha _ _ h]
  | lam dom body ihd ihb =>
    simp only [DkTerm.shift]
    have h1 := ihb (c₁ + 1) (c₂ + 1) (Nat.add_le_add_right h 1)
    have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
    rw [heq] at h1
    rw [ihd _ _ h, h1]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.shift]
    have h1 := ihc (c₁ + 1) (c₂ + 1) (Nat.add_le_add_right h 1)
    have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
    rw [heq] at h1
    rw [ihd _ _ h, h1]

theorem DkTerm.shift_substBVar_ge (d c k : Nat) (h : k ≤ c) (u M : DkTerm) :
    (M.substBVar k u).shift d c = (M.shift d (c + 1)).substBVar k (u.shift d c) := by
  induction M generalizing c k u with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.substBVar, DkTerm.shift]
    by_cases hjk : j = k
    · subst hjk
      have hjc : j < c + 1 := by omega
      simp [DkTerm.substBVar, hjc]
    · have hbeq : (j == k) = false := beq_false_of_ne hjk
      by_cases hkj : k < j
      · by_cases hjc1 : j < c + 1
        · have hj1c : j - 1 < c := by omega
          simp [DkTerm.shift, DkTerm.substBVar, hbeq, hkj, hjc1, hj1c]
        · have hj1c : ¬ (j - 1 < c) := by omega
          have hkj' : k < j + d := by omega
          have hbeq' : (j + d == k) = false := beq_false_of_ne (by omega)
          simp only [hbeq, Bool.false_eq_true, hkj, ↓reduceIte, hjc1]
          simp only [DkTerm.shift, DkTerm.substBVar, hj1c, hbeq', Bool.false_eq_true, hkj',
            ↓reduceIte]
          congr 1
          omega
      · have hjc1 : j < c + 1 := by omega
        have hjc : j < c := by omega
        simp [DkTerm.shift, DkTerm.substBVar, hbeq, hkj, hjc1, hjc]
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.substBVar, DkTerm.shift, ihf _ _ h, iha _ _ h]
  | lam dom body ihd ihb =>
    simp only [DkTerm.substBVar, DkTerm.shift]
    rw [ihd c k h u]
    have hcomm := DkTerm.shift_shift_comm 1 d 0 c (Nat.zero_le c) u
    have hstep := ihb (c + 1) (k + 1) (Nat.add_le_add_right h 1) (u.shift 1 0)
    rw [hcomm] at hstep
    rw [hstep]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.substBVar, DkTerm.shift]
    rw [ihd c k h u]
    have hcomm := DkTerm.shift_shift_comm 1 d 0 c (Nat.zero_le c) u
    have hstep := ihc (c + 1) (k + 1) (Nat.add_le_add_right h 1) (u.shift 1 0)
    rw [hcomm] at hstep
    rw [hstep]

theorem DkTerm.shift_substBVar_le (d c k : Nat) (h : c ≤ k) (u M : DkTerm) :
    (M.substBVar k u).shift d c = (M.shift d c).substBVar (k + d) (u.shift d c) := by
  induction M generalizing c k u with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.substBVar, DkTerm.shift]
    by_cases hjk : j = k
    · subst hjk
      have hjc : ¬ (j < c) := by omega
      simp [DkTerm.substBVar, hjc]
    · have hbeq : (j == k) = false := beq_false_of_ne hjk
      by_cases hkj : k < j
      · have hjc : ¬ (j < c) := by omega
        have hj1c : ¬ (j - 1 < c) := by omega
        have hbeq' : (j + d == k + d) = false := beq_false_of_ne (by omega)
        have hkj' : k + d < j + d := by omega
        simp only [hbeq, Bool.false_eq_true, hkj, ↓reduceIte, hjc]
        simp only [DkTerm.shift, DkTerm.substBVar, hj1c, hbeq', Bool.false_eq_true, hkj',
          ↓reduceIte]
        congr 1
        omega
      · by_cases hjc : j < c
        · have hbeq' : (j == k + d) = false := beq_false_of_ne (by omega)
          have hkj' : ¬ (k + d < j) := by omega
          simp [hbeq, hkj, DkTerm.shift, hjc, DkTerm.substBVar, hbeq', hkj']
        · have hbeq' : (j + d == k + d) = false := beq_false_of_ne (by omega)
          have hkj' : ¬ (k + d < j + d) := by omega
          simp [hbeq, hkj, DkTerm.shift, hjc, DkTerm.substBVar, hbeq', hkj']
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.substBVar, DkTerm.shift, ihf _ _ h, iha _ _ h]
  | lam dom body ihd ihb =>
    simp only [DkTerm.substBVar, DkTerm.shift]
    rw [ihd c k h u]
    have hcomm := DkTerm.shift_shift_comm 1 d 0 c (Nat.zero_le c) u
    have hstep := ihb (c + 1) (k + 1) (Nat.add_le_add_right h 1) (u.shift 1 0)
    have hkd : k + 1 + d = k + d + 1 := by omega
    rw [hcomm, hkd] at hstep
    rw [hstep]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.substBVar, DkTerm.shift]
    rw [ihd c k h u]
    have hcomm := DkTerm.shift_shift_comm 1 d 0 c (Nat.zero_le c) u
    have hstep := ihc (c + 1) (k + 1) (Nat.add_le_add_right h 1) (u.shift 1 0)
    have hkd : k + 1 + d = k + d + 1 := by omega
    rw [hcomm, hkd] at hstep
    rw [hstep]

theorem DkTerm.substBVar_shift_cancel (k : Nat) (u M : DkTerm) :
    (M.shift 1 k).substBVar k u = M := by
  induction M generalizing k u with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.shift]
    by_cases hjk : j < k
    · have hbeq : (j == k) = false := beq_false_of_ne (by omega)
      have hkj : ¬ (k < j) := by omega
      simp [hjk, DkTerm.substBVar, hbeq, hkj]
    · have hbeq : (j + 1 == k) = false := beq_false_of_ne (by omega)
      have hkj : k < j + 1 := by omega
      simp [hjk, DkTerm.substBVar, hbeq, hkj]
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.shift, DkTerm.substBVar, ihf, iha]
  | lam dom body ihd ihb => simp [DkTerm.shift, DkTerm.substBVar, ihd, ihb]
  | pi dom cod ihd ihc => simp [DkTerm.shift, DkTerm.substBVar, ihd, ihc]

theorem DkTerm.substBVar_substBVar (k l : Nat) (h : k ≤ l) (u v M : DkTerm) :
    (M.substBVar k u).substBVar l v =
      (M.substBVar (l + 1) (v.shift 1 k)).substBVar k (u.substBVar l v) := by
  induction M generalizing k l u v with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.substBVar]
    by_cases hjk : j = k
    · subst hjk
      have hne : (j == l + 1) = false := beq_false_of_ne (by omega)
      have hlt : ¬ (l + 1 < j) := by omega
      simp [DkTerm.substBVar, hne, hlt]
    · have hbeq : (j == k) = false := beq_false_of_ne hjk
      by_cases hkj : k < j
      · by_cases hjl1 : j = l + 1
        · subst hjl1
          simp only [hbeq, Bool.false_eq_true, hkj, ↓reduceIte, beq_self_eq_true]
          simp only [DkTerm.substBVar, Nat.add_sub_cancel, beq_self_eq_true, ↓reduceIte]
          exact (DkTerm.substBVar_shift_cancel k _ v).symm
        · have hbeql1 : (j == l + 1) = false := beq_false_of_ne hjl1
          have hbeql : (j - 1 == l) = false := beq_false_of_ne (by omega)
          by_cases hl1j : l + 1 < j
          · have hlj1 : l < j - 1 := by omega
            have hbeq' : (j - 1 == k) = false := beq_false_of_ne (by omega)
            have hkj' : k < j - 1 := by omega
            simp [hbeq, hkj, hbeql1, hl1j, DkTerm.substBVar, hbeql, hlj1, hbeq', hkj']
          · have hlj1 : ¬ (l < j - 1) := by omega
            simp [hbeq, hkj, hbeql1, hl1j, DkTerm.substBVar, hbeql, hlj1]
      · have hbeql1 : (j == l + 1) = false := beq_false_of_ne (by omega)
        have hl1j : ¬ (l + 1 < j) := by omega
        have hbeql : (j == l) = false := beq_false_of_ne (by omega)
        have hlj : ¬ (l < j) := by omega
        simp [hbeq, hkj, hbeql1, hl1j, DkTerm.substBVar, hbeql, hlj]
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.substBVar, ihf _ _ h, iha _ _ h]
  | lam dom body ihd ihb =>
    simp only [DkTerm.substBVar]
    rw [ihd k l h u v]
    have hcomm := DkTerm.shift_shift_comm 1 1 0 k (Nat.zero_le k) v
    have hshift := DkTerm.shift_substBVar_le 1 0 l (Nat.zero_le l) v u
    have hstep := ihb (k + 1) (l + 1) (Nat.add_le_add_right h 1) (u.shift 1 0) (v.shift 1 0)
    rw [hcomm, ← hshift] at hstep
    rw [hstep]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.substBVar]
    rw [ihd k l h u v]
    have hcomm := DkTerm.shift_shift_comm 1 1 0 k (Nat.zero_le k) v
    have hshift := DkTerm.shift_substBVar_le 1 0 l (Nat.zero_le l) v u
    have hstep := ihc (k + 1) (l + 1) (Nat.add_le_add_right h 1) (u.shift 1 0) (v.shift 1 0)
    rw [hcomm, ← hshift] at hstep
    rw [hstep]

/-- Parallel reduction relation `M ⇒ N` in $\lambda\Pi$-calculus Modulo combining parallel
$\beta$-reduction and the Cousineau–Dowek / Holide rewrite rule
`term (arr A B) ⇝ Π _ : term A. term B`. -/
inductive DkParRed : DkTerm → DkTerm → Prop where
  /-- Reflexivity on `Type`. -/
  | sortType : DkParRed .sortType .sortType
  /-- Reflexivity on `Kind`. -/
  | sortKind : DkParRed .sortKind .sortKind
  /-- Reflexivity on bound variables. -/
  | bvar (k : Nat) : DkParRed (.bvar k) (.bvar k)
  /-- Reflexivity on free variables. -/
  | fvar (x : DkVar) : DkParRed (.fvar x) (.fvar x)
  /-- Reflexivity on constants. -/
  | const (c : DkConst) : DkParRed (.const c) (.const c)
  /-- Congruence for application. -/
  | app {f f' a a' : DkTerm} : DkParRed f f' → DkParRed a a' → DkParRed (.app f a) (.app f' a')
  /-- Congruence for lambda abstraction. -/
  | lam {d d' b b' : DkTerm} : DkParRed d d' → DkParRed b b' → DkParRed (.lam d b) (.lam d' b')
  /-- Congruence for dependent product. -/
  | pi {d d' c c' : DkTerm} : DkParRed d d' → DkParRed c c' → DkParRed (.pi d c) (.pi d' c')
  /-- Parallel $\beta$-contraction `(λ _ : d. b) a ⇒ b'[0 := a']`. -/
  | beta {d b b' a a' : DkTerm} :
      DkParRed b b' → DkParRed a a' → DkParRed (.app (.lam d b) a) (b'.substBVar 0 a')
  /-- Holide rewrite rule `term (arr A B) ⇒ Π _ : term A'. term (shift 1 0 B')`. -/
  | termArr {A A' B B' : DkTerm} :
      DkParRed A A' → DkParRed B B' →
      DkParRed (dkTermApp (dkArrApp A B)) (.pi (dkTermApp A') (dkTermApp (B'.shift 1 0)))

/-- Conversion equivalence `M ≡_{βΣ} N` generated by parallel $\beta$-plus-Holide reduction. -/
abbrev DkConv : DkTerm → DkTerm → Prop := Relation.EqvGen DkParRed

/-- Multi-step parallel reduction `M ⇒* N`. -/
abbrev DkRedStar : DkTerm → DkTerm → Prop := Relation.ReflTransGen DkParRed

theorem DkParRed.refl (M : DkTerm) : DkParRed M M := by
  induction M with
  | sortType => exact .sortType
  | sortKind => exact .sortKind
  | bvar k => exact .bvar k
  | fvar x => exact .fvar x
  | const c => exact .const c
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ ihd ihc => exact .pi ihd ihc

theorem DkParRed.shift {M N : DkTerm} (h : DkParRed M N) (d c : Nat) :
    DkParRed (M.shift d c) (N.shift d c) := by
  induction h generalizing c with
  | sortType => exact .sortType
  | sortKind => exact .sortKind
  | bvar _ => exact DkParRed.refl _
  | fvar x => exact .fvar x
  | const cs => exact .const cs
  | app _ _ ihf iha => exact .app (ihf c) (iha c)
  | lam _ _ ihd ihb => exact .lam (ihd c) (ihb (c + 1))
  | pi _ _ ihd ihc => exact .pi (ihd c) (ihc (c + 1))
  | @beta dom b b' a a' _ _ ihb iha =>
    rw [DkTerm.shift, DkTerm.shift, DkTerm.shift_substBVar_ge d c 0 (Nat.zero_le c)]
    exact .beta (ihb (c + 1)) (iha c)
  | @termArr A A' B B' _ _ ihA ihB =>
    simp only [DkTerm.shift]
    rw [DkTerm.shift_shift_comm 1 d 0 c (Nat.zero_le c)]
    exact .termArr (ihA c) (ihB c)

theorem DkParRed.substBVar {M M' u u' : DkTerm} (hM : DkParRed M M') (hu : DkParRed u u')
    (k : Nat) : DkParRed (M.substBVar k u) (M'.substBVar k u') := by
  induction hM generalizing k u u' with
  | sortType => exact .sortType
  | sortKind => exact .sortKind
  | bvar j =>
    simp only [DkTerm.substBVar]
    split
    · exact hu
    · split <;> exact .bvar _
  | fvar x => exact .fvar x
  | const cs => exact .const cs
  | app _ _ ihf iha => exact .app (ihf hu k) (iha hu k)
  | lam _ _ ihd ihb => exact .lam (ihd hu k) (ihb (hu.shift 1 0) (k + 1))
  | pi _ _ ihd ihc => exact .pi (ihd hu k) (ihc (hu.shift 1 0) (k + 1))
  | @beta dom b b' a a' _ _ ihb iha =>
    simp only [DkTerm.substBVar]
    rw [DkTerm.substBVar_substBVar 0 k (Nat.zero_le k)]
    exact .beta (ihb (hu.shift 1 0) (k + 1)) (iha hu k)
  | @termArr A A' B B' _ _ ihA ihB =>
    simp only [DkTerm.substBVar]
    have hsh := DkTerm.shift_substBVar_le 1 0 k (Nat.zero_le k) u' B'
    rw [← hsh]
    exact .termArr (ihA hu k) (ihB hu k)

/-- Takahashi's complete development `dev M`, simultaneously contracting every $\beta$-redex and
every `term (arr A B)` redex in `M`. -/
def DkTerm.dev : DkTerm → DkTerm
  | .sortType => .sortType
  | .sortKind => .sortKind
  | .bvar k => .bvar k
  | .fvar x => .fvar x
  | .const cs => .const cs
  | .lam d b => .lam d.dev b.dev
  | .pi d c => .pi d.dev c.dev
  | .app (.lam _ b) a => b.dev.substBVar 0 a.dev
  | .app (.const .dkTerm) (.app (.app (.const .dkArr) A) B) =>
    .pi (dkTermApp A.dev) (dkTermApp (B.dev.shift 1 0))
  | .app f a => .app f.dev a.dev

/-- Key Takahashi lemma: every parallel reduction step `M ⇒ N` can be completed to `N ⇒ dev M`. -/
theorem DkParRed.to_dev {M N : DkTerm} (h : DkParRed M N) : DkParRed N M.dev := by
  induction h with
  | sortType => exact .sortType
  | sortKind => exact .sortKind
  | bvar k => exact .bvar k
  | fvar x => exact .fvar x
  | const cs => exact .const cs
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ ihd ihc => exact .pi ihd ihc
  | @beta dom b b' a a' _ _ ihb iha =>
    simp only [DkTerm.dev]
    exact ihb.substBVar iha 0
  | @termArr A A' B B' _ _ ihA ihB =>
    simp only [DkTerm.dev]
    exact .pi (.app (.const .dkTerm) ihA) (.app (.const .dkTerm) (ihB.shift 1 0))
  | @app f f' a a' hf ha ihf iha =>
    cases hf with
    | @lam d d' b b' hd hb =>
      cases ihf with
      | lam _ ihb =>
        simp only [DkTerm.dev]
        exact .beta ihb iha
    | @const cs =>
      cases cs with
      | dkTerm =>
        cases ha with
        | @app g g' B B' hg hB =>
          cases hg with
          | @app h h' A A' hh hA =>
            cases hh with
            | const cs' =>
              cases cs' with
              | dkArr =>
                cases iha with
                | app ihg ihB =>
                  cases ihg with
                  | app _ ihA =>
                    simp only [DkTerm.dev]
                    exact .termArr ihA ihB
              | _ => exact .app ihf iha
            | _ => exact .app ihf iha
          | _ => exact .app ihf iha
        | _ => exact .app ihf iha
      | _ => exact .app ihf iha
    | _ => exact .app ihf iha

/-- Diamond property of parallel reduction `DkParRed`. -/
theorem dkParRed_diamond {M N₁ N₂ : DkTerm} (h₁ : DkParRed M N₁) (h₂ : DkParRed M N₂) :
    ∃ P, DkParRed N₁ P ∧ DkParRed N₂ P :=
  ⟨M.dev, h₁.to_dev, h₂.to_dev⟩

private theorem dkRedStar_strip {M N₁ N₂ : DkTerm}
    (h₁ : DkParRed M N₁) (h₂ : DkRedStar M N₂) :
    ∃ P, DkRedStar N₁ P ∧ DkParRed N₂ P := by
  induction h₂ generalizing N₁ with
  | refl => exact ⟨N₁, .refl, h₁⟩
  | tail _ hstep ih =>
    rcases ih h₁ with ⟨Q, hQ1, hQ2⟩
    rcases dkParRed_diamond hQ2 hstep with ⟨P, hP1, hP2⟩
    exact ⟨P, .tail hQ1 hP1, hP2⟩

/-- Confluence of multi-step parallel reduction `DkRedStar`. -/
theorem dkRedStar_confluent {M N₁ N₂ : DkTerm}
    (h₁ : DkRedStar M N₁) (h₂ : DkRedStar M N₂) :
    ∃ P, DkRedStar N₁ P ∧ DkRedStar N₂ P := by
  induction h₁ generalizing N₂ with
  | refl => exact ⟨N₂, h₂, .refl⟩
  | tail _ hstep ih =>
    rcases ih h₂ with ⟨Q, hQ1, hQ2⟩
    rcases dkRedStar_strip hstep hQ1 with ⟨P, hP1, hP2⟩
    exact ⟨P, hP1, .tail hQ2 hP2⟩

/-- **Church–Rosser Theorem for $\lambda\Pi$-calculus Modulo with the Holide Rewrite Rule**:
convertible terms share a common multi-step parallel reduct. -/
theorem dkConv_church_rosser {M N : DkTerm} (h : DkConv M N) :
    ∃ P, DkRedStar M P ∧ DkRedStar N P := by
  induction h with
  | rel _ _ hr => exact ⟨_, .single hr, .refl⟩
  | refl _ => exact ⟨_, .refl, .refl⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨P, h1, h2⟩
    exact ⟨P, h2, h1⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨P₁, hM1, hY1⟩
    rcases ih2 with ⟨P₂, hY2, hN2⟩
    rcases dkRedStar_confluent hY1 hY2 with ⟨P, hP1, hP2⟩
    exact ⟨P, hM1.trans hP1, hN2.trans hP2⟩

/-- Congruence lemmas lifting `DkRedStar` and `DkConv` across constructors. -/
theorem dkRedStar_pi {A A' B B' : DkTerm} (hA : DkRedStar A A') (hB : DkRedStar B B') :
    DkRedStar (.pi A B) (.pi A' B') := by
  induction hA with
  | refl =>
    induction hB with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (.pi (DkParRed.refl A) hstep)
  | tail _ hstep ih => exact .tail ih (.pi hstep (DkParRed.refl B'))

theorem dkRedStar_pi_inv {A B P : DkTerm} (h : DkRedStar (.pi A B) P) :
    ∃ A' B', P = .pi A' B' ∧ DkRedStar A A' ∧ DkRedStar B B' := by
  generalize hM : DkTerm.pi A B = M at h
  induction h generalizing A B with
  | refl => exact ⟨A, B, hM.symm, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih hM with ⟨A₁, B₁, rfl, hA1, hB1⟩
    cases hstep with
    | pi hA2 hB2 => exact ⟨_, _, rfl, .tail hA1 hA2, .tail hB1 hB2⟩

theorem dkConv_of_redStar {M N : DkTerm} (h : DkRedStar M N) : DkConv M N := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

/-- Injectivity of `Π`-types modulo `DkConv`. -/
theorem dkConv_pi_inj {A₁ B₁ A₂ B₂ : DkTerm} (h : DkConv (.pi A₁ B₁) (.pi A₂ B₂)) :
    DkConv A₁ A₂ ∧ DkConv B₁ B₂ := by
  rcases dkConv_church_rosser h with ⟨P, h1, h2⟩
  rcases dkRedStar_pi_inv h1 with ⟨A₁', B₁', rfl, hA1, hB1⟩
  rcases dkRedStar_pi_inv h2 with ⟨A₂', B₂', heq, hA2, hB2⟩
  injection heq with hAeq hBeq
  subst hAeq; subst hBeq
  exact ⟨.trans _ _ _ (dkConv_of_redStar hA1) (.symm _ _ (dkConv_of_redStar hA2)),
    .trans _ _ _ (dkConv_of_redStar hB1) (.symm _ _ (dkConv_of_redStar hB2))⟩

/-- A Dedukti term is in parallel normal form if every `DkParRed` step leaves it unchanged. -/
@[expose] def DkNormal (M : DkTerm) : Prop := ∀ N, DkParRed M N → N = M

theorem dkRedStar_of_normal {M N : DkTerm} (hM : DkNormal M) (h : DkRedStar M N) : N = M := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact hM _ hstep

/-- Distinct parallel normal forms are not convertible modulo `DkConv`. -/
theorem dkConv_normal_eq {M N : DkTerm} (hM : DkNormal M) (hN : DkNormal N)
    (h : DkConv M N) : M = N := by
  rcases dkConv_church_rosser h with ⟨P, h1, h2⟩
  exact (dkRedStar_of_normal hM h1).symm.trans (dkRedStar_of_normal hN h2)

/-- `term (bvar k)` is in normal form in $\lambda\Pi$-calculus Modulo. -/
theorem dkNormal_term_bvar (k : Nat) : DkNormal (dkTermApp (.bvar k)) := by
  intro N h
  cases h with
  | app hf ha =>
    cases hf
    cases ha
    rfl

/-- `term bool` is in normal form in $\lambda\Pi$-calculus Modulo. -/
theorem dkNormal_term_bool : DkNormal (dkTermApp (.const .dkBool)) := by
  intro N h
  cases h with
  | app hf ha =>
    cases hf
    cases ha
    rfl

/-- `term (bvar k)` is never convertible to `term bool` (`main.tex:1310` counterexample core). -/
theorem not_dkConv_term_bvar_bool (k : Nat) :
    ¬ DkConv (dkTermApp (.bvar k)) (dkTermApp (.const .dkBool)) := by
  intro h
  have heq := dkConv_normal_eq (dkNormal_term_bvar k) dkNormal_term_bool h
  cases heq

/-- `proof (fvar x)` is in normal form in $\lambda\Pi$-calculus Modulo. -/
theorem dkNormal_proof_fvar (x : DkVar) : DkNormal (dkProofApp (.fvar x)) := by
  intro N h
  cases h with
  | app hf ha =>
    cases hf
    cases ha
    rfl

/-- `proof (fvar x)` and `proof (fvar y)` are non-convertible whenever `x ≠ y` (`main.tex:1304`
counterexample core). -/
theorem not_dkConv_proof_fvar {x y : DkVar} (hne : x ≠ y) :
    ¬ DkConv (dkProofApp (.fvar x)) (dkProofApp (.fvar y)) := by
  intro h
  have heq := dkConv_normal_eq (dkNormal_proof_fvar x) (dkNormal_proof_fvar y) h
  injection heq with _ harg
  injection harg with hx
  exact hne hx

/-- A sort predicate identifying `Type` or `Kind` as valid type-level sorts. -/
@[expose] def DkIsSort (s : DkTerm) : Prop := s = .sortType ∨ s = .sortKind

/-- Context of bound variable types (index `0` is the head of the list). -/
abbrev DkCtx : Type := List DkTerm

/-- Free-variable type environment assigning closed Dedukti types to free variables. -/
abbrev DkFVarEnv : Type := DkVar → Option DkTerm

/-- Dedukti constant type lookup table parameterized by whether Holide 2 constants (`Sym`, `Trans`,
`ProveHyp`) are included (`extV6 = true`) or restricted to base Holide 1 (`extV6 = false`). -/
abbrev DkSig : Type := DkConst → Option DkTerm

/-- Typing judgment of $\lambda\Pi$-calculus Modulo (`DkHasType Σ fenv Γ M A`). -/
inductive DkHasType (dkSig : DkSig) (fenv : DkFVarEnv) : DkCtx → DkTerm → DkTerm → Prop where
  /-- Axiom `Type : Kind`. -/
  | sort {Γ : DkCtx} : DkHasType dkSig fenv Γ .sortType .sortKind
  /-- Bound de Bruijn variable lookup (shifted by `k + 1`). -/
  | bvar {Γ : DkCtx} {k : Nat} {A : DkTerm} :
      Γ[k]? = some A → DkHasType dkSig fenv Γ (.bvar k) (A.shift (k + 1) 0)
  /-- Free variable lookup (requiring closed type `A`). -/
  | fvar {Γ : DkCtx} {x : DkVar} {A : DkTerm} :
      fenv x = some A → A.closedAt 0 = true → DkHasType dkSig fenv Γ (.fvar x) A
  /-- Constant lookup (requiring closed signature type `A`). -/
  | const {Γ : DkCtx} {c : DkConst} {A : DkTerm} :
      dkSig c = some A → A.closedAt 0 = true → DkHasType dkSig fenv Γ (.const c) A
  /-- Dependent product formation `Π _ : A. B : s`. -/
  | pi {Γ : DkCtx} {A B s : DkTerm} :
      DkHasType dkSig fenv Γ A .sortType →
      DkHasType dkSig fenv (A :: Γ) B s →
      DkIsSort s →
      DkHasType dkSig fenv Γ (.pi A B) s
  /-- Lambda abstraction `λ _ : A. M : Π _ : A. B`. -/
  | lam {Γ : DkCtx} {A M B : DkTerm} :
      DkHasType dkSig fenv Γ A .sortType →
      DkHasType dkSig fenv (A :: Γ) M B →
      DkHasType dkSig fenv Γ (.lam A M) (.pi A B)
  /-- Function application `M N : B[0 := N]`. -/
  | app {Γ : DkCtx} {M N A B : DkTerm} :
      DkHasType dkSig fenv Γ M (.pi A B) →
      DkHasType dkSig fenv Γ N A →
      DkHasType dkSig fenv Γ (.app M N) (B.substBVar 0 N)
  /-- Conversion rule modulo `DkConv` (`≡_{βΣ}`). -/
  | conv {Γ : DkCtx} {M A B s : DkTerm} :
      DkHasType dkSig fenv Γ M A →
      DkHasType dkSig fenv Γ B s →
      DkIsSort s →
      DkConv A B →
      DkHasType dkSig fenv Γ M B

/-- Inversion lemma for `DkHasType` on `bvar k`: the inferred type is convertible to the shifted
context entry. -/
theorem DkHasType.bvar_inv {dkSig : DkSig} {fenv : DkFVarEnv} {Γ : DkCtx} {k : Nat} {T : DkTerm}
    (h : DkHasType dkSig fenv Γ (.bvar k) T) :
    ∃ A, Γ[k]? = some A ∧ DkConv (A.shift (k + 1) 0) T := by
  generalize hM : DkTerm.bvar k = M at h
  induction h with
  | sort => cases hM
  | bvar hget =>
    injection hM with hk
    subst hk
    exact ⟨_, hget, .refl _⟩
  | fvar _ _ => cases hM
  | const _ _ => cases hM
  | pi _ _ _ => cases hM
  | lam _ _ => cases hM
  | app _ _ => cases hM
  | conv _ _ _ hconv ih =>
    rcases ih hM with ⟨A, hget, hc⟩
    exact ⟨A, hget, .trans _ _ _ hc hconv⟩

/-- Inversion lemma for `DkHasType` on `const c`. -/
theorem DkHasType.const_inv {dkSig : DkSig} {fenv : DkFVarEnv} {Γ : DkCtx} {c : DkConst}
    {T : DkTerm} (h : DkHasType dkSig fenv Γ (.const c) T) :
    ∃ A, dkSig c = some A ∧ DkConv A T := by
  generalize hM : DkTerm.const c = M at h
  induction h with
  | sort => cases hM
  | bvar _ => cases hM
  | fvar _ _ => cases hM
  | const hget _ =>
    injection hM with hc
    subst hc
    exact ⟨_, hget, .refl _⟩
  | pi _ _ _ => cases hM
  | lam _ _ => cases hM
  | app _ _ => cases hM
  | conv _ _ _ hconv ih =>
    rcases ih hM with ⟨A, hget, hc⟩
    exact ⟨A, hget, .trans _ _ _ hc hconv⟩

/-- Inversion lemma for `DkHasType` on `pi A B`. -/
theorem DkHasType.pi_inv {dkSig : DkSig} {fenv : DkFVarEnv} {Γ : DkCtx} {A B T : DkTerm}
    (h : DkHasType dkSig fenv Γ (.pi A B) T) :
    DkHasType dkSig fenv Γ A .sortType ∧ ∃ s, DkIsSort s ∧ DkHasType dkSig fenv (A :: Γ) B s := by
  generalize hM : DkTerm.pi A B = M at h
  induction h with
  | sort => cases hM
  | bvar _ => cases hM
  | fvar _ _ => cases hM
  | const _ _ => cases hM
  | pi hA hB hs =>
    injection hM with h1 h2
    subst h1; subst h2
    exact ⟨hA, _, hs, hB⟩
  | lam _ _ => cases hM
  | app _ _ => cases hM
  | conv _ _ _ _ ih => exact ih hM

/-- Inversion lemma for `DkHasType` on `lam A M`. -/
theorem DkHasType.lam_inv {dkSig : DkSig} {fenv : DkFVarEnv} {Γ : DkCtx} {A M T : DkTerm}
    (h : DkHasType dkSig fenv Γ (.lam A M) T) :
    ∃ B, DkHasType dkSig fenv Γ A .sortType ∧ DkHasType dkSig fenv (A :: Γ) M B ∧
      DkConv (.pi A B) T := by
  generalize hE : DkTerm.lam A M = E at h
  induction h with
  | sort => cases hE
  | bvar _ => cases hE
  | fvar _ _ => cases hE
  | const _ _ => cases hE
  | pi _ _ _ => cases hE
  | lam hA hM =>
    injection hE with h1 h2
    subst h1; subst h2
    exact ⟨_, hA, hM, .refl _⟩
  | app _ _ => cases hE
  | conv _ _ _ hconv ih =>
    rcases ih hE with ⟨B, hA, hM, hc⟩
    exact ⟨B, hA, hM, .trans _ _ _ hc hconv⟩

/-- Inversion lemma for `DkHasType` on `app M N`. -/
theorem DkHasType.app_inv {dkSig : DkSig} {fenv : DkFVarEnv} {Γ : DkCtx} {M N T : DkTerm}
    (h : DkHasType dkSig fenv Γ (.app M N) T) :
    ∃ A B, DkHasType dkSig fenv Γ M (.pi A B) ∧ DkHasType dkSig fenv Γ N A ∧
      DkConv (B.substBVar 0 N) T := by
  generalize hE : DkTerm.app M N = E at h
  induction h with
  | sort => cases hE
  | bvar _ => cases hE
  | fvar _ _ => cases hE
  | const _ _ => cases hE
  | pi _ _ _ => cases hE
  | lam _ _ => cases hE
  | app hM hN =>
    injection hE with h1 h2
    subst h1; subst h2
    exact ⟨_, _, hM, hN, .refl _⟩
  | conv _ _ _ hconv ih =>
    rcases ih hE with ⟨A, B, hM, hN, hc⟩
    exact ⟨A, B, hM, hN, .trans _ _ _ hc hconv⟩

/-- Conversion congruence under `substBVar`. -/
theorem dkConv_substBVar {M₁ M₂ N₁ N₂ : DkTerm} (hM : DkConv M₁ M₂) (hN : DkConv N₁ N₂)
    (k : Nat) : DkConv (M₁.substBVar k N₁) (M₂.substBVar k N₂) := by
  have h1 : DkConv (M₁.substBVar k N₁) (M₂.substBVar k N₁) := by
    clear hN
    induction hM with
    | rel _ _ hr => exact .rel _ _ (hr.substBVar (DkParRed.refl N₁) k)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have h2 : DkConv (M₂.substBVar k N₁) (M₂.substBVar k N₂) := by
    clear h1 hM
    induction hN with
    | rel _ _ hr => exact .rel _ _ ((DkParRed.refl M₂).substBVar hr k)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact .trans _ _ _ h1 h2

/-! ### Free-variable occurrence, `closeVar` typing preservation, and injectivity -/

/-- Decidable check for whether free variable `x` occurs in a Dedukti term. -/
@[expose] def DkTerm.hasFVar (x : DkVar) : DkTerm → Bool
  | .sortType => false
  | .sortKind => false
  | .bvar _ => false
  | .fvar y => y == x
  | .const _ => false
  | .app f a => f.hasFVar x || a.hasFVar x
  | .lam dom body => dom.hasFVar x || body.hasFVar x
  | .pi dom cod => dom.hasFVar x || cod.hasFVar x

/-- Closing a free variable that does not occur in `M` leaves `M` unchanged. -/
theorem DkTerm.closeVar_eq_self_of_hasFVar_false {x : DkVar} {M : DkTerm}
    (h : M.hasFVar x = false) (k : Nat) : M.closeVar k x = M := by
  induction M generalizing k with
  | sortType => rfl
  | sortKind => rfl
  | bvar _ => rfl
  | fvar y =>
    simp only [DkTerm.hasFVar] at h
    simp [DkTerm.closeVar, h]
  | const _ => rfl
  | app f a ihf iha =>
    simp only [DkTerm.hasFVar, Bool.or_eq_false_iff] at h
    simp [DkTerm.closeVar, ihf h.1, iha h.2]
  | lam d b ihd ihb =>
    simp only [DkTerm.hasFVar, Bool.or_eq_false_iff] at h
    simp [DkTerm.closeVar, ihd h.1, ihb h.2]
  | pi d c ihd ihc =>
    simp only [DkTerm.hasFVar, Bool.or_eq_false_iff] at h
    simp [DkTerm.closeVar, ihd h.1, ihc h.2]

/-- Commutation of `shift` and `closeVar` when `c ≤ k`. -/
theorem DkTerm.shift_closeVar (M : DkTerm) (d c k : Nat) (hck : c ≤ k) (x : DkVar) :
    (M.closeVar k x).shift d c = (M.shift d c).closeVar (k + d) x := by
  induction M generalizing c k with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    by_cases hj : j < c <;> simp [DkTerm.closeVar, DkTerm.shift, hj]
  | fvar y =>
    by_cases hyx : y = x
    · subst hyx
      have hkc : ¬ (k < c) := by omega
      simp [DkTerm.closeVar, DkTerm.shift, hkc]
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      simp [DkTerm.closeVar, DkTerm.shift, hbeq]
  | const _ => rfl
  | app f a ihf iha => simp [DkTerm.closeVar, DkTerm.shift, ihf _ _ hck, iha _ _ hck]
  | lam dom body ihd ihb =>
    simp only [DkTerm.closeVar, DkTerm.shift]
    have h1 := ihb (c + 1) (k + 1) (Nat.add_le_add_right hck 1)
    have hadd : k + 1 + d = k + d + 1 := by omega
    rw [hadd] at h1
    rw [ihd _ _ hck, h1]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.closeVar, DkTerm.shift]
    have h1 := ihc (c + 1) (k + 1) (Nat.add_le_add_right hck 1)
    have hadd : k + 1 + d = k + d + 1 := by omega
    rw [hadd] at h1
    rw [ihd _ _ hck, h1]

/-- Commutation of `substBVar` and `closeVar` when `k ≤ m`. -/
theorem DkTerm.substBVar_closeVar (M N : DkTerm) (k m : Nat) (hkm : k ≤ m) (x : DkVar) :
    (M.substBVar k N).closeVar m x = (M.closeVar (m + 1) x).substBVar k (N.closeVar m x) := by
  induction M generalizing N k m with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.closeVar, DkTerm.substBVar]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hbeq : (j == k) = false := beq_false_of_ne hjk
      by_cases hkj : k < j
      · simp [hbeq, hkj, DkTerm.closeVar]
      · simp [hbeq, hkj, DkTerm.closeVar]
  | fvar y =>
    by_cases hyx : y = x
    · subst hyx
      have hbeq : (m + 1 == k) = false := beq_false_of_ne (by omega)
      have hkm' : k < m + 1 := by omega
      simp [DkTerm.closeVar, DkTerm.substBVar, hbeq, hkm']
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      simp [DkTerm.closeVar, DkTerm.substBVar, hbeq]
  | const _ => rfl
  | app f a ihf iha =>
    simp [DkTerm.closeVar, DkTerm.substBVar, ihf N k m hkm, iha N k m hkm]
  | lam dom body ihd ihb =>
    simp only [DkTerm.closeVar, DkTerm.substBVar]
    rw [ihd N k m hkm]
    have hsh := DkTerm.shift_closeVar N 1 0 m (Nat.zero_le m) x
    rw [ihb (N.shift 1 0) (k + 1) (m + 1) (Nat.add_le_add_right hkm 1), ← hsh]
  | pi dom cod ihd ihc =>
    simp only [DkTerm.closeVar, DkTerm.substBVar]
    rw [ihd N k m hkm]
    have hsh := DkTerm.shift_closeVar N 1 0 m (Nat.zero_le m) x
    rw [ihc (N.shift 1 0) (k + 1) (m + 1) (Nat.add_le_add_right hkm 1), ← hsh]

/-- Parallel reduction is preserved by `closeVar`. -/
theorem dkParRed_closeVar {M N : DkTerm} (h : DkParRed M N) (k : Nat) (x : DkVar) :
    DkParRed (M.closeVar k x) (N.closeVar k x) := by
  induction h generalizing k with
  | sortType => exact .sortType
  | sortKind => exact .sortKind
  | bvar _ => exact .bvar _
  | fvar _ => exact DkParRed.refl _
  | const _ => exact .const _
  | app _ _ ihf iha => exact .app (ihf k) (iha k)
  | lam _ _ ihd ihb => exact .lam (ihd k) (ihb (k + 1))
  | pi _ _ ihd ihc => exact .pi (ihd k) (ihc (k + 1))
  | @beta _ _ M' _ N' _ _ ihm ihn =>
    rw [DkTerm.substBVar_closeVar M' N' 0 k (Nat.zero_le k) x]
    exact .beta (ihm (k + 1)) (ihn k)
  | @termArr _ _ _ B' _ _ iha ihb =>
    have hsh := DkTerm.shift_closeVar B' 1 0 k (Nat.zero_le k) x
    simp only [DkTerm.closeVar]
    rw [← hsh]
    exact .termArr (iha k) (ihb k)

/-- Conversion `DkConv` is preserved by `closeVar`. -/
theorem dkConv_closeVar {M N : DkTerm} (h : DkConv M N) (k : Nat) (x : DkVar) :
    DkConv (M.closeVar k x) (N.closeVar k x) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (dkParRed_closeVar hr k x)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Closing free variable `x` across every entry of a bound-variable context `Γ`. -/
@[expose] def closeCtx (x : DkVar) : DkCtx → DkCtx
  | [] => []
  | C :: Γ => C.closeVar Γ.length x :: closeCtx x Γ

private theorem closeCtx_length (x : DkVar) (Γ : DkCtx) : (closeCtx x Γ).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp [closeCtx, ih]

private theorem closeCtx_getElem? (x : DkVar) (Γ : DkCtx) (k : Nat) (C : DkTerm)
    (h : Γ[k]? = some C) :
    (closeCtx x Γ)[k]? = some (C.closeVar (Γ.length - 1 - k) x) := by
  induction Γ generalizing k with
  | nil => simp at h
  | cons D Δ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [closeCtx]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [closeCtx, List.getElem?_cons_succ, List.length_cons]
      have hlen : Δ.length + 1 - 1 - (k' + 1) = Δ.length - 1 - k' := by omega
      rw [hlen]
      exact ih k' h

/-- Free-variable abstraction (closing) preserves `DkHasType` when `x` does not occur in constant
or environment types. -/
theorem dkHasType_closeVar {dkSig : DkSig} {fenv₁ fenv₂ : DkFVarEnv}
    {x : DkVar} {A₀ : DkTerm} (hAcl : A₀.closedAt 0 = true)
    (hagree : ∀ y B, y ≠ x → fenv₁ y = some B → fenv₂ y = some B)
    (hNoEnv : ∀ y B, fenv₁ y = some B → B.hasFVar x = false)
    (hNoSig : ∀ c B, dkSig c = some B → B.hasFVar x = false)
    (hx : fenv₁ x = some A₀) :
    ∀ {Γ : DkCtx} {M T : DkTerm},
      DkHasType dkSig fenv₁ Γ M T →
      DkHasType dkSig fenv₂ (closeCtx x Γ ++ [A₀])
        (M.closeVar Γ.length x) (T.closeVar Γ.length x) := by
  intro Γ M T hM
  induction hM with
  | sort => exact .sort
  | @bvar Γ k C hget =>
    have hklt : k < Γ.length := by
      by_contra hge
      have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hget] at this
      cases this
    have hget' : (closeCtx x Γ ++ [A₀])[k]? = some (C.closeVar (Γ.length - 1 - k) x) := by
      rw [List.getElem?_append_left (by rw [closeCtx_length]; exact hklt)]
      exact closeCtx_getElem? x Γ k C hget
    have hsh := DkTerm.shift_closeVar C (k + 1) 0 (Γ.length - 1 - k) (Nat.zero_le _) x
    have hadd : Γ.length - 1 - k + (k + 1) = Γ.length := by omega
    rw [hadd] at hsh
    rw [DkTerm.closeVar, ← hsh]
    exact .bvar hget'
  | @fvar Γ y B hf hcl =>
    have hBclosed : B.closeVar Γ.length x = B :=
      DkTerm.closeVar_eq_self_of_hasFVar_false (hNoEnv y B hf) Γ.length
    rw [hBclosed]
    by_cases hyx : y = x
    · rw [hyx] at hf ⊢
      rw [hx] at hf
      injection hf with hBA
      subst hBA
      simp only [DkTerm.closeVar, beq_self_eq_true, ↓reduceIte]
      have hget' : (closeCtx x Γ ++ [A₀])[Γ.length]? = some A₀ := by
        have hlen := closeCtx_length x Γ
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      have hsh : A₀.shift (Γ.length + 1) 0 = A₀ :=
        DkTerm.shift_eq_of_closedAt hAcl (Nat.zero_le 0)
      have hb : DkHasType dkSig fenv₂ (closeCtx x Γ ++ [A₀]) (.bvar Γ.length)
          (A₀.shift (Γ.length + 1) 0) := .bvar hget'
      rwa [hsh] at hb
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      simp only [DkTerm.closeVar, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact .fvar (hagree y B hyx hf) hcl
  | @const Γ c B hc hcl =>
    have hBclosed : B.closeVar Γ.length x = B :=
      DkTerm.closeVar_eq_self_of_hasFVar_false (hNoSig c B hc) Γ.length
    rw [DkTerm.closeVar, hBclosed]
    exact .const hc hcl
  | @pi Γ A B s _ _ hs iha ihb =>
    have hscl : s.closeVar Γ.length x = s := by
      rcases hs with rfl | rfl <;> rfl
    have hscl1 : s.closeVar (Γ.length + 1) x = s := by
      rcases hs with rfl | rfl <;> rfl
    rw [hscl]
    simp only [List.length_cons] at ihb
    rw [hscl1] at ihb
    exact .pi iha ihb hs
  | @lam Γ A M B _ _ iha ihm =>
    exact .lam iha ihm
  | @app Γ M N A B _ _ ihm ihn =>
    rw [DkTerm.substBVar_closeVar B N 0 Γ.length (Nat.zero_le _) x]
    exact .app ihm ihn
  | @conv Γ M A B s _ _ hs hconv ihm ihb =>
    have hscl : s.closeVar Γ.length x = s := by
      rcases hs with rfl | rfl <;> rfl
    rw [hscl] at ihb
    exact .conv ihm ihb hs (dkConv_closeVar hconv Γ.length x)

/-- Monotonicity (weakening) of `DkHasType` with respect to the free-variable environment. -/
theorem dkHasType_weaken_fenv {dkSig : DkSig} {fenv₁ fenv₂ : DkFVarEnv}
    {Γ : DkCtx} {M T : DkTerm} (h : DkHasType dkSig fenv₁ Γ M T)
    (hsub : ∀ x A, fenv₁ x = some A → fenv₂ x = some A) :
    DkHasType dkSig fenv₂ Γ M T := by
  induction h with
  | sort => exact .sort
  | bvar hg => exact .bvar hg
  | fvar hf hcl => exact .fvar (hsub _ _ hf) hcl
  | const hc hcl => exact .const hc hcl
  | pi _ _ hs iha ihb => exact .pi iha ihb hs
  | lam _ _ iha ihm => exact .lam iha ihm
  | app _ _ ihm ihn => exact .app ihm ihn
  | conv _ _ hs hc ihm ihb => exact .conv ihm ihb hs hc

/-- `closeVar k x` sends terms closed at depth `k` to terms closed at depth `k + 1`. -/
theorem DkTerm.closedAt_closeVar {M : DkTerm} {k : Nat} (h : M.closedAt k = true) (x : DkVar) :
    (M.closeVar k x).closedAt (k + 1) = true := by
  induction M generalizing k with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.closeVar, DkTerm.closedAt, decide_eq_true_eq] at h ⊢
    omega
  | fvar y =>
    by_cases hyx : y = x
    · subst hyx; simp [DkTerm.closeVar, DkTerm.closedAt]
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      simp [DkTerm.closeVar, DkTerm.closedAt, hbeq]
  | const _ => rfl
  | app f a ihf iha =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [DkTerm.closeVar, DkTerm.closedAt, ihf h.1, iha h.2]
  | lam d b ihd ihb =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [DkTerm.closeVar, DkTerm.closedAt, ihd h.1, ihb h.2]
  | pi d c ihd ihc =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [DkTerm.closeVar, DkTerm.closedAt, ihd h.1, ihc h.2]

/-- Injectivity of `closeVar k x` on terms closed at depth `k`. -/
theorem DkTerm.closeVar_injective_of_closedAt {M N : DkTerm} {k : Nat} {x : DkVar}
    (hM : M.closedAt k = true) (hN : N.closedAt k = true)
    (heq : M.closeVar k x = N.closeVar k x) : M = N := by
  induction M generalizing N k with
  | sortType =>
    cases N with
    | sortType => rfl
    | fvar _ => simp only [DkTerm.closeVar] at heq; split at heq <;> cases heq
    | _ => simp [DkTerm.closeVar] at heq
  | sortKind =>
    cases N with
    | sortKind => rfl
    | fvar _ => simp only [DkTerm.closeVar] at heq; split at heq <;> cases heq
    | _ => simp [DkTerm.closeVar] at heq
  | bvar j =>
    simp only [DkTerm.closedAt, decide_eq_true_eq] at hM
    cases N with
    | bvar j' =>
      simp only [DkTerm.closeVar, DkTerm.bvar.injEq] at heq
      rw [heq]
    | fvar y =>
      simp only [DkTerm.closeVar] at heq
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, ↓reduceIte, DkTerm.bvar.injEq] at heq
        omega
      · have hbeq : (y == x) = false := beq_false_of_ne hyx
        simp [hbeq] at heq
    | _ => simp [DkTerm.closeVar] at heq
  | fvar y =>
    by_cases hyx : y = x
    · rw [hyx] at heq ⊢
      simp only [DkTerm.closeVar, beq_self_eq_true, ↓reduceIte] at heq
      cases N with
      | bvar j =>
        simp only [DkTerm.closedAt, decide_eq_true_eq] at hN
        simp only [DkTerm.closeVar, DkTerm.bvar.injEq] at heq
        omega
      | fvar z =>
        simp only [DkTerm.closeVar] at heq
        by_cases hzx : z = x
        · rw [hzx]
        · have hbeq : (z == x) = false := beq_false_of_ne hzx
          simp [hbeq] at heq
      | _ => simp [DkTerm.closeVar] at heq
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      simp only [DkTerm.closeVar, hbeq, Bool.false_eq_true, ↓reduceIte] at heq
      cases N with
      | fvar z =>
        by_cases hzx : z = x
        · subst hzx; simp [DkTerm.closeVar] at heq
        · have hbeq' : (z == x) = false := beq_false_of_ne hzx
          simp only [DkTerm.closeVar, hbeq', Bool.false_eq_true, ↓reduceIte,
            DkTerm.fvar.injEq] at heq
          rw [heq]
      | _ => simp [DkTerm.closeVar] at heq
  | const c =>
    cases N with
    | const c' =>
      simp only [DkTerm.closeVar, DkTerm.const.injEq] at heq
      rw [heq]
    | fvar _ => simp only [DkTerm.closeVar] at heq; split at heq <;> cases heq
    | _ => simp [DkTerm.closeVar] at heq
  | app f a ihf iha =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at hM
    cases N with
    | app f' a' =>
      simp only [DkTerm.closedAt, Bool.and_eq_true] at hN
      simp only [DkTerm.closeVar, DkTerm.app.injEq] at heq
      rw [ihf hM.1 hN.1 heq.1, iha hM.2 hN.2 heq.2]
    | fvar _ => simp only [DkTerm.closeVar] at heq; split at heq <;> cases heq
    | _ => simp [DkTerm.closeVar] at heq
  | lam d b ihd ihb =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at hM
    cases N with
    | lam d' b' =>
      simp only [DkTerm.closedAt, Bool.and_eq_true] at hN
      simp only [DkTerm.closeVar, DkTerm.lam.injEq] at heq
      rw [ihd hM.1 hN.1 heq.1, ihb hM.2 hN.2 heq.2]
    | fvar _ => simp only [DkTerm.closeVar] at heq; split at heq <;> cases heq
    | _ => simp [DkTerm.closeVar] at heq
  | pi d c ihd ihc =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at hM
    cases N with
    | pi d' c' =>
      simp only [DkTerm.closedAt, Bool.and_eq_true] at hN
      simp only [DkTerm.closeVar, DkTerm.pi.injEq] at heq
      rw [ihd hM.1 hN.1 heq.1, ihc hM.2 hN.2 heq.2]
    | fvar _ => simp only [DkTerm.closeVar] at heq; split at heq <;> cases heq
    | _ => simp [DkTerm.closeVar] at heq

/-! ### Semantic projection and structural API lemmas -/

/-- `dkApps` with an empty argument list returns the head term. -/
@[simp] theorem dkApps_nil (f : DkTerm) : dkApps f [] = f := rfl

/-- `dkApps` on a nonempty argument list applies the first argument to the head. -/
@[simp] theorem dkApps_cons (f a : DkTerm) (as : List DkTerm) :
    dkApps f (a :: as) = dkApps (.app f a) as := rfl

/-- `dkApps` applied to `l ++ [a]` equals `.app (dkApps f l) a`. -/
theorem dkApps_append (f : DkTerm) (l : List DkTerm) (a : DkTerm) :
    dkApps f (l ++ [a]) = .app (dkApps f l) a := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp [dkApps_cons, ih]

/-- A nonempty `dkApps` application is never a free variable. -/
theorem dkApps_ne_fvar {f : DkTerm} {l : List DkTerm} {v : DkVar} (hl : l ≠ []) :
    dkApps f l ≠ .fvar v := by
  cases l using List.reverseRecOn with
  | nil => exact (hl rfl).elim
  | append_singleton bs b =>
    rw [dkApps_append]
    intro hc; cases hc

/-- Injectivity of `dkApps` applied to a head constant. -/
theorem dkApps_const_inj {c₁ c₂ : DkConst} {l₁ l₂ : List DkTerm}
    (h : dkApps (.const c₁) l₁ = dkApps (.const c₂) l₂) : c₁ = c₂ ∧ l₁ = l₂ := by
  have aux : ∀ (l₁ l₂ : List DkTerm) (f₁ f₂ : DkTerm),
      dkApps f₁ l₁ = dkApps f₂ l₂ →
      (∀ g a, f₁ ≠ .app g a) → (∀ g a, f₂ ≠ .app g a) → f₁ = f₂ ∧ l₁ = l₂ := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil =>
      intro l₂ f₁ f₂ heq hf1 hf2
      cases l₂ using List.reverseRecOn with
      | nil => exact ⟨heq, rfl⟩
      | append_singleton bs b =>
        rw [dkApps_append] at heq
        exact (hf1 _ _ heq).elim
    | append_singleton as a ih =>
      intro l₂ f₁ f₂ heq hf1 hf2
      cases l₂ using List.reverseRecOn with
      | nil =>
        rw [dkApps_append] at heq
        exact (hf2 _ _ heq.symm).elim
      | append_singleton bs b =>
        rw [dkApps_append, dkApps_append] at heq
        injection heq with hpre hlast
        rcases ih bs f₁ f₂ hpre hf1 hf2 with ⟨hf, hls⟩
        exact ⟨hf, by rw [hls, hlast]⟩
  rcases aux l₁ l₂ (.const c₁) (.const c₂) h (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) with ⟨hc, hls⟩
  injection hc with hc'
  exact ⟨hc', hls⟩

@[simp] theorem DkTerm.shift_sortType (d c : Nat) : DkTerm.sortType.shift d c = .sortType := rfl
@[simp] theorem DkTerm.shift_sortKind (d c : Nat) : DkTerm.sortKind.shift d c = .sortKind := rfl
@[simp] theorem DkTerm.shift_fvar (d c : Nat) (x : DkVar) :
    (DkTerm.fvar x).shift d c = .fvar x := rfl
@[simp] theorem DkTerm.shift_const (d c : Nat) (cs : DkConst) :
    (DkTerm.const cs).shift d c = .const cs := rfl
@[simp] theorem DkTerm.shift_app (d c : Nat) (f a : DkTerm) :
    (DkTerm.app f a).shift d c = .app (f.shift d c) (a.shift d c) := rfl
@[simp] theorem DkTerm.shift_lam (d c : Nat) (dom body : DkTerm) :
    (DkTerm.lam dom body).shift d c = .lam (dom.shift d c) (body.shift d (c + 1)) := rfl
@[simp] theorem DkTerm.shift_pi (d c : Nat) (dom cod : DkTerm) :
    (DkTerm.pi dom cod).shift d c = .pi (dom.shift d c) (cod.shift d (c + 1)) := rfl
@[simp] theorem DkTerm.shift_bvar (d c k : Nat) :
    (DkTerm.bvar k).shift d c = if k < c then .bvar k else .bvar (k + d) := rfl

@[simp] theorem DkTerm.substBVar_sortType (k : Nat) (u : DkTerm) :
    DkTerm.sortType.substBVar k u = .sortType := rfl
@[simp] theorem DkTerm.substBVar_sortKind (k : Nat) (u : DkTerm) :
    DkTerm.sortKind.substBVar k u = .sortKind := rfl
@[simp] theorem DkTerm.substBVar_bvar (j k : Nat) (u : DkTerm) :
    (DkTerm.bvar j).substBVar k u =
      if j = k then u else if k < j then .bvar (j - 1) else .bvar j := by
  simp [DkTerm.substBVar]
@[simp] theorem DkTerm.substBVar_fvar (k : Nat) (u : DkTerm) (x : DkVar) :
    (DkTerm.fvar x).substBVar k u = .fvar x := rfl
@[simp] theorem DkTerm.substBVar_const (k : Nat) (u : DkTerm) (cs : DkConst) :
    (DkTerm.const cs).substBVar k u = .const cs := rfl
@[simp] theorem DkTerm.substBVar_app (k : Nat) (u f a : DkTerm) :
    (DkTerm.app f a).substBVar k u = .app (f.substBVar k u) (a.substBVar k u) := rfl
@[simp] theorem DkTerm.substBVar_lam (k : Nat) (u dom body : DkTerm) :
    (DkTerm.lam dom body).substBVar k u =
      .lam (dom.substBVar k u) (body.substBVar (k + 1) (u.shift 1 0)) := rfl
@[simp] theorem DkTerm.substBVar_pi (k : Nat) (u dom cod : DkTerm) :
    (DkTerm.pi dom cod).substBVar k u =
      .pi (dom.substBVar k u) (cod.substBVar (k + 1) (u.shift 1 0)) := rfl

/-- Shifting a term and substituting at `k + 1` commutes with `shift 1 0`. -/
theorem DkTerm.substBVar_shift_succ (k : Nat) (u M : DkTerm) :
    (M.shift 1 0).substBVar (k + 1) (u.shift 1 0) = (M.substBVar k u).shift 1 0 :=
  (DkTerm.shift_substBVar_le 1 0 k (Nat.zero_le k) u M).symm

/-- Substituting at index `k` into a term closed at depth `k` is the identity. -/
theorem DkTerm.substBVar_eq_of_closedAt {k : Nat} {u M : DkTerm} (h : M.closedAt k = true) :
    M.substBVar k u = M := by
  induction M generalizing k u with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.closedAt, decide_eq_true_eq] at h
    have hne : j ≠ k := by omega
    have hkj : ¬ (k < j) := by omega
    simp [hne, hkj]
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [ihf h.1, iha h.2]
  | lam d b ihd ihb =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [ihd h.1, ihb h.2]
  | pi d c ihd ihc =>
    simp only [DkTerm.closedAt, Bool.and_eq_true] at h
    simp [ihd h.1, ihc h.2]

@[simp] theorem DkTerm.closedAt_sortType (k : Nat) : DkTerm.sortType.closedAt k = true := rfl
@[simp] theorem DkTerm.closedAt_sortKind (k : Nat) : DkTerm.sortKind.closedAt k = true := rfl
@[simp] theorem DkTerm.closedAt_bvar (k j : Nat) :
    (DkTerm.bvar j).closedAt k = decide (j < k) := rfl
@[simp] theorem DkTerm.closedAt_fvar (k : Nat) (x : DkVar) :
    (DkTerm.fvar x).closedAt k = true := rfl
@[simp] theorem DkTerm.closedAt_const (k : Nat) (c : DkConst) :
    (DkTerm.const c).closedAt k = true := rfl
@[simp] theorem DkTerm.closedAt_app (k : Nat) (f a : DkTerm) :
    (DkTerm.app f a).closedAt k = (f.closedAt k && a.closedAt k) := rfl
@[simp] theorem DkTerm.closedAt_lam (k : Nat) (d b : DkTerm) :
    (DkTerm.lam d b).closedAt k = (d.closedAt k && b.closedAt (k + 1)) := rfl
@[simp] theorem DkTerm.closedAt_pi (k : Nat) (d c : DkTerm) :
    (DkTerm.pi d c).closedAt k = (d.closedAt k && c.closedAt (k + 1)) := rfl

/-- Monotonicity of `DkTerm.closedAt` in the depth bound `k`. -/
theorem DkTerm.closedAt_mono {m n : Nat} {T : DkTerm} (hmn : m ≤ n) (h : T.closedAt m = true) :
    T.closedAt n = true := by
  induction T generalizing m n with
  | sortType => rfl
  | sortKind => rfl
  | bvar j =>
    simp only [DkTerm.closedAt_bvar, decide_eq_true_eq] at h ⊢
    omega
  | fvar _ => rfl
  | const _ => rfl
  | app f a ihf iha =>
    simp only [DkTerm.closedAt_app, Bool.and_eq_true] at h ⊢
    exact ⟨ihf hmn h.1, iha hmn h.2⟩
  | lam d b ihd ihb =>
    simp only [DkTerm.closedAt_lam, Bool.and_eq_true] at h ⊢
    exact ⟨ihd hmn h.1, ihb (Nat.add_le_add_right hmn 1) h.2⟩
  | pi d c ihd ihc =>
    simp only [DkTerm.closedAt_pi, Bool.and_eq_true] at h ⊢
    exact ⟨ihd hmn h.1, ihc (Nat.add_le_add_right hmn 1) h.2⟩

/-- `dkApps` preserves `closedAt 0 = true`. -/
theorem dkApps_closedAt {f : DkTerm} {ls : List DkTerm} (hf : f.closedAt 0 = true)
    (hls : ∀ x ∈ ls, x.closedAt 0 = true) : (dkApps f ls).closedAt 0 = true := by
  induction ls generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (by simp [hf, hls a (by simp)]) (fun x hx => hls x (by simp [hx]))

@[simp] theorem DkTerm.hasFVar_sortType (x : DkVar) : DkTerm.sortType.hasFVar x = false := rfl
@[simp] theorem DkTerm.hasFVar_sortKind (x : DkVar) : DkTerm.sortKind.hasFVar x = false := rfl
@[simp] theorem DkTerm.hasFVar_bvar (x : DkVar) (j : Nat) :
    (DkTerm.bvar j).hasFVar x = false := rfl
@[simp] theorem DkTerm.hasFVar_fvar (x y : DkVar) :
    (DkTerm.fvar y).hasFVar x = (y == x) := rfl
@[simp] theorem DkTerm.hasFVar_const (x : DkVar) (c : DkConst) :
    (DkTerm.const c).hasFVar x = false := rfl
@[simp] theorem DkTerm.hasFVar_app (x : DkVar) (f a : DkTerm) :
    (DkTerm.app f a).hasFVar x = (f.hasFVar x || a.hasFVar x) := rfl
@[simp] theorem DkTerm.hasFVar_lam (x : DkVar) (d b : DkTerm) :
    (DkTerm.lam d b).hasFVar x = (d.hasFVar x || b.hasFVar x) := rfl
@[simp] theorem DkTerm.hasFVar_pi (x : DkVar) (d c : DkTerm) :
    (DkTerm.pi d c).hasFVar x = (d.hasFVar x || c.hasFVar x) := rfl

/-- `dkApps` preserves `hasFVar x = false`. -/
theorem dkApps_hasFVar {x : DkVar} {f : DkTerm} {ls : List DkTerm} (hf : f.hasFVar x = false)
    (hls : ∀ a ∈ ls, a.hasFVar x = false) : (dkApps f ls).hasFVar x = false := by
  induction ls generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (by simp [hf, hls a (by simp)]) (fun b hb => hls b (by simp [hb]))

/-- Closing a distinct free variable `y ≠ x` preserves `hasFVar x = false`. -/
theorem DkTerm.closeVar_hasFVar_of_ne {x y : DkVar} (_ : x ≠ y) {M : DkTerm}
    (h : M.hasFVar x = false) (k : Nat) : (M.closeVar k y).hasFVar x = false := by
  induction M generalizing k with
  | sortType => rfl
  | sortKind => rfl
  | bvar _ => rfl
  | fvar z =>
    by_cases hzy : z = y
    · subst hzy; simp [DkTerm.closeVar]
    · have hbeq : (z == y) = false := beq_false_of_ne hzy
      simp only [DkTerm.closeVar, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact h
  | const _ => rfl
  | app f a ihf iha =>
    simp only [DkTerm.hasFVar_app, Bool.or_eq_false_iff] at h
    simp [DkTerm.closeVar, ihf h.1, iha h.2]
  | lam d b ihd ihb =>
    simp only [DkTerm.hasFVar_lam, Bool.or_eq_false_iff] at h
    simp [DkTerm.closeVar, ihd h.1, ihb h.2]
  | pi d c ihd ihc =>
    simp only [DkTerm.hasFVar_pi, Bool.or_eq_false_iff] at h
    simp [DkTerm.closeVar, ihd h.1, ihc h.2]

/-- Closing the empty context yields the empty context. -/
@[simp] theorem closeCtx_nil (x : DkVar) : closeCtx x [] = [] := rfl

end Papers.arxiv_2412_20947
