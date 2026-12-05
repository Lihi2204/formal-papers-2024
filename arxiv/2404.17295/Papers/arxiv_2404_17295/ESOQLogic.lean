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

/-!
# Existential Second-Order Logic with Generalized Quantifiers (`ESO(Q)`)

Syntax, semantics, and translation combinators for existential second-order logic over `L`
extended with a family of generalized quantifiers `Q` (`ESO(Q)`), supporting the Section 3
translations `mt(Q) ≤ ESO(Q)` and `D(Q) ≤ ESO(Q)` (`quantifiers_by_teams_arxiv.tex`, lines
937–948).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w uq u' v

/-! ## Section 1: Existential Second-Order Logic with Generalized Quantifiers (`ESO(Q)`) -/

@[expose] public section

/-- First-order formulas extended with generalized quantifiers `Q_i` over `esoLang L as`, with
`m` free variable slots `Fin m` and relation parameters of arities `as`. -/
inductive ESOQMatrix (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ) (as : List ℕ) :
    ℕ → Type max u w uq where
  /-- Atomic relation or equality literal over `esoLang L as`. -/
  | atom {m : ℕ} (a : Atom (esoLang L as) (Fin m)) : ESOQMatrix L arity as m
  /-- Negation `¬ Θ`. -/
  | neg {m : ℕ} (Θ : ESOQMatrix L arity as m) : ESOQMatrix L arity as m
  /-- Conjunction `Θ₁ ∧ Θ₂`. -/
  | and {m : ℕ} (Θ₁ Θ₂ : ESOQMatrix L arity as m) : ESOQMatrix L arity as m
  /-- Disjunction `Θ₁ ∨ Θ₂`. -/
  | or {m : ℕ} (Θ₁ Θ₂ : ESOQMatrix L arity as m) : ESOQMatrix L arity as m
  /-- Universal quantification `∀ x Θ`. -/
  | all {m : ℕ} (Θ : ESOQMatrix L arity as (m + 1)) : ESOQMatrix L arity as m
  /-- Existential quantification `∃ x Θ`. -/
  | ex {m : ℕ} (Θ : ESOQMatrix L arity as (m + 1)) : ESOQMatrix L arity as m
  /-- Generalized quantifier `Q_i x̄ Θ` binding `arity i` fresh variables. -/
  | gq {m : ℕ} (i : ι) (Θ : ESOQMatrix L arity as (m + arity i)) : ESOQMatrix L arity as m

/-- Tarskian realization of an `ESOQMatrix L arity as m` in `[L.Structure M]` under relation
interpretations `Rs` and tuple `a : Fin m → M`. -/
def ESOQMatrix.Realize {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ}
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (M : Type v) [L.Structure M] {as : List ℕ}
    (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop) :
    ∀ {m : ℕ}, (Fin m → M) → ESOQMatrix L arity as m → Prop
  | _, a, .atom at' =>
      @Atom.Realize (esoLang L as) (Fin _) M (esoStructure L as Rs) a at'
  | _, a, .neg Θ => ¬ Realize Q M Rs a Θ
  | _, a, .and Θ₁ Θ₂ => Realize Q M Rs a Θ₁ ∧ Realize Q M Rs a Θ₂
  | _, a, .or Θ₁ Θ₂ => Realize Q M Rs a Θ₁ ∨ Realize Q M Rs a Θ₂
  | _, a, .all Θ => ∀ b : M, Realize Q M Rs (Fin.snoc a b) Θ
  | _, a, .ex Θ => ∃ b : M, Realize Q M Rs (Fin.snoc a b) Θ
  | _, a, .gq i Θ =>
      (Q i).mem M { c : Fin (arity i) → M | Realize Q M Rs (Fin.append a c) Θ }

/-- Existential second-order `ESO(Q)` formula with one free `n`-ary relation `R₀` and
existentially quantified relation symbols of arities `arities`. -/
structure ESOQFormula (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ) (n : ℕ) :
    Type max u w uq where
  /-- Arities of the existentially quantified second-order relation variables. -/
  arities : List ℕ
  /-- `FO(Q)` matrix in `L ∪ {R₀, ..., R_k}`. -/
  body : ESOQMatrix L arity (n :: arities) 0

/-- Satisfaction `(M, R) ⊨ Θ` of an `ESOQFormula`. -/
def ESOQFormula.Realize {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ}
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (M : Type v) [L.Structure M] {n : ℕ}
    (R : Set (Fin n → M)) (Θ : ESOQFormula L arity n) : Prop :=
  ∃ Rs : ∀ j : Fin Θ.arities.length, (Fin Θ.arities[j] → M) → Prop,
    Θ.body.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) Fin.elim0

/-- Existential second-order `ESO(Q)` sentence over `L`. -/
structure ESOQSentence (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ) :
    Type max u w uq where
  /-- Arities of the existentially quantified second-order relation variables. -/
  arities : List ℕ
  /-- `FO(Q)` matrix in `L ∪ {R₀, ..., R_{k-1}}`. -/
  body : ESOQMatrix L arity arities 0

/-- Satisfaction `M ⊨ Θ` of an `ESOQSentence`. -/
def ESOQSentence.Realize {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ}
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (M : Type v) [L.Structure M] (Θ : ESOQSentence L arity) : Prop :=
  ∃ Rs : ∀ j : Fin Θ.arities.length, (Fin Θ.arities[j] → M) → Prop,
    Θ.body.Realize Q M Rs Fin.elim0

end

public section

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

@[simp] lemma ESOQMatrix.realize_atom (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (at' : Atom (esoLang L as) (Fin m)) :
    (ESOQMatrix.atom (arity := arity) at').Realize Q M Rs a ↔
      @Atom.Realize (esoLang L as) (Fin m) M (esoStructure L as Rs) a at' := Iff.rfl
@[simp] lemma ESOQMatrix.realize_neg (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (Θ : ESOQMatrix L arity as m) :
    (ESOQMatrix.neg Θ).Realize Q M Rs a ↔ ¬ Θ.Realize Q M Rs a := Iff.rfl
@[simp] lemma ESOQMatrix.realize_and (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (Θ₁ Θ₂ : ESOQMatrix L arity as m) :
    (ESOQMatrix.and Θ₁ Θ₂).Realize Q M Rs a ↔
      Θ₁.Realize Q M Rs a ∧ Θ₂.Realize Q M Rs a := Iff.rfl
@[simp] lemma ESOQMatrix.realize_or (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (Θ₁ Θ₂ : ESOQMatrix L arity as m) :
    (ESOQMatrix.or Θ₁ Θ₂).Realize Q M Rs a ↔
      Θ₁.Realize Q M Rs a ∨ Θ₂.Realize Q M Rs a := Iff.rfl
@[simp] lemma ESOQMatrix.realize_all (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (Θ : ESOQMatrix L arity as (m + 1)) :
    (ESOQMatrix.all Θ).Realize Q M Rs a ↔ ∀ b : M, Θ.Realize Q M Rs (Fin.snoc a b) := Iff.rfl
@[simp] lemma ESOQMatrix.realize_ex (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (Θ : ESOQMatrix L arity as (m + 1)) :
    (ESOQMatrix.ex Θ).Realize Q M Rs a ↔ ∃ b : M, Θ.Realize Q M Rs (Fin.snoc a b) := Iff.rfl
@[simp] lemma ESOQMatrix.realize_gq (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (i : ι) (Θ : ESOQMatrix L arity as (m + arity i)) :
    (ESOQMatrix.gq i Θ).Realize Q M Rs a ↔
      (Q i).mem M { c : Fin (arity i) → M | Θ.Realize Q M Rs (Fin.append a c) } := Iff.rfl

@[simp] lemma ESOQFormula.realize_iff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {n : ℕ} (R : Set (Fin n → M)) (Θ : ESOQFormula L arity n) :
    Θ.Realize Q M R ↔
      ∃ Rs : ∀ j : Fin Θ.arities.length, (Fin Θ.arities[j] → M) → Prop,
        Θ.body.Realize Q M (esoConsRel (fun a ↦ a ∈ R) Rs) Fin.elim0 := Iff.rfl

@[simp] lemma ESOQSentence.realize_iff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] (Θ : ESOQSentence L arity) :
    Θ.Realize Q M ↔
      ∃ Rs : ∀ j : Fin Θ.arities.length, (Fin Θ.arities[j] → M) → Prop,
        Θ.body.Realize Q M Rs Fin.elim0 := Iff.rfl

section MatrixHelpers

private def esoQImp {as : List ℕ} {m : ℕ} (A B : ESOQMatrix L arity as m) :
    ESOQMatrix L arity as m :=
  .or (.neg A) B

/-- Biconditional combinator `A ↔ B` on `ESOQMatrix`. -/
def esoQIff {as : List ℕ} {m : ℕ} (A B : ESOQMatrix L arity as m) :
    ESOQMatrix L arity as m :=
  .and (esoQImp A B) (esoQImp B A)

@[simp] lemma realize_esoQIff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (a : Fin m → M) (A B : ESOQMatrix L arity as m) :
    (esoQIff A B).Realize Q M Rs a ↔ (A.Realize Q M Rs a ↔ B.Realize Q M Rs a) := by
  simp only [esoQIff, esoQImp, ESOQMatrix.realize_and, ESOQMatrix.realize_or,
    ESOQMatrix.realize_neg]; tauto

/-- Universal closure `∀ x₀ ... ∀ x_{m-1} Θ` of an `ESOQMatrix`. -/
def esoQAllN {as : List ℕ} :
    ∀ {m : ℕ}, ESOQMatrix L arity as m → ESOQMatrix L arity as 0
  | 0, Θ => Θ
  | _ + 1, Θ => esoQAllN (.all Θ)

lemma realize_esoQAllN (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m : ℕ} (Θ : ESOQMatrix L arity as m) :
    (esoQAllN Θ).Realize Q M Rs Fin.elim0 ↔ ∀ a : Fin m → M, Θ.Realize Q M Rs a := by
  induction m with
  | zero =>
    exact ⟨fun h a ↦ (Subsingleton.elim a Fin.elim0).symm ▸ h, fun h ↦ h Fin.elim0⟩
  | succ k ih =>
    refine (ih (.all Θ)).trans ⟨fun h a ↦ ?_, fun h a b ↦ h (Fin.snoc a b)⟩
    have ha := h (Fin.init a) (a (Fin.last k))
    rwa [Fin.snoc_init_self] at ha

/-- Lifting of an `L`-term into `esoLang L as`. -/
def esoQLiftL {as : List ℕ} {m : ℕ} : L.Term (Fin m) → (esoLang L as).Term (Fin m)
  | .var i => .var i
  | .func f ts => .func f (fun k ↦ esoQLiftL (ts k))

lemma realize_esoQLiftL [L.Structure M] {as : List ℕ}
    (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop) {m : ℕ} (a : Fin m → M)
    (t : L.Term (Fin m)) :
    @Term.realize (esoLang L as) M (esoStructure L as Rs) _ a (esoQLiftL t) =
      t.realize a := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    change Structure.funMap (L := L) f
      (fun k ↦ @Term.realize _ M (esoStructure L as Rs) _ a (esoQLiftL (ts k))) = _
    congr 1; funext k; exact ih k

/-- Lifting of an `L`-atom into `esoLang L as`. -/
def esoQLiftAtom {as : List ℕ} {m : ℕ} : Atom L (Fin m) → Atom (esoLang L as) (Fin m)
  | .eq t₁ t₂ => .eq (esoQLiftL t₁) (esoQLiftL t₂)
  | .rel R ts => .rel (Sum.inl R) (fun k ↦ esoQLiftL (ts k))

lemma realize_esoQLiftAtom [L.Structure M] {as : List ℕ}
    (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop) {m : ℕ} (a : Fin m → M)
    (at' : Atom L (Fin m)) :
    @Atom.Realize (esoLang L as) (Fin m) M (esoStructure L as Rs) a (esoQLiftAtom at') ↔
      at'.Realize a := by
  cases at' with
  | eq t₁ t₂ =>
    change @Term.realize (esoLang L as) M (esoStructure L as Rs) _ a (esoQLiftL t₁) =
        @Term.realize (esoLang L as) M (esoStructure L as Rs) _ a (esoQLiftL t₂) ↔
      t₁.realize a = t₂.realize a
    simp [realize_esoQLiftL]
  | rel R ts =>
    change Structure.RelMap (L := L) R (fun k ↦ @Term.realize (esoLang L as) M
        (esoStructure L as Rs) _ a (esoQLiftL (ts k))) ↔
      Structure.RelMap (L := L) R (fun k ↦ (ts k).realize a)
    simp [realize_esoQLiftL]

/-- Atomic `ESOQMatrix` relation occurrence `Rᵢ(ts)` for added relation `i`. -/
def esoQRelAtom {as : List ℕ} {m k : ℕ} (i : Fin as.length) (hi : as[i] = m)
    (ts : Fin m → Fin k) : ESOQMatrix L arity as k :=
  .atom (.rel (Sum.inr ⟨i, hi⟩) fun j ↦ Term.var (ts j))

lemma realize_esoQRelAtom (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {m k : ℕ} (i : Fin as.length) (hi : as[i] = m) (ts : Fin m → Fin k) (a : Fin k → M) :
    (esoQRelAtom (L := L) i hi ts).Realize Q M Rs a ↔ Rs i (fun j ↦ a (ts (j.cast hi))) := by
  simp only [esoQRelAtom, ESOQMatrix.realize_atom]
  rfl

private def esoQEmbedLHom (L : Language.{u, w}) {as₁ as₂ : List ℕ}
    (f : Fin as₁.length → Fin as₂.length) (hf : ∀ i, as₁[i] = as₂[f i]) :
    esoLang L as₁ →ᴸ esoLang L as₂ where
  onFunction {_} g := g
  onRelation {_}
    | Sum.inl R => Sum.inl R
    | Sum.inr ⟨i, hi⟩ => Sum.inr ⟨f i, (hf i).symm.trans hi⟩

/-- Renaming of added second-order relation symbols along `f` in `ESOQMatrix`. -/
def esoQMapRel {as₁ as₂ : List ℕ} (f : Fin as₁.length → Fin as₂.length)
    (hf : ∀ i, as₁[i] = as₂[f i]) :
    ∀ {m : ℕ}, ESOQMatrix L arity as₁ m → ESOQMatrix L arity as₂ m
  | _, .atom (.eq t₁ t₂) =>
      let e := esoQEmbedLHom L f hf
      .atom (.eq (e.onTerm t₁) (e.onTerm t₂))
  | _, .atom (.rel R ts) =>
      let e := esoQEmbedLHom L f hf
      .atom (.rel (e.onRelation R) fun k ↦ e.onTerm (ts k))
  | _, .neg Θ => .neg (esoQMapRel f hf Θ)
  | _, .and Θ₁ Θ₂ => .and (esoQMapRel f hf Θ₁) (esoQMapRel f hf Θ₂)
  | _, .or Θ₁ Θ₂ => .or (esoQMapRel f hf Θ₁) (esoQMapRel f hf Θ₂)
  | _, .all Θ => .all (esoQMapRel f hf Θ)
  | _, .ex Θ => .ex (esoQMapRel f hf Θ)
  | _, .gq i Θ => .gq i (esoQMapRel f hf Θ)

lemma realize_esoQMapRel (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as₁ as₂ : List ℕ} (f : Fin as₁.length → Fin as₂.length)
    (hf : ∀ i, as₁[i] = as₂[f i])
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop)
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (hrs : ∀ (i : Fin as₁.length) (a : Fin as₁[i] → M),
      Rs₂ (f i) (a ∘ Fin.cast (hf i).symm) ↔ Rs₁ i a)
    {m : ℕ} (a : Fin m → M) (Θ : ESOQMatrix L arity as₁ m) :
    (esoQMapRel f hf Θ).Realize Q M Rs₂ a ↔ Θ.Realize Q M Rs₁ a := by
  induction Θ with
  | atom at' =>
    let S₂ := esoStructure L as₂ Rs₂
    let S₁ := esoStructure L as₁ Rs₁
    let e := esoQEmbedLHom L f hf
    have hterm : ∀ t : (esoLang L as₁).Term (Fin _),
        @Term.realize _ M S₂ _ a (e.onTerm t) = @Term.realize _ M S₁ _ a t := by
      intro t; induction t with
      | var _ => rfl
      | func g ts ih =>
        change Structure.funMap (L := L) g (fun k ↦ @Term.realize _ M S₂ _ a (e.onTerm (ts k))) =
          Structure.funMap (L := L) g (fun k ↦ @Term.realize _ M S₁ _ a (ts k))
        congr 1; funext k; exact ih k
    cases at' with
    | eq t₁ t₂ =>
      change @Term.realize _ M S₂ _ a (e.onTerm t₁) = @Term.realize _ M S₂ _ a (e.onTerm t₂) ↔
        @Term.realize _ M S₁ _ a t₁ = @Term.realize _ M S₁ _ a t₂
      simp only [hterm]
    | rel R ts =>
      cases R with
      | inl R₀ =>
        change Structure.RelMap (L := L) R₀
            (fun k ↦ @Term.realize _ M S₂ _ a (e.onTerm (ts k))) ↔
          Structure.RelMap (L := L) R₀ (fun k ↦ @Term.realize _ M S₁ _ a (ts k))
        simp [hterm]
      | inr p =>
        rcases p with ⟨i, hi⟩
        change Rs₂ (f i) ((fun k ↦ @Term.realize _ M S₂ _ a (e.onTerm (ts k))) ∘
            Fin.cast ((hf i).symm.trans hi)) ↔
          Rs₁ i ((fun k ↦ @Term.realize _ M S₁ _ a (ts k)) ∘ Fin.cast hi)
        have h1 : ((fun k ↦ @Term.realize _ M S₂ _ a (e.onTerm (ts k))) ∘
            Fin.cast ((hf i).symm.trans hi)) =
          ((fun k ↦ @Term.realize _ M S₁ _ a (ts k)) ∘ Fin.cast hi) ∘ Fin.cast (hf i).symm := by
          funext j; simp [hterm]
        rw [h1]; exact hrs i _
  | neg _ ih => exact not_congr (ih a)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ a) (ih₂ a)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ a) (ih₂ a)
  | all _ ih => exact forall_congr' fun b ↦ ih (Fin.snoc a b)
  | ex _ ih => exact exists_congr fun b ↦ ih (Fin.snoc a b)
  | gq i _ ih =>
    simp only [esoQMapRel, ESOQMatrix.realize_gq]
    exact iff_of_eq (congrArg ((Q i).mem M) (Set.ext fun c ↦ ih (Fin.append a c)))

end MatrixHelpers

section Translations

/-- Partial assignment supported on `tupleFinset xs` taking tuple values `a`. -/
noncomputable def assignOfTuple {n : ℕ} (xs : Fin n → V)
    (a : Fin n → M) : V → Option M :=
  fun v ↦ let _ := Classical.dec (∃ i : Fin n, xs i = v)
    if h : ∃ i : Fin n, xs i = v then some (a h.choose) else none

lemma assignOfTuple_of_notMem {n : ℕ} {xs : Fin n → V} (a : Fin n → M)
    {v : V} (hv : ∀ i, xs i ≠ v) : assignOfTuple xs a v = none := by
  classical
  have h : ¬ ∃ i : Fin n, xs i = v := fun ⟨i, hi⟩ ↦ hv i hi
  simp only [assignOfTuple, h, ↓reduceDIte]

lemma assignOfTuple_apply {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (a : Fin n → M) (i : Fin n) :
    assignOfTuple xs a (xs i) = some (a i) := by
  classical
  have h : ∃ k : Fin n, xs k = xs i := ⟨i, rfl⟩
  simp only [assignOfTuple, h, ↓reduceDIte]; rw [hxs h.choose_spec]

lemma hasDom_assignOfTuple [DecidableEq V] {n : ℕ} (xs : Fin n → V) (a : Fin n → M) :
    HasDom (assignOfTuple xs a) (tupleFinset xs) := fun v ↦ by
  classical
  simp only [assignOfTuple, mem_tupleFinset_iff]
  split_ifs with h <;> simp [h]

lemma assignOfTuple_eq_of_eq [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {s : V → Option M} (hs : HasDom s (tupleFinset xs))
    {a : Fin n → M} (ha : ∀ i, s (xs i) = some (a i)) : assignOfTuple xs a = s := by
  funext v; by_cases hv : v ∈ tupleFinset xs
  · obtain ⟨i, rfl⟩ := mem_tupleFinset_iff.mp hv; rw [assignOfTuple_apply hxs, ha i]
  · rw [assignOfTuple_of_notMem _ fun i hi ↦ hv (mem_tupleFinset_iff.mpr ⟨i, hi⟩)]
    exact (Option.not_isSome_iff_eq_none.mp (mt (hs v).mp hv)).symm

lemma eq_assignOfTuple [DecidableEq V] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {s : V → Option M} (hs : HasDom s (tupleFinset xs)) :
    s = assignOfTuple xs (fun i ↦ toTotal s (xs i)) :=
  (assignOfTuple_eq_of_eq hxs hs fun i ↦
    (some_toTotal_of_mem_dom hs (mem_tupleFinset_iff.mpr ⟨i, rfl⟩)).symm).symm

lemma mem_relOf_iff_assignOfTuple [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {X : DomTeam V M} (hdom : X.dom = tupleFinset xs)
    (a : Fin n → M) : a ∈ X.relOf xs ↔ assignOfTuple xs a ∈ X :=
  ⟨fun ⟨_, hs, hsa⟩ ↦ assignOfTuple_eq_of_eq hxs (hdom ▸ X.mem_dom _ hs) hsa ▸ hs,
    fun hmem ↦ ⟨assignOfTuple xs a, hmem, assignOfTuple_apply hxs a⟩⟩

/-- Team on `tupleFinset xs` whose tuple projections form the relation `R`. -/
def teamOfRel [DecidableEq V] {n : ℕ} (xs : Fin n → V) (R : (Fin n → M) → Prop) :
    DomTeam V M where
  dom := tupleFinset xs
  carrier := { s | HasDom s (tupleFinset xs) ∧ ∃ a, R a ∧ ∀ i, s (xs i) = some (a i) }
  mem_dom _ hs := hs.1

@[simp] lemma teamOfRel_dom [DecidableEq V] {n : ℕ} (xs : Fin n → V) (R : (Fin n → M) → Prop) :
    (teamOfRel xs R).dom = tupleFinset xs := by rfl

@[simp] lemma mem_teamOfRel_iff [DecidableEq V] {n : ℕ} (xs : Fin n → V)
    (R : (Fin n → M) → Prop) (s : V → Option M) :
    s ∈ teamOfRel xs R ↔
      HasDom s (tupleFinset xs) ∧ ∃ a, R a ∧ ∀ i, s (xs i) = some (a i) := by rfl

lemma relOf_teamOfRel [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (R : (Fin n → M) → Prop) :
    (teamOfRel xs R).relOf xs = { a | R a } := by
  ext a; exact ⟨fun ⟨_, ⟨_, b, hb, hsb⟩, hsa⟩ ↦
      (funext fun i ↦ Option.some.inj ((hsa i).symm.trans (hsb i))) ▸ hb,
    fun ha ↦ ⟨assignOfTuple xs a, ⟨hasDom_assignOfTuple xs a, a, ha, assignOfTuple_apply hxs a⟩,
      assignOfTuple_apply hxs a⟩⟩

lemma snoc_injective [DecidableEq V] {n : ℕ} {xs : Fin n → V} {x : V}
    (hxs : Function.Injective xs) (hx : x ∉ tupleFinset xs) :
    Function.Injective (Fin.snoc xs x : Fin (n + 1) → V) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' hj ↦ ?_) j
  · exact fun _ ↦ rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hj
    exact False.elim (hx (mem_tupleFinset_iff.mpr ⟨j', hj.symm⟩))
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact fun hj ↦ False.elim (hx (mem_tupleFinset_iff.mpr ⟨i', hj⟩))
  · simp only [Fin.snoc_castSucc] at hj; exact congrArg Fin.castSucc (hxs hj)

lemma tupleFinset_snoc [DecidableEq V] {n : ℕ} (xs : Fin n → V) (x : V) :
    tupleFinset (Fin.snoc xs x : Fin (n + 1) → V) = insert x (tupleFinset xs) := by
  ext v; simp only [mem_tupleFinset_iff, Finset.mem_insert]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inl (by simp)) (fun i' ↦ Or.inr ⟨i', by simp⟩) i,
    fun h ↦ h.elim (fun hv ↦ ⟨Fin.last n, by simp [hv]⟩) fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by simp [hi]⟩⟩

lemma assignOfTuple_update [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (a : Fin n → M) (j : Fin n) (b : M) :
    Function.update (assignOfTuple xs a) (xs j) (some b) =
      assignOfTuple xs (Function.update a j b) := by
  refine (assignOfTuple_eq_of_eq hxs (fun v ↦ ?_) fun i ↦ ?_).symm
  · by_cases hv : v = xs j
    · subst hv; simp [mem_tupleFinset_iff]
    · simp [hv, hasDom_assignOfTuple xs a v]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne (fun h ↦ hij (hxs h)), Function.update_of_ne hij,
        assignOfTuple_apply hxs]

lemma assignOfTuple_snoc [DecidableEq V] {n : ℕ} {xs : Fin n → V} {x : V}
    (hxs : Function.Injective xs) (hx : x ∉ tupleFinset xs) (a : Fin n → M) (b : M) :
    Function.update (assignOfTuple xs a) x (some b) =
      assignOfTuple (Fin.snoc xs x) (Fin.snoc a b) := by
  refine (assignOfTuple_eq_of_eq (snoc_injective hxs hx) (fun v ↦ ?_) fun i ↦ ?_).symm
  · rw [tupleFinset_snoc]; by_cases hv : v = x <;> simp [hv, hasDom_assignOfTuple xs a v]
  · refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i' ↦ ?_) i
    have hne : xs i' ≠ x := fun h ↦ hx (h ▸ mem_tupleFinset_iff.mpr ⟨i', rfl⟩)
    simp [Fin.snoc_castSucc, Function.update_of_ne hne, assignOfTuple_apply hxs]

lemma update_restrict_assignOfTuple [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (a : Fin n → M) (j : Fin n) (b : M) :
    Function.update (restrictAssign (assignOfTuple xs a) ((tupleFinset xs).erase (xs j)))
      (xs j) (some b) = assignOfTuple xs (Function.update a j b) := by
  rw [← assignOfTuple_update hxs]; funext v; by_cases hv : v = xs j
  · subst hv; simp
  · by_cases hvm : v ∈ tupleFinset xs
    · simp [hv, hvm]
    · simp [hv, hvm, assignOfTuple_of_notMem _ fun i hi ↦ hvm (mem_tupleFinset_iff.mpr ⟨i, hi⟩)]

private lemma choose_var_spec [DecidableEq V] {n : ℕ} {xs : Fin n → V} {v : V}
    (hv : (Term.var v : L.Term V).varFinset ⊆ tupleFinset xs) : ∃ i : Fin n, xs i = v :=
  let ⟨i, hi⟩ := mem_tupleFinset_iff.mp (hv (by simp [Term.varFinset])); ⟨i, hi⟩

/-- Translation of an `L`-term with variables in `xs` to `Fin n`. -/
noncomputable def qTermToFin [DecidableEq V] {n : ℕ} (xs : Fin n → V) :
    (t : L.Term V) → t.varFinset ⊆ tupleFinset xs → L.Term (Fin n)
  | .var v, hv => .var (choose_var_spec (L := L) hv).choose
  | .func f ts, hv => .func f fun k ↦ qTermToFin xs (ts k) fun v hvk ↦ hv (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨k, hvk⟩)

lemma realize_qTermToFin [DecidableEq V] [L.Structure M] [Nonempty M] {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (a : Fin n → M) (t : L.Term V)
    (ht : t.varFinset ⊆ tupleFinset xs) :
    (qTermToFin xs t ht).realize a = t.realize (toTotal (assignOfTuple xs a)) := by
  induction t with
  | var v =>
    have hv := (choose_var_spec (L := L) ht).choose_spec
    simp only [qTermToFin, Term.realize_var]
    conv_rhs => rw [← hv]
    exact (toTotal_apply_eq_of_eq_some (assignOfTuple_apply hxs a _)).symm
  | func f ts ih => simp only [qTermToFin, Term.realize_func]; congr 1; funext k; exact ih k _

private lemma qRel_varFinset_subset [DecidableEq V] {k n : ℕ} {R : L.Relations k}
    {ts : Fin k → L.Term V} {xs : Fin n → V}
    (h : (Atom.rel R ts).fv ⊆ tupleFinset xs) (i : Fin k) :
    (ts i).varFinset ⊆ tupleFinset xs := fun v hv ↦ h (by
  change v ∈ Finset.univ.biUnion fun j ↦ (ts j).varFinset
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)

/-- Translation of a literal with variables in `xs` to `ESOQMatrix`. -/
noncomputable def qLitToMatrix [DecidableEq V] {n : ℕ} (xs : Fin n → V)
    (ℓ : Literal L V) (hℓ : ℓ.fv ⊆ tupleFinset xs) :
    ESOQMatrix L arity [n] n :=
  let toAtom (at' : Atom L V) (hat : at'.fv ⊆ tupleFinset xs) :
      ESOQMatrix L arity [n] n :=
    match at', hat with
    | .eq t₁ t₂, h =>
        .atom (esoQLiftAtom (.eq
          (qTermToFin xs t₁ (Finset.Subset.trans Finset.subset_union_left h))
          (qTermToFin xs t₂ (Finset.Subset.trans Finset.subset_union_right h))))
    | .rel R ts, h =>
        .atom (esoQLiftAtom (.rel R fun k ↦ qTermToFin xs (ts k) (qRel_varFinset_subset h k)))
  match ℓ, hℓ with
  | .pos at', h => toAtom at' h
  | .neg at', h => .neg (toAtom at' h)

lemma realize_qLitToMatrix (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [DecidableEq V] [L.Structure M] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (a : Fin n → M)
    (Rs : ∀ j : Fin [n].length, (Fin ([n][j]) → M) → Prop)
    (ℓ : Literal L V) (hℓ : ℓ.fv ⊆ tupleFinset xs) :
    (qLitToMatrix (arity := arity) xs ℓ hℓ).Realize Q M Rs a ↔
      ℓ.Realize (toTotal (assignOfTuple xs a)) := by
  have hAtom : ∀ (at' : Atom L V) (hat : at'.fv ⊆ tupleFinset xs),
      (match at', hat with
        | .eq t₁ t₂, h =>
            (ESOQMatrix.atom (arity := arity) (esoQLiftAtom (.eq
              (qTermToFin xs t₁ (Finset.Subset.trans Finset.subset_union_left h))
              (qTermToFin xs t₂ (Finset.Subset.trans Finset.subset_union_right h)))))
        | .rel R ts, h =>
            (ESOQMatrix.atom (arity := arity) (esoQLiftAtom (.rel R
              fun k ↦ qTermToFin xs (ts k) (qRel_varFinset_subset h k))))).Realize Q M Rs a ↔
        at'.Realize (toTotal (assignOfTuple xs a)) := fun at' hat ↦ by
    cases at' with
    | eq t₁ t₂ =>
      change @Atom.Realize (esoLang L [n]) (Fin n) M (esoStructure L [n] Rs) a
        (esoQLiftAtom (.eq (qTermToFin xs t₁ _) (qTermToFin xs t₂ _))) ↔ _
      rw [realize_esoQLiftAtom]
      simp [Atom.realize_eq, realize_qTermToFin hxs]
    | rel R ts =>
      change @Atom.Realize (esoLang L [n]) (Fin n) M (esoStructure L [n] Rs) a
        (esoQLiftAtom (.rel R fun k ↦ qTermToFin xs (ts k) _)) ↔ _
      rw [realize_esoQLiftAtom]
      simp [Atom.realize_rel, realize_qTermToFin hxs]
  cases ℓ with
  | pos at' => exact hAtom at' hℓ
  | neg at' => exact not_congr (hAtom at' hℓ)


lemma fv_subset_insert_of_erase [DecidableEq V] {A B : Finset V} {x : V}
    (h : A.erase x ⊆ B) : A ⊆ insert x B := fun v hv ↦ by
  by_cases hvx : v = x
  · subst hvx; exact Finset.mem_insert_self v B
  · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hvx, hv⟩))

lemma dom_eq_insert_of_erase_eq [DecidableEq V] {d₁ d₂ : Finset V} {x : V}
    (hx : x ∈ d₁) (heq : d₁.erase x = d₂.erase x) : d₁ = insert x d₂ := by
  ext v; by_cases hv : v = x
  · subst hv; simp [hx]
  · simpa [hv] using Finset.ext_iff.mp heq v

/-- Adding fresh variables from a `List V` to an injective tuple `xs : Fin n → V`. -/
noncomputable def appendVars [DecidableEq V] :
    ∀ {n : ℕ}, (Fin n → V) → List V → Σ m : ℕ, Fin m → V
  | _, xs, [] => ⟨_, xs⟩
  | _, xs, y :: ys =>
      if _ : y ∈ tupleFinset xs then appendVars xs ys
      else appendVars (Fin.snoc xs y) ys

private lemma appendVars_cons_of_mem [DecidableEq V] {n : ℕ} {xs : Fin n → V} {y : V}
    (ys : List V) (hy : y ∈ tupleFinset xs) :
    appendVars xs (y :: ys) = appendVars xs ys := by
  dsimp [appendVars]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hy h)

private lemma appendVars_cons_of_notMem [DecidableEq V] {n : ℕ} {xs : Fin n → V} {y : V}
    (ys : List V) (hy : y ∉ tupleFinset xs) :
    appendVars xs (y :: ys) = appendVars (Fin.snoc xs y) ys := by
  dsimp [appendVars]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hy)

lemma appendVars_inj [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (ys : List V) :
    Function.Injective (appendVars xs ys).2 := by
  induction ys generalizing n xs with
  | nil => exact hxs
  | cons y ys ih =>
    by_cases hy : y ∈ tupleFinset xs
    · rw [appendVars_cons_of_mem ys hy]; exact ih hxs
    · rw [appendVars_cons_of_notMem ys hy]; exact ih (snoc_injective hxs hy)

lemma tupleFinset_appendVars [DecidableEq V] {n : ℕ} (xs : Fin n → V) (ys : List V) :
    tupleFinset (appendVars xs ys).2 = tupleFinset xs ∪ ys.toFinset := by
  induction ys generalizing n xs with
  | nil => simp [appendVars]
  | cons y ys ih =>
    by_cases hy : y ∈ tupleFinset xs
    · rw [appendVars_cons_of_mem ys hy, ih, List.toFinset_cons]
      ext v; by_cases hv : v = y <;> simp [hv, hy]
    · rw [appendVars_cons_of_notMem ys hy, ih, tupleFinset_snoc, List.toFinset_cons]
      ext v; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]; tauto

/-- Index map witnessing `tupleFinset xs ⊆ tupleFinset ys`. -/
noncomputable def liftIndex [DecidableEq V] {n m : ℕ} (xs : Fin n → V) (ys : Fin m → V)
    (hsub : tupleFinset xs ⊆ tupleFinset ys) : Fin n → Fin m :=
  fun i ↦ (mem_tupleFinset_iff.mp (hsub (mem_tupleFinset_iff.mpr ⟨i, rfl⟩))).choose

lemma liftIndex_spec [DecidableEq V] {n m : ℕ} (xs : Fin n → V) (ys : Fin m → V)
    (hsub : tupleFinset xs ⊆ tupleFinset ys) (i : Fin n) : ys (liftIndex xs ys hsub i) = xs i :=
  (mem_tupleFinset_iff.mp (hsub (mem_tupleFinset_iff.mpr ⟨i, rfl⟩))).choose_spec

lemma exists_sdiff_tuple [DecidableEq V] {n k : ℕ} (xs : Fin n → V) (zs : Fin k → V) :
    ∃ (p : ℕ) (ws : Fin p → V),
      Function.Injective ws ∧ tupleFinset ws = tupleFinset xs \ tupleFinset zs := by
  classical
  let s := tupleFinset xs \ tupleFinset zs
  let e := s.equivFin
  refine ⟨s.card, fun i ↦ (e.symm i).1, fun i j h ↦ e.symm.injective (Subtype.ext h), ?_⟩
  ext v; simp only [mem_tupleFinset_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hv ↦ ⟨e ⟨v, hv⟩, by simp⟩⟩

/-- Existential prefix `∃ x_{p} ... ∃ x_{p+k-1} Θ` on `ESOQMatrix`. -/
def esoQExN {as : List ℕ} :
    ∀ {p k : ℕ}, ESOQMatrix L arity as (p + k) → ESOQMatrix L arity as p
  | _, 0, Θ => Θ
  | p, k + 1, Θ => esoQExN (k := k) (.ex (by simpa [Nat.add_assoc] using Θ))

lemma realize_esoQExN (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] {as : List ℕ} (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop)
    {p k : ℕ} (a : Fin p → M) (Θ : ESOQMatrix L arity as (p + k)) :
    (esoQExN Θ).Realize Q M Rs a ↔
      ∃ b : Fin k → M, Θ.Realize Q M Rs (Fin.append a b) := by
  induction k generalizing p with
  | zero =>
    have happ : Fin.append a (Fin.elim0 : Fin 0 → M) = a := by
      ext ⟨v, hv⟩
      have hvp : v < p := hv
      simp [Fin.append, Fin.addCases, hvp]
    refine ⟨fun h ↦ ⟨Fin.elim0, happ.symm ▸ h⟩, fun ⟨b, hb⟩ ↦ ?_⟩
    rwa [show b = Fin.elim0 from Subsingleton.elim _ _, happ] at hb
  | succ k ih =>
    let Θ' : ESOQMatrix L arity as (p + k + 1) := by simpa [Nat.add_assoc] using Θ
    change (esoQExN (k := k) (.ex Θ')).Realize Q M Rs a ↔ _
    rw [ih a (.ex Θ')]
    have hcast : ∀ (n m : ℕ) (h : n = m) (Φ : ESOQMatrix L arity as n) (v : Fin m → M),
        (h ▸ Φ : ESOQMatrix L arity as m).Realize Q M Rs v ↔
          Φ.Realize Q M Rs (v ∘ Fin.cast h) := by
      rintro n _ rfl Φ v; rfl
    have heq2 : ∀ (b : Fin k → M) (c : M),
        Fin.snoc (Fin.append a b) c ∘ Fin.cast (Nat.add_assoc p k 1) =
          Fin.append a (Fin.snoc b c) := fun b c ↦ by
      ext i; obtain ⟨v, hv⟩ := i
      by_cases h1 : v < p
      · simp [Fin.append, Fin.addCases, h1, Fin.snoc, show v < p + k by omega]
      · by_cases h2 : v < p + k
        · simp [Fin.append, Fin.addCases, h1, Fin.snoc, h2, show v - p < k by omega]
        · have heq : v = p + k := by omega
          subst heq; simp [Fin.append, Fin.addCases, Fin.snoc]
    constructor
    · rintro ⟨b, c, hbc⟩
      refine ⟨Fin.snoc b c, ?_⟩
      change (Nat.add_assoc p k 1 ▸ Θ : ESOQMatrix L arity as (p + k + 1)).Realize Q M Rs
        (Fin.snoc (Fin.append a b) c) at hbc
      rw [hcast _ _ (Nat.add_assoc p k 1) Θ (Fin.snoc (Fin.append a b) c)] at hbc
      rwa [heq2] at hbc
    · rintro ⟨bc, hbc⟩
      refine ⟨Fin.init bc, bc (Fin.last k), ?_⟩
      change (Nat.add_assoc p k 1 ▸ Θ : ESOQMatrix L arity as (p + k + 1)).Realize Q M Rs
        (Fin.snoc (Fin.append a (Fin.init bc)) (bc (Fin.last k)))
      rw [hcast _ _ (Nat.add_assoc p k 1) Θ _]
      have hbceq : Fin.snoc (Fin.init bc) (bc (Fin.last k)) = bc := Fin.snoc_init_self bc
      rwa [heq2, hbceq]

/-- Tautological `ESOQMatrix` formula `∃ x, x = x`. -/
def esoQTrue {as : List ℕ} {k : ℕ} : ESOQMatrix L arity as k :=
  .ex (.atom (.eq (.var (Fin.last k)) (.var (Fin.last k))))

@[simp] lemma realize_esoQTrue (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] [Nonempty M] {as : List ℕ}
    (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop) {k : ℕ} (a : Fin k → M) :
    (esoQTrue (L := L) (arity := arity) (as := as) (k := k)).Realize Q M Rs a :=
  ⟨Classical.arbitrary M, rfl⟩

/-- Conjunction of a list of `ESOQMatrix` formulas. -/
def esoQAndList {as : List ℕ} {k : ℕ} :
    List (ESOQMatrix L arity as k) → ESOQMatrix L arity as k
  | [] => esoQTrue
  | Φ :: Φs => .and Φ (esoQAndList Φs)

lemma realize_esoQAndList (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    [L.Structure M] [Nonempty M] {as : List ℕ}
    (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop) {k : ℕ} (a : Fin k → M)
    (Φs : List (ESOQMatrix L arity as k)) :
    (esoQAndList Φs).Realize Q M Rs a ↔ ∀ Φ ∈ Φs, Φ.Realize Q M Rs a := by
  induction Φs with
  | nil => simp [esoQAndList]
  | cons Φ Φs ih =>
    simp only [esoQAndList, ESOQMatrix.realize_and, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih


end Translations

end

end Papers.arxiv_2404_17295
