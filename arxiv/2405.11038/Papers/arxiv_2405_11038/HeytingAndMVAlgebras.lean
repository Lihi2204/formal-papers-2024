module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.RegularCategory.IdeallyExact
public import PaperLib.Logic.NonClassical.MVAlgebra
public import PaperLib.ModelTheory.UniversalAlgebra.Protomodular
public import Mathlib.Order.Category.HeytAlg
public import Papers.arxiv_2405_11038.Context
public import Papers.arxiv_2405_11038.VarietiesAndRings

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Bool.Basic

/-!
# Heyting Algebras and MV-Algebras as Non-Pointed Contexts (`arXiv:2405.11038`, §3)

This module formalizes the Heyting algebra (`HeytAlg`) and MV-algebra (`MVAlgCat`) examples from
Section 3 of Andrea Cappelletti and Andrea Montoli, *Homological lemmas in a non-pointed context*
(`arXiv:2405.11038`, `non-pointed_hom_lemmas_revised.tex`):

1. **Heyting algebras (`HeytAlg`)**: equational axiomatization `heytVariety`, arity-3 syntactic
   Bourn–Janelidze–Roque terms `heytBournTerms`, categorical equivalence with
   `Variety.ModelCat heytVariety`, regularity, Bourn protomodularity, Barr-exactness, ideal
   exactness, identification of `ULift Bool` as the initial object, and proof that the zero
   subcategory consists precisely of the objects isomorphic to `0` or `1`.
2. **MV-algebras (`MVAlgCat`)**: concrete category over `MVAlgebra` and `MVHom`, equational
   axiomatization `mvVariety`, arity-2 syntactic Bourn–Janelidze–Roque terms `mvBournTerms`,
   categorical equivalence with `Variety.ModelCat mvVariety`, regularity, Bourn protomodularity,
   Barr-exactness, ideal exactness, identification of `ULift Bool` as the initial object, and
   proof that the zero subcategory consists precisely of the objects isomorphic to `0` or `1`.

## Main declarations

- `Papers.arxiv_2405_11038.HeytAlg.HeytFunc`, `Papers.arxiv_2405_11038.HeytAlg.heytLanguage`,
  `Papers.arxiv_2405_11038.HeytAlg.heytVariety`,
  `Papers.arxiv_2405_11038.HeytAlg.heytBournTerms`,
  `Papers.arxiv_2405_11038.HeytAlg.equivModelCat`,
  `Papers.arxiv_2405_11038.HeytAlg.instRegular`,
  `Papers.arxiv_2405_11038.HeytAlg.isBournProtomodular`,
  `Papers.arxiv_2405_11038.HeytAlg.isBarrExact`,
  `Papers.arxiv_2405_11038.HeytAlg.isIdeallyExact`,
  `Papers.arxiv_2405_11038.HeytAlg.isInitialULiftBool`,
  `Papers.arxiv_2405_11038.HeytAlg.mem_regularQuotientsOfInitial_iff`: Heyting algebras.
- `Papers.arxiv_2405_11038.MVAlgCat`, `Papers.arxiv_2405_11038.MVAlgCat.MVFunc`,
  `Papers.arxiv_2405_11038.MVAlgCat.mvLanguage`, `Papers.arxiv_2405_11038.MVAlgCat.mvVariety`,
  `Papers.arxiv_2405_11038.MVAlgCat.mvBournTerms`,
  `Papers.arxiv_2405_11038.MVAlgCat.equivModelCat`,
  `Papers.arxiv_2405_11038.MVAlgCat.instRegular`,
  `Papers.arxiv_2405_11038.MVAlgCat.isBournProtomodular`,
  `Papers.arxiv_2405_11038.MVAlgCat.isBarrExact`,
  `Papers.arxiv_2405_11038.MVAlgCat.isIdeallyExact`,
  `Papers.arxiv_2405_11038.MVAlgCat.isInitialULiftBool`,
  `Papers.arxiv_2405_11038.MVAlgCat.mem_regularQuotientsOfInitial_iff`: MV-algebras.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`, Section 3
("Examples", line 213):
- $\mathbf{Heyt}$: `HeytAlg.*`.
- $\mathbf{MV}$: `MVAlgCat`, `MVAlgCat.*`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2405_11038

/-! ### 1. Heyting Algebras (`_root_.HeytAlg`) -/

namespace HeytAlg

open FirstOrder FirstOrder.Language

/-- Function symbols for the equational language of Heyting algebras. -/
inductive HeytFunc : ℕ → Type
  /-- Bottom constant `⊥`. -/ | bot : HeytFunc 0
  /-- Top constant `⊤`. -/ | top : HeytFunc 0
  /-- Join binary operation `⊔`. -/ | sup : HeytFunc 2
  /-- Meet binary operation `⊓`. -/ | inf : HeytFunc 2
  /-- Heyting implication `⇨`. -/ | himp : HeytFunc 2
  deriving DecidableEq

/-- First-order algebraic language of Heyting algebras. -/
def heytLanguage : Language.{0, 0} :=
  ⟨HeytFunc, fun _ ↦ Empty⟩
  deriving IsAlgebraic

/-- Syntactic bottom constant `⊥` in `heytLanguage`. -/
abbrev hBot {α : Type*} : heytLanguage.Term α :=
  Term.func HeytFunc.bot Fin.elim0

/-- Syntactic top constant `⊤` in `heytLanguage`. -/
abbrev hTop {α : Type*} : heytLanguage.Term α :=
  Term.func HeytFunc.top Fin.elim0

/-- Syntactic join term `a ⊔ b` in `heytLanguage`. -/
abbrev hSup {α : Type*} (a b : heytLanguage.Term α) : heytLanguage.Term α :=
  Term.func HeytFunc.sup ![a, b]

/-- Syntactic meet term `a ⊓ b` in `heytLanguage`. -/
abbrev hInf {α : Type*} (a b : heytLanguage.Term α) : heytLanguage.Term α :=
  Term.func HeytFunc.inf ![a, b]

/-- Syntactic Heyting implication term `a ⇨ b` in `heytLanguage`. -/
abbrev hImp {α : Type*} (a b : heytLanguage.Term α) : heytLanguage.Term α :=
  Term.func HeytFunc.himp ![a, b]

/-- Enumeration of the twelve equational axioms defining Heyting algebras. -/
inductive HeytAxiom : Type
  /-- Join commutativity `x ⊔ y ≈ y ⊔ x`. -/ | supComm
  /-- Join associativity `(x ⊔ y) ⊔ z ≈ x ⊔ (y ⊔ z)`. -/ | supAssoc
  /-- Meet commutativity `x ⊓ y ≈ y ⊓ x`. -/ | infComm
  /-- Meet associativity `(x ⊓ y) ⊓ z ≈ x ⊓ (y ⊓ z)`. -/ | infAssoc
  /-- Absorption `x ⊔ (x ⊓ y) ≈ x`. -/ | supInfSelf
  /-- Absorption `x ⊓ (x ⊔ y) ≈ x`. -/ | infSupSelf
  /-- Bottom meet law `x ⊓ ⊥ ≈ ⊥`. -/ | infBot
  /-- Top join law `x ⊔ ⊤ ≈ ⊤`. -/ | supTop
  /-- Self-implication law `x ⇨ x ≈ ⊤`. -/ | impSelf
  /-- Modus ponens meet law `x ⊓ (x ⇨ y) ≈ x ⊓ y`. -/ | infImpLeft
  /-- Weakening meet law `y ⊓ (x ⇨ y) ≈ y`. -/ | infImpRight
  /-- Distributivity of implication over meet `x ⇨ (y ⊓ z) ≈ (x ⇨ y) ⊓ (x ⇨ z)`. -/ | impInfDistrib
  deriving DecidableEq

/-- The finitary equation corresponding to each `HeytAxiom`. -/
def HeytAxiom.toFinEquation : HeytAxiom → heytLanguage.FinEquation
  | .supComm => ⟨2, hSup (Term.var 0) (Term.var 1), hSup (Term.var 1) (Term.var 0)⟩
  | .supAssoc => ⟨3, hSup (hSup (Term.var 0) (Term.var 1)) (Term.var 2),
      hSup (Term.var 0) (hSup (Term.var 1) (Term.var 2))⟩
  | .infComm => ⟨2, hInf (Term.var 0) (Term.var 1), hInf (Term.var 1) (Term.var 0)⟩
  | .infAssoc => ⟨3, hInf (hInf (Term.var 0) (Term.var 1)) (Term.var 2),
      hInf (Term.var 0) (hInf (Term.var 1) (Term.var 2))⟩
  | .supInfSelf => ⟨2, hSup (Term.var 0) (hInf (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .infSupSelf => ⟨2, hInf (Term.var 0) (hSup (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .infBot => ⟨1, hInf (Term.var 0) hBot, hBot⟩
  | .supTop => ⟨1, hSup (Term.var 0) hTop, hTop⟩
  | .impSelf => ⟨1, hImp (Term.var 0) (Term.var 0), hTop⟩
  | .infImpLeft => ⟨2, hInf (Term.var 0) (hImp (Term.var 0) (Term.var 1)),
      hInf (Term.var 0) (Term.var 1)⟩
  | .infImpRight => ⟨2, hInf (Term.var 1) (hImp (Term.var 0) (Term.var 1)), Term.var 1⟩
  | .impInfDistrib => ⟨3, hImp (Term.var 0) (hInf (Term.var 1) (Term.var 2)),
      hInf (hImp (Term.var 0) (Term.var 1)) (hImp (Term.var 0) (Term.var 2))⟩

/-- The equational variety of Heyting algebras over `heytLanguage`. -/
def heytVariety : heytLanguage.Variety :=
  ⟨Set.range HeytAxiom.toFinEquation⟩

/-- Definitional equality for `HeytAlg.heytVariety`. -/
theorem heytVariety_def : heytVariety = ⟨Set.range HeytAxiom.toFinEquation⟩ := rfl

/-- Canonical `heytLanguage.Structure` on any `HeytingAlgebra`. -/
@[instance_reducible]
def heytStructureOfHeytingAlgebra (H : Type u) [HeytingAlgebra H] :
    heytLanguage.Structure H where
  funMap {n} f x :=
    match n, f with
    | 0, .bot => ⊥
    | 0, .top => ⊤
    | 2, .sup => x 0 ⊔ x 1
    | 2, .inf => x 0 ⊓ x 1
    | 2, .himp => x 0 ⇨ x 1
  RelMap r _ := Empty.elim r

@[simp]
private lemma realize_hBot {M : Type u} [heytLanguage.Structure M] {α : Type*} (v : α → M) :
    (hBot : heytLanguage.Term α).realize v =
      Structure.funMap (L := heytLanguage) HeytFunc.bot Fin.elim0 := by
  simp only [hBot]
  exact congrArg (Structure.funMap (L := heytLanguage) HeytFunc.bot) (Subsingleton.elim _ _)

@[simp]
private lemma realize_hTop {M : Type u} [heytLanguage.Structure M] {α : Type*} (v : α → M) :
    (hTop : heytLanguage.Term α).realize v =
      Structure.funMap (L := heytLanguage) HeytFunc.top Fin.elim0 := by
  simp only [hTop]
  exact congrArg (Structure.funMap (L := heytLanguage) HeytFunc.top) (Subsingleton.elim _ _)

@[simp]
private lemma realize_hSup {M : Type u} [heytLanguage.Structure M] {α : Type*}
    (a b : heytLanguage.Term α) (v : α → M) :
    (hSup a b).realize v =
      Structure.funMap (L := heytLanguage) HeytFunc.sup ![a.realize v, b.realize v] := by
  simp only [hSup]
  exact congrArg (Structure.funMap (L := heytLanguage) HeytFunc.sup)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp]
private lemma realize_hInf {M : Type u} [heytLanguage.Structure M] {α : Type*}
    (a b : heytLanguage.Term α) (v : α → M) :
    (hInf a b).realize v =
      Structure.funMap (L := heytLanguage) HeytFunc.inf ![a.realize v, b.realize v] := by
  simp only [hInf]
  exact congrArg (Structure.funMap (L := heytLanguage) HeytFunc.inf)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp]
private lemma realize_hImp {M : Type u} [heytLanguage.Structure M] {α : Type*}
    (a b : heytLanguage.Term α) (v : α → M) :
    (hImp a b).realize v =
      Structure.funMap (L := heytLanguage) HeytFunc.himp ![a.realize v, b.realize v] := by
  simp only [hImp]
  exact congrArg (Structure.funMap (L := heytLanguage) HeytFunc.himp)
    (funext fun i ↦ by fin_cases i <;> rfl)

/-- Every `HeytingAlgebra` with `heytStructureOfHeytingAlgebra` models `heytVariety`. -/
lemma models_heytVariety_of_heytingAlgebra (H : Type u) [HeytingAlgebra H] :
    @Variety.Models heytLanguage heytVariety H (heytStructureOfHeytingAlgebra H) := by
  let _ : heytLanguage.Structure H := heytStructureOfHeytingAlgebra H
  rintro _ ⟨ax, rfl⟩ v
  dsimp only [HeytAxiom.toFinEquation] at v ⊢
  cases ax with
  | supComm => exact sup_comm (v 0) (v 1)
  | supAssoc => exact sup_assoc (v 0) (v 1) (v 2)
  | infComm => exact inf_comm (v 0) (v 1)
  | infAssoc => exact inf_assoc (v 0) (v 1) (v 2)
  | supInfSelf => exact sup_inf_self
  | infSupSelf => exact inf_sup_self
  | infBot => exact inf_bot_eq (v 0)
  | supTop => exact sup_top_eq (v 0)
  | impSelf => exact himp_self
  | infImpLeft => exact inf_himp_self (v 0) (v 1)
  | infImpRight => exact inf_eq_left.mpr le_himp
  | impInfDistrib => exact himp_inf_distrib (v 0) (v 1) (v 2)

/-- Extract a `HeytingAlgebra` instance from a `heytLanguage.Structure` modeling `heytVariety`.
-/
@[instance_reducible]
def heytingAlgebraOfModel (M : Type u) [heytLanguage.Structure M]
    (hM : heytVariety.Models M) : HeytingAlgebra M :=
  let supOp : M → M → M := fun a b ↦ Structure.funMap (L := heytLanguage) HeytFunc.sup ![a, b]
  let infOp : M → M → M := fun a b ↦ Structure.funMap (L := heytLanguage) HeytFunc.inf ![a, b]
  let impOp : M → M → M := fun a b ↦ Structure.funMap (L := heytLanguage) HeytFunc.himp ![a, b]
  let botEl : M := Structure.funMap (L := heytLanguage) HeytFunc.bot Fin.elim0
  let topEl : M := Structure.funMap (L := heytLanguage) HeytFunc.top Fin.elim0
  have hax (ax : HeytAxiom) := satisfiesEquation_iff.mp (hM ax.toFinEquation ⟨ax, rfl⟩)
  have hsupComm : ∀ a b : M, supOp a b = supOp b a := fun a b ↦ by
    simpa [HeytAxiom.toFinEquation, supOp] using hax .supComm ![a, b]
  have hsupAssoc : ∀ a b c : M, supOp (supOp a b) c = supOp a (supOp b c) := fun a b c ↦ by
    simpa [HeytAxiom.toFinEquation, supOp] using hax .supAssoc ![a, b, c]
  have hinfComm : ∀ a b : M, infOp a b = infOp b a := fun a b ↦ by
    simpa [HeytAxiom.toFinEquation, infOp] using hax .infComm ![a, b]
  have hinfAssoc : ∀ a b c : M, infOp (infOp a b) c = infOp a (infOp b c) := fun a b c ↦ by
    simpa [HeytAxiom.toFinEquation, infOp] using hax .infAssoc ![a, b, c]
  have hsupInf : ∀ a b : M, supOp a (infOp a b) = a := fun a b ↦ by
    simpa [HeytAxiom.toFinEquation, supOp, infOp] using hax .supInfSelf ![a, b]
  have hinfSup : ∀ a b : M, infOp a (supOp a b) = a := fun a b ↦ by
    simpa [HeytAxiom.toFinEquation, supOp, infOp] using hax .infSupSelf ![a, b]
  have hinfBot : ∀ a : M, infOp a botEl = botEl := fun a ↦ by
    simpa [HeytAxiom.toFinEquation, infOp, botEl] using hax .infBot ![a]
  have hsupTop : ∀ a : M, supOp a topEl = topEl := fun a ↦ by
    simpa [HeytAxiom.toFinEquation, supOp, topEl] using hax .supTop ![a]
  have himpSelf : ∀ a : M, impOp a a = topEl := fun a ↦ by
    simpa [HeytAxiom.toFinEquation, impOp, topEl] using hax .impSelf ![a]
  have hinfImpLeft : ∀ a b : M, infOp a (impOp a b) = infOp a b := fun a b ↦ by
    simpa [HeytAxiom.toFinEquation, infOp, impOp] using hax .infImpLeft ![a, b]
  have hinfImpRight : ∀ a b : M, infOp b (impOp a b) = b := fun a b ↦ by
    simpa [HeytAxiom.toFinEquation, infOp, impOp] using hax .infImpRight ![a, b]
  have himpInfDistrib : ∀ a b c : M, impOp a (infOp b c) = infOp (impOp a b) (impOp a c) :=
      fun a b c ↦ by
    simpa [HeytAxiom.toFinEquation, impOp, infOp] using hax .impInfDistrib ![a, b, c]
  let _ : Max M := ⟨supOp⟩
  let _ : Min M := ⟨infOp⟩
  let instL : Lattice M :=
    Lattice.mk' hsupComm hsupAssoc hinfComm hinfAssoc hsupInf hinfSup
  { instL with
    top := topEl
    le_top := fun a ↦ (@le_sup_left M instL.toSemilatticeSup a topEl).trans_eq (hsupTop a)
    bot := botEl
    bot_le := fun a ↦ ((hinfBot a).symm.trans (hinfComm a botEl)).trans_le
      (@inf_le_right M instL.toSemilatticeInf botEl a)
    himp := impOp
    compl := fun a ↦ impOp a botEl
    himp_bot := fun _ ↦ rfl
    le_himp_iff := fun a b c ↦ by
      let _ : Lattice M := instL
      constructor
      · intro h
        have h1 : a ⊓ b ≤ infOp (impOp b c) b := inf_le_inf_right b h
        have h2 : infOp (impOp b c) b = infOp b c := (hinfComm _ _).trans (hinfImpLeft b c)
        rw [h2] at h1
        exact h1.trans inf_le_right
      · intro h
        have hmono : ∀ {x y : M}, x ≤ y → impOp b x ≤ impOp b y := fun {x y} hxy ↦ by
          have hxy' : infOp x y = x := @inf_eq_left M instL.toSemilatticeInf x y |>.mpr hxy
          rw [← hxy', himpInfDistrib]
          exact @inf_le_right M instL.toSemilatticeInf (impOp b x) (impOp b y)
        have h1 : a ≤ impOp b a := inf_eq_left.mp (hinfImpRight b a)
        have h2 : impOp b a = impOp b (infOp a b) := by
          have hthis : infOp (impOp b a) (impOp b b) = impOp b a := by
            rw [himpSelf b, ← hsupTop (impOp b a)]
            exact hinfSup (impOp b a) topEl
          rw [← hthis, ← himpInfDistrib]
        have h3 : impOp b (infOp a b) ≤ impOp b c := hmono h
        exact h1.trans (h2 ▸ h3) }

/-- Syntactic Bourn–Janelidze–Roque terms of arity 3 for Heyting algebras:
`t₀(x, y) = x ⇨ y`, `t₁(x, y) = y ⇨ x`, `t₂(x, y) = (y ⇨ x) ⊔ y`, and
`recon(x, z₀, z₁, z₂) = z₂ ⊓ (z₁ ⇨ (x ⊓ z₀))`. -/
def heytBournTerms : heytLanguage.BournTerms where
  arity := 3
  const _ := hTop
  bin i := match i with
    | ⟨0, _⟩ => hImp (Term.var 0) (Term.var 1)
    | ⟨1, _⟩ => hImp (Term.var 1) (Term.var 0)
    | ⟨2, _⟩ => hSup (hImp (Term.var 1) (Term.var 0)) (Term.var 1)
  recon := hInf (Term.var 3) (hImp (Term.var 2) (hInf (Term.var 0) (Term.var 1)))

private lemma heytVariety_satisfiesBournTerms :
    SatisfiesBournTerms heytVariety.toQuasivariety heytBournTerms := by
  intro M _ hM
  have hV : heytVariety.Models M := (heytVariety.toQuasivariety_models_iff M).mp hM
  let _ : HeytingAlgebra M := heytingAlgebraOfModel M hV
  have htop : Structure.funMap (L := heytLanguage) HeytFunc.top Fin.elim0 = (⊤ : M) := rfl
  have hsup (a b : M) : Structure.funMap (L := heytLanguage) HeytFunc.sup ![a, b] = a ⊔ b := rfl
  have hinf (a b : M) : Structure.funMap (L := heytLanguage) HeytFunc.inf ![a, b] = a ⊓ b := rfl
  have hhimp (a b : M) :
      Structure.funMap (L := heytLanguage) HeytFunc.himp ![a, b] = a ⇨ b := rfl
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases i
    · dsimp only [heytBournTerms]
      simp only [realize_hImp, realize_hTop, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, hhimp, htop]
      exact himp_self
    · dsimp only [heytBournTerms]
      simp only [realize_hImp, realize_hTop, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, hhimp, htop]
      exact himp_self
    · dsimp only [heytBournTerms]
      simp only [realize_hSup, realize_hImp, realize_hTop, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, hsup, hhimp, htop]
      rw [himp_self, top_sup_eq]
  · let f : Fin 3 → M := fun i ↦ (heytBournTerms.bin i).realize ![x, y]
    have hf0 : f 0 = x ⇨ y := by
      dsimp only [f, heytBournTerms]
      simp [realize_hImp, hhimp]
    have hf1 : f 1 = y ⇨ x := by
      dsimp only [f, heytBournTerms]
      simp [realize_hImp, hhimp]
    have hf2 : f 2 = (y ⇨ x) ⊔ y := by
      dsimp only [f, heytBournTerms]
      simp [realize_hSup, realize_hImp, hsup, hhimp]
    have h0 : (Fin.cons x f : Fin 4 → M) 0 = x := rfl
    have h1 : (Fin.cons x f : Fin 4 → M) 1 = f 0 := rfl
    have h2 : (Fin.cons x f : Fin 4 → M) 2 = f 1 := rfl
    have h3 : (Fin.cons x f : Fin 4 → M) 3 = f 2 := rfl
    change (heytBournTerms.recon).realize (Fin.cons x f) = y
    dsimp only [heytBournTerms]
    simp only [realize_hInf, realize_hImp, Term.realize_var]
    rw [h0, h1, h2, h3, hf0, hf1, hf2, hinf, hinf, hhimp]
    rw [inf_himp_self, inf_sup_right]
    have hle1 : (y ⇨ x) ⊓ ((y ⇨ x) ⇨ (x ⊓ y)) ≤ y :=
      (inf_himp_self (y ⇨ x) (x ⊓ y)).le.trans (inf_le_right.trans inf_le_right)
    have hle2 : y ≤ (y ⇨ x) ⇨ (x ⊓ y) :=
      le_himp_iff.mpr ((inf_himp_self y x).trans (inf_comm y x)).le
    rw [inf_eq_left.mpr hle2]
    exact sup_eq_right.mpr hle1

/-- Identity `heytLanguage` equivalence between `heytStructureOfHeytingAlgebra M` (via
`heytingAlgebraOfModel`) and the original `heytLanguage.Structure M`. -/
def heytModelEquivSelf (M : Type u) [sM : heytLanguage.Structure M]
    (hM : heytVariety.Models M) :
    @Language.Equiv heytLanguage M M
      (@heytStructureOfHeytingAlgebra M (heytingAlgebraOfModel M hM)) sM :=
  let _ : HeytingAlgebra M := heytingAlgebraOfModel M hM
  @Language.Equiv.mk heytLanguage M M
    (@heytStructureOfHeytingAlgebra M (heytingAlgebraOfModel M hM)) sM
    (Equiv.refl M)
    (fun {n} (op : heytLanguage.Functions n) x ↦
      match n, op with
      | _, .bot => by
        change sM.funMap (HeytFunc.bot : heytLanguage.Functions 0) Fin.elim0 =
          sM.funMap (HeytFunc.bot : heytLanguage.Functions 0) (id ∘ x)
        exact congrArg (sM.funMap (HeytFunc.bot : heytLanguage.Functions 0))
          (Subsingleton.elim Fin.elim0 (id ∘ x))
      | _, .top => by
        change sM.funMap (HeytFunc.top : heytLanguage.Functions 0) Fin.elim0 =
          sM.funMap (HeytFunc.top : heytLanguage.Functions 0) (id ∘ x)
        exact congrArg (sM.funMap (HeytFunc.top : heytLanguage.Functions 0))
          (Subsingleton.elim Fin.elim0 (id ∘ x))
      | _, .sup => by
        change sM.funMap (HeytFunc.sup : heytLanguage.Functions 2) ![x 0, x 1] =
          sM.funMap (HeytFunc.sup : heytLanguage.Functions 2) (id ∘ x)
        exact congrArg (sM.funMap (HeytFunc.sup : heytLanguage.Functions 2))
          (funext fun i ↦ by fin_cases i <;> rfl)
      | _, .inf => by
        change sM.funMap (HeytFunc.inf : heytLanguage.Functions 2) ![x 0, x 1] =
          sM.funMap (HeytFunc.inf : heytLanguage.Functions 2) (id ∘ x)
        exact congrArg (sM.funMap (HeytFunc.inf : heytLanguage.Functions 2))
          (funext fun i ↦ by fin_cases i <;> rfl)
      | _, .himp => by
        change sM.funMap (HeytFunc.himp : heytLanguage.Functions 2) ![x 0, x 1] =
          sM.funMap (HeytFunc.himp : heytLanguage.Functions 2) (id ∘ x)
        exact congrArg (sM.funMap (HeytFunc.himp : heytLanguage.Functions 2))
          (funext fun i ↦ by fin_cases i <;> rfl))
    (fun r _ ↦ Empty.elim r)

/-- Categorical equivalence `HeytAlg.{u} ≌ Variety.ModelCat.{0, 0, u} heytVariety`. -/
def equivModelCat :
    HeytAlg.{u} ≌ Variety.ModelCat.{0, 0, u} heytVariety where
  functor :=
    { obj := fun H ↦
        let _ : heytLanguage.Structure H := heytStructureOfHeytingAlgebra H
        Quasivariety.ModelCat.of heytVariety.toQuasivariety H
          ((heytVariety.toQuasivariety_models_iff H).mpr
            (models_heytVariety_of_heytingAlgebra H))
      map := fun {H₁ H₂} f ↦ Quasivariety.ModelCat.ofHom
        (A := let _ : heytLanguage.Structure H₁ := heytStructureOfHeytingAlgebra H₁
          Quasivariety.ModelCat.of heytVariety.toQuasivariety H₁
            ((heytVariety.toQuasivariety_models_iff H₁).mpr
              (models_heytVariety_of_heytingAlgebra H₁)))
        (B := let _ : heytLanguage.Structure H₂ := heytStructureOfHeytingAlgebra H₂
          Quasivariety.ModelCat.of heytVariety.toQuasivariety H₂
            ((heytVariety.toQuasivariety_models_iff H₂).mpr
              (models_heytVariety_of_heytingAlgebra H₂)))
        { toFun := f.hom
          map_fun' := fun {n} op x ↦ by
            cases op with
            | bot => exact f.hom.map_bot'
            | top => exact map_top f.hom
            | sup => exact f.hom.map_sup' (x 0) (x 1)
            | inf => exact f.hom.map_inf' (x 0) (x 1)
            | himp => exact f.hom.map_himp' (x 0) (x 1)
          map_rel' := fun r _ ↦ Empty.elim r }
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun M ↦ @HeytAlg.of M (heytingAlgebraOfModel M M.models_variety)
      map := fun {M N} f ↦
        let _ : HeytingAlgebra M := heytingAlgebraOfModel M M.models_variety
        let _ : HeytingAlgebra N := heytingAlgebraOfModel N N.models_variety
        @HeytAlg.ofHom M N _ _
          { toFun := f.hom
            map_sup' := fun x y ↦
              (f.hom.map_fun (HeytFunc.sup : heytLanguage.Functions 2) ![x, y]).trans
                (congrArg (N.str.funMap (HeytFunc.sup : heytLanguage.Functions 2))
                  (funext fun i ↦ by fin_cases i <;> rfl))
            map_inf' := fun x y ↦
              (f.hom.map_fun (HeytFunc.inf : heytLanguage.Functions 2) ![x, y]).trans
                (congrArg (N.str.funMap (HeytFunc.inf : heytLanguage.Functions 2))
                  (funext fun i ↦ by fin_cases i <;> rfl))
            map_bot' :=
              (f.hom.map_fun (HeytFunc.bot : heytLanguage.Functions 0) Fin.elim0).trans
                (congrArg (N.str.funMap (HeytFunc.bot : heytLanguage.Functions 0))
                  (Subsingleton.elim _ _))
            map_himp' := fun x y ↦
              (f.hom.map_fun (HeytFunc.himp : heytLanguage.Functions 2) ![x, y]).trans
                (congrArg (N.str.funMap (HeytFunc.himp : heytLanguage.Functions 2))
                  (funext fun i ↦ by fin_cases i <;> rfl)) }
      map_id := fun M ↦ by
        let _ : HeytingAlgebra M := heytingAlgebraOfModel M M.models_variety
        exact HeytAlg.hom_ext (HeytingHom.ext fun _ ↦ rfl)
      map_comp := fun {M _ K} _ _ ↦ by
        let _ : HeytingAlgebra M := heytingAlgebraOfModel M M.models_variety
        let _ : HeytingAlgebra K := heytingAlgebraOfModel K K.models_variety
        exact HeytAlg.hom_ext (HeytingHom.ext fun _ ↦ rfl) }
  unitIso := NatIso.ofComponents
    (fun H ↦
      let _ : heytLanguage.Structure H := heytStructureOfHeytingAlgebra H
      let inst' : HeytingAlgebra H :=
        heytingAlgebraOfModel H (models_heytVariety_of_heytingAlgebra H)
      @HeytAlg.Iso.mk H (@HeytAlg.of H inst')
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {a b} ↦ by
            dsimp
            exact @sup_eq_right H H.str.toSemilatticeSup a b })
    (fun _ ↦ HeytAlg.hom_ext (HeytingHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun M ↦ Quasivariety.ModelCat.isoOfEquiv (heytModelEquivSelf M M.models_variety))
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- `_root_.HeytAlg.{u}` has finite limits. -/
noncomputable scoped instance instHasFiniteLimits : HasFiniteLimits _root_.HeytAlg.{u} :=
  ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence equivModelCat.functor⟩

/-- `_root_.HeytAlg.{u}` has finite coproducts. -/
noncomputable scoped instance instHasFiniteCoproducts : HasFiniteCoproducts _root_.HeytAlg.{u} :=
  ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence equivModelCat.functor⟩

/-- `_root_.HeytAlg.{u}` has coequalizers. -/
noncomputable scoped instance instHasCoequalizers : HasCoequalizers _root_.HeytAlg.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence equivModelCat.functor

/-- `_root_.HeytAlg.{u}` is a regular category. -/
noncomputable scoped instance instRegular : Regular _root_.HeytAlg.{u} :=
  Regular.ofEquivalence equivModelCat

/-- `_root_.HeytAlg.{u}` is Bourn-protomodular. -/
theorem isBournProtomodular : IsBournProtomodular _root_.HeytAlg.{u} :=
  IsBournProtomodular.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.isBournProtomodular_of_satisfiesBournTerms
      heytVariety_satisfiesBournTerms)

/-- `_root_.HeytAlg.{u}` is Barr-exact. -/
theorem isBarrExact : IsBarrExact _root_.HeytAlg.{u} :=
  IsBarrExact.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.ModelCat.isBarrExact heytVariety)

/-- `_root_.HeytAlg.{u}` is ideally exact. -/
theorem isIdeallyExact : IsIdeallyExact _root_.HeytAlg.{u} :=
  IsIdeallyExact.ofEquivalence equivModelCat
    (Variety.ModelCat.isIdeallyExact_of_satisfiesBournTerms
      heytVariety heytVariety_satisfiesBournTerms ⟨hBot⟩)

/-- A morphism in `_root_.HeytAlg.{u}` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_iff_surjective {A B : _root_.HeytAlg.{u}} (f : A ⟶ B) :
    IsRegularEpi f ↔ Function.Surjective f := by
  rw [← isRegularEpi_map_iff_of_equivalence equivModelCat f,
    Quasivariety.ModelCat.isRegularEpi_iff_surjective]
  exact ⟨fun h y ↦ h y, fun h y ↦ h y⟩

/-- In `_root_.HeytAlg.{u}`, `terminal.from (⊥_ _root_.HeytAlg.{u})` is a regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal :
    IsRegularEpi (terminal.from (⊥_ _root_.HeytAlg.{u})) :=
  isIdeallyExact.isRegularEpi_initial_to_terminal initialIsInitial terminalIsTerminal _

/-- Regular quotients of the initial object form a zero subcategory of `_root_.HeytAlg.{u}`. -/
scoped instance isZeroSubcategory_regularQuotientsOfInitial :
    IsZeroSubcategory (regularQuotientsOfInitial _root_.HeytAlg.{u}) :=
  Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial

/-- Definitional Heyting algebra structure on `ULift.{u} Bool`. -/
@[instance_reducible]
def uliftHeytAlg : HeytingAlgebra (ULift.{u} Bool) :=
  let _ : BooleanAlgebra (ULift.{u} Bool) := BoolAlg.uliftBoolAlg
  inferInstance

/-- The two-element Heyting algebra `@_root_.HeytAlg.of (ULift.{u} Bool) uliftHeytAlg` is initial
in `_root_.HeytAlg.{u}`. -/
def isInitialULiftBool : IsInitial (@_root_.HeytAlg.of (ULift.{u} Bool) uliftHeytAlg) :=
  let _ : HeytingAlgebra (ULift.{u} Bool) := uliftHeytAlg
  IsInitial.ofUnique (h := fun H ↦
    ⟨⟨@_root_.HeytAlg.ofHom (ULift.{u} Bool) H uliftHeytAlg H.str
      { toFun := fun b ↦ if b.down then ⊤ else ⊥
        map_sup' := fun x y ↦ by
          rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
          · exact (sup_idem (a := (⊥ : H))).symm
          · exact (bot_sup_eq (a := (⊤ : H))).symm
          · exact (sup_bot_eq (a := (⊤ : H))).symm
          · exact (sup_idem (a := (⊤ : H))).symm
        map_inf' := fun x y ↦ by
          rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
          · exact (inf_idem (a := (⊥ : H))).symm
          · exact (bot_inf_eq (a := (⊤ : H))).symm
          · exact (inf_bot_eq (a := (⊤ : H))).symm
          · exact (inf_idem (a := (⊤ : H))).symm
        map_bot' := rfl
        map_himp' := fun x y ↦ by
          rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
          · change (⊤ : H) = ⊥ ⇨ ⊥; exact Eq.symm himp_self
          · change (⊤ : H) = ⊥ ⇨ ⊤; exact Eq.symm himp_top
          · change (⊥ : H) = ⊤ ⇨ ⊥; exact Eq.symm top_himp
          · change (⊤ : H) = ⊤ ⇨ ⊤; exact Eq.symm himp_self }⟩,
     fun g ↦ by
      ext b
      rcases b with ⟨_ | _⟩
      · exact g.hom.map_bot'
      · change g.hom (ULift.up true) = (⊤ : H)
        have h1 : (ULift.up true : ULift.{u} Bool) = (⊥ ⇨ ⊥) := by decide
        rw [h1, map_himp, map_bot, himp_self]⟩)

/-- `_root_.HeytAlg.of PUnit.{u + 1}` is terminal in `_root_.HeytAlg.{u}`. -/
def isTerminalPUnit : IsTerminal (_root_.HeytAlg.of PUnit.{u + 1}) :=
  IsTerminal.ofUnique (h := fun A ↦
    ⟨⟨_root_.HeytAlg.ofHom
      { toFun := fun _ ↦ PUnit.unit
        map_sup' := fun _ _ ↦ rfl
        map_inf' := fun _ _ ↦ rfl
        map_bot' := rfl
        map_himp' := fun _ _ ↦ rfl }⟩,
      fun _ ↦ by ext⟩)

/-- In `_root_.HeytAlg.{u}`, the zero subcategory `regularQuotientsOfInitial _root_.HeytAlg.{u}`
consists precisely of the objects isomorphic to the initial object `0` or the terminal object
`1`. -/
theorem mem_regularQuotientsOfInitial_iff (Z : _root_.HeytAlg.{u}) :
    regularQuotientsOfInitial _root_.HeytAlg.{u} Z ↔
      Nonempty (Z ≅ ⊥_ _root_.HeytAlg.{u}) ∨ Nonempty (Z ≅ ⊤_ _root_.HeytAlg.{u}) := by
  let _ : HeytingAlgebra (ULift.{u} Bool) := uliftHeytAlg
  let B2 : _root_.HeytAlg.{u} := @_root_.HeytAlg.of (ULift.{u} Bool) uliftHeytAlg
  let eI : B2 ≅ ⊥_ _root_.HeytAlg.{u} := isInitialULiftBool.uniqueUpToIso initialIsInitial
  let eT : _root_.HeytAlg.of PUnit.{u + 1} ≅ ⊤_ _root_.HeytAlg.{u} :=
    isTerminalPUnit.uniqueUpToIso terminalIsTerminal
  have htop_hom : (eI.hom ≫ initial.to Z).hom (ULift.up true) = ⊤ := by
    have h1 : (ULift.up true : ULift.{u} Bool) = (⊥ ⇨ ⊥) := by decide
    rw [h1]
    exact ((eI.hom ≫ initial.to Z).hom.map_himp' ⊥ ⊥).trans himp_self
  constructor
  · intro hZ
    rw [regularQuotientsOfInitial_iff] at hZ
    have hsurj : Function.Surjective (eI.hom ≫ initial.to Z) := by
      have : IsRegularEpi (eI.hom ≫ initial.to Z) :=
        ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk eI.symm (Iso.refl Z) (by simp))
          (IsRegularEpi.getStruct (initial.to Z))⟩⟩
      exact (isRegularEpi_iff_surjective _).mp this
    by_cases hbot : (⊥ : Z) = ⊤
    · right
      have hsub : Subsingleton Z := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hsurj x
        obtain ⟨b, rfl⟩ := hsurj y
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exact (eI.hom ≫ initial.to Z).hom.map_bot'.trans (hbot.trans htop_hom.symm)
        · exact htop_hom.trans (hbot.symm.trans (eI.hom ≫ initial.to Z).hom.map_bot'.symm)
        · rfl⟩
      let iso : Z ≅ _root_.HeytAlg.of PUnit.{u + 1} :=
        ⟨_root_.HeytAlg.ofHom
          { toFun := fun _ ↦ PUnit.unit
            map_sup' := fun _ _ ↦ rfl
            map_inf' := fun _ _ ↦ rfl
            map_bot' := rfl
            map_himp' := fun _ _ ↦ rfl },
         _root_.HeytAlg.ofHom
          { toFun := fun _ ↦ ⊥
            map_sup' := fun _ _ ↦ by simp
            map_inf' := fun _ _ ↦ by simp
            map_bot' := rfl
            map_himp' := fun _ _ ↦ Subsingleton.elim _ _ },
         by ext x; exact Subsingleton.elim _ _, by ext⟩
      exact ⟨iso ≪≫ eT⟩
    · left
      have hinj : Function.Injective (eI.hom ≫ initial.to Z) := by
        intro a b hab
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exfalso; apply hbot
          calc
            (⊥ : Z) = (eI.hom ≫ initial.to Z) (ULift.up false) :=
              ((eI.hom ≫ initial.to Z).hom.map_bot').symm
            _ = (eI.hom ≫ initial.to Z) (ULift.up true) := hab
            _ = ⊤ := htop_hom
        · exfalso; apply hbot
          calc
            (⊥ : Z) = (eI.hom ≫ initial.to Z) (ULift.up false) :=
              ((eI.hom ≫ initial.to Z).hom.map_bot').symm
            _ = (eI.hom ≫ initial.to Z) (ULift.up true) := hab.symm
            _ = ⊤ := htop_hom
        · rfl
      let eqv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
      let iso : B2 ≅ Z :=
        _root_.HeytAlg.Iso.mk
          { toFun := eqv
            invFun := eqv.symm
            left_inv := eqv.left_inv
            right_inv := eqv.right_inv
            map_rel_iff' := fun {a b} ↦ by
              dsimp only [eqv]
              rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
              · simp
              · have hbot_eq : (eI.hom ≫ initial.to Z) (ULift.up false) = (⊥ : Z) :=
                  (eI.hom ≫ initial.to Z).hom.map_bot'
                change (eI.hom ≫ initial.to Z) (ULift.up false) ≤
                    (eI.hom ≫ initial.to Z) (ULift.up true) ↔ _
                rw [hbot_eq]
                exact ⟨fun _ ↦ by change false ≤ true; decide, fun _ ↦ bot_le⟩
              · have hbot_eq : (eI.hom ≫ initial.to Z) (ULift.up false) = (⊥ : Z) :=
                  (eI.hom ≫ initial.to Z).hom.map_bot'
                change (eI.hom ≫ initial.to Z) (ULift.up true) ≤
                    (eI.hom ≫ initial.to Z) (ULift.up false) ↔ _
                rw [htop_hom, hbot_eq]
                exact ⟨fun hle ↦ absurd (le_antisymm bot_le hle) hbot,
                  fun hle ↦ absurd hle (by change ¬ (true ≤ false); decide)⟩
              · simp }
      exact ⟨iso.symm ≪≫ eI⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      rw [regularQuotientsOfInitial_iff]
      have heq : initial.to Z = e.inv := initialIsInitial.hom_ext _ _
      rw [heq]; infer_instance
    · obtain ⟨e⟩ := h
      rw [regularQuotientsOfInitial_iff]
      have heq : initial.to Z = terminal.from (⊥_ _root_.HeytAlg.{u}) ≫ e.inv :=
        initialIsInitial.hom_ext _ _
      rw [heq, ← MorphismProperty.regularEpi_iff]
      exact MorphismProperty.RespectsIso.postcomp
        (MorphismProperty.regularEpi _root_.HeytAlg.{u}) e.inv
        (terminal.from (⊥_ _root_.HeytAlg.{u}))
        (by rw [MorphismProperty.regularEpi_iff]; exact isRegularEpi_initial_to_terminal)

end HeytAlg

/-! ### 2. MV-Algebras (`MVAlgCat`) -/

/-- The category of Chang's MV-algebras in universe `u`, with `MVHom` as morphisms. -/
structure MVAlgCat where
  /-- Construct a bundled `MVAlgCat` from an underlying carrier type with `[MVAlgebra]`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The MV-algebra structure on `carrier`. -/
  [mvAlgebra : MVAlgebra carrier]

attribute [instance] MVAlgCat.mvAlgebra

namespace MVAlgCat

/-- Coerce an object of `MVAlgCat` to its underlying carrier type. -/
instance : CoeSort MVAlgCat.{u} (Type u) := ⟨MVAlgCat.carrier⟩

/-- Bundled morphisms in `MVAlgCat`. -/
@[ext]
structure Hom (A B : MVAlgCat.{u}) where
  /-- Underlying MV-homomorphism. -/
  hom' : MVHom A B

/-- Category structure on `MVAlgCat`. -/
instance instCategory : Category.{u} MVAlgCat.{u} where
  Hom := Hom
  id A := ⟨MVHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance for `MVAlgCat`. -/
instance instConcreteCategory : ConcreteCategory.{u} MVAlgCat.{u} (MVHom · ·) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Unwrap an `MVAlgCat` morphism to an `MVHom`. -/
abbrev Hom.hom {A B : MVAlgCat.{u}} (f : Hom A B) : MVHom A B :=
  ConcreteCategory.hom (C := MVAlgCat.{u}) f

/-- Wrap an `MVHom` as a morphism in `MVAlgCat`. -/
abbrev ofHom {A B : Type u} [MVAlgebra A] [MVAlgebra B] (f : MVHom A B) : of A ⟶ of B :=
  ConcreteCategory.ofHom (C := MVAlgCat.{u}) f

/-- Extensionality for morphisms in `MVAlgCat`. -/
@[ext]
lemma ext {A B : MVAlgCat.{u}} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Construct an isomorphism in `MVAlgCat` from a bijective `MVHom`. -/
noncomputable def isoOfBijective {A B : MVAlgCat.{u}} (f : A ⟶ B) (hf : Function.Bijective f) :
    A ≅ B :=
  let eqv := Equiv.ofBijective f hf
  { hom := f
    inv := ofHom
      { toFun := eqv.symm
        map_mvZero' := eqv.injective (by
          change eqv (eqv.symm MVAlgebra.mvZero) = f MVAlgebra.mvZero
          rw [eqv.apply_symm_apply, f.hom.map_mvZero])
        map_mvNeg' := fun x ↦ eqv.injective (by
          change eqv (eqv.symm (MVAlgebra.mvNeg x)) = f (MVAlgebra.mvNeg (eqv.symm x))
          rw [eqv.apply_symm_apply, f.hom.map_mvNeg]
          exact congrArg MVAlgebra.mvNeg (eqv.apply_symm_apply x).symm)
        map_mvAdd' := fun x y ↦ eqv.injective (by
          change eqv (eqv.symm (MVAlgebra.mvAdd x y)) =
            f (MVAlgebra.mvAdd (eqv.symm x) (eqv.symm y))
          rw [eqv.apply_symm_apply, f.hom.map_mvAdd]
          exact congrArg₂ MVAlgebra.mvAdd
            (eqv.apply_symm_apply x).symm (eqv.apply_symm_apply y).symm) }
    hom_inv_id := ext fun x ↦ eqv.left_inv x
    inv_hom_id := ext fun x ↦ eqv.right_inv x }

open FirstOrder FirstOrder.Language

/-- Function symbols for the first-order language of MV-algebras. -/
inductive MVFunc : ℕ → Type
  /-- Constant `0`. -/ | zero : MVFunc 0
  /-- Unary negation `¬`. -/ | neg : MVFunc 1
  /-- Binary truncated addition `⊕`. -/ | add : MVFunc 2
  deriving DecidableEq

/-- First-order algebraic language of MV-algebras. -/
def mvLanguage : Language.{0, 0} :=
  ⟨MVFunc, fun _ ↦ Empty⟩
  deriving IsAlgebraic

/-- Syntactic zero constant `0` in `mvLanguage`. -/
abbrev mZero {α : Type*} : mvLanguage.Term α :=
  Term.func MVFunc.zero Fin.elim0

/-- Syntactic negation term `¬a` in `mvLanguage`. -/
abbrev mNeg {α : Type*} (a : mvLanguage.Term α) : mvLanguage.Term α :=
  Term.func MVFunc.neg ![a]

/-- Syntactic truncated addition term `a ⊕ b` in `mvLanguage`. -/
abbrev mAdd {α : Type*} (a b : mvLanguage.Term α) : mvLanguage.Term α :=
  Term.func MVFunc.add ![a, b]

/-- Syntactic truncated subtraction term `a ⊖ b := ¬(¬a ⊕ b)` in `mvLanguage`. -/
abbrev mSub {α : Type*} (a b : mvLanguage.Term α) : mvLanguage.Term α :=
  mNeg (mAdd (mNeg a) b)

/-- Enumeration of the six equational axioms defining MV-algebras. -/
inductive MVAxiom : Type
  /-- Associativity `(x ⊕ y) ⊕ z ≈ x ⊕ (y ⊕ z)`. -/ | addAssoc
  /-- Commutativity `x ⊕ y ≈ y ⊕ x`. -/ | addComm
  /-- Right identity `x ⊕ 0 ≈ x`. -/ | addZero
  /-- Double negation `¬¬x ≈ x`. -/ | negNeg
  /-- Top absorption `x ⊕ ¬0 ≈ ¬0`. -/ | addNegZero
  /-- Łukasiewicz axiom `¬(¬x ⊕ y) ⊕ y ≈ ¬(¬y ⊕ x) ⊕ x`. -/ | lukasiewicz
  deriving DecidableEq

/-- The finitary equation corresponding to each `MVAxiom`. -/
def MVAxiom.toFinEquation : MVAxiom → mvLanguage.FinEquation
  | .addAssoc => ⟨3, mAdd (mAdd (Term.var 0) (Term.var 1)) (Term.var 2),
      mAdd (Term.var 0) (mAdd (Term.var 1) (Term.var 2))⟩
  | .addComm => ⟨2, mAdd (Term.var 0) (Term.var 1), mAdd (Term.var 1) (Term.var 0)⟩
  | .addZero => ⟨1, mAdd (Term.var 0) mZero, Term.var 0⟩
  | .negNeg => ⟨1, mNeg (mNeg (Term.var 0)), Term.var 0⟩
  | .addNegZero => ⟨1, mAdd (Term.var 0) (mNeg mZero), mNeg mZero⟩
  | .lukasiewicz => ⟨2, mAdd (mNeg (mAdd (mNeg (Term.var 0)) (Term.var 1))) (Term.var 1),
      mAdd (mNeg (mAdd (mNeg (Term.var 1)) (Term.var 0))) (Term.var 0)⟩

/-- Equational variety of MV-algebras over `mvLanguage`. -/
def mvVariety : mvLanguage.Variety :=
  ⟨Set.range MVAxiom.toFinEquation⟩

/-- Definitional equality for `MVAlgCat.mvVariety`. -/
theorem mvVariety_def : mvVariety = ⟨Set.range MVAxiom.toFinEquation⟩ := rfl

/-- Canonical `mvLanguage.Structure` on any `MVAlgebra`. -/
@[instance_reducible]
def mvStructureOfMVAlgebra (A : Type u) [MVAlgebra A] : mvLanguage.Structure A where
  funMap {n} f x :=
    match n, f with
    | 0, .zero => MVAlgebra.mvZero
    | 1, .neg => MVAlgebra.mvNeg (x 0)
    | 2, .add => MVAlgebra.mvAdd (x 0) (x 1)
  RelMap r _ := Empty.elim r

@[simp]
private lemma realize_mZero {M : Type u} [mvLanguage.Structure M] {α : Type*} (v : α → M) :
    (mZero : mvLanguage.Term α).realize v =
      Structure.funMap (L := mvLanguage) MVFunc.zero Fin.elim0 := by
  simp only [mZero]
  exact congrArg (Structure.funMap (L := mvLanguage) MVFunc.zero) (Subsingleton.elim _ _)

@[simp]
private lemma realize_mNeg {M : Type u} [mvLanguage.Structure M] {α : Type*}
    (a : mvLanguage.Term α) (v : α → M) :
    (mNeg a).realize v =
      Structure.funMap (L := mvLanguage) MVFunc.neg ![a.realize v] := by
  simp only [mNeg]
  exact congrArg (Structure.funMap (L := mvLanguage) MVFunc.neg)
    (funext fun i ↦ by fin_cases i; rfl)

@[simp]
private lemma realize_mAdd {M : Type u} [mvLanguage.Structure M] {α : Type*}
    (a b : mvLanguage.Term α) (v : α → M) :
    (mAdd a b).realize v =
      Structure.funMap (L := mvLanguage) MVFunc.add ![a.realize v, b.realize v] := by
  simp only [mAdd]
  exact congrArg (Structure.funMap (L := mvLanguage) MVFunc.add)
    (funext fun i ↦ by fin_cases i <;> rfl)

/-- Every `MVAlgebra` with `mvStructureOfMVAlgebra` models `mvVariety`. -/
lemma models_mvVariety_of_mvAlgebra (A : Type u) [MVAlgebra A] :
    @Variety.Models mvLanguage mvVariety A (mvStructureOfMVAlgebra A) := by
  let _ : mvLanguage.Structure A := mvStructureOfMVAlgebra A
  rintro _ ⟨ax, rfl⟩ v
  dsimp only [MVAxiom.toFinEquation] at v ⊢
  cases ax with
  | addAssoc => exact MVAlgebra.mvAdd_assoc (v 0) (v 1) (v 2)
  | addComm => exact MVAlgebra.mvAdd_comm (v 0) (v 1)
  | addZero => exact MVAlgebra.mvAdd_zero (v 0)
  | negNeg => exact MVAlgebra.mvNeg_neg (v 0)
  | addNegZero => exact MVAlgebra.mvAdd_neg_zero (v 0)
  | lukasiewicz => exact MVAlgebra.lukasiewicz (v 0) (v 1)

/-- Extract an `MVAlgebra` instance from an `mvLanguage.Structure` modeling `mvVariety`. -/
@[instance_reducible]
def mvAlgebraOfModel (M : Type u) [mvLanguage.Structure M] (hM : mvVariety.Models M) :
    MVAlgebra M where
  mvAdd a b := Structure.funMap (L := mvLanguage) MVFunc.add ![a, b]
  mvNeg a := Structure.funMap (L := mvLanguage) MVFunc.neg ![a]
  mvZero := Structure.funMap (L := mvLanguage) MVFunc.zero Fin.elim0
  mvAdd_assoc a b c := by
    simpa [MVAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (hM MVAxiom.addAssoc.toFinEquation ⟨.addAssoc, rfl⟩) ![a, b, c]
  mvAdd_comm a b := by
    simpa [MVAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (hM MVAxiom.addComm.toFinEquation ⟨.addComm, rfl⟩) ![a, b]
  mvAdd_zero a := by
    simpa [MVAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (hM MVAxiom.addZero.toFinEquation ⟨.addZero, rfl⟩) ![a]
  mvNeg_neg a := by
    simpa [MVAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (hM MVAxiom.negNeg.toFinEquation ⟨.negNeg, rfl⟩) ![a]
  mvAdd_neg_zero a := by
    simpa [MVAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (hM MVAxiom.addNegZero.toFinEquation ⟨.addNegZero, rfl⟩) ![a]
  lukasiewicz a b := by
    simpa [MVAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (hM MVAxiom.lukasiewicz.toFinEquation ⟨.lukasiewicz, rfl⟩) ![a, b]

/-- Syntactic Bourn–Janelidze–Roque terms of arity 2 for MV-algebras:
`t₀(x, y) = x ⊖ y`, `t₁(x, y) = y ⊖ x`, and `recon(x, z₀, z₁) = (x ⊖ z₀) ⊕ z₁`. -/
def mvBournTerms : mvLanguage.BournTerms where
  arity := 2
  const _ := mZero
  bin i := match i with
    | ⟨0, _⟩ => mSub (Term.var 0) (Term.var 1)
    | ⟨1, _⟩ => mSub (Term.var 1) (Term.var 0)
  recon := mAdd (mSub (Term.var 0) (Term.var 1)) (Term.var 2)

private lemma mvVariety_satisfiesBournTerms :
    SatisfiesBournTerms mvVariety.toQuasivariety mvBournTerms := by
  intro M _ hM
  have hV : mvVariety.Models M := (mvVariety.toQuasivariety_models_iff M).mp hM
  let _ : MVAlgebra M := mvAlgebraOfModel M hV
  have hsub (a b : M) :
      Structure.funMap (L := mvLanguage) MVFunc.neg
        ![Structure.funMap (L := mvLanguage) MVFunc.add
          ![Structure.funMap (L := mvLanguage) MVFunc.neg ![a], b] ] =
        MVAlgebra.mvSub a b := by
    rw [MVAlgebra.mvSub_def, MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg]
    rfl
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases i
    · dsimp only [mvBournTerms, mSub]
      simp only [realize_mNeg, realize_mAdd, realize_mZero, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hsub]
      exact MVAlgebra.mvSub_self x
    · dsimp only [mvBournTerms, mSub]
      simp only [realize_mNeg, realize_mAdd, realize_mZero, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hsub]
      exact MVAlgebra.mvSub_self x
  · let f : Fin 2 → M := fun i ↦ (mvBournTerms.bin i).realize ![x, y]
    have hf0 : f 0 = MVAlgebra.mvSub x y := by
      dsimp only [f, mvBournTerms, mSub]
      simp only [realize_mNeg, realize_mAdd, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hsub x y
    have hf1 : f 1 = MVAlgebra.mvSub y x := by
      dsimp only [f, mvBournTerms, mSub]
      simp only [realize_mNeg, realize_mAdd, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hsub y x
    have h0 : (Fin.cons x f : Fin 3 → M) 0 = x := rfl
    have h1 : (Fin.cons x f : Fin 3 → M) 1 = f 0 := rfl
    have h2 : (Fin.cons x f : Fin 3 → M) 2 = f 1 := rfl
    change (mvBournTerms.recon).realize (Fin.cons x f) = y
    dsimp only [mvBournTerms, mSub]
    simp only [realize_mAdd, realize_mNeg, Term.realize_var]
    rw [h0, h1, h2, hf0, hf1, hsub x (MVAlgebra.mvSub x y)]
    change MVAlgebra.mvAdd (MVAlgebra.mvSub x (MVAlgebra.mvSub x y)) (MVAlgebra.mvSub y x) = y
    have hneg_sub (a b : M) : MVAlgebra.mvNeg (MVAlgebra.mvSub a b) = MVAlgebra.mvImp a b := by
      rw [MVAlgebra.mvSub_def, MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg,
        MVAlgebra.mvImp_def]
    have hinf (a b : M) : MVAlgebra.mvSub a (MVAlgebra.mvSub a b) = MVAlgebra.mvInf a b := by
      rw [MVAlgebra.mvSub_def, hneg_sub, ← MVAlgebra.mvInf_eq_mvMul_mvImp]
    have hsub_eq (a b : M) :
        MVAlgebra.mvSub a b = MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) b) := by
      rw [MVAlgebra.mvSub_def, MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg]
    rw [hinf x y, MVAlgebra.mvInf_comm, ← hinf y x, hsub_eq y (MVAlgebra.mvSub y x),
      ← MVAlgebra.mvSup_def, MVAlgebra.mvSup_comm]
    have hle : MVAlgebra.mvLe (MVAlgebra.mvSub y x) y := by
      rw [MVAlgebra.mvSub_def]
      exact MVAlgebra.mvLe_trans
        (MVAlgebra.mvMul_mono (MVAlgebra.mvLe_refl y) (MVAlgebra.mvLe_one _))
        (by rw [MVAlgebra.mvMul_one]; exact MVAlgebra.mvLe_refl y)
    exact MVAlgebra.mvSup_eq_right_of_mvLe hle

/-- Identity `mvLanguage` equivalence between `mvStructureOfMVAlgebra M` (via `mvAlgebraOfModel`)
and the original `mvLanguage.Structure M`. -/
def mvModelEquivSelf (M : Type u) [sM : mvLanguage.Structure M] (hM : mvVariety.Models M) :
    @Language.Equiv mvLanguage M M
      (@mvStructureOfMVAlgebra M (mvAlgebraOfModel M hM)) sM :=
  let _ : MVAlgebra M := mvAlgebraOfModel M hM
  @Language.Equiv.mk mvLanguage M M
    (@mvStructureOfMVAlgebra M (mvAlgebraOfModel M hM)) sM
    (Equiv.refl M)
    (fun {n} (op : mvLanguage.Functions n) x ↦
      match n, op with
      | _, .zero => by
        change sM.funMap (MVFunc.zero : mvLanguage.Functions 0) Fin.elim0 =
          sM.funMap (MVFunc.zero : mvLanguage.Functions 0) (id ∘ x)
        exact congrArg (sM.funMap (MVFunc.zero : mvLanguage.Functions 0))
          (Subsingleton.elim Fin.elim0 (id ∘ x))
      | _, .neg => by
        change sM.funMap (MVFunc.neg : mvLanguage.Functions 1) ![x 0] =
          sM.funMap (MVFunc.neg : mvLanguage.Functions 1) (id ∘ x)
        exact congrArg (sM.funMap (MVFunc.neg : mvLanguage.Functions 1))
          (funext fun i ↦ by fin_cases i; rfl)
      | _, .add => by
        change sM.funMap (MVFunc.add : mvLanguage.Functions 2) ![x 0, x 1] =
          sM.funMap (MVFunc.add : mvLanguage.Functions 2) (id ∘ x)
        exact congrArg (sM.funMap (MVFunc.add : mvLanguage.Functions 2))
          (funext fun i ↦ by fin_cases i <;> rfl))
    (fun r _ ↦ Empty.elim r)

/-- Categorical equivalence `MVAlgCat.{u} ≌ Variety.ModelCat.{0, 0, u} mvVariety`. -/
def equivModelCat :
    MVAlgCat.{u} ≌ Variety.ModelCat.{0, 0, u} mvVariety where
  functor :=
    { obj := fun A ↦
        let _ : mvLanguage.Structure A := mvStructureOfMVAlgebra A
        Quasivariety.ModelCat.of mvVariety.toQuasivariety A
          ((mvVariety.toQuasivariety_models_iff A).mpr (models_mvVariety_of_mvAlgebra A))
      map := fun {A B} f ↦ Quasivariety.ModelCat.ofHom
        (A := let _ : mvLanguage.Structure A := mvStructureOfMVAlgebra A
          Quasivariety.ModelCat.of mvVariety.toQuasivariety A
            ((mvVariety.toQuasivariety_models_iff A).mpr (models_mvVariety_of_mvAlgebra A)))
        (B := let _ : mvLanguage.Structure B := mvStructureOfMVAlgebra B
          Quasivariety.ModelCat.of mvVariety.toQuasivariety B
            ((mvVariety.toQuasivariety_models_iff B).mpr (models_mvVariety_of_mvAlgebra B)))
        { toFun := f.hom
          map_fun' := fun {n} op x ↦ by
            cases op with
            | zero => exact f.hom.map_mvZero
            | neg => exact f.hom.map_mvNeg (x 0)
            | add => exact f.hom.map_mvAdd (x 0) (x 1)
          map_rel' := fun r _ ↦ Empty.elim r }
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun M ↦ @MVAlgCat.of M (mvAlgebraOfModel M M.models_variety)
      map := fun {M N} f ↦
        let _ : MVAlgebra M := mvAlgebraOfModel M M.models_variety
        let _ : MVAlgebra N := mvAlgebraOfModel N N.models_variety
        @MVAlgCat.ofHom M N _ _
          { toFun := f.hom
            map_mvZero' :=
              (f.hom.map_fun (MVFunc.zero : mvLanguage.Functions 0) Fin.elim0).trans
                (congrArg (N.str.funMap (MVFunc.zero : mvLanguage.Functions 0))
                  (Subsingleton.elim _ _))
            map_mvNeg' := fun x ↦
              (f.hom.map_fun (MVFunc.neg : mvLanguage.Functions 1) ![x]).trans
                (congrArg (N.str.funMap (MVFunc.neg : mvLanguage.Functions 1))
                  (funext fun i ↦ by fin_cases i; rfl))
            map_mvAdd' := fun x y ↦
              (f.hom.map_fun (MVFunc.add : mvLanguage.Functions 2) ![x, y]).trans
                (congrArg (N.str.funMap (MVFunc.add : mvLanguage.Functions 2))
                  (funext fun i ↦ by fin_cases i <;> rfl)) }
      map_id := fun M ↦ by
        let _ : MVAlgebra M := mvAlgebraOfModel M M.models_variety
        exact MVAlgCat.ext fun _ ↦ rfl
      map_comp := fun {M _ K} _ _ ↦ by
        let _ : MVAlgebra M := mvAlgebraOfModel M M.models_variety
        let _ : MVAlgebra K := mvAlgebraOfModel K K.models_variety
        exact MVAlgCat.ext fun _ ↦ rfl }
  unitIso := NatIso.ofComponents
    (fun A ↦
      let _ : mvLanguage.Structure A := mvStructureOfMVAlgebra A
      let inst' : MVAlgebra A := mvAlgebraOfModel A (models_mvVariety_of_mvAlgebra A)
      ⟨@ofHom A.carrier A.carrier A.mvAlgebra inst' ⟨id, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
       @ofHom A.carrier A.carrier inst' A.mvAlgebra ⟨id, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
       @ext A (@MVAlgCat.of A A.mvAlgebra) _ _ (fun _ ↦ rfl),
       @ext (@MVAlgCat.of A inst') (@MVAlgCat.of A inst') _ _ (fun _ ↦ rfl)⟩)
    (fun _ ↦ MVAlgCat.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun M ↦ Quasivariety.ModelCat.isoOfEquiv (mvModelEquivSelf M M.models_variety))
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- `MVAlgCat.{u}` has finite limits. -/
noncomputable instance instHasFiniteLimits : HasFiniteLimits MVAlgCat.{u} :=
  ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence equivModelCat.functor⟩

/-- `MVAlgCat.{u}` has finite coproducts. -/
noncomputable instance instHasFiniteCoproducts : HasFiniteCoproducts MVAlgCat.{u} :=
  ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence equivModelCat.functor⟩

/-- `MVAlgCat.{u}` has coequalizers. -/
noncomputable instance instHasCoequalizers : HasCoequalizers MVAlgCat.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence equivModelCat.functor

/-- `MVAlgCat.{u}` is a regular category. -/
noncomputable instance instRegular : Regular MVAlgCat.{u} :=
  Regular.ofEquivalence equivModelCat

/-- `MVAlgCat.{u}` is Bourn-protomodular. -/
theorem isBournProtomodular : IsBournProtomodular MVAlgCat.{u} :=
  IsBournProtomodular.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.isBournProtomodular_of_satisfiesBournTerms
      mvVariety_satisfiesBournTerms)

/-- `MVAlgCat.{u}` is Barr-exact. -/
theorem isBarrExact : IsBarrExact MVAlgCat.{u} :=
  IsBarrExact.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.ModelCat.isBarrExact mvVariety)

/-- `MVAlgCat.{u}` is ideally exact. -/
theorem isIdeallyExact : IsIdeallyExact MVAlgCat.{u} :=
  IsIdeallyExact.ofEquivalence equivModelCat
    (Variety.ModelCat.isIdeallyExact_of_satisfiesBournTerms
      mvVariety mvVariety_satisfiesBournTerms ⟨mZero⟩)

/-- A morphism in `MVAlgCat.{u}` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_iff_surjective {A B : MVAlgCat.{u}} (f : A ⟶ B) :
    IsRegularEpi f ↔ Function.Surjective f := by
  rw [← isRegularEpi_map_iff_of_equivalence equivModelCat f,
    Quasivariety.ModelCat.isRegularEpi_iff_surjective]
  exact ⟨fun h y ↦ h y, fun h y ↦ h y⟩

/-- In `MVAlgCat.{u}`, `terminal.from (⊥_ MVAlgCat.{u})` is a regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal :
    IsRegularEpi (terminal.from (⊥_ MVAlgCat.{u})) :=
  isIdeallyExact.isRegularEpi_initial_to_terminal initialIsInitial terminalIsTerminal _

/-- Regular quotients of the initial object form a zero subcategory of `MVAlgCat.{u}`. -/
instance isZeroSubcategory_regularQuotientsOfInitial :
    IsZeroSubcategory (regularQuotientsOfInitial MVAlgCat.{u}) :=
  Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial

/-- Definitional two-element MV-algebra structure on `ULift.{u} Bool`. -/
@[instance_reducible]
def uliftMVAlg : MVAlgebra (ULift.{u} Bool) where
  mvAdd x y := ULift.up (x.down || y.down)
  mvNeg x := ULift.up (!x.down)
  mvZero := ULift.up false
  mvAdd_assoc x y z := by cases x; cases y; cases z; simp [Bool.or_assoc]
  mvAdd_comm x y := by cases x; cases y; simp [Bool.or_comm]
  mvAdd_zero x := by cases x; simp
  mvNeg_neg x := by cases x; simp
  mvAdd_neg_zero x := by cases x; simp
  lukasiewicz x y := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rfl

/-- Trivial one-element MV-algebra structure on `PUnit.{u + 1}`. -/
@[instance_reducible]
def punitMVAlg : MVAlgebra PUnit.{u + 1} where
  mvAdd _ _ := PUnit.unit
  mvNeg _ := PUnit.unit
  mvZero := PUnit.unit
  mvAdd_assoc _ _ _ := rfl
  mvAdd_comm _ _ := rfl
  mvAdd_zero _ := rfl
  mvNeg_neg _ := rfl
  mvAdd_neg_zero _ := rfl
  lukasiewicz _ _ := rfl

/-- The two-element MV-algebra `@MVAlgCat.of (ULift.{u} Bool) uliftMVAlg` is initial in
`MVAlgCat.{u}`. -/
def isInitialULiftBool : IsInitial (@MVAlgCat.of (ULift.{u} Bool) uliftMVAlg) :=
  let _ : MVAlgebra (ULift.{u} Bool) := uliftMVAlg
  IsInitial.ofUnique (h := fun A ↦
    ⟨⟨@ofHom (ULift.{u} Bool) A uliftMVAlg A.mvAlgebra
      { toFun := fun b ↦ if b.down then MVAlgebra.mvOne else MVAlgebra.mvZero
        map_mvZero' := rfl
        map_mvNeg' := fun x ↦ by
          rcases x with ⟨_ | _⟩
          · exact MVAlgebra.mvOne_def
          · exact MVAlgebra.mvNeg_one.symm
        map_mvAdd' := fun x y ↦ by
          rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
          · exact (MVAlgebra.mvAdd_zero MVAlgebra.mvZero).symm
          · exact (MVAlgebra.zero_mvAdd MVAlgebra.mvOne).symm
          · exact (MVAlgebra.mvAdd_zero MVAlgebra.mvOne).symm
          · exact (MVAlgebra.mvAdd_one MVAlgebra.mvOne).symm }⟩,
     fun g ↦ by
      ext b
      rcases b with ⟨_ | _⟩
      · exact g.hom.map_mvZero
      · change g.hom (MVAlgebra.mvNeg (MVAlgebra.mvZero : ULift.{u} Bool)) = MVAlgebra.mvOne
        rw [g.hom.map_mvNeg, g.hom.map_mvZero, ← MVAlgebra.mvOne_def]⟩)

/-- `@MVAlgCat.of PUnit.{u + 1} punitMVAlg` is terminal in `MVAlgCat.{u}`. -/
def isTerminalPUnit : IsTerminal (@MVAlgCat.of PUnit.{u + 1} punitMVAlg) :=
  let _ : MVAlgebra PUnit.{u + 1} := punitMVAlg
  IsTerminal.ofUnique (h := fun A ↦
    ⟨⟨@ofHom A PUnit.{u + 1} A.mvAlgebra punitMVAlg
      ⟨fun _ ↦ PUnit.unit, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩,
      fun _ ↦ ext fun _ ↦ rfl⟩)

/-- In `MVAlgCat.{u}`, the zero subcategory `regularQuotientsOfInitial MVAlgCat.{u}` consists
precisely of the objects isomorphic to the initial object `0` or the terminal object `1`. -/
theorem mem_regularQuotientsOfInitial_iff (Z : MVAlgCat.{u}) :
    regularQuotientsOfInitial MVAlgCat.{u} Z ↔
      Nonempty (Z ≅ ⊥_ MVAlgCat.{u}) ∨ Nonempty (Z ≅ ⊤_ MVAlgCat.{u}) := by
  let _ : MVAlgebra (ULift.{u} Bool) := uliftMVAlg
  let _ : MVAlgebra PUnit.{u + 1} := punitMVAlg
  let B2 : MVAlgCat.{u} := @MVAlgCat.of (ULift.{u} Bool) uliftMVAlg
  let P1 : MVAlgCat.{u} := @MVAlgCat.of PUnit.{u + 1} punitMVAlg
  let eI : B2 ≅ ⊥_ MVAlgCat.{u} := isInitialULiftBool.uniqueUpToIso initialIsInitial
  let eT : P1 ≅ ⊤_ MVAlgCat.{u} := isTerminalPUnit.uniqueUpToIso terminalIsTerminal
  constructor
  · intro hZ
    rw [regularQuotientsOfInitial_iff] at hZ
    have hsurj : Function.Surjective (eI.hom ≫ initial.to Z) := by
      have : IsRegularEpi (eI.hom ≫ initial.to Z) :=
        ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk eI.symm (Iso.refl Z) (by simp))
          (IsRegularEpi.getStruct (initial.to Z))⟩⟩
      exact (isRegularEpi_iff_surjective _).mp this
    by_cases hbot : (MVAlgebra.mvZero : Z) = MVAlgebra.mvOne
    · right
      have hsub : Subsingleton Z := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hsurj x
        obtain ⟨b, rfl⟩ := hsurj y
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exact (eI.hom ≫ initial.to Z).hom.map_mvZero.trans
            (hbot.trans (eI.hom ≫ initial.to Z).hom.map_mvOne.symm)
        · exact (eI.hom ≫ initial.to Z).hom.map_mvOne.trans
            (hbot.symm.trans (eI.hom ≫ initial.to Z).hom.map_mvZero.symm)
        · rfl⟩
      let iso : Z ≅ P1 :=
        ⟨@ofHom Z PUnit.{u + 1} Z.mvAlgebra punitMVAlg
          ⟨fun _ ↦ PUnit.unit, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
         @ofHom PUnit.{u + 1} Z punitMVAlg Z.mvAlgebra
          ⟨fun _ ↦ MVAlgebra.mvZero, rfl, fun _ ↦ Subsingleton.elim _ _,
           fun _ _ ↦ Subsingleton.elim _ _⟩,
         ext fun _ ↦ Subsingleton.elim _ _, ext fun _ ↦ rfl⟩
      exact ⟨iso ≪≫ eT⟩
    · left
      have hinj : Function.Injective (eI.hom ≫ initial.to Z) := by
        intro a b hab
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exfalso; apply hbot
          calc
            (MVAlgebra.mvZero : Z) = (eI.hom ≫ initial.to Z) (ULift.up false) :=
              ((eI.hom ≫ initial.to Z).hom.map_mvZero).symm
            _ = (eI.hom ≫ initial.to Z) (ULift.up true) := hab
            _ = MVAlgebra.mvOne := (eI.hom ≫ initial.to Z).hom.map_mvOne
        · exfalso; apply hbot
          calc
            (MVAlgebra.mvZero : Z) = (eI.hom ≫ initial.to Z) (ULift.up false) :=
              ((eI.hom ≫ initial.to Z).hom.map_mvZero).symm
            _ = (eI.hom ≫ initial.to Z) (ULift.up true) := hab.symm
            _ = MVAlgebra.mvOne := (eI.hom ≫ initial.to Z).hom.map_mvOne
        · rfl
      exact ⟨(isoOfBijective (eI.hom ≫ initial.to Z) ⟨hinj, hsurj⟩).symm ≪≫ eI⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      rw [regularQuotientsOfInitial_iff]
      have heq : initial.to Z = e.inv := initialIsInitial.hom_ext _ _
      rw [heq]; infer_instance
    · obtain ⟨e⟩ := h
      rw [regularQuotientsOfInitial_iff]
      have heq : initial.to Z = terminal.from (⊥_ MVAlgCat.{u}) ≫ e.inv :=
        initialIsInitial.hom_ext _ _
      rw [heq, ← MorphismProperty.regularEpi_iff]
      exact MorphismProperty.RespectsIso.postcomp (MorphismProperty.regularEpi MVAlgCat.{u}) e.inv
        (terminal.from (⊥_ MVAlgCat.{u}))
        (by rw [MorphismProperty.regularEpi_iff]; exact isRegularEpi_initial_to_terminal)

end MVAlgCat

end Papers.arxiv_2405_11038
