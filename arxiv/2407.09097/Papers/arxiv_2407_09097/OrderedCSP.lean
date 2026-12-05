module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.HomOrTractable
public import CslibFrontier.Computability.Complexity.Fagin.Ordered
import CslibFrontier.Computability.Complexity.Fagin.Ordered.Verifier
import CslibFrontier.Computability.Complexity.Fagin.Ordered.Problems

/-!
# Ordered CSP Queries, `OR` Vocabulary, and `ESO`/`NP` Membership

This module packages finite-template CSPs as canonically ordered queries (`cspOrderedQuery`),
defines the disjoint-union vocabulary `orVocabulary` for `orLang L₁ L₂`, proves that every
finite-template CSP is `ESO`-definable and belongs to `NP`, and defines `setFinset` and
`inducedOrdStruct` for canonically ordered induced substructures.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Cslib.Complexity

/-- The canonically ordered query of finite `L`-structures admitting a homomorphism to `A`. -/
def cspOrderedQuery (L : Language.{0, 0}) (A : Type*) [L.Structure A] : Ordered.Query L :=
  {M : Ordered.Structure L | InCSP L A M}

/-- Membership characterization for `cspOrderedQuery`. -/
theorem mem_cspOrderedQuery {L : Language.{0, 0}} {A : Type*} [L.Structure A]
    {M : Ordered.Structure L} :
    M ∈ cspOrderedQuery L A ↔ InCSP L A M := Iff.rfl

/-- `InCSP` is invariant under first-order structure isomorphisms. -/
theorem inCSP_iff_of_equiv {L : Language.{0, 0}} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C] (e : B ≃[L] C) :
    InCSP L A B ↔ InCSP L A C := by
  rw [inCSP_iff, inCSP_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp e.symm.toHom⟩, fun ⟨g⟩ ↦ ⟨g.comp e.toHom⟩⟩

/-- Disjoint union vocabulary for `orLang L₁ L₂` enumerating `v₁`, then `v₂`, then `OrRel.sep`. -/
def orVocabulary {L₁ L₂ : Language.{0, 0}} (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂) :
    Vocabulary (orLang L₁ L₂) where
  count := v₁.count + v₂.count + 1
  symbol :=
    { toFun := fun i ↦
        if h1 : i.val < v₁.count then
          let s := v₁.symbol ⟨i.val, h1⟩
          ⟨s.1, OrRel.left s.2⟩
        else if h2 : i.val < v₁.count + v₂.count then
          let s := v₂.symbol ⟨i.val - v₁.count, by omega⟩
          ⟨s.1, OrRel.right s.2⟩
        else
          ⟨2, OrRel.sep⟩
      invFun := fun ⟨n, R⟩ ↦
        match R with
        | .left R₁ => ⟨(v₁.symbol.symm ⟨n, R₁⟩).val, by have := (v₁.symbol.symm ⟨n, R₁⟩).2; omega⟩
        | .right R₂ =>
          ⟨v₁.count + (v₂.symbol.symm ⟨n, R₂⟩).val, by have := (v₂.symbol.symm ⟨n, R₂⟩).2; omega⟩
        | .sep => ⟨v₁.count + v₂.count, by omega⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        dsimp only
        by_cases h1 : i < v₁.count
        · rw [dite_eq_left_of_eq_true (eq_true h1)]
          apply Fin.ext
          change (v₁.symbol.symm (v₁.symbol ⟨i, h1⟩)).val = i
          rw [Equiv.symm_apply_apply]
        · rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h2 : i < v₁.count + v₂.count
          · rw [dite_eq_left_of_eq_true (eq_true h2)]
            apply Fin.ext
            change v₁.count + (v₂.symbol.symm (v₂.symbol ⟨i - v₁.count, _⟩)).val = i
            rw [Equiv.symm_apply_apply]
            dsimp only
            omega
          · rw [dite_eq_right_of_eq_false (eq_false h2)]
            apply Fin.ext
            change v₁.count + v₂.count = i
            omega
      right_inv := fun ⟨n, R⟩ ↦ by
        cases R with
        | left R₁ =>
          have h1 : (v₁.symbol.symm ⟨n, R₁⟩).val < v₁.count := (v₁.symbol.symm ⟨n, R₁⟩).2
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          change (fun s : Σ k, L₁.Relations k ↦
            (⟨s.1, OrRel.left s.2⟩ : Σ k, (orLang L₁ L₂).Relations k))
            (v₁.symbol (v₁.symbol.symm ⟨n, R₁⟩)) = ⟨n, OrRel.left R₁⟩
          rw [Equiv.apply_symm_apply]
        | right R₂ =>
          have h2 : (v₂.symbol.symm ⟨n, R₂⟩).val < v₂.count := (v₂.symbol.symm ⟨n, R₂⟩).2
          have h1 : ¬ (v₁.count + (v₂.symbol.symm ⟨n, R₂⟩).val < v₁.count) := by omega
          have h12 : v₁.count + (v₂.symbol.symm ⟨n, R₂⟩).val < v₁.count + v₂.count := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h12)]
          have hsub : (⟨v₁.count + (v₂.symbol.symm ⟨n, R₂⟩).val - v₁.count, by omega⟩ :
              Fin v₂.count) = v₂.symbol.symm ⟨n, R₂⟩ := by
            apply Fin.ext; dsimp only; omega
          change (fun s : Σ k, L₂.Relations k ↦
            (⟨s.1, OrRel.right s.2⟩ : Σ k, (orLang L₁ L₂).Relations k))
            (v₂.symbol ⟨v₁.count + (v₂.symbol.symm ⟨n, R₂⟩).val - v₁.count, _⟩) =
              ⟨n, OrRel.right R₂⟩
          rw [hsub, Equiv.apply_symm_apply]
        | sep =>
          have h1 : ¬ (v₁.count + v₂.count < v₁.count) := by omega
          have h12 : ¬ (v₁.count + v₂.count < v₁.count + v₂.count) := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h12)] }

private abbrev cspColSym (L : Language.{0, 0}) (A : Type) (a : A) :
    (L.sum (ESO.varLanguage (fun _ : A ↦ 1))).Relations 1 :=
  LHom.sumInr.onRelation ⟨a, rfl⟩

private abbrev cspRelSym (L : Language.{0, 0}) (A : Type) {r : ℕ} (R : L.Relations r) :
    (L.sum (ESO.varLanguage (fun _ : A ↦ 1))).Relations r :=
  LHom.sumInl.onRelation R

private noncomputable def cspESOMatrix {L : Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] :
    (L.sum (ESO.varLanguage (fun _ : A ↦ 1))).Sentence :=
  let _ : DecidableEq A := Classical.decEq A
  let cover : (L.sum (ESO.varLanguage (fun _ : A ↦ 1))).Sentence :=
    FO.closeAll Unit (Formula.iSup fun a : A ↦ FO.rel₁ (cspColSym L A a) ())
  let disj : (L.sum (ESO.varLanguage (fun _ : A ↦ 1))).Sentence :=
    FO.closeAll Unit
      (Formula.iInf fun a : A ↦ Formula.iInf fun b : A ↦
        if a = b then ⊤ else ∼(FO.rel₁ (cspColSym L A a) () ⊓ FO.rel₁ (cspColSym L A b) ()))
  let pres : (L.sum (ESO.varLanguage (fun _ : A ↦ 1))).Sentence :=
    Formula.iInf fun i : Fin v.count ↦
      let r := (v.symbol i).1
      let R := (v.symbol i).2
      FO.closeAll (Fin r)
        (Relations.formula (cspRelSym L A R) (fun j ↦ .var j) ⟹
          Formula.iSup fun t : Fin r → A ↦
            @ite _ (@RelMap L A _ r R t) (Classical.propDecidable _)
              (Formula.iInf fun j : Fin r ↦ FO.rel₁ (cspColSym L A (t j)) j) ⊥)
  cover ⊓ disj ⊓ pres

private noncomputable def cspESOSentence {L : Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] : ESO.Sentence L where
  Var := A
  arity _ := 1
  matrix := cspESOMatrix v A

private theorem realize_cspESOSentence {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (M : Type) [L.Structure M] :
    (cspESOSentence v A).Realize M ↔ InCSP L A M := by
  let _ : DecidableEq A := Classical.decEq A
  rw [inCSP_iff]
  change (∃ U : A → Set (Fin 1 → M),
    let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
    M ⊨ cspESOMatrix v A) ↔ Nonempty (M →[L] A)
  have hrel1 : ∀ (U : A → Set (Fin 1 → M)) (a : A) {V : Type} (x : V → M) (u : V),
      let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
      (FO.rel₁ (cspColSym L A a) u).Realize x ↔ ![x u] ∈ U a := by
    intro U a V x u
    dsimp only
    let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
    exact (FO.realize_rel₁ x (cspColSym L A a) u).trans Iff.rfl
  have hrelInl : ∀ (U : A → Set (Fin 1 → M)) {r : ℕ} (R : L.Relations r) (x : Fin r → M),
      let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
      (Relations.formula (cspRelSym L A R) (fun j ↦ .var j)).Realize x ↔
        @RelMap L M _ r R x := by
    intro U r R x
    dsimp only
    let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
    exact (Formula.realize_rel (R := cspRelSym L A R)
      (ts := fun j ↦ .var j) (v := x)).trans Iff.rfl
  constructor
  · rintro ⟨U, hU⟩
    let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
    rw [cspESOMatrix, Sentence.Realize, Formula.realize_inf, Formula.realize_inf] at hU
    rcases hU with ⟨⟨hcov, hdisj⟩, hpres⟩
    have hcov' : ∀ x : M, ∃ a : A, ![x] ∈ U a := fun x ↦ by
      have h1 : (FO.closeAll Unit _).Realize M := hcov
      rw [FO.realize_closeAll] at h1
      obtain ⟨a, ha⟩ := Formula.realize_iSup.mp (h1 (fun _ ↦ x))
      exact ⟨a, (hrel1 U a (fun _ ↦ x) ()).mp ha⟩
    choose f hf using hcov'
    have huniq : ∀ x a, ![x] ∈ U a → f x = a := by
      intro x a ha
      by_contra hne
      have h1 : (FO.closeAll Unit _).Realize M := hdisj
      rw [FO.realize_closeAll] at h1
      have hd := Formula.realize_iInf.mp (Formula.realize_iInf.mp (h1 (fun _ ↦ x)) (f x)) a
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hd
      simp only [Formula.realize_not, Formula.realize_inf] at hd
      exact hd ⟨(hrel1 U (f x) (fun _ ↦ x) ()).mpr (hf x), (hrel1 U a (fun _ ↦ x) ()).mpr ha⟩
    have hpres' : ∀ i : Fin v.count, ∀ (x : Fin (v.symbol i).1 → M),
        @RelMap L M _ (v.symbol i).1 (v.symbol i).2 x →
          ∃ t : Fin (v.symbol i).1 → A,
            @RelMap L A _ (v.symbol i).1 (v.symbol i).2 t ∧ ∀ j, ![x j] ∈ U (t j) := by
      intro i x hx
      have hi := Formula.realize_iInf.mp hpres i
      change (FO.closeAll _ _).Realize M at hi
      rw [FO.realize_closeAll] at hi
      have hxi := Formula.realize_imp.mp (hi x)
      obtain ⟨t, ht⟩ := Formula.realize_iSup.mp (hxi ((hrelInl U (v.symbol i).2 x).mpr hx))
      let _ : Decidable (@RelMap L A _ (v.symbol i).1 (v.symbol i).2 t) := Classical.propDecidable _
      by_cases hAt : @RelMap L A _ (v.symbol i).1 (v.symbol i).2 t
      · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd hAt h)]
          at ht
        refine ⟨t, hAt, fun j ↦ (hrel1 U (t j) x j).mp (Formula.realize_iInf.mp ht j)⟩
      · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd h hAt)]
          at ht
        exact False.elim ht
    refine ⟨{ toFun := f, map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := ?_ }⟩
    intro r R x hx
    let i := v.symbol.symm ⟨r, R⟩
    have hi : v.symbol i = ⟨r, R⟩ := v.symbol.apply_symm_apply ⟨r, R⟩
    suffices ∀ (s : Σ k, L.Relations k) (hs : v.symbol i = s) (y : Fin s.1 → M),
        @RelMap L M _ s.1 s.2 y → @RelMap L A _ s.1 s.2 (f ∘ y) from this ⟨r, R⟩ hi x hx
    rintro s rfl y hy
    obtain ⟨t, hAt, htU⟩ := hpres' i y hy
    have hfy : f ∘ y = t := funext fun j ↦ huniq (y j) (t j) (htU j)
    rwa [hfy]
  · rintro ⟨f⟩
    let U : A → Set (Fin 1 → M) := fun a ↦ {x : Fin 1 → M | f (x 0) = a}
    refine ⟨U, ?_⟩
    let _ := ESO.varLanguage.structure (arity := fun _ : A ↦ 1) U
    rw [cspESOMatrix, Sentence.Realize, Formula.realize_inf, Formula.realize_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (FO.closeAll Unit _).Realize M
      rw [FO.realize_closeAll]
      intro x
      rw [Formula.realize_iSup]
      exact ⟨f (x ()), (hrel1 U (f (x ())) x ()).mpr rfl⟩
    · change (FO.closeAll Unit _).Realize M
      rw [FO.realize_closeAll]
      intro x
      rw [Formula.realize_iInf]; intro a
      rw [Formula.realize_iInf]; intro b
      split_ifs with hab
      · simp
      · simp only [Formula.realize_not, Formula.realize_inf]
        rintro ⟨ha, hb⟩
        have ha' : f (x ()) = a := (hrel1 U a x ()).mp ha
        have hb' : f (x ()) = b := (hrel1 U b x ()).mp hb
        exact hab (ha'.symm.trans hb')
    · rw [Formula.realize_iInf]
      intro i
      change (FO.closeAll _ _).Realize M
      rw [FO.realize_closeAll]
      intro x
      rw [Formula.realize_imp]
      intro hx
      rw [Formula.realize_iSup]
      refine ⟨f ∘ x, ?_⟩
      have hfx : @RelMap L A _ (v.symbol i).1 (v.symbol i).2 (f ∘ x) :=
        f.map_rel' (v.symbol i).2 x ((hrelInl U (v.symbol i).2 x).mp hx)
      rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd hfx h),
        Formula.realize_iInf]
      intro j
      exact (hrel1 U (f (x j)) x j).mpr rfl

/-- Every finite-template CSP over a finite relational vocabulary is `ESO`-definable. -/
theorem cspOrderedQuery_esoDefinable {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A : Type) [Finite A] [L.Structure A] :
    Ordered.ESODefinable (cspOrderedQuery L A) := by
  let _ : Fintype A := Fintype.ofFinite A
  refine ⟨(cspESOSentence v A).mapLanguage (LHom.sumInl : L →ᴸ Ordered.language L), fun M ↦ ?_⟩
  rw [ESO.Sentence.realize_mapLanguage, realize_cspESOSentence]
  rfl

/-- Every finite-template CSP over a finite relational vocabulary belongs to `NP`. -/
theorem cspOrderedQuery_mem_NP {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A : Type) [Finite A] [L.Structure A] :
    (cspOrderedQuery L A).encodedLanguage v ∈ NP encStructure :=
  (cspOrderedQuery_esoDefinable v A).encodedLanguage_mem_NP v

/-- Classical `Finset` corresponding to a set `S ⊆ α` on a `Fintype α`. -/
noncomputable def setFinset {α : Type*} [Fintype α] (S : Set α) : Finset α :=
  @Finset.filter α (· ∈ S) (Classical.decPred _) Finset.univ

/-- Membership in `setFinset S` is equivalent to membership in `S`. -/
@[simp]
theorem mem_setFinset {α : Type*} [Fintype α] {S : Set α} {x : α} :
    x ∈ setFinset S ↔ x ∈ S := by
  simp [setFinset]

/-- Canonically ordered `L_tgt`-structure induced on a subset `S ⊆ M` of cardinality `≥ 2` along
a language homomorphism `g : L_tgt →ᴸ L_src`. -/
@[expose]
def inducedOrdStruct {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src) (M : Ordered.Structure L_src) (S : Finset M) (hS : 2 ≤ S.card) :
    Ordered.Structure L_tgt where
  size := S.card
  size_ge_two := hS
  input :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun R t ↦
        RelMap (M := M) (g.onRelation R) (fun j ↦ (S.orderIsoOfFin rfl (t j)).val) }

end Papers.arxiv_2407_09097
