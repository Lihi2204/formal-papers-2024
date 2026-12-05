module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Penza, Anna B. Romanowska, "Mal'tsev
   products of varieties, II", arXiv:2404.08843, https://arxiv.org/abs/2404.08843, DOI:
   https://doi.org/10.1007/s00012-022-00777-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08843.TermIdempotent

import TauCeti.ModelTheory.Term.Substitution

/-!
# Purely Polarized Varieties and Zero Terms (Section 6 of `arXiv:2404.08843`)

This module formalizes Section 6 (through Proposition `P:zeroterm`) of Penza and Romanowska,
*"Mal'tsev products of varieties, II"* (`arXiv:2404.08843`), together with two Case-1 errata
disproofs and their sharp repairs:

- **Polarized and purely polarized varieties**: `IsPolarTerm`, `IsPolarized`, `IsPurelyPolarized`,
  `IsPolarEquation`, uniqueness of idempotent elements (`isIdempotentElem_unique_of_isPolarized`),
  congruence subuniverse class characterization (`IsPolarTerm.isSubuniverse_equivClass_iff`,
  `IsPolarized.isSubuniverse_equivClass_iff`), and constancy/equivalence of term idempotents.
- **Independence examples**: `constAlgVariety_isPurelyPolarized`, `grpBinInvPolarVariety`
  (polarized, not term idempotent), and `rsVariety_not_isPolarized` (term idempotent, not
  polarized).
- **Propositions `P:ppident` and Corollary `C:polaridentities`**:
  `IsPurelyPolarized.entails_iff_entails_polar` and
  `isPurelyPolarized_iff_forall_isPolarEquation`.
- **Erratum 1 ($\mathcal{C}_k$ semigroup vs magma varieties)**: disproof of pure polarization for
  `ckSemigroupVariety k` when `k ≥ 4`, and repairs for `k = 2, 3` and for `ckMagmaVariety k` for
  all `2 ≤ k`.
- **Zero terms, Erratum 2 (`\eqref{E:zerot}`), and Proposition `P:zeroterm`**: `IsZeroTerm`,
  `IsZeroTerm.isPolarTerm`, plural-type constancy (`isConstantTerm_of_zeroEq_of_isPlural`),
  disproof `zerot_false_of_unused_var` for unused variables, sharp repair
  `IsZeroTerm.entails_subst_var`, and `isZeroTerm_tfae_of_isPolarized`.
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Congruence (equivClass)

namespace Papers.arxiv_2404_08843

/-! ### Polarized and Purely Polarized Varieties -/

section PolarizedDefs

variable {L : Language.{u, v}}

/-- A unary term `p : L.Term (Fin 1)` is a *polar term* of a variety `V` if it is both a
constant term and a term idempotent of `V` (`Maltsev_II.tex:567-568`). -/
def IsPolarTerm (V : L.Variety) (p : L.Term (Fin 1)) : Prop :=
  V.IsConstantTerm p ∧ V.IsTermIdempotent p

/-- Definitional equality for `IsPolarTerm`. -/
theorem isPolarTerm_def (V : L.Variety) (p : L.Term (Fin 1)) :
    IsPolarTerm V p = (V.IsConstantTerm p ∧ V.IsTermIdempotent p) := by rfl

/-- Unfolding characterization of `IsPolarTerm`. -/
@[simp, grind =] theorem isPolarTerm_iff {V : L.Variety} {p : L.Term (Fin 1)} :
    IsPolarTerm V p ↔ V.IsConstantTerm p ∧ V.IsTermIdempotent p := by rfl

/-- A variety `V` is *polarized* if it admits a polar term (`Maltsev_II.tex:567-568`). -/
def IsPolarized (V : L.Variety) : Prop :=
  ∃ p : L.Term (Fin 1), IsPolarTerm V p

/-- Definitional equality for `IsPolarized`. -/
theorem isPolarized_def (V : L.Variety) :
    IsPolarized V = ∃ p : L.Term (Fin 1), IsPolarTerm V p := by rfl

/-- Unfolding characterization of `IsPolarized`. -/
@[simp, grind =] theorem isPolarized_iff {V : L.Variety} :
    IsPolarized V ↔ ∃ p : L.Term (Fin 1), IsPolarTerm V p := by rfl

/-- A variety `V` is *purely polarized* if it is both polarized and term idempotent
(`Maltsev_II.tex:575`). -/
def IsPurelyPolarized (V : L.Variety) : Prop :=
  IsPolarized V ∧ IsTermIdempotentVariety V

/-- Definitional equality for `IsPurelyPolarized`. -/
theorem isPurelyPolarized_def (V : L.Variety) :
    IsPurelyPolarized V = (IsPolarized V ∧ IsTermIdempotentVariety V) := by rfl

/-- Unfolding characterization of `IsPurelyPolarized`. -/
@[simp, grind =] theorem isPurelyPolarized_iff {V : L.Variety} :
    IsPurelyPolarized V ↔ IsPolarized V ∧ IsTermIdempotentVariety V := by rfl

/-- An equation `p = q` is a *polar identity* of `V` if it is nontrivial, entailed by `V`, and
both `p` and `q` are constant term idempotents of `V` (`Maltsev_II.tex:596`). -/
def IsPolarEquation (V : L.Variety) {α : Type u'} (p q : L.Term α) : Prop :=
  p ≠ q ∧ V.Entails p q ∧ V.IsConstantTerm p ∧ V.IsConstantTerm q ∧
    V.IsTermIdempotent p ∧ V.IsTermIdempotent q

/-- Definitional equality for `IsPolarEquation`. -/
theorem isPolarEquation_def (V : L.Variety) {α : Type u'} (p q : L.Term α) :
    IsPolarEquation V p q =
      (p ≠ q ∧ V.Entails p q ∧ V.IsConstantTerm p ∧ V.IsConstantTerm q ∧
        V.IsTermIdempotent p ∧ V.IsTermIdempotent q) := by rfl

/-- Unfolding characterization of `IsPolarEquation`. -/
@[simp, grind =] theorem isPolarEquation_iff {V : L.Variety} {α : Type u'} {p q : L.Term α} :
    IsPolarEquation V p q ↔
      p ≠ q ∧ V.Entails p q ∧ V.IsConstantTerm p ∧ V.IsConstantTerm q ∧
        V.IsTermIdempotent p ∧ V.IsTermIdempotent q := by rfl

/-- In any model `A` of `V`, every idempotent element equals the constant value (the pole) of any
polar term `p` (`Maltsev_II.tex:569-570`). -/
theorem IsPolarTerm.realize_eq_of_isIdempotentElem {V : L.Variety} {p : L.Term (Fin 1)}
    (hp : IsPolarTerm V p) {A : Type w} [L.Structure A] (hA : V.Models A) {a : A}
    (ha : Language.IsIdempotentElem L a) (v : Fin 1 → A) :
    a = p.realize v :=
  (ha.realize_const p).symm.trans ((isPolarTerm_iff.mp hp).1.realize_eq hA (fun _ ↦ a) v)

/-- Every algebra `A` in a polarized variety `V` has at most one idempotent element (its pole)
(`Maltsev_II.tex:570`). -/
theorem isIdempotentElem_unique_of_isPolarized {V : L.Variety} (hV : IsPolarized V)
    {A : Type w} [L.Structure A] (hA : V.Models A) {a b : A}
    (ha : Language.IsIdempotentElem L a) (hb : Language.IsIdempotentElem L b) :
    a = b := by
  obtain ⟨p, hp⟩ := isPolarized_iff.mp hV
  exact (hp.realize_eq_of_isIdempotentElem hA ha (fun _ ↦ a)).trans
    (hp.realize_eq_of_isIdempotentElem hA hb (fun _ ↦ a)).symm

/-- Without nonemptiness, `θ.quotMk a` is idempotent iff it equals the polar value
`p.realize (fun _ ↦ θ.quotMk a)` whenever `θ.Quotient` models `V`. -/
theorem IsPolarTerm.isIdempotentElem_quotMk_iff {V : L.Variety} {p : L.Term (Fin 1)}
    (hp : IsPolarTerm V p) {A : Type w} [L.Structure A] {θ : L.Congruence A}
    (hθ : V.Models θ.Quotient) (a : A) :
    Language.IsIdempotentElem L (θ.quotMk a) ↔
      θ.quotMk a = p.realize (fun _ ↦ θ.quotMk a) := by
  refine ⟨fun ha ↦ hp.realize_eq_of_isIdempotentElem hθ ha _, fun heq ↦ ?_⟩
  rw [heq]; exact (isPolarTerm_iff.mp hp).2.isIdempotentElem_realize hθ _

/-- For a congruence `θ` with `V.Models θ.Quotient` and a polar term `p` of `V`, `θ.equivClass a`
is a subuniverse iff `θ a (p.realize (fun _ ↦ b))` for any `b : A`. -/
theorem IsPolarTerm.isSubuniverse_equivClass_iff_of_elem {V : L.Variety} {p : L.Term (Fin 1)}
    (hp : IsPolarTerm V p) {A : Type w} [L.Structure A] {θ : L.Congruence A}
    (hθ : V.Models θ.Quotient) (a b : A) :
    IsSubuniverse L A (equivClass θ a) ↔ θ a (p.realize (fun _ ↦ b)) := by
  rw [isSubuniverse_equivClass_iff_isIdempotentElem_quotMk, ← θ.quotMk_eq_iff,
    ← HomClass.realize_term θ.quotMk]
  refine ⟨fun ha ↦ hp.realize_eq_of_isIdempotentElem hθ ha _, fun heq ↦ ?_⟩
  rw [heq]; exact (isPolarTerm_iff.mp hp).2.isIdempotentElem_realize hθ _

/-- Congruence-class characterization (`Maltsev_II.tex:570`) using a polar term `p` on a nonempty
structure `A`: `θ.equivClass a` is a subuniverse iff it is the class of the pole. -/
theorem IsPolarTerm.isSubuniverse_equivClass_iff {V : L.Variety} {p : L.Term (Fin 1)}
    (hp : IsPolarTerm V p) {A : Type w} [L.Structure A] {θ : L.Congruence A}
    (hθ : V.Models θ.Quotient) [Nonempty A] (a : A) :
    IsSubuniverse L A (equivClass θ a) ↔
      θ a (p.realize (fun _ ↦ Classical.arbitrary A)) :=
  hp.isSubuniverse_equivClass_iff_of_elem hθ a (Classical.arbitrary A)

/-- For an algebra `A` modelling a polarized variety `V` with `[Nonempty A]`, there exists a
unique pole `pole : A` such that a congruence class `θ.equivClass a` is a subuniverse iff
`θ a pole` (`Maltsev_II.tex:570`). -/
theorem IsPolarized.isSubuniverse_equivClass_iff {V : L.Variety} (hV : IsPolarized V)
    {A : Type w} [L.Structure A] (hA : V.Models A) [Nonempty A] (θ : L.Congruence A) :
    ∃ pole : A, Language.IsIdempotentElem L pole ∧
      ∀ a : A, IsSubuniverse L A (equivClass θ a) ↔ θ a pole := by
  obtain ⟨p, hp⟩ := isPolarized_iff.mp hV
  exact ⟨p.realize (fun _ ↦ Classical.arbitrary A),
    (isPolarTerm_iff.mp hp).2.isIdempotentElem_realize hA _,
    fun a ↦ hp.isSubuniverse_equivClass_iff (hA.of_surjective θ.quotMk θ.quotMk_surjective) a⟩

/-- All term idempotents of a polarized variety `V` are pairwise `V`-equivalent
(`Maltsev_II.tex:570-571`). -/
theorem IsPolarized.entails_of_isTermIdempotent {V : L.Variety} (hV : IsPolarized V)
    {α : Type u'} {t₁ t₂ : L.Term α} (ht₁ : V.IsTermIdempotent t₁)
    (ht₂ : V.IsTermIdempotent t₂) :
    V.Entails t₁ t₂ := by
  rw [Variety.entails_iff_forall_models.{u, v, 0, u'}]
  intro M _ hM; rw [satisfiesEquation_iff]; intro val
  exact isIdempotentElem_unique_of_isPolarized hV hM
    (ht₁.isIdempotentElem_realize hM val) (ht₂.isIdempotentElem_realize hM val)

/-- Every term idempotent of a polarized variety `V` is a constant term (`Maltsev_II.tex:571`). -/
theorem IsPolarized.isConstantTerm_of_isTermIdempotent {V : L.Variety} (hV : IsPolarized V)
    {α : Type u'} {t : L.Term α} (ht : V.IsTermIdempotent t) :
    V.IsConstantTerm t :=
  Variety.isConstantTerm_iff.mpr <|
    hV.entails_of_isTermIdempotent (ht.relabel Sum.inl) (ht.relabel Sum.inr)

/-- Every unary term idempotent of a polarized variety `V` is a polar term
(`Maltsev_II.tex:571`). -/
theorem IsPolarized.isPolarTerm_of_isTermIdempotent {V : L.Variety} (hV : IsPolarized V)
    {p : L.Term (Fin 1)} (hp : V.IsTermIdempotent p) :
    IsPolarTerm V p :=
  isPolarTerm_iff.mpr ⟨hV.isConstantTerm_of_isTermIdempotent hp, hp⟩

end PolarizedDefs

/-! ### Independence Examples (`Maltsev_II.tex:573-575`) -/

section IndependenceExamples

/-- In `constAlgVariety L`, every unary non-variable term is a polar term
(`Maltsev_II.tex:573`). -/
theorem constAlgVariety_isPolarTerm_of_not_var {L : Language.{u, v}} {p : L.Term (Fin 1)}
    (hp : isVarTerm p = false) :
    IsPolarTerm (constAlgVariety L) p :=
  isPolarTerm_iff.mpr
    ⟨constAlgVariety_isConstantTerm_of_not_var hp,
     constAlgVariety_isTermIdempotent_of_not_var hp⟩

/-- Whenever `L` has at least one operation symbol, `constAlgVariety L` is polarized. -/
theorem constAlgVariety_isPolarized {L : Language.{u, v}}
    (hfn : ∃ n : ℕ, Nonempty (L.Functions n)) :
    IsPolarized (constAlgVariety L) := by
  obtain ⟨n, ⟨f⟩⟩ := hfn
  exact ⟨Term.func f (fun _ ↦ Term.var 0),
    constAlgVariety_isPolarTerm_of_not_var (isVarTerm_func f _)⟩

/-- Whenever `L` has at least one operation symbol, `constAlgVariety L` is purely polarized
(`Maltsev_II.tex:587-588`). -/
theorem constAlgVariety_isPurelyPolarized {L : Language.{u, v}}
    (hfn : ∃ n : ℕ, Nonempty (L.Functions n)) :
    IsPurelyPolarized (constAlgVariety L) :=
  isPurelyPolarized_iff.mpr
    ⟨constAlgVariety_isPolarized hfn, constAlgVariety_isTermIdempotentVariety⟩

private lemma grpMulTerm_subst' {α β : Type*} (t₁ t₂ : grpBinInvLanguage.Term α)
    (σ : α → grpBinInvLanguage.Term β) :
    (grpMulTerm t₁ t₂).subst σ = grpMulTerm (t₁.subst σ) (t₂.subst σ) :=
  congrArg (Term.func grpMulOp) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma grpInvTerm_subst' {α β : Type*} (t : grpBinInvLanguage.Term α)
    (σ : α → grpBinInvLanguage.Term β) :
    (grpInvTerm t).subst σ = grpInvTerm (t.subst σ) :=
  congrArg (Term.func grpInvOp) (funext fun i ↦ by fin_cases i; rfl)

private lemma grpMulTerm_relabel' {α β : Type*} (t₁ t₂ : grpBinInvLanguage.Term α)
    (g : α → β) :
    (grpMulTerm t₁ t₂).relabel g = grpMulTerm (t₁.relabel g) (t₂.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, Term.relabel_eq_subst, grpMulTerm_subst']

private lemma grpInvTerm_relabel' {α β : Type*} (t : grpBinInvLanguage.Term α)
    (g : α → β) :
    (grpInvTerm t).relabel g = grpInvTerm (t.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, grpInvTerm_subst']

/-- The variety of groups without nullary constants over `grpBinInvLanguage`, axiomatized by
associativity, `x * x⁻¹ = y * y⁻¹`, `x⁻¹ * x = x * x⁻¹`, `(x * x⁻¹) * y = y`, and
`y * (x * x⁻¹) = y` (`Maltsev_II.tex:573-575`). -/
def grpBinInvPolarVariety : grpBinInvLanguage.Variety :=
  ⟨{⟨3, grpMulTerm (grpMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      grpMulTerm (Term.var 0) (grpMulTerm (Term.var 1) (Term.var 2))⟩,
    ⟨2, grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)),
      grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))⟩,
    ⟨1, grpMulTerm (grpInvTerm (Term.var 0)) (Term.var 0),
      grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩,
    ⟨2, grpMulTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))) (Term.var 1),
      Term.var 1⟩,
    ⟨2, grpMulTerm (Term.var 1) (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
      Term.var 1⟩}⟩

/-- Definitional equality for `grpBinInvPolarVariety`. -/
theorem grpBinInvPolarVariety_def :
    grpBinInvPolarVariety =
      ⟨{⟨3, grpMulTerm (grpMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
          grpMulTerm (Term.var 0) (grpMulTerm (Term.var 1) (Term.var 2))⟩,
        ⟨2, grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)),
          grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))⟩,
        ⟨1, grpMulTerm (grpInvTerm (Term.var 0)) (Term.var 0),
          grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩,
        ⟨2, grpMulTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))) (Term.var 1),
          Term.var 1⟩,
        ⟨2, grpMulTerm (Term.var 1) (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
          Term.var 1⟩}⟩ := by rfl

/-- Membership in the defining axioms of `grpBinInvPolarVariety`. -/
@[simp, grind =] theorem mem_grpBinInvPolarVariety_equations_iff
    {e : grpBinInvLanguage.FinEquation} :
    e ∈ grpBinInvPolarVariety.equations ↔
      e = ⟨3, grpMulTerm (grpMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
            grpMulTerm (Term.var 0) (grpMulTerm (Term.var 1) (Term.var 2))⟩ ∨
      e = ⟨2, grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)),
            grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))⟩ ∨
      e = ⟨1, grpMulTerm (grpInvTerm (Term.var 0)) (Term.var 0),
            grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩ ∨
      e = ⟨2, grpMulTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))) (Term.var 1),
            Term.var 1⟩ ∨
      e = ⟨2, grpMulTerm (Term.var 1) (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
            Term.var 1⟩ := by
  rw [grpBinInvPolarVariety_def]; exact Iff.rfl

/-- `grpBinInvPolarVariety` is polarized with polar term `x₀ * x₀⁻¹` (`Maltsev_II.tex:573`). -/
theorem grpBinInvPolarVariety_isPolarized : IsPolarized grpBinInvPolarVariety := by
  let p : grpBinInvLanguage.Term (Fin 1) := grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))
  have h2 : grpBinInvPolarVariety.Entails
      (grpMulTerm (Term.var (0 : Fin 2)) (grpInvTerm (Term.var 0)))
      (grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))) :=
    Variety.entails_of_mem (mem_grpBinInvPolarVariety_equations_iff.mpr (Or.inr (Or.inl rfl)))
  have h4 : grpBinInvPolarVariety.Entails
      (grpMulTerm (grpMulTerm (Term.var (0 : Fin 2)) (grpInvTerm (Term.var 0))) (Term.var 1))
      (Term.var 1) :=
    Variety.entails_of_mem (mem_grpBinInvPolarVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine ⟨p, isPolarTerm_iff.mpr ⟨Variety.isConstantTerm_iff.mpr ?_,
      Variety.isTermIdempotent_iff.mpr fun {k} f ↦ ?_⟩⟩
  · simpa [p, grpMulTerm_relabel', grpInvTerm_relabel'] using
      h2.relabel (![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] : Fin 2 → Fin 1 ⊕ Fin 1)
  · cases f
    · have hi1 := h2.subst (![p, Term.var (0 : Fin 1)] : Fin 2 → grpBinInvLanguage.Term (Fin 1))
      have hi2 := h4.subst (![Term.var (0 : Fin 1), grpInvTerm p] :
        Fin 2 → grpBinInvLanguage.Term (Fin 1))
      rw [grpMulTerm_subst', grpInvTerm_subst', grpMulTerm_subst', grpInvTerm_subst'] at hi1
      rw [grpMulTerm_subst', grpMulTerm_subst', grpInvTerm_subst'] at hi2
      have harg : (fun _ : Fin 1 ↦ p) = ![p] := funext fun i ↦ by fin_cases i; rfl
      rw [harg]; exact hi2.symm.trans hi1
    · have hm := h4.subst (![Term.var (0 : Fin 1), p] : Fin 2 → grpBinInvLanguage.Term (Fin 1))
      rw [grpMulTerm_subst', grpMulTerm_subst', grpInvTerm_subst'] at hm
      have harg : (fun _ : Fin 2 ↦ p) = ![p, p] := funext fun i ↦ by fin_cases i <;> rfl
      rw [harg]; exact hm

/-- `grpBinInvPolarVariety` is not term idempotent, witnessed by `(x₀ * x₀⁻¹) * x₁ = x₁` over
`ZMod 2` (`Maltsev_II.tex:575`). -/
theorem grpBinInvPolarVariety_not_isTermIdempotentVariety :
    ¬ IsTermIdempotentVariety grpBinInvPolarVariety := by
  let _inst : grpBinInvLanguage.Structure (ZMod 2) :=
    { funMap := fun f x ↦ match f with
        | GrpBinInvOp.inv => -(x 0)
        | GrpBinInvOp.mul => x 0 + x 1
      RelMap := fun _ _ ↦ False }
  have hmod : grpBinInvPolarVariety.Models (ZMod 2) := by
    intro e he; rw [mem_grpBinInvPolarVariety_equations_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> intro v
    · change (v 0 + v 1) + v 2 = v 0 + (v 1 + v 2); ring
    · change v 0 + -(v 0) = v 1 + -(v 1); rw [add_neg_cancel, add_neg_cancel]
    · change -(v 0) + v 0 = v 0 + -(v 0); rw [neg_add_cancel, add_neg_cancel]
    · change (v 0 + -(v 0)) + v 1 = v 1; rw [add_neg_cancel, zero_add]
    · change v 1 + (v 0 + -(v 0)) = v 1; rw [add_neg_cancel, add_zero]
  have hent4 : grpBinInvPolarVariety.Entails
      (grpMulTerm (grpMulTerm (Term.var (0 : Fin 2)) (grpInvTerm (Term.var 0))) (Term.var 1))
      (Term.var 1) :=
    Variety.entails_of_mem (mem_grpBinInvPolarVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  intro hti
  have hvar1_idem : grpBinInvPolarVariety.IsTermIdempotent (Term.var (1 : Fin 2)) :=
    ((isTermIdempotentVariety_iff.mp hti) _ (Term.var 1) (fun h ↦ by cases h) hent4).2
  have hv := satisfiesEquation_iff.mp
    (((Variety.isTermIdempotent_iff.mp hvar1_idem) grpMulOp).satisfiesEquation hmod) ![0, 1]
  change (1 + 1 : ZMod 2) = 1 at hv; exact absurd hv (by decide)

/-- `grpBinInvPolarVariety` is not purely polarized (`Maltsev_II.tex:575`). -/
theorem grpBinInvPolarVariety_not_isPurelyPolarized :
    ¬ IsPurelyPolarized grpBinInvPolarVariety :=
  fun h ↦ grpBinInvPolarVariety_not_isTermIdempotentVariety (isPurelyPolarized_iff.mp h).2

private lemma leftLeaf_relabel' {α β : Type*} (t : binLanguage.Term α) (g : α → β) :
    leftLeaf (t.relabel g) = g (leftLeaf t) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      rename_i n; match n, f with
      | 2, PUnit.unit =>
          have hrel : (Term.func (PUnit.unit : binLanguage.Functions 2) ts).relabel g =
              binMulTerm ((ts 0).relabel g) ((ts 1).relabel g) := by
            simp only [Term.relabel]; congr 1; ext i; fin_cases i <;> rfl
          rw [hrel, leftLeaf_binMul, ih 0]; rfl

/-- `rsVariety` is term idempotent but not polarized (`Maltsev_II.tex:575`). -/
theorem rsVariety_not_isPolarized :
    IsTermIdempotentVariety rsVariety ∧ ¬ IsPolarized rsVariety := by
  refine ⟨rsVariety_isTermIdempotentVariety, ?_⟩
  rintro ⟨p, hp⟩
  have hconst := (isPolarTerm_iff.mp hp).1
  rw [Variety.isConstantTerm_iff, rsVariety_entails_iff] at hconst
  have hleft : leftLeaf (p.relabel (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)) =
      leftLeaf (p.relabel (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)) := by
    rcases hconst with heq | ⟨_, _, hl, _⟩ <;> [exact congrArg leftLeaf heq; exact hl]
  rw [leftLeaf_relabel', leftLeaf_relabel'] at hleft; cases hleft

/-- `rsVariety` is not purely polarized. -/
theorem rsVariety_not_isPurelyPolarized : ¬ IsPurelyPolarized rsVariety :=
  fun h ↦ rsVariety_not_isPolarized.2 (isPurelyPolarized_iff.mp h).1

end IndependenceExamples

/-! ### Propositions `P:ppident` and `C:polaridentities` -/

section PurelyPolarizedIdentities

variable {L : Language.{u, v}}

/-- **Proposition `P:ppident`** (`Maltsev_II.tex:577-585`): in a purely polarized variety `V` with
polar term `p(x)`, a nontrivial identity `u = v` holds in `V` iff both `u = p(a)` and `v = p(a)`
hold in `V`. -/
theorem IsPurelyPolarized.entails_iff_entails_polar {V : L.Variety} (hV : IsPurelyPolarized V)
    {p : L.Term (Fin 1)} (hp : IsPolarTerm V p) {α : Type u'} (a : α) {u v : L.Term α}
    (hne : u ≠ v) :
    V.Entails u v ↔
      V.Entails u (p.relabel (fun _ ↦ a)) ∧ V.Entails v (p.relabel (fun _ ↦ a)) := by
  refine ⟨fun huv ↦ ?_, fun ⟨hu, hv⟩ ↦ hu.trans hv.symm⟩
  obtain ⟨hpol, hti⟩ := isPurelyPolarized_iff.mp hV
  obtain ⟨hu_idem, hv_idem⟩ := hti.entails hne huv
  have hp_idem := (isPolarTerm_iff.mp hp).2.relabel (fun _ : Fin 1 ↦ a)
  exact ⟨hpol.entails_of_isTermIdempotent hu_idem hp_idem,
    hpol.entails_of_isTermIdempotent hv_idem hp_idem⟩

/-- Every nontrivial identity over an arbitrary variable type `α` entailed by a purely polarized
variety `V` is a polar equation. -/
theorem IsPurelyPolarized.isPolarEquation {V : L.Variety} (hV : IsPurelyPolarized V)
    {α : Type u'} {p q : L.Term α} (hne : p ≠ q) (hpq : V.Entails p q) :
    IsPolarEquation V p q := by
  obtain ⟨hpol, hti⟩ := isPurelyPolarized_iff.mp hV
  obtain ⟨hp_i, hq_i⟩ := hti.entails hne hpq
  exact isPolarEquation_iff.mpr
    ⟨hne, hpq, hpol.isConstantTerm_of_isTermIdempotent hp_i,
      hpol.isConstantTerm_of_isTermIdempotent hq_i, hp_i, hq_i⟩

/-- **Corollary `C:polaridentities`** (`Maltsev_II.tex:598-600`): a polarized variety `V` is purely
polarized iff every nontrivial finitary identity satisfied in `V` is a polar identity. -/
theorem isPurelyPolarized_iff_forall_isPolarEquation {V : L.Variety} (hV : IsPolarized V) :
    IsPurelyPolarized V ↔
      ∀ {n : ℕ} (p q : L.Term (Fin n)), p ≠ q → V.Entails p q → IsPolarEquation V p q := by
  refine ⟨fun hpure _ p q hne hpq ↦ hpure.isPolarEquation hne hpq, fun hall ↦ ?_⟩
  refine isPurelyPolarized_iff.mpr ⟨hV, isTermIdempotentVariety_iff.mpr fun p q hne hpq ↦ ?_⟩
  obtain ⟨_, _, _, _, hp_i, hq_i⟩ := isPolarEquation_iff.mp (hall p q hne hpq)
  exact ⟨hp_i, hq_i⟩

end PurelyPolarizedIdentities

/-! ### Case-1 Erratum 1 (`Maltsev_II.tex:589-593`): Varieties $\mathcal{C}_k$ -/

section ExampleCk

/-- Number of variable leaves in a `binLanguage` term. -/
@[expose] def termLeafLen {α : Type u'} : binLanguage.Term α → ℕ
  | Term.var _ => 1
  | @Term.func _ _ n f ts =>
      match n, f with
      | 2, _ => termLeafLen (ts 0) + termLeafLen (ts 1)

/-- `termLeafLen (Term.var a)` is `1`. -/
@[simp] theorem termLeafLen_var {α : Type u'} (a : α) :
    termLeafLen (Term.var a : binLanguage.Term α) = 1 := rfl

/-- `termLeafLen (binMulTerm t₁ t₂)` is `termLeafLen t₁ + termLeafLen t₂`. -/
@[simp] theorem termLeafLen_binMul {α : Type u'} (t₁ t₂ : binLanguage.Term α) :
    termLeafLen (binMulTerm t₁ t₂) = termLeafLen t₁ + termLeafLen t₂ := rfl

/-- `termLeafLen (Term.func f ts)` is `termLeafLen (ts 0) + termLeafLen (ts 1)`. -/
@[simp] theorem termLeafLen_func {α : Type u'} (f : binLanguage.Functions 2)
    (ts : Fin 2 → binLanguage.Term α) :
    termLeafLen (Term.func f ts) = termLeafLen (ts 0) + termLeafLen (ts 1) := by
  cases f; rfl

private lemma binMulTerm_subst' {α β : Type*} (t₁ t₂ : binLanguage.Term α)
    (σ : α → binLanguage.Term β) :
    (binMulTerm t₁ t₂).subst σ = binMulTerm (t₁.subst σ) (t₂.subst σ) :=
  congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)

@[simp] private lemma binMulTerm_relabel' {α β : Type*} (t₁ t₂ : binLanguage.Term α)
    (g : α → β) :
    (binMulTerm t₁ t₂).relabel g = binMulTerm (t₁.relabel g) (t₂.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, Term.relabel_eq_subst, binMulTerm_subst']

@[elab_as_elim]
private lemma binTerm_rec_mul {α : Type u'} {P : binLanguage.Term α → Prop}
    (hvar : ∀ a, P (Term.var a)) (hmul : ∀ s t, P s → P t → P (binMulTerm s t))
    (t : binLanguage.Term α) : P t := by
  induction t with
  | var a => exact hvar a
  | func f ts ih =>
      rename_i n; match n, f with
      | 2, PUnit.unit =>
          have hEq : Term.func binOp ts = binMulTerm (ts 0) (ts 1) :=
            congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)
          exact hEq ▸ hmul (ts 0) (ts 1) (ih 0) (ih 1)

private lemma nonempty_of_binTerm {α : Type u'} (t : binLanguage.Term α) : Nonempty α := by
  induction t using binTerm_rec_mul with
  | hvar a => exact ⟨a⟩
  | hmul _ _ hs _ => exact hs

/-- Every `binLanguage` term has at least one variable leaf. -/
theorem one_le_termLeafLen {α : Type u'} (t : binLanguage.Term α) : 1 ≤ termLeafLen t := by
  induction t using binTerm_rec_mul with
  | hvar _ => exact le_rfl
  | hmul s t hs ht => rw [termLeafLen_binMul]; omega

@[simp] private lemma termLeafLen_relabel {α β : Type*} (t : binLanguage.Term α) (g : α → β) :
    termLeafLen (t.relabel g) = termLeafLen t := by
  induction t using binTerm_rec_mul with
  | hvar _ => rfl
  | hmul s t hs ht => rw [binMulTerm_relabel', termLeafLen_binMul, termLeafLen_binMul, hs, ht]

private lemma termLeafLen_le_termLeafLen_subst {α β : Type*} (t : binLanguage.Term α)
    (σ : α → binLanguage.Term β) :
    termLeafLen t ≤ termLeafLen (t.subst σ) := by
  induction t using binTerm_rec_mul with
  | hvar a => exact one_le_termLeafLen (σ a)
  | hmul s t hs ht =>
      rw [binMulTerm_subst', termLeafLen_binMul, termLeafLen_binMul]; exact Nat.add_le_add hs ht

private lemma binMulTerm_left_inj {α : Type u'} {a₁ a₂ b₁ b₂ : binLanguage.Term α}
    (h : binMulTerm a₁ b₁ = binMulTerm a₂ b₂) : a₁ = a₂ :=
  congrFun (eq_of_heq (Term.func.inj h).2.2) 0

/-- The associativity finitary equation `(x₀ * x₁) * x₂ = x₀ * (x₁ * x₂)` over `binLanguage`. -/
def assocFinEq : binLanguage.FinEquation :=
  ⟨3, binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
    binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))⟩

/-- Definitional equality for `assocFinEq`. -/
theorem assocFinEq_def :
    assocFinEq =
      ⟨3, binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))⟩ := by rfl

/-- The semigroup variety $\mathcal{C}_k$ (`Maltsev_II.tex:590`), axiomatized by associativity
together with all finitary equations `p = q` having `k ≤ termLeafLen p` and
`k ≤ termLeafLen q`. -/
def ckSemigroupVariety (k : ℕ) : binLanguage.Variety :=
  ⟨{assocFinEq} ∪
    {e : binLanguage.FinEquation | k ≤ termLeafLen e.2.1 ∧ k ≤ termLeafLen e.2.2}⟩

/-- Definitional equality for `ckSemigroupVariety`. -/
theorem ckSemigroupVariety_def (k : ℕ) :
    ckSemigroupVariety k =
      ⟨{assocFinEq} ∪
        {e : binLanguage.FinEquation | k ≤ termLeafLen e.2.1 ∧ k ≤ termLeafLen e.2.2}⟩ := by
  rfl

/-- Membership in the defining axioms of `ckSemigroupVariety k`. -/
@[simp, grind =] theorem mem_ckSemigroupVariety_equations_iff {k : ℕ}
    {e : binLanguage.FinEquation} :
    e ∈ (ckSemigroupVariety k).equations ↔
      e = assocFinEq ∨ (k ≤ termLeafLen e.2.1 ∧ k ≤ termLeafLen e.2.2) := by
  rw [ckSemigroupVariety_def]; exact Iff.rfl

private structure FinKSg (k : ℕ) where
  val : ℕ
  isLt : val < k

private lemma finKSg_ext {k : ℕ} {a b : FinKSg k} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

private instance instFinKSgStruct (k : ℕ) : binLanguage.Structure (FinKSg k) where
  funMap {n} f x := match n, f with
    | 2, _ => ⟨min ((x 0).val + (x 1).val + 1) (k - 1), by have := (x 0).isLt; omega⟩
  RelMap _ _ := False

private lemma finKSg_binMul {k : ℕ} {α : Type*} (s t : binLanguage.Term α) (v : α → FinKSg k) :
    (binMulTerm s t).realize v =
      ⟨min ((s.realize v).val + (t.realize v).val + 1) (k - 1), by
        have := (s.realize v).isLt; omega⟩ := rfl

private lemma finKSg_realize_ge {k : ℕ} {α : Type*} (t : binLanguage.Term α) (v : α → FinKSg k) :
    min (termLeafLen t - 1) (k - 1) ≤ (t.realize v).val := by
  induction t using binTerm_rec_mul with
  | hvar _ => simp
  | hmul s r _ _ =>
      have := one_le_termLeafLen s; have := one_le_termLeafLen r
      rw [termLeafLen_binMul, finKSg_binMul]; dsimp; omega

/-- **Case-1 Erratum 1 Disproof (`Maltsev_II.tex:590-593`)**: for every `k ≥ 4`,
`ckSemigroupVariety k` is not term idempotent, witnessed by associativity `(x₀ * x₁) * x₂ =
x₀ * (x₁ * x₂)` evaluated in the truncated-addition semigroup on `FinKSg k`. -/
theorem ckSemigroupVariety_not_isTermIdempotentVariety {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsTermIdempotentVariety (ckSemigroupVariety k) := by
  have hmod : (ckSemigroupVariety k).Models (FinKSg k) := by
    intro e he; rw [mem_ckSemigroupVariety_equations_iff] at he
    rcases he with heq | ⟨h1, h2⟩
    · rw [heq, assocFinEq_def]; intro v; apply finKSg_ext
      simp only [Term.realize_var, finKSg_binMul]; omega
    · intro v; apply finKSg_ext
      have := finKSg_realize_ge e.2.1 v; have := finKSg_realize_ge e.2.2 v
      have := (e.2.1.realize v).isLt; have := (e.2.2.realize v).isLt; omega
  let p : binLanguage.Term (Fin 3) :=
    binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2)
  let q : binLanguage.Term (Fin 3) :=
    binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))
  have hent : (ckSemigroupVariety k).Entails p q := by
    have he := Variety.entails_of_mem
      (mem_ckSemigroupVariety_equations_iff (k := k).mpr (Or.inl rfl))
    rwa [assocFinEq_def] at he
  intro hti
  have hp_idem := ((isTermIdempotentVariety_iff.mp hti) p q
    (fun h ↦ by cases binMulTerm_left_inj h) hent).1
  have hval := congrArg FinKSg.val <| satisfiesEquation_iff.mp
    (((Variety.isTermIdempotent_iff.mp hp_idem) binOp).satisfiesEquation hmod)
    (fun _ ↦ ⟨0, by omega⟩)
  have hbin : (Term.func binOp (fun _ : Fin 2 ↦ p) : binLanguage.Term (Fin 3)) =
      binMulTerm p p := congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)
  rw [hbin] at hval; simp only [p, finKSg_binMul, Term.realize_var] at hval; omega

/-- For every `k ≥ 4`, `ckSemigroupVariety k` is not purely polarized (`Maltsev_II.tex:590-593`). -/
theorem ckSemigroupVariety_not_isPurelyPolarized {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsPurelyPolarized (ckSemigroupVariety k) :=
  fun h ↦ ckSemigroupVariety_not_isTermIdempotentVariety hk (isPurelyPolarized_iff.mp h).2

private lemma relabel_relabel_id_of' {L : Language.{u, v}} {α β : Type*} (t : L.Term α)
    {g : α → β} {h : β → α} (hinv : ∀ a ∈ t.varSet, h (g a) = a) :
    (t.relabel g).relabel h = t := by
  induction t with
  | var a => exact congrArg Term.var (hinv a (by simp [Term.varSet_var]))
  | func f ts ih =>
      exact congrArg (Term.func f) (funext fun i ↦ ih i fun a ha ↦
        hinv a (by rw [Term.varSet_func]; exact Set.mem_iUnion.mpr ⟨i, ha⟩))

private lemma exists_fin_relabel_pair {L : Language.{u, v}} {α : Type u'} (p q : L.Term α)
    [Nonempty α] :
    ∃ (n : ℕ) (g : α → Fin n) (h : Fin n → α),
      (p.relabel g).relabel h = p ∧ (q.relabel g).relabel h = q := by
  classical
  let S : Finset α := p.varFinset ∪ q.varFinset
  by_cases hS : S.Nonempty
  · let n := S.card; let e : S ≃ Fin n := S.equivFin
    let g : α → Fin n := fun a ↦ if ha : a ∈ S then e ⟨a, ha⟩ else ⟨0, Finset.card_pos.mpr hS⟩
    let h : Fin n → α := fun i ↦ (e.symm i).1
    have hid : ∀ t : L.Term α, t.varFinset ⊆ S → (t.relabel g).relabel h = t := fun t ht ↦
      relabel_relabel_id_of' t fun a ha ↦ by
        have haS : a ∈ S := ht (by rwa [← Finset.mem_coe, Term.coe_varFinset]); simp [g, h, haS]
    exact ⟨n, g, h, hid p Finset.subset_union_left, hid q Finset.subset_union_right⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hS
    have hid : ∀ t : L.Term α, t.varFinset = ∅ →
        (t.relabel fun _ : α ↦ (0 : Fin 1)).relabel (fun _ ↦ Classical.arbitrary α) = t :=
      fun t ht ↦ relabel_relabel_id_of' t fun a ha ↦ by
        have : a ∈ (∅ : Finset α) := ht ▸ by rwa [← Finset.mem_coe, Term.coe_varFinset]
        simp at this
    exact ⟨1, _, _, hid p hS.1, hid q hS.2⟩

private lemma entails_of_leafLen_mem {V : binLanguage.Variety} {k : ℕ}
    (hmem : ∀ {n : ℕ} {s t : binLanguage.Term (Fin n)}, k ≤ termLeafLen s →
      k ≤ termLeafLen t → (⟨n, s, t⟩ : binLanguage.FinEquation) ∈ V.equations)
    {α : Type u'} {p q : binLanguage.Term α} (hp : k ≤ termLeafLen p)
    (hq : k ≤ termLeafLen q) : V.Entails p q := by
  have ha : Nonempty α := nonempty_of_binTerm p
  obtain ⟨n, g, h, hpg, hqg⟩ := exists_fin_relabel_pair p q
  have hd := (Variety.entails_of_mem
    (hmem (s := p.relabel g) (t := q.relabel g) (by simpa using hp) (by simpa using hq))).relabel h
  rwa [hpg, hqg] at hd

private lemma isPurelyPolarized_of_entails_leafLen_iff {k : ℕ} {V : binLanguage.Variety}
    (p : binLanguage.Term (Fin 1)) (hp : k ≤ termLeafLen p)
    (hent : ∀ {n : ℕ} {s t : binLanguage.Term (Fin n)},
      V.Entails s t ↔ s = t ∨ (k ≤ termLeafLen s ∧ k ≤ termLeafLen t)) :
    IsPurelyPolarized V := by
  have hidem : ∀ {n : ℕ} {t : binLanguage.Term (Fin n)}, k ≤ termLeafLen t →
      V.IsTermIdempotent t := by
    intro n t ht; rw [Variety.isTermIdempotent_iff]; intro m f
    rcases m with _ | _ | _ | _ <;> try exact Empty.elim f
    refine hent.mpr (Or.inr ⟨?_, ht⟩)
    rw [termLeafLen_func]; have := one_le_termLeafLen t; omega
  have hpol : IsPolarized V := by
    refine ⟨p, isPolarTerm_iff.mpr ⟨Variety.isConstantTerm_iff.mpr ?_, hidem hp⟩⟩
    let σ : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
    have h0 : p.relabel Sum.inl = (p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2))).relabel σ := by
      rw [Term.relabel_relabel]; congr 1; ext i; fin_cases i; rfl
    have h1 : p.relabel Sum.inr = (p.relabel (fun _ : Fin 1 ↦ (1 : Fin 2))).relabel σ := by
      rw [Term.relabel_relabel]; congr 1; ext i; fin_cases i; rfl
    rw [h0, h1]; exact (hent.mpr (Or.inr ⟨by simpa using hp, by simpa using hp⟩)).relabel σ
  refine isPurelyPolarized_iff.mpr ⟨hpol, isTermIdempotentVariety_iff.mpr fun s t hne h ↦ ?_⟩
  rcases hent.mp h with rfl | ⟨hs, ht⟩ <;> [exact absurd rfl hne; exact ⟨hidem hs, hidem ht⟩]

/-- Characterization of identities entailed by `ckSemigroupVariety 2`: `p ≈ q` holds iff
`p = q` or both sides have at least `2` variable leaves (coinciding with `csVariety`). -/
theorem ckSemigroupVariety_two_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    (ckSemigroupVariety 2).Entails p q ↔ p = q ∨ (2 ≤ termLeafLen p ∧ 2 ≤ termLeafLen q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    induction h with
    | of_mem he σ =>
        rw [mem_ckSemigroupVariety_equations_iff] at he
        rcases he with heq | ⟨h1, h2⟩
        · rw [assocFinEq_def, Sigma.mk.inj_iff] at heq
          rcases heq with ⟨rfl, hst⟩; rw [heq_iff_eq, Prod.mk.injEq] at hst; rw [hst.1, hst.2]
          exact Or.inr ⟨le_trans (by decide) (termLeafLen_le_termLeafLen_subst _ _),
            le_trans (by decide) (termLeafLen_le_termLeafLen_subst _ _)⟩
        · exact Or.inr ⟨h1.trans (termLeafLen_le_termLeafLen_subst _ _),
            h2.trans (termLeafLen_le_termLeafLen_subst _ _)⟩
    | refl _ => left; rfl
    | symm _ ih => rcases ih with rfl | ⟨h1, h2⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩]
    | trans _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨h1, h2⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨_, h4⟩ <;> [exact Or.inr ⟨h1, h2⟩; exact Or.inr ⟨h1, h4⟩]
    | func f _ _ =>
        rename_i m ts₁ ts₂ _ _
        rcases m with _ | _ | _ | _ <;> try exact Empty.elim f
        right
        have := one_le_termLeafLen (ts₁ 0); have := one_le_termLeafLen (ts₁ 1)
        have := one_le_termLeafLen (ts₂ 0); have := one_le_termLeafLen (ts₂ 1)
        rw [termLeafLen_func, termLeafLen_func]; exact ⟨by omega, by omega⟩
  · rcases h with rfl | ⟨hp, hq⟩
    · exact Variety.Entails.refl _ p
    · exact entails_of_leafLen_mem (fun hs ht ↦
        mem_ckSemigroupVariety_equations_iff.mpr (Or.inr ⟨hs, ht⟩)) hp hq

/-- **Case-1 Erratum 1 Repair (`k = 2`)**: `ckSemigroupVariety 2` is purely polarized. -/
theorem ckSemigroupVariety_two_isPurelyPolarized :
    IsPurelyPolarized (ckSemigroupVariety 2) :=
  isPurelyPolarized_of_entails_leafLen_iff
    (binMulTerm (Term.var 0) (Term.var 0)) (by decide) ckSemigroupVariety_two_entails_iff

private inductive Nil3 (α : Type u') where
  | one : α → Nil3 α | two : α → α → Nil3 α | zero : Nil3 α

private def nil3Mul {α : Type u'} : Nil3 α → Nil3 α → Nil3 α
  | .one a, .one b => .two a b | _, _ => .zero

private instance instNil3Struct {α : Type u'} : binLanguage.Structure (Nil3 α) where
  funMap {n} f x := match n, f with | 2, _ => nil3Mul (x 0) (x 1)
  RelMap _ _ := False

private lemma nil3_binMul {α β : Type*} (s t : binLanguage.Term β) (v : β → Nil3 α) :
    (binMulTerm s t).realize v = nil3Mul (s.realize v) (t.realize v) := rfl

private lemma nil3_realize_not_one {α β : Type*} (t : binLanguage.Term β)
    (ht : 2 ≤ termLeafLen t) (v : β → Nil3 α) (a : α) : t.realize v ≠ .one a := by
  induction t using binTerm_rec_mul with
  | hvar _ => simp at ht
  | hmul s r _ _ => rw [nil3_binMul]; cases s.realize v <;> cases r.realize v <;> simp [nil3Mul]

private lemma nil3_realize_ge_three {α β : Type*} (t : binLanguage.Term β)
    (ht : 3 ≤ termLeafLen t) (v : β → Nil3 α) : t.realize v = .zero := by
  induction t using binTerm_rec_mul with
  | hvar _ => simp at ht
  | hmul s r _ _ =>
      rw [termLeafLen_binMul] at ht; rw [nil3_binMul]
      have := one_le_termLeafLen s; have := one_le_termLeafLen r
      by_cases hs2 : 2 ≤ termLeafLen s
      · cases hs' : s.realize v with
        | one _ => exact absurd hs' (nil3_realize_not_one s hs2 v _)
        | two _ _ | zero => simp [nil3Mul]
      · cases hr' : r.realize v with
        | one _ => exact absurd hr' (nil3_realize_not_one r (by omega) v _)
        | two _ _ | zero => cases s.realize v <;> simp [nil3Mul]

private lemma nil3_realize_one_eq_one {α : Type u'} (t : binLanguage.Term α) {a : α}
    (h : t.realize Nil3.one = .one a) : t = Term.var a := by
  induction t using binTerm_rec_mul with
  | hvar _ => cases h; rfl
  | hmul s r _ _ =>
      rw [nil3_binMul] at h
      cases hs : s.realize Nil3.one <;> cases hr : r.realize Nil3.one <;>
        simp only [nil3Mul, hs, hr] at h <;> cases h

private lemma nil3_realize_one_eq_two {α : Type u'} (t : binLanguage.Term α) {a b : α}
    (h : t.realize Nil3.one = .two a b) : t = binMulTerm (Term.var a) (Term.var b) := by
  induction t using binTerm_rec_mul with
  | hvar _ => cases h
  | hmul s r _ _ =>
      rw [nil3_binMul] at h
      cases hs : s.realize Nil3.one <;> cases hr : r.realize Nil3.one <;>
        simp only [nil3Mul, hs, hr] at h <;> cases h
      rw [nil3_realize_one_eq_one s hs, nil3_realize_one_eq_one r hr]

private lemma nil3_realize_one_eq_zero {α : Type u'} (t : binLanguage.Term α)
    (h : t.realize Nil3.one = .zero) : 3 ≤ termLeafLen t := by
  induction t using binTerm_rec_mul with
  | hvar _ => cases h
  | hmul s r ihs ihr =>
      rw [nil3_binMul] at h; have := one_le_termLeafLen s; have := one_le_termLeafLen r
      cases hs : s.realize Nil3.one with
      | two _ _ =>
          rw [nil3_realize_one_eq_two s hs, termLeafLen_binMul, termLeafLen_binMul,
            termLeafLen_var, termLeafLen_var]; omega
      | zero => have := ihs hs; rw [termLeafLen_binMul]; omega
      | one _ =>
          cases hr : r.realize Nil3.one with
          | one _ => simp only [nil3Mul, hs, hr] at h; cases h
          | two _ _ =>
              rw [nil3_realize_one_eq_two r hr, termLeafLen_binMul, termLeafLen_binMul,
                termLeafLen_var, termLeafLen_var]; omega
          | zero => have := ihr hr; rw [termLeafLen_binMul]; omega

/-- Characterization of identities entailed by `ckSemigroupVariety 3`: `p ≈ q` holds iff
`p = q` or both sides have at least `3` variable leaves (proved via the 3-nilpotent semigroup
`Nil3 α`). -/
theorem ckSemigroupVariety_three_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    (ckSemigroupVariety 3).Entails p q ↔ p = q ∨ (3 ≤ termLeafLen p ∧ 3 ≤ termLeafLen q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmod : (ckSemigroupVariety 3).Models (Nil3 α) := by
      intro e he; rw [mem_ckSemigroupVariety_equations_iff] at he
      rcases he with heq | ⟨h1, h2⟩
      · rw [heq, assocFinEq_def]; intro v; simp only [Term.realize_var, nil3_binMul]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
      · intro v; rw [nil3_realize_ge_three e.2.1 h1 v, nil3_realize_ge_three e.2.2 h2 v]
    have hsat := satisfiesEquation_iff.mp (h.satisfiesEquation hmod) (Nil3.one : α → Nil3 α)
    cases hp : p.realize (Nil3.one : α → Nil3 α) with
    | one a =>
        rw [hp] at hsat; left
        rw [nil3_realize_one_eq_one p hp, nil3_realize_one_eq_one q hsat.symm]
    | two a b =>
        rw [hp] at hsat; left
        rw [nil3_realize_one_eq_two p hp, nil3_realize_one_eq_two q hsat.symm]
    | zero =>
        rw [hp] at hsat; right
        exact ⟨nil3_realize_one_eq_zero p hp, nil3_realize_one_eq_zero q hsat.symm⟩
  · rcases h with rfl | ⟨hp, hq⟩
    · exact Variety.Entails.refl _ p
    · exact entails_of_leafLen_mem (fun hs ht ↦
        mem_ckSemigroupVariety_equations_iff.mpr (Or.inr ⟨hs, ht⟩)) hp hq

/-- **Case-1 Erratum 1 Repair (`k = 3`)**: `ckSemigroupVariety 3` is purely polarized. -/
theorem ckSemigroupVariety_three_isPurelyPolarized :
    IsPurelyPolarized (ckSemigroupVariety 3) :=
  isPurelyPolarized_of_entails_leafLen_iff
    (binMulTerm (binMulTerm (Term.var 0) (Term.var 0)) (Term.var 0)) (by decide)
    ckSemigroupVariety_three_entails_iff

/-- The magma variety $\mathcal{C}^{\mathrm{mag}}_k$ (`Maltsev_II.tex:590`, repaired without
associativity), axiomatized by all finitary equations `p = q` having `k ≤ termLeafLen p` and
`k ≤ termLeafLen q`. -/
def ckMagmaVariety (k : ℕ) : binLanguage.Variety :=
  ⟨{e : binLanguage.FinEquation | k ≤ termLeafLen e.2.1 ∧ k ≤ termLeafLen e.2.2}⟩

/-- Definitional equality for `ckMagmaVariety`. -/
theorem ckMagmaVariety_def (k : ℕ) :
    ckMagmaVariety k =
      ⟨{e : binLanguage.FinEquation | k ≤ termLeafLen e.2.1 ∧ k ≤ termLeafLen e.2.2}⟩ := by rfl

/-- Membership in the defining axioms of `ckMagmaVariety k`. -/
@[simp, grind =] theorem mem_ckMagmaVariety_equations_iff {k : ℕ} {e : binLanguage.FinEquation} :
    e ∈ (ckMagmaVariety k).equations ↔ k ≤ termLeafLen e.2.1 ∧ k ≤ termLeafLen e.2.2 := by
  rw [ckMagmaVariety_def]; exact Iff.rfl

private inductive TruncTerm (k : ℕ) (α : Type u') where
  | small : (t : binLanguage.Term α) → termLeafLen t < k → TruncTerm k α
  | overflow : TruncTerm k α

private def truncMul {k : ℕ} {α : Type u'} : TruncTerm k α → TruncTerm k α → TruncTerm k α
  | .small s _, .small t _ =>
      if h : termLeafLen s + termLeafLen t < k then
        .small (binMulTerm s t) (by rw [termLeafLen_binMul]; exact h)
      else .overflow
  | _, _ => .overflow

private instance instTruncTermStruct {k : ℕ} {α : Type u'} :
    binLanguage.Structure (TruncTerm k α) where
  funMap {n} f x := match n, f with | 2, _ => truncMul (x 0) (x 1)
  RelMap _ _ := False

private lemma trunc_binMul {k : ℕ} {α β : Type*} (s t : binLanguage.Term β)
    (v : β → TruncTerm k α) :
    (binMulTerm s t).realize v = truncMul (s.realize v) (t.realize v) := rfl

private lemma trunc_realize_spec {k : ℕ} {α : Type u'} {β : Type w'}
    (t : binLanguage.Term β) (v : β → TruncTerm k α) :
    t.realize v = .overflow ∨
      ∃ (s : binLanguage.Term α) (hs : termLeafLen s < k),
        t.realize v = .small s hs ∧ termLeafLen t ≤ termLeafLen s := by
  induction t using binTerm_rec_mul with
  | hvar b =>
      rw [Term.realize_var]
      cases v b with
      | overflow => exact Or.inl rfl
      | small s hs => exact Or.inr ⟨s, hs, rfl, one_le_termLeafLen s⟩
  | hmul s r ihs ihr =>
      rw [trunc_binMul]
      rcases ihs with hs | ⟨s₀, _, hes, hls⟩
      · left; simp [truncMul, hs]
      · rcases ihr with hr | ⟨r₀, _, her, hlr⟩
        · left; simp [truncMul, hes, hr]
        · rw [hes, her]; dsimp only [truncMul]; split_ifs with hlt
          · right; exact ⟨binMulTerm s₀ r₀, by rw [termLeafLen_binMul]; exact hlt, rfl,
              by rw [termLeafLen_binMul, termLeafLen_binMul]; exact Nat.add_le_add hls hlr⟩
          · left; rfl

private lemma trunc_realize_ge {k : ℕ} {α : Type u'} {β : Type w'}
    (t : binLanguage.Term β) (ht : k ≤ termLeafLen t) (v : β → TruncTerm k α) :
    t.realize v = .overflow := by
  rcases trunc_realize_spec t v with h | ⟨s, hs, _, hle⟩
  · exact h
  · exact absurd (ht.trans hle) (not_le_of_gt hs)

private def truncVal (k : ℕ) {α : Type u'} (a : α) : TruncTerm k α :=
  if h : 1 < k then .small (Term.var a) h else .overflow

private lemma trunc_realize_val_lt {k : ℕ} {α : Type u'} (t : binLanguage.Term α)
    (ht : termLeafLen t < k) :
    t.realize (truncVal k) = .small t ht := by
  induction t using binTerm_rec_mul with
  | hvar a => have hk : 1 < k := ht; simp [truncVal, hk]
  | hmul s r ihs ihr =>
      rw [termLeafLen_binMul] at ht
      rw [trunc_binMul, ihs (by omega), ihr (by omega)]; dsimp only [truncMul]; split_ifs; rfl

/-- Exact syntactic characterization of identities entailed by `ckMagmaVariety k`, proved via the
free truncated magma `TruncTerm k α`: `p ≈ q` holds iff `p = q` or both sides have at least `k`
variable leaves. -/
theorem ckMagmaVariety_entails_iff {k : ℕ} {α : Type u'} {p q : binLanguage.Term α} :
    (ckMagmaVariety k).Entails p q ↔ p = q ∨ (k ≤ termLeafLen p ∧ k ≤ termLeafLen q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmod : (ckMagmaVariety k).Models (TruncTerm k α) := by
      intro e he; rw [mem_ckMagmaVariety_equations_iff] at he; intro v
      rw [trunc_realize_ge e.2.1 he.1 v, trunc_realize_ge e.2.2 he.2 v]
    have hsat := satisfiesEquation_iff.mp (h.satisfiesEquation hmod) (truncVal k)
    by_cases hp : termLeafLen p < k <;> by_cases hq : termLeafLen q < k
    · rw [trunc_realize_val_lt p hp, trunc_realize_val_lt q hq] at hsat; cases hsat; left; rfl
    · rw [trunc_realize_val_lt p hp, trunc_realize_ge q (not_lt.mp hq)] at hsat; cases hsat
    · rw [trunc_realize_ge p (not_lt.mp hp), trunc_realize_val_lt q hq] at hsat; cases hsat
    · right; exact ⟨not_lt.mp hp, not_lt.mp hq⟩
  · rcases h with rfl | ⟨hp, hq⟩
    · exact Variety.Entails.refl _ p
    · exact entails_of_leafLen_mem (fun hs ht ↦ mem_ckMagmaVariety_equations_iff.mpr ⟨hs, ht⟩) hp hq

private def iterLeftMul {α : Type u'} : ℕ → binLanguage.Term α → binLanguage.Term α
  | 0, t => t | m + 1, t => binMulTerm (iterLeftMul m t) t

@[simp] private lemma termLeafLen_iterLeftMul {α : Type u'} (m : ℕ) (t : binLanguage.Term α) :
    termLeafLen (iterLeftMul m t) = (m + 1) * termLeafLen t := by
  induction m with
  | zero => simp [iterLeftMul]
  | succ m ih => simp only [iterLeftMul, termLeafLen_binMul, ih]; ring

/-- **Case-1 Erratum 1 Repair (all `k ≥ 2`)**: the magma variety `ckMagmaVariety k` (without
associativity) is purely polarized for every `2 ≤ k`. -/
theorem ckMagmaVariety_isPurelyPolarized {k : ℕ} (hk : 2 ≤ k) :
    IsPurelyPolarized (ckMagmaVariety k) :=
  isPurelyPolarized_of_entails_leafLen_iff (iterLeftMul (k - 1) (Term.var 0))
    (by have h := termLeafLen_iterLeftMul (k - 1) (Term.var (0 : Fin 1))
        rw [termLeafLen_var, mul_one] at h; omega)
    ckMagmaVariety_entails_iff

end ExampleCk

/-! ### Zero Terms, Case-1 Erratum 2, and Proposition `P:zeroterm` -/

section ZeroTermsAndPropZeroterm

variable {L : Language.{u, v}}

/-- A unary term `p : L.Term (Fin 1)` is a *zero term* of a variety `V` if it is constant and
absorbs every operation at every coordinate (`Maltsev_II.tex:603-606`, `\eqref{E:zeroomega}`):
`ω(x₀, ..., p(xₙ), ..., x_{n-1}) ≈ p(xₙ)`. -/
def IsZeroTerm (V : L.Variety) (p : L.Term (Fin 1)) : Prop :=
  V.IsConstantTerm p ∧
    ∀ {n : ℕ} (f : L.Functions n) (i : Fin n),
      V.Entails
        (Term.func f fun j ↦
          if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
        (p.relabel (fun _ ↦ Fin.last n))

/-- Definitional equality for `IsZeroTerm`. -/
theorem isZeroTerm_def (V : L.Variety) (p : L.Term (Fin 1)) :
    IsZeroTerm V p =
      (V.IsConstantTerm p ∧
        ∀ {n : ℕ} (f : L.Functions n) (i : Fin n),
          V.Entails
            (Term.func f fun j ↦
              if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
            (p.relabel (fun _ ↦ Fin.last n))) := by rfl

/-- Unfolding characterization of `IsZeroTerm`. -/
@[simp, grind =] theorem isZeroTerm_iff {V : L.Variety} {p : L.Term (Fin 1)} :
    IsZeroTerm V p ↔
      V.IsConstantTerm p ∧
        ∀ {n : ℕ} (f : L.Functions n) (i : Fin n),
          V.Entails
            (Term.func f fun j ↦
              if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
            (p.relabel (fun _ ↦ Fin.last n)) := by rfl

/-- Over a language without nullary function symbols, every zero term of `V` is a polar term
(`Maltsev_II.tex:607-611`). -/
theorem IsZeroTerm.isPolarTerm [IsEmpty (L.Functions 0)] {V : L.Variety}
    {p : L.Term (Fin 1)} (hp : IsZeroTerm V p) : IsPolarTerm V p := by
  obtain ⟨hconst, habs⟩ := isZeroTerm_iff.mp hp
  refine isPolarTerm_iff.mpr ⟨hconst, Variety.isTermIdempotent_iff.mpr fun {n} f ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isEmptyElim f
  · let σ : Fin (n + 1) → L.Term (Fin 1) := fun j ↦ if j = Fin.last n then Term.var 0 else p
    have hsub := (habs f ⟨0, hn⟩).subst σ
    have hlast : (p.relabel (fun _ ↦ Fin.last n)).subst σ = p := by
      rw [Term.subst_relabel, show σ ∘ (fun _ : Fin 1 ↦ Fin.last n) = Term.var from
        funext fun k ↦ by fin_cases k; simp [σ], Term.subst_var]
    have hlhs : (Term.func f fun j ↦
        if j = ⟨0, hn⟩ then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc).subst σ =
        Term.func f fun _ ↦ p := by
      simp only [Term.subst]; congr 1; ext j
      split_ifs
      · exact hlast
      · simp [σ, Fin.castSucc_ne_last]
    rwa [hlhs, hlast] at hsub

private lemma entails_zero_func_at {V : L.Variety} {p : L.Term (Fin 1)}
    (habs : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n),
      V.Entails
        (Term.func f fun j ↦
          if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
        (p.relabel (fun _ ↦ Fin.last n)))
    {β : Type*} {n : ℕ} (f : L.Functions n) (i₀ : Fin n) (ts : Fin n → L.Term β) (a : β)
    (hts : V.Entails (ts i₀) (p.relabel (fun _ ↦ a))) :
    V.Entails (Term.func f ts) (p.relabel (fun _ ↦ a)) := by
  have hcong : V.Entails (Term.func f ts)
      (Term.func f fun j ↦ if j = i₀ then p.relabel (fun _ ↦ a) else ts j) :=
    Variety.Entails.func f fun j ↦ by
      split_ifs with hj
      · exact hj ▸ hts
      · exact Variety.Entails.refl V _
  let τ : Fin (n + 1) → L.Term β := Fin.snoc ts (Term.var a)
  have hsub := (habs f i₀).subst τ
  have hrhs : (p.relabel (fun _ ↦ Fin.last n)).subst τ = p.relabel (fun _ ↦ a) := by
    rw [Term.subst_relabel, Term.relabel_eq_subst]; congr 1; ext k; simp [τ]
  have hlhs : (Term.func f fun j ↦
      if j = i₀ then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc).subst τ =
      Term.func f fun j ↦ if j = i₀ then p.relabel (fun _ ↦ a) else ts j := by
    simp only [Term.subst]; congr 1; ext j
    split_ifs
    · exact hrhs
    · simp [τ]
  rw [hlhs, hrhs] at hsub; exact hcong.trans hsub

private lemma entails_zero_of_varSet_mem {V : L.Variety} {p : L.Term (Fin 1)}
    (habs : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n),
      V.Entails
        (Term.func f fun j ↦
          if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
        (p.relabel (fun _ ↦ Fin.last n)))
    {α : Type*} {β : Type*} (t : L.Term α) {a : β} {i : α}
    (hi : i ∈ t.varSet) (σ : α → L.Term β)
    (hσ : V.Entails (σ i) (p.relabel (fun _ ↦ a))) :
    V.Entails (t.subst σ) (p.relabel (fun _ ↦ a)) := by
  induction t with
  | var b => rw [Term.varSet_var, Set.mem_singleton_iff] at hi; subst hi; exact hσ
  | func f ts ih =>
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (by rwa [Term.varSet_func] at hi)
      exact entails_zero_func_at habs f i₀ (fun j ↦ (ts j).subst σ) a (ih i₀ hi₀)

/-- Over a plural language `L`, the absorption identities `\eqref{E:zeroomega}` alone force `p`
to be constant in `V`, hence a zero term (`Maltsev_II.tex:616-620`). -/
theorem isConstantTerm_of_zeroEq_of_isPlural (hL : IsPlural L) {V : L.Variety}
    {p : L.Term (Fin 1)}
    (habs : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n),
      V.Entails
        (Term.func f fun j ↦
          if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
        (p.relabel (fun _ ↦ Fin.last n))) :
    V.IsConstantTerm p := by
  obtain ⟨t, ht0, ht1⟩ := hL.exists_binary_term
  let σ : Fin 2 → L.Term (Fin 1 ⊕ Fin 1) := ![p.relabel Sum.inl, p.relabel Sum.inr]
  have hL_eq : (fun _ : Fin 1 ↦ Sum.inl (0 : Fin 1)) = (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) :=
    funext fun k ↦ by fin_cases k; rfl
  have hR_eq : (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) = (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) :=
    funext fun k ↦ by fin_cases k; rfl
  have h0 : V.Entails (t.subst σ) (p.relabel Sum.inl) := hL_eq ▸
    entails_zero_of_varSet_mem habs t ht0 σ (by rw [hL_eq]; exact Variety.Entails.refl V _)
  have h1 : V.Entails (t.subst σ) (p.relabel Sum.inr) := hR_eq ▸
    entails_zero_of_varSet_mem habs t ht1 σ (by rw [hR_eq]; exact Variety.Entails.refl V _)
  exact Variety.isConstantTerm_iff.mpr (h0.symm.trans h1)

/-- **Case-1 Erratum 2 Disproof (`Maltsev_II.tex:612-615`)**: `\eqref{E:zerot}` fails when the
substituted variable `i` does not actually appear in `t`. In `csVariety`, `p = x₀ * x₀` is a
zero term, yet substituting `p` for the unused variable `x₁` in `t(x₀, x₁) = x₀` leaves `x₀`,
which is not `csVariety`-equivalent to `p(x₂)`. -/
theorem zerot_false_of_unused_var :
    IsZeroTerm csVariety (binMulTerm (Term.var (0 : Fin 1)) (Term.var 0)) ∧
      ¬ csVariety.Entails
        ((Term.var (0 : Fin 2) : binLanguage.Term (Fin 2)).subst fun j ↦
          if j = 1 then
            (binMulTerm (Term.var (0 : Fin 1)) (Term.var 0)).relabel (fun _ ↦ Fin.last 2)
          else Term.var j.castSucc)
        ((binMulTerm (Term.var (0 : Fin 1)) (Term.var 0)).relabel (fun _ ↦ Fin.last 2)) := by
  refine ⟨isZeroTerm_iff.mpr ⟨?_, fun {n} f i ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [Variety.isConstantTerm_iff, csVariety_entails_iff, binMulTerm_relabel', binMulTerm_relabel']
    exact Or.inr ⟨rfl, rfl⟩
  · match n, f with
    | 2, PUnit.unit => rw [csVariety_entails_iff, binMulTerm_relabel']; exact Or.inr ⟨rfl, rfl⟩
  · rw [csVariety_entails_iff] at h
    have hvar_eq : (Term.var (0 : Fin 2) : binLanguage.Term (Fin 2)).subst (fun j ↦
        if j = 1 then
          (binMulTerm (Term.var (0 : Fin 1)) (Term.var 0)).relabel (fun _ ↦ Fin.last 2)
        else Term.var j.castSucc) = Term.var 0 := by
      dsimp only [Term.subst]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)]; rfl
    rw [hvar_eq] at h
    rcases h with heq | ⟨hvar, _⟩
    · rw [binMulTerm_relabel'] at heq; cases heq
    · simp at hvar

/-- **Case-1 Erratum 2 Sharp Repair (`Maltsev_II.tex:612-615`)**: if `p` is a zero term of `V`
and variable `i` actually occurs in `t` (`i ∈ t.varSet`), then replacing `xᵢ` by `p(xₙ)` in `t`
is `V`-equivalent to `p(xₙ)`. -/
theorem IsZeroTerm.entails_subst_var {V : L.Variety} {p : L.Term (Fin 1)}
    (hp : IsZeroTerm V p) {n : ℕ} (t : L.Term (Fin n)) {i : Fin n} (hi : i ∈ t.varSet) :
    V.Entails
      (t.subst fun j ↦
        if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
      (p.relabel (fun _ ↦ Fin.last n)) :=
  entails_zero_of_varSet_mem (isZeroTerm_iff.mp hp).2 t hi _
    (by rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact Variety.Entails.refl V _)

/-- **Proposition `P:zeroterm`** (`Maltsev_II.tex:624-660`): in a polarized variety `V` over a
language with no nullary operations admitting a nontrivial polar identity `u = v`, all nontrivial
consequences of every set of polar identities are polar iff all nontrivial consequences of `u = v`
are polar iff `V` has a zero term. -/
theorem isZeroTerm_tfae_of_isPolarized [IsEmpty (L.Functions 0)] {V : L.Variety}
    (hpol : IsPolarized V) {m : ℕ} {u v : L.Term (Fin m)} (huv : IsPolarEquation V u v) :
    List.TFAE
      [∀ (S : Set L.FinEquation), (∀ e ∈ S, IsPolarEquation V e.2.1 e.2.2) →
         ∀ {n : ℕ} (s₁ s₂ : L.Term (Fin n)), s₁ ≠ s₂ → Derives S s₁ s₂ →
           IsPolarEquation V s₁ s₂,
       ∀ {n : ℕ} (s₁ s₂ : L.Term (Fin n)), s₁ ≠ s₂ →
         Derives ({⟨m, u, v⟩} : Set L.FinEquation) s₁ s₂ → IsPolarEquation V s₁ s₂,
       ∃ p : L.Term (Fin 1), IsZeroTerm V p] := by
  tfae_have 1 → 2 := fun h n s₁ s₂ hne hd ↦ h {⟨m, u, v⟩}
    (fun e he ↦ by rw [Set.mem_singleton_iff] at he; subst he; exact huv) s₁ s₂ hne hd
  tfae_have 2 → 3 := fun h2 ↦ by
    obtain ⟨huv_ne, _, hu_c, _, hu_i, _⟩ := isPolarEquation_iff.mp huv
    let p : L.Term (Fin 1) := u.relabel (fun _ ↦ 0)
    refine ⟨p, isZeroTerm_iff.mpr ⟨hu_c.relabel _, fun {n} f i ↦ ?_⟩⟩
    let lhs : L.Term (Fin (n + m)) :=
      Term.func f fun j ↦ if j = i then u.relabel (Fin.natAdd n) else Term.var (Fin.castAdd m j)
    let rhs : L.Term (Fin (n + m)) :=
      Term.func f fun j ↦ if j = i then v.relabel (Fin.natAdd n) else Term.var (Fin.castAdd m j)
    have hne : lhs ≠ rhs := by
      intro hEq
      have harg := congrFun (eq_of_heq (Term.func.inj hEq).2.2) i; simp only [ite_true] at harg
      let g : Fin (n + m) → Fin m := Fin.addCases (fun _ ↦ ⟨0, by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact False.elim ((isEmpty_term_fin_zero (L := L)).false u)
        · exact hm⟩) id
      have hrel := congrArg (Term.relabel g) harg
      rw [Term.relabel_relabel, Term.relabel_relabel, show g ∘ Fin.natAdd n = id from
        funext fun k ↦ by simp [g], Term.relabel_id, Term.relabel_id] at hrel
      exact huv_ne hrel
    have hder : Derives ({⟨m, u, v⟩} : Set L.FinEquation) lhs rhs :=
      Derives.func f fun j ↦ by
        split_ifs
        · rw [Term.relabel_eq_subst, Term.relabel_eq_subst]
          exact Derives.of_mem (Set.mem_singleton _) _
        · exact Derives.refl _
    have hent_u := hpol.entails_of_isTermIdempotent
      (isPolarEquation_iff.mp (h2 lhs rhs hne hder)).2.2.2.2.1 (hu_i.relabel (Fin.natAdd n))
    let σ : Fin (n + m) → L.Term (Fin (n + 1)) :=
      Fin.addCases (fun j ↦ Term.var j.castSucc) (fun _ ↦ Term.var (Fin.last n))
    have hsub := hent_u.subst σ
    have hrhs_eq : (u.relabel (Fin.natAdd n)).subst σ = p.relabel (fun _ ↦ Fin.last n) := by
      rw [Term.subst_relabel, Term.relabel_relabel, Term.relabel_eq_subst]
      congr 1; ext k; simp [σ]
    have hlhs_eq : lhs.subst σ = Term.func f fun j ↦
        if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc := by
      simp only [lhs, Term.subst]; congr 1; ext j
      split_ifs
      · exact hrhs_eq
      · simp [σ]
    rwa [hlhs_eq, hrhs_eq] at hsub
  tfae_have 3 → 1 := fun ⟨p, hp⟩ S hS n s₁ s₂ hne hd ↦ by
    have hp_pol := hp.isPolarTerm; obtain ⟨_, habs⟩ := isZeroTerm_iff.mp hp
    have hder : ∀ {t₁ t₂ : L.Term (Fin n)}, Derives S t₁ t₂ → t₁ = t₂ ∨
        (V.IsConstantTerm t₁ ∧ V.IsTermIdempotent t₁ ∧
          V.IsConstantTerm t₂ ∧ V.IsTermIdempotent t₂) := by
      intro t₁ t₂ hd'; induction hd' with
      | of_mem he σ =>
          obtain ⟨_, _, hsc, htc, hsi, hti⟩ := isPolarEquation_iff.mp (hS _ he)
          exact Or.inr ⟨hsc.subst_term σ, hsi.subst σ, htc.subst_term σ, hti.subst σ⟩
      | refl _ => exact Or.inl rfl
      | symm _ ih =>
          rcases ih with rfl | ⟨hc1, hi1, hc2, hi2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hc2, hi2, hc1, hi1⟩
      | trans _ _ ih₁ ih₂ =>
          rcases ih₁ with rfl | ⟨hc1, hi1, hc2, hi2⟩
          · exact ih₂
          · rcases ih₂ with rfl | ⟨_, _, hc3, hi3⟩
            · exact Or.inr ⟨hc1, hi1, hc2, hi2⟩
            · exact Or.inr ⟨hc1, hi1, hc3, hi3⟩
      | func f _ ih =>
          rename_i k ts₁ ts₂ _; by_cases hall : ∀ i : Fin k, ts₁ i = ts₂ i
          · exact Or.inl (congrArg (Term.func f) (funext hall))
          · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
            rcases ih i₀ with heq | ⟨_, hi1, _, hi2⟩
            · exact absurd heq hi₀
            · rcases Nat.eq_zero_or_pos n with rfl | hn
              · exact False.elim ((isEmpty_term_fin_zero (L := L)).false (Term.func f ts₁))
              · let a : Fin n := ⟨0, hn⟩
                have hp_c := (isPolarTerm_iff.mp hp_pol).1.relabel (fun _ : Fin 1 ↦ a)
                have hp_i := (isPolarTerm_iff.mp hp_pol).2.relabel (fun _ : Fin 1 ↦ a)
                have he1 := entails_zero_func_at habs f i₀ ts₁ a
                  (hpol.entails_of_isTermIdempotent hi1 hp_i)
                have he2 := entails_zero_func_at habs f i₀ ts₂ a
                  (hpol.entails_of_isTermIdempotent hi2 hp_i)
                exact Or.inr ⟨hp_c.of_entails he1.symm, hp_i.of_entails he1.symm,
                  hp_c.of_entails he2.symm, hp_i.of_entails he2.symm⟩
    rcases hder hd with rfl | ⟨hc1, hi1, hc2, hi2⟩
    · exact absurd rfl hne
    · exact isPolarEquation_iff.mpr ⟨hne, Variety.entails_iff.mpr (hd.cut fun e he ↦
        Variety.entails_iff.mp (isPolarEquation_iff.mp (hS e he)).2.1), hc1, hc2, hi1, hi2⟩
  tfae_finish

end ZeroTermsAndPropZeroterm

end Papers.arxiv_2404_08843
