module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Bhayat, Martin Suda, "A Higher-Order
   Vampire (Short Paper)", arXiv:2407.05208, https://arxiv.org/abs/2407.05208. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.LineProof
public import Papers.arxiv_2407_05208.Unification

/-!
# Depth-Bounded Higher-Order Superposition Calculus and Henkin Soundness

This module formalizes the higher-order superposition calculus with depth-bounded unification
constraints from Section 3 of Ahmed Bhayat and Martin Suda, *A Higher-Order Vampire (Short Paper)*
(`arXiv:2407.05208`, `main.tex:201-342`), built directly over `Cslib.Logic.PL.LineRule` and
`Cslib.Logic.PL.LineProof`.

## Main definitions

* `CalculusParams`: depth bound `n`, literal selection function (never selecting flex-flex
  literals, `main.tex:206-208`), term ordering `≻`, and literal ordering.
* `CalculusParams.Eligible`, `CalculusParams.StrictlyEligible`: literal eligibility with respect
  to a substitution `σ` (`main.tex:204-205`).
* `HOSupStep`, `hoSupRules`: the complete set of inference rules `Sup`, `EqFact`, `EqRes`,
  `ArgCong`, `FlexFlexSimp`, depth-0 `Imitate` and `Project`, and β-normalization `BetaSimp`
  (`main.tex:213-309, 368`), packaged as `Set (Cslib.Logic.PL.LineRule (Clause ...))`.
* `DepthZeroRefutationallyComplete`: the paper's open completeness hypothesis for the depth-0
  variant (`main.tex:334-341`), stated as a `Prop` predicate (not an axiom).

## Main results

* `sup_sound`, `eqFact_sound`, `eqRes_sound`, `argCong_sound`, `flexFlexSimp_sound`,
  `imitate_sound`, `project_sound`, `betaSimp_sound`: Henkin soundness of each inference rule.
* `hoSupRules_sound`, `calculus_sound`, `calculus_refutationally_sound`: global and refutational
  soundness of the full calculus with respect to general Henkin semantics (`main.tex:332-333`),
  discharged via `Cslib.Logic.PL.LineProof.holds`.
* `calculus_sound_nonvacuous`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.LambdaCalculus.LocallyNameless.Stlc
open Cslib.Logic.PL

universe uB uT uC uV uM

/-! ### Calculus Parameters: Depth Bound, Selection Function, and Ordering -/

/-- Configuration parameters of the depth-bounded higher-order superposition calculus
(`main.tex:204-208, 289`). -/
public structure CalculusParams (Base : Type uB) (TVar : Type uT)
    (Const : Type uC) (Var : Type uV) where
  /-- Unification depth bound `n` (`hol_unif_depth`, `main.tex:289`). -/
  depth : ℕ
  /-- Literal selection predicate on clauses (`main.tex:204`). -/
  selected : Clause Base TVar Const Var → Literal Base TVar Const Var → Prop
  /-- Flex-flex literals are never selected (`main.tex:206-208`). -/
  no_select_flexFlex : ∀ C L, selected C L → ¬ L.IsFlexFlex
  /-- Strict term ordering `≻` (`main.tex:204`). -/
  termGt : Term Base TVar Const Var → Term Base TVar Const Var → Prop
  /-- Strict literal ordering lifted from `≻` (`main.tex:204`). -/
  litGt : Literal Base TVar Const Var → Literal Base TVar Const Var → Prop

namespace CalculusParams

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}

/-- A literal `L` is eligible in clause `C` with respect to substitution `σ` if it is selected,
or if nothing is selected in `C` and `Lσ` is maximal in `Cσ` (`main.tex:204-205`). -/
public def Eligible (params : CalculusParams Base TVar Const Var)
    (C : Clause Base TVar Const Var) (L : Literal Base TVar Const Var)
    (σ : Term.Subst Base TVar Const Var) : Prop :=
  params.selected C L ∨
    ((∀ L' ∈ C, ¬ params.selected C L') ∧
      ∀ L' ∈ C, ¬ params.litGt (L'.subst σ) (L.subst σ))

theorem eligible_iff {params : CalculusParams Base TVar Const Var}
    {C : Clause Base TVar Const Var} {L : Literal Base TVar Const Var}
    {σ : Term.Subst Base TVar Const Var} :
    params.Eligible C L σ ↔
      params.selected C L ∨
        ((∀ L' ∈ C, ¬ params.selected C L') ∧
          ∀ L' ∈ C, ¬ params.litGt (L'.subst σ) (L.subst σ)) := Iff.rfl

/-- A literal `L` is strictly eligible in clause `C` with respect to substitution `σ` if it is
selected, or if nothing is selected in `C` and `Lσ` is strictly maximal in `Cσ`
(`main.tex:204-205, 229`). -/
public def StrictlyEligible (params : CalculusParams Base TVar Const Var)
    (C : Clause Base TVar Const Var) (L : Literal Base TVar Const Var)
    (σ : Term.Subst Base TVar Const Var) : Prop :=
  params.selected C L ∨
    ((∀ L' ∈ C, ¬ params.selected C L') ∧
      ∀ L' ∈ C, L' ≠ L → ¬ params.litGt (L'.subst σ) (L.subst σ) ∧ L'.subst σ ≠ L.subst σ)

theorem strictlyEligible_iff {params : CalculusParams Base TVar Const Var}
    {C : Clause Base TVar Const Var} {L : Literal Base TVar Const Var}
    {σ : Term.Subst Base TVar Const Var} :
    params.StrictlyEligible C L σ ↔
      params.selected C L ∨
        ((∀ L' ∈ C, ¬ params.selected C L') ∧
          ∀ L' ∈ C, L' ≠ L → ¬ params.litGt (L'.subst σ) (L.subst σ) ∧
            L'.subst σ ≠ L.subst σ) := Iff.rfl

/-- Canonical trivial-ordering / empty-selection parameter set at depth `n` (useful for
constructing concrete derivations when ordering restrictions are non-binding). -/
@[expose] public def permissive (n : ℕ) : CalculusParams Base TVar Const Var where
  depth := n
  selected := fun _ _ ↦ False
  no_select_flexFlex := fun _ _ h ↦ h.elim
  termGt := fun _ _ ↦ False
  litGt := fun _ _ ↦ False

theorem permissive_eligible (n : ℕ) (C : Clause Base TVar Const Var)
    (L : Literal Base TVar Const Var) (σ : Term.Subst Base TVar Const Var) :
    (permissive n).Eligible C L σ :=
  Or.inr ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Structural size of a higher-order term (used to build a concrete non-flat ordering). -/
@[expose] public def termSize : Term Base TVar Const Var → ℕ
  | .fvar _ _ => 1
  | .bvar _ => 1
  | .const _ _ => 1
  | .app s t => termSize s + termSize t + 1
  | .lam _ b => termSize b + 1

/-- Structural size of a literal. -/
@[expose] public def litSize (L : Literal Base TVar Const Var) : ℕ :=
  termSize L.lhs + termSize L.rhs

@[simp]
theorem termSize_fvar (x : Var) (τ : PolyTy Base TVar) :
    termSize (Term.fvar x τ : Term Base TVar Const Var) = 1 := rfl

@[simp]
theorem termSize_bvar (i : ℕ) :
    termSize (Term.bvar i : Term Base TVar Const Var) = 1 := rfl

@[simp]
theorem termSize_const (c : Const) (args : List (PolyTy Base TVar)) :
    termSize (Term.const c args : Term Base TVar Const Var) = 1 := rfl

@[simp]
theorem termSize_app (s t : Term Base TVar Const Var) :
    termSize (Term.app s t) = termSize s + termSize t + 1 := rfl

@[simp]
theorem termSize_lam (τ : PolyTy Base TVar) (b : Term Base TVar Const Var) :
    termSize (Term.lam τ b) = termSize b + 1 := rfl

/-- Concrete non-degenerate parameters selecting all negative non-flex-flex literals and ordering
terms/literals by structural size. -/
@[expose] public def sizeParams (n : ℕ) : CalculusParams Base TVar Const Var where
  depth := n
  selected := fun C L ↦ L ∈ C ∧ L.polarity = false ∧ ¬ L.IsFlexFlex
  no_select_flexFlex := fun _ _ h hff ↦ h.2.2 hff
  termGt := fun s t ↦ termSize t < termSize s
  litGt := fun L₁ L₂ ↦ litSize L₂ < litSize L₁

@[simp]
theorem sizeParams_termGt (n : ℕ) (s t : Term Base TVar Const Var) :
    (sizeParams (Base := Base) (TVar := TVar) (Const := Const) (Var := Var) n).termGt s t ↔
      termSize t < termSize s := Iff.rfl

end CalculusParams

/-! ### Inference Rules of the Calculus (`main.tex:213-309, 368`) -/

/-- Individual inference rules of the higher-order superposition calculus (`main.tex:213-309`)
together with β-normalization (`main.tex:368`). -/
public inductive HOSupStep {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
    (sig : Const → PolyScheme Base) (params : CalculusParams Base TVar Const Var) :
    LineRule (Clause Base TVar Const Var) → Prop
  /-- **Sup** (`main.tex:213-230`): higher-order superposition into a non-variable first-order
  subterm `s⟨u⟩` using a depth-bounded constrained preunifier `unif ∈ U_n(t, u)`. -/
  | sup
      (D₁ D₂ C₁ C₂ : Clause Base TVar Const Var)
      (t t' u s' : Term Base TVar Const Var) (ctx : FOCtx Base TVar Const Var) (pol : Bool)
      (k : ℕ) (unif : ConstrainedUnifier Base TVar Const Var)
      (hD : Clause.WellTyped sig (D₁ ++ Literal.pos t t' :: D₂))
      (hC : Clause.WellTyped sig (C₁ ++ ⟨ctx.plug u, s', pol⟩ :: C₂))
      (hu_nonvar : ¬ u.IsVar)
      (hdepth : k ≤ params.depth)
      (hunif : PreunifyPath sig k (ConstrainedUnifier.init t u) unif)
      (hty_tu : ∃ τ, HasType sig [] t τ ∧ HasType sig [] u τ)
      (heligD : params.StrictlyEligible (D₁ ++ Literal.pos t t' :: D₂)
        (Literal.pos t t') unif.subst)
      (heligC : params.Eligible (C₁ ++ ⟨ctx.plug u, s', pol⟩ :: C₂)
        ⟨ctx.plug u, s', pol⟩ unif.subst)
      (hord1 : ¬ params.termGt (t'.subst unif.subst) (t.subst unif.subst))
      (hord2 : ¬ params.termGt (s'.subst unif.subst) ((ctx.plug u).subst unif.subst)) :
      HOSupStep sig params
        ⟨[D₁ ++ Literal.pos t t' :: D₂, C₁ ++ ⟨ctx.plug u, s', pol⟩ :: C₂],
          Clause.subst unif.subst ((C₁ ++ C₂) ++ (D₁ ++ D₂) ++ [⟨ctx.plug t', s', pol⟩]) ++
            unif.constraints⟩
  /-- **EqFact** (`main.tex:236-241, 259-260`): equality factoring on two positive literals
  `t ≈ t'` and `s ≈ s'` via `unif ∈ U_n(t, s)`. -/
  | eqFact
      (C₁ C₂ : Clause Base TVar Const Var)
      (t t' s s' : Term Base TVar Const Var)
      (k : ℕ) (unif : ConstrainedUnifier Base TVar Const Var)
      (hC : Clause.WellTyped sig (C₁ ++ Literal.pos t t' :: C₂))
      (hmem_s : Literal.pos s s' ∈ C₁ ++ C₂)
      (hdepth : k ≤ params.depth)
      (hunif : PreunifyPath sig k (ConstrainedUnifier.init t s) unif)
      (hty_ts : ∃ τ, HasType sig [] t τ ∧ HasType sig [] s τ)
      (helig : params.Eligible (C₁ ++ Literal.pos t t' :: C₂) (Literal.pos s s') unif.subst) :
      HOSupStep sig params
        ⟨[C₁ ++ Literal.pos t t' :: C₂],
          Clause.subst unif.subst (C₁ ++ C₂ ++ [Literal.neg t' s']) ++ unif.constraints⟩
  /-- **EqRes** (`main.tex:248-253, 259-261`): equality resolution on a negative literal `s ≉ s'`
  via `unif ∈ U_n(s, s')`. -/
  | eqRes
      (C₁ C₂ : Clause Base TVar Const Var)
      (s s' : Term Base TVar Const Var)
      (k : ℕ) (unif : ConstrainedUnifier Base TVar Const Var)
      (hC : Clause.WellTyped sig (C₁ ++ Literal.neg s s' :: C₂))
      (hdepth : k ≤ params.depth)
      (hunif : PreunifyPath sig k (ConstrainedUnifier.init s s') unif)
      (helig : params.Eligible (C₁ ++ Literal.neg s s' :: C₂) (Literal.neg s s') unif.subst) :
      HOSupStep sig params
        ⟨[C₁ ++ Literal.neg s s' :: C₂],
          Clause.subst unif.subst (C₁ ++ C₂) ++ unif.constraints⟩
  /-- **ArgCong** (`main.tex:269-273, 287-288`): polymorphic argument congruence applying type
  unifier `θ` and a fresh variable `x : τ₁`. -/
  | argCong
      (C₁ C₂ : Clause Base TVar Const Var)
      (s s' : Term Base TVar Const Var)
      (τ τ₁ τ₂ : PolyTy Base TVar) (θ : TVar → PolyTy Base TVar) (x : Var)
      (hC : Clause.WellTyped sig (C₁ ++ Literal.pos s s' :: C₂))
      (hs : HasType sig [] s τ) (hs' : HasType sig [] s' τ)
      (hθ : tySubst θ τ = .arrow τ₁ τ₂)
      (helig : params.Eligible (C₁ ++ Literal.pos s s' :: C₂) (Literal.pos s s') Term.idSubst)
      (hfresh : (x, τ₁) ∉ (Clause.substTy θ (C₁ ++ Literal.pos s s' :: C₂)).freeVars) :
      HOSupStep sig params
        ⟨[C₁ ++ Literal.pos s s' :: C₂],
          Clause.substTy θ (C₁ ++ C₂) ++
            [Literal.pos (.app (s.substTy θ) (.fvar x τ₁)) (.app (s'.substTy θ) (.fvar x τ₁))]⟩
  /-- **FlexFlexSimp** (`main.tex:263-264, 277-282`): derives `⊥` from any clause containing
  only flex-flex literals. -/
  | flexFlexSimp
      (C : Clause Base TVar Const Var)
      (hC : Clause.WellTyped sig C)
      (hff : Clause.AllFlexFlex C) :
      HOSupStep sig params ⟨[C], Clause.empty⟩
  /-- **Imitate** (`main.tex:289-298, 308-309`): depth-0 head-variable imitation rule. -/
  | imitate
      (C₁ C₂ : Clause Base TVar Const Var)
      (x : Var) (argTys subArgTys : List (PolyTy Base TVar)) (ret : PolyTy Base TVar)
      (ss ts : List (Term Base TVar Const Var))
      (c : Const) (tyArgs : List (PolyTy Base TVar)) (hlen : tyArgs.length = (sig c).arity)
      (freshVars : List (Var × PolyTy Base TVar))
      (hdepth0 : params.depth = 0)
      (hC : Clause.WellTyped sig
        (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts) :: C₂))
      (hconst : (sig c).inst tyArgs hlen = arrowList subArgTys ret)
      (hfresh_ty : List.Forall₂ (fun z σ ↦ z.2 = arrowList argTys σ) freshVars subArgTys)
      (hfresh_var : ∀ z ∈ freshVars,
        z ∉ (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts) :: C₂).freeVars)
      (helig : params.Eligible
        (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts) :: C₂)
        (Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts))
        Term.idSubst) :
      HOSupStep sig params
        ⟨[C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
            (Term.appSpine (.const c tyArgs) ts) :: C₂],
          Clause.subst (singleSubst x (arrowList argTys ret)
            (imitateTerm argTys c tyArgs freshVars))
            (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
              (Term.appSpine (.const c tyArgs) ts) :: C₂)⟩
  /-- **Project** (`main.tex:289-291, 300-309`): depth-0 head-variable projection rule. -/
  | project
      (C₁ C₂ : Clause Base TVar Const Var)
      (x : Var) (argTys subArgTys : List (PolyTy Base TVar)) (ret : PolyTy Base TVar)
      (idx : Fin argTys.length)
      (ss ts : List (Term Base TVar Const Var))
      (c : Const) (tyArgs : List (PolyTy Base TVar))
      (freshVars : List (Var × PolyTy Base TVar))
      (hdepth0 : params.depth = 0)
      (hC : Clause.WellTyped sig
        (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts) :: C₂))
      (hidx : argTys[idx.val] = arrowList subArgTys ret)
      (hfresh_ty : List.Forall₂ (fun z σ ↦ z.2 = arrowList argTys σ) freshVars subArgTys)
      (hfresh_var : ∀ z ∈ freshVars,
        z ∉ (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts) :: C₂).freeVars)
      (helig : params.Eligible
        (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts) :: C₂)
        (Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
          (Term.appSpine (.const c tyArgs) ts))
        Term.idSubst) :
      HOSupStep sig params
        ⟨[C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
            (Term.appSpine (.const c tyArgs) ts) :: C₂],
          Clause.subst (singleSubst x (arrowList argTys ret)
            (projectTerm argTys idx freshVars))
            (C₁ ++ Literal.neg (Term.appSpine (.fvar x (arrowList argTys ret)) ss)
              (Term.appSpine (.const c tyArgs) ts) :: C₂)⟩
  /-- **BetaSimp** (`main.tex:368`): simplify any literal by multi-step β-reduction. -/
  | betaSimp
      (C₁ C₂ : Clause Base TVar Const Var)
      (s s' t t' : Term Base TVar Const Var) (pol : Bool)
      (hC : Clause.WellTyped sig (C₁ ++ ⟨s, t, pol⟩ :: C₂))
      (hs : Term.BetaRed s s') (ht : Term.BetaRed t t') :
      HOSupStep sig params
        ⟨[C₁ ++ ⟨s, t, pol⟩ :: C₂], C₁ ++ ⟨s', t', pol⟩ :: C₂⟩

/-- The inference rule set of the depth-bounded higher-order superposition calculus as a set of
`Cslib.Logic.PL.LineRule`s. -/
@[expose] public def hoSupRules {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (sig : Const → PolyScheme Base)
    (params : CalculusParams Base TVar Const Var) :
    Set (LineRule (Clause Base TVar Const Var)) :=
  { r | HOSupStep sig params r }

/-! ### Rule-by-Rule Henkin Soundness Proofs (`main.tex:332-333`) -/

section Soundness

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- Helper: splitting satisfaction of `C₁ ++ L :: C₂` into `C₁ ++ C₂` or `L`. -/
private theorem satisfiedAt_split {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {C₁ C₂ : Clause Base TVar Const Var} {L : Literal Base TVar Const Var}
    (h : Clause.SatisfiedAt M θ ρ (C₁ ++ L :: C₂)) :
    Clause.SatisfiedAt M θ ρ (C₁ ++ C₂) ∨ L.Satisfied M θ ρ := by
  rw [Clause.satisfiedAt_iff] at h
  obtain ⟨L', hmem, hsat⟩ := h
  rcases List.mem_append.mp hmem with h1 | h2
  · exact Or.inl (Clause.satisfiedAt_iff.mpr ⟨L', List.mem_append_left C₂ h1, hsat⟩)
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact Or.inr hsat
    · exact Or.inl (Clause.satisfiedAt_iff.mpr ⟨L', List.mem_append_right C₁ h2', hsat⟩)

/-- Helper: well-typedness of `C₁ ++ C₂` from `C₁ ++ L :: C₂`. -/
private theorem wellTyped_remove {C₁ C₂ : Clause Base TVar Const Var}
    {L : Literal Base TVar Const Var}
    (hC : Clause.WellTyped sig (C₁ ++ L :: C₂)) :
    Clause.WellTyped sig (C₁ ++ C₂) := by
  rw [Clause.wellTyped_iff] at hC ⊢
  intro L' hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hC L' (List.mem_append_left _ h1)
  · exact hC L' (List.mem_append_right _ (List.mem_cons_of_mem _ h2))

/-- **Soundness of `Sup`** (`main.tex:213-230, 332-333`). -/
theorem sup_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {D₁ D₂ C₁ C₂ : Clause Base TVar Const Var}
    {t t' u s' : Term Base TVar Const Var} {ctx : FOCtx Base TVar Const Var} {pol : Bool}
    {k : ℕ} {unif : ConstrainedUnifier Base TVar Const Var}
    (hD : Clause.WellTyped sig (D₁ ++ Literal.pos t t' :: D₂))
    (hC : Clause.WellTyped sig (C₁ ++ ⟨ctx.plug u, s', pol⟩ :: C₂))
    (hunif : PreunifyPath sig k (ConstrainedUnifier.init t u) unif)
    (hty_tu : ∃ τ, HasType sig [] t τ ∧ HasType sig [] u τ)
    (hMD : M.SatisfiesClause (D₁ ++ Literal.pos t t' :: D₂))
    (hMC : M.SatisfiesClause (C₁ ++ ⟨ctx.plug u, s', pol⟩ :: C₂)) :
    M.SatisfiesClause
      (Clause.subst unif.subst ((C₁ ++ C₂) ++ (D₁ ++ D₂) ++ [⟨ctx.plug t', s', pol⟩]) ++
        unif.constraints) := by
  obtain ⟨τ_tu, ht_ty, hu_ty⟩ := hty_tu
  have hsound : ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig t u unif :=
    preunifyPath_sound ht_ty hu_ty hunif
  have hσ := hsound.wellTypedSubst
  have hL_D : (Literal.pos t t').WellTyped sig :=
    (Clause.wellTyped_iff.mp hD) _ (List.mem_append_right _ (List.mem_cons_self ..))
  have hL_C : (Literal.mk (ctx.plug u) s' pol).WellTyped sig :=
    (Clause.wellTyped_iff.mp hC) _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨τ_t, ht_ty', ht'_ty⟩ := Literal.wellTyped_iff.mp hL_D
  have hτ_eq : τ_t = τ_tu := ht_ty'.unique ht_ty
  subst hτ_eq
  obtain ⟨τ_s, hsu_ty, hs'_ty⟩ := Literal.wellTyped_iff.mp hL_C
  have hD_rem := wellTyped_remove hD
  have hC_rem := wellTyped_remove hC
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  rw [Clause.satisfiedAt_append]
  rcases hsound.constraints_or_eq M θ ρ hρ with hcon | heq_tu
  · exact Or.inr hcon
  · left
    have hρ' := pullAssign_wellTyped hρ hσ
    have hD_sat := (HenkinModel.satisfiesClause_iff.mp hMD) θ (pullAssign M θ ρ unif.subst) hρ'
    have hC_sat := (HenkinModel.satisfiesClause_iff.mp hMC) θ (pullAssign M θ ρ unif.subst) hρ'
    rcases satisfiedAt_split hC_sat with hC_rem_sat | hsu_sat
    · rw [Clause.subst_append, Clause.subst_append, Clause.satisfiedAt_append,
        Clause.satisfiedAt_append]
      exact Or.inl (Or.inl ((Clause.satisfiedAt_subst_iff hC_rem hρ hσ).mpr hC_rem_sat))
    · rcases satisfiedAt_split hD_sat with hD_rem_sat | htt'_sat
      · rw [Clause.subst_append, Clause.subst_append, Clause.satisfiedAt_append,
          Clause.satisfiedAt_append]
        exact Or.inl (Or.inr ((Clause.satisfiedAt_subst_iff hD_rem hρ hσ).mpr hD_rem_sat))
      · rw [Clause.subst_append, Clause.subst_append, Clause.satisfiedAt_append]
        right
        -- Substitute into `t ≈ t'` and `s⟨u⟩ ˙≈ s'`
        have htt'_sub : (Literal.pos t t').subst unif.subst |>.Satisfied M θ ρ :=
          (Literal.satisfied_subst_iff hL_D hρ hσ).mpr htt'_sat
        have hsu_sub : (Literal.mk (ctx.plug u) s' pol).subst unif.subst |>.Satisfied M θ ρ :=
          (Literal.satisfied_subst_iff hL_C hρ hσ).mpr hsu_sat
        obtain ⟨vt, hvt_l, hvt_r⟩ := Literal.satisfied_pos_iff.mp htt'_sub
        have heq_ut' :
            evalClosed M θ ρ (u.subst unif.subst) = evalClosed M θ ρ (t'.subst unif.subst) :=
          heq_tu.symm.trans (hvt_l.trans hvt_r.symm)
        have hctx_ty : HasType sig [] ((ctx.subst unif.subst).plug (u.subst unif.subst)) τ_s := by
          rw [← FOCtx.plug_subst]
          exact hsu_ty.subst hσ
        have hcong :
            evalClosed M θ ρ ((ctx.plug u).subst unif.subst) =
              evalClosed M θ ρ ((ctx.plug t').subst unif.subst) := by
          rw [FOCtx.plug_subst, FOCtx.plug_subst]
          exact evalClosed_foCtx_congr (ctx.subst unif.subst) hctx_ty
            (hu_ty.subst hσ) (ht'_ty.subst hσ) heq_ut' hρ
        rw [Clause.satisfiedAt_iff]
        refine ⟨(Literal.mk (ctx.plug t') s' pol).subst unif.subst, by simp, ?_⟩
        exact (Literal.satisfied_congr hcong rfl).mp hsu_sub

/-- **Soundness of `EqFact`** (`main.tex:236-241, 332-333`). -/
theorem eqFact_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C₁ C₂ : Clause Base TVar Const Var}
    {t t' s s' : Term Base TVar Const Var}
    {k : ℕ} {unif : ConstrainedUnifier Base TVar Const Var}
    (hC : Clause.WellTyped sig (C₁ ++ Literal.pos t t' :: C₂))
    (hmem_s : Literal.pos s s' ∈ C₁ ++ C₂)
    (hunif : PreunifyPath sig k (ConstrainedUnifier.init t s) unif)
    (hty_ts : ∃ τ, HasType sig [] t τ ∧ HasType sig [] s τ)
    (hMC : M.SatisfiesClause (C₁ ++ Literal.pos t t' :: C₂)) :
    M.SatisfiesClause
      (Clause.subst unif.subst (C₁ ++ C₂ ++ [Literal.neg t' s']) ++ unif.constraints) := by
  obtain ⟨τ_ts, ht_ty, hs_ty⟩ := hty_ts
  have hsound : ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig t s unif :=
    preunifyPath_sound ht_ty hs_ty hunif
  have hσ := hsound.wellTypedSubst
  have hL_t : (Literal.pos t t').WellTyped sig :=
    (Clause.wellTyped_iff.mp hC) _ (List.mem_append_right _ (List.mem_cons_self ..))
  have hC_rem := wellTyped_remove hC
  have hL_s : (Literal.pos s s').WellTyped sig := (Clause.wellTyped_iff.mp hC_rem) _ hmem_s
  obtain ⟨τ_t, ht_ty', ht'_ty⟩ := Literal.wellTyped_iff.mp hL_t
  obtain ⟨τ_s, hs_ty', hs'_ty⟩ := Literal.wellTyped_iff.mp hL_s
  have hτ1 : τ_t = τ_ts := ht_ty'.unique ht_ty
  have hτ2 : τ_s = τ_ts := hs_ty'.unique hs_ty
  subst hτ1; subst hτ2
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  rw [Clause.satisfiedAt_append]
  rcases hsound.constraints_or_eq M θ ρ hρ with hcon | heq_ts
  · exact Or.inr hcon
  · left
    have hρ' := pullAssign_wellTyped hρ hσ
    have hC_sat := (HenkinModel.satisfiesClause_iff.mp hMC) θ (pullAssign M θ ρ unif.subst) hρ'
    rcases satisfiedAt_split hC_sat with hC_rem_sat | htt'_sat
    · rw [Clause.subst_append, Clause.satisfiedAt_append]
      exact Or.inl ((Clause.satisfiedAt_subst_iff hC_rem hρ hσ).mpr hC_rem_sat)
    · have htt'_sub : (Literal.pos t t').subst unif.subst |>.Satisfied M θ ρ :=
        (Literal.satisfied_subst_iff hL_t hρ hσ).mpr htt'_sat
      obtain ⟨vt, hvt_l, hvt_r⟩ := Literal.satisfied_pos_iff.mp htt'_sub
      obtain ⟨vs', hvs'_eq, _⟩ := evalClosed_eq_some (hs'_ty.subst hσ) hρ
      classical
      by_cases hveq : vt = vs'
      · -- `t'σ = s'σ`, so `sσ = tσ = t'σ = s'σ`, hence `sσ ≈ s'σ` holds in `C₁ ++ C₂`!
        rw [Clause.subst_append, Clause.satisfiedAt_append]
        left
        rw [Clause.satisfiedAt_iff]
        refine ⟨(Literal.pos s s').subst unif.subst, List.mem_map_of_mem hmem_s, ?_⟩
        exact Literal.satisfied_pos_iff.mpr
          ⟨vs', heq_ts.symm.trans (hvt_l.trans (congrArg some hveq)), hvs'_eq⟩
      · -- `t'σ ≠ s'σ`, so `t'σ ≉ s'σ` holds!
        rw [Clause.subst_append, Clause.satisfiedAt_append]
        right
        rw [Clause.satisfiedAt_iff]
        refine ⟨(Literal.neg t' s').subst unif.subst, by simp, ?_⟩
        exact Literal.satisfied_neg_iff.mpr ⟨vt, vs', hvt_r, hvs'_eq, hveq⟩

/-- **Soundness of `EqRes`** (`main.tex:248-253, 332-333`). -/
theorem eqRes_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C₁ C₂ : Clause Base TVar Const Var}
    {s s' : Term Base TVar Const Var}
    {k : ℕ} {unif : ConstrainedUnifier Base TVar Const Var}
    (hC : Clause.WellTyped sig (C₁ ++ Literal.neg s s' :: C₂))
    (hunif : PreunifyPath sig k (ConstrainedUnifier.init s s') unif)
    (hMC : M.SatisfiesClause (C₁ ++ Literal.neg s s' :: C₂)) :
    M.SatisfiesClause (Clause.subst unif.subst (C₁ ++ C₂) ++ unif.constraints) := by
  have hL : (Literal.neg s s').WellTyped sig :=
    (Clause.wellTyped_iff.mp hC) _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨τ, hs_ty, hs'_ty⟩ := Literal.wellTyped_iff.mp hL
  have hsound : ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s s' unif :=
    preunifyPath_sound hs_ty hs'_ty hunif
  have hσ := hsound.wellTypedSubst
  have hC_rem := wellTyped_remove hC
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  rw [Clause.satisfiedAt_append]
  rcases hsound.constraints_or_eq M θ ρ hρ with hcon | heq_ss'
  · exact Or.inr hcon
  · left
    have hρ' := pullAssign_wellTyped hρ hσ
    have hC_sat := (HenkinModel.satisfiesClause_iff.mp hMC) θ (pullAssign M θ ρ unif.subst) hρ'
    rcases satisfiedAt_split hC_sat with hC_rem_sat | hneq_sat
    · exact (Clause.satisfiedAt_subst_iff hC_rem hρ hσ).mpr hC_rem_sat
    · have hneq_sub : (Literal.neg s s').subst unif.subst |>.Satisfied M θ ρ :=
        (Literal.satisfied_subst_iff hL hρ hσ).mpr hneq_sat
      obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := Literal.satisfied_neg_iff.mp hneq_sub
      exact absurd (Option.some.inj (hv₁.symm.trans (heq_ss'.trans hv₂))) hne

/-- **Soundness of `ArgCong`** (`main.tex:269-273, 287-288, 332-333`). -/
theorem argCong_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C₁ C₂ : Clause Base TVar Const Var}
    {s s' : Term Base TVar Const Var}
    {τ τ₁ τ₂ : PolyTy Base TVar} {φ : TVar → PolyTy Base TVar} {x : Var}
    (hC : Clause.WellTyped sig (C₁ ++ Literal.pos s s' :: C₂))
    (hs : HasType sig [] s τ) (hs' : HasType sig [] s' τ)
    (hφ : tySubst φ τ = .arrow τ₁ τ₂)
    (hMC : M.SatisfiesClause (C₁ ++ Literal.pos s s' :: C₂)) :
    M.SatisfiesClause
      (Clause.substTy φ (C₁ ++ C₂) ++
        [Literal.pos (.app (s.substTy φ) (.fvar x τ₁)) (.app (s'.substTy φ) (.fvar x τ₁))]) := by
  have hL : (Literal.pos s s').WellTyped sig :=
    (Clause.wellTyped_iff.mp hC) _ (List.mem_append_right _ (List.mem_cons_self ..))
  have hC_rem := wellTyped_remove hC
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  let θ' : TVar → GroundTy Base := fun α ↦ tyGround θ (φ α)
  let ρ' : VarAssign M TVar Var := fun y τ' ↦ ρ y (tySubst φ τ')
  have hρ' : ρ'.WellTyped θ' := by
    rw [VarAssign.wellTyped_iff]
    intro y τ'
    have h := (VarAssign.wellTyped_iff.mp hρ) y (tySubst φ τ')
    rwa [tyGround_tySubst] at h
  have hC_sat := (HenkinModel.satisfiesClause_iff.mp hMC) θ' ρ' hρ'
  rw [Clause.satisfiedAt_append]
  rcases satisfiedAt_split hC_sat with hC_rem_sat | hss'_sat
  · exact Or.inl ((Clause.satisfiedAt_substTy_iff hC_rem hρ).mpr hC_rem_sat)
  · right
    have hss'_sub : (Literal.pos s s').substTy φ |>.Satisfied M θ ρ :=
      (Literal.satisfied_substTy_iff hL hρ).mpr hss'_sat
    obtain ⟨vf, hvf_l, hvf_r⟩ := Literal.satisfied_pos_iff.mp hss'_sub
    have hs_sub : HasType sig [] (s.substTy φ) (.arrow τ₁ τ₂) := hφ ▸ hs.substTy φ
    have hs'_sub : HasType sig [] (s'.substTy φ) (.arrow τ₁ τ₂) := hφ ▸ hs'.substTy φ
    obtain ⟨vl, vx1, hvl, hvx1, _, _, hevl⟩ := evalClosed_app hs_sub (.fvar [] x τ₁) hρ
    obtain ⟨vr, vx2, hvr, hvx2, _, _, hevr⟩ := evalClosed_app hs'_sub (.fvar [] x τ₁) hρ
    have hvl_eq : vl = vf := Option.some.inj (hvl.symm.trans hvf_l)
    have hvr_eq : vr = vf := Option.some.inj (hvr.symm.trans hvf_r)
    have hvx_eq : vx1 = vx2 := Option.some.inj (hvx1.symm.trans hvx2)
    rw [Clause.satisfiedAt_iff]
    refine ⟨Literal.pos (.app (s.substTy φ) (.fvar x τ₁)) (.app (s'.substTy φ) (.fvar x τ₁)),
      by simp, ?_⟩
    rw [Literal.satisfied_pos_iff]
    exact ⟨M.app vf vx1, by rw [hevl, hvl_eq], by rw [hevr, hvr_eq, hvx_eq]⟩

/-- **Soundness of `FlexFlexSimp`** (`main.tex:263-264, 277-282, 332-333`). -/
theorem flexFlexSimp_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    (hθ : Nonempty (TVar → GroundTy Base))
    {C : Clause Base TVar Const Var}
    (hC : Clause.WellTyped sig C) (hff : Clause.AllFlexFlex C)
    (hMC : M.SatisfiesClause C) :
    M.SatisfiesClause (Clause.empty : Clause Base TVar Const Var) :=
  absurd hMC (M.not_satisfiesClause_of_allFlexFlex hθ hC hff)

/-- General instantiation soundness: applying any well-typed substitution `σ` to a valid clause
yields a valid clause (covers both `Imitate` and `Project`). -/
theorem subst_clause_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C : Clause Base TVar Const Var} {σ : Term.Subst Base TVar Const Var}
    (hC : Clause.WellTyped sig C) (hσ : HasType.WellTypedSubst sig σ)
    (hMC : M.SatisfiesClause C) :
    M.SatisfiesClause (Clause.subst σ C) := by
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  exact (Clause.satisfiedAt_subst_iff hC hρ hσ).mpr
    ((HenkinModel.satisfiesClause_iff.mp hMC) θ (pullAssign M θ ρ σ)
      (pullAssign_wellTyped hρ hσ))

/-- **Soundness of `Imitate`** (`main.tex:293-298, 332-333`). -/
theorem imitate_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C : Clause Base TVar Const Var}
    {x : Var} {argTys subArgTys : List (PolyTy Base TVar)} {ret : PolyTy Base TVar}
    {c : Const} {tyArgs : List (PolyTy Base TVar)} {hlen : tyArgs.length = (sig c).arity}
    {freshVars : List (Var × PolyTy Base TVar)}
    (hC : Clause.WellTyped sig C)
    (hconst : (sig c).inst tyArgs hlen = arrowList subArgTys ret)
    (hfresh : List.Forall₂ (fun z σ ↦ z.2 = arrowList argTys σ) freshVars subArgTys)
    (hMC : M.SatisfiesClause C) :
    M.SatisfiesClause
      (Clause.subst (singleSubst x (arrowList argTys ret)
        (imitateTerm argTys c tyArgs freshVars)) C) :=
  subst_clause_sound hC
    (wellTypedSubst_singleSubst
      (hasType_imitateTerm argTys c tyArgs hlen subArgTys ret hconst freshVars hfresh))
    hMC

/-- **Soundness of `Project`** (`main.tex:300-305, 332-333`). -/
theorem project_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C : Clause Base TVar Const Var}
    {x : Var} {argTys subArgTys : List (PolyTy Base TVar)} {ret : PolyTy Base TVar}
    {idx : Fin argTys.length} {freshVars : List (Var × PolyTy Base TVar)}
    (hC : Clause.WellTyped sig C)
    (hidx : argTys[idx.val] = arrowList subArgTys ret)
    (hfresh : List.Forall₂ (fun z σ ↦ z.2 = arrowList argTys σ) freshVars subArgTys)
    (hMC : M.SatisfiesClause C) :
    M.SatisfiesClause
      (Clause.subst (singleSubst x (arrowList argTys ret)
        (projectTerm argTys idx freshVars)) C) :=
  subst_clause_sound hC
    (wellTypedSubst_singleSubst
      (hasType_projectTerm argTys idx subArgTys ret hidx freshVars hfresh))
    hMC

/-- **Soundness of `BetaSimp`** (`main.tex:368`). -/
theorem betaSimp_sound {M : HenkinModel.{uB, uC, uM} Base Const sig}
    {C₁ C₂ : Clause Base TVar Const Var}
    {s s' t t' : Term Base TVar Const Var} {pol : Bool}
    (hC : Clause.WellTyped sig (C₁ ++ ⟨s, t, pol⟩ :: C₂))
    (hs : Term.BetaRed s s') (ht : Term.BetaRed t t')
    (hMC : M.SatisfiesClause (C₁ ++ ⟨s, t, pol⟩ :: C₂)) :
    M.SatisfiesClause (C₁ ++ ⟨s', t', pol⟩ :: C₂) := by
  have hL : (Literal.mk s t pol).WellTyped sig :=
    (Clause.wellTyped_iff.mp hC) _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨τ, hs_ty, ht_ty⟩ := Literal.wellTyped_iff.mp hL
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  have hsat := (HenkinModel.satisfiesClause_iff.mp hMC) θ ρ hρ
  rcases satisfiedAt_split hsat with hrem | hLsat
  · rw [Clause.satisfiedAt_iff] at hrem ⊢
    obtain ⟨L', hmem, hLs⟩ := hrem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ⟨L', List.mem_append_left _ h1, hLs⟩
    · exact ⟨L', List.mem_append_right _ (List.mem_cons_of_mem _ h2), hLs⟩
  · have hes := eval_betaRed (M := M) (θ := θ) hs_ty hs hρ List.Forall₂.nil
    have het := eval_betaRed (M := M) (θ := θ) ht_ty ht hρ List.Forall₂.nil
    simp only [List.map_nil] at hes het
    rw [Clause.satisfiedAt_iff]
    refine ⟨⟨s', t', pol⟩, List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
    exact (Literal.satisfied_congr hes het).mp hLsat

/-- Every inference rule in `hoSupRules sig params` preserves Henkin satisfaction. -/
theorem hoSupRules_sound {params : CalculusParams Base TVar Const Var}
    {M : HenkinModel.{uB, uC, uM} Base Const sig}
    (hθ : Nonempty (TVar → GroundTy Base))
    {r : LineRule (Clause Base TVar Const Var)}
    (hr : r ∈ hoSupRules sig params)
    (hp : ∀ C ∈ r.premises, M.SatisfiesClause C) :
    M.SatisfiesClause r.concl := by
  cases hr with
  | sup D₁ D₂ C₁ C₂ t t' u s' ctx pol k unif hD hC _ _ hunif hty_tu _ _ _ _ =>
    exact sup_sound hD hC hunif hty_tu
      (hp _ (by simp)) (hp _ (by simp))
  | eqFact C₁ C₂ t t' s s' k unif hC hmem_s _ hunif hty_ts _ =>
    exact eqFact_sound hC hmem_s hunif hty_ts (hp _ (by simp))
  | eqRes C₁ C₂ s s' k unif hC _ hunif _ =>
    exact eqRes_sound hC hunif (hp _ (by simp))
  | argCong C₁ C₂ s s' τ τ₁ τ₂ φ x hC hs hs' hφ _ _ =>
    exact argCong_sound hC hs hs' hφ (hp _ (by simp))
  | flexFlexSimp C hC hff =>
    exact flexFlexSimp_sound hθ hC hff (hp _ (by simp))
  | imitate C₁ C₂ x argTys subArgTys ret ss ts c tyArgs hlen freshVars _ hC hconst hfresh _ _ =>
    exact imitate_sound hC hconst hfresh (hp _ (by simp))
  | project C₁ C₂ x argTys subArgTys ret idx ss ts c tyArgs freshVars _ hC hidx hfresh _ _ =>
    exact project_sound hC hidx hfresh (hp _ (by simp))
  | betaSimp C₁ C₂ s s' t t' pol hC hs ht =>
    exact betaSimp_sound hC hs ht (hp _ (by simp))

/-- **Global Soundness of the Higher-Order Superposition Calculus** (`main.tex:332-333`):
every clause in a `LineProof` derivation from `Γ` is satisfied by every Henkin model of `Γ`. -/
theorem calculus_sound {params : CalculusParams Base TVar Const Var}
    {Γ : Set (Clause Base TVar Const Var)} {ls : List (Clause Base TVar Const Var)}
    (hθ : Nonempty (TVar → GroundTy Base))
    (hproof : LineProof (hoSupRules sig params) Γ ls)
    {M : HenkinModel.{uB, uC, uM} Base Const sig}
    (hM : M.SatisfiesSet Γ) :
    ∀ C ∈ ls, M.SatisfiesClause C :=
  hproof.holds (HenkinModel.satisfiesSet_iff.mp hM) (fun _ hr hp ↦ hoSupRules_sound hθ hr hp)

/-- **Refutational Soundness of the Higher-Order Superposition Calculus** (`main.tex:332-333`):
if the empty clause `⊥` is derivable from `Γ`, then `Γ` is Henkin-unsatisfiable. -/
theorem calculus_refutationally_sound {params : CalculusParams Base TVar Const Var}
    {Γ : Set (Clause Base TVar Const Var)} {ls : List (Clause Base TVar Const Var)}
    (hθ : Nonempty (TVar → GroundTy Base))
    (hproof : LineProof (hoSupRules sig params) Γ ls)
    (hempty : Clause.empty ∈ ls) :
    Unsatisfiable.{uB, uT, uC, uV, uM} sig Γ := by
  rw [unsatisfiable_iff]
  intro M hM
  exact M.not_satisfiesClause_empty hθ (calculus_sound hθ hproof hM Clause.empty hempty)

/-! ### Open Refutational Completeness Hypothesis (`main.tex:334-341`) -/

/-- Open completeness hypothesis stated by Bhayat and Suda (`main.tex:334-341`):
for the depth-0 variant (with `Imitate` and `Project` and without selecting flex-flex literals),
there exists a choice of selection function and ordering making the calculus refutationally
complete with respect to Henkin semantics. Stated purely as a `Prop` definition (not an axiom). -/
public def DepthZeroRefutationallyComplete (Base : Type uB) (TVar : Type uT)
    (Const : Type uC) (Var : Type uV) (sig : Const → PolyScheme Base) : Prop :=
  ∃ params : CalculusParams Base TVar Const Var,
    params.depth = 0 ∧
    ∀ Γ : Set (Clause Base TVar Const Var),
      (∀ C ∈ Γ, Clause.WellTyped sig C) →
      Unsatisfiable.{uB, uT, uC, uV, uM} sig Γ →
      ∃ ls, LineProof (hoSupRules sig params) Γ ls ∧ Clause.empty ∈ ls

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate intended-domain witness showing that the hypotheses of `calculus_sound` and
`calculus_refutationally_sound` are jointly inhabited on a genuine 2-element higher-order Henkin
model (`BaseDom = Bool`, nontrivial `sizeParams`, concrete `EqRes` refutation of `a ≉ a`). -/
theorem calculus_sound_nonvacuous :
    ∃ (params : CalculusParams Fig1Base Empty Fig1Const Fig1Var)
      (Γ : Set (Clause Fig1Base Empty Fig1Const Fig1Var))
      (ls : List (Clause Fig1Base Empty Fig1Const Fig1Var))
      (M : HenkinModel.{0, 0, 0} Fig1Base Fig1Const fig1Sig),
      params.depth = 0 ∧
      Nonempty (Empty → GroundTy Fig1Base) ∧
      LineProof (hoSupRules fig1Sig params) Γ ls ∧
      Clause.empty ∈ ls ∧
      Unsatisfiable.{0, 0, 0, 0, 0} fig1Sig Γ ∧
      M.SatisfiesClause [Literal.pos fig1A fig1A] := by
  let params := CalculusParams.sizeParams (Base := Fig1Base) (TVar := Empty)
    (Const := Fig1Const) (Var := Fig1Var) 0
  let C0 : Clause Fig1Base Empty Fig1Const Fig1Var := [Literal.neg fig1A fig1A]
  let Γ : Set (Clause Fig1Base Empty Fig1Const Fig1Var) := {C0}
  let ls : List (Clause Fig1Base Empty Fig1Const Fig1Var) := [Clause.empty, C0]
  have hC0_wt : Clause.WellTyped fig1Sig C0 := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C0, List.mem_singleton] at hL
    subst hL
    exact Literal.wellTyped_iff.mpr ⟨fig1TyI, .const rfl, .const rfl⟩
  have hstep : HOSupStep fig1Sig params ⟨[C0], Clause.empty⟩ := by
    have helig : params.Eligible ([] ++ Literal.neg fig1A fig1A :: [])
        (Literal.neg fig1A fig1A) Term.idSubst := by
      left
      refine ⟨by simp, rfl, ?_⟩
      intro hff
      exact Term.not_isVarHeaded_const Fig1Const.a [] (Literal.isFlexFlex_iff.mp hff).2.1
    have hpath : PreunifyPath fig1Sig 0 (ConstrainedUnifier.init fig1A fig1A) ⟨Term.idSubst, []⟩ :=
      .stepZero (.delete Term.idSubst [] [] fig1A) (.refl _)
    simpa [C0] using
      HOSupStep.eqRes (params := params) [] [] fig1A fig1A 0
        ⟨Term.idSubst, []⟩ hC0_wt (le_refl 0) hpath helig
  have hproof : LineProof (hoSupRules fig1Sig params) Γ ls := by
    have h1 : LineProof (hoSupRules fig1Sig params) Γ [C0] :=
      LineProof.nil.hyp (Set.mem_singleton C0)
    exact h1.step hstep (by simp)
  have hθ : Nonempty (Empty → GroundTy Fig1Base) := ⟨Empty.elim⟩
  let M : HenkinModel.{0, 0, 0} Fig1Base Fig1Const fig1Sig :=
    fullHenkinModel (fun _ ↦ Bool) (fun _ ↦ ⟨false⟩) fun c tyArgs hlen ↦
      match c with
      | .a => by cases tyArgs with | nil => exact false | cons _ _ => cases hlen
      | .b => by cases tyArgs with | nil => exact true | cons _ _ => cases hlen
      | .f => by
        cases tyArgs with
        | nil => exact fun x y ↦ x && y
        | cons _ _ => cases hlen
  have hMsat : M.SatisfiesClause [Literal.pos fig1A fig1A] := by
    rw [HenkinModel.satisfiesClause_iff]
    intro θ ρ hρ
    rw [Clause.satisfiedAt_iff]
    refine ⟨Literal.pos fig1A fig1A, List.mem_cons_self .., ?_⟩
    rw [Literal.satisfied_pos_iff]
    obtain ⟨v, hv, _⟩ := evalClosed_eq_some (M := M) (θ := θ)
      (HasType.const (sig := fig1Sig) (c := Fig1Const.a) (tyArgs := []) rfl) hρ
    exact ⟨v, hv, hv⟩
  exact ⟨params, Γ, ls, M, rfl, hθ, hproof, List.mem_cons_self ..,
    calculus_refutationally_sound hθ hproof (List.mem_cons_self ..), hMsat⟩

end Soundness

end Papers.arxiv_2407_05208
