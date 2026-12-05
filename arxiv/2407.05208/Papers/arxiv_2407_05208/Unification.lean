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

public import Papers.arxiv_2407_05208.Semantics
import Mathlib.Data.Set.Finite.List

/-!
# Depth-Bounded Higher-Order Preunification and Constraint Literals

This module formalizes depth-bounded higher-order preunification, constraint sets `C_σ`,
imitation and projection bindings, finiteness of `U_n(s, t)`, semantic soundness of constrained
unifiers, and the unification tree example of Figure 1 (`x a b` vs. `f b a`) from Section 2 of
`arXiv:2407.05208` (`main.tex:149-200`, `main.tex:293-309`).

## Main definitions

* `EqPair`, `ConstrainedUnifier`, `constraintsOfPairs`: unification pairs, depth-`n` unifiers
  `(σ, P)`, and negative equality constraint clauses `C_σ`.
* `ConstrainedUnifier.Sound`: Henkin semantic soundness condition for a constrained unifier.
* `imitateTerm`, `projectTerm`: Huet imitation and projection λ-bindings (`main.tex:296,303`).
* `PreunifyStep`, `PreunifyPath`: Huet preunification step relation distinguishing
  depth-consuming (`imitate`/`project`) steps from deterministic FO simplifications.
* `UnifTree`, `UnifTree.depthN`, `UnifTree.exactDepth`: finitely-branching unification trees
  and depth-`n` unifier extraction.
* `fig1Tree`: concrete preunification tree for `x a b` and `f b a` (`main.tex:187-200`).

## Main results

* `hasType_imitateTerm`, `hasType_projectTerm`: typing of imitation and projection bindings.
* `preunifyPath_sound`: every constrained unifier reachable via `PreunifyPath` is Henkin-sound.
* `UnifTree.depthN_finite`, `UnifTree.depthN_length_le`: finiteness and `B^n` cardinality bound
  for `U_n(s, t)` (`main.tex:175-178`).
* `fig1_depth2_count`, `fig1_depth3_count`, `fig1_exactDepth_gt_three`,
  `fig1_depthN_ge_three`, `fig1_all_nodes_sound`: exact unifier counts and soundness for
  Figure 1 (`main.tex:187-194`).
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe uB uT uC uV uM

/-! ### Unification Pairs and Constrained Unifiers -/

/-- A unification pair `lhs ≟ rhs`. -/
@[ext]
public structure EqPair (Base : Type uB) (TVar : Type uT) (Const : Type uC) (Var : Type uV) where
  /-- Left-hand side term. -/
  lhs : Term Base TVar Const Var
  /-- Right-hand side term. -/
  rhs : Term Base TVar Const Var

namespace EqPair

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- Convert a remaining unification pair `u ≟ v` into a negative constraint literal `u ≉ v`
(`main.tex:180-183`). -/
@[expose] public def toNegLiteral (p : EqPair Base TVar Const Var) :
    Literal Base TVar Const Var :=
  Literal.neg p.lhs p.rhs

@[simp]
theorem toNegLiteral_mk (s t : Term Base TVar Const Var) :
    (EqPair.mk s t).toNegLiteral = Literal.neg s t := rfl

/-- Well-typedness of a unification pair: both sides are closed and share a type. -/
public def WellTyped (sig : Const → PolyScheme Base)
    (p : EqPair Base TVar Const Var) : Prop :=
  ∃ τ, HasType sig [] p.lhs τ ∧ HasType sig [] p.rhs τ

theorem wellTyped_iff {p : EqPair Base TVar Const Var} :
    p.WellTyped sig ↔ ∃ τ, HasType sig [] p.lhs τ ∧ HasType sig [] p.rhs τ := Iff.rfl

/-- Apply a term substitution `σ` to both sides of a unification pair. -/
@[expose] public def subst (σ : Term.Subst Base TVar Const Var)
    (p : EqPair Base TVar Const Var) : EqPair Base TVar Const Var :=
  ⟨p.lhs.subst σ, p.rhs.subst σ⟩

@[simp]
theorem subst_mk (σ : Term.Subst Base TVar Const Var) (s t : Term Base TVar Const Var) :
    (EqPair.mk s t).subst σ = ⟨s.subst σ, t.subst σ⟩ := rfl

theorem WellTyped.subst {σ : Term.Subst Base TVar Const Var}
    (hσ : HasType.WellTypedSubst sig σ) {p : EqPair Base TVar Const Var}
    (hp : p.WellTyped sig) : (p.subst σ).WellTyped sig := by
  obtain ⟨τ, hl, hr⟩ := wellTyped_iff.mp hp
  exact ⟨τ, hl.subst hσ, hr.subst hσ⟩

theorem toNegLiteral_wellTyped {p : EqPair Base TVar Const Var}
    (hp : p.WellTyped sig) : p.toNegLiteral.WellTyped sig :=
  Literal.wellTyped_iff.mpr (wellTyped_iff.mp hp)

end EqPair

/-- Convert a list of remaining unification pairs into the negative constraint clause `C_σ`
(`main.tex:180-183`). -/
@[expose] public def constraintsOfPairs {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (ps : List (EqPair Base TVar Const Var)) :
    Clause Base TVar Const Var :=
  ps.map EqPair.toNegLiteral

@[simp]
theorem constraintsOfPairs_nil {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} :
    constraintsOfPairs ([] : List (EqPair Base TVar Const Var)) = [] := rfl

@[simp]
theorem constraintsOfPairs_cons {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (p : EqPair Base TVar Const Var) (ps : List (EqPair Base TVar Const Var)) :
    constraintsOfPairs (p :: ps) = p.toNegLiteral :: constraintsOfPairs ps := rfl

/-- A depth-`n` constrained unifier consists of the substitution `σ` accumulated along a
unification path together with the remaining unification pairs defining `C_σ`
(`main.tex:167-185`). -/
@[ext]
public structure ConstrainedUnifier (Base : Type uB) (TVar : Type uT)
    (Const : Type uC) (Var : Type uV) where
  /-- Accumulated term substitution `σ`. -/
  subst : Term.Subst Base TVar Const Var
  /-- Remaining unresolved unification pairs when the depth limit or a leaf is reached. -/
  remaining : List (EqPair Base TVar Const Var)

namespace ConstrainedUnifier

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- The negative equality constraint clause `C_σ` associated with `u`. -/
@[expose] public def constraints (u : ConstrainedUnifier Base TVar Const Var) :
    Clause Base TVar Const Var :=
  constraintsOfPairs u.remaining

@[simp]
theorem constraints_mk (σ : Term.Subst Base TVar Const Var)
    (ps : List (EqPair Base TVar Const Var)) :
    (ConstrainedUnifier.mk σ ps).constraints = constraintsOfPairs ps := rfl

/-- A constrained unifier is an actual unifier when no unresolved pairs remain
(`main.tex:184-185`). -/
public def IsActualUnifier (u : ConstrainedUnifier Base TVar Const Var) : Prop :=
  u.remaining = []

theorem isActualUnifier_iff {u : ConstrainedUnifier Base TVar Const Var} :
    u.IsActualUnifier ↔ u.remaining = [] := Iff.rfl

/-- For an actual unifier, the constraint clause `C_σ` is empty (`main.tex:184-185`). -/
theorem constraints_eq_empty_of_isActualUnifier {u : ConstrainedUnifier Base TVar Const Var}
    (h : u.IsActualUnifier) : u.constraints = Clause.empty := by
  simp [constraints, constraintsOfPairs, isActualUnifier_iff.mp h]

/-- Initial root state `(id, [s ≟ t])` of a unification tree for terms `s` and `t`. -/
@[expose] public def init (s t : Term Base TVar Const Var) :
    ConstrainedUnifier Base TVar Const Var :=
  ⟨Term.idSubst, [⟨s, t⟩]⟩

/-- Semantic soundness of a constrained unifier `u` for `(s, t)`:
`(s, t)` is a well-typed pair, `u.subst` and `u.remaining` are well-typed, and in every Henkin
model `M` (at universe `uM`), whenever all remaining pairs in `u.remaining` are semantically
equal, `s σ` and `t σ` are semantically equal. -/
public def Sound (sig : Const → PolyScheme Base)
    (s t : Term Base TVar Const Var)
    (u : ConstrainedUnifier Base TVar Const Var) : Prop :=
  EqPair.WellTyped sig ⟨s, t⟩ ∧
  HasType.WellTypedSubst sig u.subst ∧
  (∀ p ∈ u.remaining, p.WellTyped sig) ∧
  ∀ (M : HenkinModel.{uB, uC, uM} Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var),
    ρ.WellTyped θ →
    (∀ p ∈ u.remaining, evalClosed M θ ρ p.lhs = evalClosed M θ ρ p.rhs) →
    evalClosed M θ ρ (s.subst u.subst) = evalClosed M θ ρ (t.subst u.subst)

/-- A sound constrained unifier carries a well-typed term substitution. -/
theorem Sound.wellTypedSubst {s t : Term Base TVar Const Var}
    {u : ConstrainedUnifier Base TVar Const Var}
    (hu : Sound.{uB, uT, uC, uV, uM} sig s t u) :
    HasType.WellTypedSubst sig u.subst :=
  hu.2.1

/-- Well-typedness of the constraint clause `C_σ` of a sound constrained unifier. -/
theorem Sound.constraints_wellTyped {s t : Term Base TVar Const Var}
    {u : ConstrainedUnifier Base TVar Const Var}
    (hu : Sound.{uB, uT, uC, uV, uM} sig s t u) :
    Clause.WellTyped sig u.constraints := by
  rw [Clause.wellTyped_iff]
  intro L hL
  rw [constraints, constraintsOfPairs, List.mem_map] at hL
  obtain ⟨p, hp, rfl⟩ := hL
  exact EqPair.toNegLiteral_wellTyped (hu.2.2.1 p hp)

/-- Key semantic dichotomy for a sound constrained unifier: under any `(M, θ, ρ)`, either some
negative constraint literal in `C_σ` holds, or `evalClosed (s σ) = evalClosed (t σ)`. -/
theorem Sound.constraints_or_eq {s t : Term Base TVar Const Var}
    {u : ConstrainedUnifier Base TVar Const Var}
    (hu : Sound.{uB, uT, uC, uV, uM} sig s t u)
    (M : HenkinModel.{uB, uC, uM} Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) (hρ : ρ.WellTyped θ) :
    Clause.SatisfiedAt M θ ρ u.constraints ∨
      evalClosed M θ ρ (s.subst u.subst) = evalClosed M θ ρ (t.subst u.subst) := by
  classical
  by_cases hsat : Clause.SatisfiedAt M θ ρ u.constraints
  · exact Or.inl hsat
  · right
    apply hu.2.2.2 M θ ρ hρ
    intro p hp
    obtain ⟨τ, hl, hr⟩ := EqPair.wellTyped_iff.mp (hu.2.2.1 p hp)
    obtain ⟨vl, hvl, _⟩ := evalClosed_eq_some hl hρ
    obtain ⟨vr, hvr, _⟩ := evalClosed_eq_some hr hρ
    by_contra hne
    have hvne : vl ≠ vr := fun h ↦ hne (by rw [hvl, hvr, h])
    apply hsat
    rw [Clause.satisfiedAt_iff]
    refine ⟨p.toNegLiteral, List.mem_map_of_mem hp, ?_⟩
    rw [EqPair.toNegLiteral, Literal.satisfied_neg_iff]
    exact ⟨vl, vr, hvl, hvr, hvne⟩

/-- The root state `init s t` is semantically sound for any two well-typed terms of equal type. -/
theorem sound_init {s t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (hs : HasType sig [] s τ) (ht : HasType sig [] t τ) :
    Sound.{uB, uT, uC, uV, uM} sig s t (init s t) := by
  refine ⟨⟨τ, hs, ht⟩, HasType.wellTypedSubst_id, ?_, ?_⟩
  · intro p hp
    simp only [init, List.mem_singleton] at hp
    subst hp
    exact ⟨τ, hs, ht⟩
  · intro M θ ρ _ hall
    have hst := hall ⟨s, t⟩ (by simp [init])
    simpa [init] using hst

end ConstrainedUnifier

/-! ### Imitation and Projection Bindings (`main.tex:164-166, 293-309`) -/

/-- De Bruijn bound-variable argument list `[bvar (n - 1), ..., bvar 0]` representing `y₁ ... yₙ`
under `n` enclosing λ-abstractions. -/
@[expose] public def bvarSpine {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (n : ℕ) : List (Term Base TVar Const Var) :=
  (List.range n).reverse.map Term.bvar

/-- Huet imitation binding `λ y₁...yₙ. c (z₁ y₁...yₙ) ... (zₘ y₁...yₙ)` (`main.tex:296`). -/
@[expose] public def imitateTerm {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (argTys : List (PolyTy Base TVar)) (c : Const)
    (tyArgs : List (PolyTy Base TVar)) (freshVars : List (Var × PolyTy Base TVar)) :
    Term Base TVar Const Var :=
  let ys : List (Term Base TVar Const Var) := bvarSpine argTys.length
  let subArgs := freshVars.map fun z ↦ Term.appSpine (.fvar z.1 z.2) ys
  Term.lamList argTys (Term.appSpine (.const c tyArgs) subArgs)

/-- Huet projection binding `λ y₁...yₙ. yᵢ (z₁ y₁...yₙ) ... (zₚ y₁...yₙ)` (`main.tex:303`). -/
@[expose] public def projectTerm {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (argTys : List (PolyTy Base TVar)) (idx : Fin argTys.length)
    (freshVars : List (Var × PolyTy Base TVar)) : Term Base TVar Const Var :=
  let ys : List (Term Base TVar Const Var) := bvarSpine argTys.length
  let subArgs := freshVars.map fun z ↦ Term.appSpine (.fvar z.1 z.2) ys
  Term.lamList argTys (Term.appSpine (.bvar (argTys.length - 1 - idx.val)) subArgs)

theorem imitateTerm_singleton {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (τ : PolyTy Base TVar) (c : Const)
    (tyArgs : List (PolyTy Base TVar)) (freshVars : List (Var × PolyTy Base TVar)) :
    imitateTerm [τ] c tyArgs freshVars =
      .lam τ (Term.appSpine (.const c tyArgs)
        (freshVars.map fun z ↦ .app (.fvar z.1 z.2) (.bvar 0))) := rfl

theorem imitateTerm_pair {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (τ₁ τ₂ : PolyTy Base TVar) (c : Const)
    (tyArgs : List (PolyTy Base TVar)) (freshVars : List (Var × PolyTy Base TVar)) :
    imitateTerm [τ₁, τ₂] c tyArgs freshVars =
      .lam τ₁ (.lam τ₂ (Term.appSpine (.const c tyArgs)
        (freshVars.map fun z ↦ .app (.app (.fvar z.1 z.2) (.bvar 1)) (.bvar 0)))) := rfl

theorem projectTerm_singleton {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (τ : PolyTy Base TVar) (freshVars : List (Var × PolyTy Base TVar)) :
    projectTerm (Const := Const) [τ] ⟨0, Nat.zero_lt_succ 0⟩ freshVars =
      .lam τ (Term.appSpine (.bvar 0)
        (freshVars.map fun z ↦ .app (.fvar z.1 z.2) (.bvar 0))) := rfl

private theorem hasType_bvarSpine {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base} (argTys : List (PolyTy Base TVar)) :
    List.Forall₂ (HasType sig argTys.reverse)
      (bvarSpine (Base := Base) (TVar := TVar) (Const := Const) (Var := Var) argTys.length)
      argTys := by
  have haux : ∀ (k : ℕ) (Γ : List (PolyTy Base TVar)) (xs : List (PolyTy Base TVar)),
      k = xs.length →
      List.Forall₂ (HasType sig (xs.reverse ++ Γ))
        ((List.range k).reverse.map (Term.bvar (Base := Base) (TVar := TVar)
          (Const := Const) (Var := Var))) xs := by
    intro k
    induction k with
    | zero =>
      intro Γ xs hk
      cases xs with
      | nil => exact .nil
      | cons _ _ => simp at hk
    | succ m ih =>
      intro Γ xs hk
      cases xs with
      | nil => simp at hk
      | cons τ τs =>
        simp only [List.length_cons, Nat.succ.injEq] at hk
        rw [List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons]
        apply List.Forall₂.cons
        · apply HasType.bvar
          rw [List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [List.getElem?_append_right (by simp [hk])]
          simp [hk]
        · have hsub := ih (τ :: Γ) τs hk
          simpa [List.reverse_cons, List.append_assoc] using hsub
  have h := haux argTys.length [] argTys rfl
  simpa [bvarSpine] using h

/-- Typing theorem for the Huet imitation binding (`main.tex:296`). -/
theorem hasType_imitateTerm {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    (argTys : List (PolyTy Base TVar)) (c : Const)
    (tyArgs : List (PolyTy Base TVar)) (hlen : tyArgs.length = (sig c).arity)
    (subArgTys : List (PolyTy Base TVar)) (ret : PolyTy Base TVar)
    (hconst : (sig c).inst tyArgs hlen = arrowList subArgTys ret)
    (freshVars : List (Var × PolyTy Base TVar))
    (hfresh : List.Forall₂ (fun z σ ↦ z.2 = arrowList argTys σ) freshVars subArgTys) :
    HasType sig [] (imitateTerm argTys c tyArgs freshVars) (arrowList argTys ret) := by
  unfold imitateTerm
  apply HasType.lamList
  simp only [List.append_nil]
  apply HasType.appSpine
  · rw [← hconst]
    exact .const hlen
  · clear hconst
    have hb := hasType_bvarSpine (sig := sig) (Var := Var) argTys
    induction hfresh with
    | nil => exact .nil
    | cons h1 _ ih =>
      apply List.Forall₂.cons
      · apply HasType.appSpine
        · rw [← h1]
          exact .fvar _ _ _
        · exact hb
      · exact ih

/-- Typing theorem for the Huet projection binding (`main.tex:303`). -/
theorem hasType_projectTerm {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    (argTys : List (PolyTy Base TVar)) (idx : Fin argTys.length)
    (subArgTys : List (PolyTy Base TVar)) (ret : PolyTy Base TVar)
    (hidx : argTys[idx.val] = arrowList subArgTys ret)
    (freshVars : List (Var × PolyTy Base TVar))
    (hfresh : List.Forall₂ (fun z σ ↦ z.2 = arrowList argTys σ) freshVars subArgTys) :
    HasType sig [] (projectTerm argTys idx freshVars) (arrowList argTys ret) := by
  unfold projectTerm
  apply HasType.lamList
  simp only [List.append_nil]
  apply HasType.appSpine
  · apply HasType.bvar
    have hlt : argTys.length - 1 - idx.val < argTys.reverse.length := by
      simp only [List.length_reverse]; omega
    rw [List.getElem?_eq_getElem hlt, List.getElem_reverse]
    congr 1
    have hpos : argTys.length - 1 - (argTys.length - 1 - idx.val) = idx.val := by omega
    simpa [hpos] using hidx
  · clear hidx
    have hb := hasType_bvarSpine (sig := sig) (Var := Var) argTys
    induction hfresh with
    | nil => exact .nil
    | cons h1 _ ih =>
      apply List.Forall₂.cons
      · apply HasType.appSpine
        · rw [← h1]
          exact .fvar _ _ _
        · exact hb
      · exact ih

/-- Build a single-variable update substitution `x : τ ↦ u` leaving all other typed variables
unchanged (using classical decidability so no `[DecidableEq]` assumption is imposed). -/
public noncomputable def singleSubst {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (x : Var) (τ : PolyTy Base TVar) (u : Term Base TVar Const Var) :
    Term.Subst Base TVar Const Var :=
  fun y σ ↦
    @ite _ (y = x ∧ σ = τ) (Classical.propDecidable _) u (.fvar y σ)

theorem singleSubst_self {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
    (x : Var) (τ : PolyTy Base TVar) (u : Term Base TVar Const Var) :
    singleSubst x τ u x τ = u := by
  simp [singleSubst]

theorem singleSubst_ne {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
    {x y : Var} (hne : y ≠ x) (τ σ : PolyTy Base TVar) (u : Term Base TVar Const Var) :
    singleSubst x τ u y σ = .fvar y σ := by
  simp [singleSubst, hne]

theorem wellTypedSubst_singleSubst {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    {x : Var} {τ : PolyTy Base TVar} {u : Term Base TVar Const Var}
    (hu : HasType sig [] u τ) :
    HasType.WellTypedSubst sig (singleSubst x τ u) := by
  classical
  rw [HasType.wellTypedSubst_iff]
  intro y σ
  dsimp only [singleSubst]
  by_cases h : y = x ∧ σ = τ
  · rw [ite_eq_left h]
    exact h.2 ▸ hu
  · rw [ite_eq_right h]
    exact .fvar [] y σ

/-! ### Huet Preunification Steps and Path Soundness -/

/-- Single step in Huet's preunification procedure (`main.tex:157-185`).

The `Bool` index is `true` for depth-consuming imitation/projection steps and `false` for
deterministic first-order simplifications (delete, orient, decompose, β-normalization, and
first-order binding). -/
public inductive PreunifyStep {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (sig : Const → PolyScheme Base) :
    ConstrainedUnifier Base TVar Const Var →
    ConstrainedUnifier Base TVar Const Var → Bool → Prop
  /-- Delete a trivial syntactic pair `u ≟ u`. -/
  | delete (σ : Term.Subst Base TVar Const Var) (p₁ p₂ : List (EqPair Base TVar Const Var))
      (u : Term Base TVar Const Var) :
      PreunifyStep sig ⟨σ, p₁ ++ ⟨u, u⟩ :: p₂⟩ ⟨σ, p₁ ++ p₂⟩ false
  /-- Orient a pair `u ≟ v` into `v ≟ u`. -/
  | orient (σ : Term.Subst Base TVar Const Var) (p₁ p₂ : List (EqPair Base TVar Const Var))
      (u v : Term Base TVar Const Var) :
      PreunifyStep sig ⟨σ, p₁ ++ ⟨u, v⟩ :: p₂⟩ ⟨σ, p₁ ++ ⟨v, u⟩ :: p₂⟩ false
  /-- Rigid-rigid decomposition: `c us ≟ c vs` reduces to pairwise equations `uᵢ ≟ vᵢ`. -/
  | decompose (σ : Term.Subst Base TVar Const Var) (p₁ p₂ : List (EqPair Base TVar Const Var))
      (c : Const) (tyArgs : List (PolyTy Base TVar))
      (us vs : List (Term Base TVar Const Var)) (hlen : us.length = vs.length)
      (hpairs : ∀ p ∈ List.zipWith EqPair.mk us vs, p.WellTyped sig) :
      PreunifyStep sig
        ⟨σ, p₁ ++ ⟨Term.appSpine (.const c tyArgs) us, Term.appSpine (.const c tyArgs) vs⟩ :: p₂⟩
        ⟨σ, p₁ ++ List.zipWith EqPair.mk us vs ++ p₂⟩ false
  /-- Multi-step β-reduction on the left-hand side of a pair. -/
  | betaRedL (σ : Term.Subst Base TVar Const Var) (p₁ p₂ : List (EqPair Base TVar Const Var))
      (u u' v : Term Base TVar Const Var) (hred : Term.BetaRed u u') :
      PreunifyStep sig ⟨σ, p₁ ++ ⟨u, v⟩ :: p₂⟩ ⟨σ, p₁ ++ ⟨u', v⟩ :: p₂⟩ false
  /-- Multi-step β-reduction on the right-hand side of a pair. -/
  | betaRedR (σ : Term.Subst Base TVar Const Var) (p₁ p₂ : List (EqPair Base TVar Const Var))
      (u v v' : Term Base TVar Const Var) (hred : Term.BetaRed v v') :
      PreunifyStep sig ⟨σ, p₁ ++ ⟨u, v⟩ :: p₂⟩ ⟨σ, p₁ ++ ⟨u, v'⟩ :: p₂⟩ false
  /-- Imitation or projection step (depth cost `1`): applies a well-typed binding `τ`. -/
  | imitateOrProject (σ τ : Term.Subst Base TVar Const Var)
      (ps : List (EqPair Base TVar Const Var)) (hτ : HasType.WellTypedSubst sig τ) :
      PreunifyStep sig ⟨σ, ps⟩ ⟨Term.compSubst τ σ, ps.map (EqPair.subst τ)⟩ true
  /-- First-order variable binding (depth cost `0`): applies a well-typed binding `τ`. -/
  | foBind (σ τ : Term.Subst Base TVar Const Var)
      (ps : List (EqPair Base TVar Const Var)) (hτ : HasType.WellTypedSubst sig τ) :
      PreunifyStep sig ⟨σ, ps⟩ ⟨Term.compSubst τ σ, ps.map (EqPair.subst τ)⟩ false

/-- A preunification path from state `u₀` to `u₁` consuming exactly `n` imitation/projection
steps. -/
public inductive PreunifyPath {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} (sig : Const → PolyScheme Base) :
    ℕ → ConstrainedUnifier Base TVar Const Var →
    ConstrainedUnifier Base TVar Const Var → Prop
  /-- Zero-step path. -/
  | refl (u : ConstrainedUnifier Base TVar Const Var) : PreunifyPath sig 0 u u
  /-- Prepend a deterministic (depth-0) simplification step. -/
  | stepZero {n : ℕ} {u₀ u₁ u₂ : ConstrainedUnifier Base TVar Const Var}
      (hstep : PreunifyStep sig u₀ u₁ false) (hrest : PreunifyPath sig n u₁ u₂) :
      PreunifyPath sig n u₀ u₂
  /-- Prepend a depth-consuming (imitation/projection) step. -/
  | stepSucc {n : ℕ} {u₀ u₁ u₂ : ConstrainedUnifier Base TVar Const Var}
      (hstep : PreunifyStep sig u₀ u₁ true) (hrest : PreunifyPath sig n u₁ u₂) :
      PreunifyPath sig (n + 1) u₀ u₂

/-- Concatenate two preunification paths, adding their imitation/projection depths. -/
theorem PreunifyPath.trans {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
    {sig : Const → PolyScheme Base} {m n : ℕ}
    {u₀ u₁ u₂ : ConstrainedUnifier Base TVar Const Var}
    (h₁ : PreunifyPath sig m u₀ u₁) (h₂ : PreunifyPath sig n u₁ u₂) :
    PreunifyPath sig (m + n) u₀ u₂ := by
  induction h₁ with
  | refl => simpa using h₂
  | stepZero hs _ ih => exact .stepZero hs (ih h₂)
  | stepSucc hs _ ih =>
    rw [Nat.succ_add]
    exact .stepSucc hs (ih h₂)

/-- Congruence of `evalClosed` across an `appSpine` when corresponding argument lists evaluate
identically. -/
private theorem evalClosed_appSpine_args_congr {Base : Type uB} {TVar : Type uT}
    {Const : Type uC} {Var : Type uV} {sig : Const → PolyScheme Base}
    {M : HenkinModel.{uB, uC, uM} Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {h : Term Base TVar Const Var}
    {us vs : List (Term Base TVar Const Var)} {τ : PolyTy Base TVar}
    (hu : HasType sig [] (Term.appSpine h us) τ)
    (hv : HasType sig [] (Term.appSpine h vs) τ)
    (hlen : us.length = vs.length)
    (hρ : ρ.WellTyped θ)
    (heq : ∀ p ∈ List.zipWith EqPair.mk us vs,
      evalClosed M θ ρ p.lhs = evalClosed M θ ρ p.rhs) :
    evalClosed M θ ρ (Term.appSpine h us) = evalClosed M θ ρ (Term.appSpine h vs) := by
  obtain ⟨τ_h, hh⟩ := HasType.appSpine_head hu
  suffices ∀ (us vs : List (Term Base TVar Const Var))
      (h₁ h₂ : Term Base TVar Const Var) (τ_h : PolyTy Base TVar),
      us.length = vs.length →
      (∀ p ∈ List.zipWith EqPair.mk us vs,
        evalClosed M θ ρ p.lhs = evalClosed M θ ρ p.rhs) →
      HasType sig [] h₁ τ_h → HasType sig [] h₂ τ_h →
      evalClosed M θ ρ h₁ = evalClosed M θ ρ h₂ →
      HasType sig [] (Term.appSpine h₁ us) τ →
      HasType sig [] (Term.appSpine h₂ vs) τ →
      evalClosed M θ ρ (Term.appSpine h₁ us) = evalClosed M θ ρ (Term.appSpine h₂ vs) from
    this us vs h h τ_h hlen heq hh hh rfl hu hv
  intro us
  induction us with
  | nil =>
    intro vs h₁ h₂ _ hlen _ _ _ hheq _ _
    cases vs with
    | nil => exact hheq
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro vs h₁ h₂ τ_h hlen heq hh₁ hh₂ hheq hau hbv
    cases vs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨τ_ha, hha⟩ := HasType.appSpine_head (h := .app h₁ a) (args := as) hau
      obtain ⟨τ_hb, hhb⟩ := HasType.appSpine_head (h := .app h₂ b) (args := bs) hbv
      cases hha with
      | app hh₁' ha =>
        cases hhb with
        | app hh₂' hb =>
          have hτ1 : τ_h = .arrow _ τ_ha := hh₁.unique hh₁'
          have hτ2 : τ_h = .arrow _ τ_hb := hh₂.unique hh₂'
          have hτeq : τ_ha = τ_hb := by
            have := hτ1.symm.trans hτ2
            cases this; rfl
          subst hτeq
          have hab : evalClosed M θ ρ a = evalClosed M θ ρ b :=
            heq ⟨a, b⟩ (by simp)
          obtain ⟨vh₁, va, hvh₁, hva, _, _, hev₁⟩ := evalClosed_app hh₁' ha hρ
          obtain ⟨vh₂, vb, hvh₂, hvb, _, _, hev₂⟩ := evalClosed_app hh₂' hb hρ
          have hveq : vh₁ = vh₂ := Option.some.inj (hvh₁.symm.trans (hheq.trans hvh₂))
          have haeq : va = vb := Option.some.inj (hva.symm.trans (hab.trans hvb))
          have hstep : evalClosed M θ ρ (.app h₁ a) = evalClosed M θ ρ (.app h₂ b) := by
            rw [hev₁, hev₂, hveq, haeq]
          have heq' : ∀ p ∈ List.zipWith EqPair.mk as bs,
              evalClosed M θ ρ p.lhs = evalClosed M θ ρ p.rhs :=
            fun p hp ↦ heq p (by simp [hp])
          exact ih bs (.app h₁ a) (.app h₂ b) τ_ha hlen heq'
            (.app hh₁' ha) (.app hh₂' hb) hstep hau hbv

/-- Helper proving soundness preservation for any well-typed substitution step (`imitateOrProject`
or `foBind`). -/
private theorem preunifyStep_subst_sound {Base : Type uB} {TVar : Type uT}
    {Const : Type uC} {Var : Type uV} {sig : Const → PolyScheme Base}
    {s t : Term Base TVar Const Var}
    {σ τ : Term.Subst Base TVar Const Var} {ps : List (EqPair Base TVar Const Var)}
    (hsound : ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t
      (ConstrainedUnifier.mk σ ps))
    (hτ : HasType.WellTypedSubst sig τ) :
    ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t
      (ConstrainedUnifier.mk (Term.compSubst τ σ) (ps.map (EqPair.subst τ))) := by
  obtain ⟨hst, hσ, hwt, hsem⟩ := hsound
  obtain ⟨τ_st, hs_ty, ht_ty⟩ := EqPair.wellTyped_iff.mp hst
  refine ⟨hst, HasType.wellTypedSubst_comp hτ hσ, ?_, ?_⟩
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hwt q hq).subst hτ
  · intro M θ ρ hρ hall
    have hρ' := pullAssign_wellTyped hρ hτ
    have heq_sub : evalClosed M θ (pullAssign M θ ρ τ) (s.subst σ) =
        evalClosed M θ (pullAssign M θ ρ τ) (t.subst σ) := by
      apply hsem M θ (pullAssign M θ ρ τ) hρ'
      intro q hq
      obtain ⟨τq, hl, hr⟩ := EqPair.wellTyped_iff.mp (hwt q hq)
      have hel := eval_subst (M := M) (θ := θ) hl hρ hτ List.Forall₂.nil
      have her := eval_subst (M := M) (θ := θ) hr hρ hτ List.Forall₂.nil
      simp only [List.map_nil] at hel her
      have hq' := hall (q.subst τ) (List.mem_map_of_mem hq)
      exact hel.symm.trans (hq'.trans her)
    have hes := eval_subst (M := M) (θ := θ) (hs_ty.subst hσ) hρ hτ List.Forall₂.nil
    have het := eval_subst (M := M) (θ := θ) (ht_ty.subst hσ) hρ hτ List.Forall₂.nil
    simp only [List.map_nil] at hes het
    rw [← Term.subst_comp, ← Term.subst_comp]
    exact hes.trans (heq_sub.trans het.symm)

/-- Every single Huet preunification step preserves semantic soundness. -/
theorem preunifyStep_sound {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    {s t : Term Base TVar Const Var}
    {u₀ u₁ : ConstrainedUnifier Base TVar Const Var} {b : Bool}
    (hsound : ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t u₀)
    (hstep : PreunifyStep sig u₀ u₁ b) :
    ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t u₁ := by
  cases hstep with
  | delete σ p₁ p₂ u =>
    obtain ⟨hst, hσ, hwt, hsem⟩ := hsound
    refine ⟨hst, hσ, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hwt p (List.mem_append_left _ h1)
      · exact hwt p (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    · intro M θ ρ hρ hall
      apply hsem M θ ρ hρ
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hall p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact hall p (List.mem_append_right _ h2')
  | orient σ p₁ p₂ u v =>
    obtain ⟨hst, hσ, hwt, hsem⟩ := hsound
    refine ⟨hst, hσ, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hwt p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · obtain ⟨τ, hu, hv⟩ :=
            EqPair.wellTyped_iff.mp (hwt ⟨u, v⟩ (List.mem_append_right _ (List.mem_cons_self ..)))
          exact ⟨τ, hv, hu⟩
        · exact hwt p (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
    · intro M θ ρ hρ hall
      apply hsem M θ ρ hρ
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hall p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact (hall ⟨v, u⟩ (List.mem_append_right _ (List.mem_cons_self ..))).symm
        · exact hall p (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
  | decompose σ p₁ p₂ c tyArgs us vs hlen hpairs =>
    obtain ⟨hst, hσ, hwt, hsem⟩ := hsound
    refine ⟨hst, hσ, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hwt p (List.mem_append_left _ h1)
        · exact hpairs p h2
      · exact hwt p (List.mem_append_right _ (List.mem_cons_of_mem _ h3))
    · intro M θ ρ hρ hall
      apply hsem M θ ρ hρ
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hall p (List.mem_append_left _ (List.mem_append_left _ h1))
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · obtain ⟨τ, hu, hv⟩ := EqPair.wellTyped_iff.mp
            (hwt ⟨Term.appSpine (.const c tyArgs) us, Term.appSpine (.const c tyArgs) vs⟩
              (List.mem_append_right _ (List.mem_cons_self ..)))
          exact evalClosed_appSpine_args_congr hu hv hlen hρ fun q hq ↦
            hall q (List.mem_append_left _ (List.mem_append_right _ hq))
        · exact hall p (List.mem_append_right _ h2')
  | betaRedL σ p₁ p₂ u u' v hred =>
    obtain ⟨hst, hσ, hwt, hsem⟩ := hsound
    have huv := EqPair.wellTyped_iff.mp
      (hwt ⟨u, v⟩ (List.mem_append_right _ (List.mem_cons_self ..)))
    refine ⟨hst, hσ, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hwt p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · obtain ⟨τ, hu, hv⟩ := huv
          exact ⟨τ, hu.betaRed hred, hv⟩
        · exact hwt p (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
    · intro M θ ρ hρ hall
      apply hsem M θ ρ hρ
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hall p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · obtain ⟨τ, hu, _⟩ := huv
          have hbe := eval_betaRed (M := M) (θ := θ) hu hred hρ List.Forall₂.nil
          simp only [List.map_nil] at hbe
          exact hbe.trans (hall ⟨u', v⟩ (List.mem_append_right _ (List.mem_cons_self ..)))
        · exact hall p (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
  | betaRedR σ p₁ p₂ u v v' hred =>
    obtain ⟨hst, hσ, hwt, hsem⟩ := hsound
    have huv := EqPair.wellTyped_iff.mp
      (hwt ⟨u, v⟩ (List.mem_append_right _ (List.mem_cons_self ..)))
    refine ⟨hst, hσ, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hwt p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · obtain ⟨τ, hu, hv⟩ := huv
          exact ⟨τ, hu, hv.betaRed hred⟩
        · exact hwt p (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
    · intro M θ ρ hρ hall
      apply hsem M θ ρ hρ
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hall p (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · obtain ⟨τ, _, hv⟩ := huv
          have hbe := eval_betaRed (M := M) (θ := θ) hv hred hρ List.Forall₂.nil
          simp only [List.map_nil] at hbe
          exact (hall ⟨u, v'⟩ (List.mem_append_right _ (List.mem_cons_self ..))).trans hbe.symm
        · exact hall p (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
  | imitateOrProject σ τ ps hτ => exact preunifyStep_subst_sound hsound hτ
  | foBind σ τ ps hτ => exact preunifyStep_subst_sound hsound hτ

/-- Every constrained unifier reachable from `init s t` by a `PreunifyPath` of any depth `n`
is semantically sound in every Henkin model. -/
theorem preunifyPath_sound {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    {s t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (hs : HasType sig [] s τ) (ht : HasType sig [] t τ)
    {n : ℕ} {u : ConstrainedUnifier Base TVar Const Var}
    (hpath : PreunifyPath sig n (ConstrainedUnifier.init s t) u) :
    ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t u := by
  suffices ∀ {n : ℕ} {u₀ u₁ : ConstrainedUnifier Base TVar Const Var},
      ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t u₀ →
      PreunifyPath sig n u₀ u₁ →
      ConstrainedUnifier.Sound.{uB, uT, uC, uV, uM} sig s t u₁ from
    this (ConstrainedUnifier.sound_init hs ht) hpath
  intro n u₀ u₁ h₀ hp
  induction hp with
  | refl => exact h₀
  | stepZero hstep _ ih => exact ih (preunifyStep_sound h₀ hstep)
  | stepSucc hstep _ ih => exact ih (preunifyStep_sound h₀ hstep)

/-! ### Finiteness of `U_n(s, t)` on Finitely-Branching Preunification Trees (`main.tex:175-178`) -/

/-- A finitely branching higher-order preunification search tree (`main.tex:169-178`). -/
public inductive UnifTree (α : Type*) where
  /-- A node labeled by a constrained unifier with finitely many branching children. -/
  | node (val : α) (children : List (UnifTree α))

namespace UnifTree

variable {α : Type*}

/-- Depth-`n` unifiers `U_n` under the inclusive-leaf definition (`main.tex:170-176`): nodes at
depth `n` or leaves reached in fewer than `n` branching steps. -/
@[expose] public def depthN : ℕ → UnifTree α → List α
  | 0, .node a _ => [a]
  | _ + 1, .node a [] => [a]
  | n + 1, .node _ cs => cs.flatMap (depthN n)

/-- Nodes strictly at depth `n` in the unification tree (without retaining shallower leaves). -/
@[expose] public def exactDepth : ℕ → UnifTree α → List α
  | 0, .node a _ => [a]
  | n + 1, .node _ cs => cs.flatMap (exactDepth n)

/-- All leaves of a unification tree. -/
@[expose] public def leaves : UnifTree α → List α
  | .node a [] => [a]
  | .node _ cs => cs.flatMap leaves

/-- Maximum branching degree bound on every node of `T`. -/
public def BranchingLe (B : ℕ) : UnifTree α → Prop
  | .node _ cs => cs.length ≤ B ∧ ∀ c ∈ cs, BranchingLe B c

/-- Height bound on a unification tree: every root-to-leaf path has at most `h` edges. -/
public def HeightLe : ℕ → UnifTree α → Prop
  | 0, .node _ cs => cs = []
  | h + 1, .node _ cs => ∀ c ∈ cs, HeightLe h c

/-- Finiteness of the set `U_n(s, t)` of depth-`n` unifiers (`main.tex:177-178`). -/
theorem depthN_finite (T : UnifTree α) (n : ℕ) :
    ({ x | x ∈ T.depthN n } : Set α).Finite :=
  (T.depthN n).finite_toSet

/-- Finiteness of the exact-depth-`n` unifier set. -/
theorem exactDepth_finite (T : UnifTree α) (n : ℕ) :
    ({ x | x ∈ T.exactDepth n } : Set α).Finite :=
  (T.exactDepth n).finite_toSet

/-- Quantitative cardinality bound: if a preunification tree has branching factor at most `B ≥ 1`,
then `|U_n| ≤ B^n`. -/
theorem depthN_length_le {B : ℕ} (hB : 1 ≤ B) (n : ℕ) (T : UnifTree α)
    (hb : T.BranchingLe B) :
    (T.depthN n).length ≤ B ^ n := by
  induction n generalizing T with
  | zero =>
    cases T with
    | node a cs => simp [depthN]
  | succ k ih =>
    cases T with
    | node a cs =>
      cases cs with
      | nil =>
        simp only [depthN, List.length_singleton]
        exact Nat.one_le_pow (k + 1) B hB
      | cons c cs' =>
        simp only [depthN, List.length_flatMap]
        unfold BranchingLe at hb
        obtain ⟨hlen, hchild⟩ := hb
        have hsum_gen : ∀ l : List (UnifTree α),
            (∀ t ∈ l, (t.depthN k).length ≤ B ^ k) →
            (l.map (fun t ↦ (t.depthN k).length)).sum ≤ l.length * B ^ k := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h1 := hl x (List.mem_cons_self ..)
            have h2 := ihx (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
            omega
        have hsum := hsum_gen (c :: cs') (fun t ht ↦ ih t (hchild t ht))
        calc ((c :: cs').map (fun t ↦ (t.depthN k).length)).sum
            ≤ (c :: cs').length * B ^ k := hsum
          _ ≤ B * B ^ k := Nat.mul_le_mul_right (B ^ k) hlen
          _ = B ^ (k + 1) := by rw [pow_succ']

/-- Beyond the tree height `h`, `exactDepth n` is empty for all `n > h`. -/
theorem exactDepth_eq_nil_of_heightLe {h n : ℕ} {T : UnifTree α}
    (hh : T.HeightLe h) (hn : h < n) : T.exactDepth n = [] := by
  induction h generalizing n T with
  | zero =>
    cases T with
    | node a cs =>
      have hcs : cs = [] := hh
      subst hcs
      cases n with
      | zero => omega
      | succ k => rfl
  | succ h' ih =>
    cases T with
    | node a cs =>
      cases n with
      | zero => omega
      | succ k =>
        simp only [exactDepth, List.flatMap_eq_nil_iff]
        intro c hc
        exact ih (hh c hc) (Nat.lt_of_succ_lt_succ hn)

/-- At or beyond the tree height `h`, inclusive-leaf `depthN n` stabilizes to `T.leaves`. -/
theorem depthN_eq_leaves_of_heightLe {h n : ℕ} {T : UnifTree α}
    (hh : T.HeightLe h) (hn : h ≤ n) : T.depthN n = T.leaves := by
  induction h generalizing n T with
  | zero =>
    cases T with
    | node a cs =>
      have hcs : cs = [] := hh
      subst hcs
      cases n <;> simp [depthN, leaves]
  | succ h' ih =>
    cases T with
    | node a cs =>
      cases cs with
      | nil =>
        cases n with
        | zero => omega
        | succ k => simp [depthN, leaves]
      | cons c cs' =>
        cases n with
        | zero => omega
        | succ k =>
          simp only [depthN, leaves]
          have hcongr : ∀ (l : List (UnifTree α)),
              (∀ t ∈ l, t.depthN k = t.leaves) →
              l.flatMap (depthN k) = l.flatMap leaves := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ihx =>
              simp only [List.flatMap_cons]
              rw [hl x (List.mem_cons_self ..),
                ihx (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))]
          exact hcongr (c :: cs') fun t ht ↦ ih (hh t ht) (Nat.le_of_succ_le_succ hn)

end UnifTree

/-! ### Figure 1 Unification Tree (`x a b` vs. `f b a`, `main.tex:187-200`) -/

/-- Single base type `ι` for the Figure 1 unification tree (`main.tex:187-200`). -/
public inductive Fig1Base where
  | ι
  deriving DecidableEq

/-- Constants `a, b : ι` and `f : ι → ι → ι` for Figure 1 (`main.tex:187-200`). -/
public inductive Fig1Const where
  | a
  | b
  | f
  deriving DecidableEq

/-- Polymorphic signature of Figure 1. -/
@[expose] public def fig1Sig : Fig1Const → PolyScheme Fig1Base
  | .a => PolyScheme.mono (.base .ι)
  | .b => PolyScheme.mono (.base .ι)
  | .f => PolyScheme.mono (.arrow (.base .ι) (.arrow (.base .ι) (.base .ι)))

/-- Variables `x, x₁, x₂` used in the Figure 1 unification tree (`main.tex:187-200`). -/
public inductive Fig1Var where
  | x
  | x1
  | x2
  deriving DecidableEq

/-- Base polymorphic type `ι` in Figure 1. -/
@[expose] public def fig1TyI : PolyTy Fig1Base Empty := tyBase .ι

/-- Binary function type `ι → ι → ι` in Figure 1. -/
@[expose] public def fig1TyBin : PolyTy Fig1Base Empty :=
  .arrow fig1TyI (.arrow fig1TyI fig1TyI)

/-- Constant terms `a`, `b`, `f` in Figure 1. -/
@[expose] public def fig1A : Term Fig1Base Empty Fig1Const Fig1Var := .const .a []
/-- Constant `b` in Figure 1. -/
@[expose] public def fig1B : Term Fig1Base Empty Fig1Const Fig1Var := .const .b []
/-- Constant `f` in Figure 1. -/
@[expose] public def fig1F : Term Fig1Base Empty Fig1Const Fig1Var := .const .f []

/-- Term `x a b` in Figure 1 (`main.tex:199`). -/
@[expose] public def fig1LHS : Term Fig1Base Empty Fig1Const Fig1Var :=
  Term.appSpine (.fvar .x fig1TyBin) [fig1A, fig1B]

/-- Term `f b a` in Figure 1 (`main.tex:199`). -/
@[expose] public def fig1RHS : Term Fig1Base Empty Fig1Const Fig1Var :=
  Term.appSpine fig1F [fig1B, fig1A]

/-- Depth-1 imitation binding `x ↦ λ y z. f (x₁ y z) (x₂ y z)` in Figure 1. -/
@[expose] public noncomputable def fig1Step1Subst : Term.Subst Fig1Base Empty Fig1Const Fig1Var :=
  singleSubst .x fig1TyBin
    (imitateTerm [fig1TyI, fig1TyI] .f [] [(.x1, fig1TyBin), (.x2, fig1TyBin)])

/-- Depth-2 imitation binding `x₁ ↦ λ y z. b` (`σ₁` branch). -/
@[expose] public noncomputable def fig1Step2ImitSubst :
    Term.Subst Fig1Base Empty Fig1Const Fig1Var :=
  singleSubst .x1 fig1TyBin (imitateTerm [fig1TyI, fig1TyI] .b [] [])

/-- Depth-2 projection binding `x₁ ↦ λ y z. z` (`σ₂` branch). -/
@[expose] public noncomputable def fig1Step2ProjSubst :
    Term.Subst Fig1Base Empty Fig1Const Fig1Var :=
  singleSubst .x1 fig1TyBin (projectTerm [fig1TyI, fig1TyI] ⟨1, by decide⟩ [])

/-- Depth-3 imitation binding `x₂ ↦ λ y z. a`. -/
@[expose] public noncomputable def fig1Step3ImitSubst :
    Term.Subst Fig1Base Empty Fig1Const Fig1Var :=
  singleSubst .x2 fig1TyBin (imitateTerm [fig1TyI, fig1TyI] .a [] [])

/-- Depth-3 projection binding `x₂ ↦ λ y z. y`. -/
@[expose] public noncomputable def fig1Step3ProjSubst :
    Term.Subst Fig1Base Empty Fig1Const Fig1Var :=
  singleSubst .x2 fig1TyBin (projectTerm [fig1TyI, fig1TyI] ⟨0, by decide⟩ [])

/-- Remaining pair `x₁ a b ≟ b` after step 1 of Figure 1. -/
@[expose] public def fig1Pair1 : EqPair Fig1Base Empty Fig1Const Fig1Var :=
  ⟨Term.appSpine (.fvar .x1 fig1TyBin) [fig1A, fig1B], fig1B⟩

/-- Remaining pair `x₂ a b ≟ a` after step 1 and step 2 of Figure 1. -/
@[expose] public def fig1Pair2 : EqPair Fig1Base Empty Fig1Const Fig1Var :=
  ⟨Term.appSpine (.fvar .x2 fig1TyBin) [fig1A, fig1B], fig1A⟩

/-- Depth-1 constrained unifier of Figure 1. -/
@[expose] public noncomputable def fig1U1 : ConstrainedUnifier Fig1Base Empty Fig1Const Fig1Var :=
  ⟨Term.compSubst fig1Step1Subst Term.idSubst, [fig1Pair1, fig1Pair2]⟩

/-- First depth-2 constrained unifier `σ₁` of Figure 1 (`x₁ ↦ λ y z. b`). -/
@[expose] public noncomputable def fig1Sigma1 :
    ConstrainedUnifier Fig1Base Empty Fig1Const Fig1Var :=
  ⟨Term.compSubst fig1Step2ImitSubst fig1U1.subst, [fig1Pair2]⟩

/-- Second depth-2 constrained unifier `σ₂` of Figure 1 (`x₁ ↦ λ y z. z`). -/
@[expose] public noncomputable def fig1Sigma2 :
    ConstrainedUnifier Fig1Base Empty Fig1Const Fig1Var :=
  ⟨Term.compSubst fig1Step2ProjSubst fig1U1.subst, [fig1Pair2]⟩

/-- Concrete preunification tree for `x a b` and `f b a` (`main.tex:187-200`).

Each edge corresponds to one surviving imitation or projection step followed by deterministic
decomposition, β-normalization, and deletion (clashing branches fail and are pruned). -/
@[expose] public noncomputable def fig1Tree :
    UnifTree (ConstrainedUnifier Fig1Base Empty Fig1Const Fig1Var) :=
  .node (ConstrainedUnifier.init fig1LHS fig1RHS)
    [.node fig1U1
      [.node fig1Sigma1
        [.node ⟨Term.compSubst fig1Step3ImitSubst fig1Sigma1.subst, []⟩ [],
         .node ⟨Term.compSubst fig1Step3ProjSubst fig1Sigma1.subst, []⟩ []],
       .node fig1Sigma2
        [.node ⟨Term.compSubst fig1Step3ImitSubst fig1Sigma2.subst, []⟩ [],
         .node ⟨Term.compSubst fig1Step3ProjSubst fig1Sigma2.subst, []⟩ []]]]

/-- Helper: two-step β-reduction `((λ τ₁. λ τ₂. body) u) v ⟶* (body[1 := u])[0 := v]`. -/
private theorem betaRed_lam2_app {Base TVar Const Var : Type*}
    (τ₁ τ₂ : PolyTy Base TVar) (body u v : Term Base TVar Const Var) :
    Term.BetaRed (.app (.app (.lam τ₁ (.lam τ₂ body)) u) v)
      ((body.substBVar 1 (u.shift 1 0)).substBVar 0 v) := by
  apply Relation.ReflTransGen.head
  · exact .appL v (.beta τ₁ (.lam τ₂ body) u)
  · exact Relation.ReflTransGen.single (.beta τ₂ (body.substBVar 1 (u.shift 1 0)) v)

private theorem fig1Step1Subst_wellTyped :
    HasType.WellTypedSubst fig1Sig fig1Step1Subst := by
  apply wellTypedSubst_singleSubst
  exact hasType_imitateTerm [fig1TyI, fig1TyI] Fig1Const.f [] rfl [fig1TyI, fig1TyI] fig1TyI rfl
    [(Fig1Var.x1, fig1TyBin), (Fig1Var.x2, fig1TyBin)]
    (List.Forall₂.cons rfl (List.Forall₂.cons rfl .nil))

private theorem fig1Step2ImitSubst_wellTyped :
    HasType.WellTypedSubst fig1Sig fig1Step2ImitSubst := by
  apply wellTypedSubst_singleSubst
  exact hasType_imitateTerm [fig1TyI, fig1TyI] Fig1Const.b [] rfl [] fig1TyI rfl [] .nil

private theorem fig1Step2ProjSubst_wellTyped :
    HasType.WellTypedSubst fig1Sig fig1Step2ProjSubst := by
  apply wellTypedSubst_singleSubst
  exact hasType_projectTerm [fig1TyI, fig1TyI] ⟨1, by decide⟩ [] fig1TyI rfl [] .nil

private theorem fig1Step3ImitSubst_wellTyped :
    HasType.WellTypedSubst fig1Sig fig1Step3ImitSubst := by
  apply wellTypedSubst_singleSubst
  exact hasType_imitateTerm [fig1TyI, fig1TyI] Fig1Const.a [] rfl [] fig1TyI rfl [] .nil

private theorem fig1Step3ProjSubst_wellTyped :
    HasType.WellTypedSubst fig1Sig fig1Step3ProjSubst := by
  apply wellTypedSubst_singleSubst
  exact hasType_projectTerm [fig1TyI, fig1TyI] ⟨0, by decide⟩ [] fig1TyI rfl [] .nil

private theorem fig1_hasType_a : HasType fig1Sig [] fig1A fig1TyI := .const rfl
private theorem fig1_hasType_b : HasType fig1Sig [] fig1B fig1TyI := .const rfl
private theorem fig1_hasType_f : HasType fig1Sig [] fig1F fig1TyBin := .const rfl

private theorem fig1_hasType_lhs : HasType fig1Sig [] fig1LHS fig1TyI :=
  .app (.app (.fvar [] Fig1Var.x fig1TyBin) fig1_hasType_a) fig1_hasType_b

private theorem fig1_hasType_rhs : HasType fig1Sig [] fig1RHS fig1TyI :=
  .app (.app fig1_hasType_f fig1_hasType_b) fig1_hasType_a

private theorem fig1Pair1_wellTyped : fig1Pair1.WellTyped fig1Sig :=
  ⟨fig1TyI, .app (.app (.fvar [] Fig1Var.x1 fig1TyBin) fig1_hasType_a) fig1_hasType_b,
    fig1_hasType_b⟩

private theorem fig1Pair2_wellTyped : fig1Pair2.WellTyped fig1Sig :=
  ⟨fig1TyI, .app (.app (.fvar [] Fig1Var.x2 fig1TyBin) fig1_hasType_a) fig1_hasType_b,
    fig1_hasType_a⟩

/-- Reachability of `fig1U1` in 1 imitation step from `init (x a b) (f b a)`. -/
theorem fig1_path_depth1 :
    PreunifyPath fig1Sig 1 (ConstrainedUnifier.init fig1LHS fig1RHS) fig1U1 := by
  apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ fig1Step1Subst_wellTyped)
  have hsub : [⟨fig1LHS, fig1RHS⟩].map (EqPair.subst fig1Step1Subst) =
      [⟨.app (.app (imitateTerm [fig1TyI, fig1TyI] .f [] [(.x1, fig1TyBin), (.x2, fig1TyBin)])
        fig1A) fig1B, fig1RHS⟩] := by
    simp [EqPair.subst, fig1LHS, fig1RHS, fig1A, fig1B, fig1F, fig1Step1Subst, singleSubst_self]
  rw [hsub]
  have hbeta : Term.BetaRed
      (.app (.app (imitateTerm [fig1TyI, fig1TyI] .f [] [(.x1, fig1TyBin), (.x2, fig1TyBin)])
        fig1A) fig1B)
      (Term.appSpine fig1F [fig1Pair1.lhs, fig1Pair2.lhs]) := by
    have hraw := betaRed_lam2_app fig1TyI fig1TyI
      (Term.appSpine fig1F
        [Term.appSpine (.fvar Fig1Var.x1 fig1TyBin) [.bvar 1, .bvar 0],
         Term.appSpine (.fvar Fig1Var.x2 fig1TyBin) [.bvar 1, .bvar 0]])
      fig1A fig1B
    have hrange : (List.range 2).reverse = [1, 0] := rfl
    simpa [imitateTerm, bvarSpine, hrange, fig1Pair1, fig1Pair2, fig1F, fig1A, fig1B] using hraw
  apply PreunifyPath.stepZero (.betaRedL _ [] [] _ _ _ hbeta)
  have hdec := PreunifyStep.decompose (sig := fig1Sig)
    (Term.compSubst fig1Step1Subst Term.idSubst) [] [] .f []
    [fig1Pair1.lhs, fig1Pair2.lhs] [fig1B, fig1A] rfl (by
      intro p hp
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact fig1Pair1_wellTyped
      · exact fig1Pair2_wellTyped)
  exact PreunifyPath.stepZero hdec (.refl _)

/-- Reachability of `fig1Sigma1` (`x₁ ↦ λ y z. b`) in 2 steps from `init (x a b) (f b a)`. -/
theorem fig1_path_sigma1 :
    PreunifyPath fig1Sig 2 (ConstrainedUnifier.init fig1LHS fig1RHS) fig1Sigma1 := by
  have hstep : PreunifyPath fig1Sig 1 fig1U1 fig1Sigma1 := by
    apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ fig1Step2ImitSubst_wellTyped)
    have hsub : [fig1Pair1, fig1Pair2].map (EqPair.subst fig1Step2ImitSubst) =
        [⟨.app (.app (imitateTerm [fig1TyI, fig1TyI] .b [] []) fig1A) fig1B, fig1B⟩,
         fig1Pair2] := by
      simp [EqPair.subst, fig1Pair1, fig1Pair2, fig1A, fig1B, fig1Step2ImitSubst,
        singleSubst_self, singleSubst_ne]
    rw [hsub]
    have hbeta : Term.BetaRed
        (.app (.app (imitateTerm [fig1TyI, fig1TyI] .b [] []) fig1A) fig1B) fig1B := by
      simpa [imitateTerm, bvarSpine, fig1A, fig1B] using
        betaRed_lam2_app fig1TyI fig1TyI fig1B fig1A fig1B
    apply PreunifyPath.stepZero (.betaRedL _ [] [fig1Pair2] _ _ _ hbeta)
    exact PreunifyPath.stepZero (.delete _ [] [fig1Pair2] fig1B) (.refl _)
  exact fig1_path_depth1.trans hstep

/-- Reachability of `fig1Sigma2` (`x₁ ↦ λ y z. z`) in 2 steps from `init (x a b) (f b a)`. -/
theorem fig1_path_sigma2 :
    PreunifyPath fig1Sig 2 (ConstrainedUnifier.init fig1LHS fig1RHS) fig1Sigma2 := by
  have hstep : PreunifyPath fig1Sig 1 fig1U1 fig1Sigma2 := by
    apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ fig1Step2ProjSubst_wellTyped)
    have hsub : [fig1Pair1, fig1Pair2].map (EqPair.subst fig1Step2ProjSubst) =
        [⟨.app (.app (projectTerm [fig1TyI, fig1TyI] ⟨1, by decide⟩ []) fig1A) fig1B, fig1B⟩,
         fig1Pair2] := by
      simp [EqPair.subst, fig1Pair1, fig1Pair2, fig1A, fig1B, fig1Step2ProjSubst,
        singleSubst_self, singleSubst_ne]
    rw [hsub]
    have hbeta : Term.BetaRed
        (.app (.app (projectTerm [fig1TyI, fig1TyI] ⟨1, by decide⟩ []) fig1A) fig1B) fig1B := by
      simpa [projectTerm, bvarSpine, fig1A, fig1B] using
        betaRed_lam2_app fig1TyI fig1TyI (.bvar 0) fig1A fig1B
    apply PreunifyPath.stepZero (.betaRedL _ [] [fig1Pair2] _ _ _ hbeta)
    exact PreunifyPath.stepZero (.delete _ [] [fig1Pair2] fig1B) (.refl _)
  exact fig1_path_depth1.trans hstep

/-- Helper: resolving the final remaining pair `[fig1Pair2]` via imitation or projection. -/
private theorem fig1_path_resolve_pair2 (σ : Term.Subst Fig1Base Empty Fig1Const Fig1Var) :
    PreunifyPath fig1Sig 1 ⟨σ, [fig1Pair2]⟩ ⟨Term.compSubst fig1Step3ImitSubst σ, []⟩ ∧
    PreunifyPath fig1Sig 1 ⟨σ, [fig1Pair2]⟩ ⟨Term.compSubst fig1Step3ProjSubst σ, []⟩ := by
  constructor
  · apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ fig1Step3ImitSubst_wellTyped)
    have hsub : [fig1Pair2].map (EqPair.subst fig1Step3ImitSubst) =
        [⟨.app (.app (imitateTerm [fig1TyI, fig1TyI] .a [] []) fig1A) fig1B, fig1A⟩] := by
      simp [EqPair.subst, fig1Pair2, fig1A, fig1B, fig1Step3ImitSubst, singleSubst_self]
    rw [hsub]
    have hbeta : Term.BetaRed
        (.app (.app (imitateTerm [fig1TyI, fig1TyI] .a [] []) fig1A) fig1B) fig1A := by
      simpa [imitateTerm, bvarSpine, fig1A, fig1B] using
        betaRed_lam2_app fig1TyI fig1TyI fig1A fig1A fig1B
    apply PreunifyPath.stepZero (.betaRedL _ [] [] _ _ _ hbeta)
    exact PreunifyPath.stepZero (.delete _ [] [] fig1A) (.refl _)
  · apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ fig1Step3ProjSubst_wellTyped)
    have hsub : [fig1Pair2].map (EqPair.subst fig1Step3ProjSubst) =
        [⟨.app (.app (projectTerm [fig1TyI, fig1TyI] ⟨0, by decide⟩ []) fig1A) fig1B, fig1A⟩] := by
      simp [EqPair.subst, fig1Pair2, fig1A, fig1B, fig1Step3ProjSubst, singleSubst_self]
    rw [hsub]
    have hbeta : Term.BetaRed
        (.app (.app (projectTerm [fig1TyI, fig1TyI] ⟨0, by decide⟩ []) fig1A) fig1B) fig1A := by
      simpa [projectTerm, bvarSpine, fig1A, fig1B] using
        betaRed_lam2_app fig1TyI fig1TyI (.bvar 1) fig1A fig1B
    apply PreunifyPath.stepZero (.betaRedL _ [] [] _ _ _ hbeta)
    exact PreunifyPath.stepZero (.delete _ [] [] fig1A) (.refl _)

/-- Figure 1 has exactly 2 depth-2 unifiers `σ₁, σ₂` (`main.tex:189-191`), both carrying the
same single remaining constraint pair. -/
theorem fig1_depth2_count :
    (fig1Tree.depthN 2).length = 2 ∧
    fig1Tree.depthN 2 = [fig1Sigma1, fig1Sigma2] ∧
    fig1Sigma1.constraints = [Literal.neg fig1Pair2.lhs fig1Pair2.rhs] ∧
    fig1Sigma2.constraints = [Literal.neg fig1Pair2.lhs fig1Pair2.rhs] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Figure 1 has exactly 4 depth-3 unifiers, all of which are actual unifiers with empty
constraint clauses (`main.tex:192`). -/
theorem fig1_depth3_count :
    (fig1Tree.depthN 3).length = 4 ∧
    ∀ u ∈ fig1Tree.depthN 3, u.IsActualUnifier ∧ u.constraints = Clause.empty := by
  refine ⟨rfl, ?_⟩
  intro u hu
  simp only [fig1Tree, UnifTree.depthN, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Figure 1 has height at most `3`. -/
theorem fig1_heightLe_three : fig1Tree.HeightLe 3 := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  intro c1 hc1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
  rcases hc1 with rfl | rfl <;>
  · intro c2 hc2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl | rfl <;> rfl

/-- Exact-depth unifiers of Figure 1 vanish for all `n > 3` (`main.tex:192-193`). -/
theorem fig1_exactDepth_gt_three {n : ℕ} (hn : 3 < n) :
    (fig1Tree.exactDepth n).length = 0 := by
  rw [UnifTree.exactDepth_eq_nil_of_heightLe fig1_heightLe_three hn]
  rfl

/-- Under the inclusive-leaf definition (`main.tex:171-174`), Figure 1 retains all `4` leaf
unifiers for every `n ≥ 3` (contrast `fig1_exactDepth_gt_three` for `main.tex:192-193`). -/
theorem fig1_depthN_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (fig1Tree.depthN n).length = 4 := by
  rw [UnifTree.depthN_eq_leaves_of_heightLe fig1_heightLe_three hn]
  simp [fig1Tree, UnifTree.leaves]

/-- Every unifier in `fig1Tree.depthN n` (for all `n : ℕ`) is semantically sound in every Henkin
model. -/
theorem fig1_depthN_sound (n : ℕ) :
    ∀ u ∈ fig1Tree.depthN n,
      ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS u := by
  have h1 : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS fig1U1 :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs fig1_path_depth1
  have h2a : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS fig1Sigma1 :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs fig1_path_sigma1
  have h2b : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS fig1Sigma2 :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs fig1_path_sigma2
  have h3a : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS
      (ConstrainedUnifier.mk (Term.compSubst fig1Step3ImitSubst fig1Sigma1.subst) []) :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs
      (fig1_path_sigma1.trans (fig1_path_resolve_pair2 fig1Sigma1.subst).1)
  have h3b : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS
      (ConstrainedUnifier.mk (Term.compSubst fig1Step3ProjSubst fig1Sigma1.subst) []) :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs
      (fig1_path_sigma1.trans (fig1_path_resolve_pair2 fig1Sigma1.subst).2)
  have h3c : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS
      (ConstrainedUnifier.mk (Term.compSubst fig1Step3ImitSubst fig1Sigma2.subst) []) :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs
      (fig1_path_sigma2.trans (fig1_path_resolve_pair2 fig1Sigma2.subst).1)
  have h3d : ConstrainedUnifier.Sound.{0, 0, 0, 0, uM} fig1Sig fig1LHS fig1RHS
      (ConstrainedUnifier.mk (Term.compSubst fig1Step3ProjSubst fig1Sigma2.subst) []) :=
    preunifyPath_sound fig1_hasType_lhs fig1_hasType_rhs
      (fig1_path_sigma2.trans (fig1_path_resolve_pair2 fig1Sigma2.subst).2)
  match n with
  | 0 =>
    intro u hu
    simp only [fig1Tree, UnifTree.depthN, List.mem_singleton] at hu
    subst hu
    exact ConstrainedUnifier.sound_init fig1_hasType_lhs fig1_hasType_rhs
  | 1 =>
    intro u hu
    simp only [fig1Tree, UnifTree.depthN, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hu
    subst hu
    exact h1
  | 2 =>
    intro u hu
    simp only [fig1Tree, UnifTree.depthN, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact h2a
    · exact h2b
  | k + 3 =>
    intro u hu
    rw [UnifTree.depthN_eq_leaves_of_heightLe fig1_heightLe_three (by omega)] at hu
    simp only [fig1Tree, UnifTree.leaves, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact h3a
    · exact h3b
    · exact h3c
    · exact h3d

end Papers.arxiv_2407_05208
