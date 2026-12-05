module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15871.ProofSystems
public import Papers.arxiv_2402_15871.RegularSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Substitutions, Closure Under Substitutions, and Corollary 4.2

This module formalizes Section 4.1 (substitutions, Definition 4.1, and Corollary 4.2) of
Sam Buss and Emre Yolcu, "Regular resolution effectively simulates resolution" (`arXiv:2402.15871`).

## Main definitions

* `Papers.arxiv_2402_15871.SubstVal`, `Papers.arxiv_2402_15871.Subst`: partial substitutions
  mapping variables to literals or Boolean constants.
* `Papers.arxiv_2402_15871.applySubstLit`, `Papers.arxiv_2402_15871.applySubstClause`,
  `Papers.arxiv_2402_15871.applySubstCNF`: action of a substitution on literals, clauses, and
  CNF formulas.
* `Papers.arxiv_2402_15871.FiniteSubst`, `Papers.arxiv_2402_15871.encFiniteSubst`:
  finitely represented substitutions for polynomial-time algorithms.
* `Papers.arxiv_2402_15871.ClosedUnderSubstitutions`,
  `Papers.arxiv_2402_15871.PClosedUnderSubstitutions`: Definition 4.1
  (`def:closure-under-substitutions`).
* `Papers.arxiv_2402_15871.bussYolcuFiniteSubst`, `Papers.arxiv_2402_15871.bussYolcuSubst`:
  the substitution collapsing every auxiliary variable `W[x, j]` back to `x`.

## Main results

* `Papers.arxiv_2402_15871.not_satisfiable_applySubstCNF`: substitutions preserve
  unsatisfiability.
* `Papers.arxiv_2402_15871.applySubstCNF_bussYolcuFormula_of_not_isTautology`:
  `bussYolcuFormula φ h` collapses to `φ` under `bussYolcuSubst φ h` for tautology-free `φ`.
* `Papers.arxiv_2402_15871.not_closedUnderSubstitutions_regularResolution`: Corollary 4.2
  (`cor:regular-under-substitutions`) — regular resolution is not closed under substitutions.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Substitutions on literals, clauses, and CNF formulas -/

/-- A substitution target: either a literal or a Boolean constant (`⊥`/`⊤`). -/
inductive SubstVal (V : Type*) where
  | lit (l : Literal V)
  | const (b : Bool)
  deriving DecidableEq

/-- Negation of a substitution value. -/
@[expose] def SubstVal.neg {V : Type*} : SubstVal V → SubstVal V
  | .lit (v, b) => .lit (v, !b)
  | .const b => .const (!b)

@[simp] theorem SubstVal.neg_lit {V : Type*} (v : V) (b : Bool) :
    (SubstVal.lit (v, b)).neg = .lit (v, !b) := rfl

@[simp] theorem SubstVal.neg_const {V : Type*} (b : Bool) :
    (SubstVal.const (V := V) b).neg = .const (!b) := rfl

@[simp] theorem SubstVal.neg_neg {V : Type*} : ∀ x : SubstVal V, x.neg.neg = x
  | .lit (v, b) => by simp [SubstVal.neg]
  | .const b => by simp [SubstVal.neg]

/-- A partial substitution `σ : V → Option (SubstVal V)` (`none` leaves the variable unchanged). -/
abbrev Subst (V : Type*) : Type _ := V → Option (SubstVal V)

/-- Action of a substitution `σ` on a literal `(v, b)`. -/
@[expose] def applySubstLit {V : Type*} (σ : Subst V) (l : Literal V) : SubstVal V :=
  match σ l.1 with
  | some val => if l.2 then val else val.neg
  | none => .lit l

theorem applySubstLit_neg {V : Type*} (σ : Subst V) (x : V) (b : Bool) :
    applySubstLit σ (x, !b) = (applySubstLit σ (x, b)).neg := by
  simp only [applySubstLit]
  cases σ x with
  | none => rfl
  | some val => cases b <;> simp

/-- Boolean tautology check for a clause over a decidable variable type. -/
@[expose] def isTautologyBool {V : Type*} [DecidableEq V] (c : Clause V) : Bool :=
  c.any fun l => decide ((l.1, !l.2) ∈ c)

theorem isTautologyBool_eq_true_iff {V : Type*} [DecidableEq V] {c : Clause V} :
    isTautologyBool c = true ↔ Clause.IsTautology c := by
  simp only [isTautologyBool, List.any_eq_true, decide_eq_true_eq, Clause.isTautology_iff]
  constructor
  · rintro ⟨⟨x, b⟩, h1, h2⟩
    cases b
    · exact ⟨x, h2, h1⟩
    · exact ⟨x, h1, h2⟩
  · rintro ⟨x, ht, hf⟩
    exact ⟨(x, true), ht, hf⟩

/-- Extract the literal singleton from a `SubstVal`, or `[]` for a Boolean constant. -/
@[expose] def substValToLits {V : Type*} : SubstVal V → List (Literal V)
  | .lit l => [l]
  | .const _ => []

/-- Action of a substitution `σ` on a clause `c`: returns `none` if `σ(c)` is tautological
(contains `⊤` or complementary literals), and `some (σ(c) \ {⊥})` otherwise. -/
@[expose] def applySubstClause {V : Type*} [DecidableEq V] (σ : Subst V) (c : Clause V) :
    Option (Clause V) :=
  let mapped := c.map (applySubstLit σ)
  let lits := mapped.flatMap substValToLits
  if mapped.any (· == .const true) || isTautologyBool lits then none else some lits

/-- Action of a substitution `σ` on a CNF formula `φ`: drops clauses mapped to `⊤`. -/
@[expose] def applySubstCNF {V : Type*} [DecidableEq V] (σ : Subst V) (φ : CNF V) : CNF V :=
  φ.flatMap fun c => (applySubstClause σ c).elim [] fun c' => [c']

private theorem mem_substLits_iff {V : Type*} (σ : Subst V) (c : Clause V) (l : Literal V) :
    l ∈ (c.map (applySubstLit σ)).flatMap substValToLits ↔
      ∃ l₀ ∈ c, applySubstLit σ l₀ = .lit l := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨sv, ⟨l₀, hl₀, rfl⟩, hl⟩
    cases h : applySubstLit σ l₀ with
    | const _ => simp [h, substValToLits] at hl
    | lit l' =>
      rw [h] at hl
      simp only [substValToLits, List.mem_singleton] at hl
      exact ⟨l₀, hl₀, hl ▸ h⟩
  · rintro ⟨l₀, hl₀, h⟩
    exact ⟨.lit l, ⟨l₀, hl₀, h⟩, by simp [substValToLits]⟩

theorem applySubstClause_eq_none_iff {V : Type*} [DecidableEq V] {σ : Subst V} {c : Clause V} :
    applySubstClause σ c = none ↔
      (∃ l ∈ c, applySubstLit σ l = .const true) ∨
      ∃ x : V, (∃ l₁ ∈ c, applySubstLit σ l₁ = .lit (x, true)) ∧
        (∃ l₂ ∈ c, applySubstLit σ l₂ = .lit (x, false)) := by
  unfold applySubstClause
  dsimp only
  split_ifs with hcond
  · simp only [true_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.mem_map,
      isTautologyBool_eq_true_iff, Clause.isTautology_iff, mem_substLits_iff] at hcond
    rcases hcond with ⟨_, ⟨l, hl, h⟩, rfl⟩ | h
    · exact Or.inl ⟨l, hl, h⟩
    · exact Or.inr h
  · simp only [false_iff]
    intro h
    apply hcond
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.mem_map,
      isTautologyBool_eq_true_iff, Clause.isTautology_iff, mem_substLits_iff]
    rcases h with ⟨l, hl, hct⟩ | h
    · exact Or.inl ⟨.const true, ⟨l, hl, hct⟩, rfl⟩
    · exact Or.inr h

theorem applySubstClause_eq_some_iff {V : Type*} [DecidableEq V] {σ : Subst V} {c c' : Clause V}
    (h : applySubstClause σ c = some c') :
    ¬ Clause.IsTautology c' ∧
    (∀ l ∈ c, applySubstLit σ l ≠ .const true) ∧
    ∀ l : Literal V, l ∈ c' ↔ ∃ l₀ ∈ c, applySubstLit σ l₀ = .lit l := by
  unfold applySubstClause at h
  dsimp only at h
  split_ifs at h with hcond
  cases h
  simp only [Bool.or_eq_true, not_or, isTautologyBool_eq_true_iff, List.any_eq_true,
    beq_iff_eq, List.mem_map] at hcond
  refine ⟨hcond.2, ?_, fun l => mem_substLits_iff σ c l⟩
  intro l hl hct
  exact hcond.1 ⟨.const true, ⟨l, hl, hct⟩, rfl⟩

theorem applySubstClause_nil {V : Type*} [DecidableEq V] (σ : Subst V) :
    applySubstClause σ [] = some [] := by
  simp [applySubstClause, isTautologyBool]

theorem applySubstCNF_singleton_nil {V : Type*} [DecidableEq V] (σ : Subst V) :
    applySubstCNF σ [[]] = [[]] := by
  simp [applySubstCNF, applySubstClause_nil]

theorem mem_applySubstCNF_iff {V : Type*} [DecidableEq V] {σ : Subst V} {φ : CNF V}
    {c' : Clause V} :
    c' ∈ applySubstCNF σ φ ↔ ∃ c ∈ φ, applySubstClause σ c = some c' := by
  simp only [applySubstCNF, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    cases h : applySubstClause σ c with
    | none => simp [h] at hmem
    | some d =>
      rw [h] at hmem
      simp only [Option.elim_some, List.mem_singleton] at hmem
      exact ⟨c, hc, hmem ▸ h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by simp [h]⟩

/-- Substitutions respect literal-set equality of clauses. -/
theorem applySubstClause_setEq {V : Type*} [DecidableEq V] (σ : Subst V) {c₁ c₂ : Clause V}
    (hse : Clause.SetEq c₁ c₂) :
    (applySubstClause σ c₁ = none ↔ applySubstClause σ c₂ = none) ∧
    ∀ c₁' c₂', applySubstClause σ c₁ = some c₁' → applySubstClause σ c₂ = some c₂' →
      Clause.SetEq c₁' c₂' := by
  constructor
  · simp only [applySubstClause_eq_none_iff]
    exact or_congr (exists_congr fun l => and_congr_left fun _ => hse l)
      (exists_congr fun x => and_congr
        (exists_congr fun l => and_congr_left fun _ => hse l)
        (exists_congr fun l => and_congr_left fun _ => hse l))
  · intro c₁' c₂' h1 h2 l
    rw [(applySubstClause_eq_some_iff h1).2.2 l, (applySubstClause_eq_some_iff h2).2.2 l]
    exact exists_congr fun l₀ => and_congr_left fun _ => hse l₀

/-- Substitutions preserve unsatisfiability. -/
theorem not_satisfiable_applySubstCNF {V : Type*} [DecidableEq V] {φ : CNF V}
    (h : ¬ φ.Satisfiable) (σ : Subst V) : ¬ (applySubstCNF σ φ).Satisfiable := by
  rintro ⟨α, hα⟩
  let α' : V → Bool := fun v =>
    match σ v with
    | none => α v
    | some (.const b) => b
    | some (.lit (y, b)) => if b then α y else !(α y)
  have hlit : ∀ l : Literal V,
      (match applySubstLit σ l with
        | .const b => b
        | .lit (y, b) => α y == b) = (α' l.1 == l.2) := by
    rintro ⟨v, b⟩
    simp only [applySubstLit, α']
    cases σ v with
    | none => simp
    | some val =>
      cases val with
      | const c => cases b <;> cases c <;> rfl
      | lit p =>
        obtain ⟨y, d⟩ := p
        cases b <;> cases d <;> cases hy : α y <;> simp [SubstVal.neg, hy]
  refine h ⟨α', (CNF.eval_eq_true_iff α' φ).2 fun c hc => ?_⟩
  cases hsc : applySubstClause σ c with
  | none =>
    rcases applySubstClause_eq_none_iff.1 hsc with ⟨l, hl, hct⟩ | ⟨x, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩
    · refine (Clause.eval_eq_true_iff α' c).2 ⟨l, hl, ?_⟩
      have h0 := hlit l
      rw [hct] at h0
      exact beq_iff_eq.1 h0.symm
    · cases hx : α x
      · refine (Clause.eval_eq_true_iff α' c).2 ⟨l₂, hl₂, ?_⟩
        have h0 := hlit l₂
        rw [h2] at h0
        dsimp only at h0
        rw [hx] at h0
        exact beq_iff_eq.1 h0.symm
      · refine (Clause.eval_eq_true_iff α' c).2 ⟨l₁, hl₁, ?_⟩
        have h0 := hlit l₁
        rw [h1] at h0
        dsimp only at h0
        rw [hx] at h0
        exact beq_iff_eq.1 h0.symm
  | some c' =>
    have hc' : c' ∈ applySubstCNF σ φ := mem_applySubstCNF_iff.2 ⟨c, hc, hsc⟩
    obtain ⟨l', hl', hev⟩ :=
      (Clause.eval_eq_true_iff α c').1 ((CNF.eval_eq_true_iff α (applySubstCNF σ φ)).1 hα c' hc')
    obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hsc).2.2 l').1 hl'
    refine (Clause.eval_eq_true_iff α' c).2 ⟨l₀, hl₀, ?_⟩
    have h0 := hlit l₀
    rw [hmap] at h0
    dsimp only at h0
    have hbeq : (α l'.1 == l'.2) = true := beq_iff_eq.2 hev
    rw [hbeq] at h0
    exact beq_iff_eq.1 h0.symm

/-! ### Finite substitutions and Definition 4.1 -/

/-- A finitely represented substitution as an association list `(v, val)`. -/
abbrev FiniteSubst : Type := List (ℕ × SubstVal ℕ)

/-- Convert a finite substitution association list to a partial substitution `Subst ℕ`. -/
@[expose] def FiniteSubst.toSubst (σ : FiniteSubst) : Subst ℕ :=
  fun v => (σ.find? fun p => p.1 == v).map Prod.snd

theorem applySubstLit_toSubst (σ : FiniteSubst) (l : Literal ℕ) :
    applySubstLit σ.toSubst l =
      ((σ.find? fun p => p.1 == l.1).map Prod.snd).elim (.lit l)
        fun v => if l.2 then v else v.neg := by
  unfold applySubstLit FiniteSubst.toSubst
  cases (σ.find? fun p => p.1 == l.1).map Prod.snd <;> rfl

/-- Raw pair representation of `SubstVal ℕ` for binary encoding. -/
@[expose] def substValToRaw : SubstVal ℕ → Bool × Literal ℕ
  | .const b => (false, (0, b))
  | .lit l => (true, l)

@[simp] theorem substValToRaw_const (b : Bool) : substValToRaw (.const b) = (false, (0, b)) := rfl

@[simp] theorem substValToRaw_lit (l : Literal ℕ) : substValToRaw (.lit l) = (true, l) := rfl

theorem substValToRaw_injective : Function.Injective substValToRaw := by
  intro a b h
  cases a <;> cases b <;>
    simp only [substValToRaw, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
  · exact congrArg SubstVal.lit h
  · exact congrArg SubstVal.const h

/-- Binary encoding of `SubstVal ℕ`. -/
abbrev encSubstVal : SubstVal ℕ ↪ List Bool :=
  ⟨fun v => encPair encBool (encPair encNat encBool) (substValToRaw v),
    (encPair encBool (encPair encNat encBool)).injective.comp substValToRaw_injective⟩

/-- Binary encoding of `FiniteSubst`. -/
abbrev encFiniteSubst : FiniteSubst ↪ List Bool :=
  encList (encPair encNat encSubstVal)

/-- **Closure under substitutions** (Definition 4.1, `def:closure-under-substitutions`):
for a polynomial `p`, every `P`-proof `π` of `φ` and every substitution `σ` yield a `P`-proof of
`applySubstCNF σ φ` of bit-length at most `p(|π|)`. -/
@[expose] def ClosedUnderSubstitutions (P : ProofSystem encCNF UNSAT) : Prop :=
  ∃ p : Polynomial ℕ, ∀ (φ : CNF ℕ) (σ : Subst ℕ) (π : List Bool),
    P π = φ →
    ∃ π' : List Bool, P π' = applySubstCNF σ φ ∧ π'.length ≤ p.eval π.length

/-- **P-closure under substitutions** (Definition 4.1, `def:closure-under-substitutions`):
there exists a polynomial-time algorithm mapping `(π, σ)` to a `P`-proof of `P(π)|_σ`. -/
@[expose] def PClosedUnderSubstitutions (P : ProofSystem encCNF UNSAT) : Prop :=
  ∃ t : List Bool × FiniteSubst → List Bool,
    ComputableInPolyTime t (encPair encBits encFiniteSubst) encBits ∧
    ∀ (π : List Bool) (σ : FiniteSubst),
      P (t (π, σ)) = applySubstCNF σ.toSubst (P π)

/-! ### The Buss–Yolcu collapsing substitution and Corollary 4.2 -/

/-- Finite substitution mapping `W[x, j] ↦ x` for all `x ∈ φ.distinctVars` and `1 ≤ j < h`. -/
@[expose] def bussYolcuFiniteSubst (φ : CNF ℕ) (h : ℕ) : FiniteSubst :=
  φ.distinctVars.flatMap fun x =>
    (List.range (h - 1)).map fun j =>
      (levelVar φ h x (j + 1), .lit (x, true))

/-- Partial substitution corresponding to `bussYolcuFiniteSubst φ h`. -/
@[expose] def bussYolcuSubst (φ : CNF ℕ) (h : ℕ) : Subst ℕ :=
  (bussYolcuFiniteSubst φ h).toSubst

private theorem find?_eq_some_of_unique_key {α : Type*} {L : List (ℕ × α)} {k : ℕ} {v : α}
    (hmem : (k, v) ∈ L) (huniq : ∀ p ∈ L, p.1 = k → p.2 = v) :
    L.find? (fun p => p.1 == k) = some (k, v) := by
  induction L with
  | nil => cases hmem
  | cons p t ih =>
    simp only [List.find?_cons]
    by_cases hpk : p.1 = k
    · have hpv : p.2 = v := huniq p List.mem_cons_self hpk
      have hpeq : p = (k, v) := Prod.ext hpk hpv
      simp [hpeq]
    · have hbeq : (p.1 == k) = false := beq_false_of_ne hpk
      rw [hbeq]
      rcases List.mem_cons.1 hmem with heq | ht
      · exact absurd (congrArg Prod.fst heq).symm hpk
      · exact ih ht fun q hq => huniq q (List.mem_cons_of_mem _ hq)

/-- `bussYolcuSubst φ h` sends every `levelVar φ h x j` (`x ∈ φ.distinctVars`, `1 ≤ j < h`) to
`some (.lit (x, true))`. -/
theorem bussYolcuSubst_levelVar {φ : CNF ℕ} {h x j : ℕ}
    (hx : x ∈ φ.distinctVars) (hj1 : 1 ≤ j) (hj2 : j < h) :
    bussYolcuSubst φ h (levelVar φ h x j) = some (.lit (x, true)) := by
  have hj' : j - 1 < h - 1 := by omega
  have hj_eq : (j - 1) + 1 = j := by omega
  have hmem : (levelVar φ h x j, SubstVal.lit (x, true)) ∈ bussYolcuFiniteSubst φ h := by
    simp only [bussYolcuFiniteSubst, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨x, hx, j - 1, hj', by rw [hj_eq]⟩
  have huniq : ∀ p ∈ bussYolcuFiniteSubst φ h,
      p.1 = levelVar φ h x j → p.2 = .lit (x, true) := by
    intro p hp hp1
    simp only [bussYolcuFiniteSubst, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨x', hx', j', hj'lt, rfl⟩ := hp
    have hinj := levelVar_inj hx' hx (by omega) (by omega) hj1 hj2.le hp1
    rw [hinj.1]
  simp only [bussYolcuSubst, FiniteSubst.toSubst, find?_eq_some_of_unique_key hmem huniq,
    Option.map_some]

/-- `bussYolcuSubst φ h` leaves every variable below `freshBase φ` unchanged. -/
theorem bussYolcuSubst_of_lt_freshBase {φ : CNF ℕ} {h v : ℕ} (hv : v < freshBase φ) :
    bussYolcuSubst φ h v = none := by
  simp only [bussYolcuSubst, FiniteSubst.toSubst, Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp
  simp only [bussYolcuFiniteSubst, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨x, _, j, hj, rfl⟩ := hp
  have hge : freshBase φ ≤ levelVar φ h x (j + 1) := freshBase_le_levelVar (by omega)
  simp only [beq_iff_eq]
  omega

private theorem flatMap_singleton_eq {α : Type*} (l : List α) :
    l.flatMap (fun x => [x]) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.singleton_append, ih]

/-- Action of `bussYolcuSubst φ h` on `bussYolcuFormula φ h`: drops all added equivalence clauses
and keeps exactly the non-tautological clauses of `φ`. -/
theorem applySubstCNF_bussYolcuFormula (φ : CNF ℕ) (h : ℕ) :
    applySubstCNF (bussYolcuSubst φ h) (bussYolcuFormula φ h) =
      φ.filter fun c => !isTautologyBool c := by
  have hadded : ∀ c ∈ addedTwoClauses φ h,
      applySubstClause (bussYolcuSubst φ h) c = none := by
    intro c hc
    rw [mem_addedTwoClauses] at hc
    obtain ⟨x, hx, j, hj, hcmem⟩ := hc
    have h1 : bussYolcuSubst φ h (levelVar φ h x (j + 1)) = some (.lit (x, true)) :=
      bussYolcuSubst_levelVar hx (by omega) (by omega)
    have h2 : ∀ b : Bool,
        applySubstLit (bussYolcuSubst φ h) (levelVar φ h x (j + 2), b) = .lit (x, b) := by
      intro b
      by_cases htop : j + 2 = h
      · rw [htop, levelVar_top]
        simp [applySubstLit, bussYolcuSubst_of_lt_freshBase (lt_freshBase_of_mem_distinctVars hx)]
      · have hsub2 : bussYolcuSubst φ h (levelVar φ h x (j + 2)) = some (.lit (x, true)) :=
          bussYolcuSubst_levelVar hx (by omega) (by omega)
        cases b <;> simp [applySubstLit, hsub2]
    rcases hcmem with rfl | rfl
    · refine applySubstClause_eq_none_iff.2 (Or.inr ⟨x, ?_, ?_⟩)
      · exact ⟨(levelVar φ h x (j + 2), true), by simp, h2 true⟩
      · exact ⟨(levelVar φ h x (j + 1), false), by simp, by simp [applySubstLit, h1]⟩
    · refine applySubstClause_eq_none_iff.2 (Or.inr ⟨x, ?_, ?_⟩)
      · exact ⟨(levelVar φ h x (j + 1), true), by simp, by simp [applySubstLit, h1]⟩
      · exact ⟨(levelVar φ h x (j + 2), false), by simp, h2 false⟩
  have horig : ∀ c ∈ φ,
      applySubstClause (bussYolcuSubst φ h) c =
        if isTautologyBool c then none else some c := by
    intro c hc
    have hmap : c.map (applySubstLit (bussYolcuSubst φ h)) = c.map SubstVal.lit := by
      refine List.map_congr_left fun l hl => ?_
      have hv : l.1 < freshBase φ :=
        lt_freshBase_of_mem_vars (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
      simp [applySubstLit, bussYolcuSubst_of_lt_freshBase hv]
    have hno_const : (c.map SubstVal.lit).any (· == .const true) = false := by
      simp [List.any_eq_false]
    simp only [applySubstClause, hmap, hno_const, Bool.false_or, List.flatMap_map,
      substValToLits, flatMap_singleton_eq]
  have hnil : applySubstCNF (bussYolcuSubst φ h) (addedTwoClauses φ h) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro c' hc'
    obtain ⟨c, hc, hsome⟩ := mem_applySubstCNF_iff.1 hc'
    rw [hadded c hc] at hsome
    cases hsome
  rw [bussYolcuFormula_eq_append]
  simp only [applySubstCNF, List.flatMap_append]
  have hnil' : (addedTwoClauses φ h).flatMap
      (fun c => (applySubstClause (bussYolcuSubst φ h) c).elim [] fun c' => [c']) = [] := hnil
  rw [hnil', List.append_nil]
  have hgen : ∀ l : CNF ℕ, (∀ c ∈ l, applySubstClause (bussYolcuSubst φ h) c =
        if isTautologyBool c then none else some c) →
      l.flatMap (fun c => (applySubstClause (bussYolcuSubst φ h) c).elim [] fun c' => [c']) =
        l.filter fun c => !isTautologyBool c := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha := hl a List.mem_cons_self
      have ht := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
      simp only [List.flatMap_cons, List.filter_cons, ha, ht]
      cases isTautologyBool a <;> simp
  exact hgen φ horig

/-- For any tautology-free CNF formula `φ`, `bussYolcuFormula φ h` collapses identically to `φ`
under `bussYolcuSubst φ h`. -/
theorem applySubstCNF_bussYolcuFormula_of_not_isTautology {φ : CNF ℕ}
    (hnt : ∀ c ∈ φ, ¬ Clause.IsTautology c) (h : ℕ) :
    applySubstCNF (bussYolcuSubst φ h) (bussYolcuFormula φ h) = φ := by
  rw [applySubstCNF_bussYolcuFormula]
  refine List.filter_eq_self.2 fun c hc => ?_
  have hfalse : isTautologyBool c = false := by
    rw [Bool.eq_false_iff, Ne, isTautologyBool_eq_true_iff]
    exact hnt c hc
  simp [hfalse]

private theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [encNat_apply, Nat.bit0_bits m hm.ne', List.length_cons]
        have h := ih m (by omega)
        rw [encNat_apply] at h
        omega
    · rw [encNat_apply, Nat.bit1_bits, List.length_cons]
      have h := ih m (by omega)
      rw [encNat_apply] at h
      omega

private theorem length_encList_le_mul' {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hM a List.mem_cons_self
    have ht := ih fun b hb => hM b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul t.length]
    omega

private theorem length_encCNF_spoiledGT_le (q : ℕ) (hq : 1 ≤ q) :
    (encCNF (spoiledGT q)).length ≤ 10 ^ 10 * q ^ 6 := by
  set n := gtNumVerts q
  have hn : n = 27 * q := rfl
  have hn1 : 1 ≤ n := by omega
  have hcl_len : ∀ c ∈ spoiledGT q, c.length ≤ n + 4 := by
    intro c hc
    rw [mem_spoiledGT] at hc
    rcases hc with hnm | htr
    · rw [mem_noMaxClauses] at hnm
      obtain ⟨u, _, rfl⟩ := hnm
      exact (length_noMaxClause_le q u).trans (by omega)
    · rw [mem_transClauses] at htr
      obtain ⟨u, _, v, _, w, _, _, _, _, hmem⟩ := htr
      exact (length_le_four_of_mem_transClausesFor hmem).trans (by omega)
  have hlit_enc : ∀ c ∈ spoiledGT q, ∀ l ∈ c,
      (encPair encNat encBool l).length ≤ 2 * n ^ 2 + 2 := by
    intro c hc l hl
    have hv : l.1 ∈ (spoiledGT q).vars := CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
    obtain ⟨a, b, hab, hb, hvar⟩ := mem_vars_spoiledGT hv
    have hv_lt : l.1 < n ^ 2 := by
      rw [hvar, edgeVar_eq]
      have ha' : a + 1 ≤ n := by omega
      have hmul : a * n + b < (a + 1) * n := by nlinarith
      calc a * n + b < (a + 1) * n := hmul
        _ ≤ n * n := Nat.mul_le_mul_right n ha'
        _ = n ^ 2 := by ring
    have hnat : (encNat l.1).length ≤ n ^ 2 := (length_encNat_le l.1).trans hv_lt.le
    have hbool : (encBool l.2).length = 1 := by cases l.2 <;> rfl
    simp only [length_encPair, hbool]
    omega
  have hcl_enc : ∀ c ∈ spoiledGT q, (encClauseNat c).length ≤ (n + 4) * (4 * n ^ 2 + 5) := by
    intro c hc
    have h1 := length_encList_le_mul' (encPair encNat encBool) c (2 * n ^ 2 + 2) (hlit_enc c hc)
    have h2 : 2 * (2 * n ^ 2 + 2) + 1 = 4 * n ^ 2 + 5 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (hcl_len c hc))
  have hphi_len : (spoiledGT q).length ≤ n + 2 * n ^ 3 := by
    rw [length_spoiledGT, length_noMaxClauses]
    exact Nat.add_le_add_left (length_transClauses_le q) n
  have htot := length_encList_le_mul' encClauseNat (spoiledGT q) ((n + 4) * (4 * n ^ 2 + 5)) hcl_enc
  have hfin : (n + 2 * n ^ 3) * (2 * ((n + 4) * (4 * n ^ 2 + 5)) + 1) ≤ 10 ^ 10 * q ^ 6 := by
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq
    have hq_le_q3 : q ≤ q ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq (show 1 ≤ 3 by omega)
    have hq2_le_q3 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq (show 2 ≤ 3 by omega)
    have h1 : n + 2 * n ^ 3 ≤ 40000 * q ^ 3 := by
      have heq : n + 2 * n ^ 3 = 27 * q + 39366 * q ^ 3 := by rw [hn]; ring
      rw [heq]; omega
    have h2 : 2 * ((n + 4) * (4 * n ^ 2 + 5)) + 1 ≤ 250000 * q ^ 3 := by
      have heq : 2 * ((n + 4) * (4 * n ^ 2 + 5)) + 1 =
          157464 * q ^ 3 + 23328 * q ^ 2 + 270 * q + 41 := by rw [hn]; ring
      rw [heq]; omega
    calc (n + 2 * n ^ 3) * (2 * ((n + 4) * (4 * n ^ 2 + 5)) + 1)
        ≤ (40000 * q ^ 3) * (250000 * q ^ 3) := Nat.mul_le_mul h1 h2
      _ = 10 ^ 10 * q ^ 6 := by ring
  exact htot.trans ((Nat.mul_le_mul_right _ hphi_len).trans hfin)

private theorem add_two_le_two_pow {t : ℕ} (ht : 2 ≤ t) : t + 2 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le ht with h2 | hgt
    · have hk : k = 1 := by omega
      subst hk; decide
    · have hk := ih (by omega)
      rw [pow_succ]
      omega

private theorem exists_poly_lt_two_pow (K D : ℕ) : ∃ M : ℕ, 1 ≤ M ∧ K * (M + 1) ^ D < 2 ^ M := by
  let s := D + 1
  let t := K * s ^ D + 2
  have ht : 2 ≤ t := by omega
  have h2t : t + 2 ≤ 2 ^ t := add_two_le_two_pow ht
  let M := s * 2 ^ t - 1
  have hs1 : 1 ≤ s := by omega
  have hs2t : 4 ≤ s * 2 ^ t := by
    have : 4 ≤ 2 ^ t := by omega
    nlinarith
  have hM1 : 1 ≤ M := by omega
  have hM_succ : M + 1 = s * 2 ^ t := by omega
  have hM_ge : D * t + t ≤ M := by
    have hmul : s * (t + 2) ≤ s * 2 ^ t := Nat.mul_le_mul_left s h2t
    have hexp : s * (t + 2) = D * t + t + 2 * D + 2 := by dsimp only [s]; ring
    omega
  have hKlt : K * s ^ D < 2 ^ t := by omega
  have hpos : 0 < 2 ^ (D * t) := Nat.pos_of_ne_zero (by positivity)
  refine ⟨M, hM1, ?_⟩
  calc K * (M + 1) ^ D
      = K * (s * 2 ^ t) ^ D := by rw [hM_succ]
    _ = (K * s ^ D) * 2 ^ (D * t) := by rw [mul_pow, ← pow_mul, mul_comm t D, mul_assoc]
    _ < 2 ^ t * 2 ^ (D * t) := Nat.mul_lt_mul_of_pos_right hKlt hpos
    _ = 2 ^ (D * t + t) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM_ge

private theorem eval_poly_le (p : Polynomial ℕ) :
    ∃ A d : ℕ, ∀ x : ℕ, p.eval x ≤ A * (x + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A₁, d₁, h₁⟩ := hp
    obtain ⟨A₂, d₂, h₂⟩ := hq
    refine ⟨A₁ + A₂, max d₁ d₂, fun x => ?_⟩
    rw [Polynomial.eval_add]
    have hx1 : 1 ≤ x + 1 := by omega
    have e1 : p.eval x ≤ A₁ * (x + 1) ^ max d₁ d₂ :=
      (h₁ x).trans (Nat.mul_le_mul_left A₁ (Nat.pow_le_pow_right hx1 (le_max_left d₁ d₂)))
    have e2 : q.eval x ≤ A₂ * (x + 1) ^ max d₁ d₂ :=
      (h₂ x).trans (Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_right hx1 (le_max_right d₁ d₂)))
    rw [Nat.add_mul]
    omega
  | monomial d c =>
    refine ⟨c, d, fun x => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- **Corollary 4.2 (`cor:regular-under-substitutions`, Buss–Yolcu)**:
regular resolution is not closed under substitutions. -/
theorem not_closedUnderSubstitutions_regularResolution :
    ¬ ClosedUnderSubstitutions regularResolutionProofSystem := by
  rintro ⟨p, hp⟩
  obtain ⟨c_f, d_f, hf_len⟩ :=
    computableInPolyTime_bussYolcuFormula.polyBounded_length.exists_le
  obtain ⟨A, d_p, hp_le⟩ := eval_poly_le p
  let S₀ : ℕ := 10 ^ 10 * 5 ^ 6 + 4 * 27 ^ 3 * 5 ^ 3 + 27 * 5 + 1
  let degB := max (12 * d_f) 36
  let C_B := 300 * (c_f * (3 * S₀ + 4) ^ d_f + 6 * (S₀ + 1) ^ 3 + 2) ^ 3
  let K := A * (C_B + 1) ^ d_p + 1
  let D := 3 * degB * d_p
  obtain ⟨M, hM1, hlt⟩ := exists_poly_lt_two_pow K D
  set q := 4 * M ^ 2 + 1
  have hq1 : 1 ≤ q := by omega
  have hq_le : q ≤ 5 * (M + 1) ^ 2 := by
    have : 4 * M ^ 2 + 1 ≤ 5 * (M + 1) ^ 2 := by nlinarith
    exact this
  obtain ⟨steps, href, hsteps_le⟩ := exists_refutation_spoiledGT hq1
  set h := steps.length
  have hdh : derivationHeight steps ≤ h := derivationHeight_le_length steps
  obtain ⟨steps_reg, hreg, hsize_reg, -⟩ :=
    exists_regular_refutation_bussYolcuFormula href hdh
  obtain ⟨π_reg, hproof_reg, hlen_reg⟩ :=
    exists_regularResolutionProof_of_isRegularResRefutation hreg
  obtain ⟨π', hproof', hlen'⟩ := hp (bussYolcuFormula (spoiledGT q) h)
    (bussYolcuSubst (spoiledGT q) h) π_reg hproof_reg
  rw [applySubstCNF_bussYolcuFormula_of_not_isTautology (spoiledGT_not_isTautology q) h] at hproof'
  obtain ⟨steps', hreg', hsteps'_le⟩ :=
    exists_isRegularResRefutation_of_regularResolutionProof hproof'
  have hlb := regular_refutation_spoiledGT_lower_bound hM1 hreg'
  have hM1p : 1 ≤ M + 1 := by omega
  have h0_12 : 1 ≤ (M + 1) ^ 12 := Nat.one_le_pow 12 (M + 1) hM1p
  have h0_d : 1 ≤ (M + 1) ^ degB := Nat.one_le_pow degB (M + 1) hM1p
  have hq_pow : ∀ k : ℕ, q ^ k ≤ 5 ^ k * (M + 1) ^ (2 * k) := fun k => by
    calc q ^ k ≤ (5 * (M + 1) ^ 2) ^ k := Nat.pow_le_pow_left hq_le k
      _ = 5 ^ k * (M + 1) ^ (2 * k) := by rw [mul_pow, ← pow_mul]
  have henc_spoiled : (encCNF (spoiledGT q)).length ≤ 10 ^ 10 * 5 ^ 6 * (M + 1) ^ 12 := by
    calc (encCNF (spoiledGT q)).length ≤ 10 ^ 10 * q ^ 6 := length_encCNF_spoiledGT_le q hq1
      _ ≤ 10 ^ 10 * (5 ^ 6 * (M + 1) ^ (2 * 6)) := Nat.mul_le_mul_left _ (hq_pow 6)
      _ = 10 ^ 10 * 5 ^ 6 * (M + 1) ^ 12 := by ring
  have hh_le : h ≤ (4 * 27 ^ 3 * 5 ^ 3 + 27 * 5 + 1) * (M + 1) ^ 12 := by
    rw [gtNumVerts_eq] at hsteps_le
    have h1 : 4 * (27 * q) ^ 3 ≤ 4 * 27 ^ 3 * 5 ^ 3 * (M + 1) ^ 12 := by
      have h6_12 : (M + 1) ^ 6 ≤ (M + 1) ^ 12 := Nat.pow_le_pow_right hM1p (by omega)
      calc 4 * (27 * q) ^ 3 = 4 * 27 ^ 3 * q ^ 3 := by ring
        _ ≤ 4 * 27 ^ 3 * (5 ^ 3 * (M + 1) ^ 6) := Nat.mul_le_mul_left _ (hq_pow 3)
        _ ≤ 4 * 27 ^ 3 * (5 ^ 3 * (M + 1) ^ 12) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6_12)
        _ = 4 * 27 ^ 3 * 5 ^ 3 * (M + 1) ^ 12 := by ring
    have h2 : 27 * q ≤ 27 * 5 * (M + 1) ^ 12 := by
      have h2_12 : (M + 1) ^ 2 ≤ (M + 1) ^ 12 := Nat.pow_le_pow_right hM1p (by omega)
      calc 27 * q ≤ 27 * (5 * (M + 1) ^ 2) := Nat.mul_le_mul_left 27 hq_le
        _ ≤ 27 * (5 * (M + 1) ^ 12) := Nat.mul_le_mul_left 27 (Nat.mul_le_mul_left 5 h2_12)
        _ = 27 * 5 * (M + 1) ^ 12 := by ring
    have hexp : (4 * 27 ^ 3 * 5 ^ 3 + 27 * 5 + 1) * (M + 1) ^ 12 =
        4 * 27 ^ 3 * 5 ^ 3 * (M + 1) ^ 12 + 27 * 5 * (M + 1) ^ 12 + (M + 1) ^ 12 := by ring
    omega
  have hX_le : (encCNF (spoiledGT q)).length + h ≤ S₀ * (M + 1) ^ 12 := by
    have hexp : S₀ * (M + 1) ^ 12 =
        10 ^ 10 * 5 ^ 6 * (M + 1) ^ 12 + (4 * 27 ^ 3 * 5 ^ 3 + 27 * 5 + 1) * (M + 1) ^ 12 := by
      dsimp only [S₀]; ring
    omega
  have henc_f : (encCNF (bussYolcuFormula (spoiledGT q) h)).length ≤
      c_f * (3 * S₀ + 4) ^ d_f * (M + 1) ^ degB := by
    have h1 := hf_len (spoiledGT q, h)
    have hpair : (encPair encCNF encUnary (spoiledGT q, h)).length + 1 ≤
        (3 * S₀ + 4) * (M + 1) ^ 12 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      have hexp : (3 * S₀ + 4) * (M + 1) ^ 12 = 3 * (S₀ * (M + 1) ^ 12) + 4 * (M + 1) ^ 12 := by
        ring
      omega
    have hpow := Nat.pow_le_pow_left hpair d_f
    rw [mul_pow, ← pow_mul] at hpow
    have hdeg : (M + 1) ^ (12 * d_f) ≤ (M + 1) ^ degB :=
      Nat.pow_le_pow_right hM1p (le_max_left (12 * d_f) 36)
    calc (encCNF (bussYolcuFormula (spoiledGT q) h)).length
        ≤ c_f * ((encPair encCNF encUnary (spoiledGT q, h)).length + 1) ^ d_f := h1
      _ ≤ c_f * ((3 * S₀ + 4) ^ d_f * (M + 1) ^ (12 * d_f)) := Nat.mul_le_mul_left c_f hpow
      _ ≤ c_f * ((3 * S₀ + 4) ^ d_f * (M + 1) ^ degB) :=
        Nat.mul_le_mul_left c_f (Nat.mul_le_mul_left _ hdeg)
      _ = c_f * (3 * S₀ + 4) ^ d_f * (M + 1) ^ degB := by ring
  have hnv : (spoiledGT q).numVars ≤ (encCNF (spoiledGT q)).length := by
    rw [← CNF.length_distinctVars]
    have h1 : (spoiledGT q).distinctVars.length ≤ (spoiledGT q).vars.length := by
      rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars (spoiledGT q))]
      calc (spoiledGT q).distinctVars.toFinset.card = (spoiledGT q).vars.toFinset.card := by
            congr 1; ext v; simp [CNF.mem_distinctVars]
        _ ≤ (spoiledGT q).vars.length := List.toFinset_card_le _
    exact h1.trans (SAT.length_vars_le (spoiledGT q))
  have hreg_cnt : steps_reg.length ≤ (6 * (S₀ + 1) ^ 3 + 1) * (M + 1) ^ degB := by
    have hS1 : S₀ * (M + 1) ^ 12 ≤ (S₀ + 1) * (M + 1) ^ 12 :=
      Nat.mul_le_mul_right _ (Nat.le_succ S₀)
    have h1 : h ≤ (S₀ + 1) * (M + 1) ^ 12 := (by omega : h ≤ S₀ * (M + 1) ^ 12).trans hS1
    have h2 : (spoiledGT q).numVars ≤ (S₀ + 1) * (M + 1) ^ 12 :=
      (hnv.trans (by omega : (encCNF (spoiledGT q)).length ≤ S₀ * (M + 1) ^ 12)).trans hS1
    have hprod : 6 * h * (spoiledGT q).numVars * steps.length ≤
        6 * (S₀ + 1) ^ 3 * (M + 1) ^ 36 := by
      calc 6 * h * (spoiledGT q).numVars * steps.length
          = 6 * (h * ((spoiledGT q).numVars * h)) := by ring
        _ ≤ 6 * (((S₀ + 1) * (M + 1) ^ 12) *
            (((S₀ + 1) * (M + 1) ^ 12) * ((S₀ + 1) * (M + 1) ^ 12))) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h1))
        _ = 6 * (S₀ + 1) ^ 3 * (M + 1) ^ 36 := by ring
    have h36 : (M + 1) ^ 36 ≤ (M + 1) ^ degB :=
      Nat.pow_le_pow_right hM1p (le_max_right (12 * d_f) 36)
    have h3 : 6 * h * (spoiledGT q).numVars * steps.length ≤
        6 * (S₀ + 1) ^ 3 * (M + 1) ^ degB :=
      hprod.trans (Nat.mul_le_mul_left _ h36)
    have hmax : max 1 (6 * h * (spoiledGT q).numVars * steps.length) ≤
        (6 * (S₀ + 1) ^ 3 + 1) * (M + 1) ^ degB := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact hsize_reg.trans hmax
  have hpi_reg_le : π_reg.length ≤ C_B * (M + 1) ^ (3 * degB) := by
    have hsum : (encCNF (bussYolcuFormula (spoiledGT q) h)).length + steps_reg.length + 1 ≤
        (c_f * (3 * S₀ + 4) ^ d_f + 6 * (S₀ + 1) ^ 3 + 2) * (M + 1) ^ degB := by
      have hexp : (c_f * (3 * S₀ + 4) ^ d_f + 6 * (S₀ + 1) ^ 3 + 2) * (M + 1) ^ degB =
          c_f * (3 * S₀ + 4) ^ d_f * (M + 1) ^ degB +
          (6 * (S₀ + 1) ^ 3 + 1) * (M + 1) ^ degB + (M + 1) ^ degB := by ring
      omega
    have hcb := Nat.pow_le_pow_left hsum 3
    rw [mul_pow, ← pow_mul, mul_comm degB 3] at hcb
    exact hlen_reg.trans (by
      simpa only [C_B, mul_assoc] using Nat.mul_le_mul_left 300 hcb)
  have hpi'_le : π'.length ≤ A * (C_B + 1) ^ d_p * (M + 1) ^ D := by
    have h1 := hlen'.trans (hp_le π_reg.length)
    have h0_3d : 1 ≤ (M + 1) ^ (3 * degB) := Nat.one_le_pow (3 * degB) (M + 1) hM1p
    have hbase : π_reg.length + 1 ≤ (C_B + 1) * (M + 1) ^ (3 * degB) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.pow_le_pow_left hbase d_p
    rw [mul_pow, ← pow_mul] at hpow
    calc π'.length ≤ A * (π_reg.length + 1) ^ d_p := h1
      _ ≤ A * ((C_B + 1) ^ d_p * (M + 1) ^ (3 * degB * d_p)) := Nat.mul_le_mul_left A hpow
      _ = A * (C_B + 1) ^ d_p * (M + 1) ^ D := by dsimp only [D]; ring
  have h0_D : 1 ≤ (M + 1) ^ D := Nat.one_le_pow D (M + 1) hM1p
  have hfinal : steps'.length ≤ K * (M + 1) ^ D := by
    dsimp only [K]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

end Papers.arxiv_2402_15871
