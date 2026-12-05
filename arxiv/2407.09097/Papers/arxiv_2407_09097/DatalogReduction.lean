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


public import Papers.arxiv_2407_09097.RankLogicDef
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Datalog$^\cup$-Reductions and Pullback of Rank Logic Definability

This module formalizes positive Datalog programs (`DatalogProg`), multi-sorted disjoint-union
Datalog interpretations (`DatalogUnionInterp`), Datalog$^\cup$-reducibility
(`DatalogUnionReduces`), and pullback of characteristic-`P` rank logic definability along
Datalog$^\cup$-reductions (`FPRDefinable.of_datalogUnionReduces`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### Positive Datalog Programs and Datalog$^\cup$-Interpretations -/

/-- An atomic formula in the body of a positive Datalog rule over relational signature `L`:
an extensional relation `edb`, an intensional relation `idb`, or a variable equality `eq`. -/
inductive DatalogAtom (L : Language.{0, 0}) (numIDB : ℕ) (idbArity : Fin numIDB → ℕ)
    (numVars : ℕ) : Type
  | edb {r : ℕ} (R : L.Relations r) (args : Fin r → Fin numVars) :
      DatalogAtom L numIDB idbArity numVars
  | idb (p : Fin numIDB) (args : Fin (idbArity p) → Fin numVars) :
      DatalogAtom L numIDB idbArity numVars
  | eq (u v : Fin numVars) :
      DatalogAtom L numIDB idbArity numVars

/-- A single positive Datalog rule `headPred(headArgs) :- body`. -/
structure DatalogRule (L : Language.{0, 0}) (numIDB : ℕ) (idbArity : Fin numIDB → ℕ) : Type where
  /-- Intensional predicate in the rule head. -/
  headPred : Fin numIDB
  /-- Number of variables occurring in the rule. -/
  numVars : ℕ
  /-- Variable indices appearing in the rule head. -/
  headArgs : Fin (idbArity headPred) → Fin numVars
  /-- Conjunction of positive body atoms. -/
  body : List (DatalogAtom L numIDB idbArity numVars)

/-- A positive Datalog program over relational signature `L`. -/
structure DatalogProg (L : Language.{0, 0}) : Type where
  /-- Number of intensional (IDB) predicate symbols. -/
  numIDB : ℕ
  /-- Arity of each IDB predicate. -/
  idbArity : Fin numIDB → ℕ
  /-- Finite list of Datalog rules. -/
  rules : List (DatalogRule L numIDB idbArity)

/-- Satisfaction of a `DatalogAtom` under `L`-structure `M`, IDB assignment `I`, and valuation
`val`. -/
@[expose] def DatalogAtom.holds {L : Language.{0, 0}} {numIDB : ℕ} {idbArity : Fin numIDB → ℕ}
    {numVars : ℕ} {M : Type*} [L.Structure M]
    (I : ∀ p : Fin numIDB, Set (Fin (idbArity p) → M))
    (val : Fin numVars → M) : DatalogAtom L numIDB idbArity numVars → Prop
  | .edb R args => RelMap R (fun i ↦ val (args i))
  | .idb p args => (fun i ↦ val (args i)) ∈ I p
  | .eq u v => val u = val v

/-- Stage-`n` bottom-up evaluation of a Datalog program `P` on `L`-structure `M`. -/
@[expose] def DatalogProg.evalStep {L : Language.{0, 0}} (P : DatalogProg L) (M : Type*)
    [L.Structure M] : ℕ → ∀ p : Fin P.numIDB, Set (Fin (P.idbArity p) → M)
  | 0 => fun _ ↦ ∅
  | n + 1 => fun p ↦
      P.evalStep M n p ∪
        {t | ∃ r ∈ P.rules, ∃ h : r.headPred = p, ∃ val : Fin r.numVars → M,
          (∀ i, val (r.headArgs i) = t (Fin.cast (congrArg P.idbArity h) i)) ∧
          ∀ a ∈ r.body, a.holds (P.evalStep M n) val}

/-- Least fixed-point semantics of a Datalog program `P` on `L`-structure `M`. -/
@[expose] def DatalogProg.eval {L : Language.{0, 0}} (P : DatalogProg L) (M : Type*)
    [L.Structure M] (p : Fin P.numIDB) : Set (Fin (P.idbArity p) → M) :=
  {t | ∃ n : ℕ, t ∈ P.evalStep M n p}

private theorem DatalogAtom.holds_mono {L : Language.{0, 0}} {numIDB : ℕ}
    {idbArity : Fin numIDB → ℕ} {numVars : ℕ} {M : Type*} [L.Structure M]
    {I₁ I₂ : ∀ p : Fin numIDB, Set (Fin (idbArity p) → M)}
    (hI : ∀ p, I₁ p ⊆ I₂ p) {val : Fin numVars → M}
    {a : DatalogAtom L numIDB idbArity numVars} (ha : a.holds I₁ val) :
    a.holds I₂ val := by
  cases a with
  | edb R args => exact ha
  | idb p args => exact hI p ha
  | eq u v => exact ha

private theorem DatalogProg.evalStep_mono {L : Language.{0, 0}} (P : DatalogProg L)
    (M : Type*) [L.Structure M] {m n : ℕ} (hmn : m ≤ n) (p : Fin P.numIDB) :
    P.evalStep M m p ⊆ P.evalStep M n p := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- A single positive clause defining a target `r`-ary relation across chosen sorts in a
multi-sorted Datalog$^\cup$-interpretation. -/
structure DatalogRelClause (numIDB : ℕ) (idbArity : Fin numIDB → ℕ)
    (numSorts : ℕ) (sortDom : Fin numSorts → Fin numIDB) (r : ℕ) : Type where
  /-- Sort of each of the `r` tuple arguments. -/
  sorts : Fin r → Fin numSorts
  /-- IDB predicate witnessing the relation. -/
  pred : Fin numIDB
  /-- Projection selecting, for each slot of `pred`, a coordinate of one of the `r` arguments. -/
  proj : Fin (idbArity pred) → Σ j : Fin r, Fin (idbArity (sortDom (sorts j)))

/-- A multi-sorted Datalog$^\cup$-interpretation (Dalmau–Opršal) from relational signature `L` to
relational signature `L'`: a disjoint union of `numSorts` Datalog-defined tuple sorts with
Datalog-defined relations. -/
structure DatalogUnionInterp (L L' : Language.{0, 0}) : Type where
  /-- Underlying positive Datalog program over `L`. -/
  prog : DatalogProg L
  /-- Number of disjoint sorts in the target universe. -/
  numSorts : ℕ
  /-- Domain IDB predicate for each sort. -/
  sortDom : Fin numSorts → Fin prog.numIDB
  /-- Finite list of Datalog-defined relation clauses for each relation symbol of `L'`. -/
  relClauses : ∀ {r : ℕ}, L'.Relations r →
    List (DatalogRelClause prog.numIDB prog.idbArity numSorts sortDom r)

/-- Carrier of the interpreted `L'`-structure `I.Model M`: disjoint union over sorts of the
Datalog-defined domain tuples. -/
abbrev DatalogUnionInterp.Model {L L' : Language.{0, 0}} (I : DatalogUnionInterp L L')
    (M : Type) [L.Structure M] : Type :=
  Σ s : Fin I.numSorts, {t : Fin (I.prog.idbArity (I.sortDom s)) → M //
    t ∈ I.prog.eval M (I.sortDom s)}

instance instFiniteDatalogUnionModel {L L' : Language.{0, 0}} (I : DatalogUnionInterp L L')
    (M : Type) [L.Structure M] [Finite M] : Finite (I.Model M) := by
  have : ∀ s : Fin I.numSorts,
      Finite {t : Fin (I.prog.idbArity (I.sortDom s)) → M // t ∈ I.prog.eval M (I.sortDom s)} :=
    fun _ ↦ Subtype.finite
  exact inferInstance

instance instStructureDatalogUnionModel {L L' : Language.{0, 0}} [L'.IsRelational]
    (I : DatalogUnionInterp L L') (M : Type) [L.Structure M] :
    L'.Structure (I.Model M) where
  funMap fn := isEmptyElim fn
  RelMap {r} R xs :=
    ∃ c ∈ I.relClauses R, ∃ hs : ∀ j : Fin r, (xs j).1 = c.sorts j,
      (fun i ↦ (xs (c.proj i).1).2.1
        (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s)) (hs (c.proj i).1).symm)
          (c.proj i).2)) ∈ I.prog.eval M c.pred

/-- **Datalog$^\cup$-reducibility**: a class `K₁` of finite `L₁`-structures is
Datalog$^\cup$-reducible to a class `K₂` of finite `L₂`-structures if there is a
`DatalogUnionInterp` mapping finite `L₁`-structures into `K₂` iff they belong to `K₁`. -/
def DatalogUnionReduces {L₁ L₂ : Language.{0, 0}} [L₂.IsRelational]
    (K₁ : Set (Bundled.{0} L₁.Structure)) (K₂ : Set (Bundled.{0} L₂.Structure)) : Prop :=
  ∃ I : DatalogUnionInterp L₁ L₂,
    ∀ (M : Bundled.{0} L₁.Structure) [Finite M],
      M ∈ K₁ ↔ Bundled.of (c := L₂.Structure) (I.Model M) ∈ K₂

/-- Unfolding lemma for `DatalogUnionReduces`. -/
theorem datalogUnionReduces_iff {L₁ L₂ : Language.{0, 0}} [L₂.IsRelational]
    {K₁ : Set (Bundled.{0} L₁.Structure)} {K₂ : Set (Bundled.{0} L₂.Structure)} :
    DatalogUnionReduces K₁ K₂ ↔
      ∃ I : DatalogUnionInterp L₁ L₂,
        ∀ (M : Bundled.{0} L₁.Structure) [Finite M],
          M ∈ K₁ ↔ Bundled.of (c := L₂.Structure) (I.Model M) ∈ K₂ := by
  rfl

/-! ### Pullback of `FPR_P`-Definability along Datalog$^\cup$-Reductions -/

/-- Finite list of EDB relation symbols occurring in a list of Datalog atoms. -/
private def atomsUsedRels {L : Language.{0, 0}} {numIDB : ℕ}
    {idbArity : Fin numIDB → ℕ} {numVars : ℕ} :
    List (DatalogAtom L numIDB idbArity numVars) → List (Σ r, L.Relations r)
  | [] => []
  | .edb R _ :: rest => ⟨_, R⟩ :: atomsUsedRels rest
  | _ :: rest => atomsUsedRels rest

private theorem mem_atomsUsedRels_of_edb {L : Language.{0, 0}} {numIDB : ℕ}
    {idbArity : Fin numIDB → ℕ} {numVars : ℕ}
    {l : List (DatalogAtom L numIDB idbArity numVars)}
    {r : ℕ} {R : L.Relations r} {args : Fin r → Fin numVars}
    (h : DatalogAtom.edb R args ∈ l) : (⟨r, R⟩ : Σ k, L.Relations k) ∈ atomsUsedRels l := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact List.mem_cons_self
    · cases a with
      | edb R' args' => exact List.mem_cons_of_mem _ (ih hrest)
      | idb _ _ => exact ih hrest
      | eq _ _ => exact ih hrest

/-- Finite list of all EDB relation symbols referenced by a Datalog program `P`. -/
private def DatalogProg.usedRels {L : Language.{0, 0}} (P : DatalogProg L) :
    List (Σ r, L.Relations r) :=
  P.rules.flatMap fun r ↦ atomsUsedRels r.body

private theorem mem_usedRels_of_rule {L : Language.{0, 0}} (P : DatalogProg L)
    {rule : DatalogRule L P.numIDB P.idbArity} (hrule : rule ∈ P.rules)
    {r : ℕ} {R : L.Relations r} {args : Fin r → Fin rule.numVars}
    (ha : DatalogAtom.edb R args ∈ rule.body) :
    (⟨r, R⟩ : Σ k, L.Relations k) ∈ P.usedRels :=
  List.mem_flatMap.mpr ⟨rule, hrule, mem_atomsUsedRels_of_edb ha⟩

/-- Any bijection `e : M ≃ N` preserving all EDB relations used by `I.prog` induces an
`L'`-isomorphism `I.Model M ≃[L'] I.Model N`. -/
private noncomputable def datalogModelEquivOfUsedRels {L L' : Language.{0, 0}} [L'.IsRelational]
    (I : DatalogUnionInterp L L') {M N : Type} [L.Structure M] [L.Structure N]
    (e : M ≃ N)
    (he : ∀ {r : ℕ} (R : L.Relations r), (⟨r, R⟩ : Σ k, L.Relations k) ∈ I.prog.usedRels →
      ∀ t : Fin r → M, RelMap R (e ∘ t) ↔ RelMap R t) :
    I.Model M ≃[L'] I.Model N := by
  have hstep : ∀ n (p : Fin I.prog.numIDB) (t : Fin (I.prog.idbArity p) → M),
      (e ∘ t) ∈ I.prog.evalStep N n p ↔ t ∈ I.prog.evalStep M n p := by
    intro n
    induction n with
    | zero => intro p t; simp [DatalogProg.evalStep]
    | succ n ih =>
      intro p t
      simp only [DatalogProg.evalStep, Set.mem_union, Set.mem_ofPred_eq]
      refine or_congr (ih p t) ?_
      constructor
      · rintro ⟨rule, hrule, rfl, valN, hhead, hbody⟩
        refine ⟨rule, hrule, rfl, e.symm ∘ valN, fun i ↦ ?_, fun a ha ↦ ?_⟩
        · have hi := hhead i
          simp only [Function.comp_apply] at hi ⊢
          rw [hi, e.symm_apply_apply]
        · have hab := hbody a ha
          cases a with
          | edb R args =>
            have hused := mem_usedRels_of_rule I.prog hrule ha
            have hrel := he R hused (fun i ↦ e.symm (valN (args i)))
            have hcomp : e ∘ (fun i ↦ e.symm (valN (args i))) = fun i ↦ valN (args i) :=
              funext fun i ↦ e.apply_symm_apply _
            rw [hcomp] at hrel
            exact hrel.mp hab
          | idb q args =>
            have hcomp : e ∘ (fun i ↦ e.symm (valN (args i))) = fun i ↦ valN (args i) :=
              funext fun i ↦ e.apply_symm_apply _
            exact (ih q (fun i ↦ e.symm (valN (args i)))).mp (hcomp.symm ▸ hab)
          | eq u v => exact congrArg e.symm hab
      · rintro ⟨rule, hrule, rfl, valM, hhead, hbody⟩
        refine ⟨rule, hrule, rfl, e ∘ valM, fun i ↦ congrArg e (hhead i), fun a ha ↦ ?_⟩
        have hab := hbody a ha
        cases a with
        | edb R args =>
          exact (he R (mem_usedRels_of_rule I.prog hrule ha) (fun i ↦ valM (args i))).mpr hab
        | idb q args =>
          exact (ih q (fun i ↦ valM (args i))).mpr hab
        | eq u v => exact congrArg e hab
  have heval : ∀ (p : Fin I.prog.numIDB) (t : Fin (I.prog.idbArity p) → M),
      (e ∘ t) ∈ I.prog.eval N p ↔ t ∈ I.prog.eval M p :=
    fun p t ↦ exists_congr fun n ↦ hstep n p t
  exact
    { toFun := fun ⟨s, t, ht⟩ ↦ ⟨s, e ∘ t, (heval (I.sortDom s) t).mpr ht⟩
      invFun := fun ⟨s, t, ht⟩ ↦ ⟨s, e.symm ∘ t, by
        have hcomp : e ∘ (e.symm ∘ t) = t := funext fun i ↦ e.apply_symm_apply _
        exact (heval (I.sortDom s) (e.symm ∘ t)).mp (hcomp.symm ▸ ht)⟩
      left_inv := fun ⟨s, t, ht⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦
        e.symm_apply_apply _)))
      right_inv := fun ⟨s, t, ht⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦
        e.apply_symm_apply _)))
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun {r} R xs ↦ by
        refine exists_congr fun c ↦ and_congr Iff.rfl (exists_congr fun hs ↦ ?_)
        exact heval c.pred _ }

/-- Helper boolean combinators for `FPRFormula` (local to this module). -/
private def dlFprAndList {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type} :
    List (FPRFormula L P Γ α) → FPRFormula L P Γ α
  | [] => .ofFO ⊤
  | φ :: fs => .conj φ (dlFprAndList fs)

private theorem realize_dlFprAndList {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} {α : Type} (fs : List (FPRFormula L P Γ α)) (ρ : Operator.RelEnv Γ M)
    (v : α → M) :
    (dlFprAndList fs).Realize (fprInterp P M) ρ v ↔
      ∀ φ ∈ fs, φ.Realize (fprInterp P M) ρ v := by
  induction fs with
  | nil => simp [dlFprAndList, Operator.Formula.realize_ofFO]
  | cons φ fs ih =>
    simp only [dlFprAndList, Operator.Formula.realize_conj, ih, List.mem_cons, forall_eq_or_imp]

private def dlFprOrList {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type} :
    List (FPRFormula L P Γ α) → FPRFormula L P Γ α
  | [] => .ofFO ⊥
  | φ :: fs => .disj φ (dlFprOrList fs)

private theorem realize_dlFprOrList {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} {α : Type} (fs : List (FPRFormula L P Γ α)) (ρ : Operator.RelEnv Γ M)
    (v : α → M) :
    (dlFprOrList fs).Realize (fprInterp P M) ρ v ↔
      ∃ φ ∈ fs, φ.Realize (fprInterp P M) ρ v := by
  induction fs with
  | nil => simp [dlFprOrList, Operator.Formula.realize_ofFO]
  | cons φ fs ih =>
    simp only [dlFprOrList, Operator.Formula.realize_disj, ih, List.mem_cons, exists_eq_or_imp]

private def dlFprExTuple {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} :
    (d : ℕ) → {α : Type} → FPRFormula L P Γ (α ⊕ Fin d) → FPRFormula L P Γ α
  | 0, _, φ => φ.relabel (Sum.elim id Fin.elim0)
  | d + 1, _, φ =>
      .ex (dlFprExTuple d (φ.relabel fun
        | .inl a => .inl (some a)
        | .inr j => Fin.cases (.inl none) (fun k ↦ .inr k) j))

private theorem realize_dlFprExTuple {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} (d : ℕ) :
    ∀ {α : Type} (φ : FPRFormula L P Γ (α ⊕ Fin d)) (ρ : Operator.RelEnv Γ M) (v : α → M),
      (dlFprExTuple d φ).Realize (fprInterp P M) ρ v ↔
        ∃ t : Fin d → M, φ.Realize (fprInterp P M) ρ (Sum.elim v t) := by
  induction d with
  | zero =>
    intro α φ ρ v
    simp only [dlFprExTuple, Operator.Formula.realize_relabel]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have heq : Sum.elim v Fin.elim0 = v ∘ Sum.elim id Fin.elim0 :=
        funext fun u ↦ by
          rcases u with a | j
          · rfl
          · exact j.elim0
      rwa [heq]
    · rintro ⟨t, ht⟩
      have heq : v ∘ Sum.elim id Fin.elim0 = Sum.elim v t :=
        funext fun u ↦ by
          rcases u with a | j
          · rfl
          · exact j.elim0
      rwa [heq]
  | succ d ih =>
    intro α φ ρ v
    simp only [dlFprExTuple, Operator.Formula.realize_ex, ih, Operator.Formula.realize_relabel]
    constructor
    · rintro ⟨x, t, ht⟩
      refine ⟨Fin.cons x t, ?_⟩
      have heq : Sum.elim v (Fin.cons x t) =
          (Sum.elim (fun o ↦ Option.elim o x v) t) ∘ (fun
            | .inl a => .inl (some a)
            | .inr j => Fin.cases (.inl none) (fun k ↦ .inr k) j) := by
        funext u; rcases u with a | j
        · rfl
        · refine Fin.cases ?_ ?_ j <;> simp
      rwa [heq]
    · rintro ⟨t, ht⟩
      refine ⟨t 0, Fin.tail t, ?_⟩
      have heq : (Sum.elim (fun o ↦ Option.elim o (t 0) v) (Fin.tail t)) ∘ (fun
            | .inl a => .inl (some a)
            | .inr j => Fin.cases (.inl none) (fun k ↦ .inr k) j) =
          Sum.elim v t := by
        funext u; rcases u with a | j
        · rfl
        · refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
      rwa [heq]

/-- Maximum arity among all IDB predicates of a Datalog program `P`. -/
private def DatalogProg.maxIDBArity {L : Language.{0, 0}} (P : DatalogProg L) : ℕ :=
  (Finset.univ : Finset (Fin P.numIDB)).sup P.idbArity

private theorem le_maxIDBArity {L : Language.{0, 0}} (P : DatalogProg L) (p : Fin P.numIDB) :
    P.idbArity p ≤ P.maxIDBArity :=
  Finset.le_sup (f := P.idbArity) (Finset.mem_univ p)

/-- Unary one-hot tag encoding of `q : Fin N` together with a padded tuple of length `A_max` using
two distinct parameters `par : Fin 2 → M`. -/
private def encodeTaggedTuple {M : Type*} (par : Fin 2 → M) {N A_max : ℕ}
    (q : Fin N) {k : ℕ} (_hk : k ≤ A_max) (t : Fin k → M) : Fin (N + A_max) → M :=
  fun idx ↦
    Fin.addCases
      (fun j ↦ if j = q then par 0 else par 1)
      (fun j ↦ if hj : j.1 < k then t ⟨j.1, hj⟩ else par 0)
      idx

private theorem encodeTaggedTuple_inj {M : Type*} {par : Fin 2 → M} (hne : par 0 ≠ par 1)
    {N A_max : ℕ} {q₁ q₂ : Fin N} {k₁ k₂ : ℕ} {hk₁ : k₁ ≤ A_max} {hk₂ : k₂ ≤ A_max}
    {t₁ : Fin k₁ → M} {t₂ : Fin k₂ → M}
    (h : encodeTaggedTuple par q₁ hk₁ t₁ = encodeTaggedTuple par q₂ hk₂ t₂) :
    q₁ = q₂ ∧ ∀ (i : ℕ) (h1 : i < k₁) (h2 : i < k₂), t₁ ⟨i, h1⟩ = t₂ ⟨i, h2⟩ := by
  have hq : q₁ = q₂ := by
    have h0 := congrFun h (Fin.castAdd A_max q₁)
    simp only [encodeTaggedTuple, Fin.addCases_left, ↓reduceIte] at h0
    by_contra hneq
    simp only [hneq, ↓reduceIte] at h0
    exact hne h0
  refine ⟨hq, fun i h1 h2 ↦ ?_⟩
  have hi : i < A_max := lt_of_lt_of_le h1 hk₁
  have hv := congrFun h (Fin.natAdd N ⟨i, hi⟩)
  simp only [encodeTaggedTuple, Fin.addCases_right, h1, h2, ↓reduceDIte] at hv
  exact hv

/-- Compile a positive Datalog program `P` into a single `FPROp.ifp` formula parameterized by
`Fin 2` (two distinct constants `a ≠ b`) over tuple dimension `P.numIDB + P.maxIDBArity`. -/
private def datalogProgFPR {L : Language.{0, 0}} (P : DatalogProg L) (Pprimes : Set ℕ) :
    FPRFormula L Pprimes [] (Fin 2 ⊕ Fin (P.numIDB + P.maxIDBArity)) :=
  let D := P.numIDB + P.maxIDBArity
  let compileAtom (r : DatalogRule L P.numIDB P.idbArity) :
      DatalogAtom L P.numIDB P.idbArity r.numVars →
        FPRFormula L Pprimes [D] (((Fin 2 ⊕ Fin D) ⊕ Fin D) ⊕ Fin r.numVars)
    | .edb R args =>
        .ofFO (Relations.formula (L := L) R fun i ↦ Term.var (.inr (args i)))
    | .eq u v =>
        .ofFO (Term.equal (Term.var (.inr u)) (Term.var (.inr v)))
    | .idb q args =>
        .rel .here fun idx ↦
          Fin.addCases
            (fun j ↦ Term.var (.inl (.inl (.inl (if j = q then 0 else 1)))))
            (fun j ↦ if hj : j.1 < P.idbArity q then
                Term.var (.inr (args ⟨j.1, hj⟩))
              else Term.var (.inl (.inl (.inl 0))))
            idx
  let compileRule (r : DatalogRule L P.numIDB P.idbArity) :
      FPRFormula L Pprimes [D] ((Fin 2 ⊕ Fin D) ⊕ Fin D) :=
    let tagMatch : List (FPRFormula L Pprimes [D] ((Fin 2 ⊕ Fin D) ⊕ Fin D)) :=
      (List.finRange P.numIDB).map fun j ↦
        .ofFO (Term.equal (Term.var (.inr (Fin.castAdd P.maxIDBArity j)))
          (Term.var (.inl (.inl (if j = r.headPred then 0 else 1)))))
    let headMatch : List (FPRFormula L Pprimes [D] (((Fin 2 ⊕ Fin D) ⊕ Fin D) ⊕ Fin r.numVars)) :=
      (List.finRange P.maxIDBArity).map fun j ↦
        if hj : j.1 < P.idbArity r.headPred then
          .ofFO (Term.equal (Term.var (.inl (.inr (Fin.natAdd P.numIDB j))))
            (Term.var (.inr (r.headArgs ⟨j.1, hj⟩))))
        else
          .ofFO (Term.equal (Term.var (.inl (.inr (Fin.natAdd P.numIDB j))))
            (Term.var (.inl (.inl (.inl 0)))))
    let bodyList := r.body.map (compileAtom r)
    .conj (dlFprAndList tagMatch)
      (dlFprExTuple r.numVars (.conj (dlFprAndList headMatch) (dlFprAndList bodyList)))
  .op (.ifp D) (fun _ ↦ dlFprOrList (P.rules.map compileRule)) (fun j ↦ Term.var (.inr j))

private theorem realize_datalogProgFPR {L : Language.{0, 0}} (P : DatalogProg L) (Pprimes : Set ℕ)
    {M : Type*} [L.Structure M] [Finite M] {par : Fin 2 → M} (hne : par 0 ≠ par 1)
    (xs : Fin (P.numIDB + P.maxIDBArity) → M) :
    (datalogProgFPR P Pprimes).Realize (fprInterp Pprimes M) Operator.RelEnv.empty
        (Sum.elim par xs) ↔
      ∃ (q : Fin P.numIDB) (t : Fin (P.idbArity q) → M),
        xs = encodeTaggedTuple par q (le_maxIDBArity P q) t ∧ t ∈ P.eval M q := by
  let D := P.numIDB + P.maxIDBArity
  simp only [datalogProgFPR, Operator.Formula.Realize, fprInterp_ifp]
  have hargs : (fun i : Fin D ↦ (Term.var (L := L) (Sum.inr i)).realize (Sum.elim par xs)) = xs :=
    rfl
  rw [hargs]
  let encSet : (∀ q : Fin P.numIDB, Set (Fin (P.idbArity q) → M)) → Set (Fin D → M) :=
    fun I ↦ {ys | ∃ (q : Fin P.numIDB) (t : Fin (P.idbArity q) → M),
      ys = encodeTaggedTuple par q (le_maxIDBArity P q) t ∧ t ∈ I q}
  let step : Set (Fin D → M) → Set (Fin D → M) := fun R ↦
    {ys | (dlFprOrList (P.rules.map fun r ↦
      .conj (dlFprAndList ((List.finRange P.numIDB).map fun j ↦
          .ofFO (Term.equal (Term.var (.inr (Fin.castAdd P.maxIDBArity j)))
            (Term.var (.inl (.inl (if j = r.headPred then 0 else 1)))))))
        (dlFprExTuple r.numVars (.conj
          (dlFprAndList ((List.finRange P.maxIDBArity).map fun j ↦
            if hj : j.1 < P.idbArity r.headPred then
              .ofFO (Term.equal (Term.var (.inl (.inr (Fin.natAdd P.numIDB j))))
                (Term.var (.inr (r.headArgs ⟨j.1, hj⟩))))
            else
              .ofFO (Term.equal (Term.var (.inl (.inr (Fin.natAdd P.numIDB j))))
                (Term.var (.inl (.inl (.inl 0)))))))
          (dlFprAndList (r.body.map fun
            | .edb R' args =>
                .ofFO (Relations.formula (L := L) R' fun i ↦ Term.var (.inr (args i)))
            | .eq u v => .ofFO (Term.equal (Term.var (.inr u)) (Term.var (.inr v)))
            | .idb q args => .rel .here fun idx ↦
                Fin.addCases
                  (fun j ↦ Term.var (.inl (.inl (.inl (if j = q then 0 else 1)))))
                  (fun j ↦ if hj : j.1 < P.idbArity q then
                      Term.var (.inr (args ⟨j.1, hj⟩))
                    else Term.var (.inl (.inl (.inl 0))))
                  idx)))))).Realize (fprInterp Pprimes M)
      (Operator.RelEnv.append (Operator.RelEnv.cons R Operator.RelEnv.empty) Operator.RelEnv.empty)
      (Sum.elim (Sum.elim par xs) ys)}
  have hiter : ∀ n : ℕ, (fun R ↦ R ∪ step R)^[n] ∅ = encSet (P.evalStep M n) := by
    intro n
    induction n with
    | zero => ext ys; simp [encSet, DatalogProg.evalStep]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext ys
      simp only [Set.mem_union, encSet, Set.mem_ofPred_eq, step, realize_dlFprOrList,
        List.mem_map, exists_exists_and_eq_and, Operator.Formula.realize_conj,
        realize_dlFprAndList, realize_dlFprExTuple, DatalogProg.evalStep]
      have hatom : ∀ (r : DatalogRule L P.numIDB P.idbArity) (val : Fin r.numVars → M)
          (a : DatalogAtom L P.numIDB P.idbArity r.numVars),
          ((match a with
            | .edb R' args =>
                Operator.Formula.ofFO (Relations.formula (L := L) R' fun i ↦
                  Term.var (.inr (args i)))
            | .eq u v => .ofFO (Term.equal (Term.var (.inr u)) (Term.var (.inr v)))
            | .idb q args => .rel .here fun idx ↦
                Fin.addCases
                  (fun j ↦ Term.var (.inl (.inl (.inl (if j = q then 0 else 1)))))
                  (fun j ↦ if hj : j.1 < P.idbArity q then
                      Term.var (.inr (args ⟨j.1, hj⟩))
                    else Term.var (.inl (.inl (.inl 0))))
                  idx) :
              FPRFormula L Pprimes [D] (((Fin 2 ⊕ Fin D) ⊕ Fin D) ⊕ Fin r.numVars)).Realize
            (fprInterp Pprimes M)
            (Operator.RelEnv.append
              (Operator.RelEnv.cons (encSet (P.evalStep M n)) Operator.RelEnv.empty)
              Operator.RelEnv.empty) (Sum.elim (Sum.elim (Sum.elim par xs) ys) val) ↔
            a.holds (P.evalStep M n) val := by
        intro r val a
        cases a with
        | edb R' args =>
          simp only [Operator.Formula.realize_ofFO, Relations.formula, Relations.boundedFormula,
            Formula.Realize, BoundedFormula.Realize, Term.realize_relabel, Term.realize_var,
            Function.comp_apply, Sum.elim_inl, Sum.elim_inr, DatalogAtom.holds]
        | eq u v =>
          simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
            Sum.elim_inr, DatalogAtom.holds]
        | idb q args =>
          simp only [Operator.Formula.realize_rel, DatalogAtom.holds]
          change (fun idx : Fin D ↦ _) ∈ encSet (P.evalStep M n) ↔ _
          have hvec : (fun idx : Fin D ↦
              (Fin.addCases (m := P.numIDB) (n := P.maxIDBArity)
                (motive := fun _ ↦ L.Term (((Fin 2 ⊕ Fin D) ⊕ Fin D) ⊕ Fin r.numVars))
                (fun j ↦ Term.var (L := L) (.inl (.inl (.inl (if j = q then 0 else 1)))))
                (fun j ↦ if hj : j.1 < P.idbArity q then
                    Term.var (L := L) (.inr (args ⟨j.1, hj⟩))
                  else Term.var (L := L) (.inl (.inl (.inl 0))))
                idx).realize (Sum.elim (Sum.elim (Sum.elim par xs) ys) val)) =
              encodeTaggedTuple par q (le_maxIDBArity P q) (fun i ↦ val (args i)) := by
            funext idx
            refine Fin.addCases (m := P.numIDB) (n := P.maxIDBArity)
              (fun j ↦ ?_) (fun j ↦ ?_) idx
            · simp only [encodeTaggedTuple, Fin.addCases_left]
              split_ifs <;> rfl
            · simp only [encodeTaggedTuple, Fin.addCases_right]
              split_ifs <;> rfl
          rw [hvec]
          constructor
          · rintro ⟨q', t', heq, ht'⟩
            obtain ⟨rfl, hts⟩ := encodeTaggedTuple_inj hne heq
            have hteq : (fun i ↦ val (args i)) = t' := funext fun i ↦ hts i.1 i.2 i.2
            rwa [hteq]
          · intro hmem; exact ⟨q, fun i ↦ val (args i), rfl, hmem⟩
      constructor
      · rintro (⟨q, t, rfl, ht⟩ | ⟨r, hr, htag, val, hhead, hbody⟩)
        · exact ⟨q, t, rfl, Or.inl ht⟩
        · let t : Fin (P.idbArity r.headPred) → M := fun i ↦ val (r.headArgs i)
          have hys : ys = encodeTaggedTuple par r.headPred (le_maxIDBArity P r.headPred) t := by
            funext idx
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
            · have hj := htag _ ⟨j, List.mem_finRange j, rfl⟩
              simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                Sum.elim_inl, Sum.elim_inr] at hj
              simp only [encodeTaggedTuple, Fin.addCases_left]
              rw [hj]; split_ifs <;> rfl
            · have hj := hhead _ ⟨j, List.mem_finRange j, rfl⟩
              simp only [encodeTaggedTuple, Fin.addCases_right]
              split_ifs at hj ⊢ with hlt
              · simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                  Sum.elim_inl, Sum.elim_inr] at hj
                exact hj
              · simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                  Sum.elim_inl, Sum.elim_inr] at hj
                exact hj
          refine ⟨r.headPred, t, hys, Or.inr ⟨r, hr, rfl, val, fun _ ↦ rfl, fun a ha ↦ ?_⟩⟩
          exact (hatom r val a).mp (hbody _ ⟨a, ha, rfl⟩)
      · rintro ⟨q, t, rfl, ht | ⟨r, hr, rfl, val, hhead, hbody⟩⟩
        · exact Or.inl ⟨q, t, rfl, ht⟩
        · refine Or.inr ⟨r, hr, ?_, val, ?_, ?_⟩
          · rintro _ ⟨j, _, rfl⟩
            simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple, Fin.addCases_left]
            split_ifs <;> rfl
          · rintro _ ⟨j, _, rfl⟩
            split_ifs with hlt
            · simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple, Fin.addCases_right, hlt, ↓reduceDIte]
              exact (hhead ⟨j.1, hlt⟩).symm
            · simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple, Fin.addCases_right, hlt, ↓reduceDIte]
          · rintro _ ⟨a, ha, rfl⟩
            exact (hatom r val a).mpr (hbody a ha)
  let _ : Fintype M := Fintype.ofFinite M
  constructor
  · intro h
    change xs ∈ ifpFixedPoint step at h
    rw [ifpFixedPoint_eq_iterate (k := D) step (N := Fintype.card M ^ D) le_rfl, hiter] at h
    obtain ⟨q, t, hxs, ht⟩ := h
    exact ⟨q, t, hxs, Fintype.card M ^ D, ht⟩
  · rintro ⟨q, t, hxs, n, hn⟩
    change xs ∈ ifpFixedPoint step
    rw [ifpFixedPoint_eq_iterate (k := D) step (N := max n (Fintype.card M ^ D)) (le_max_right _ _),
      hiter]
    exact ⟨q, t, hxs, P.evalStep_mono M (le_max_left n _) q hn⟩

/-- **Pullback of `FPR_P`-definability along Datalog$^\cup$-reductions**: if `K₁` is
Datalog$^\cup$-reducible to an `FPR_P`-definable class `K₂`, then `K₁` is `FPR_P`-definable. -/
theorem FPRDefinable.of_datalogUnionReduces {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ}
    {K₁ : Set (Bundled.{0} L.Structure)} {K₂ : Set (Bundled.{0} L'.Structure)}
    (hred : DatalogUnionReduces K₁ K₂) (hK₂ : FPRDefinable P K₂) :
    FPRDefinable P K₁ := by
  classical
  obtain ⟨I, hI⟩ := hred
  obtain ⟨φ, hφ⟩ := fprDefinable_iff.mp hK₂
  have hisoK₂ : IsoClosed K₂ := hK₂.isoClosed
  let usedRelsFin : Finset (Σ r, L.Relations r) := I.prog.usedRels.toFinset
  -- Case 1: Empty structures (`IsEmpty M`), decided by a finite truth table on `usedRels0`.
  let usedRels0 : Finset (Σ r, L.Relations r) := usedRelsFin.filter (fun p ↦ p.1 = 0)
  let emptyAtom (S : Finset (Σ r, L.Relations r)) (p : Σ r, L.Relations r) : L.Sentence :=
    if hr : p.1 = 0 then
      let R0 : L.Relations 0 := hr ▸ p.2
      let a : L.Sentence := Relations.formula (L := L) R0 Fin.elim0
      if p ∈ S then a else ∼a
    else ⊤
  let emptyHasModelInK₂ (S : Finset (Σ r, L.Relations r)) : Prop :=
    ∃ (M₀ : Bundled.{0} L.Structure), IsEmpty M₀ ∧
      (∀ p ∈ usedRels0, ∀ h0 : p.1 = 0,
        (RelMap (M := M₀) (h0 ▸ p.2) Fin.elim0) ↔ p ∈ S) ∧
      Bundled.of (c := L'.Structure) (I.Model M₀) ∈ K₂
  let emptyTableF : L.Sentence :=
    (usedRels0.powerset.toList.filter (fun S ↦ decide (emptyHasModelInK₂ S))).foldr
      (fun S acc ↦ (usedRels0.toList.foldr (fun p f ↦ emptyAtom S p ⊓ f) ⊤) ⊔ acc) ⊥
  let emptyFO : L.Sentence :=
    ∼(Formula.iExs (Fin 1) (Term.equal (Term.var (.inr 0)) (Term.var (.inr 0))))
  -- Case 2: Singleton structures (`Nonempty M ∧ Subsingleton M`), decided by `usedRelsFin`.
  let subsingAtom (S : Finset (Σ r, L.Relations r)) (p : Σ r, L.Relations r) :
      L.Formula (Empty ⊕ Fin 1) :=
    let a : L.Formula (Empty ⊕ Fin 1) :=
      Relations.formula (L := L) p.2 (fun _ ↦ Term.var (.inr 0))
    if p ∈ S then a else ∼a
  let subsingHasModelInK₂ (S : Finset (Σ r, L.Relations r)) : Prop :=
    ∃ (M₁ : Bundled.{0} L.Structure) (x₁ : M₁), Subsingleton M₁ ∧
      (∀ p ∈ usedRelsFin, RelMap (M := M₁) p.2 (fun _ ↦ x₁) ↔ p ∈ S) ∧
      Bundled.of (c := L'.Structure) (I.Model M₁) ∈ K₂
  let subsingTableF : L.Sentence :=
    Formula.iExs (Fin 1)
      ((usedRelsFin.powerset.toList.filter (fun S ↦ decide (subsingHasModelInK₂ S))).foldr
        (fun S acc ↦ (usedRelsFin.toList.foldr (fun p f ↦ subsingAtom S p ⊓ f) ⊤) ⊔ acc) ⊥)
  let subsingFO : L.Sentence :=
    Formula.iExs (Fin 1) (Term.equal (Term.var (.inr 0)) (Term.var (.inr 0))) ⊓
      Formula.iAlls (Fin 2) (Term.equal (Term.var (.inr 0)) (Term.var (.inr 1)))
  -- Case 3: Nontrivial structures (`∃ a b, a ≠ b`), via parameterized `FPRInterpretation`.
  let maxS : ℕ := (Finset.univ : Finset (Fin I.numSorts)).sup fun s ↦ I.prog.idbArity (I.sortDom s)
  have hle_maxS : ∀ s : Fin I.numSorts, I.prog.idbArity (I.sortDom s) ≤ maxS :=
    fun s ↦ Finset.le_sup (f := fun s ↦ I.prog.idbArity (I.sortDom s)) (Finset.mem_univ s)
  let dI := I.numSorts + maxS
  let D := I.prog.numIDB + I.prog.maxIDBArity
  let progF := datalogProgFPR I.prog P
  let J : FPRInterpretation L L' P dI (Fin 2) :=
    { domain :=
        dlFprOrList ((List.finRange I.numSorts).map fun s ↦
          let tagCheck : List (FPRFormula L P [] (Fin 2 ⊕ Fin dI)) :=
            (List.finRange I.numSorts).map fun j ↦
              .ofFO (Term.equal (Term.var (.inr (Fin.castAdd maxS j)))
                (Term.var (.inl (if j = s then 0 else 1))))
          let padCheck : List (FPRFormula L P [] (Fin 2 ⊕ Fin dI)) :=
            (List.finRange maxS).map fun j ↦
              if j.1 < I.prog.idbArity (I.sortDom s) then .ofFO ⊤
              else .ofFO (Term.equal (Term.var (.inr (Fin.natAdd I.numSorts j)))
                (Term.var (.inl 0)))
          let idbCheck : FPRFormula L P [] (Fin 2 ⊕ Fin dI) :=
            progF.relabel fun
              | .inl b => .inl b
              | .inr idx =>
                  Fin.addCases
                    (fun j ↦ .inl (if j = I.sortDom s then 0 else 1))
                    (fun j ↦ if hj : j.1 < I.prog.idbArity (I.sortDom s) then
                        .inr (Fin.natAdd I.numSorts ⟨j.1, lt_of_lt_of_le hj (hle_maxS s)⟩)
                      else .inl 0)
                    idx
          .conj (dlFprAndList tagCheck) (.conj (dlFprAndList padCheck) idbCheck))
      rel := fun {r} R ↦
        dlFprOrList ((I.relClauses R).map fun c ↦
          let sortCheck : List (FPRFormula L P [] (Fin 2 ⊕ (Fin r × Fin dI))) :=
            (List.finRange r).flatMap fun m ↦
              (List.finRange I.numSorts).map fun j ↦
                .ofFO (Term.equal (Term.var (.inr (m, Fin.castAdd maxS j)))
                  (Term.var (.inl (if j = c.sorts m then 0 else 1))))
          let predCheck : FPRFormula L P [] (Fin 2 ⊕ (Fin r × Fin dI)) :=
            progF.relabel fun
              | .inl b => .inl b
              | .inr idx =>
                  Fin.addCases
                    (fun j ↦ .inl (if j = c.pred then 0 else 1))
                    (fun j ↦ if hj : j.1 < I.prog.idbArity c.pred then
                        let pr := c.proj ⟨j.1, hj⟩
                        .inr (pr.1, Fin.natAdd I.numSorts
                          ⟨pr.2.1, lt_of_lt_of_le pr.2.2 (hle_maxS (c.sorts pr.1))⟩)
                      else .inl 0)
                    idx
          .conj (dlFprAndList sortCheck) predCheck) }
  let pulled : FPRFormula L P [] (Fin 2) :=
    (fprPullback J φ).relabel fun
      | .inl j => j
      | .inr (e, _) => Empty.elim e
  let nontrivFPR : FPRSentence L P :=
    dlFprExTuple 2 (.conj
      (.neg (.ofFO (Term.equal (Term.var (.inr 0)) (Term.var (.inr 1)))))
      (pulled.relabel fun j ↦ .inr j))
  let ψ : FPRSentence L P :=
    .disj (.conj (.ofFO emptyFO) (.ofFO emptyTableF))
      (.disj (.conj (.ofFO subsingFO) (.ofFO subsingTableF)) nontrivFPR)
  refine fprDefinable_iff.mpr ⟨ψ, fun M _ ↦ ?_⟩
  rw [hI M]
  have hemptyFO : Formula.Realize emptyFO (Empty.elim : Empty → M) ↔ IsEmpty M := by
    simp only [emptyFO, Formula.realize_not, Formula.realize_iExs, Formula.realize_equal,
      Term.realize_var, Sum.elim_inr, not_exists, isEmpty_iff]
    exact ⟨fun h x ↦ h (fun _ ↦ x) trivial, fun h t _ ↦ h (t 0)⟩
  have hsubsingFO : Formula.Realize subsingFO (Empty.elim : Empty → M) ↔
      Nonempty M ∧ Subsingleton M := by
    simp only [subsingFO, Formula.realize_inf, Formula.realize_iExs, Formula.realize_iAlls,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr]
    constructor
    · rintro ⟨⟨t, _⟩, hall⟩
      exact ⟨⟨t 0⟩, ⟨fun a b ↦ hall ![a, b]⟩⟩
    · rintro ⟨⟨x⟩, hsub⟩
      exact ⟨⟨fun _ ↦ x, trivial⟩, fun t ↦ Subsingleton.elim (t 0) (t 1)⟩
  have hnontrivFPR : Operator.Formula.Realize (fprInterp P M) nontrivFPR
      Operator.RelEnv.empty Empty.elim ↔
      Nontrivial M ∧ Bundled.of (c := L'.Structure) (I.Model M) ∈ K₂ := by
    simp only [nontrivFPR, realize_dlFprExTuple, Operator.Formula.realize_conj,
      Operator.Formula.realize_neg, Operator.Formula.realize_ofFO, Formula.realize_equal,
      Term.realize_var, Sum.elim_inr, Operator.Formula.realize_relabel]
    have hpar_iff : ∀ (par : Fin 2 → M), par 0 ≠ par 1 →
        (pulled.Realize (fprInterp P M) Operator.RelEnv.empty par ↔
          Bundled.of (c := L'.Structure) (I.Model M) ∈ K₂) := by
      intro par hne
      have hreal : pulled.Realize (fprInterp P M) Operator.RelEnv.empty par ↔
          φ.Realize (J.Model M par) := by
        simp only [pulled, Operator.Formula.realize_relabel, fprSentence_realize_iff]
        have h := realize_fprPullback J par φ Operator.RelEnv.empty Operator.RelEnv.empty
          (fun r ↦ nomatch r) Empty.elim
        have heq : par ∘ (fun | .inl j => j | .inr (e, _) => Empty.elim e) =
            Sum.elim par fun q : Empty × Fin dI ↦ (Empty.elim q.1 : J.Model M par).1 q.2 :=
          funext fun u ↦ by
            rcases u with j | ⟨e, _⟩
            · rfl
            · exact e.elim
        rw [heq]; exact h
      have hfinJ : Finite (J.Model M par) := instFiniteFPRInterpretationModel J M par
      have hφJ : Bundled.of (c := L'.Structure) (J.Model M par) ∈ K₂ ↔
          φ.Realize (J.Model M par) := @hφ (Bundled.of (c := L'.Structure) (J.Model M par)) hfinJ
      rw [hreal, ← hφJ]
      -- Construct `J.Model M par ≃[L'] I.Model M`!
      have hdom_iff : ∀ x : Fin dI → M,
          J.domain.Realize (fprInterp P M) Operator.RelEnv.empty (Sum.elim par x) ↔
            ∃ (s : Fin I.numSorts) (t : Fin (I.prog.idbArity (I.sortDom s)) → M),
              x = encodeTaggedTuple par s (hle_maxS s) t ∧ t ∈ I.prog.eval M (I.sortDom s) := by
        intro x
        simp only [J, realize_dlFprOrList, List.mem_map, exists_exists_and_eq_and,
          Operator.Formula.realize_conj, realize_dlFprAndList, Operator.Formula.realize_relabel]
        constructor
        · rintro ⟨s, _, htag, hpad, hidb⟩
          let xsI : Fin (I.prog.numIDB + I.prog.maxIDBArity) → M := fun idx ↦
            Sum.elim par x (Fin.addCases
              (fun j ↦ .inl (if j = I.sortDom s then 0 else 1))
              (fun j ↦ if hj : j.1 < I.prog.idbArity (I.sortDom s) then
                  .inr (Fin.natAdd I.numSorts ⟨j.1, lt_of_lt_of_le hj (hle_maxS s)⟩)
                else .inl 0) idx)
          have hcomp : Sum.elim par x ∘
              (fun | .inl b => .inl b
                   | .inr idx => Fin.addCases
                      (fun j ↦ .inl (if j = I.sortDom s then 0 else 1))
                      (fun j ↦ if hj : j.1 < I.prog.idbArity (I.sortDom s) then
                          .inr (Fin.natAdd I.numSorts ⟨j.1, lt_of_lt_of_le hj (hle_maxS s)⟩)
                        else .inl 0) idx) = Sum.elim par xsI := by
            funext u; rcases u with b | idx <;> rfl
          rw [hcomp] at hidb
          obtain ⟨q, t, hvec, ht⟩ := (realize_datalogProgFPR I.prog P hne xsI).mp hidb
          have hq : q = I.sortDom s := by
            have h0 := congrFun hvec (Fin.castAdd I.prog.maxIDBArity (I.sortDom s))
            simp only [xsI, encodeTaggedTuple, Fin.addCases_left, ↓reduceIte, Sum.elim_inl] at h0
            by_contra hneq
            have hneq' : I.sortDom s ≠ q := Ne.symm hneq
            simp only [hneq', ↓reduceIte] at h0
            exact hne h0
          subst hq
          refine ⟨s, t, ?_, ht⟩
          funext idx
          refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
          · have hj := htag _ ⟨j, List.mem_finRange j, rfl⟩
            simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr] at hj
            simp only [encodeTaggedTuple, Fin.addCases_left]
            rw [hj]; split_ifs <;> rfl
          · simp only [encodeTaggedTuple, Fin.addCases_right]
            split_ifs with hlt
            · have hv := congrFun hvec
                (Fin.natAdd I.prog.numIDB ⟨j.1, lt_of_lt_of_le hlt (le_maxIDBArity I.prog _)⟩)
              simpa only [xsI, encodeTaggedTuple, Fin.addCases_right, hlt, ↓reduceDIte,
                Sum.elim_inr] using hv
            · have hj := hpad _ ⟨j, List.mem_finRange j, rfl⟩
              simp only [hlt, ↓reduceIte, Operator.Formula.realize_ofFO,
                Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at hj
              exact hj
        · rintro ⟨s, t, rfl, ht⟩
          refine ⟨s, List.mem_finRange s, ?_, ?_, ?_⟩
          · rintro _ ⟨j, _, rfl⟩
            simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple, Fin.addCases_left]
            split_ifs <;> rfl
          · rintro _ ⟨j, _, rfl⟩
            split_ifs with hlt
            · simp only [Operator.Formula.realize_ofFO, Formula.realize_top]
            · simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple, Fin.addCases_right, hlt, ↓reduceDIte]
          · have hvec : (Sum.elim par (encodeTaggedTuple par s (hle_maxS s) t)) ∘
                (fun | .inl b => .inl b
                     | .inr idx => Fin.addCases
                        (fun j ↦ .inl (if j = I.sortDom s then 0 else 1))
                        (fun j ↦ if hj : j.1 < I.prog.idbArity (I.sortDom s) then
                            .inr (Fin.natAdd I.numSorts ⟨j.1, lt_of_lt_of_le hj (hle_maxS s)⟩)
                          else .inl 0) idx) =
                Sum.elim par (encodeTaggedTuple par (I.sortDom s) (le_maxIDBArity I.prog _) t) := by
              funext u; rcases u with b | idx
              · rfl
              · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
                · simp only [Function.comp_apply, Fin.addCases_left, Sum.elim_inl, Sum.elim_inr,
                    encodeTaggedTuple]
                  split_ifs <;> rfl
                · simp only [Function.comp_apply, Fin.addCases_right, Sum.elim_inr,
                    encodeTaggedTuple]
                  split_ifs with hlt
                  · simp only [Sum.elim_inr, encodeTaggedTuple, Fin.addCases_right, hlt,
                      ↓reduceDIte]
                  · simp only [Sum.elim_inl]
            rw [hvec]
            exact (realize_datalogProgFPR I.prog P hne _).mpr ⟨I.sortDom s, t, rfl, ht⟩
      have huniq : ∀ x : J.Model M par, ∃ (s : Fin I.numSorts)
          (t : Fin (I.prog.idbArity (I.sortDom s)) → M),
          x.1 = encodeTaggedTuple par s (hle_maxS s) t ∧ t ∈ I.prog.eval M (I.sortDom s) :=
        fun x ↦ (hdom_iff x.1).mp x.2
      let hiso : I.Model M ≃[L'] J.Model M par :=
        { toFun := fun ⟨s, t, ht⟩ ↦
            ⟨encodeTaggedTuple par s (hle_maxS s) t, (hdom_iff _).mpr ⟨s, t, rfl, ht⟩⟩
          invFun := fun x ↦
            let s := (huniq x).choose
            let t := (huniq x).choose_spec.choose
            ⟨s, t, (huniq x).choose_spec.choose_spec.2⟩
          left_inv := fun ⟨s, t, ht⟩ ↦ by
            have hspec := (huniq ⟨encodeTaggedTuple par s (hle_maxS s) t,
              (hdom_iff (encodeTaggedTuple par s (hle_maxS s) t)).mpr
                ⟨s, t, rfl, ht⟩⟩).choose_spec.choose_spec.1
            obtain ⟨hs, hts⟩ := encodeTaggedTuple_inj hne (hk₁ := hle_maxS s) hspec
            have hsigma : ∀ {s₁ s₂ : Fin I.numSorts}
                {t₁ : Fin (I.prog.idbArity (I.sortDom s₁)) → M}
                {t₂ : Fin (I.prog.idbArity (I.sortDom s₂)) → M}
                {ht₁ : t₁ ∈ I.prog.eval M (I.sortDom s₁)}
                {ht₂ : t₂ ∈ I.prog.eval M (I.sortDom s₂)},
                s₁ = s₂ →
                (∀ (i : ℕ) (h1 : i < I.prog.idbArity (I.sortDom s₁))
                  (h2 : i < I.prog.idbArity (I.sortDom s₂)), t₁ ⟨i, h1⟩ = t₂ ⟨i, h2⟩) →
                (⟨s₁, t₁, ht₁⟩ : I.Model M) = ⟨s₂, t₂, ht₂⟩ := by
              rintro s₁ _ t₁ t₂ ht₁ ht₂ rfl hts'
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ hts' i.1 i.2 i.2)))
            exact hsigma hs.symm fun i h1 h2 ↦ (hts i h2 h1).symm
          right_inv := fun x ↦ Subtype.ext (huniq x).choose_spec.choose_spec.1.symm
          map_fun' := fun fn ↦ isEmptyElim fn
          map_rel' := fun {r} R xs ↦ by
            change (J.rel R).Realize (fprInterp P M) Operator.RelEnv.empty
              (Sum.elim par fun q : Fin r × Fin dI ↦
                encodeTaggedTuple par (xs q.1).1 (hle_maxS (xs q.1).1) (xs q.1).2.1 q.2) ↔
              RelMap (M := I.Model M) R xs
            simp only [J, realize_dlFprOrList, List.mem_map, exists_exists_and_eq_and,
              Operator.Formula.realize_conj, realize_dlFprAndList, Operator.Formula.realize_relabel]
            refine exists_congr fun c ↦ and_congr Iff.rfl ?_
            have hsc_iff : (∀ φ' ∈ ((List.finRange r).flatMap fun m ↦
                (List.finRange I.numSorts).map fun j ↦
                  Operator.Formula.ofFO (L := L) (shape := fprShape P)
                    (Term.equal (Term.var (Sum.inr (m, Fin.castAdd maxS j)))
                      (Term.var (Sum.inl (if j = c.sorts m then (0 : Fin 2) else 1))))),
                φ'.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim par fun q : Fin r × Fin dI ↦
                    encodeTaggedTuple par (xs q.1).1 (hle_maxS (xs q.1).1) (xs q.1).2.1 q.2)) ↔
                ∀ m : Fin r, (xs m).1 = c.sorts m := by
              simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
              constructor
              · intro h m
                have hm := h _ ⟨m, (xs m).1, rfl⟩
                simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                  Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple,
                  Fin.addCases_left, ↓reduceIte] at hm
                by_contra hneq
                simp only [hneq, ↓reduceIte] at hm
                exact hne hm
              · rintro hs _ ⟨m, j, rfl⟩
                simp only [Operator.Formula.realize_ofFO, Formula.realize_equal, Term.realize_var,
                  Sum.elim_inl, Sum.elim_inr, encodeTaggedTuple, Fin.addCases_left, hs m]
                split_ifs <;> rfl
            constructor
            · rintro ⟨hsc, hpred⟩
              have hs : ∀ m : Fin r, (xs m).1 = c.sorts m := hsc_iff.mp hsc
              refine ⟨hs, ?_⟩
              have hvec : (Sum.elim par fun q : Fin r × Fin dI ↦
                  encodeTaggedTuple par (xs q.1).1 (hle_maxS (xs q.1).1) (xs q.1).2.1 q.2) ∘
                  (fun | .inl b => .inl b
                       | .inr idx => Fin.addCases
                          (fun j ↦ .inl (if j = c.pred then 0 else 1))
                          (fun j ↦ if hj : j.1 < I.prog.idbArity c.pred then
                              let pr := c.proj ⟨j.1, hj⟩
                              .inr (pr.1, Fin.natAdd I.numSorts
                                ⟨pr.2.1, lt_of_lt_of_le pr.2.2 (hle_maxS (c.sorts pr.1))⟩)
                            else .inl 0) idx) =
                  Sum.elim par (encodeTaggedTuple par c.pred (le_maxIDBArity I.prog c.pred)
                    (fun i ↦ (xs (c.proj i).1).2.1
                      (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                        (hs (c.proj i).1).symm) (c.proj i).2))) := by
                funext u; rcases u with b | idx
                · rfl
                · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
                  · simp only [Function.comp_apply, Fin.addCases_left, Sum.elim_inl, Sum.elim_inr,
                      encodeTaggedTuple]
                    split_ifs <;> rfl
                  · simp only [Function.comp_apply, Fin.addCases_right, Sum.elim_inr,
                      encodeTaggedTuple]
                    split_ifs with hlt
                    · have hlt' : (c.proj ⟨j.1, hlt⟩).2.1 <
                          I.prog.idbArity (I.sortDom (xs (c.proj ⟨j.1, hlt⟩).1).1) := by
                        rw [hs (c.proj ⟨j.1, hlt⟩).1]; exact (c.proj ⟨j.1, hlt⟩).2.2
                      simp only [Sum.elim_inr, Fin.addCases_right, hlt', ↓reduceDIte]
                      rfl
                    · simp only [Sum.elim_inl]
              rw [hvec, realize_datalogProgFPR I.prog P hne] at hpred
              obtain ⟨q', t', heq, ht'⟩ := hpred
              obtain ⟨rfl, hts⟩ := encodeTaggedTuple_inj hne heq
              have hteq : (fun i ↦ (xs (c.proj i).1).2.1
                  (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                    (hs (c.proj i).1).symm) (c.proj i).2)) = t' :=
                funext fun i ↦ hts i.1 i.2 i.2
              rwa [hteq]
            · rintro ⟨hs, hmem⟩
              refine ⟨hsc_iff.mpr hs, ?_⟩
              have hvec : (Sum.elim par fun q : Fin r × Fin dI ↦
                  encodeTaggedTuple par (xs q.1).1 (hle_maxS (xs q.1).1) (xs q.1).2.1 q.2) ∘
                  (fun | .inl b => .inl b
                       | .inr idx => Fin.addCases
                          (fun j ↦ .inl (if j = c.pred then 0 else 1))
                          (fun j ↦ if hj : j.1 < I.prog.idbArity c.pred then
                              let pr := c.proj ⟨j.1, hj⟩
                              .inr (pr.1, Fin.natAdd I.numSorts
                                ⟨pr.2.1, lt_of_lt_of_le pr.2.2 (hle_maxS (c.sorts pr.1))⟩)
                            else .inl 0) idx) =
                  Sum.elim par (encodeTaggedTuple par c.pred (le_maxIDBArity I.prog c.pred)
                    (fun i ↦ (xs (c.proj i).1).2.1
                      (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                        (hs (c.proj i).1).symm) (c.proj i).2))) := by
                funext u; rcases u with b | idx
                · rfl
                · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
                  · simp only [Function.comp_apply, Fin.addCases_left, Sum.elim_inl, Sum.elim_inr,
                      encodeTaggedTuple]
                    split_ifs <;> rfl
                  · simp only [Function.comp_apply, Fin.addCases_right, Sum.elim_inr,
                      encodeTaggedTuple]
                    split_ifs with hlt
                    · have hlt' : (c.proj ⟨j.1, hlt⟩).2.1 <
                          I.prog.idbArity (I.sortDom (xs (c.proj ⟨j.1, hlt⟩).1).1) := by
                        rw [hs (c.proj ⟨j.1, hlt⟩).1]; exact (c.proj ⟨j.1, hlt⟩).2.2
                      simp only [Sum.elim_inr, Fin.addCases_right, hlt', ↓reduceDIte]
                      rfl
                    · simp only [Sum.elim_inl]
              rw [hvec, realize_datalogProgFPR I.prog P hne]
              exact ⟨c.pred, _, rfl, hmem⟩ }
      exact (@hisoK₂ (Bundled.of (c := L'.Structure) (I.Model M))
        (Bundled.of (c := L'.Structure) (J.Model M par))
        (instFiniteDatalogUnionModel I M) hiso).symm
    constructor
    · rintro ⟨par, hne, hp⟩
      exact ⟨⟨par 0, par 1, hne⟩, (hpar_iff par hne).mp hp⟩
    · rintro ⟨⟨a, b, hne⟩, hmem⟩
      exact ⟨![a, b], hne, (hpar_iff ![a, b] hne).mpr hmem⟩
  simp only [fprSentence_realize_iff, ψ, Operator.Formula.realize_disj,
    Operator.Formula.realize_conj, Operator.Formula.realize_ofFO, hemptyFO, hsubsingFO,
    hnontrivFPR]
  by_cases hE : IsEmpty M
  · have hns : ¬ (Nonempty M ∧ Subsingleton M) := fun h ↦ hE.false h.1.some
    have hnt : ¬ Nontrivial M := fun h ↦ hE.false h.exists_pair_ne.choose
    simp only [hE, true_and, hns, false_and, hnt, or_false]
    let SM : Finset (Σ r, L.Relations r) := usedRels0.filter fun p ↦
      if h0 : p.1 = 0 then RelMap (M := M) (h0 ▸ p.2) Fin.elim0 else False
    have hSM_spec : ∀ p ∈ usedRels0, ∀ h0 : p.1 = 0,
        RelMap (M := M) (h0 ▸ p.2) Fin.elim0 ↔ p ∈ SM := fun p hp h0 ↦ by
      simp [SM, hp, h0]
    have hfold_S : ∀ S : Finset (Σ r, L.Relations r),
        Formula.Realize (usedRels0.toList.foldr (fun p f ↦ emptyAtom S p ⊓ f) ⊤)
          (Empty.elim : Empty → M) ↔ S ∩ usedRels0 = SM := by
      intro S
      have hlist : ∀ l : List (Σ r, L.Relations r),
          Formula.Realize (l.foldr (fun p f ↦ emptyAtom S p ⊓ f) ⊤) (Empty.elim : Empty → M) ↔
            ∀ p ∈ l, Formula.Realize (emptyAtom S p) (Empty.elim : Empty → M) := by
        intro l; induction l with
        | nil => simp [Formula.realize_top]
        | cons p ps ih => simp [Formula.realize_inf, ih]
      rw [hlist]
      have hatom : ∀ p ∈ usedRels0,
          Formula.Realize (emptyAtom S p) (Empty.elim : Empty → M) ↔ (p ∈ S ↔ p ∈ SM) := by
        intro p hp
        have h0 : p.1 = 0 := (Finset.mem_filter.mp hp).2
        simp only [emptyAtom, h0, ↓reduceDIte]
        split_ifs with hpS
        · simp only [Relations.formula, Relations.boundedFormula, Formula.Realize,
            BoundedFormula.Realize]
          have heq : (fun i : Fin 0 ↦
              (Term.relabel Sum.inl ((Fin.elim0 : Fin 0 → L.Term Empty) i)).realize
                (Sum.elim Empty.elim (default : Fin 0 → M))) =
              Fin.elim0 := funext fun i ↦ i.elim0
          rw [heq, hSM_spec p hp h0]
          simp [hpS]
        · simp only [Relations.formula, Relations.boundedFormula,
            Formula.Realize, BoundedFormula.Realize]
          have heq : (fun i : Fin 0 ↦
              (Term.relabel Sum.inl ((Fin.elim0 : Fin 0 → L.Term Empty) i)).realize
                (Sum.elim Empty.elim (default : Fin 0 → M))) =
              Fin.elim0 := funext fun i ↦ i.elim0
          rw [heq, hSM_spec p hp h0]
          simp [hpS]
      constructor
      · intro h; ext p
        simp only [Finset.mem_inter]
        by_cases hp : p ∈ usedRels0
        · have := (hatom p hp).mp (h p (Finset.mem_toList.mpr hp))
          simp [hp, this]
        · exact ⟨fun h' ↦ absurd h'.2 hp, fun h' ↦ absurd (Finset.mem_filter.mp h').1 hp⟩
      · intro heq p hp
        have hp' : p ∈ usedRels0 := Finset.mem_toList.mp hp
        rw [hatom p hp', ← heq]
        simp [hp']
    have hdisj : ∀ l : List (Finset (Σ r, L.Relations r)),
        Formula.Realize (l.foldr (fun S acc ↦
          (usedRels0.toList.foldr (fun p f ↦ emptyAtom S p ⊓ f) ⊤) ⊔ acc) ⊥)
          (Empty.elim : Empty → M) ↔
        ∃ S ∈ l, S ∩ usedRels0 = SM := by
      intro l; induction l with
      | nil => simp [Formula.realize_bot]
      | cons S ls ih => simp [Formula.realize_sup, hfold_S, ih]
    rw [show emptyTableF = _ from rfl, hdisj]
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_powerset, decide_eq_true_eq]
    constructor
    · intro hM
      refine ⟨SM, ⟨Finset.filter_subset _ _, ⟨M, hE, hSM_spec, hM⟩⟩, ?_⟩
      ext p; simp [SM]
    · rintro ⟨S, ⟨hSsub, M₀, hE₀, hM₀_spec, hM₀_K₂⟩, hSeq⟩
      have hSM_eq : S = SM := by
        rw [← hSeq]; ext p; simp only [Finset.mem_inter, iff_self_and]; exact fun h ↦ hSsub h
      subst hSM_eq
      let e : M₀ ≃ M := Equiv.equivOfIsEmpty M₀ M
      have he : ∀ {r : ℕ} (R : L.Relations r), (⟨r, R⟩ : Σ k, L.Relations k) ∈ I.prog.usedRels →
          ∀ t : Fin r → M₀, RelMap R (e ∘ t) ↔ RelMap R t := by
        intro r R hR t
        cases r with
        | zero =>
          have hmem0 : (⟨0, R⟩ : Σ k, L.Relations k) ∈ usedRels0 :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hR, rfl⟩
          have ht1 : e ∘ t = Fin.elim0 := funext fun i ↦ i.elim0
          have ht2 : t = Fin.elim0 := funext fun i ↦ i.elim0
          rw [ht1, ht2, hSM_spec ⟨0, R⟩ hmem0 rfl, hM₀_spec ⟨0, R⟩ hmem0 rfl]
        | succ r => exact (hE₀.false (t 0)).elim
      let _ : Subsingleton M₀ := ⟨fun a _ ↦ hE₀.elim a⟩
      let _ : Finite M₀ := Finite.of_subsingleton
      exact (@hisoK₂ (Bundled.of (c := L'.Structure) (I.Model M₀))
        (Bundled.of (c := L'.Structure) (I.Model M))
        (instFiniteDatalogUnionModel I M₀)
        (datalogModelEquivOfUsedRels I e he)).mp hM₀_K₂
  · rw [not_isEmpty_iff] at hE
    by_cases hSub : Subsingleton M
    · have hneE : ¬ IsEmpty M := not_isEmpty_iff.mpr hE
      have hnt : ¬ Nontrivial M := not_nontrivial_iff_subsingleton.mpr hSub
      simp only [hneE, false_and, false_or, hE, hSub, and_self, true_and, hnt, or_false]
      obtain ⟨x₀⟩ := hE
      let SM : Finset (Σ r, L.Relations r) :=
        usedRelsFin.filter fun p ↦ RelMap (M := M) p.2 (fun _ ↦ x₀)
      have hSM_spec : ∀ p ∈ usedRelsFin, RelMap (M := M) p.2 (fun _ ↦ x₀) ↔ p ∈ SM :=
        fun p hp ↦ by simp [SM, hp]
      have hfold_S : ∀ (S : Finset (Σ r, L.Relations r)) (x : Fin 1 → M),
          Formula.Realize (usedRelsFin.toList.foldr (fun p f ↦ subsingAtom S p ⊓ f) ⊤)
            (Sum.elim Empty.elim x) ↔ S ∩ usedRelsFin = SM := by
        intro S x
        have hx0 : x 0 = x₀ := Subsingleton.elim _ _
        have hlist : ∀ l : List (Σ r, L.Relations r),
            Formula.Realize (l.foldr (fun p f ↦ subsingAtom S p ⊓ f) ⊤) (Sum.elim Empty.elim x) ↔
              ∀ p ∈ l, Formula.Realize (subsingAtom S p) (Sum.elim Empty.elim x) := by
          intro l; induction l with
          | nil => simp [Formula.realize_top]
          | cons p ps ih => simp [Formula.realize_inf, ih]
        rw [hlist]
        have hatom : ∀ p ∈ usedRelsFin,
            Formula.Realize (subsingAtom S p) (Sum.elim Empty.elim x) ↔ (p ∈ S ↔ p ∈ SM) := by
          intro p hp
          simp only [subsingAtom]
          split_ifs with hpS
          · simp only [Relations.formula, Relations.boundedFormula, Formula.Realize,
              BoundedFormula.Realize, Term.realize_relabel, Term.realize_var, Function.comp_apply,
              Sum.elim_inl, Sum.elim_inr, hx0, hSM_spec p hp, hpS, true_iff]
          · simp only [Relations.formula, Relations.boundedFormula,
              Formula.Realize, BoundedFormula.Realize, Term.realize_relabel, Term.realize_var,
              Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx0, hSM_spec p hp, hpS, false_iff]
        constructor
        · intro h; ext p
          simp only [Finset.mem_inter]
          by_cases hp : p ∈ usedRelsFin
          · have := (hatom p hp).mp (h p (Finset.mem_toList.mpr hp))
            simp [hp, this]
          · exact ⟨fun h' ↦ absurd h'.2 hp, fun h' ↦ absurd (Finset.mem_filter.mp h').1 hp⟩
        · intro heq p hp
          have hp' : p ∈ usedRelsFin := Finset.mem_toList.mp hp
          rw [hatom p hp', ← heq]
          simp [hp']
      have hdisj : ∀ (l : List (Finset (Σ r, L.Relations r))) (x : Fin 1 → M),
          Formula.Realize (l.foldr (fun S acc ↦
            (usedRelsFin.toList.foldr (fun p f ↦ subsingAtom S p ⊓ f) ⊤) ⊔ acc) ⊥)
            (Sum.elim Empty.elim x) ↔
          ∃ S ∈ l, S ∩ usedRelsFin = SM := by
        intro l x; induction l with
        | nil => simp [Formula.realize_bot]
        | cons S ls ih => simp [Formula.realize_sup, hfold_S, ih]
      simp only [subsingTableF, Formula.realize_iExs, hdisj, List.mem_filter, Finset.mem_toList,
        Finset.mem_powerset, decide_eq_true_eq]
      constructor
      · intro hM
        refine ⟨fun _ ↦ x₀, SM, ⟨Finset.filter_subset _ _, ⟨M, x₀, hSub, hSM_spec, hM⟩⟩, ?_⟩
        ext p; simp [SM]
      · rintro ⟨_, S, ⟨hSsub, M₁, x₁, hSub₁, hM₁_spec, hM₁_K₂⟩, hSeq⟩
        have hSM_eq : S = SM := by
          rw [← hSeq]; ext p; simp only [Finset.mem_inter, iff_self_and]; exact fun h ↦ hSsub h
        subst hSM_eq
        let e : M₁ ≃ M :=
          { toFun := fun _ ↦ x₀
            invFun := fun _ ↦ x₁
            left_inv := fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ Subsingleton.elim _ _ }
        have he : ∀ {r : ℕ} (R : L.Relations r), (⟨r, R⟩ : Σ k, L.Relations k) ∈ I.prog.usedRels →
            ∀ t : Fin r → M₁, RelMap R (e ∘ t) ↔ RelMap R t := by
          intro r R hR t
          have ht : t = fun _ ↦ x₁ := funext fun _ ↦ Subsingleton.elim _ _
          rw [ht]
          change RelMap R (fun _ ↦ x₀) ↔ RelMap R (fun _ ↦ x₁)
          have hR' : (⟨r, R⟩ : Σ k, L.Relations k) ∈ usedRelsFin := List.mem_toFinset.mpr hR
          rw [hSM_spec ⟨r, R⟩ hR', hM₁_spec ⟨r, R⟩ hR']
        let _ : Finite M₁ := @Finite.of_subsingleton M₁ hSub₁
        exact (@hisoK₂ (Bundled.of (c := L'.Structure) (I.Model M₁))
          (Bundled.of (c := L'.Structure) (I.Model M))
          (instFiniteDatalogUnionModel I M₁)
          (datalogModelEquivOfUsedRels I e he)).mp hM₁_K₂
    · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hSub
      simp [hSub, hnt]


end Papers.arxiv_2407_09097
