module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Eisenhofer, Michael Rawson, Laura
   Kovács, "Spanning Matrices via Satisfiability Solving", arXiv:2402.10610,
   https://arxiv.org/abs/2402.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10610.MatrixEncoding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Iterative Deepening via Unsat Core Refinement ($\mathcal{E}_U$, Section 5, `main.tex:442-508`)

This module formalizes Section 5 ("Iterative Deepening via Unsat Core Refinement",
`main.tex:442-508`) of Eisenhofer, Rawson, and Kovács, *Spanning Matrices via Satisfiability
Solving* (`arXiv:2402.10610`).

## Formalization Note (Literal Equation (9) Counterexample and Sharp Sentinel Repair)

In the literal equation `(9)` (`eq:matrixConnect2`, `main.tex:457`), the extra copy index
`k = μ(D) + 1` enters the disjunction as `S^{μ(D)+1}_D ∧ ⟨L ~ K⟩` subject to global unification
constraints on `⟨L ~ K⟩`. When two literals of the current representable matrix require distinct
copies of the same clause `D` with incompatible unifiers (e.g., the 2-clause EPR problem
`S = P(a) ∨ P(b)` (start) and `D = ∀ x. ¬P(x)` at initial multiplicity `μ(S) = 1, μ(D) = 0`),
forcing both literals onto the single extra copy `D^1` causes a unification clash even when all
`κ`-assumptions are omitted, yielding an empty unsatisfiable core `∅` despite the 3-clause
minimal spanning matrix `{S^1, D^1, D^2}`.

We formalize both:
1. A public counterexample theorem `literal_unsatCoreEncoding_empty_core_counterexample` for the
   literal equation `(9)`, and
2. The sharp repaired sentinel encoding `IsUnsatCoreModel`, in which the overflow selector
   `overflow D` (corresponding to `S^{μ(D)+1}_D`, guarded by temporary assumption
   `κ_D := ¬overflow D`) enters `(9)` and `F_L` in `(10)` without unification literals or outgoing
   connection obligations while retaining multiplicity monotonicity `overflow D → S^k_D` for
   `k < μ(D)`. Under this repair, soundness, the non-empty relevant unsat-core property, fair
   iterative-deepening completeness (Theorem 5), and EPR decidability (Theorem 6 in `EPR.lean`)
   all hold unconditionally.

## Main definitions

* `Papers.arxiv_2402_10610.initialMultiplicity`: initial clause multiplicities (`1` for start
  clauses, `0` otherwise, `main.tex:452`).
* `Papers.arxiv_2402_10610.IsLiteralUnsatCoreModel`, `ceProblem`: literal equation `(9)` encoding
  and its 2-clause EPR counterexample.
* `Papers.arxiv_2402_10610.MultLitOcc`, `UnsatCoreVar`, `IsUnsatCoreModel`: repaired sentinel
  encoding $\mathcal{E}_U(\mu)$ with temporary `κ`-assumptions `SatisfiesKappa`, `IsUnsatCore`,
  and `IsMinimalUnsatCore`.
* `Papers.arxiv_2402_10610.IsFairSchedule`: fairness criterion for unsat-core multiplicity
  refinement (`main.tex:474`).

## Main results

* `Papers.arxiv_2402_10610.literal_unsatCoreEncoding_empty_core_counterexample`: counterexample
  showing the literal equation `(9)` admits an empty unsat core on a provable EPR problem.
* `Papers.arxiv_2402_10610.unsatCoreEncoding_sound`: soundness of $\mathcal{E}_U(\mu)$ under `κ`.
* `Papers.arxiv_2402_10610.unsatCore_contains_missing`: every unsat core of $\mathcal{E}_U(\mu)$
  contains `κ_D` for some clause `D` whose multiplicity in a minimal spanning matrix exceeds `μ(D)`.
* `Papers.arxiv_2402_10610.unsatCore_fair_refinement_complete`: **Theorem (Completeness of
  $\mathcal{E}_U$)** (`main.tex:488-504`).
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w

variable {L : Language.{u, v}} {α : Type w}

/-! ### Multiplicity functions and fresh connectability -/

/-- Initial multiplicity assignment (`main.tex:452`): `1` for start clauses and `0` otherwise. -/
def initialMultiplicity (prob : FOProblem L α) (c : Fin prob.clauses.length) : ℕ :=
  if prob.isStart c then 1 else 0

/-- Two input clause literals `(c, pos)` and `(d, pos')` can be connected when freshly renamed
apart (`K ⋈ L` across fresh copies, `main.tex:162, 457`). -/
def CanConnectFresh (prob : FOProblem L α)
    (c : Fin prob.clauses.length) (pos : Fin (prob.clauses[c]).length)
    (d : Fin prob.clauses.length) (pos' : Fin (prob.clauses[d]).length) : Prop :=
  ∃ (σ₁ σ₂ : α → L.Term (α ⊕ α)),
    ((prob.clauses[c][pos]).subst σ₁).IsDual ((prob.clauses[d][pos']).subst σ₂)

/-- Characterization of `CanConnectFresh`. -/
theorem canConnectFresh_iff (prob : FOProblem L α)
    (c : Fin prob.clauses.length) (pos : Fin (prob.clauses[c]).length)
    (d : Fin prob.clauses.length) (pos' : Fin (prob.clauses[d]).length) :
    CanConnectFresh prob c pos d pos' ↔
      ∃ (σ₁ σ₂ : α → L.Term (α ⊕ α)),
        ((prob.clauses[c][pos]).subst σ₁).IsDual ((prob.clauses[d][pos']).subst σ₂) :=
  Iff.rfl

/-- Any dual pair of substituted literal occurrences in `prob` witnesses `CanConnectFresh`
between their underlying input clause literals. -/
theorem canConnectFresh_of_dual {β : Type*} {prob : FOProblem L α}
    {σ : prob.CopyVar → L.Term β} {u v : prob.LitOcc}
    (hdual : ((prob.occLiteral u).subst σ).IsDual ((prob.occLiteral v).subst σ)) :
    CanConnectFresh prob u.inst.1 u.pos v.inst.1 v.pos := by
  classical
  -- Map `β` into `L.Term (α ⊕ α)` via a constant map or injection; we actually only need a
  -- term-preserving homomorphism `β → L.Term (α ⊕ α)`! Wait: what if `α` is empty?
  -- If `α` is empty, `u` and `v` have no variables at all, so `σ` is not used!
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let g : β → L.Term (α ⊕ α) := fun _ ↦ Term.var (Sum.inl a₀)
    have hd' : (((prob.occLiteral u).subst σ).subst g).IsDual
        (((prob.occLiteral v).subst σ).subst g) := hdual.subst g
    rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
      Literal.subst_subst, Literal.subst_subst] at hd'
    exact ⟨fun x ↦ (σ (u.inst, x)).subst g, fun x ↦ (σ (v.inst, x)).subst g, hd'⟩
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
    let σ₁ : α → L.Term (α ⊕ α) := hEmpty.elim
    let σ₂ : α → L.Term (α ⊕ α) := hEmpty.elim
    refine ⟨σ₁, σ₂, ?_⟩
    have hterm_eq : ∀ (t₁ t₂ : L.Term α) (τ₁ τ₂ : α → L.Term β),
        t₁.subst τ₁ = t₂.subst τ₂ → t₁.subst σ₁ = t₂.subst σ₂ := by
      intro t₁
      induction t₁ with
      | var x => exact hEmpty.elim x
      | @func n₁ f₁ ts₁ ih =>
        intro t₂ τ₁ τ₂ heq
        cases t₂ with
        | var x => exact hEmpty.elim x
        | @func n₂ f₂ ts₂ =>
          simp only [Term.subst] at heq ⊢
          rcases Term.func.inj heq with ⟨rfl, hf, hts⟩
          rcases eq_of_heq hf with rfl
          have hts' := eq_of_heq hts
          congr 1
          funext i
          exact ih i (ts₂ i) τ₁ τ₂ (congrFun hts' i)
    rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff] at hdual
    rw [Literal.isDual_iff]
    rcases hdual with ⟨ha, hp⟩
    refine ⟨?_, by simpa using hp⟩
    rcases hu : prob.clauses[u.inst.1][u.pos] with ⟨pu, ⟨nu, ru, tsu⟩⟩
    rcases hv : prob.clauses[v.inst.1][v.pos] with ⟨pv, ⟨nv, rv, tsv⟩⟩
    simp only [hu, hv, Literal.subst_atom, Atom.subst_mk] at ha ⊢
    rcases Atom.mk.inj ha with ⟨rfl, hr, hts⟩
    rcases eq_of_heq hr with rfl
    have hts' := eq_of_heq hts
    congr 1
    funext i
    exact hterm_eq (tsu i) (tsv i) (fun x ↦ σ (u.inst, x)) (fun x ↦ σ (v.inst, x)) (congrFun hts' i)

/-! ### Bounded literal occurrences parameterized by per-clause multiplicity `μ` -/

/-- A literal occurrence whose copy index `copyIdx` is bounded by `μ clauseIdx`. -/
@[ext]
structure MultLitOcc (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ) : Type where
  /-- Input clause index. -/
  clauseIdx : Fin prob.clauses.length
  /-- Copy index strictly below `μ clauseIdx`. -/
  copyIdx : Fin (μ clauseIdx)
  /-- Literal position inside clause `clauseIdx`. -/
  pos : Fin (prob.clauses[clauseIdx]).length

namespace MultLitOcc

/-- Underlying clause instance `(clauseIdx, copyIdx.val)`. -/
def inst {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (u : MultLitOcc prob μ) : prob.ClauseInst :=
  (u.clauseIdx, u.copyIdx.val)

/-- Clause-instance projection of `MultLitOcc.inst`. -/
theorem inst_eq {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (u : MultLitOcc prob μ) :
    u.inst = (u.clauseIdx, u.copyIdx.val) := by
  simp [inst]

/-- Underlying unbounded literal occurrence. -/
def toLitOcc {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (u : MultLitOcc prob μ) : prob.LitOcc :=
  ⟨u.inst, u.pos⟩

/-- Expansion of `u.toLitOcc`. -/
theorem toLitOcc_eq {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (u : MultLitOcc prob μ) :
    u.toLitOcc = ⟨(u.clauseIdx, u.copyIdx.val), u.pos⟩ := by
  simp [toLitOcc, inst]

instance instDecidableEq (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ) :
    DecidableEq (MultLitOcc prob μ) := fun u v ↦ by
  cases u with
  | mk c₁ k₁ p₁ =>
    cases v with
    | mk c₂ k₂ p₂ =>
      by_cases hc : c₁ = c₂
      · subst hc
        exact decidable_of_iff (k₁ = k₂ ∧ p₁ = p₂) <| by simp
      · exact .isFalse (by intro h; cases h; exact hc rfl)

end MultLitOcc

/-! ### Part 1: Literal equation `(9)` (`main.tex:457`) and Counterexample -/

/-- Propositional SAT variables of the literal equation `(9)` (`main.tex:457`) encoding at
multiplicity `μ`: selectors `S^k_c` and connection atoms `⟨L ~ K⟩` for `k < μ c + 1`. -/
inductive LiteralUnsatCoreVar (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ) : Type where
  /-- Selector variable `S^k_c` (`0 ≤ k ≤ μ c`, with `k = μ c` guarded by `κ_c`). -/
  | sel (c : Fin prob.clauses.length) (k : Fin (μ c + 1))
  /-- Connection atom `⟨u ~ v⟩` between literal occurrences with `k ≤ μ c`. -/
  | conn (u v : MultLitOcc prob (fun c ↦ μ c + 1))

/-- Propositional model of the literal equation `(9)` encoding (`main.tex:457`) without `κ`
assumptions: requires `(6)` start clause, literal `(9)` (`S^k_D ∧ ⟨L ~ K⟩` up to `k = μ(D) + 1`),
and global unification consistency on all true `⟨L ~ K⟩` atoms. -/
structure IsLiteralUnsatCoreModel (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ)
    (val : LiteralUnsatCoreVar prob μ → Bool) : Prop where
  /-- Start clause constraint `(6)` (`eq:start:matrix`). -/
  start : ∃ c : Fin prob.clauses.length,
    prob.isStart c = true ∧ val (.sel c ⟨0, Nat.succ_pos _⟩) = true
  /-- Literal `(9)` (`eq:matrixConnect2`, `main.tex:457`): every literal of every selected real
  clause (`k < μ c`) connects via `S^k'_D ∧ ⟨L ~ K⟩` to some clause copy `k' < μ D + 1`. -/
  connect : ∀ (c : Fin prob.clauses.length) (k : Fin (μ c + 1))
    (pos : Fin (prob.clauses[c]).length),
    k.val < μ c → val (.sel c k) = true →
    ∃ (c' : Fin prob.clauses.length) (k' : Fin (μ c' + 1))
      (pos' : Fin (prob.clauses[c']).length),
      (c', k'.val) ≠ (c, k.val) ∧ val (.sel c' k') = true ∧
      (val (.conn ⟨c, k, pos⟩ ⟨c', k', pos'⟩) = true ∨
        val (.conn ⟨c', k', pos'⟩ ⟨c, k, pos⟩) = true)
  /-- Global unification consistency on all true `⟨L ~ K⟩` atoms. -/
  unifiable : ∃ σ : prob.CopyVar → L.Term prob.CopyVar,
    ∀ u v : MultLitOcc prob (fun c ↦ μ c + 1), val (.conn u v) = true →
      ((prob.occLiteral u.toLitOcc).subst σ).IsDual ((prob.occLiteral v.toLitOcc).subst σ)

/-- Concrete first-order EPR language for the literal equation `(9)` counterexample: two
constants `a, b`
(`Fin 2`) and one unary predicate `P` (`Unit`). -/
def CeLang : Language.{0, 0} where
  Functions
    | 0 => Fin 2
    | _ + 1 => PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

/-- Constant `a` in `CeLang`. -/
def ceConstA {β : Type*} : CeLang.Term β :=
  Constants.term (0 : Fin 2)

/-- Constant `b` in `CeLang`. -/
def ceConstB {β : Type*} : CeLang.Term β :=
  Constants.term (1 : Fin 2)

/-- Unary predicate literal `(pos, P(t))` in `CeLang`. -/
def ceLit {β : Type*} (pos : Bool) (t : CeLang.Term β) : Literal CeLang β :=
  ⟨pos, ⟨1, (), fun _ ↦ t⟩⟩

private theorem ceLit_subst_atom {β γ : Type*} (pos : Bool) (t : CeLang.Term β)
    (σ : β → CeLang.Term γ) :
    ((ceLit pos t).subst σ).atom = Atom.mk (L := CeLang) 1 () (fun _ ↦ t.subst σ) := by
  rw [Literal.subst_atom]
  exact Atom.subst_mk (L := CeLang) (n := 1) () (fun _ ↦ t) σ

private theorem ceLit_subst_pos {β γ : Type*} (pos : Bool) (t : CeLang.Term β)
    (σ : β → CeLang.Term γ) :
    ((ceLit pos t).subst σ).pos = pos := by
  rw [Literal.subst_pos]
  rfl

/-- Concrete 2-clause EPR problem witnessing the Case-1 discrepancy in literal equation `(9)`:
* Clause 0 (start): `S := P(a) ∨ P(b)`
* Clause 1 (non-start): `D := ∀ x. ¬P(x)` -/
def ceProblem : FOProblem CeLang ℕ where
  clauses :=
    [ [ceLit true ceConstA, ceLit true ceConstB],
      [ceLit false (Term.var 0)] ]
  isStart i := decide (i.val = 0)

/-- The non-start clause `{¬P(x)}` of `ceProblem` is first-order satisfiable (interpreting `P`
as identically `False`), so `ceProblem.StartAppropriate` holds. -/
theorem ceProblem_startAppropriate : ceProblem.StartAppropriate := by
  apply FOProblem.startAppropriate_of_nonStart_satisfiable
  rw [FOProblem.nonStartSatisfiable_iff]
  let str : CeLang.Structure PUnit :=
    { funMap := fun {n} f _ ↦ by
        cases n with
        | zero => exact PUnit.unit
        | succ _ => exact f.elim
      RelMap := fun {n} r _ ↦ False }
  refine ⟨PUnit, ⟨PUnit.unit⟩, str, fun i hi v ↦ ?_⟩
  have hiVal : i.val = 0 ∨ i.val = 1 := by
    have hlt : i.val < 2 := i.isLt
    omega
  rcases hiVal with h0 | h1
  · simp [ceProblem, h0] at hi
  · have hiEq : i = ⟨1, by decide⟩ := Fin.ext h1
    subst hiEq
    rw [Clause.realize_iff]
    refine ⟨ceLit false (Term.var 0), by simp [ceProblem], ?_⟩
    rw [Literal.realize_iff]
    simp only [ceLit, Bool.false_eq_true, ↓reduceIte, Atom.realize_iff]
    exact id

/-- The 3-clause matrix `{S^0, D^0, D^1}` is a minimal spanning matrix for `ceProblem`
(with `σ(D^0, 0) = a` and `σ(D^1, 0) = b`). -/
theorem ceProblem_minimalSpanning :
    ceProblem.IsMinimalSpanning ({(⟨0, by decide⟩, 0), (⟨1, by decide⟩, 0), (⟨1, by decide⟩, 1)} :
      ceProblem.ClauseMatrix) := by
  let c0 : Fin ceProblem.clauses.length := ⟨0, by decide⟩
  let c1 : Fin ceProblem.clauses.length := ⟨1, by decide⟩
  let M : ceProblem.ClauseMatrix := {(c0, 0), (c1, 0), (c1, 1)}
  have hlen0 : (ceProblem.clauses[c0]).length = 2 := rfl
  have hlen1 : (ceProblem.clauses[c1]).length = 1 := rfl
  let σ : ceProblem.CopyVar → CeLang.Term ceProblem.CopyVar := fun v ↦
    if v.1 = (c1, 0) then ceConstA else ceConstB
  let u0 : ceProblem.LitOcc := ⟨(c0, 0), ⟨0, by rw [hlen0]; omega⟩⟩
  let u1 : ceProblem.LitOcc := ⟨(c0, 0), ⟨1, by rw [hlen0]; omega⟩⟩
  let v0 : ceProblem.LitOcc := ⟨(c1, 0), ⟨0, by rw [hlen1]; omega⟩⟩
  let v1 : ceProblem.LitOcc := ⟨(c1, 1), ⟨0, by rw [hlen1]; omega⟩⟩
  let Con : Finset ceProblem.Connection := {(u0, v0), (u1, v1)}
  have hneAB : (ceConstA : CeLang.Term ceProblem.CopyVar) ≠ ceConstB := by
    intro heq
    simp only [ceConstA, ceConstB, Constants.term] at heq
    rcases Term.func.inj heq with ⟨_, hf, _⟩
    exact Fin.zero_ne_one (eq_of_heq hf)
  have hconstSubst : ∀ (k : Fin 2) (τ : ℕ → CeLang.Term ceProblem.CopyVar),
      (Constants.term (L := CeLang) k).subst τ = Constants.term k := by
    intro k τ
    simp only [Constants.term, Term.subst]
    congr 1
    funext i
    exact i.elim0
  have hspan : ceProblem.IsSpanning σ M Con := by
    rw [FOProblem.isSpanning_iff]
    refine ⟨?_, ?_⟩
    · rw [FOProblem.isValidConnSet_iff]
      intro e he
      simp only [Con, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · refine ⟨by simp [M, u0], by simp [M, v0],
          (fun h ↦ Nat.zero_ne_one (congrArg (fun x ↦ x.1.val) h)), ?_⟩
        rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff]
        have hlit0 : ∀ (i : Fin (ceProblem.clauses[c0]).length), i.val = 0 →
            ceProblem.clauses[c0][i] = ceLit true ceConstA := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
        have hlit1 : ∀ (i : Fin (ceProblem.clauses[c1]).length), i.val = 0 →
            ceProblem.clauses[c1][i] = ceLit false (Term.var 0) := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
        dsimp only [u0, v0]
        rw [hlit0 _ rfl, hlit1 _ rfl, ceLit_subst_atom, ceLit_subst_atom,
          ceLit_subst_pos, ceLit_subst_pos]
        simp only [Bool.not_false, and_true, Term.subst, σ, ↓reduceIte, ceConstA, hconstSubst]
      · refine ⟨by simp [M, u1], by simp [M, v1],
          (fun h ↦ Nat.zero_ne_one (congrArg (fun x ↦ x.1.val) h)), ?_⟩
        rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff]
        have hne10 : (c1, 1) ≠ (c1, 0) := fun h ↦ Nat.one_ne_zero (congrArg Prod.snd h)
        have hlit0 : ∀ (i : Fin (ceProblem.clauses[c0]).length), i.val = 1 →
            ceProblem.clauses[c0][i] = ceLit true ceConstB := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
        have hlit1 : ∀ (i : Fin (ceProblem.clauses[c1]).length), i.val = 0 →
            ceProblem.clauses[c1][i] = ceLit false (Term.var 0) := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
        dsimp only [u1, v1]
        rw [hlit0 _ rfl, hlit1 _ rfl, ceLit_subst_atom, ceLit_subst_atom,
          ceLit_subst_pos, ceLit_subst_pos]
        simp only [Bool.not_false, and_true, Term.subst, σ, hne10, ↓reduceIte, ceConstB,
          hconstSubst]
    · intro p
      rw [FOProblem.isClosedPath_iff]
      have h0M : (c0, 0) ∈ M := by simp [M]
      have h1M : (c1, 0) ∈ M := by simp [M]
      have h2M : (c1, 1) ∈ M := by simp [M]
      have hp0 : p (c0, 0) h0M = ⟨0, by rw [hlen0]; omega⟩ ∨
          p (c0, 0) h0M = ⟨1, by rw [hlen0]; omega⟩ := by
        have hlt : (p (c0, 0) h0M).val < 2 := lt_of_lt_of_eq (p (c0, 0) h0M).isLt hlen0
        have hv : (p (c0, 0) h0M).val = 0 ∨ (p (c0, 0) h0M).val = 1 := by omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hp1 : p (c1, 0) h1M = ⟨0, by rw [hlen1]; omega⟩ := Fin.ext (by
        have hlt : (p (c1, 0) h1M).val < 1 := lt_of_lt_of_eq (p (c1, 0) h1M).isLt hlen1
        dsimp only; omega)
      have hp2 : p (c1, 1) h2M = ⟨0, by rw [hlen1]; omega⟩ := Fin.ext (by
        have hlt : (p (c1, 1) h2M).val < 1 := lt_of_lt_of_eq (p (c1, 1) h2M).isLt hlen1
        dsimp only; omega)
      rcases hp0 with h | h
      · refine ⟨(c0, 0), h0M, (c1, 0), h1M,
          (fun h ↦ Nat.zero_ne_one (congrArg (fun x ↦ x.1.val) h)),
          (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
        rw [h, hp1]; exact Or.inl (by simp [Con, u0, v0])
      · refine ⟨(c0, 0), h0M, (c1, 1), h2M,
          (fun h ↦ Nat.zero_ne_one (congrArg (fun x ↦ x.1.val) h)),
          (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
        rw [h, hp2]; exact Or.inl (by simp [Con, u1, v1])
  rw [FOProblem.isMinimalSpanning_iff]
  refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, Con, hspan⟩, ?_⟩
  intro M' hsub hM'
  classical
  obtain ⟨σ', Con', hspan'⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hM'
  by_cases hc0 : (c0, 0) ∈ M'
  · have hmiss : (c1, 0) ∉ M' ∨ (c1, 1) ∉ M' := by
      by_contra hboth
      push Not at hboth
      have heq : M ⊆ M' := by
        intro x hx
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hc0
        · exact hboth.1
        · exact hboth.2
      exact hsub.ne (Finset.Subset.antisymm hsub.subset heq)
    have hcontra_at : ∀ d : ceProblem.ClauseInst, (∀ x ∈ M', x = (c0, 0) ∨ x = d) →
        d.1 = c1 → False := by
      intro d hall hd1
      let pos₀ : Fin (ceProblem.clauses[c0]).length :=
        if σ' (d, 0) = ceConstA then ⟨1, by rw [hlen0]; omega⟩ else ⟨0, by rw [hlen0]; omega⟩
      let p : ceProblem.MatrixPath M' := fun inst hinst ↦
        if hi : inst = (c0, 0) then hi ▸ pos₀
        else ⟨0, by
          rcases hall inst hinst with rfl | rfl
          · exact (hi rfl).elim
          · simp [hd1, ceProblem, c1]⟩
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp
          (((FOProblem.isSpanning_iff _ _ _ _).mp hspan').2 p)
      have hdual := (((FOProblem.isSpanning_iff _ _ _ _).mp hspan').1.connected_dual hconn).2.2.2
      have hpair : (x₁ = (c0, 0) ∧ x₂ = d) ∨ (x₁ = d ∧ x₂ = (c0, 0)) := by
        rcases hall x₁ hx₁ with rfl | rfl <;> rcases hall x₂ hx₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim
      have hcheck : ∀ (hxC : (c0, 0) ∈ M') (hxD : d ∈ M'),
          ¬ (((ceProblem.occLiteral ⟨(c0, 0), p (c0, 0) hxC⟩).subst σ').IsDual
            ((ceProblem.occLiteral ⟨d, p d hxD⟩).subst σ')) := by
        intro hxC hxD hd'
        have hpC : p (c0, 0) hxC = pos₀ := by simp [p]
        have hneD : d ≠ (c0, 0) := fun h ↦ by
          rw [h] at hd1; exact Nat.zero_ne_one (congrArg Fin.val hd1)
        have hpD_val : (p d hxD).val = 0 := by simp [p, hneD]
        rw [hpC, FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff] at hd'
        have hgetD : ceProblem.clauses[d.1][p d hxD] = ceLit false (Term.var 0) := by
          rcases d with ⟨dc, dk⟩
          dsimp only at hd1 hpD_val
          subst hd1
          have hpD : p (c1, dk) hxD = ⟨0, by rw [hlen1]; omega⟩ := Fin.ext hpD_val
          simp only [hpD]; rfl
        rw [hgetD] at hd'
        by_cases hA : σ' (d, 0) = ceConstA
        · have hpos : pos₀ = ⟨1, by rw [hlen0]; omega⟩ := by simp [pos₀, hA]
          have hlitB : ceProblem.clauses[c0][pos₀] = ceLit true ceConstB := by
            simp only [hpos]; rfl
          have hat := hd'.1
          dsimp only at hat
          rw [hlitB, ceLit_subst_atom, ceLit_subst_atom] at hat
          simp only [Term.subst, ceConstB, hconstSubst] at hat
          have harg : (ceConstB : CeLang.Term ceProblem.CopyVar) = σ' (d, 0) := by
            have := congrFun (eq_of_heq (Atom.mk.inj hat).2.2) ⟨0, Nat.zero_lt_one⟩
            simpa [ceConstB] using this
          exact hneAB (hA.symm.trans harg.symm)
        · have hpos : pos₀ = ⟨0, by rw [hlen0]; omega⟩ := by simp [pos₀, hA]
          have hlitA : ceProblem.clauses[c0][pos₀] = ceLit true ceConstA := by
            simp only [hpos]; rfl
          have hat := hd'.1
          dsimp only at hat
          rw [hlitA, ceLit_subst_atom, ceLit_subst_atom] at hat
          simp only [Term.subst, ceConstA, hconstSubst] at hat
          have harg : (ceConstA : CeLang.Term ceProblem.CopyVar) = σ' (d, 0) := by
            have := congrFun (eq_of_heq (Atom.mk.inj hat).2.2) ⟨0, Nat.zero_lt_one⟩
            simpa [ceConstA] using this
          exact hA harg.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcheck hx₁ hx₂ hdual
      · exact hcheck hx₂ hx₁ hdual.symm
    rcases hmiss with hm0 | hm1
    · refine hcontra_at (c1, 1) (fun x hx ↦ ?_) rfl
      have hxM := hsub.subset hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
      rcases hxM with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hm0 hx).elim
      · exact Or.inr rfl
    · refine hcontra_at (c1, 0) (fun x hx ↦ ?_) rfl
      have hxM := hsub.subset hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
      rcases hxM with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hm1 hx).elim
  · let p : ceProblem.MatrixPath M' := fun inst hinst ↦
      ⟨0, by
        have hxM := hsub.subset hinst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
        rcases hxM with rfl | rfl | rfl
        · exact (hc0 hinst).elim
        · simp [ceProblem]
        · simp [ceProblem]⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, _, hconn⟩ :=
      (FOProblem.isClosedPath_iff _ _ _ _).mp
        (((FOProblem.isSpanning_iff _ _ _ _).mp hspan').2 p)
    have hdual := (((FOProblem.isSpanning_iff _ _ _ _).mp hspan').1.connected_dual hconn).2.2.2
    have hneg : ∀ x (hx : x ∈ M'), ((ceProblem.occLiteral ⟨x, p x hx⟩).subst σ').pos = false := by
      intro x hx
      have hxM := hsub.subset hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
      rcases hxM with rfl | rfl | rfl
      · exact (hc0 hx).elim
      · rw [FOProblem.occLiteral_subst, Literal.subst_pos]; rfl
      · rw [FOProblem.occLiteral_subst, Literal.subst_pos]; rfl
    have hp := ((Literal.isDual_iff _ _).mp hdual).2
    rw [hneg x₁ hx₁, hneg x₂ hx₂] at hp
    simp at hp

/-- **Literal Equation `(9)` Counterexample (`main.tex:457, 475, 496-498`)**:
On the 2-clause EPR problem `ceProblem` (`S = P(a) ∨ P(b)` start, `D = ∀ x. ¬P(x)`), which is
start-appropriate and admits a minimal 3-clause spanning matrix `{S^0, D^0, D^1}`, the literal
equation `(9)` encoding at the initial multiplicity `μ₀(S) = 1, μ₀(D) = 0` is already
unsatisfiable **without any `κ` assumptions** (`Core = ∅`). -/
theorem literal_unsatCoreEncoding_empty_core_counterexample :
    ceProblem.StartAppropriate ∧
    (∃ M : ceProblem.ClauseMatrix, ceProblem.IsMinimalSpanning M) ∧
    (∀ val : LiteralUnsatCoreVar ceProblem (initialMultiplicity ceProblem) → Bool,
      ¬ IsLiteralUnsatCoreModel ceProblem (initialMultiplicity ceProblem) val) := by
  refine ⟨ceProblem_startAppropriate, ⟨_, ceProblem_minimalSpanning⟩, ?_⟩
  intro val hmod
  set μ₀ := initialMultiplicity ceProblem
  have hclLen : ceProblem.clauses.length = 2 := rfl
  set c0 : Fin ceProblem.clauses.length := ⟨0, by decide⟩
  set c1 : Fin ceProblem.clauses.length := ⟨1, by decide⟩
  obtain ⟨cS, hscS, hselS⟩ := hmod.start
  have hcS : cS = c0 := by
    have hv : cS.val = 0 ∨ cS.val = 1 := by have h := cS.isLt; omega
    rcases hv with h0 | h1
    · exact Fin.ext h0
    · simp [ceProblem, h1] at hscS
  subst hcS
  have hμ0 : μ₀ c0 = 1 := by simp [μ₀, initialMultiplicity, ceProblem, c0]
  have hμ1 : μ₀ c1 = 0 := by simp [μ₀, initialMultiplicity, ceProblem, c1]
  have h0lt : (⟨0, Nat.succ_pos _⟩ : Fin (μ₀ c0 + 1)).val < μ₀ c0 := by
    dsimp only; omega
  obtain ⟨σ, hσ⟩ := hmod.unifiable
  -- Literal 0 (`P(a)`) in `(c0, 0)` must connect to some literal in `(c', k') ≠ (c0, 0)`.
  obtain ⟨cA, kA, posA, _, _, hconnA⟩ :=
    hmod.connect c0 ⟨0, Nat.succ_pos _⟩ ⟨0, by decide⟩ h0lt hselS
  have hdualA : ((ceProblem.occLiteral ⟨(c0, 0), ⟨0, by decide⟩⟩).subst σ).IsDual
      ((ceProblem.occLiteral ⟨(cA, kA.val), posA⟩).subst σ) := by
    rcases hconnA with h | h
    · exact hσ _ _ h
    · exact (hσ _ _ h).symm
  -- Literal 1 (`P(b)`) in `(c0, 0)` must also connect to some literal in `(c', k') ≠ (c0, 0)`.
  obtain ⟨cB, kB, posB, _, _, hconnB⟩ :=
    hmod.connect c0 ⟨0, Nat.succ_pos _⟩ ⟨1, by decide⟩ h0lt hselS
  have hdualB : ((ceProblem.occLiteral ⟨(c0, 0), ⟨1, by decide⟩⟩).subst σ).IsDual
      ((ceProblem.occLiteral ⟨(cB, kB.val), posB⟩).subst σ) := by
    rcases hconnB with h | h
    · exact hσ _ _ h
    · exact (hσ _ _ h).symm
  -- Both `cA` and `cB` must be `c1` (since `c0` only has positive literals), and since `μ₀ c1 = 0`,
  -- both `kA.val` and `kB.val` MUST be `0`!
  have hcA : cA = c1 := by
    have hv : cA.val = 0 ∨ cA.val = 1 := by have h := cA.isLt; omega
    rcases hv with h0 | h1
    · exfalso
      have hcA0 : cA = c0 := Fin.ext h0
      subst hcA0
      have hp := ((Literal.isDual_iff _ _).mp hdualA).2
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
        Literal.subst_pos, Literal.subst_pos] at hp
      have hpv : posA.val = 0 ∨ posA.val = 1 := by
        have hlt : posA.val < 2 := posA.isLt; omega
      rcases hpv with h | h
      · have : posA = ⟨0, by decide⟩ := Fin.ext h; subst this; simp [ceProblem, c0, ceLit] at hp
      · have : posA = ⟨1, by decide⟩ := Fin.ext h; subst this; simp [ceProblem, c0, ceLit] at hp
    · exact Fin.ext h1
  have hcB : cB = c1 := by
    have hv : cB.val = 0 ∨ cB.val = 1 := by have h := cB.isLt; omega
    rcases hv with h0 | h1
    · exfalso
      have hcB0 : cB = c0 := Fin.ext h0
      subst hcB0
      have hp := ((Literal.isDual_iff _ _).mp hdualB).2
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
        Literal.subst_pos, Literal.subst_pos] at hp
      have hpv : posB.val = 0 ∨ posB.val = 1 := by
        have hlt : posB.val < 2 := posB.isLt; omega
      rcases hpv with h | h
      · have : posB = ⟨0, by decide⟩ := Fin.ext h; subst this; simp [ceProblem, c0, ceLit] at hp
      · have : posB = ⟨1, by decide⟩ := Fin.ext h; subst this; simp [ceProblem, c0, ceLit] at hp
    · exact Fin.ext h1
  subst hcA; subst hcB
  have hkA0 : kA.val = 0 := by
    have hlt : kA.val < μ₀ c1 + 1 := kA.isLt
    omega
  have hkB0 : kB.val = 0 := by
    have hlt : kB.val < μ₀ c1 + 1 := kB.isLt
    omega
  have hposA0 : posA = ⟨0, by decide⟩ := Fin.ext (by
    have hlt : posA.val < 1 := posA.isLt; omega)
  have hposB0 : posB = ⟨0, by decide⟩ := Fin.ext (by
    have hlt : posB.val < 1 := posB.isLt; omega)
  rw [hkA0, hposA0, FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff]
    at hdualA
  rw [hkB0, hposB0, FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff]
    at hdualB
  have hconstSubst : ∀ (k : Fin 2) (τ : ℕ → CeLang.Term ceProblem.CopyVar),
      (Constants.term (L := CeLang) k).subst τ = Constants.term k := by
    intro k τ
    simp only [Constants.term, Term.subst]
    congr 1
    funext i
    exact i.elim0
  have hAeq : (ceConstA : CeLang.Term ceProblem.CopyVar) = σ ((c1, 0), 0) := by
    have hat := hdualA.1
    dsimp only at hat
    have hlit0 : ∀ (i : Fin (ceProblem.clauses[c0]).length), i.val = 0 →
        ceProblem.clauses[c0][i] = ceLit true ceConstA := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
    have hlit1 : ∀ (i : Fin (ceProblem.clauses[c1]).length), i.val = 0 →
        ceProblem.clauses[c1][i] = ceLit false (Term.var 0) := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
    rw [hlit0 _ rfl, hlit1 _ rfl, ceLit_subst_atom, ceLit_subst_atom] at hat
    simp only [Term.subst, ceConstA, hconstSubst] at hat
    have := congrFun (eq_of_heq (Atom.mk.inj hat).2.2) ⟨0, Nat.zero_lt_one⟩
    simpa [ceConstA] using this
  have hBeq : (ceConstB : CeLang.Term ceProblem.CopyVar) = σ ((c1, 0), 0) := by
    have hat := hdualB.1
    dsimp only at hat
    have hlit0 : ∀ (i : Fin (ceProblem.clauses[c0]).length), i.val = 1 →
        ceProblem.clauses[c0][i] = ceLit true ceConstB := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
    have hlit1 : ∀ (i : Fin (ceProblem.clauses[c1]).length), i.val = 0 →
        ceProblem.clauses[c1][i] = ceLit false (Term.var 0) := fun ⟨_, _⟩ hi ↦ by subst hi; rfl
    rw [hlit0 _ rfl, hlit1 _ rfl, ceLit_subst_atom, ceLit_subst_atom] at hat
    simp only [Term.subst, ceConstB, hconstSubst] at hat
    have := congrFun (eq_of_heq (Atom.mk.inj hat).2.2) ⟨0, Nat.zero_lt_one⟩
    simpa [ceConstB] using this
  have hAB : (ceConstA : CeLang.Term ceProblem.CopyVar) = ceConstB := hAeq.trans hBeq.symm
  simp only [ceConstA, ceConstB, Constants.term] at hAB
  rcases Term.func.inj hAB with ⟨_, hf, _⟩
  exact Fin.zero_ne_one (eq_of_heq hf)

/-! ### Part 2: Sharp Repaired Sentinel Encoding $\mathcal{E}_U(\mu)$ -/

/-- Propositional SAT variables of the repaired unsat-core encoding $\mathcal{E}_U(\mu)$:
real selectors `sel c k` (`k < μ c`), overflow sentinels `overflow c` (representing `S^{μ(c)+1}_c`
and guarded by `κ_c := ¬overflow c`), and connection atoms `conn u v` between real copies. -/
inductive UnsatCoreVar (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ) : Type where
  /-- Real clause selector `S^k_c` for copy `k < μ c`. -/
  | sel (c : Fin prob.clauses.length) (k : Fin (μ c))
  /-- Overflow sentinel `S^{μ(c)+1}_c` indicating that clause `c` needs additional copies beyond
  `μ c`. -/
  | overflow (c : Fin prob.clauses.length)
  /-- Connection atom `⟨u ~ v⟩` between real literal occurrences `u, v` (`k < μ c`). -/
  | conn (u v : MultLitOcc prob μ)

/-- Real clause matrix selected by `val` at multiplicity `μ`. -/
def selectedRealMatrix {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (val : UnsatCoreVar prob μ → Bool) : prob.ClauseMatrix :=
  (Finset.univ.biUnion fun c : Fin prob.clauses.length ↦
    ((Finset.univ : Finset (Fin (μ c))).filter fun k ↦ val (.sel c k) = true).image
      fun k ↦ (c, k.val))

theorem mem_selectedRealMatrix_iff {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    {val : UnsatCoreVar prob μ → Bool} {c : Fin prob.clauses.length} {k : ℕ} :
    (c, k) ∈ selectedRealMatrix val ↔ ∃ hk : k < μ c, val (.sel c ⟨k, hk⟩) = true := by
  simp only [selectedRealMatrix, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨c', k', hval, rfl, rfl⟩
    exact ⟨k'.isLt, hval⟩
  · rintro ⟨hk, hval⟩
    exact ⟨c, ⟨k, hk⟩, hval, rfl, rfl⟩

/-- Real inter-clause connections selected by `val` at multiplicity `μ`. -/
noncomputable def selectedRealConns {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (val : UnsatCoreVar prob μ → Bool) : Finset prob.Connection := by
  classical
  let occs : Finset (MultLitOcc prob μ) :=
    Finset.univ.biUnion fun c : Fin prob.clauses.length ↦
      Finset.univ.biUnion fun k : Fin (μ c) ↦
        Finset.univ.image fun pos : Fin (prob.clauses[c]).length ↦ ⟨c, k, pos⟩
  exact ((occs ×ˢ occs).filter fun e ↦
    val (.conn e.1 e.2) = true ∧ e.1.inst ≠ e.2.inst ∧
      val (.sel e.1.clauseIdx e.1.copyIdx) = true ∧
      val (.sel e.2.clauseIdx e.2.copyIdx) = true).image
    fun e ↦ (e.1.toLitOcc, e.2.toLitOcc)

/-- Characterization of membership in `selectedRealConns`. -/
theorem mem_selectedRealConns_iff {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    {val : UnsatCoreVar prob μ → Bool} {e : prob.Connection} :
    e ∈ selectedRealConns val ↔
      ∃ u v : MultLitOcc prob μ,
        val (.conn u v) = true ∧ u.inst ≠ v.inst ∧
        val (.sel u.clauseIdx u.copyIdx) = true ∧
        val (.sel v.clauseIdx v.copyIdx) = true ∧
        (u.toLitOcc, v.toLitOcc) = e := by
  classical
  have hmem : ∀ w : MultLitOcc prob μ,
      w ∈ Finset.univ.biUnion (fun c : Fin prob.clauses.length ↦
        Finset.univ.biUnion fun k : Fin (μ c) ↦
          Finset.univ.image fun pos : Fin (prob.clauses[c]).length ↦
            (⟨c, k, pos⟩ : MultLitOcc prob μ)) := by
    intro w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨w.clauseIdx, w.copyIdx, w.pos, by cases w; rfl⟩
  simp only [selectedRealConns, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨_, hconn, hne, hu, hv⟩, rfl⟩
    exact ⟨u, v, hconn, hne, hu, hv, rfl⟩
  · rintro ⟨u, v, hconn, hne, hu, hv, rfl⟩
    exact ⟨u, v, ⟨⟨hmem u, hmem v⟩, hconn, hne, hu, hv⟩, rfl⟩

/-- Every real connection asserted by `val` between selected distinct clause copies belongs to
`selectedRealConns val`. -/
theorem mem_selectedRealConns_of_true {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    {val : UnsatCoreVar prob μ → Bool} {u v : MultLitOcc prob μ}
    (hconn : val (.conn u v) = true) (hne : u.inst ≠ v.inst)
    (hu : val (.sel u.clauseIdx u.copyIdx) = true)
    (hv : val (.sel v.clauseIdx v.copyIdx) = true) :
    (u.toLitOcc, v.toLitOcc) ∈ selectedRealConns val := by
  classical
  have hmem : ∀ w : MultLitOcc prob μ,
      w ∈ Finset.univ.biUnion (fun c : Fin prob.clauses.length ↦
        Finset.univ.biUnion fun k : Fin (μ c) ↦
          Finset.univ.image fun pos : Fin (prob.clauses[c]).length ↦
            (⟨c, k, pos⟩ : MultLitOcc prob μ)) := by
    intro w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨w.clauseIdx, w.copyIdx, w.pos, by cases w; rfl⟩
  simp only [selectedRealConns, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨(u, v), ⟨⟨hmem u, hmem v⟩, hconn, hne, hu, hv⟩, rfl⟩

/-- Propositional model of the repaired sentinel unsat-core encoding $\mathcal{E}_U(\mu)$
(Section 5, equations `(6)`, repaired `(9)`, repaired `(10)`, unification consistency, and
multiplicity-order sentinel monotonicity `overflow d → sel d k`). -/
structure IsUnsatCoreModel (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ)
    (val : UnsatCoreVar prob μ → Bool) : Prop where
  /-- Start clause constraint `(6)` (`eq:start:matrix`). -/
  start : ∃ (c : Fin prob.clauses.length) (h0 : 0 < μ c),
    prob.isStart c = true ∧ val (.sel c ⟨0, h0⟩) = true
  /-- Repaired connection propagation `(9)` (`eq:matrixConnect2`): every literal of every selected
  real clause connects either to another selected real clause or to a connectable clause `d` whose
  overflow sentinel `overflow d` is asserted. -/
  connect : ∀ (c : Fin prob.clauses.length) (k : Fin (μ c))
    (pos : Fin (prob.clauses[c]).length),
    val (.sel c k) = true →
    (∃ (c' : Fin prob.clauses.length) (k' : Fin (μ c'))
      (pos' : Fin (prob.clauses[c']).length),
      (c', k'.val) ≠ (c, k.val) ∧ val (.sel c' k') = true ∧
      (val (.conn ⟨c, k, pos⟩ ⟨c', k', pos'⟩) = true ∨
        val (.conn ⟨c', k', pos'⟩ ⟨c, k, pos⟩) = true)) ∨
    (∃ (d : Fin prob.clauses.length) (pos' : Fin (prob.clauses[d]).length),
      CanConnectFresh prob c pos d pos' ∧ val (.overflow d) = true)
  /-- Global unification consistency on all true real connection atoms. -/
  unifiable : ∃ σ : prob.CopyVar → L.Term prob.CopyVar,
    ∀ u v : MultLitOcc prob μ, val (.conn u v) = true →
      ((prob.occLiteral u.toLitOcc).subst σ).IsDual ((prob.occLiteral v.toLitOcc).subst σ)
  /-- Repaired open-path constraint `(10)` (`eq:openpath2`): every path `p` through the selected
  real matrix is either closed by `selectedRealConns val`, or contains a literal `L ∈ U` that
  can connect to a clause `d` whose overflow sentinel `overflow d` is asserted (`F_L`). -/
  openPath : ∀ p : prob.MatrixPath (selectedRealMatrix val),
    prob.IsClosedPath (selectedRealMatrix val) (selectedRealConns val) p ∨
    ∃ (inst : prob.ClauseInst) (hinst : inst ∈ selectedRealMatrix val)
      (d : Fin prob.clauses.length) (pos' : Fin (prob.clauses[d]).length),
      CanConnectFresh prob inst.1 (p inst hinst) d pos' ∧ val (.overflow d) = true
  /-- Multiplicity-order monotonicity for overflow sentinels (`S^{μ(d)+1}_d → S^k_d` for
  `k < μ(d)`): needed for EPR termination while preserved by every compact minimal matrix. -/
  overflowMono : ∀ (d : Fin prob.clauses.length) (k : Fin (μ d)),
    val (.overflow d) = true → val (.sel d k) = true

/-- A valuation satisfies the temporary assumptions `κ_c := ¬overflow c` for all `c ∈ core`. -/
def SatisfiesKappa {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    (core : Finset (Fin prob.clauses.length)) (val : UnsatCoreVar prob μ → Bool) : Prop :=
  ∀ c ∈ core, val (.overflow c) = false

/-- Characterization of `SatisfiesKappa`. -/
theorem satisfiesKappa_iff {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    {core : Finset (Fin prob.clauses.length)} {val : UnsatCoreVar prob μ → Bool} :
    SatisfiesKappa core val ↔ ∀ c ∈ core, val (.overflow c) = false :=
  Iff.rfl

/-- `core` is an unsatisfiable core of $\mathcal{E}_U(\mu)$ if no model of $\mathcal{E}_U(\mu)$
satisfies all assumptions `κ_c` for `c ∈ core`. -/
def IsUnsatCore (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ)
    (core : Finset (Fin prob.clauses.length)) : Prop :=
  ∀ val : UnsatCoreVar prob μ → Bool, IsUnsatCoreModel prob μ val → ¬ SatisfiesKappa core val

/-- Characterization of `IsUnsatCore`. -/
theorem isUnsatCore_iff (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ)
    (core : Finset (Fin prob.clauses.length)) :
    IsUnsatCore prob μ core ↔
      ∀ val : UnsatCoreVar prob μ → Bool,
        IsUnsatCoreModel prob μ val → ¬ SatisfiesKappa core val :=
  Iff.rfl

/-- `core` is a minimal unsatisfiable core of $\mathcal{E}_U(\mu)$. -/
def IsMinimalUnsatCore (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ)
    (core : Finset (Fin prob.clauses.length)) : Prop :=
  IsUnsatCore prob μ core ∧ ∀ core' ⊂ core, ¬ IsUnsatCore prob μ core'

/-- Characterization of `IsMinimalUnsatCore`. -/
theorem isMinimalUnsatCore_iff (prob : FOProblem L α) (μ : Fin prob.clauses.length → ℕ)
    (core : Finset (Fin prob.clauses.length)) :
    IsMinimalUnsatCore prob μ core ↔
      IsUnsatCore prob μ core ∧ ∀ core' ⊂ core, ¬ IsUnsatCore prob μ core' :=
  Iff.rfl

/-! ### Soundness and Completeness of $\mathcal{E}_U(\mu)$ (Theorem 5, `main.tex:488-504`) -/

/-- **Soundness of $\mathcal{E}_U(\mu)$** (`main.tex:487`): every model of $\mathcal{E}_U(\mu)$
satisfying all temporary assumptions `κ_c` (`SatisfiesKappa Finset.univ val`) represents a fully
connected spanning matrix containing a start clause. -/
theorem unsatCoreEncoding_sound {prob : FOProblem L α} {μ : Fin prob.clauses.length → ℕ}
    {val : UnsatCoreVar prob μ → Bool} (hmod : IsUnsatCoreModel prob μ val)
    (hkappa : SatisfiesKappa Finset.univ val) :
    prob.HasSpanningConnections (selectedRealMatrix val) ∧
      prob.IsFullyConnected (selectedRealMatrix val) (selectedRealConns val) ∧
      prob.ContainsStart (selectedRealMatrix val) := by
  obtain ⟨σ, hσ⟩ := hmod.unifiable
  have hvalid : prob.IsValidConnSet σ (selectedRealMatrix val) (selectedRealConns val) := by
    rw [FOProblem.isValidConnSet_iff]
    intro e he
    simp only [selectedRealConns, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at he
    obtain ⟨⟨u, v⟩, ⟨_, hconn, hne, hu, hv⟩, rfl⟩ := he
    refine ⟨mem_selectedRealMatrix_iff.mpr ⟨u.copyIdx.isLt, hu⟩,
      mem_selectedRealMatrix_iff.mpr ⟨v.copyIdx.isLt, hv⟩, hne, hσ u v hconn⟩
  have hspan : prob.IsSpanning σ (selectedRealMatrix val) (selectedRealConns val) := by
    rw [FOProblem.isSpanning_iff]
    refine ⟨hvalid, fun p ↦ ?_⟩
    rcases hmod.openPath p with hcl | ⟨_, _, d, _, _, hov⟩
    · exact hcl
    · have hfalse := hkappa d (Finset.mem_univ d)
      simp [hfalse] at hov
  have hfc : prob.IsFullyConnected (selectedRealMatrix val) (selectedRealConns val) := by
    rw [FOProblem.isFullyConnected_iff]
    intro inst hinst pos
    obtain ⟨hk, hsel⟩ := mem_selectedRealMatrix_iff.mp hinst
    rcases hmod.connect inst.1 ⟨inst.2, hk⟩ pos hsel with
      ⟨c', k', pos', hne', hsel', hconn'⟩ | ⟨d, _, _, hov⟩
    · refine ⟨(c', k'.val), mem_selectedRealMatrix_iff.mpr ⟨k'.isLt, hsel'⟩, hne', pos',
        (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
      rcases hconn' with h | h
      · exact Or.inl (mem_selectedRealConns_of_true h hne'.symm hsel hsel')
      · exact Or.inr (mem_selectedRealConns_of_true h hne' hsel' hsel)
    · have hfalse := hkappa d (Finset.mem_univ d)
      simp [hfalse] at hov
  have hstart : prob.ContainsStart (selectedRealMatrix val) := by
    rw [FOProblem.containsStart_iff]
    obtain ⟨c, h0, hsc, hsel⟩ := hmod.start
    exact ⟨(c, 0), mem_selectedRealMatrix_iff.mpr ⟨h0, hsel⟩, hsc⟩
  exact ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, selectedRealConns val, hspan⟩,
    hfc, hstart⟩

/-- **First-order soundness of $\mathcal{E}_U(\mu)$**: any model of $\mathcal{E}_U(\mu)$
satisfying all temporary assumptions `κ_c` certifies first-order unsatisfiability of `prob`. -/
theorem unsatCoreEncoding_unsat_firstOrder {prob : FOProblem L α}
    {μ : Fin prob.clauses.length → ℕ} {val : UnsatCoreVar prob μ → Bool}
    (hmod : IsUnsatCoreModel prob μ val) (hkappa : SatisfiesKappa Finset.univ val) :
    ¬ prob.Satisfiable :=
  prob.hasSpanningConnections_unsat_firstOrder (unsatCoreEncoding_sound hmod hkappa).1

/-- **Exact model construction when `μ` permits `M`**: if `M` is minimal spanning, contains a
start clause, and `∀ c, clauseCount M c ≤ μ c`, then $\mathcal{E}_U(\mu)$ has a model satisfying
all `κ`-assumptions. -/
theorem unsatCoreEncoding_model_of_permits {prob : FOProblem L α}
    {μ : Fin prob.clauses.length → ℕ} {M : prob.ClauseMatrix}
    (hmin : prob.IsMinimalSpanning M) (hstart : prob.ContainsStart M)
    (hperm : ∀ c : Fin prob.clauses.length, clauseCount M c ≤ μ c) :
    ∃ val : UnsatCoreVar prob μ → Bool,
      IsUnsatCoreModel prob μ val ∧ SatisfiesKappa Finset.univ val := by
  classical
  obtain ⟨σ₀, Con₀, hspan₀⟩ :=
    (FOProblem.hasSpanningConnections_iff _ _).mp ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
  have hfc₀ := fullyConnected_of_minimalSpanning hmin hspan₀
  obtain ⟨σ, hspan, _, hfcImp⟩ := reindex_spanning hspan₀ (compactRank M) (compactRank_injOn M)
  rw [← compactMatrix_eq_image] at hspan hfcImp
  have hfc := hfcImp hfc₀
  set Mc := compactMatrix M
  set Con := Con₀.image (fun e ↦ (reindexOcc (compactRank M) e.1, reindexOcc (compactRank M) e.2))
  have hlt : ∀ inst ∈ Mc, inst.2 < μ inst.1 := fun inst hinst ↦
    lt_of_lt_of_le (mem_compactMatrix_iff.mp hinst) (hperm inst.1)
  let val : UnsatCoreVar prob μ → Bool := fun
    | .sel c k => decide ((c, k.val) ∈ Mc)
    | .overflow _ => false
    | .conn u v => decide (prob.Connected Con u.toLitOcc v.toLitOcc)
  have hselEq : selectedRealMatrix val = Mc := by
    ext ⟨c, k⟩
    rw [mem_selectedRealMatrix_iff]
    constructor
    · rintro ⟨hk, hv⟩; simpa [val] using hv
    · intro hM; exact ⟨hlt (c, k) hM, by simp [val, hM]⟩
  have hspan' := (FOProblem.isSpanning_iff _ _ _ _).mp hspan
  have hfc' := (FOProblem.isFullyConnected_iff _ _ _).mp hfc
  have hstart' := (FOProblem.containsStart_iff _ _).mp hstart
  refine ⟨val, ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ ↦ rfl⟩
  · obtain ⟨inst, hinstM, hsc⟩ := hstart'
    have hpos : 0 < clauseCount M inst.1 :=
      lt_of_le_of_lt (Nat.zero_le _) (compactRank_lt_clauseCount hinstM)
    have h0lt : 0 < μ inst.1 := lt_of_lt_of_le hpos (hperm inst.1)
    have hc0Mc : (inst.1, 0) ∈ Mc := mem_compactMatrix_iff.mpr hpos
    exact ⟨inst.1, h0lt, hsc, by simp [val, hc0Mc]⟩
  · intro c k pos hsel
    have hckMc : (c, k.val) ∈ Mc := by simpa [val] using hsel
    obtain ⟨inst', hinst'Mc, hne, pos', hconn⟩ := hfc' (c, k.val) hckMc pos
    refine Or.inl ⟨inst'.1, ⟨inst'.2, hlt inst' hinst'Mc⟩, pos', hne,
      by simp [val, hinst'Mc], Or.inl ?_⟩
    simp only [val, decide_eq_true_eq]
    exact hconn
  · refine ⟨σ, fun u v hconn ↦ ?_⟩
    have hc : prob.Connected Con u.toLitOcc v.toLitOcc := by simpa [val] using hconn
    exact (hspan'.1.connected_dual hc).2.2.2
  · intro p
    refine Or.inl ?_
    rw [FOProblem.isClosedPath_iff]
    let pMc : prob.MatrixPath Mc := fun c hc ↦ p c (hselEq.symm ▸ hc)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan'.2 pMc)
    refine ⟨c₁, hselEq.symm ▸ h₁, c₂, hselEq.symm ▸ h₂, hne,
      (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
    let u : MultLitOcc prob μ := ⟨c₁.1, ⟨c₁.2, hlt c₁ h₁⟩, pMc c₁ h₁⟩
    let v : MultLitOcc prob μ := ⟨c₂.1, ⟨c₂.2, hlt c₂ h₂⟩, pMc c₂ h₂⟩
    exact Or.inl (mem_selectedRealConns_of_true (u := u) (v := v)
      (by
        simp only [val, u, v, MultLitOcc.toLitOcc, MultLitOcc.inst]
        exact decide_eq_true hconn)
      hne (by simp [val, u, h₁]) (by simp [val, v, h₂]))
  · intro d k hov; simp [val] at hov

/-- **Key Unsat-Core Lemma (`main.tex:492-502`)**:
Suppose `M` is minimal spanning and contains a start clause, `μ` gives every start clause
multiplicity `≥ 1`, and `μ` does not yet permit `M` (`∃ d, μ d < clauseCount M d`).
Then **every** unsatisfiable core `core` of $\mathcal{E}_U(\mu)$ contains some clause `d ∈ core`
with `μ d < clauseCount M d` (in particular `core` is nonempty). -/
theorem unsatCore_contains_missing {prob : FOProblem L α}
    {μ : Fin prob.clauses.length → ℕ} {M : prob.ClauseMatrix}
    (hmin : prob.IsMinimalSpanning M) (hstart : prob.ContainsStart M)
    (hμStart : ∀ c : Fin prob.clauses.length, prob.isStart c = true → 1 ≤ μ c)
    (hnotPerm : ∃ d : Fin prob.clauses.length, μ d < clauseCount M d)
    {core : Finset (Fin prob.clauses.length)} (hcore : IsUnsatCore prob μ core) :
    ∃ d ∈ core, μ d < clauseCount M d := by
  classical
  by_contra hno
  push Not at hno
  -- Compact `M` to `Mc` so `(c, k) ∈ Mc ↔ k < clauseCount M c`.
  obtain ⟨σ₀, Con₀, hspan₀⟩ :=
    (FOProblem.hasSpanningConnections_iff _ _).mp ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
  have hfc₀ := fullyConnected_of_minimalSpanning hmin hspan₀
  obtain ⟨σ, hspan, _, hfcImp⟩ := reindex_spanning hspan₀ (compactRank M) (compactRank_injOn M)
  rw [← compactMatrix_eq_image] at hspan hfcImp
  have hfc := hfcImp hfc₀
  set Mc := compactMatrix M
  set Con := Con₀.image (fun e ↦ (reindexOcc (compactRank M) e.1, reindexOcc (compactRank M) e.2))
  -- Also `Mc` is minimal spanning!
  have hminMc : prob.IsMinimalSpanning Mc := by
    rw [FOProblem.isMinimalSpanning_iff]
    refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, Con, hspan⟩, fun B hBsub hBspan ↦ ?_⟩
    -- Pull `B ⊂ Mc` back to a strict subset `A ⊂ M` via the inverse of `compactRank M`!
    obtain ⟨σB, ConB, hspanB⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hBspan
    let invCopy (inst : prob.ClauseInst) : ℕ :=
      if h : ∃ orig ∈ M, reindexInst (compactRank M) orig = inst then
        (Classical.choose h).2
      else 0
    have hinv_eq : ∀ orig ∈ M,
        reindexInst invCopy (reindexInst (compactRank M) orig) = orig := by
      intro orig horig
      have hex : ∃ o ∈ M, reindexInst (compactRank M) o = reindexInst (compactRank M) orig :=
        ⟨orig, horig, rfl⟩
      rw [reindexInst_eq_pair, reindexInst_eq_pair]
      simp only [invCopy, ← reindexInst_eq_pair, hex, ↓reduceDIte]
      have hch := Classical.choose_spec hex
      have heq : Classical.choose hex = orig := compactRank_injOn M hch.1 horig hch.2
      rw [heq]
    have hB_img : ∀ b ∈ B, ∃ orig ∈ M, reindexInst (compactRank M) orig = b := fun b hb ↦ by
      have hbMc := hBsub.subset hb
      rw [show Mc = M.image (reindexInst (compactRank M)) from compactMatrix_eq_image M] at hbMc
      simpa only [Finset.mem_image] using hbMc
    have hinjInv : Set.InjOn (reindexInst invCopy) (B : Set prob.ClauseInst) := by
      intro b₁ hb₁ b₂ hb₂ heq
      obtain ⟨o₁, ho₁, rfl⟩ := hB_img b₁ hb₁
      obtain ⟨o₂, ho₂, rfl⟩ := hB_img b₂ hb₂
      rw [hinv_eq o₁ ho₁, hinv_eq o₂ ho₂] at heq
      rw [heq]
    obtain ⟨σA, hspanA, _, _⟩ := reindex_spanning hspanB invCopy hinjInv
    let A := B.image (reindexInst invCopy)
    have hAsub : A ⊂ M := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [A, Finset.mem_image] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        obtain ⟨o, ho, rfl⟩ := hB_img b hb
        rwa [hinv_eq o ho]
      · intro hAM
        have hcard : B.card = M.card := by
          rw [← Finset.card_image_of_injOn hinjInv]
          exact congrArg Finset.card hAM
        have hlt := Finset.card_lt_card hBsub
        rw [card_compactMatrix] at hlt
        omega
    exact ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).2 A hAsub
      ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σA, _, hspanA⟩)
  -- Maximal subset `M' ⊂ Mc` representable at `μ`: `M' = { (c, k) ∈ Mc | k < μ c }`.
  let M' : prob.ClauseMatrix := Mc.filter fun inst ↦ inst.2 < μ inst.1
  -- Construct a model `val` of `IsUnsatCoreModel prob μ` that ALSO satisfies `SatisfiesKappa core`!
  let val : UnsatCoreVar prob μ → Bool := fun
    | .sel c k => decide ((c, k.val) ∈ M')
    | .overflow d => decide (μ d < clauseCount M d)
    | .conn u v => decide (prob.Connected Con u.toLitOcc v.toLitOcc)
  have hselEq : selectedRealMatrix val = M' := by
    ext ⟨c, k⟩
    rw [mem_selectedRealMatrix_iff]
    constructor
    · rintro ⟨hk, hv⟩; simpa [val] using hv
    · intro hM'
      have hk : k < μ c := (Finset.mem_filter.mp hM').2
      exact ⟨hk, by simp [val, hM']⟩
  have hkappa : SatisfiesKappa core val := by
    intro c hc
    have hle := hno c hc
    simp [val, Nat.not_lt.mpr hle]
  -- Prove `IsUnsatCoreModel prob μ val` to contradict `hcore`!
  have hspan' := (FOProblem.isSpanning_iff _ _ _ _).mp hspan
  have hfc' := (FOProblem.isFullyConnected_iff _ _ _).mp hfc
  have hstart' := (FOProblem.containsStart_iff _ _).mp hstart
  have hmod : IsUnsatCoreModel prob μ val := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Start clause `(6)`
      obtain ⟨inst, hinstM, hsc⟩ := hstart'
      have hpos : 0 < clauseCount M inst.1 :=
        lt_of_le_of_lt (Nat.zero_le _) (compactRank_lt_clauseCount hinstM)
      have h0lt : 0 < μ inst.1 := lt_of_lt_of_le Nat.zero_lt_one (hμStart inst.1 hsc)
      have hc0M' : (inst.1, 0) ∈ M' :=
        Finset.mem_filter.mpr ⟨mem_compactMatrix_iff.mpr hpos, h0lt⟩
      exact ⟨inst.1, h0lt, hsc, by simp [val, hc0M']⟩
    · -- Repaired `(9)` (`eq:matrixConnect2`)
      intro c k pos hsel
      have hckM' : (c, k.val) ∈ M' := by simpa [val] using hsel
      have hckMc : (c, k.val) ∈ Mc := (Finset.mem_filter.mp hckM').1
      obtain ⟨inst', hinst'Mc, hne, pos', hconn⟩ := hfc' (c, k.val) hckMc pos
      by_cases hlt' : inst'.2 < μ inst'.1
      · have hinst'M' : inst' ∈ M' := Finset.mem_filter.mpr ⟨hinst'Mc, hlt'⟩
        refine Or.inl ⟨inst'.1, ⟨inst'.2, hlt'⟩, pos', hne,
          by simp [val, hinst'M'], Or.inl ?_⟩
        simp only [val, decide_eq_true_eq]
        exact hconn
      · have hltCnt : inst'.2 < clauseCount M inst'.1 := mem_compactMatrix_iff.mp hinst'Mc
        have hmiss : μ inst'.1 < clauseCount M inst'.1 := by omega
        have hdual := (hspan'.1.connected_dual hconn).2.2.2
        exact Or.inr ⟨inst'.1, pos', canConnectFresh_of_dual hdual, by simp [val, hmiss]⟩
    · -- Unification consistency
      refine ⟨σ, fun u v hconn ↦ ?_⟩
      have hc : prob.Connected Con u.toLitOcc v.toLitOcc := by simpa [val] using hconn
      exact (hspan'.1.connected_dual hc).2.2.2
    · -- Repaired `(10)` (`eq:openpath2`)
      intro p
      by_cases hcl : prob.IsClosedPath (selectedRealMatrix val) (selectedRealConns val) p
      · exact Or.inl hcl
      · -- `p` is an open path through `M' = selectedRealMatrix val`!
        -- `Mc \ M'` is a strict subset of `Mc` (as `M'` contains a start clause `(s, 0)`),
        -- hence NOT spanned by minimality of `Mc`, so `Mc \ M'` has an open path `q`.
        let Mrem : prob.ClauseMatrix := Mc \ M'
        obtain ⟨instS, hinstSM, hscS⟩ := hstart'
        have hposS : 0 < clauseCount M instS.1 :=
          lt_of_le_of_lt (Nat.zero_le _) (compactRank_lt_clauseCount hinstSM)
        have h0ltS : 0 < μ instS.1 := lt_of_lt_of_le Nat.zero_lt_one (hμStart instS.1 hscS)
        have hc0Mc : (instS.1, 0) ∈ Mc := mem_compactMatrix_iff.mpr hposS
        have hc0M' : (instS.1, 0) ∈ M' := Finset.mem_filter.mpr ⟨hc0Mc, h0ltS⟩
        have hremSub : Mrem ⊂ Mc := by
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨(instS.1, 0), hc0Mc, by simp [hc0M']⟩
        have hremNotSpan : ¬ prob.IsSpanning σ Mrem (prob.restrictConns Mrem Con) :=
          fun h ↦ ((FOProblem.isMinimalSpanning_iff _ _).mp hminMc).2 Mrem hremSub
            ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, _, h⟩)
        have hopenRem : ∃ q : prob.MatrixPath Mrem,
            prob.IsOpenPath Mrem (prob.restrictConns Mrem Con) q := by
          by_contra hall
          push Not at hall
          exact hremNotSpan ((FOProblem.isSpanning_iff _ _ _ _).mpr
            ⟨prob.isValidConnSet_restrict hspan'.1, fun q ↦ by
              have hq := hall q
              rw [FOProblem.isOpenPath_iff, not_not] at hq
              exact hq⟩)
        obtain ⟨q, hqOpen⟩ := hopenRem
        -- Combine `p` on `M'` and `q` on `Mc \ M'` into a path `pq` through `Mc`!
        let pq : prob.MatrixPath Mc := fun inst hinst ↦
          if hm : inst ∈ M' then p inst (hselEq.symm ▸ hm)
          else q inst (Finset.mem_sdiff.mpr ⟨hinst, hm⟩)
        obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ :=
          (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan'.2 pq)
        by_cases hc₁ : c₁ ∈ M'
        · by_cases hc₂ : c₂ ∈ M'
          · -- Contradicts `hcl` (`p` is open)!
            exfalso
            apply hcl
            rw [FOProblem.isClosedPath_iff]
            have hp₁ : pq c₁ h₁ = p c₁ (hselEq.symm ▸ hc₁) := by simp [pq, hc₁]
            have hp₂ : pq c₂ h₂ = p c₂ (hselEq.symm ▸ hc₂) := by simp [pq, hc₂]
            rw [hp₁, hp₂] at hconn
            have hk₁ : c₁.2 < μ c₁.1 := (Finset.mem_filter.mp hc₁).2
            have hk₂ : c₂.2 < μ c₂.1 := (Finset.mem_filter.mp hc₂).2
            let u : MultLitOcc prob μ := ⟨c₁.1, ⟨c₁.2, hk₁⟩, p c₁ (hselEq.symm ▸ hc₁)⟩
            let v : MultLitOcc prob μ := ⟨c₂.1, ⟨c₂.2, hk₂⟩, p c₂ (hselEq.symm ▸ hc₂)⟩
            exact ⟨c₁, hselEq.symm ▸ hc₁, c₂, hselEq.symm ▸ hc₂, hne,
              (FOProblem.connected_iff _ _ _ _).mpr (Or.inl (mem_selectedRealConns_of_true
                (u := u) (v := v)
                (by
                  simp only [val, u, v, MultLitOcc.toLitOcc, MultLitOcc.inst]
                  exact decide_eq_true hconn)
                hne (by simp [val, u, hc₁]) (by simp [val, v, hc₂])))⟩
          · -- `c₁ ∈ M'` and `c₂ ∈ Mc \ M'` -> `μ c₂.1 < clauseCount M c₂.1` and `F_L` holds!
            have hp₁ : pq c₁ h₁ = p c₁ (hselEq.symm ▸ hc₁) := by simp [pq, hc₁]
            rw [hp₁] at hconn
            have hge₂ : ¬ c₂.2 < μ c₂.1 := fun hlt ↦ hc₂ (Finset.mem_filter.mpr ⟨h₂, hlt⟩)
            have hcnt₂ : c₂.2 < clauseCount M c₂.1 := mem_compactMatrix_iff.mp h₂
            have hmiss₂ : μ c₂.1 < clauseCount M c₂.1 := by omega
            have hdual := (hspan'.1.connected_dual hconn).2.2.2
            exact Or.inr ⟨c₁, hselEq.symm ▸ hc₁, c₂.1, pq c₂ h₂,
              canConnectFresh_of_dual hdual, by simp [val, hmiss₂]⟩
        · by_cases hc₂ : c₂ ∈ M'
          · -- Symmetric: `c₂ ∈ M'` and `c₁ ∈ Mc \ M'`.
            have hp₂ : pq c₂ h₂ = p c₂ (hselEq.symm ▸ hc₂) := by simp [pq, hc₂]
            rw [hp₂] at hconn
            have hge₁ : ¬ c₁.2 < μ c₁.1 := fun hlt ↦ hc₁ (Finset.mem_filter.mpr ⟨h₁, hlt⟩)
            have hcnt₁ : c₁.2 < clauseCount M c₁.1 := mem_compactMatrix_iff.mp h₁
            have hmiss₁ : μ c₁.1 < clauseCount M c₁.1 := by omega
            have hdual := (hspan'.1.connected_dual hconn.symm).2.2.2
            exact Or.inr ⟨c₂, hselEq.symm ▸ hc₂, c₁.1, pq c₁ h₁,
              canConnectFresh_of_dual hdual, by simp [val, hmiss₁]⟩
          · -- Both `c₁, c₂ ∈ Mc \ M'` -> contradicts `hqOpen`!
            exfalso
            have h₁' : c₁ ∈ Mrem := Finset.mem_sdiff.mpr ⟨h₁, hc₁⟩
            have h₂' : c₂ ∈ Mrem := Finset.mem_sdiff.mpr ⟨h₂, hc₂⟩
            have hp₁ : pq c₁ h₁ = q c₁ h₁' := by simp [pq, hc₁]
            have hp₂ : pq c₂ h₂ = q c₂ h₂' := by simp [pq, hc₂]
            rw [hp₁, hp₂] at hconn
            apply (FOProblem.isOpenPath_iff _ _ _ _).mp hqOpen
            rw [FOProblem.isClosedPath_iff]
            refine ⟨c₁, h₁', c₂, h₂', hne, ?_⟩
            rw [FOProblem.connected_restrictConns_iff]
            exact ⟨hconn, h₁', h₂'⟩
    · -- Sentinel monotonicity: if `μ d < clauseCount M d`, then all `k < μ d` are in `M'`!
      intro d k hov
      have hmiss : μ d < clauseCount M d := by simpa [val] using hov
      have hmemM' : (d, k.val) ∈ M' :=
        Finset.mem_filter.mpr ⟨mem_compactMatrix_iff.mpr (lt_trans k.isLt hmiss), k.isLt⟩
      simp [val, hmemM']
  exact hcore val hmod hkappa

/-! ### Fair Unsat-Core Refinement Loop and Theorem 5 (`main.tex:488-504`) -/

/-- A refinement schedule for iterative deepening over $\mathcal{E}_U$: given a current multiplicity
`μ` and an unsat core `core`, produces the next multiplicity `next μ core` monotonically. -/
structure RefinementSchedule (prob : FOProblem L α) : Type where
  /-- Sequence of multiplicities `μ_t` starting from `initialMultiplicity prob`. -/
  mult : ℕ → Fin prob.clauses.length → ℕ
  /-- Sequence of unsat cores `core_t` extracted when step `t` is unsatisfiable. -/
  core : ℕ → Finset (Fin prob.clauses.length)
  /-- Starts from `initialMultiplicity prob` (`main.tex:452`). -/
  init : mult 0 = initialMultiplicity prob
  /-- Multiplicity is monotonically non-decreasing (`main.tex:453`). -/
  mono : ∀ t c, mult t c ≤ mult (t + 1) c
  /-- **Fairness** (`main.tex:474`): every clause appearing infinitely often in the extracted unsat
  cores has its multiplicity incremented infinitely often. -/
  fair : ∀ c : Fin prob.clauses.length,
    (∀ N : ℕ, ∃ t ≥ N, c ∈ core t) →
    (∀ N : ℕ, ∃ t ≥ N, mult t c < mult (t + 1) c)

/-- **Theorem (Completeness of $\mathcal{E}_U$)** (`main.tex:488-504`):
Under the standing assumption `StartAppropriate prob` (`main.tex:163`), if a matrix `M` with a
spanning set of connections exists, then any fair unsat-core refinement schedule reaches a step `t`
at which $\mathcal{E}_U(\mu_t)$ admits a propositional model satisfying all `κ`-assumptions
(representing a spanning matrix). -/
theorem unsatCore_fair_refinement_complete {prob : FOProblem L α}
    (hstartApp : prob.StartAppropriate) {M : prob.ClauseMatrix}
    (hspan : prob.HasSpanningConnections M)
    (sched : RefinementSchedule prob)
    (hcores : ∀ t, (∀ val, IsUnsatCoreModel prob (sched.mult t) val →
      ¬ SatisfiesKappa Finset.univ val) → IsUnsatCore prob (sched.mult t) (sched.core t)) :
    ∃ (t : ℕ) (val : UnsatCoreVar prob (sched.mult t) → Bool),
      IsUnsatCoreModel prob (sched.mult t) val ∧ SatisfiesKappa Finset.univ val := by
  classical
  obtain ⟨M₀, _, hmin⟩ := prob.exists_minimalSpanning_subset hspan
  have hstart₀ : prob.ContainsStart M₀ := (FOProblem.startAppropriate_iff _).mp hstartApp M₀ hmin
  by_contra hnever
  push Not at hnever
  have hmono_le : ∀ t₁ t₂ c, t₁ ≤ t₂ → sched.mult t₁ c ≤ sched.mult t₂ c := by
    intro t₁ t₂ c hle
    induction hle with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (sched.mono _ c)
  have hμStart : ∀ t c, prob.isStart c = true → 1 ≤ sched.mult t c := by
    intro t c hsc
    have h0 : 1 ≤ sched.mult 0 c := by rw [sched.init]; simp [initialMultiplicity, hsc]
    exact le_trans h0 (hmono_le 0 t c (Nat.zero_le t))
  -- At every step `t`, `sched.mult t` cannot permit `M₀`, so `sched.core t` contains some clause
  -- `d` with `sched.mult t d < clauseCount M₀ d`!
  have hstep : ∀ t : ℕ, ∃ d ∈ sched.core t, sched.mult t d < clauseCount M₀ d := by
    intro t
    have hnotPerm : ∃ d, sched.mult t d < clauseCount M₀ d := by
      by_contra hperm
      push Not at hperm
      obtain ⟨val, hmod, hkap⟩ := unsatCoreEncoding_model_of_permits hmin hstart₀ hperm
      exact hnever t val hmod hkap
    exact unsatCore_contains_missing hmin hstart₀ (hμStart t) hnotPerm (hcores t (hnever t))
  -- Pick a missing clause `f t` at every step `t : ℕ`; by infinite pigeonhole on the finite set
  -- `Fin prob.clauses.length`, some clause `d₀` is chosen infinitely often!
  let f : ℕ → Fin prob.clauses.length := fun t ↦ Classical.choose (hstep t)
  have hf_spec : ∀ t, f t ∈ sched.core t ∧ sched.mult t (f t) < clauseCount M₀ (f t) :=
    fun t ↦ Classical.choose_spec (hstep t)
  have hinf : ∃ d₀ : Fin prob.clauses.length, ∀ N : ℕ, ∃ t ≥ N, f t = d₀ := by
    by_contra hall
    push Not at hall
    -- Each `d` has an upper bound `B d` beyond which `f t ≠ d`.
    let B : Fin prob.clauses.length → ℕ := fun d ↦ Classical.choose (hall d)
    have hB : ∀ d t, B d ≤ t → f t ≠ d := fun d ↦ Classical.choose_spec (hall d)
    let N₀ : ℕ := ∑ d : Fin prob.clauses.length, B d
    have hle : B (f N₀) ≤ N₀ :=
      Finset.single_le_sum (f := B) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (f N₀))
    exact hB (f N₀) N₀ hle rfl
  obtain ⟨d₀, hd₀⟩ := hinf
  -- `d₀` appears infinitely often in `sched.core`, so by fairness `sched.mult t d₀` grows
  -- unboundedly!
  have hinc : ∀ N : ℕ, ∃ t ≥ N, sched.mult t d₀ < sched.mult (t + 1) d₀ :=
    sched.fair d₀ fun N ↦ let ⟨t, ht, hft⟩ := hd₀ N; ⟨t, ht, hft ▸ (hf_spec t).1⟩
  have hgrow : ∀ k : ℕ, ∃ t : ℕ, k ≤ sched.mult t d₀ := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨t₁, ht₁⟩ := ih
      obtain ⟨t₂, ht₂, hlt⟩ := hinc t₁
      exact ⟨t₂ + 1, by have := hmono_le t₁ t₂ d₀ ht₂; omega⟩
  obtain ⟨T, hT⟩ := hgrow (clauseCount M₀ d₀)
  obtain ⟨t, ht, hft⟩ := hd₀ T
  have hlt := (hf_spec t).2
  rw [hft] at hlt
  have hge := le_trans hT (hmono_le T t d₀ ht)
  omega

/-- Concrete fair refinement step: increment `μ(c)` by `1` for every clause `c ∈ core`. -/
def incrementAllCore {prob : FOProblem L α}
    (μ : Fin prob.clauses.length → ℕ) (core : Finset (Fin prob.clauses.length))
    (c : Fin prob.clauses.length) : ℕ :=
  if c ∈ core then μ c + 1 else μ c

/-- Value of `incrementAllCore` on a clause in `core`. -/
theorem incrementAllCore_of_mem {prob : FOProblem L α}
    (μ : Fin prob.clauses.length → ℕ) {core : Finset (Fin prob.clauses.length)}
    {c : Fin prob.clauses.length} (hc : c ∈ core) :
    incrementAllCore μ core c = μ c + 1 := by
  simp [incrementAllCore, hc]

/-- Value of `incrementAllCore` on a clause not in `core`. -/
theorem incrementAllCore_of_notMem {prob : FOProblem L α}
    (μ : Fin prob.clauses.length → ℕ) {core : Finset (Fin prob.clauses.length)}
    {c : Fin prob.clauses.length} (hc : c ∉ core) :
    incrementAllCore μ core c = μ c := by
  simp [incrementAllCore, hc]

/-- Value of `initialMultiplicity` on a start clause. -/
theorem initialMultiplicity_of_start {prob : FOProblem L α} {c : Fin prob.clauses.length}
    (hc : prob.isStart c = true) :
    initialMultiplicity prob c = 1 := by
  simp [initialMultiplicity, hc]

/-- Given any oracle picking an unsat core at each multiplicity `μ`, iterating `incrementAllCore`
from `initialMultiplicity prob` defines a valid fair `RefinementSchedule`. -/
def mkAllCoreSchedule (prob : FOProblem L α)
    (coreOracle : (Fin prob.clauses.length → ℕ) → Finset (Fin prob.clauses.length)) :
    RefinementSchedule prob where
  mult := Nat.rec (initialMultiplicity prob) (fun _ prev ↦ incrementAllCore prev (coreOracle prev))
  core t := coreOracle (Nat.rec (initialMultiplicity prob)
    (fun _ prev ↦ incrementAllCore prev (coreOracle prev)) t)
  init := rfl
  mono t c := by
    dsimp only [incrementAllCore]
    split_ifs <;> omega
  fair c hinf N := by
    obtain ⟨t, ht, hct⟩ := hinf N
    refine ⟨t, ht, ?_⟩
    dsimp only [incrementAllCore]
    simp [hct]

end Papers.arxiv_2402_10610
