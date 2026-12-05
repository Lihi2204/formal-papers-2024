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

public import Papers.arxiv_2402_10610.Defs

/-!
# Connection Tableaux and SAT Encoding $\mathcal{E}_T$

This module formalizes Section 2.2 ("Connection Tableaux", Figure 1, `main.tex:124-171`) and
Section 3 ("Encoding Connection Tableaux", equations `(1)`–`(5)`, `main.tex:266-329`) of
Eisenhofer, Rawson, and Kovács, *Spanning Matrices via Satisfiability Solving*
(`arXiv:2402.10610`).

## Main definitions

* `Papers.«arxiv-2402.10610».ClosedBranch`: closed connection-tableau branch under extension and
  reduction rules with extension-depth budget `d`.
* `Papers.«arxiv-2402.10610».ClosedTableau`: closed connection tableau starting from a designated
  start clause.
* `Papers.«arxiv-2402.10610».TableauVar`, `IsTableauEncodingModel`: propositional variables
  `⟨L; U⟩` and `⟨L ~ K⟩` and model semantics for the depth-bounded encoding $\mathcal{E}_T$.

## Main results

* `Papers.«arxiv-2402.10610».closedTableau_unsat_firstOrder`: every closed connection tableau
  refutes first-order satisfiability of the input clause set.
* `Papers.«arxiv-2402.10610».tableauEncoding_sound`: every propositional model of $\mathcal{E}_T$
  at depth `d` represents a closed connection tableau of depth at most `d`.
* `Papers.«arxiv-2402.10610».tableauEncoding_complete`: every closed connection tableau of depth
  at most `d` induces a propositional model of $\mathcal{E}_T$ at depth `d`.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w w'

variable {L : Language.{u, v}} {α : Type w}

/-- A closed connection-tableau branch rooted at literal occurrence `u` with ancestor path `U`
and remaining extension-depth budget `d` under global substitution `σ` (Figure 1, Section 2.2). -/
inductive ClosedBranch {β : Type w'} (prob : FOProblem L α)
    (σ : prob.CopyVar → L.Term β) :
    ℕ → List prob.LitOcc → prob.LitOcc → Prop where
  /-- **Reduction rule**: connect leaf `u` to an ancestor `k ∈ U` from a different clause copy. -/
  | reduction {d : ℕ} {U : List prob.LitOcc} {u k : prob.LitOcc}
      (hk : k ∈ U) (hne : u.inst ≠ k.inst)
      (hdual : ((prob.occLiteral u).subst σ).IsDual ((prob.occLiteral k).subst σ)) :
      ClosedBranch prob σ d U u
  /-- **Extension rule**: attach a clause copy `inst` below `u`, connecting literal `kPos` to `u`
  and closing all remaining literals `pos ≠ kPos` along path `u :: U`. -/
  | extension {d : ℕ} {U : List prob.LitOcc} {u : prob.LitOcc}
      (inst : prob.ClauseInst) (kPos : Fin (prob.clauses[inst.1]).length)
      (hne : u.inst ≠ inst)
      (hdual : ((prob.occLiteral u).subst σ).IsDual ((prob.instLiteral inst kPos).subst σ))
      (hchildren : ∀ pos : Fin (prob.clauses[inst.1]).length, pos ≠ kPos →
        ClosedBranch prob σ d (u :: U) ⟨inst, pos⟩) :
      ClosedBranch prob σ (d + 1) U u

/-- Monotonicity of `ClosedBranch` in the depth budget. -/
theorem ClosedBranch.mono {β : Type w'} {prob : FOProblem L α}
    {σ : prob.CopyVar → L.Term β} {d₁ d₂ : ℕ} {U : List prob.LitOcc} {u : prob.LitOcc}
    (hle : d₁ ≤ d₂) (h : ClosedBranch prob σ d₁ U u) :
    ClosedBranch prob σ d₂ U u := by
  induction h generalizing d₂ with
  | reduction hk hne hdual =>
    exact .reduction hk hne hdual
  | extension inst kPos hne hdual _ ih =>
    cases d₂ with
    | zero => exact (Nat.not_succ_le_zero _ hle).elim
    | succ d₂' =>
      exact .extension inst kPos hne hdual fun pos hnePos ↦
        ih pos hnePos (Nat.le_of_succ_le_succ hle)

/-- A closed connection tableau of extension depth at most `d` under substitution `σ`
(Figure 1, Section 2.2 & Section 3): selects a start clause at the root and closes every branch. -/
def ClosedTableau {β : Type w'} (prob : FOProblem L α)
    (σ : prob.CopyVar → L.Term β) (d : ℕ) : Prop :=
  ∃ inst : prob.ClauseInst, prob.isStart inst.1 = true ∧
    ∀ pos : Fin (prob.clauses[inst.1]).length, ClosedBranch prob σ d [] ⟨inst, pos⟩

/-- Characterization of `ClosedTableau`. -/
theorem closedTableau_iff {β : Type w'} (prob : FOProblem L α)
    (σ : prob.CopyVar → L.Term β) (d : ℕ) :
    ClosedTableau prob σ d ↔
      ∃ inst : prob.ClauseInst, prob.isStart inst.1 = true ∧
        ∀ pos : Fin (prob.clauses[inst.1]).length, ClosedBranch prob σ d [] ⟨inst, pos⟩ :=
  Iff.rfl

private theorem closedBranch_false_of_realize {β : Type w'} {prob : FOProblem L α}
    {σ : prob.CopyVar → L.Term β} {S : Type*} [L.Structure S] {valβ : β → S}
    (hmodel : ∀ (i : Fin prob.clauses.length) (v : α → S), Clause.Realize v prob.clauses[i])
    {d : ℕ} {U : List prob.LitOcc} {u : prob.LitOcc}
    (hb : ClosedBranch prob σ d U u)
    (hu : ((prob.occLiteral u).subst σ).Realize valβ)
    (hU : ∀ k ∈ U, ((prob.occLiteral k).subst σ).Realize valβ) : False := by
  induction hb with
  | reduction hk _ hdual =>
    exact Literal.not_realize_both_of_isDual hdual hu (hU _ hk)
  | extension inst kPos _ hdual _ ih =>
    let v : α → S := fun x ↦ (σ (inst, x)).realize valβ
    obtain ⟨l, hl, hreal⟩ := (Clause.realize_iff _ _).mp (hmodel inst.1 v)
    obtain ⟨pos, rfl⟩ := List.mem_iff_get.mp hl
    have hposReal : ((prob.instLiteral inst pos).subst σ).Realize valβ := by
      rw [FOProblem.instLiteral_subst, Literal.realize_subst]
      exact hreal
    by_cases hpk : pos = kPos
    · subst hpk
      exact Literal.not_realize_both_of_isDual hdual hu hposReal
    · refine ih pos hpk (by simpa [FOProblem.occLiteral_mk] using hposReal) ?_
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact hu
      · exact hU k hk'

/-- Soundness of closed connection tableaux with respect to first-order semantics. -/
theorem closedTableau_unsat_firstOrder {β : Type w'} {prob : FOProblem L α}
    {σ : prob.CopyVar → L.Term β} {d : ℕ} (htab : ClosedTableau prob σ d) :
    ¬ prob.Satisfiable := by
  rw [FOProblem.satisfiable_iff]
  rintro ⟨S, hne, hstr, hmodel⟩
  obtain ⟨inst, _, hbranches⟩ := htab
  let s₀ : S := Classical.arbitrary S
  let valβ : β → S := fun _ ↦ s₀
  let v : α → S := fun x ↦ (σ (inst, x)).realize valβ
  obtain ⟨l, hl, hreal⟩ := (Clause.realize_iff _ _).mp (hmodel inst.1 v)
  obtain ⟨pos, rfl⟩ := List.mem_iff_get.mp hl
  have hposReal : ((prob.occLiteral ⟨inst, pos⟩).subst σ).Realize valβ := by
    rw [FOProblem.occLiteral_subst, Literal.realize_subst]
    exact hreal
  exact closedBranch_false_of_realize hmodel (hbranches pos) hposReal (by simp)

/-! ### SAT encoding $\mathcal{E}_T$ (Section 3, equations `(1)`–`(5)`) -/

/-- Propositional SAT variables of the connection-tableau encoding $\mathcal{E}_T$ (Section 3,
`main.tex:270-296`): literal-at-path variables `⟨L; U⟩` and unification atoms `⟨L ~ K⟩`. -/
inductive TableauVar (prob : FOProblem L α) : Type where
  /-- `⟨L; U⟩`: literal occurrence `u` appears in the tableau at ancestor path `U`. -/
  | inTab (u : prob.LitOcc) (U : List prob.LitOcc)
  /-- `⟨L ~ K⟩`: literal occurrences `u` and `v` are connected modulo `σ`. -/
  | conn (u v : prob.LitOcc)

/-- A Boolean valuation `val` is a propositional model of the depth-`d` connection-tableau
encoding $\mathcal{E}_T$ (`main.tex:275-323`) when it satisfies:
1. the start-clause constraint `(1)` (`eq:start`),
2. the extension/reduction propagation `(2)`–`(4)` (`eq:tableauxEncoding`, `eq:ext`, `eq:red`)
   at all active paths of length at most `d` (with extensions disabled at length `d`), and
3. global unification consistency of all asserted connection atoms `⟨L ~ K⟩`. -/
structure IsTableauEncodingModel (prob : FOProblem L α) (d : ℕ)
    (val : TableauVar prob → Bool) : Prop where
  /-- Start clause constraint `(1)` (`eq:start`): some start clause has all literals at `[]`. -/
  start : ∃ inst : prob.ClauseInst, prob.isStart inst.1 = true ∧
    ∀ pos : Fin (prob.clauses[inst.1]).length, val (.inTab ⟨inst, pos⟩ []) = true
  /-- Extension/reduction constraints `(2)`–`(4)` (`eq:tableauxEncoding`, `eq:ext`, `eq:red`)
  bounded by path depth `d`. -/
  step : ∀ (u : prob.LitOcc) (U : List prob.LitOcc),
    U.length ≤ d → val (.inTab u U) = true →
    (∃ k ∈ U, u.inst ≠ k.inst ∧ val (.conn u k) = true) ∨
      (U.length < d ∧ ∃ (inst : prob.ClauseInst) (kPos : Fin (prob.clauses[inst.1]).length),
        u.inst ≠ inst ∧ val (.conn u ⟨inst, kPos⟩) = true ∧
          ∀ pos : Fin (prob.clauses[inst.1]).length, pos ≠ kPos →
            val (.inTab ⟨inst, pos⟩ (u :: U)) = true)
  /-- Unification consistency (`main.tex:309-319`): all true `⟨L ~ K⟩` atoms admit a common
  global unifier `σ`. -/
  unifiable : ∃ σ : prob.CopyVar → L.Term prob.CopyVar,
    ∀ u v : prob.LitOcc, val (.conn u v) = true →
      ((prob.occLiteral u).subst σ).IsDual ((prob.occLiteral v).subst σ)

private theorem closedBranch_of_tableauEncoding {prob : FOProblem L α} {d : ℕ}
    {val : TableauVar prob → Bool} (hmod : IsTableauEncodingModel prob d val)
    {σ : prob.CopyVar → L.Term prob.CopyVar}
    (hσ : ∀ u v : prob.LitOcc, val (.conn u v) = true →
      ((prob.occLiteral u).subst σ).IsDual ((prob.occLiteral v).subst σ)) :
    ∀ (rem : ℕ) (U : List prob.LitOcc) (u : prob.LitOcc),
      U.length + rem = d → val (.inTab u U) = true → ClosedBranch prob σ rem U u := by
  intro rem
  induction rem with
  | zero =>
    intro U u hlen hu
    have hle : U.length ≤ d := by omega
    rcases hmod.step u U hle hu with ⟨k, hk, hne, hconn⟩ | ⟨hlt, _⟩
    · exact .reduction hk hne (hσ u k hconn)
    · omega
  | succ rem ih =>
    intro U u hlen hu
    have hle : U.length ≤ d := by omega
    rcases hmod.step u U hle hu with ⟨k, hk, hne, hconn⟩ | ⟨_, inst, kPos, hne, hconn, hch⟩
    · exact .reduction hk hne (hσ u k hconn)
    · refine .extension inst kPos hne
          (by simpa [FOProblem.occLiteral_mk] using hσ u ⟨inst, kPos⟩ hconn) ?_
      intro pos hnePos
      exact ih (u :: U) ⟨inst, pos⟩ (by simp; omega) (hch pos hnePos)

/-- **Soundness of $\mathcal{E}_T$** (Section 3, `main.tex:322`): every propositional model of
$\mathcal{E}_T$ at depth `d` represents a closed connection tableau of depth at most `d`. -/
theorem tableauEncoding_sound {prob : FOProblem L α} {d : ℕ}
    {val : TableauVar prob → Bool} (hmod : IsTableauEncodingModel prob d val) :
    ∃ σ : prob.CopyVar → L.Term prob.CopyVar, ClosedTableau prob σ d := by
  obtain ⟨σ, hσ⟩ := hmod.unifiable
  obtain ⟨inst, hstart, hroot⟩ := hmod.start
  refine ⟨σ, inst, hstart, fun pos ↦ ?_⟩
  exact closedBranch_of_tableauEncoding hmod hσ d [] ⟨inst, pos⟩ (by simp) (hroot pos)

/-- **Completeness of $\mathcal{E}_T$** (Section 3, `main.tex:322`): if a closed connection
tableau of depth at most `d` exists, then $\mathcal{E}_T$ has a propositional model at depth
`d`. -/
theorem tableauEncoding_complete {prob : FOProblem L α} {d : ℕ}
    {σ : prob.CopyVar → L.Term prob.CopyVar} (htab : ClosedTableau prob σ d) :
    ∃ val : TableauVar prob → Bool, IsTableauEncodingModel prob d val := by
  classical
  let val : TableauVar prob → Bool := fun
    | .inTab u U => decide (U.length ≤ d ∧ ClosedBranch prob σ (d - U.length) U u)
    | .conn u v => decide (((prob.occLiteral u).subst σ).IsDual ((prob.occLiteral v).subst σ))
  refine ⟨val, ?_, ?_, ?_⟩
  · obtain ⟨inst, hstart, hroot⟩ := htab
    refine ⟨inst, hstart, fun pos ↦ ?_⟩
    simp [val, hroot pos]
  · intro u U hle hu
    have hbr : ClosedBranch prob σ (d - U.length) U u := by
      simpa [val, hle] using hu
    generalize hrem : d - U.length = m at hbr
    cases hbr with
    | reduction hk hne hdual =>
      exact Or.inl ⟨_, hk, hne, by simp [val, hdual]⟩
    | extension inst kPos hne hdual hch =>
      rename_i rem
      have hlt : U.length < d := by omega
      have hrem' : rem = d - (u :: U).length := by simp; omega
      refine Or.inr ⟨hlt, inst, kPos, hne, by simp [val, FOProblem.occLiteral_mk, hdual],
        fun pos hnePos ↦ ?_⟩
      simp only [val, decide_eq_true_eq]
      exact ⟨by simp; omega, hrem' ▸ hch pos hnePos⟩
  · refine ⟨σ, fun u v hconn ↦ ?_⟩
    simpa [val] using hconn

end Papers.arxiv_2402_10610
