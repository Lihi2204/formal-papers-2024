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

public import Papers.arxiv_2402_10610.UnsatCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Deciding Bernays–Schönfinkel / EPR (Section 7, `thm:epr`, `main.tex:648-671`)

This module formalizes **Theorem (EPR decidability)** (`thm:epr`, Section 7, `main.tex:648-671`) of
Eisenhofer, Rawson, and Kovács, *Spanning Matrices via Satisfiability Solving* (`arXiv:2402.10610`):

1. **Effectively propositional (EPR) problems** (`FOProblem.IsEPROver`): all function symbols
   occurring in the input clauses are constants drawn from a finite nonempty Herbrand universe `H`.
2. **Finite Herbrand completeness for EPR** (`epr_herbrand_spanning_of_unsat`): every
   unsatisfiable EPR problem over `H` admits a minimal (hence duplicate-free) spanning matrix
   whose substitution maps all variables into `H`.
3. **EPR-refined unsat-core encoding** (`IsEPRUnsatCoreModel`): extends the repaired unsat-core
   encoding $\mathcal{E}_U(\mu)$ with finite-Herbrand-universe reasoning and duplicate-clause
   elimination (`main.tex:650`).
4. **Pigeonhole bound at `μ(C) = c^v + 1`** (`epr_overflow_false_of_ge_bound`,
   `epr_not_mem_minimal_unsatCore`, `main.tex:663-668`): once `μ(C) ≥ H.card ^ v + 1`, the overflow
   sentinel `overflow C` is unconditionally false and `C` can never belong to a minimal unsat core.
5. **Theorem 6 (`thm:epr`, `epr_search_terminates`, `epr_decidability`)**: proof search over
   $\mathcal{E}_U$ with minimal unsat cores terminates on every EPR input in at most
   `∑ C, (H.card ^ v(C) + 1)` iterations, deciding first-order unsatisfiability.

## Main definitions

* `Papers.arxiv_2402_10610.TermInHerbrand`, `FOProblem.IsEPROver`: EPR fragment over a finite
  nonempty Herbrand constant set `H`.
* `Papers.arxiv_2402_10610.clauseVarFinset`, `clauseVarCount`, `eprBound`: variable set,
  variable count `v(C)`, and pigeonhole threshold `c^v + 1`.
* `Papers.arxiv_2402_10610.IsEPRUnsatCoreModel`, `IsEPRUnsatCore`, `IsEPRMinimalUnsatCore`:
  unsat-core encoding with finite-Herbrand unification and duplicate-copy elimination.
* `Papers.arxiv_2402_10610.EPRStepResult`, `eprPotential`: iterative-deepening unsat-core
  search dynamics and strictly decreasing termination potential.

## Main results

* `Papers.arxiv_2402_10610.epr_herbrand_spanning_of_unsat`: finite Herbrand spanning-matrix
  completeness for unsatisfiable EPR problems.
* `Papers.arxiv_2402_10610.epr_overflow_false_of_ge_bound`: pigeonhole exclusion of overflow
  once `μ(C) ≥ c^v + 1`.
* `Papers.arxiv_2402_10610.epr_not_mem_minimal_unsatCore`: `C` cannot appear in any minimal
  unsat core once `μ(C) ≥ c^v + 1`.
* `Papers.arxiv_2402_10610.epr_empty_core_satisfiable`: an empty EPR unsat core certifies
  first-order satisfiability under `StartAppropriate`.
* `Papers.arxiv_2402_10610.epr_search_terminates` & `epr_decidability`: **Theorem (EPR
  decidability)** (`thm:epr`, `main.tex:653-671`).
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w

variable {L : Language.{u, v}} {α : Type w}

/-! ### Effectively propositional (EPR) problems over a finite Herbrand universe -/

/-- A first-order term uses only variables and constants from the finite Herbrand set `H`
(zero function symbols of arity `≥ 1`). -/
def TermInHerbrand (H : Finset L.Constants) : L.Term α → Prop
  | .var _ => True
  | @Term.func _ _ n f _ => ∃ h : n = 0, (h ▸ f : L.Functions 0) ∈ H

/-- Every variable term is in `TermInHerbrand H`. -/
theorem termInHerbrand_var (H : Finset L.Constants) (x : α) :
    TermInHerbrand H (Term.var x) :=
  trivial

/-- A constant term `Constants.term c` is in `TermInHerbrand H` whenever `c ∈ H`. -/
theorem termInHerbrand_const {H : Finset L.Constants} {c : L.Constants} (hc : c ∈ H) :
    TermInHerbrand H (Constants.term c : L.Term α) :=
  ⟨rfl, hc⟩

/-- A first-order clausal problem is *effectively propositional* (EPR / Bernays–Schönfinkel) over
finite constant set `H` when `H` is nonempty and every term in every literal uses only variables
and constants from `H`. -/
def FOProblem.IsEPROver (prob : FOProblem L α) (H : Finset L.Constants) : Prop :=
  H.Nonempty ∧
    ∀ cl ∈ prob.clauses, ∀ lit ∈ cl, ∀ i : Fin lit.atom.arity,
      TermInHerbrand H (lit.atom.args i)

/-- Characterization of `FOProblem.IsEPROver`. -/
theorem FOProblem.isEPROver_iff (prob : FOProblem L α) (H : Finset L.Constants) :
    prob.IsEPROver H ↔
      H.Nonempty ∧
        ∀ cl ∈ prob.clauses, ∀ lit ∈ cl, ∀ i : Fin lit.atom.arity,
          TermInHerbrand H (lit.atom.args i) :=
  Iff.rfl

/-- A substitution `σ` is a *Herbrand substitution* into `H` when it maps every copy variable to
a constant term `Constants.term a` with `a ∈ H`. -/
def IsHerbrandSubst (H : Finset L.Constants) (prob : FOProblem L α)
    (σ : prob.CopyVar → L.Term prob.CopyVar) : Prop :=
  ∀ v : prob.CopyVar, ∃ a ∈ H, σ v = Constants.term a

/-- Finset of all variables occurring in a clause `cl`. -/
def clauseVarFinset [DecidableEq α] (cl : Clause L α) : Finset α :=
  cl.foldr (fun l s ↦ l.varFinset ∪ s) ∅

/-- Membership characterization for `clauseVarFinset`. -/
theorem mem_clauseVarFinset_iff [DecidableEq α] {cl : Clause L α} {x : α} :
    x ∈ clauseVarFinset cl ↔ ∃ l ∈ cl, x ∈ l.varFinset := by
  induction cl with
  | nil => simp [clauseVarFinset]
  | cons l ls ih =>
    simp only [clauseVarFinset, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

/-- Number `v(C)` of distinct variables occurring in clause `cl`. -/
def clauseVarCount [DecidableEq α] (cl : Clause L α) : ℕ :=
  (clauseVarFinset cl).card

/-- Pigeonhole multiplicity threshold `c^v + 1` (`main.tex:665`) for clause `cl` over a Herbrand
universe of size `c = H.card`. -/
def eprBound [DecidableEq α] (H : Finset L.Constants) (cl : Clause L α) : ℕ :=
  H.card ^ clauseVarCount cl + 1

private def collapseTerm (H : Finset L.Constants) [DecidablePred (· ∈ H)] (a₀ : L.Constants)
    {β γ : Type*} : L.Term β → L.Term γ
  | .var _ => Constants.term a₀
  | @Term.func _ _ n f _ =>
    if h : n = 0 then
      if (h ▸ f : L.Functions 0) ∈ H then Constants.term (h ▸ f : L.Functions 0)
      else Constants.term a₀
    else Constants.term a₀

private theorem collapseTerm_in_H (H : Finset L.Constants) [DecidablePred (· ∈ H)]
    {a₀ : L.Constants} (ha₀ : a₀ ∈ H) {β γ : Type*} (t : L.Term β) :
    ∃ a ∈ H, collapseTerm H a₀ (γ := γ) t = Constants.term a := by
  cases t with
  | var _ => exact ⟨a₀, ha₀, rfl⟩
  | @func n f ts =>
    simp only [collapseTerm]
    by_cases h : n = 0
    · subst h
      simp only [↓reduceDIte]
      by_cases hf : f ∈ H
      · exact ⟨f, hf, by simp [hf]⟩
      · exact ⟨a₀, ha₀, by simp [hf]⟩
    · exact ⟨a₀, ha₀, by simp [h]⟩

private theorem collapseTerm_subst_epr (H : Finset L.Constants) [DecidablePred (· ∈ H)]
    (a₀ : L.Constants) {β γ : Type*} (σ : α → L.Term β) {t : L.Term α}
    (ht : TermInHerbrand H t) :
    t.subst (fun x ↦ collapseTerm H a₀ (γ := γ) (σ x)) =
      collapseTerm H a₀ (γ := γ) (t.subst σ) := by
  cases t with
  | var x => rfl
  | @func n f ts =>
    obtain ⟨rfl, hfH⟩ := ht
    simp only [Term.subst, collapseTerm, ↓reduceDIte, hfH, Constants.term]
    congr 1
    funext i
    exact i.elim0

private def collapseAtom (H : Finset L.Constants) [DecidablePred (· ∈ H)] (a₀ : L.Constants)
    {β γ : Type*} (a : Atom L β) : Atom L γ :=
  Atom.mk a.arity a.rel fun i ↦ collapseTerm H a₀ (a.args i)

private theorem collapseAtom_subst_epr (H : Finset L.Constants) [DecidablePred (· ∈ H)]
    (a₀ : L.Constants) {β γ : Type*} (σ : α → L.Term β) {a : Atom L α}
    (ha : ∀ i : Fin a.arity, TermInHerbrand H (a.args i)) :
    a.subst (fun x ↦ collapseTerm H a₀ (γ := γ) (σ x)) =
      collapseAtom H a₀ (a.subst σ) := by
  cases a with
  | mk n r ts =>
    rw [Atom.subst_mk, Atom.subst_mk]
    simp only [collapseAtom]
    congr 1
    funext i
    exact collapseTerm_subst_epr H a₀ σ (ha i)

/-! ### Finite Herbrand spanning-matrix completeness for EPR -/

/-- **Finite Herbrand Completeness for EPR**:
every unsatisfiable EPR problem `prob` over a finite nonempty constant set `H` admits a minimal
(hence duplicate-free) spanning matrix `M` with a Herbrand substitution `σ` into `H`. -/
theorem epr_herbrand_spanning_of_unsat
    {prob : FOProblem L α} {H : Finset L.Constants}
    (hepr : prob.IsEPROver H) (hunsat : ¬ prob.Satisfiable) :
    ∃ (M : prob.ClauseMatrix) (σ : prob.CopyVar → L.Term prob.CopyVar)
      (Con : Finset prob.Connection),
      prob.IsMinimalSpanning M ∧ prob.IsSpanning σ M Con ∧ IsHerbrandSubst H prob σ := by
  classical
  obtain ⟨⟨a₀, ha₀H⟩, hclEPR⟩ := hepr
  let Assign (c : Fin prob.clauses.length) : Type (max u w) :=
    { x : α // x ∈ clauseVarFinset prob.clauses[c] } → { a : L.Constants // a ∈ H }
  let eAssign (c : Fin prob.clauses.length) : Assign c ≃ Fin (Fintype.card (Assign c)) :=
    Fintype.equivFin (Assign c)
  let M_H : prob.ClauseMatrix :=
    (Finset.univ : Finset (Fin prob.clauses.length)).biUnion fun c ↦
      (Finset.univ : Finset (Fin (Fintype.card (Assign c)))).image fun k ↦ (c, k.val)
  have hmem_MH : ∀ (c : Fin prob.clauses.length) (k : ℕ),
      (c, k) ∈ M_H ↔ k < Fintype.card (Assign c) := by
    intro c k
    simp only [M_H, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨c', k', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact k'.isLt
    · intro hk
      exact ⟨c, ⟨k, hk⟩, rfl⟩
  let σ_H : prob.CopyVar → L.Term prob.CopyVar := fun v ↦
    if hk : v.1.2 < Fintype.card (Assign v.1.1) then
      if hx : v.2 ∈ clauseVarFinset prob.clauses[v.1.1] then
        Constants.term (((eAssign v.1.1).symm ⟨v.1.2, hk⟩ ⟨v.2, hx⟩).1)
      else Constants.term a₀
    else Constants.term a₀
  let allOccs : Finset prob.LitOcc :=
    M_H.biUnion fun inst ↦
      (Finset.univ : Finset (Fin (prob.clauses[inst.1]).length)).image fun pos ↦ ⟨inst, pos⟩
  let Con_H : Finset prob.Connection :=
    (allOccs ×ˢ allOccs).filter fun e ↦
      e.1.inst ≠ e.2.inst ∧
        ((prob.occLiteral e.1).subst σ_H).IsDual ((prob.occLiteral e.2).subst σ_H)
  have hvalid : prob.IsValidConnSet σ_H M_H Con_H := by
    rw [FOProblem.isValidConnSet_iff]
    intro e he
    simp only [Con_H, Finset.mem_filter, Finset.mem_product, allOccs, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨⟨⟨i₁, hi₁, _, hu⟩, ⟨i₂, hi₂, _, hv⟩⟩, hne, hdual⟩ := he
    have h1 : e.1.inst = i₁ := by rw [← hu]
    have h2 : e.2.inst = i₂ := by rw [← hv]
    exact ⟨h1 ▸ hi₁, h2 ▸ hi₂, hne, hdual⟩
  have hspan_H : prob.IsSpanning σ_H M_H Con_H := by
    rw [FOProblem.isSpanning_iff]
    refine ⟨hvalid, fun p ↦ ?_⟩
    by_contra hopen
    let Dom : Type max u v w := ULift.{max v w, u} { a : L.Constants // a ∈ H }
    let d₀ : Dom := ULift.up ⟨a₀, ha₀H⟩
    let mkAtomOnDom {n : ℕ} (r : L.Relations n) (xs : Fin n → Dom) : Atom L prob.CopyVar :=
      Atom.mk n r (fun i ↦ Constants.term (xs i).down.1)
    let str : L.Structure Dom :=
      { funMap := fun {n} f _ ↦
          match n, f with
          | 0, c => if hc : c ∈ H then ULift.up ⟨c, hc⟩ else d₀
          | _ + 1, _ => d₀
        RelMap := fun {n} r xs ↦
          ∃ (inst : prob.ClauseInst) (hinst : inst ∈ M_H),
            ((prob.occLiteral ⟨inst, p inst hinst⟩).subst σ_H) =
              Literal.mk true (mkAtomOnDom r xs) }
    have htermBridge : ∀ (t : L.Term α), TermInHerbrand H t → ∀ (v : α → Dom),
        t.subst (fun x ↦ Constants.term (L := L) (α := prob.CopyVar) (v x).down.1) =
          Constants.term (L := L) (α := prob.CopyVar)
            (@Term.realize L Dom str _ v t).down.1 := by
      intro t ht v
      cases t with
      | var x => rfl
      | @func n f ts =>
        obtain ⟨rfl, hfH⟩ := ht
        simp only [Term.realize, Constants.term, Term.subst]
        have hfEq : f = (@Structure.funMap L Dom str 0 f
            (fun i ↦ @Term.realize L Dom str _ v (ts i))).down.1 := by
          change f = (if hc : f ∈ H then ULift.up ⟨f, hc⟩ else d₀).down.1
          simp [hfH]
        rw [← hfEq]
        congr 1
        funext i
        exact i.elim0
    apply hunsat
    rw [FOProblem.satisfiable_iff]
    refine ⟨Dom, ⟨d₀⟩, str, fun c v ↦ ?_⟩
    let ρ : Assign c := fun x ↦ (v x.1).down
    let k : Fin (Fintype.card (Assign c)) := eAssign c ρ
    have hinstM : (c, k.val) ∈ M_H := (hmem_MH c k.val).mpr k.isLt
    let pos := p (c, k.val) hinstM
    have hσ_eq_v : ∀ x ∈ clauseVarFinset prob.clauses[c],
        σ_H ((c, k.val), x) = Constants.term (v x).down.1 := by
      intro x hx
      simp only [σ_H, k.isLt, hx, ↓reduceDIte]
      have hkEta : (⟨k.val, k.isLt⟩ : Fin (Fintype.card (Assign c))) = k := Fin.eta k k.isLt
      rw [hkEta]
      simp [k, ρ]
    have hlitEq : (prob.occLiteral ⟨(c, k.val), pos⟩).subst σ_H =
        Literal.mk (prob.clauses[c][pos]).pos
          (mkAtomOnDom (prob.clauses[c][pos]).atom.rel
            (fun i ↦ @Term.realize L Dom str _ v ((prob.clauses[c][pos]).atom.args i))) := by
      rw [FOProblem.occLiteral_subst]
      have hcongr : (prob.clauses[c][pos]).subst (fun x ↦ σ_H ((c, k.val), x)) =
          (prob.clauses[c][pos]).subst (fun x ↦ Constants.term (v x).down.1) := by
        apply Literal.subst_congr
        intro x hx
        exact hσ_eq_v x (mem_clauseVarFinset_iff.mpr ⟨_, List.getElem_mem pos.isLt, hx⟩)
      rw [hcongr]
      cases hlit : prob.clauses[c][pos] with
      | mk pol at' =>
        cases at' with
        | mk ar rel args =>
          apply Literal.ext
          · simp [Literal.subst_pos]
          · simp only [Literal.subst_atom, Atom.subst_mk, mkAtomOnDom]
            congr 1
            funext i
            have hti : TermInHerbrand H (args i) := by
              have := hclEPR prob.clauses[c] (List.getElem_mem c.isLt)
                (prob.clauses[c][pos]) (List.getElem_mem pos.isLt)
              rw [hlit] at this
              exact this i
            exact htermBridge (args i) hti v
    rw [Clause.realize_iff]
    refine ⟨prob.clauses[c][pos], List.getElem_mem pos.isLt, ?_⟩
    rw [Literal.realize_iff, Atom.realize_iff]
    cases hpol : (prob.clauses[c][pos]).pos with
    | true =>
      simp only [↓reduceIte]
      refine ⟨(c, k.val), hinstM, ?_⟩
      change (prob.occLiteral ⟨(c, k.val), pos⟩).subst σ_H = _
      rw [hlitEq, hpol]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rintro ⟨inst', hinst'M, hposEq⟩
      by_cases heqInst : inst' = (c, k.val)
      · subst heqInst
        change (prob.occLiteral ⟨(c, k.val), pos⟩).subst σ_H = _ at hposEq
        rw [hlitEq, hpol] at hposEq
        simp at hposEq
      · apply hopen
        rw [FOProblem.isClosedPath_iff]
        refine ⟨(c, k.val), hinstM, inst', hinst'M, Ne.symm heqInst,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        simp only [Con_H, Finset.mem_filter, Finset.mem_product, allOccs, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨⟨(c, k.val), hinstM, pos, rfl⟩, ⟨inst', hinst'M, p inst' hinst'M, rfl⟩⟩,
          Ne.symm heqInst, ?_⟩
        rw [hlitEq, hpol, hposEq, Literal.isDual_iff]
        exact ⟨rfl, rfl⟩
  -- Pass to a minimal spanning submatrix `M₀ ⊆ M_H`, then collapse its unifier `σ₀` into `H`!
  obtain ⟨M₀, _, hmin⟩ := prob.exists_minimalSpanning_subset
    ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ_H, Con_H, hspan_H⟩)
  obtain ⟨σ₀, Con₀, hsp₀⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp
    ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
  let σ' : prob.CopyVar → L.Term prob.CopyVar := fun v ↦ collapseTerm H a₀ (σ₀ v)
  have hHerb' : IsHerbrandSubst H prob σ' := fun v ↦ collapseTerm_in_H H ha₀H (σ₀ v)
  have hsp' : prob.IsSpanning σ' M₀ Con₀ := by
    obtain ⟨hval₀, hcl₀⟩ := (FOProblem.isSpanning_iff _ _ _ _).mp hsp₀
    rw [FOProblem.isSpanning_iff]
    refine ⟨?_, hcl₀⟩
    rw [FOProblem.isValidConnSet_iff]
    intro e he
    obtain ⟨h1, h2, hne, hdual⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp hval₀ e he
    refine ⟨h1, h2, hne, ?_⟩
    rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, Literal.isDual_iff] at hdual ⊢
    simp only [Literal.subst_atom, Literal.subst_pos] at hdual ⊢
    let lit1 : Literal L α := prob.clauses[e.1.inst.1][e.1.pos]
    let lit2 : Literal L α := prob.clauses[e.2.inst.1][e.2.pos]
    have hepr1 : ∀ i : Fin lit1.atom.arity, TermInHerbrand H (lit1.atom.args i) :=
      hclEPR _ (List.getElem_mem e.1.inst.1.isLt) _ (List.getElem_mem e.1.pos.isLt)
    have hepr2 : ∀ i : Fin lit2.atom.arity, TermInHerbrand H (lit2.atom.args i) :=
      hclEPR _ (List.getElem_mem e.2.inst.1.isLt) _ (List.getElem_mem e.2.pos.isLt)
    change lit1.atom.subst _ = lit2.atom.subst _ ∧ lit1.pos = !lit2.pos
    rw [collapseAtom_subst_epr H a₀ (fun x ↦ σ₀ (e.1.inst, x)) hepr1,
      collapseAtom_subst_epr H a₀ (fun x ↦ σ₀ (e.2.inst, x)) hepr2, hdual.1]
    exact ⟨rfl, hdual.2⟩
  exact ⟨M₀, σ', Con₀, hmin, hsp', hHerb'⟩

/-! ### Section 7: EPR-refined unsat-core encoding and Theorem 6 (`thm:epr`) -/

/-- EPR-refined model of the unsat-core encoding $\mathcal{E}_U(\mu)$ (`main.tex:650, 663-668`):
extends `IsUnsatCoreModel prob μ val` with:
1. a finite-Herbrand-universe unifier `σ` into `H` (`IsHerbrandSubst H prob σ`), and
2. duplicate-clause elimination (`main.tex:650, 666`): any two distinct selected real copies
   `k₁ ≠ k₂` of the same clause `c` yield distinct substituted literal sets modulo `σ`. -/
structure IsEPRUnsatCoreModel [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    (prob : FOProblem L α) (H : Finset L.Constants)
    (μ : Fin prob.clauses.length → ℕ) (val : UnsatCoreVar prob μ → Bool) : Prop where
  /-- Underlying repaired unsat-core model (`IsUnsatCoreModel`). -/
  base : IsUnsatCoreModel prob μ val
  /-- Finite-Herbrand unifier `σ` unifying all asserted connections while keeping distinct
  selected copies of each clause distinct modulo `σ`. -/
  herbrandDistinct : ∃ σ : prob.CopyVar → L.Term prob.CopyVar,
    IsHerbrandSubst H prob σ ∧
    (∀ u v : MultLitOcc prob μ,
      val (.conn u v) = true →
      ((prob.occLiteral u.toLitOcc).subst σ).IsDual ((prob.occLiteral v.toLitOcc).subst σ)) ∧
    (∀ (c : Fin prob.clauses.length) (k₁ k₂ : Fin (μ c)),
      k₁ ≠ k₂ → val (.sel c k₁) = true → val (.sel c k₂) = true →
      prob.substClauseSet σ (c, k₁.val) ≠ prob.substClauseSet σ (c, k₂.val))

/-- An *EPR unsat core* for multiplicity `μ` is a subset `core` of clauses such that no model of
`IsEPRUnsatCoreModel prob H μ` satisfies all `κ_c` assumptions for `c ∈ core`. -/
def IsEPRUnsatCore [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    (prob : FOProblem L α) (H : Finset L.Constants) (μ : Fin prob.clauses.length → ℕ)
    (core : Finset (Fin prob.clauses.length)) : Prop :=
  ∀ val : UnsatCoreVar prob μ → Bool,
    IsEPRUnsatCoreModel prob H μ val → ¬ SatisfiesKappa core val

/-- A *minimal EPR unsat core* (`main.tex:667`) is an EPR unsat core with no proper subset that is
also an EPR unsat core. -/
def IsEPRMinimalUnsatCore [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    (prob : FOProblem L α) (H : Finset L.Constants) (μ : Fin prob.clauses.length → ℕ)
    (core : Finset (Fin prob.clauses.length)) : Prop :=
  IsEPRUnsatCore prob H μ core ∧ ∀ core' ⊂ core, ¬ IsEPRUnsatCore prob H μ core'

/-- **Pigeonhole Overflow Exclusion (`main.tex:663-666`)**:
once `μ c ≥ H.card ^ clauseVarCount prob.clauses[c] + 1`, no model of `IsEPRUnsatCoreModel` can
set `val (.overflow c) = true` (since `overflowMono` forces `c^v + 1` selected copies of `c`,
which by pigeonhole over the `c^v` Herbrand instantiations cannot all be distinct). -/
theorem epr_overflow_false_of_ge_bound [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {H : Finset L.Constants}
    {μ : Fin prob.clauses.length → ℕ} {val : UnsatCoreVar prob μ → Bool}
    (hmod : IsEPRUnsatCoreModel prob H μ val)
    {c : Fin prob.clauses.length} (hge : eprBound H prob.clauses[c] ≤ μ c) :
    val (.overflow c) = false := by
  classical
  cases hov : val (.overflow c) with
  | false => rfl
  | true =>
    classical
    exfalso
    obtain ⟨σ, hHerb, _, hdist⟩ := hmod.herbrandDistinct
    let Assign : Type (max u w) :=
      { x : α // x ∈ clauseVarFinset prob.clauses[c] } → { a : L.Constants // a ∈ H }
    let assignOf : Fin (μ c) → Assign :=
      fun k x ↦ ⟨Classical.choose (hHerb ((c, k.val), x.1)),
        (Classical.choose_spec (hHerb ((c, k.val), x.1))).1⟩
    have hcardLt : Fintype.card Assign < Fintype.card (Fin (μ c)) := by
      simp only [Assign, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      simp only [eprBound, clauseVarCount] at hge
      omega
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt assignOf hcardLt
    have hagree : ∀ x ∈ clauseVarFinset prob.clauses[c],
        σ ((c, k₁.val), x) = σ ((c, k₂.val), x) := by
      intro x hx
      have h1 := (Classical.choose_spec (hHerb ((c, k₁.val), x))).2
      have h2 := (Classical.choose_spec (hHerb ((c, k₂.val), x))).2
      have hch : Classical.choose (hHerb ((c, k₁.val), x)) =
          Classical.choose (hHerb ((c, k₂.val), x)) :=
        congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
      rw [h1, h2, hch]
    have hsetEq : prob.substClauseSet σ (c, k₁.val) = prob.substClauseSet σ (c, k₂.val) := by
      ext l
      rw [FOProblem.mem_substClauseSet_iff, FOProblem.mem_substClauseSet_iff]
      have hlit : ∀ pos : Fin (prob.clauses[c]).length,
          (prob.instLiteral (c, k₁.val) pos).subst σ =
            (prob.instLiteral (c, k₂.val) pos).subst σ := by
        intro pos
        rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst]
        apply Literal.subst_congr
        intro x hx
        exact hagree x (mem_clauseVarFinset_iff.mpr ⟨_, List.getElem_mem pos.isLt, hx⟩)
      simp only [hlit]
    exact hdist c k₁ k₂ hne (hmod.base.overflowMono c k₁ hov)
      (hmod.base.overflowMono c k₂ hov) hsetEq

/-- **Core Non-Membership Above the EPR Bound (`main.tex:667`)**:
if `μ c ≥ H.card ^ v(c) + 1`, then `c` cannot belong to any minimal EPR unsat core `core`. -/
theorem epr_not_mem_minimal_unsatCore [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {H : Finset L.Constants}
    {μ : Fin prob.clauses.length → ℕ} {core : Finset (Fin prob.clauses.length)}
    (hmin : IsEPRMinimalUnsatCore prob H μ core)
    {c : Fin prob.clauses.length} (hge : eprBound H prob.clauses[c] ≤ μ c) :
    c ∉ core := by
  intro hcCore
  have hsub : core.erase c ⊂ core := Finset.erase_ssubset hcCore
  apply hmin.2 (core.erase c) hsub
  intro val hmod hsatEr
  apply hmin.1 val hmod
  rw [satisfiesKappa_iff]
  intro d hdCore
  by_cases hdc : d = c
  · subst hdc
    exact epr_overflow_false_of_ge_bound hmod hge
  · exact (satisfiesKappa_iff.mp hsatEr) d (Finset.mem_erase.mpr ⟨hdc, hdCore⟩)

/-- **Soundness of EPR Unsat-Core Solving**:
any `IsEPRUnsatCoreModel` satisfying all `κ` assumptions certifies first-order unsatisfiability. -/
theorem epr_unsatCore_sound [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {H : Finset L.Constants}
    {μ : Fin prob.clauses.length → ℕ} {val : UnsatCoreVar prob μ → Bool}
    (hmod : IsEPRUnsatCoreModel prob H μ val)
    (hkappa : SatisfiesKappa Finset.univ val) :
    ¬ prob.Satisfiable :=
  unsatCoreEncoding_unsat_firstOrder hmod.base hkappa

/-- **Completeness / Refutation Correctness of Empty EPR Unsat Core (`main.tex:661`)**:
for an EPR problem `prob` over `H` satisfying `StartAppropriate` and `μ ≥ initialMultiplicity`,
if the EPR unsat core is empty (`IsEPRUnsatCore prob H μ ∅`), then `prob` is first-order
satisfiable. -/
theorem epr_empty_core_satisfiable [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {H : Finset L.Constants}
    (hepr : prob.IsEPROver H) (hstart : prob.StartAppropriate)
    {μ : Fin prob.clauses.length → ℕ}
    (hμStart : ∀ c, prob.isStart c = true → 1 ≤ μ c)
    (hempty : IsEPRUnsatCore prob H μ ∅) :
    prob.Satisfiable := by
  classical
  by_contra hunsat
  obtain ⟨M, σ, Con, hmin, hspan, hHerb⟩ := epr_herbrand_spanning_of_unsat hepr hunsat
  have hrank_inj : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 →
      compactRank M a = compactRank M b → a.2 = b.2 := by
    intro a ha b hb hcl hreq
    exact congrArg Prod.snd (compactRank_injOn M ha hb (Prod.ext hcl hreq))
  let Mc : prob.ClauseMatrix := compactMatrix M
  have hbij : ∀ inst ∈ Mc, ∃ orig ∈ M, orig.1 = inst.1 ∧ compactRank M orig = inst.2 := by
    intro inst hinst
    change inst ∈ compactMatrix M at hinst
    rw [compactMatrix_eq_image] at hinst
    obtain ⟨orig, horig, rfl⟩ := Finset.mem_image.mp hinst
    exact ⟨orig, horig, rfl, rfl⟩
  let σc : prob.CopyVar → L.Term prob.CopyVar := fun v ↦
    if h : v.1 ∈ Mc then σ (Classical.choose (hbij v.1 h), v.2)
    else Constants.term (Classical.choose hepr.1)
  have hHerbC : IsHerbrandSubst H prob σc := by
    intro v
    by_cases h : v.1 ∈ Mc
    · simp only [σc, h, ↓reduceDIte]; exact hHerb _
    · simp only [σc, h, ↓reduceDIte]; exact ⟨_, Classical.choose_spec hepr.1, rfl⟩
  have hchoose_orig : ∀ (orig : prob.ClauseInst) (horig : orig ∈ M)
      (hmem : (orig.1, compactRank M orig) ∈ Mc),
      Classical.choose (hbij (orig.1, compactRank M orig) hmem) = orig := by
    intro orig horig hmem
    have hsp := Classical.choose_spec (hbij (orig.1, compactRank M orig) hmem)
    exact Prod.ext hsp.2.1 (hrank_inj _ hsp.1 orig horig hsp.2.1 hsp.2.2)
  let Conc : Finset prob.Connection :=
    Con.image fun e ↦ (reindexOcc (compactRank M) e.1, reindexOcc (compactRank M) e.2)
  have hocc_eq : ∀ u : prob.LitOcc, u.inst ∈ M →
      (prob.occLiteral (reindexOcc (compactRank M) u)).subst σc =
        (prob.occLiteral u).subst σ := by
    intro u huM
    have hmem : (u.inst.1, compactRank M u.inst) ∈ Mc :=
      mem_compactMatrix_iff.mpr (compactRank_lt_clauseCount huM)
    rw [occLiteral_reindexOcc_subst, FOProblem.occLiteral_subst]
    have hfn : (fun x ↦ σc (reindexInst (compactRank M) u.inst, x)) = (fun x ↦ σ (u.inst, x)) := by
      funext x
      rw [reindexInst_eq_pair]
      simp only [σc, hmem, ↓reduceDIte, hchoose_orig u.inst huM hmem]
    rw [hfn]
  have hspanc : prob.IsSpanning σc Mc Conc := by
    rw [FOProblem.isSpanning_iff]
    refine ⟨?_, ?_⟩
    · rw [FOProblem.isValidConnSet_iff]
      intro e' he'
      obtain ⟨e, heCon, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨h1, h2, hne, hdual⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp
        ((FOProblem.isSpanning_iff _ _ _ _).mp hspan).1 e heCon
      have hm1 : reindexInst (compactRank M) e.1.inst ∈ Mc :=
        mem_compactMatrix_iff.mpr (compactRank_lt_clauseCount h1)
      have hm2 : reindexInst (compactRank M) e.2.inst ∈ Mc :=
        mem_compactMatrix_iff.mpr (compactRank_lt_clauseCount h2)
      refine ⟨hm1, hm2, ?_, ?_⟩
      · intro heq
        apply hne
        rcases Prod.mk.inj heq with ⟨hcl, hk⟩
        exact Prod.ext hcl (hrank_inj e.1.inst h1 e.2.inst h2 hcl hk)
      · rw [hocc_eq e.1 h1, hocc_eq e.2 h2]
        exact hdual
    · intro p'
      let p : prob.MatrixPath M := fun x hx ↦
        p' (reindexInst (compactRank M) x)
          (mem_compactMatrix_iff.mpr (compactRank_lt_clauseCount hx))
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp
          (((FOProblem.isSpanning_iff _ _ _ _).mp hspan).2 p)
      rw [FOProblem.isClosedPath_iff]
      refine ⟨reindexInst (compactRank M) x₁,
        mem_compactMatrix_iff.mpr (compactRank_lt_clauseCount hx₁),
        reindexInst (compactRank M) x₂,
        mem_compactMatrix_iff.mpr (compactRank_lt_clauseCount hx₂), ?_,
        (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
      · intro heq
        apply hne
        rcases Prod.mk.inj heq with ⟨hcl, hk⟩
        exact Prod.ext hcl (hrank_inj x₁ hx₁ x₂ hx₂ hcl hk)
      · rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h12 | h21
        · exact Or.inl (Finset.mem_image.mpr ⟨(⟨x₁, p x₁ hx₁⟩, ⟨x₂, p x₂ hx₂⟩), h12, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨(⟨x₂, p x₂ hx₂⟩, ⟨x₁, p x₁ hx₁⟩), h21, rfl⟩)
  have hminMc : prob.IsMinimalSpanning Mc := by
    rw [FOProblem.isMinimalSpanning_iff]
    refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σc, Conc, hspanc⟩, ?_⟩
    intro M' hsub' hM'
    obtain ⟨σ', Con', hspan'⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hM'
    let invK : prob.ClauseInst → ℕ := fun x ↦
      if h : x ∈ Mc then (Classical.choose (hbij x h)).2 else x.2
    have hinv_inj : Set.InjOn (reindexInst invK) (M' : Set prob.ClauseInst) := by
      intro a ha b hb heq
      have haMc := hsub'.subset (Finset.mem_coe.mp ha)
      have hbMc := hsub'.subset (Finset.mem_coe.mp hb)
      rcases Prod.mk.inj heq with ⟨hcl, hkeq⟩
      simp only [invK, haMc, hbMc, ↓reduceDIte] at hkeq
      have hspecA := Classical.choose_spec (hbij a haMc)
      have hspecB := Classical.choose_spec (hbij b hbMc)
      have heqOrig : Classical.choose (hbij a haMc) = Classical.choose (hbij b hbMc) :=
        Prod.ext (hspecA.2.1.trans (hcl.trans hspecB.2.1.symm)) hkeq
      exact Prod.ext hcl (by rw [← hspecA.2.2, ← hspecB.2.2, heqOrig])
    obtain ⟨σ'', hspan'', _, _⟩ := reindex_spanning hspan' invK hinv_inj
    have hsubOrig : M'.image (reindexInst invK) ⊂ M := by
      rw [Finset.ssubset_iff_of_subset]
      · have hcardLt : (M'.image (reindexInst invK)).card < M.card := by
          calc (M'.image (reindexInst invK)).card ≤ M'.card := Finset.card_image_le
            _ < Mc.card := Finset.card_lt_card hsub'
            _ = M.card := card_compactMatrix M
        obtain ⟨x, hxM, hxNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardLt
        exact ⟨x, hxM, hxNot⟩
      · intro x hx
        obtain ⟨y, hyM', rfl⟩ := Finset.mem_image.mp hx
        have hyMc := hsub'.subset hyM'
        rw [reindexInst_eq_pair]
        simp only [invK, hyMc, ↓reduceDIte]
        have hspec := Classical.choose_spec (hbij y hyMc)
        have : (y.1, (Classical.choose (hbij y hyMc)).2) = Classical.choose (hbij y hyMc) :=
          Prod.ext hspec.2.1.symm rfl
        rw [this]
        exact hspec.1
    exact ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).2 _ hsubOrig
      ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ'', _, hspan''⟩)
  have hfcMc := fullyConnected_of_minimalSpanning hminMc hspanc
  have hdupMc : ∀ x ∈ Mc, ∀ y ∈ Mc, x ≠ y → prob.substClauseSet σc x ≠ prob.substClauseSet σc y :=
    fun _ hx _ hy hne ↦ duplicateFree_of_minimalSpanning hminMc hspanc hx hy hne
  let M' : prob.ClauseMatrix := Mc.filter fun inst ↦ inst.2 < μ inst.1
  let val : UnsatCoreVar prob μ → Bool := fun
    | .sel c k => decide ((c, k.val) ∈ M')
    | .overflow c => decide (μ c < clauseCount M c)
    | .conn u v => decide (prob.Connected Conc u.toLitOcc v.toLitOcc)
  have hselReal : selectedRealMatrix val = M' := by
    ext ⟨c, k⟩
    rw [mem_selectedRealMatrix_iff]
    simp only [val, decide_eq_true_eq, M', Finset.mem_filter]
    exact ⟨fun ⟨hk, hm, _⟩ ↦ ⟨hm, hk⟩, fun ⟨hm, hk⟩ ↦ ⟨hk, hm, hk⟩⟩
  have hmod : IsEPRUnsatCoreModel prob H μ val := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨instS, hinstSM, hscS⟩ :=
        (FOProblem.containsStart_iff _ _).mp ((FOProblem.startAppropriate_iff _).mp hstart M hmin)
      have hposS : 0 < clauseCount M instS.1 :=
        lt_of_le_of_lt (Nat.zero_le _) (compactRank_lt_clauseCount hinstSM)
      have h0lt : 0 < μ instS.1 := lt_of_lt_of_le Nat.zero_lt_one (hμStart instS.1 hscS)
      have h0Mc : (instS.1, 0) ∈ Mc := mem_compactMatrix_iff.mpr hposS
      exact ⟨instS.1, h0lt, hscS, by simp [val, M', h0Mc]⟩
    · intro c k pos hsel
      have hmem : (c, k.val) ∈ M' := by simpa [val] using hsel
      have hmemMc : (c, k.val) ∈ Mc := (Finset.mem_filter.mp hmem).1
      obtain ⟨inst', hvMc, hne, pos', hconn⟩ :=
        (FOProblem.isFullyConnected_iff _ _ _).mp hfcMc (c, k.val) hmemMc pos
      by_cases hlt' : inst'.2 < μ inst'.1
      · refine Or.inl ⟨inst'.1, ⟨inst'.2, hlt'⟩, pos', hne,
          by simp [val, M', hvMc], Or.inl ?_⟩
        simp only [val, decide_eq_true_eq, MultLitOcc.toLitOcc_eq]
        exact hconn
      · have hltCnt : inst'.2 < clauseCount M inst'.1 := mem_compactMatrix_iff.mp hvMc
        have hmiss : μ inst'.1 < clauseCount M inst'.1 := by omega
        have hdual := (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1.connected_dual hconn).2.2.2
        exact Or.inr ⟨inst'.1, pos', canConnectFresh_of_dual hdual, by simp [val, hmiss]⟩
    · refine ⟨σc, fun u v hconn ↦ ?_⟩
      have hc : prob.Connected Conc u.toLitOcc v.toLitOcc := by simpa [val] using hconn
      exact (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1.connected_dual hc).2.2.2
    · intro p
      by_cases hcl : prob.IsClosedPath (selectedRealMatrix val) (selectedRealConns val) p
      · exact Or.inl hcl
      · let Mrem : prob.ClauseMatrix := Mc \ M'
        obtain ⟨instS, hinstSM, hscS⟩ :=
          (FOProblem.containsStart_iff _ _).mp ((FOProblem.startAppropriate_iff _).mp hstart M hmin)
        have hposS : 0 < clauseCount M instS.1 :=
          lt_of_le_of_lt (Nat.zero_le _) (compactRank_lt_clauseCount hinstSM)
        have h0ltS : 0 < μ instS.1 := lt_of_lt_of_le Nat.zero_lt_one (hμStart instS.1 hscS)
        have hc0Mc : (instS.1, 0) ∈ Mc := mem_compactMatrix_iff.mpr hposS
        have hc0M' : (instS.1, 0) ∈ M' := Finset.mem_filter.mpr ⟨hc0Mc, h0ltS⟩
        have hremSub : Mrem ⊂ Mc := by
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨(instS.1, 0), hc0Mc, by simp [hc0M']⟩
        have hremNotSpan : ¬ prob.IsSpanning σc Mrem (prob.restrictConns Mrem Conc) :=
          fun h ↦ ((FOProblem.isMinimalSpanning_iff _ _).mp hminMc).2 Mrem hremSub
            ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σc, prob.restrictConns Mrem Conc, h⟩)
        have hremValid : prob.IsValidConnSet σc Mrem (prob.restrictConns Mrem Conc) :=
          prob.isValidConnSet_restrict ((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1
        have hopenRem : ∃ q : prob.MatrixPath Mrem,
            ¬ prob.IsClosedPath Mrem (prob.restrictConns Mrem Conc) q := by
          by_contra hall
          push Not at hall
          exact hremNotSpan ((FOProblem.isSpanning_iff _ _ _ _).mpr ⟨hremValid, hall⟩)
        obtain ⟨q, hqOpen⟩ := hopenRem
        let pq : prob.MatrixPath Mc := fun inst hinst ↦
          if hm : inst ∈ M' then p inst (hselReal.symm ▸ hm)
          else q inst (Finset.mem_sdiff.mpr ⟨hinst, hm⟩)
        obtain ⟨i₁, h₁, i₂, h₂, hne, hconn⟩ :=
          (FOProblem.isClosedPath_iff _ _ _ _).mp
            (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).2 pq)
        by_cases hm1 : i₁ ∈ M' <;> by_cases hm2 : i₂ ∈ M'
        · exfalso
          apply hcl
          rw [FOProblem.isClosedPath_iff]
          refine ⟨i₁, hselReal.symm ▸ hm1, i₂, hselReal.symm ▸ hm2, hne,
            (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
          have hlt1 : i₁.2 < μ i₁.1 := (Finset.mem_filter.mp hm1).2
          have hlt2 : i₂.2 < μ i₂.1 := (Finset.mem_filter.mp hm2).2
          let u : MultLitOcc prob μ := ⟨i₁.1, ⟨i₁.2, hlt1⟩, p i₁ (hselReal.symm ▸ hm1)⟩
          let v : MultLitOcc prob μ := ⟨i₂.1, ⟨i₂.2, hlt2⟩, p i₂ (hselReal.symm ▸ hm2)⟩
          have huEq : u.toLitOcc = ⟨i₁, p i₁ (hselReal.symm ▸ hm1)⟩ := MultLitOcc.toLitOcc_eq u
          have hvEq : v.toLitOcc = ⟨i₂, p i₂ (hselReal.symm ▸ hm2)⟩ := MultLitOcc.toLitOcc_eq v
          have hconnUV : prob.Connected Conc u.toLitOcc v.toLitOcc := by
            rw [huEq, hvEq]
            simpa [pq, hm1, hm2] using hconn
          rw [← huEq, ← hvEq]
          exact mem_selectedRealConns_of_true (u := u) (v := v)
            (by simp [val, decide_eq_true hconnUV])
            (by rw [MultLitOcc.inst_eq, MultLitOcc.inst_eq]; exact hne)
            (by simpa [val, u] using hm1) (by simpa [val, v] using hm2)
        · have hcnt2 : i₂.2 < clauseCount M i₂.1 := mem_compactMatrix_iff.mp h₂
          have hge2 : μ i₂.1 ≤ i₂.2 := by
            by_contra hlt2; push Not at hlt2
            exact hm2 (Finset.mem_filter.mpr ⟨h₂, hlt2⟩)
          have hmiss : μ i₂.1 < clauseCount M i₂.1 := lt_of_le_of_lt hge2 hcnt2
          have hdual :=
            (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1.connected_dual hconn).2.2.2
          have hdual' : ((prob.occLiteral ⟨i₁, p i₁ (hselReal.symm ▸ hm1)⟩).subst σc).IsDual
              ((prob.occLiteral ⟨i₂, pq i₂ h₂⟩).subst σc) := by
            simpa [pq, hm1] using hdual
          exact Or.inr ⟨i₁, hselReal.symm ▸ hm1, i₂.1, pq i₂ h₂,
            canConnectFresh_of_dual hdual', by simp [val, hmiss]⟩
        · have hcnt1 : i₁.2 < clauseCount M i₁.1 := mem_compactMatrix_iff.mp h₁
          have hge1 : μ i₁.1 ≤ i₁.2 := by
            by_contra hlt1; push Not at hlt1
            exact hm1 (Finset.mem_filter.mpr ⟨h₁, hlt1⟩)
          have hmiss : μ i₁.1 < clauseCount M i₁.1 := lt_of_le_of_lt hge1 hcnt1
          have hdual :=
            (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1.connected_dual hconn).2.2.2
          have hdual' : ((prob.occLiteral ⟨i₂, p i₂ (hselReal.symm ▸ hm2)⟩).subst σc).IsDual
              ((prob.occLiteral ⟨i₁, pq i₁ h₁⟩).subst σc) := by
            simpa [pq, hm2] using hdual.symm
          exact Or.inr ⟨i₂, hselReal.symm ▸ hm2, i₁.1, pq i₁ h₁,
            canConnectFresh_of_dual hdual', by simp [val, hmiss]⟩
        · exfalso
          apply hqOpen
          rw [FOProblem.isClosedPath_iff]
          have hr1 : i₁ ∈ Mrem := Finset.mem_sdiff.mpr ⟨h₁, hm1⟩
          have hr2 : i₂ ∈ Mrem := Finset.mem_sdiff.mpr ⟨h₂, hm2⟩
          refine ⟨i₁, hr1, i₂, hr2, hne, (FOProblem.connected_restrictConns_iff).mpr ?_⟩
          have hconnQ : prob.Connected Conc ⟨i₁, q i₁ hr1⟩ ⟨i₂, q i₂ hr2⟩ := by
            simpa [pq, hm1, hm2] using hconn
          exact ⟨hconnQ, hr1, hr2⟩
    · intro d k hov
      have hlt : μ d < clauseCount M d := by simpa [val] using hov
      have hkMc : (d, k.val) ∈ Mc := mem_compactMatrix_iff.mpr (lt_trans k.isLt hlt)
      simp [val, M', hkMc]
    · refine ⟨σc, hHerbC, fun u v hconn ↦ ?_, fun c k₁ k₂ hne hsel₁ hsel₂ ↦ ?_⟩
      · have hc : prob.Connected Conc u.toLitOcc v.toLitOcc := by simpa [val] using hconn
        exact (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1.connected_dual hc).2.2.2
      · have hm1' : (c, k₁.val) ∈ M' := by simpa [val] using hsel₁
        have hm2' : (c, k₂.val) ∈ M' := by simpa [val] using hsel₂
        have hm1 : (c, k₁.val) ∈ Mc := (Finset.mem_filter.mp hm1').1
        have hm2 : (c, k₂.val) ∈ Mc := (Finset.mem_filter.mp hm2').1
        exact hdupMc (c, k₁.val) hm1 (c, k₂.val) hm2 (fun h ↦ hne (Fin.ext (congrArg Prod.snd h)))
  exact hempty val hmod (satisfiesKappa_iff.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h))

/-! ### Termination Potential and Theorem 6 (`thm:epr`, `main.tex:653-671`) -/

/-- Remaining EPR multiplicity budget `∑ c, (eprBound H prob.clauses[c] - μ c)`. -/
def eprPotential [DecidableEq α] (prob : FOProblem L α) (H : Finset L.Constants)
    (μ : Fin prob.clauses.length → ℕ) : ℕ :=
  ∑ c : Fin prob.clauses.length, (eprBound H prob.clauses[c] - μ c)

/-- Outcome of one step of minimal-unsat-core EPR proof search over $\mathcal{E}_U(\mu)$. -/
inductive EPRStepResult [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    (prob : FOProblem L α) (H : Finset L.Constants)
    (μ : Fin prob.clauses.length → ℕ) : Type (max u v w) where
  /-- Found a spanning-matrix proof (all `κ_c` hold): input is unsatisfiable. -/
  | proved (val : UnsatCoreVar prob μ → Bool)
      (hmod : IsEPRUnsatCoreModel prob H μ val)
      (hkappa : SatisfiesKappa Finset.univ val)
  /-- Empty minimal unsat core: input is satisfiable (countermodel exists). -/
  | refuted (hempty : IsEPRUnsatCore prob H μ ∅)
  /-- Nonempty minimal unsat core: refine `μ` by incrementing every clause in `core`. -/
  | refine (core : Finset (Fin prob.clauses.length))
      (hmin : IsEPRMinimalUnsatCore prob H μ core)
      (hne : core.Nonempty)

/-- **Strict Potential Decrease per Refinement Step**:
incrementing `μ` on any nonempty minimal EPR unsat core strictly decreases `eprPotential`. -/
theorem eprPotential_lt_of_refine [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {H : Finset L.Constants}
    {μ : Fin prob.clauses.length → ℕ} {core : Finset (Fin prob.clauses.length)}
    (hmin : IsEPRMinimalUnsatCore prob H μ core) (hne : core.Nonempty) :
    eprPotential prob H (incrementAllCore μ core) < eprPotential prob H μ := by
  unfold eprPotential
  apply Finset.sum_lt_sum
  · intro c _
    by_cases hc : c ∈ core
    · rw [incrementAllCore_of_mem μ hc]; omega
    · rw [incrementAllCore_of_notMem μ hc]
  · obtain ⟨c₀, hc₀⟩ := hne
    refine ⟨c₀, Finset.mem_univ c₀, ?_⟩
    have hlt : μ c₀ < eprBound H prob.clauses[c₀] := by
      by_contra hge
      push Not at hge
      exact epr_not_mem_minimal_unsatCore hmin hge hc₀
    rw [incrementAllCore_of_mem μ hc₀]
    omega

/-- **Theorem (EPR Decidability — Termination)** (`thm:epr`, Section 7, `main.tex:653-671`):
for any EPR problem `prob` over a finite nonempty constant set `H`, any iterative-deepening
minimal-unsat-core search oracle over $\mathcal{E}_U$ starting from `μ₀` terminates in at most
`eprPotential prob H μ₀` refinement steps (either finding a proof or returning an empty core). -/
theorem epr_search_terminates [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    (prob : FOProblem L α) (H : Finset L.Constants)
    (oracle : ∀ μ : Fin prob.clauses.length → ℕ, EPRStepResult prob H μ)
    (μ₀ : Fin prob.clauses.length → ℕ) :
    ∃ (n : ℕ) (μ : ℕ → Fin prob.clauses.length → ℕ),
      n ≤ eprPotential prob H μ₀ ∧
      μ 0 = μ₀ ∧
      (∀ t < n, ∃ core hmin hne, oracle (μ t) = .refine core hmin hne ∧
        μ (t + 1) = incrementAllCore (μ t) core) ∧
      ((∃ val hmod hkappa, oracle (μ n) = .proved val hmod hkappa) ∨
       (∃ hempty, oracle (μ n) = .refuted hempty)) := by
  have aux : ∀ (k : ℕ) (μ₁ : Fin prob.clauses.length → ℕ),
      eprPotential prob H μ₁ ≤ k →
      ∃ (n : ℕ) (μ : ℕ → Fin prob.clauses.length → ℕ),
        n ≤ eprPotential prob H μ₁ ∧
        μ 0 = μ₁ ∧
        (∀ t < n, ∃ core hmin hne, oracle (μ t) = .refine core hmin hne ∧
          μ (t + 1) = incrementAllCore (μ t) core) ∧
        ((∃ val hmod hkappa, oracle (μ n) = .proved val hmod hkappa) ∨
         (∃ hempty, oracle (μ n) = .refuted hempty)) := by
    intro k
    induction k with
    | zero =>
      intro μ₁ hpot0
      cases hres : oracle μ₁ with
      | proved val hmod hkappa =>
        exact ⟨0, fun _ ↦ μ₁, Nat.zero_le _, rfl, fun _ ht ↦ by omega,
          Or.inl ⟨val, hmod, hkappa, hres⟩⟩
      | refuted hempty =>
        exact ⟨0, fun _ ↦ μ₁, Nat.zero_le _, rfl, fun _ ht ↦ by omega,
          Or.inr ⟨hempty, hres⟩⟩
      | refine core hmin hne =>
        have hlt := eprPotential_lt_of_refine hmin hne
        omega
    | succ k ih =>
      intro μ₁ hpot
      cases hres : oracle μ₁ with
      | proved val hmod hkappa =>
        exact ⟨0, fun _ ↦ μ₁, Nat.zero_le _, rfl, fun _ ht ↦ by omega,
          Or.inl ⟨val, hmod, hkappa, hres⟩⟩
      | refuted hempty =>
        exact ⟨0, fun _ ↦ μ₁, Nat.zero_le _, rfl, fun _ ht ↦ by omega,
          Or.inr ⟨hempty, hres⟩⟩
      | refine core hmin hne =>
        have hlt := eprPotential_lt_of_refine hmin hne
        obtain ⟨n', μ', hn', hμ'0, hstep', hterm'⟩ :=
          ih (incrementAllCore μ₁ core) (by omega)
        let μ : ℕ → Fin prob.clauses.length → ℕ := fun
          | 0 => μ₁
          | t + 1 => μ' t
        refine ⟨n' + 1, μ, by omega, rfl, fun t ht ↦ ?_, hterm'⟩
        cases t with
        | zero => exact ⟨core, hmin, hne, hres, by simpa [μ] using hμ'0⟩
        | succ t' => exact hstep' t' (by omega)
  exact aux (eprPotential prob H μ₀) μ₀ (le_refl _)

/-- **Theorem (EPR Decidability — Full Decision Procedure)** (`thm:epr`, `main.tex:653-671`):
for any start-appropriate EPR problem `prob` over finite nonempty `H`, running minimal-unsat-core
search from `initialMultiplicity prob` terminates in at most
`eprPotential prob H (initialMultiplicity prob)` steps and decides `prob.Satisfiable`: a `proved`
outcome certifies `¬ prob.Satisfiable`, while a `refuted` (empty-core) outcome certifies
`prob.Satisfiable`. -/
theorem epr_decidability [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {H : Finset L.Constants}
    (hepr : prob.IsEPROver H) (hstart : prob.StartAppropriate)
    (oracle : ∀ μ : Fin prob.clauses.length → ℕ, EPRStepResult prob H μ) :
    ∃ (n : ℕ) (μ : ℕ → Fin prob.clauses.length → ℕ),
      n ≤ eprPotential prob H (initialMultiplicity prob) ∧
      μ 0 = initialMultiplicity prob ∧
      (∀ t < n, ∃ core hmin hne, oracle (μ t) = .refine core hmin hne ∧
        μ (t + 1) = incrementAllCore (μ t) core) ∧
      ((∃ val hmod hkappa, oracle (μ n) = .proved val hmod hkappa ∧ ¬ prob.Satisfiable) ∨
       (∃ hempty, oracle (μ n) = .refuted hempty ∧ prob.Satisfiable)) := by
  obtain ⟨n, μ, hn, hμ0, hsteps, hterm⟩ :=
    epr_search_terminates prob H oracle (initialMultiplicity prob)
  have hμStart : ∀ t ≤ n, ∀ c, prob.isStart c = true → 1 ≤ μ t c := by
    intro t
    induction t with
    | zero =>
      intro _ c hc
      rw [hμ0, initialMultiplicity_of_start hc]
    | succ t ih =>
      intro htn c hc
      obtain ⟨core, _, _, _, hnext⟩ := hsteps t (by omega)
      rw [hnext]
      have hprev := ih (by omega) c hc
      by_cases hmem : c ∈ core
      · rw [incrementAllCore_of_mem _ hmem]; omega
      · rw [incrementAllCore_of_notMem _ hmem]; exact hprev
  refine ⟨n, μ, hn, hμ0, hsteps, ?_⟩
  rcases hterm with ⟨val, hmod, hkappa, hres⟩ | ⟨hempty, hres⟩
  · exact Or.inl ⟨val, hmod, hkappa, hres, epr_unsatCore_sound hmod hkappa⟩
  · exact Or.inr ⟨hempty, hres,
      epr_empty_core_satisfiable hepr hstart (hμStart n (le_refl n)) hempty⟩

end Papers.arxiv_2402_10610
