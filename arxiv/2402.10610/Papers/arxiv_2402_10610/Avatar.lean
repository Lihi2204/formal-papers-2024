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
import Mathlib.Data.Finset.Card

/-!
# AVATAR Clause Splitting for Spanning Matrices (Section 6.5)

This module formalizes Section 6.5 (`main.tex:602-646`) of Eisenhofer, Rawson, and Kovács,
*Spanning Matrices via Satisfiability Solving* (`arXiv:2402.10610`): variable-disjoint AVATAR
clause splitting, the relaxed AVATAR matrix encoding `\eqref{eq:avatarConnect}`, its soundness,
completeness relative to $\mathcal{E}_M$, and exhaustion soundness for the original first-order
problem.

## Main definitions

* `Papers.arxiv_2402_10610.ClauseSplitting`: variable-disjoint partition of each input clause
  into components.
* `Papers.arxiv_2402_10610.AvatarModel`: propositional AVATAR assignment selecting at least one
  active component per clause.
* `Papers.arxiv_2402_10610.AvatarMatrixVar`, `IsAvatarMatrixModel`: relaxed AVATAR matrix
  encoding `\eqref{eq:avatarConnect}` (`main.tex:634-645`).

## Main results

* `Papers.arxiv_2402_10610.avatarEncoding_sound`: a model of `IsAvatarMatrixModel av d`
  refutes the active-component clause set of `av`.
* `Papers.arxiv_2402_10610.avatarEncoding_complete`: every model of $\mathcal{E}_M$ extends
  to a model of `IsAvatarMatrixModel av d`.
* `Papers.arxiv_2402_10610.avatar_exhaustion_unsat_firstOrder`: refuting every AVATAR model
  `av` proves first-order unsatisfiability of `prob`.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w

variable {L : Language.{u, v}} {α : Type w}

/-! ### Section 6.5: Clause Splitting via AVATAR (`eq:avatarConnect`, `main.tex:602-646`) -/

/-- A variable-disjoint splitting of every input clause `prob.clauses[c]` into `numComps c ≥ 1`
components (`main.tex:603, 626`). Unsplittable clauses have `numComps c = 1` with all literals
assigned to component `0`. -/
structure ClauseSplitting [DecidableEq α] (prob : FOProblem L α) where
  /-- Number of components into which clause `c` is split. -/
  numComps : Fin prob.clauses.length → ℕ
  /-- Every clause has at least one component. -/
  numComps_pos : ∀ c, 0 < numComps c
  /-- Component index assigned to each literal position of clause `c`. -/
  compOf : ∀ c : Fin prob.clauses.length, Fin (prob.clauses[c]).length → Fin (numComps c)
  /-- Distinct components of the same clause are variable-disjoint. -/
  varDisjoint : ∀ (c : Fin prob.clauses.length) (p₁ p₂ : Fin (prob.clauses[c]).length),
    compOf c p₁ ≠ compOf c p₂ →
    Disjoint (prob.clauses[c][p₁]).varFinset (prob.clauses[c][p₂]).varFinset

/-- An AVATAR propositional assignment `α` selecting component truth values `α_{c, i}` satisfying
the component disjunction `⋁_i α_{c, i}` for every clause `c` (`main.tex:606-607`). -/
structure AvatarModel [DecidableEq α] {prob : FOProblem L α} (sp : ClauseSplitting prob) where
  /-- Boolean truth assignment to component variable `α_{c, i}`. -/
  assign : ∀ c : Fin prob.clauses.length, Fin (sp.numComps c) → Bool
  /-- At least one component of every input clause is assigned `true`. -/
  someTrue : ∀ c : Fin prob.clauses.length, ∃ i : Fin (sp.numComps c), assign c i = true

/-- Literal position `pos` of clause `c` is *active* under AVATAR model `av` when its component
is assigned `true` (`main.tex:627-628`). -/
def AvatarModel.isActive [DecidableEq α] {prob : FOProblem L α} {sp : ClauseSplitting prob}
    (av : AvatarModel sp) (c : Fin prob.clauses.length) (pos : Fin (prob.clauses[c]).length) :
    Bool :=
  av.assign c (sp.compOf c pos)

/-- Evaluation formula for `AvatarModel.isActive`. -/
theorem AvatarModel.isActive_eq [DecidableEq α] {prob : FOProblem L α} {sp : ClauseSplitting prob}
    (av : AvatarModel sp) (c : Fin prob.clauses.length) (pos : Fin (prob.clauses[c]).length) :
    av.isActive c pos = av.assign c (sp.compOf c pos) := by
  simp [isActive]

/-- The active sub-clause of clause `c` under AVATAR model `av`: all literals of `c` belonging
to components assigned `true`. -/
def AvatarModel.activeClause [DecidableEq α] {prob : FOProblem L α} {sp : ClauseSplitting prob}
    (av : AvatarModel sp) (c : Fin prob.clauses.length) : Clause L α :=
  (List.finRange (prob.clauses[c]).length).filterMap fun pos ↦
    if av.isActive c pos = true then some (prob.clauses[c][pos]) else none

/-- Membership characterization for `AvatarModel.activeClause`. -/
theorem AvatarModel.mem_activeClause_iff [DecidableEq α] {prob : FOProblem L α}
    {sp : ClauseSplitting prob} (av : AvatarModel sp) (c : Fin prob.clauses.length)
    (lit : Literal L α) :
    lit ∈ av.activeClause c ↔
      ∃ pos : Fin (prob.clauses[c]).length,
        av.isActive c pos = true ∧ prob.clauses[c][pos] = lit := by
  simp only [AvatarModel.activeClause, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨pos, hpos⟩
    by_cases hact : av.isActive c pos = true
    · simp only [hact, ↓reduceIte, Option.some.injEq] at hpos
      exact ⟨pos, hact, hpos⟩
    · simp [hact] at hpos
  · rintro ⟨pos, hact, rfl⟩
    exact ⟨pos, by simp [hact]⟩

/-- First-order satisfiability of the active-component clause set selected by AVATAR model `av`:
there exists a nonempty `L`-structure satisfying `∀ x̄, activeClause av c` for every clause `c`. -/
def AvatarModel.ActiveSatisfiable [DecidableEq α] {prob : FOProblem L α}
    {sp : ClauseSplitting prob} (av : AvatarModel sp) : Prop :=
  ∃ (M : Type max u v w) (_ : Nonempty M) (_ : L.Structure M),
    ∀ (c : Fin prob.clauses.length) (v : α → M), (av.activeClause c).Realize v

/-- Characterization of `AvatarModel.ActiveSatisfiable`. -/
theorem AvatarModel.activeSatisfiable_iff [DecidableEq α] {prob : FOProblem L α}
    {sp : ClauseSplitting prob} (av : AvatarModel sp) :
    av.ActiveSatisfiable ↔
      ∃ (M : Type max u v w) (_ : Nonempty M) (_ : L.Structure M),
        ∀ (c : Fin prob.clauses.length) (v : α → M), (av.activeClause c).Realize v :=
  Iff.rfl

/-- Variables of the relaxed AVATAR matrix encoding `\eqref{eq:avatarConnect}` (`main.tex:634`):
base matrix variables `MatrixVar prob d` plus literal-activity variables `active u` (`A^C_L`). -/
inductive AvatarMatrixVar (prob : FOProblem L α) (d : ℕ) : Type where
  /-- Base selector or connection variable from $\mathcal{E}_M$. -/
  | base (v : MatrixVar prob d)
  /-- Activity variable `A^C_L` expressing that literal occurrence `u` is active. -/
  | active (u : BoundedLitOcc prob d)

/-- Propositional model of the relaxed AVATAR matrix encoding `\eqref{eq:avatarConnect}`
(`main.tex:632-645`) for an AVATAR model `av`:
1. Start clause `(6)`,
2. Relaxed connectivity `\eqref{eq:avatarConnect}`: if `S^k_C` and `A^{C^k}_L` hold, there is
   another selected clause `D^{k'}` with `A^{D^{k'}}_K → ⟨L ~ K⟩`,
3. Depth bound `≤ d`,
4. Unification consistency of asserted connections,
5. Activity soundness: `A^{C^k}_L` agrees with `av.isActive C L`,
6. Relaxed open-path elimination (`main.tex:639`): every path consisting purely of **active**
   literals through the selected matrix is closed. -/
structure IsAvatarMatrixModel [DecidableEq α] {prob : FOProblem L α}
    {sp : ClauseSplitting prob} (av : AvatarModel sp) (d : ℕ)
    (val : AvatarMatrixVar prob d → Bool) : Prop where
  /-- Start-clause constraint `(6)`. -/
  start : ∃ (c : Fin prob.clauses.length) (hd : 0 < d),
    prob.isStart c = true ∧ val (.base (.sel c ⟨0, hd⟩)) = true
  /-- Relaxed connectivity `\eqref{eq:avatarConnect}` (`main.tex:634`). -/
  connect : ∀ (c : Fin prob.clauses.length) (k : Fin d) (pos : Fin (prob.clauses[c]).length),
    val (.base (.sel c k)) = true →
    val (.active ⟨c, k, pos⟩) = true →
    ∃ (c' : Fin prob.clauses.length) (k' : Fin d) (pos' : Fin (prob.clauses[c']).length),
      (c', k'.val) ≠ (c, k.val) ∧
      val (.base (.sel c' k')) = true ∧
      (val (.active ⟨c', k', pos'⟩) = true →
        val (.base (.conn ⟨c, k, pos⟩ ⟨c', k', pos'⟩)) = true ∨
        val (.base (.conn ⟨c', k', pos'⟩ ⟨c, k, pos⟩)) = true)
  /-- Depth bound `≤ d`. -/
  depthBound : (selectedMatrix (fun v ↦ val (.base v))).card ≤ d
  /-- Global unification consistency of asserted connections. -/
  unifiable : ∃ σ : prob.CopyVar → L.Term prob.CopyVar,
    ∀ u v : BoundedLitOcc prob d,
      val (.base (.conn u v)) = true →
      ((prob.occLiteral u.toLitOcc).subst σ).IsDual ((prob.occLiteral v.toLitOcc).subst σ)
  /-- Activity variable `A^{C^k}_L` is checked against the AVATAR model `av` (`main.tex:637`). -/
  activeConsistent : ∀ u : BoundedLitOcc prob d,
    val (.active u) = av.isActive u.clauseIdx u.pos
  /-- Relaxed open-path elimination (`main.tex:639`): every path picking an active literal from
  every selected clause is closed. -/
  noActiveOpenPath :
    ∀ p : prob.MatrixPath (selectedMatrix (fun v ↦ val (.base v))),
      (∀ inst (hinst : inst ∈ selectedMatrix (fun v ↦ val (.base v))),
        av.isActive inst.1 (p inst hinst) = true) →
      prob.IsClosedPath (selectedMatrix (fun v ↦ val (.base v)))
        (selectedConns (fun v ↦ val (.base v))) p

/-- **AVATAR Relaxed Encoding Soundness** (`main.tex:643`):
if the relaxed AVATAR matrix encoding `\eqref{eq:avatarConnect}` admits a propositional model
for AVATAR model `av`, then the active-component clause set of `av` is first-order unsatisfiable. -/
theorem avatarEncoding_sound [DecidableEq α]
    {prob : FOProblem L α} {sp : ClauseSplitting prob} {av : AvatarModel sp} {d : ℕ}
    {val : AvatarMatrixVar prob d → Bool} (hmod : IsAvatarMatrixModel av d val) :
    ¬ av.ActiveSatisfiable := by
  rintro ⟨Dom, ⟨d₀⟩, hstr, hsat⟩
  obtain ⟨σ, hσ⟩ := hmod.unifiable
  let baseVal : MatrixVar prob d → Bool := fun v ↦ val (.base v)
  let M := selectedMatrix baseVal
  let Con := selectedConns baseVal
  let v₀ : prob.CopyVar → Dom := fun _ ↦ d₀
  have hpick : ∀ inst ∈ M, ∃ pos : Fin (prob.clauses[inst.1]).length,
      av.isActive inst.1 pos = true ∧
      ((prob.occLiteral ⟨inst, pos⟩).subst σ).Realize v₀ := by
    intro inst _
    have hcl := hsat inst.1 (fun x ↦ (σ (inst, x)).realize v₀)
    obtain ⟨lit, hlitMem, hlitReal⟩ := (Clause.realize_iff _ _).mp hcl
    obtain ⟨pos, hact, hpos⟩ := (av.mem_activeClause_iff inst.1 lit).mp hlitMem
    refine ⟨pos, hact, ?_⟩
    rw [FOProblem.occLiteral_subst, Literal.realize_subst, hpos]
    exact hlitReal
  let p : prob.MatrixPath M := fun inst hinst ↦ Classical.choose (hpick inst hinst)
  have hpSpec : ∀ inst hinst, av.isActive inst.1 (p inst hinst) = true ∧
      ((prob.occLiteral ⟨inst, p inst hinst⟩).subst σ).Realize v₀ :=
    fun inst hinst ↦ Classical.choose_spec (hpick inst hinst)
  have hclosed := hmod.noActiveOpenPath p (fun inst hinst ↦ (hpSpec inst hinst).1)
  obtain ⟨c₁, hc₁, c₂, hc₂, _, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp hclosed
  have hdual : ((prob.occLiteral ⟨c₁, p c₁ hc₁⟩).subst σ).IsDual
      ((prob.occLiteral ⟨c₂, p c₂ hc₂⟩).subst σ) := by
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with hmem | hmem
    · obtain ⟨u, v, hconnU, _, _, _, heq⟩ := mem_selectedConns_iff.mp hmem
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      rw [← hu, ← hv]
      exact hσ u v hconnU
    · obtain ⟨u, v, hconnU, _, _, _, heq⟩ := mem_selectedConns_iff.mp hmem
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      rw [← hu, ← hv]
      exact (hσ u v hconnU).symm
  exact Literal.not_realize_both_of_isDual hdual (hpSpec c₁ hc₁).2 (hpSpec c₂ hc₂).2

/-- **AVATAR Relaxed Encoding Completeness** (`main.tex:644`):
for every AVATAR model `av`, the relaxed AVATAR matrix encoding is strictly weaker than
$\mathcal{E}_M$: any model of $\mathcal{E}_M$ extends directly to a model of
`IsAvatarMatrixModel av d`. -/
theorem avatarEncoding_complete [DecidableEq α]
    {prob : FOProblem L α} {sp : ClauseSplitting prob} (av : AvatarModel sp) {d : ℕ}
    {val : MatrixVar prob d → Bool} (hmod : IsMatrixEncodingModel prob d val) :
    ∃ val' : AvatarMatrixVar prob d → Bool, IsAvatarMatrixModel av d val' := by
  let val' : AvatarMatrixVar prob d → Bool := fun
    | .base v => val v
    | .active u => av.isActive u.clauseIdx u.pos
  refine ⟨val', ⟨hmod.start, ?_, hmod.depthBound, hmod.unifiable, fun _ ↦ rfl, ?_⟩⟩
  · intro c k pos hsel _
    obtain ⟨c', k', pos', hne, hsel', hconn⟩ := hmod.connect c k pos hsel
    exact ⟨c', k', pos', hne, hsel', fun _ ↦ hconn⟩
  · intro p _
    exact hmod.noOpenPath p

/-- **AVATAR Exhaustion Soundness** (`main.tex:645`):
when the space of AVATAR models `av` is exhausted (every AVATAR model `av : AvatarModel sp`
admits a relaxed AVATAR matrix refutation at some depth `d`), the original first-order clausal
problem `prob` is unsatisfiable (`¬ prob.Satisfiable`). -/
theorem avatar_exhaustion_unsat_firstOrder [DecidableEq α]
    {prob : FOProblem L α} (sp : ClauseSplitting prob)
    (hexhaust : ∀ av : AvatarModel sp,
      ∃ (d : ℕ) (val : AvatarMatrixVar prob d → Bool), IsAvatarMatrixModel av d val) :
    ¬ prob.Satisfiable := by
  classical
  intro hsat
  obtain ⟨Dom, ⟨d₀⟩, hstr, hclSat⟩ := (FOProblem.satisfiable_iff prob).mp hsat
  have hsomeComp : ∀ c : Fin prob.clauses.length,
      ∃ i : Fin (sp.numComps c), ∀ v : α → Dom,
        ∃ pos : Fin (prob.clauses[c]).length,
          sp.compOf c pos = i ∧ (prob.clauses[c][pos]).Realize v := by
    intro c
    by_contra hnone
    push Not at hnone
    let vComp : Fin (sp.numComps c) → α → Dom := fun i ↦ Classical.choose (hnone i)
    have hvComp_spec : ∀ (i : Fin (sp.numComps c)) (pos : Fin (prob.clauses[c]).length),
        sp.compOf c pos = i → ¬ (prob.clauses[c][pos]).Realize (vComp i) :=
      fun i ↦ Classical.choose_spec (hnone i)
    let vAll : α → Dom := fun x ↦
      if h : ∃ pos : Fin (prob.clauses[c]).length, x ∈ (prob.clauses[c][pos]).varFinset then
        vComp (sp.compOf c (Classical.choose h)) x
      else
        d₀
    have hvAll_eq : ∀ (pos : Fin (prob.clauses[c]).length) (x : α),
        x ∈ (prob.clauses[c][pos]).varFinset → vAll x = vComp (sp.compOf c pos) x := by
      intro pos x hx
      have hex : ∃ pos' : Fin (prob.clauses[c]).length, x ∈ (prob.clauses[c][pos']).varFinset :=
        ⟨pos, hx⟩
      simp only [vAll, hex, ↓reduceDIte]
      have hpos' := Classical.choose_spec hex
      have hcompEq : sp.compOf c (Classical.choose hex) = sp.compOf c pos := by
        by_contra hne
        exact Finset.disjoint_left.mp (sp.varDisjoint c _ _ hne) hpos' hx
      rw [hcompEq]
    obtain ⟨lit, hlitMem, hlitReal⟩ := (Clause.realize_iff _ _).mp (hclSat c vAll)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hlitMem
    let pos : Fin (prob.clauses[c]).length := ⟨idx, hidx⟩
    let lit₀ : Literal L α := prob.clauses[c][pos]
    have hagree : lit₀.Realize vAll ↔ lit₀.Realize (vComp (sp.compOf c pos)) := by
      rw [Literal.realize_iff, Literal.realize_iff]
      have hAtom : lit₀.atom.Realize vAll ↔ lit₀.atom.Realize (vComp (sp.compOf c pos)) := by
        rw [Atom.realize_iff, Atom.realize_iff]
        have hargs : (fun t : Fin lit₀.atom.arity ↦ (lit₀.atom.args t).realize vAll) =
            (fun t : Fin lit₀.atom.arity ↦
              (lit₀.atom.args t).realize (vComp (sp.compOf c pos))) := by
          funext t
          have hterm : ∀ (tm : L.Term α),
              (∀ x ∈ tm.varFinset, vAll x = vComp (sp.compOf c pos) x) →
              tm.realize vAll = tm.realize (vComp (sp.compOf c pos)) := by
            intro tm
            induction tm with
            | var x => intro hx; exact hx x (by simp [Term.varFinset])
            | func f ts ih =>
              intro hx
              simp only [Term.realize]
              congr 1
              funext k
              exact ih k fun y hy ↦ hx y (by
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨k, hy⟩)
          apply hterm
          intro x hx
          apply hvAll_eq pos x
          rw [Literal.mem_varFinset_iff, Atom.mem_varFinset_iff]
          exact ⟨t, hx⟩
        rw [hargs]
      rw [hAtom]
    exact hvComp_spec (sp.compOf c pos) pos rfl (hagree.mp hlitReal)
  let av : AvatarModel sp :=
    { assign := fun c i ↦ decide (i = Classical.choose (hsomeComp c))
      someTrue := fun c ↦ ⟨Classical.choose (hsomeComp c), by simp⟩ }
  obtain ⟨d, val, hmod⟩ := hexhaust av
  refine avatarEncoding_sound hmod ⟨Dom, ⟨d₀⟩, hstr, fun c v ↦ ?_⟩
  obtain ⟨pos, hposComp, hposReal⟩ := Classical.choose_spec (hsomeComp c) v
  rw [Clause.realize_iff]
  refine ⟨prob.clauses[c][pos], ?_, hposReal⟩
  rw [av.mem_activeClause_iff]
  exact ⟨pos, by simp [AvatarModel.isActive, av, hposComp], rfl⟩

end Papers.arxiv_2402_10610
