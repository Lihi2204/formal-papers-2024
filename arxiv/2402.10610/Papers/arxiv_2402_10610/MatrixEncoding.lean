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
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sort

/-!
# Matrix SAT Encoding $\mathcal{E}_M$: Full Connectivity, Soundness, Completeness, and Termination

This module formalizes Section 4 ("Encoding Matrices", `main.tex:331-440`) and Bibel's subsumption
lemma (Section 6.2, `main.tex:529-530`) of Eisenhofer, Rawson, and Kovács, *Spanning Matrices via
Satisfiability Solving* (`arXiv:2402.10610`).

## Main definitions

* `Papers.«arxiv-2402.10610».BoundedLitOcc`, `MatrixVar`: the finite propositional SAT variable
  family of $\mathcal{E}_M$ at depth `d` consisting of clause selectors `S^k_C` and connection
  atoms `⟨L ~ K⟩`.
* `Papers.«arxiv-2402.10610».IsMatrixEncodingModel`, `IsExactMatrixEncodingModel`: propositional
  model semantics of $\mathcal{E}_M$ (constraints `(6)`, `(7)`, `(8)`, unification consistency,
  and depth bound `≤ d` or `= d`), together with `matrixEncodingCNF` using `Cslib.Logic.PL.CNF`.
* `Papers.«arxiv-2402.10610».LazySolverState`, `LazySolverStep`: user-propagator SAT refinement
  loop over `Cslib.Logic.PL.CNF (MatrixVar prob d)` at fixed depth `d`.

## Main results

* `Papers.«arxiv-2402.10610».fullyConnected_of_minimalSpanning`: **Theorem (Fully Connected
  Matrix)** (`thm:connected`, `main.tex:346-357`).
* `Papers.«arxiv-2402.10610».subsumptionFree_of_minimalSpanning`,
  `duplicateFree_of_minimalSpanning`: Bibel's subsumption and duplicate-clause elimination
  (Section 6.2, `main.tex:529-530`).
* `Papers.«arxiv-2402.10610».matrixEncoding_sound`: **Theorem (Soundness)** (`thm:sound`,
  `main.tex:401-408`).
* `Papers.«arxiv-2402.10610».matrixEncoding_complete`, `matrixEncoding_complete_exact`,
  `matrixEncoding_complete_of_minimal`: **Theorem (Completeness)** (`thm:complete`,
  `thm:rectangular`, `main.tex:410-421`).
* `Papers.«arxiv-2402.10610».card_selector_vars`, `card_connection_vars_le`: explicit polynomial
  variable-count bounds (`d · c` selectors and `≤ (d · l)²` connection atoms, `main.tex:430-431`).
* `Papers.«arxiv-2402.10610».lazySolver_terminates`: **Corollary (Termination)**
  (`main.tex:437-439`).
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w w'

variable {L : Language.{u, v}} {α : Type w}

/-! ### Theorem 1: Fully Connected Matrix (`thm:connected`, `main.tex:346-357`) -/

/-- **Theorem (Fully Connected Matrix)** (`thm:connected`, `main.tex:346-357`):
If a matrix `M` is minimal and has a spanning set of connections `(Con, σ)`, then `M` is fully
connected with respect to `Con`. -/
theorem fullyConnected_of_minimalSpanning {prob : FOProblem L α} {M : prob.ClauseMatrix}
    {σ : prob.CopyVar → L.Term prob.CopyVar} {Con : Finset prob.Connection}
    (hmin : prob.IsMinimalSpanning M) (hspan : prob.IsSpanning σ M Con) :
    prob.IsFullyConnected M Con := by
  classical
  rw [FOProblem.isMinimalSpanning_iff] at hmin
  rw [FOProblem.isSpanning_iff] at hspan
  rw [FOProblem.isFullyConnected_iff]
  intro inst hinst pos
  by_contra hno
  push Not at hno
  let M' : prob.ClauseMatrix := M.erase inst
  have hsub : M' ⊂ M := Finset.erase_ssubset hinst
  have hnotSpan : ¬ prob.HasSpanningConnections M' := hmin.2 M' hsub
  have hnotSpan' : ¬ prob.IsSpanning σ M' (prob.restrictConns M' Con) :=
    fun h ↦ hnotSpan
      ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, prob.restrictConns M' Con, h⟩)
  have hvalid' : prob.IsValidConnSet σ M' (prob.restrictConns M' Con) :=
    prob.isValidConnSet_restrict hspan.1
  have hopen : ∃ p : prob.MatrixPath M', prob.IsOpenPath M' (prob.restrictConns M' Con) p := by
    by_contra hall
    push Not at hall
    exact hnotSpan' ((FOProblem.isSpanning_iff _ _ _ _).mpr ⟨hvalid', fun p ↦ by
      have hp := hall p
      rw [FOProblem.isOpenPath_iff, not_not] at hp
      exact hp⟩)
  obtain ⟨p', hp'⟩ := hopen
  let p : prob.MatrixPath M := fun c hc ↦
    if hci : c = inst then
      hci ▸ pos
    else
      p' c (Finset.mem_erase.mpr ⟨hci, hc⟩)
  obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan.2 p)
  by_cases hc₁ : c₁ = inst
  · subst hc₁
    have hp₁ : p c₁ h₁ = pos := by simp [p]
    have hp₂ : p c₂ h₂ = p' c₂ (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩) := by
      simp [p, hne.symm]
    rw [hp₁, hp₂] at hconn
    exact hno c₂ h₂ hne.symm (p' c₂ (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩)) hconn
  · by_cases hc₂ : c₂ = inst
    · subst hc₂
      have hp₂ : p c₂ h₂ = pos := by simp [p]
      have hp₁ : p c₁ h₁ = p' c₁ (Finset.mem_erase.mpr ⟨hc₁, h₁⟩) := by
        simp [p, hc₁]
      rw [hp₁, hp₂] at hconn
      exact hno c₁ h₁ hc₁ (p' c₁ (Finset.mem_erase.mpr ⟨hc₁, h₁⟩)) hconn.symm
    · have h₁' : c₁ ∈ M' := Finset.mem_erase.mpr ⟨hc₁, h₁⟩
      have h₂' : c₂ ∈ M' := Finset.mem_erase.mpr ⟨hc₂, h₂⟩
      have hp₁ : p c₁ h₁ = p' c₁ h₁' := by simp [p, hc₁]
      have hp₂ : p c₂ h₂ = p' c₂ h₂' := by simp [p, hc₂]
      rw [hp₁, hp₂] at hconn
      apply (FOProblem.isOpenPath_iff _ _ _ _).mp hp'
      rw [FOProblem.isClosedPath_iff]
      refine ⟨c₁, h₁', c₂, h₂', hne, ?_⟩
      rw [FOProblem.connected_restrictConns_iff]
      exact ⟨hconn, h₁', h₂'⟩

/-! ### Bibel's Subsumption and Duplicate-Clause Elimination (Section 6.2, `main.tex:529-530`) -/

/-- **Bibel's Subsumption Lemma** (`main.tex:529-530`): if `M` has a spanning set of connections
under `σ` and contains two distinct clause copies `A ≠ B` with `σ(A) ⊆ σ(B)`, then `M \ {B}`
already has a spanning set of connections under the same substitution `σ`. -/
theorem spanning_erase_of_subsumed [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] {β : Type w'} [DecidableEq β]
    {prob : FOProblem L α} {σ : prob.CopyVar → L.Term β}
    {M : prob.ClauseMatrix} {Con : Finset prob.Connection}
    (hspan : prob.IsSpanning σ M Con) {A B : prob.ClauseInst}
    (hA : A ∈ M) (hB : B ∈ M) (hneAB : A ≠ B)
    (hsub : prob.substClauseSet σ A ⊆ prob.substClauseSet σ B) :
    ∃ Con' : Finset prob.Connection, prob.IsSpanning σ (M.erase B) Con' := by
  classical
  rw [FOProblem.isSpanning_iff] at hspan
  let occs : Finset prob.LitOcc :=
    (M.erase B).biUnion fun c ↦
      Finset.univ.image fun pos : Fin (prob.clauses[c.1]).length ↦ ⟨c, pos⟩
  let Con' : Finset prob.Connection :=
    (occs ×ˢ occs).filter fun e ↦
      e.1.inst ≠ e.2.inst ∧ ((prob.occLiteral e.1).subst σ).IsDual ((prob.occLiteral e.2).subst σ)
  refine ⟨Con', (FOProblem.isSpanning_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [FOProblem.isValidConnSet_iff]
    intro e he
    simp only [Con', Finset.mem_filter, Finset.mem_product, occs, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨⟨⟨c₁, hc₁, pos₁, hpos₁⟩, ⟨c₂, hc₂, pos₂, hpos₂⟩⟩, hne, hdual⟩
    have hi₁ : e.1.inst = c₁ := by rw [← hpos₁]
    have hi₂ : e.2.inst = c₂ := by rw [← hpos₂]
    exact ⟨hi₁ ▸ hc₁, hi₂ ▸ hc₂, hne, hdual⟩
  · intro p
    rw [FOProblem.isClosedPath_iff]
    have hA' : A ∈ M.erase B := Finset.mem_erase.mpr ⟨hneAB, hA⟩
    have hmemA : (prob.instLiteral A (p A hA')).subst σ ∈ prob.substClauseSet σ A := by
      rw [FOProblem.mem_substClauseSet_iff]
      exact ⟨p A hA', rfl⟩
    have hmemB := hsub hmemA
    rw [FOProblem.mem_substClauseSet_iff] at hmemB
    obtain ⟨posB, hposB⟩ := hmemB
    let pM : prob.MatrixPath M := fun c hc ↦
      if hcB : c = B then
        hcB ▸ posB
      else
        p c (Finset.mem_erase.mpr ⟨hcB, hc⟩)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan.2 pM)
    have hdual := (hspan.1.connected_dual hconn).2.2.2
    have hmem_occs : ∀ (c : prob.ClauseInst) (hc : c ∈ M.erase B)
        (pos : Fin (prob.clauses[c.1]).length), (⟨c, pos⟩ : prob.LitOcc) ∈ occs := by
      intro c hc pos
      simp only [occs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨c, hc, pos, rfl⟩
    by_cases hc₁ : c₁ = B
    · rcases hc₁ with rfl
      have h₂' : c₂ ∈ M.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
      have hp₁ : pM c₁ h₁ = posB := by simp [pM]
      have hp₂ : pM c₂ h₂ = p c₂ h₂' := by simp [pM, hne.symm]
      rw [hp₁, hp₂, FOProblem.occLiteral_mk, FOProblem.occLiteral_mk, hposB] at hdual
      have hneAc₂ : A ≠ c₂ := by
        intro heq
        subst heq
        exact hdual.ne rfl
      refine ⟨A, hA', c₂, h₂', hneAc₂, (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
      simp only [Con', Finset.mem_filter, Finset.mem_product, FOProblem.occLiteral_mk]
      exact ⟨⟨hmem_occs A hA' _, hmem_occs c₂ h₂' _⟩, hneAc₂, hdual⟩
    · by_cases hc₂ : c₂ = B
      · rcases hc₂ with rfl
        have h₁' : c₁ ∈ M.erase c₂ := Finset.mem_erase.mpr ⟨hc₁, h₁⟩
        have hp₁ : pM c₁ h₁ = p c₁ h₁' := by simp [pM, hc₁]
        have hp₂ : pM c₂ h₂ = posB := by simp [pM]
        rw [hp₁, hp₂, FOProblem.occLiteral_mk, FOProblem.occLiteral_mk, hposB] at hdual
        have hnec₁A : c₁ ≠ A := by
          intro heq
          subst heq
          exact hdual.ne rfl
        refine ⟨c₁, h₁', A, hA', hnec₁A, (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        simp only [Con', Finset.mem_filter, Finset.mem_product, FOProblem.occLiteral_mk]
        exact ⟨⟨hmem_occs c₁ h₁' _, hmem_occs A hA' _⟩, hnec₁A, hdual⟩
      · have h₁' : c₁ ∈ M.erase B := Finset.mem_erase.mpr ⟨hc₁, h₁⟩
        have h₂' : c₂ ∈ M.erase B := Finset.mem_erase.mpr ⟨hc₂, h₂⟩
        have hp₁ : pM c₁ h₁ = p c₁ h₁' := by simp [pM, hc₁]
        have hp₂ : pM c₂ h₂ = p c₂ h₂' := by simp [pM, hc₂]
        rw [hp₁, hp₂] at hdual
        refine ⟨c₁, h₁', c₂, h₂', hne, (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        simp only [Con', Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmem_occs c₁ h₁' _, hmem_occs c₂ h₂' _⟩, hne, hdual⟩

/-- Every minimal spanning matrix is subsumption-free modulo `σ`. -/
theorem subsumptionFree_of_minimalSpanning [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {M : prob.ClauseMatrix}
    {σ : prob.CopyVar → L.Term prob.CopyVar} {Con : Finset prob.Connection}
    (hmin : prob.IsMinimalSpanning M) (hspan : prob.IsSpanning σ M Con)
    {A B : prob.ClauseInst} (hA : A ∈ M) (hB : B ∈ M) (hne : A ≠ B) :
    ¬ (prob.substClauseSet σ A ⊆ prob.substClauseSet σ B) := by
  intro hsub
  obtain ⟨Con', hspan'⟩ := spanning_erase_of_subsumed hspan hA hB hne hsub
  exact ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).2 (M.erase B) (Finset.erase_ssubset hB)
    ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, Con', hspan'⟩)

/-- Every minimal spanning matrix has pairwise distinct substituted clauses modulo `σ`. -/
theorem duplicateFree_of_minimalSpanning [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {M : prob.ClauseMatrix}
    {σ : prob.CopyVar → L.Term prob.CopyVar} {Con : Finset prob.Connection}
    (hmin : prob.IsMinimalSpanning M) (hspan : prob.IsSpanning σ M Con)
    {A B : prob.ClauseInst} (hA : A ∈ M) (hB : B ∈ M) (hne : A ≠ B) :
    prob.substClauseSet σ A ≠ prob.substClauseSet σ B :=
  fun heq ↦ subsumptionFree_of_minimalSpanning hmin hspan hA hB hne heq.subset

/-! ### Reindexing, compacting, and padding clause copies -/

/-- Map a clause instance by reindexing its copy number while keeping its clause index fixed. -/
abbrev reindexInst {prob : FOProblem L α} (f : prob.ClauseInst → ℕ)
    (inst : prob.ClauseInst) : prob.ClauseInst :=
  (inst.1, f inst)

/-- Pair representation of `reindexInst`. -/
theorem reindexInst_eq_pair {prob : FOProblem L α} (f : prob.ClauseInst → ℕ)
    (inst : prob.ClauseInst) :
    reindexInst f inst = (inst.1, f inst) :=
  rfl

/-- Map a literal occurrence along a copy reindexing. -/
abbrev reindexOcc {prob : FOProblem L α} (f : prob.ClauseInst → ℕ)
    (u : prob.LitOcc) : prob.LitOcc :=
  ⟨(u.inst.1, f u.inst), u.pos⟩

/-- Substituting into a reindexed literal occurrence delegates to `prob.clauses` with the reindexed
clause instance. -/
theorem occLiteral_reindexOcc_subst {β : Type w'} {prob : FOProblem L α}
    (f : prob.ClauseInst → ℕ) (u : prob.LitOcc) (σ : prob.CopyVar → L.Term β) :
    (prob.occLiteral (reindexOcc f u)).subst σ =
      (prob.clauses[u.inst.1][u.pos]).subst (fun x ↦ σ (reindexInst f u.inst, x)) :=
  prob.occLiteral_subst (reindexOcc f u) σ

/-- Transport a spanning set of connections (and its substitution, full connectivity, and start
clauses) along any copy reindexing that is injective on `M`. -/
theorem reindex_spanning {β : Type w'} {prob : FOProblem L α}
    {σ : prob.CopyVar → L.Term β} {M : prob.ClauseMatrix} {Con : Finset prob.Connection}
    (hspan : prob.IsSpanning σ M Con) (f : prob.ClauseInst → ℕ)
    (hinj : Set.InjOn (reindexInst f) (M : Set prob.ClauseInst)) :
    ∃ (σ' : prob.CopyVar → L.Term β),
      let M' := M.image (reindexInst f)
      let Con' := Con.image (fun e ↦ (reindexOcc f e.1, reindexOcc f e.2))
      prob.IsSpanning σ' M' Con' ∧
      (∀ inst ∈ M, ∀ pos : Fin (prob.clauses[inst.1]).length,
        (prob.instLiteral (reindexInst f inst) pos).subst σ' =
          (prob.instLiteral inst pos).subst σ) ∧
      (prob.IsFullyConnected M Con → prob.IsFullyConnected M' Con') := by
  classical
  rw [FOProblem.isSpanning_iff] at hspan
  let σ' : prob.CopyVar → L.Term β := fun v ↦
    if h : ∃ orig ∈ M, reindexInst f orig = v.1 then
      σ (Classical.choose h, v.2)
    else
      σ v
  have hσ'_eq : ∀ orig ∈ M, ∀ x : α, σ' (reindexInst f orig, x) = σ (orig, x) := by
    intro orig horig x
    have hex : ∃ o ∈ M, reindexInst f o = reindexInst f orig := ⟨orig, horig, rfl⟩
    simp only [σ', hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = orig := hinj hch.1 horig hch.2
    rw [heq]
  have hlit_eq : ∀ orig ∈ M, ∀ pos : Fin (prob.clauses[orig.1]).length,
      (prob.instLiteral (reindexInst f orig) pos).subst σ' =
        (prob.instLiteral orig pos).subst σ := by
    intro orig horig pos
    rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst]
    change (prob.clauses[orig.1][pos]).subst (fun x ↦ σ' (reindexInst f orig, x)) =
      (prob.clauses[orig.1][pos]).subst (fun x ↦ σ (orig, x))
    congr 1
    funext x
    exact hσ'_eq orig horig x
  let M' := M.image (reindexInst f)
  let Con' := Con.image (fun e ↦ (reindexOcc f e.1, reindexOcc f e.2))
  refine ⟨σ', (FOProblem.isSpanning_iff _ _ _ _).mpr ⟨?_, ?_⟩, hlit_eq, ?_⟩
  · rw [FOProblem.isValidConnSet_iff]
    intro e' he'
    simp only [Finset.mem_image] at he'
    obtain ⟨⟨⟨i₁, p₁⟩, ⟨i₂, p₂⟩⟩, he, rfl⟩ := he'
    obtain ⟨h1, h2, hne, hd⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp hspan.1 _ he
    refine ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, ?_, ?_⟩
    · intro heq
      exact hne (hinj h1 h2 heq)
    · rw [FOProblem.occLiteral_mk, FOProblem.occLiteral_mk]
      change ((prob.instLiteral (reindexInst f i₁) p₁).subst σ').IsDual
        ((prob.instLiteral (reindexInst f i₂) p₂).subst σ')
      rw [hlit_eq i₁ h1 p₁, hlit_eq i₂ h2 p₂]
      simpa [FOProblem.occLiteral_mk] using hd
  · intro p'
    rw [FOProblem.isClosedPath_iff]
    let p : prob.MatrixPath M := fun c hc ↦
      p' (reindexInst f c) (Finset.mem_image_of_mem _ hc)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan.2 p)
    refine ⟨reindexInst f c₁, Finset.mem_image_of_mem _ h₁,
      reindexInst f c₂, Finset.mem_image_of_mem _ h₂,
      fun heq ↦ hne (hinj h₁ h₂ heq), (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, h, rfl⟩)
  · intro hfc
    rw [FOProblem.isFullyConnected_iff] at hfc ⊢
    intro inst' hinst' pos
    simp only [Finset.mem_image] at hinst'
    obtain ⟨inst, hinst, rfl⟩ := hinst'
    obtain ⟨inst₂, hinst₂, hne, pos₂, hconn⟩ := hfc inst hinst pos
    refine ⟨reindexInst f inst₂, Finset.mem_image_of_mem _ hinst₂,
      fun heq ↦ hne (hinj hinst₂ hinst heq), pos₂, (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, h, rfl⟩)

/-- Count how many copies of clause `c` appear in `M`. -/
def clauseCount {prob : FOProblem L α} (M : prob.ClauseMatrix) (c : Fin prob.clauses.length) : ℕ :=
  (M.filter fun x ↦ x.1 = c).card

/-- Filter-cardinality characterization of `clauseCount`. -/
theorem clauseCount_eq {prob : FOProblem L α} (M : prob.ClauseMatrix)
    (c : Fin prob.clauses.length) :
    clauseCount M c = (M.filter fun x ↦ x.1 = c).card := by
  simp [clauseCount]

/-- The number of copies of clause `c` in `M` is at most `M.card`. -/
theorem clauseCount_le_card {prob : FOProblem L α} (M : prob.ClauseMatrix)
    (c : Fin prob.clauses.length) :
    clauseCount M c ≤ M.card :=
  Finset.card_filter_le _ _

/-- A matrix `M` is prefix-closed (satisfies multiplicity symmetry `(11)`, `eq:clauseIndexOrder`)
if whenever copy `k + 1` of clause `c` is in `M`, copy `k` is also in `M`. -/
def IsPrefixClosed {prob : FOProblem L α} (M : prob.ClauseMatrix) : Prop :=
  ∀ (c : Fin prob.clauses.length) (k : ℕ), (c, k + 1) ∈ M → (c, k) ∈ M

/-- Characterization of `IsPrefixClosed`. -/
theorem isPrefixClosed_iff {prob : FOProblem L α} (M : prob.ClauseMatrix) :
    IsPrefixClosed M ↔ ∀ (c : Fin prob.clauses.length) (k : ℕ), (c, k + 1) ∈ M → (c, k) ∈ M :=
  Iff.rfl

/-- Compact copy rank of `inst` within `M`: the number of copies of the same clause in `M` with a
strictly smaller copy index. -/
def compactRank {prob : FOProblem L α} (M : prob.ClauseMatrix) (inst : prob.ClauseInst) : ℕ :=
  (M.filter fun x ↦ x.1 = inst.1 ∧ x.2 < inst.2).card

/-- Compacting a matrix renumbers the copies of each clause `c` to `0, 1, …, clauseCount M c - 1`.
-/
def compactMatrix {prob : FOProblem L α} (M : prob.ClauseMatrix) : prob.ClauseMatrix :=
  M.image (reindexInst (compactRank M))

/-- Definitional image characterization of `compactMatrix`. -/
theorem compactMatrix_eq_image {prob : FOProblem L α} (M : prob.ClauseMatrix) :
    compactMatrix M = M.image (reindexInst (compactRank M)) := by
  rfl

theorem compactRank_strictMono {prob : FOProblem L α} {M : prob.ClauseMatrix}
    {c : Fin prob.clauses.length} {k₁ k₂ : ℕ}
    (h₁ : (c, k₁) ∈ M) (hlt : k₁ < k₂) :
    compactRank M (c, k₁) < compactRank M (c, k₂) := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨(c, k₁), by simp [h₁, hlt], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, lt_trans hx.2.2 hlt⟩

theorem compactRank_injOn {prob : FOProblem L α} (M : prob.ClauseMatrix) :
    Set.InjOn (reindexInst (compactRank M)) (M : Set prob.ClauseInst) := by
  intro x hx y hy heq
  rcases x with ⟨c₁, k₁⟩
  rcases y with ⟨c₂, k₂⟩
  simp only [reindexInst, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, hrank⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd hrank (ne_of_lt (compactRank_strictMono hx hlt))
  · rfl
  · exact absurd hrank.symm (ne_of_lt (compactRank_strictMono hy hgt))

theorem compactRank_lt_clauseCount {prob : FOProblem L α} {M : prob.ClauseMatrix}
    {inst : prob.ClauseInst} (hinst : inst ∈ M) :
    compactRank M inst < clauseCount M inst.1 := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨inst, by simp [hinst], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩

/-- Membership in `compactMatrix M` holds iff `k < clauseCount M c`. -/
theorem mem_compactMatrix_iff {prob : FOProblem L α} {M : prob.ClauseMatrix}
    {c : Fin prob.clauses.length} {k : ℕ} :
    (c, k) ∈ compactMatrix M ↔ k < clauseCount M c := by
  let S : Finset ℕ := (M.filter fun x ↦ x.1 = c).image Prod.snd
  have hScard : S.card = clauseCount M c := by
    rw [clauseCount, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  have hrank_eq : ∀ n ∈ S, compactRank M (c, n) = (S.filter (· < n)).card := by
    intro n _
    rw [compactRank]
    refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, S, Finset.mem_image] at hx ⊢
      exact ⟨⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩, hx.2.2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.1.trans hy.2.1.symm) hxy
    · intro m hm
      simp only [Finset.mem_filter, S, Finset.mem_image] at hm
      obtain ⟨⟨x, ⟨hxM, hxc⟩, rfl⟩, hlt⟩ := hm
      exact ⟨x, by simp [hxM, hxc, hlt], rfl⟩
  have himg_eq : S.image (fun n ↦ (S.filter (· < n)).card) = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      simp only [Finset.mem_image] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      rw [Finset.mem_range]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨n, hn, by simp⟩
      · exact Finset.filter_subset _ _
    · have hinjS : Set.InjOn (fun n ↦ (S.filter (· < n)).card) (S : Set ℕ) := by
        intro a ha b hb hab
        have haS : a ∈ S := Finset.mem_coe.mp ha
        have hbS : b ∈ S := Finset.mem_coe.mp hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hlt' : (S.filter (· < a)).card < (S.filter (· < b)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨a, by simp [haS, hlt], by simp⟩
            · intro x hx
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, lt_trans hx.2 hlt⟩
          exact absurd hab (ne_of_lt hlt')
        · rfl
        · have hlt' : (S.filter (· < b)).card < (S.filter (· < a)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨b, by simp [hbS, hgt], by simp⟩
            · intro x hx
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, lt_trans hx.2 hgt⟩
          exact absurd hab.symm (ne_of_lt hlt')
      rw [Finset.card_range, Finset.card_image_of_injOn hinjS]
  rw [← hScard, ← Finset.mem_range, ← himg_eq]
  simp only [compactMatrix, Finset.mem_image, reindexInst, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hxM, hxc, rfl⟩
    refine ⟨x.2, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxM, hxc⟩, rfl⟩, ?_⟩
    have hx_eq : x = (c, x.2) := Prod.ext hxc rfl
    have hxS : x.2 ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxM, hxc⟩, rfl⟩
    rw [← hrank_eq x.2 hxS, ← hx_eq]
  · rintro ⟨n, hnS, rfl⟩
    simp only [S, Finset.mem_image, Finset.mem_filter] at hnS
    obtain ⟨x, ⟨hxM, hxc⟩, rfl⟩ := hnS
    have hx_eq : x = (c, x.2) := Prod.ext hxc rfl
    have hxS : x.2 ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxM, hxc⟩, rfl⟩
    exact ⟨x, hxM, hxc, by rw [hx_eq, hrank_eq x.2 hxS]⟩

/-- `compactMatrix M` is always prefix-closed. -/
theorem isPrefixClosed_compactMatrix {prob : FOProblem L α} (M : prob.ClauseMatrix) :
    IsPrefixClosed (compactMatrix M) := by
  intro c k hk
  rw [mem_compactMatrix_iff] at hk ⊢
  omega

/-- `compactMatrix M` has the same cardinality as `M`. -/
theorem card_compactMatrix {prob : FOProblem L α} (M : prob.ClauseMatrix) :
    (compactMatrix M).card = M.card :=
  Finset.card_image_of_injOn (compactRank_injOn M)

/-- `compactMatrix M` preserves `clauseCount`. -/
theorem clauseCount_compactMatrix {prob : FOProblem L α} (M : prob.ClauseMatrix)
    (c : Fin prob.clauses.length) :
    clauseCount (compactMatrix M) c = clauseCount M c := by
  have heq : (compactMatrix M).filter (fun x ↦ x.1 = c) =
      (Finset.range (clauseCount M c)).image (fun k ↦ (c, k)) := by
    ext ⟨c', k⟩
    simp only [Finset.mem_filter, mem_compactMatrix_iff, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨k, hk, rfl, rfl⟩
    · rintro ⟨k', hk', rfl, rfl⟩
      exact ⟨hk', rfl⟩
  rw [clauseCount, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_range]

/-- Padding a nonempty, compact, fully connected spanning matrix `M` of size `≤ d` up to exact
cardinality `d` by duplicating one clause of `M`. -/
theorem pad_compact_spanning {prob : FOProblem L α}
    {σ : prob.CopyVar → L.Term prob.CopyVar} {M : prob.ClauseMatrix}
    {Con : Finset prob.Connection} {d : ℕ}
    (hcomp : ∀ c k, (c, k) ∈ M ↔ k < clauseCount M c)
    (hspan : prob.IsSpanning σ M Con) (hfc : prob.IsFullyConnected M Con)
    (hle : M.card ≤ d) :
    ∃ (M' : prob.ClauseMatrix) (σ' : prob.CopyVar → L.Term prob.CopyVar)
      (Con' : Finset prob.Connection),
      M ⊆ M' ∧ M'.card = d ∧ (∀ inst ∈ M', inst.2 < d) ∧ IsPrefixClosed M' ∧
      prob.IsSpanning σ' M' Con' ∧ prob.IsFullyConnected M' Con' := by
  classical
  obtain ⟨inst₀, hinst₀⟩ :=
    prob.nonempty_of_hasSpanningConnections
      ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, Con, hspan⟩)
  rw [FOProblem.isSpanning_iff] at hspan
  rw [FOProblem.isFullyConnected_iff] at hfc
  let c₀ : Fin prob.clauses.length := inst₀.1
  let m₀ : ℕ := clauseCount M c₀
  have hm₀_pos : 0 < m₀ := by
    have hlt := (hcomp c₀ inst₀.2).mp hinst₀
    omega
  have hc₀0 : (c₀, 0) ∈ M := (hcomp c₀ 0).mpr hm₀_pos
  let pad : ℕ := d - M.card
  let extras : prob.ClauseMatrix :=
    (Finset.range pad).image fun j ↦ (c₀, m₀ + j)
  let M' : prob.ClauseMatrix := M ∪ extras
  have hdisj : Disjoint M extras := by
    rw [Finset.disjoint_left]
    intro x hxM hxE
    simp only [extras, Finset.mem_image, Finset.mem_range] at hxE
    obtain ⟨j, _, rfl⟩ := hxE
    have hlt := (hcomp c₀ (m₀ + j)).mp hxM
    omega
  have hM'card : M'.card = d := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h ↦ by
        have := (Prod.mk.inj h).2; omega),
      Finset.card_range]
    omega
  have hm₀_le : m₀ ≤ M.card := Finset.card_filter_le _ _
  have hM'lt : ∀ inst ∈ M', inst.2 < d := by
    intro inst hinst
    rcases Finset.mem_union.mp hinst with hM | hE
    · have hlt := (hcomp inst.1 inst.2).mp hM
      have hle' : clauseCount M inst.1 ≤ M.card := Finset.card_filter_le _ _
      omega
    · simp only [extras, Finset.mem_image, Finset.mem_range] at hE
      obtain ⟨j, hj, rfl⟩ := hE
      dsimp only
      omega
  have hpref : IsPrefixClosed M' := by
    intro c k hk
    rcases Finset.mem_union.mp hk with hM | hE
    · exact Finset.mem_union_left _ ((hcomp c k).mpr (by
        have := (hcomp c (k + 1)).mp hM; omega))
    · simp only [extras, Finset.mem_image, Finset.mem_range] at hE
      obtain ⟨j, hj, heq⟩ := hE
      rcases Prod.mk.inj heq with ⟨rfl, hkj⟩
      cases j with
      | zero =>
        exact Finset.mem_union_left _ ((hcomp c₀ k).mpr (by omega))
      | succ j' =>
        have hkj' : m₀ + j' = k := by
          have : m₀ + (j' + 1) = k + 1 := hkj
          omega
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr (by omega), ?_⟩)
        exact Prod.ext rfl hkj'
  let σ' : prob.CopyVar → L.Term prob.CopyVar := fun v ↦
    if v.1 ∈ extras then σ ((c₀, 0), v.2) else σ v
  have hσ'_M : ∀ inst ∈ M, ∀ pos : Fin (prob.clauses[inst.1]).length,
      (prob.instLiteral inst pos).subst σ' = (prob.instLiteral inst pos).subst σ := by
    intro inst hinst pos
    rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst]
    congr 1
    funext x
    have hnotE : inst ∉ extras := Finset.disjoint_left.mp hdisj hinst
    simp [σ', hnotE]
  have hσ'_E : ∀ (j : ℕ), j < pad → ∀ pos : Fin (prob.clauses[c₀]).length,
      (prob.instLiteral (c₀, m₀ + j) pos).subst σ' =
        (prob.instLiteral (c₀, 0) pos).subst σ := by
    intro j hj pos
    rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst]
    congr 1
    funext x
    have hmemE : (c₀, m₀ + j) ∈ extras := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    simp [σ', hmemE]
  let extraConns : Finset prob.Connection :=
    (Finset.range pad).biUnion fun j ↦
      Con.biUnion fun e ↦
        (if h1 : e.1.inst = (c₀, 0) then
          {(⟨(c₀, m₀ + j), e.1.pos.cast (by rw [h1])⟩, e.2)}
        else ∅) ∪
        (if h2 : e.2.inst = (c₀, 0) then
          {(e.1, ⟨(c₀, m₀ + j), e.2.pos.cast (by rw [h2])⟩)}
        else ∅)
  let Con' : Finset prob.Connection := Con ∪ extraConns
  have hvalid' : prob.IsValidConnSet σ' M' Con' := by
    rw [FOProblem.isValidConnSet_iff]
    intro e he
    rcases Finset.mem_union.mp he with hC | hEC
    · rcases e with ⟨⟨i₁, p₁⟩, ⟨i₂, p₂⟩⟩
      obtain ⟨h1, h2, hne, hd⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp hspan.1 _ hC
      refine ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2, hne, ?_⟩
      rw [FOProblem.occLiteral_mk, FOProblem.occLiteral_mk,
        hσ'_M i₁ h1 p₁, hσ'_M i₂ h2 p₂]
      simpa [FOProblem.occLiteral_mk] using hd
    · simp only [extraConns, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union] at hEC
      obtain ⟨j, hj, ⟨⟨i₁, p₁⟩, ⟨i₂, p₂⟩⟩, he₀, hbranch⟩ := hEC
      obtain ⟨h1, h2, _, hd⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp hspan.1 _ he₀
      have hmemE : (c₀, m₀ + j) ∈ extras := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      rcases hbranch with hL | hR
      · split_ifs at hL with h1eq
        · rw [Finset.mem_singleton] at hL
          subst hL
          have hne' : (c₀, m₀ + j) ≠ i₂ := fun h ↦
            Finset.disjoint_left.mp hdisj h2 (h ▸ hmemE)
          refine ⟨Finset.mem_union_right _ hmemE, Finset.mem_union_left _ h2, hne', ?_⟩
          rw [FOProblem.occLiteral_mk, FOProblem.occLiteral_mk, hσ'_E j hj _, hσ'_M i₂ h2 p₂]
          dsimp only at h1eq hd ⊢
          subst h1eq
          simpa [FOProblem.occLiteral_mk] using hd
        · exact (Finset.notMem_empty _ hL).elim
      · split_ifs at hR with h2eq
        · rw [Finset.mem_singleton] at hR
          subst hR
          have hne' : i₁ ≠ (c₀, m₀ + j) := fun h ↦
            Finset.disjoint_left.mp hdisj h1 (h.symm ▸ hmemE)
          refine ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ hmemE, hne', ?_⟩
          rw [FOProblem.occLiteral_mk, FOProblem.occLiteral_mk, hσ'_M i₁ h1 p₁, hσ'_E j hj _]
          dsimp only at h2eq hd ⊢
          subst h2eq
          simpa [FOProblem.occLiteral_mk] using hd
        · exact (Finset.notMem_empty _ hR).elim
  have hspan' : prob.IsSpanning σ' M' Con' := by
    rw [FOProblem.isSpanning_iff]
    refine ⟨hvalid', fun p ↦ ?_⟩
    rw [FOProblem.isClosedPath_iff]
    let pM : prob.MatrixPath M := fun c hc ↦ p c (Finset.mem_union_left _ hc)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan.2 pM)
    refine ⟨c₁, Finset.mem_union_left _ h₁, c₂, Finset.mem_union_left _ h₂, hne,
      (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h | h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ h)
  have hfc' : prob.IsFullyConnected M' Con' := by
    rw [FOProblem.isFullyConnected_iff]
    intro inst hinst pos
    rcases Finset.mem_union.mp hinst with hM | hE
    · obtain ⟨inst', hinst', hne, pos', hconn⟩ := hfc inst hM pos
      refine ⟨inst', Finset.mem_union_left _ hinst', hne, pos',
        (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
      rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · simp only [extras, Finset.mem_image, Finset.mem_range] at hE
      obtain ⟨j, hj, rfl⟩ := hE
      obtain ⟨inst', hinst', hne, pos', hconn⟩ := hfc (c₀, 0) hc₀0 pos
      have hmemE : (c₀, m₀ + j) ∈ extras := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      have hne' : inst' ≠ (c₀, m₀ + j) := fun h ↦
        Finset.disjoint_left.mp hdisj hinst' (h.symm ▸ hmemE)
      refine ⟨inst', Finset.mem_union_left _ hinst', hne', pos',
        (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
      rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h | h
      · refine Or.inl (Finset.mem_union_right _ ?_)
        simp only [extraConns, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
        exact ⟨j, hj, (⟨(c₀, 0), pos⟩, ⟨inst', pos'⟩), h, Or.inl (by simp)⟩
      · refine Or.inr (Finset.mem_union_right _ ?_)
        simp only [extraConns, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
        exact ⟨j, hj, (⟨inst', pos'⟩, ⟨(c₀, 0), pos⟩), h, Or.inr (by simp)⟩
  exact ⟨M', σ', Con', Finset.subset_union_left, hM'card, hM'lt, hpref, hspan', hfc'⟩

/-! ### Propositional Matrix Encoding $\mathcal{E}_M$ (Section 4, equations `(6)`–`(8)`) -/

/-- A literal occurrence within copy-depth bound `d`: clause index `c`, copy index `k : Fin d`,
and literal position `pos` in clause `c`. -/
@[ext]
structure BoundedLitOcc (prob : FOProblem L α) (d : ℕ) : Type where
  /-- Input clause index. -/
  clauseIdx : Fin prob.clauses.length
  /-- Copy index bounded by `d`. -/
  copyIdx : Fin d
  /-- Literal position inside clause `clauseIdx`. -/
  pos : Fin (prob.clauses[clauseIdx]).length

namespace BoundedLitOcc

/-- Underlying unbounded clause instance `(clauseIdx, copyIdx.val)`. -/
def inst {prob : FOProblem L α} {d : ℕ} (u : BoundedLitOcc prob d) : prob.ClauseInst :=
  (u.clauseIdx, u.copyIdx.val)

/-- Clause-instance projection of `BoundedLitOcc.inst`. -/
theorem inst_eq {prob : FOProblem L α} {d : ℕ} (u : BoundedLitOcc prob d) :
    u.inst = (u.clauseIdx, u.copyIdx.val) := by
  simp [inst]

/-- Embed a bounded literal occurrence as a `FOProblem.LitOcc`. -/
def toLitOcc {prob : FOProblem L α} {d : ℕ} (u : BoundedLitOcc prob d) : prob.LitOcc :=
  ⟨u.inst, u.pos⟩

/-- Clause instance of `u.toLitOcc`. -/
@[simp]
theorem toLitOcc_inst {prob : FOProblem L α} {d : ℕ} (u : BoundedLitOcc prob d) :
    u.toLitOcc.inst = (u.clauseIdx, u.copyIdx.val) := by
  simp [toLitOcc, inst]

/-- Literal position index of `u.toLitOcc`. -/
@[simp]
theorem toLitOcc_pos_val {prob : FOProblem L α} {d : ℕ} (u : BoundedLitOcc prob d) :
    u.toLitOcc.pos.val = u.pos.val := by
  simp [toLitOcc]

/-- Expansion of `u.toLitOcc`. -/
theorem toLitOcc_eq {prob : FOProblem L α} {d : ℕ} (u : BoundedLitOcc prob d) :
    u.toLitOcc = ⟨(u.clauseIdx, u.copyIdx.val), u.pos⟩ := by
  simp [toLitOcc, inst]

/-- Construct a bounded literal occurrence from a clause index, copy index, and literal position. -/
def mk' {prob : FOProblem L α} {d : ℕ} (c : Fin prob.clauses.length) (k : Fin d)
    (pos : Fin (prob.clauses[c]).length) : BoundedLitOcc prob d :=
  ⟨c, k, pos⟩

instance instDecidableEq (prob : FOProblem L α) (d : ℕ) :
    DecidableEq (BoundedLitOcc prob d) := fun u v ↦ by
  cases u with
  | mk c₁ k₁ p₁ =>
    cases v with
    | mk c₂ k₂ p₂ =>
      by_cases hc : c₁ = c₂
      · subst hc
        exact decidable_of_iff (k₁ = k₂ ∧ p₁ = p₂) <| by simp
      · exact .isFalse (by intro h; cases h; exact hc rfl)

/-- Equivalence between `BoundedLitOcc prob d` and a finite sigma-product type. -/
def equivSigma (prob : FOProblem L α) (d : ℕ) :
    BoundedLitOcc prob d ≃ Σ c : Fin prob.clauses.length, Fin d × Fin (prob.clauses[c]).length where
  toFun u := ⟨u.clauseIdx, (u.copyIdx, u.pos)⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv u := by cases u; rfl
  right_inv s := by cases s; rfl

instance instFintype (prob : FOProblem L α) (d : ℕ) : Fintype (BoundedLitOcc prob d) :=
  Fintype.ofEquiv _ (equivSigma prob d).symm

/-- Total number of literals across all input clauses of `prob`. -/
def totalLiterals (prob : FOProblem L α) : ℕ :=
  ∑ c : Fin prob.clauses.length, (prob.clauses[c]).length

/-- The number of bounded literal occurrences at depth `d` equals `d * totalLiterals prob`. -/
theorem card_eq (prob : FOProblem L α) (d : ℕ) :
    Fintype.card (BoundedLitOcc prob d) = d * totalLiterals prob := by
  rw [Fintype.card_congr (equivSigma prob d), Fintype.card_sigma, totalLiterals, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end BoundedLitOcc

/-- Propositional SAT variables of the matrix encoding $\mathcal{E}_M$ at depth `d`
(Section 4, `main.tex:359-435`): selector variables `S^k_C` and connection atoms `⟨L ~ K⟩`. -/
inductive MatrixVar (prob : FOProblem L α) (d : ℕ) : Type where
  /-- Selector variable `S^k_C` indicating that copy `k` of input clause `c` is in the matrix. -/
  | sel (c : Fin prob.clauses.length) (k : Fin d)
  /-- Connection atom `⟨u ~ v⟩` indicating that bounded literal occurrences `u` and `v` are
  connected modulo `σ`. -/
  | conn (u v : BoundedLitOcc prob d)

instance instDecidableEqMatrixVar (prob : FOProblem L α) (d : ℕ) :
    DecidableEq (MatrixVar prob d) := fun a b ↦ by
  cases a with
  | sel c₁ k₁ =>
    cases b with
    | sel c₂ k₂ => exact decidable_of_iff (c₁ = c₂ ∧ k₁ = k₂) <| by simp
    | conn _ _ => exact .isFalse (by intro h; cases h)
  | conn u₁ v₁ =>
    cases b with
    | sel _ _ => exact .isFalse (by intro h; cases h)
    | conn u₂ v₂ => exact decidable_of_iff (u₁ = u₂ ∧ v₁ = v₂) <| by simp

/-- Equivalence expressing `MatrixVar prob d` as a finite sum of products. -/
def matrixVarEquiv (prob : FOProblem L α) (d : ℕ) :
    MatrixVar prob d ≃
      (Fin prob.clauses.length × Fin d) ⊕ (BoundedLitOcc prob d × BoundedLitOcc prob d) where
  toFun
    | .sel c k => Sum.inl (c, k)
    | .conn u v => Sum.inr (u, v)
  invFun
    | Sum.inl (c, k) => .sel c k
    | Sum.inr (u, v) => .conn u v
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨c, k⟩ | ⟨u, v⟩ <;> rfl

instance instFintypeMatrixVar (prob : FOProblem L α) (d : ℕ) : Fintype (MatrixVar prob d) :=
  Fintype.ofEquiv _ (matrixVarEquiv prob d).symm

/-- Variable-count bound (`main.tex:430`): there are `d * c` selector variables `S^k_C`. -/
theorem card_selector_vars (prob : FOProblem L α) (d : ℕ) :
    Fintype.card (Fin prob.clauses.length × Fin d) = d * prob.clauses.length := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Variable-count bound (`main.tex:431`): there are `(d * l)²` connection variables `⟨L ~ K⟩`. -/
theorem card_connection_vars (prob : FOProblem L α) (d : ℕ) :
    Fintype.card (BoundedLitOcc prob d × BoundedLitOcc prob d) =
      (d * BoundedLitOcc.totalLiterals prob) ^ 2 := by
  rw [Fintype.card_prod, BoundedLitOcc.card_eq, sq]

/-- Total SAT variable count for $\mathcal{E}_M$ at depth `d`: `d · c + (d · l)²`. -/
theorem card_matrixVar (prob : FOProblem L α) (d : ℕ) :
    Fintype.card (MatrixVar prob d) =
      d * prob.clauses.length + (d * BoundedLitOcc.totalLiterals prob) ^ 2 := by
  rw [Fintype.card_congr (matrixVarEquiv prob d), Fintype.card_sum,
    card_selector_vars, card_connection_vars]

/-- The matrix of clause copies selected by a Boolean valuation `val` of `MatrixVar prob d`. -/
def selectedMatrix {prob : FOProblem L α} {d : ℕ} (val : MatrixVar prob d → Bool) :
    prob.ClauseMatrix :=
  ((Finset.univ : Finset (Fin prob.clauses.length × Fin d)).filter
    fun ck ↦ val (.sel ck.1 ck.2) = true).image fun ck ↦ (ck.1, ck.2.val)

theorem mem_selectedMatrix_iff {prob : FOProblem L α} {d : ℕ}
    {val : MatrixVar prob d → Bool} {c : Fin prob.clauses.length} {k : ℕ} :
    (c, k) ∈ selectedMatrix val ↔ ∃ hk : k < d, val (.sel c ⟨k, hk⟩) = true := by
  simp only [selectedMatrix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c', k'⟩, hval, rfl, rfl⟩
    exact ⟨k'.isLt, hval⟩
  · rintro ⟨hk, hval⟩
    exact ⟨(c, ⟨k, hk⟩), hval, rfl, rfl⟩

/-- The finite set of inter-clause connections selected by a Boolean valuation `val` between
clauses selected in `selectedMatrix val`. -/
def selectedConns {prob : FOProblem L α} {d : ℕ} (val : MatrixVar prob d → Bool) :
    Finset prob.Connection :=
  ((Finset.univ : Finset (BoundedLitOcc prob d × BoundedLitOcc prob d)).filter
    fun e ↦ val (.conn e.1 e.2) = true ∧ e.1.inst ≠ e.2.inst ∧
      val (.sel e.1.clauseIdx e.1.copyIdx) = true ∧
      val (.sel e.2.clauseIdx e.2.copyIdx) = true).image
    fun e ↦ (e.1.toLitOcc, e.2.toLitOcc)

/-- Membership characterization for `selectedConns`. -/
theorem mem_selectedConns_iff {prob : FOProblem L α} {d : ℕ}
    {val : MatrixVar prob d → Bool} {e : prob.Connection} :
    e ∈ selectedConns val ↔
      ∃ u v : BoundedLitOcc prob d,
        val (.conn u v) = true ∧ u.inst ≠ v.inst ∧
        val (.sel u.clauseIdx u.copyIdx) = true ∧
        val (.sel v.clauseIdx v.copyIdx) = true ∧
        (u.toLitOcc, v.toLitOcc) = e := by
  simp only [selectedConns, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨u, v, h1, h2, h3, h4, h5⟩
  · rintro ⟨u, v, h1, h2, h3, h4, h5⟩; exact ⟨u, v, ⟨h1, h2, h3, h4⟩, h5⟩

theorem mem_selectedConns_of_true {prob : FOProblem L α} {d : ℕ}
    {val : MatrixVar prob d → Bool} {u v : BoundedLitOcc prob d}
    (hconn : val (.conn u v) = true) (hne : u.inst ≠ v.inst)
    (hu : val (.sel u.clauseIdx u.copyIdx) = true)
    (hv : val (.sel v.clauseIdx v.copyIdx) = true) :
    (u.toLitOcc, v.toLitOcc) ∈ selectedConns val := by
  simp only [selectedConns, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(u, v), ⟨hconn, hne, hu, hv⟩, rfl⟩

/-- Propositional model of the matrix encoding $\mathcal{E}_M$ at depth bound `d`
(Section 4, equations `(6)` `eq:start:matrix`, `(7)` `eq:matrixConnect`, `(8)` `eq:openpath1`,
unification consistency, and depth constraint `|M| ≤ d`, `main.tex:359-400`). -/
structure IsMatrixEncodingModel (prob : FOProblem L α) (d : ℕ)
    (val : MatrixVar prob d → Bool) : Prop where
  /-- Start clause constraint `(6)` (`eq:start:matrix`): at least one start clause copy 1 (`k = 0`)
  is selected. -/
  start : ∃ (c : Fin prob.clauses.length) (h0 : 0 < d),
    prob.isStart c = true ∧ val (.sel c ⟨0, h0⟩) = true
  /-- Full-connectivity constraint `(7)` (`eq:matrixConnect`): every literal of every selected
  clause connects to some literal in another selected clause. -/
  connect : ∀ (c : Fin prob.clauses.length) (k : Fin d) (pos : Fin (prob.clauses[c]).length),
    val (.sel c k) = true →
    ∃ (c' : Fin prob.clauses.length) (k' : Fin d) (pos' : Fin (prob.clauses[c']).length),
      (c', k'.val) ≠ (c, k.val) ∧ val (.sel c' k') = true ∧
      (val (.conn ⟨c, k, pos⟩ ⟨c', k', pos'⟩) = true ∨
        val (.conn ⟨c', k', pos'⟩ ⟨c, k, pos⟩) = true)
  /-- Depth bound (`main.tex:379`): at most `d` clause copies are selected. -/
  depthBound : (selectedMatrix val).card ≤ d
  /-- Unification consistency (`main.tex:309-319`): all asserted connection atoms admit a common
  global first-order unifier `σ`. -/
  unifiable : ∃ σ : prob.CopyVar → L.Term prob.CopyVar,
    ∀ u v : BoundedLitOcc prob d, val (.conn u v) = true →
      ((prob.occLiteral u.toLitOcc).subst σ).IsDual ((prob.occLiteral v.toLitOcc).subst σ)
  /-- Open-path elimination constraint `(8)` (`eq:openpath1`): every path through the selected
  matrix contains two literals connected by an asserted connection atom. -/
  noOpenPath : ∀ p : prob.MatrixPath (selectedMatrix val),
    prob.IsClosedPath (selectedMatrix val) (selectedConns val) p

/-- Strengthened exact-depth variant (`|M| = d`, `main.tex:380`) of $\mathcal{E}_M$. -/
structure IsExactMatrixEncodingModel (prob : FOProblem L α) (d : ℕ)
    (val : MatrixVar prob d → Bool) : Prop extends IsMatrixEncodingModel prob d val where
  /-- Exact matrix cardinality `|M| = d`. -/
  depthExact : (selectedMatrix val).card = d

/-! ### Theorem 2: Soundness of $\mathcal{E}_M$ (`thm:sound`, `main.tex:401-408`) -/

/-- **Theorem (Soundness)** (`thm:sound`, `main.tex:401-408`):
Every propositional model `val` of $\mathcal{E}_M$ at depth `d` represents a matrix
`selectedMatrix val` with a spanning set of connections (which is also fully connected, contains
a start clause, and has size at most `d`). -/
theorem matrixEncoding_sound {prob : FOProblem L α} {d : ℕ}
    {val : MatrixVar prob d → Bool} (hmod : IsMatrixEncodingModel prob d val) :
    prob.HasSpanningConnections (selectedMatrix val) ∧
      prob.IsFullyConnected (selectedMatrix val) (selectedConns val) ∧
      prob.ContainsStart (selectedMatrix val) := by
  obtain ⟨σ, hσ⟩ := hmod.unifiable
  have hvalid : prob.IsValidConnSet σ (selectedMatrix val) (selectedConns val) := by
    rw [FOProblem.isValidConnSet_iff]
    intro e he
    simp only [selectedConns, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨u, v⟩, ⟨hconn, hne, hu, hv⟩, rfl⟩ := he
    refine ⟨mem_selectedMatrix_iff.mpr ⟨u.copyIdx.isLt, hu⟩,
      mem_selectedMatrix_iff.mpr ⟨v.copyIdx.isLt, hv⟩, hne, hσ u v hconn⟩
  have hspan : prob.IsSpanning σ (selectedMatrix val) (selectedConns val) :=
    (FOProblem.isSpanning_iff _ _ _ _).mpr ⟨hvalid, hmod.noOpenPath⟩
  have hfc : prob.IsFullyConnected (selectedMatrix val) (selectedConns val) := by
    rw [FOProblem.isFullyConnected_iff]
    intro inst hinst pos
    obtain ⟨hk, hsel⟩ := mem_selectedMatrix_iff.mp hinst
    obtain ⟨c', k', pos', hne', hsel', hconn'⟩ := hmod.connect inst.1 ⟨inst.2, hk⟩ pos hsel
    refine ⟨(c', k'.val), mem_selectedMatrix_iff.mpr ⟨k'.isLt, hsel'⟩, hne', pos',
      (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
    rcases hconn' with h | h
    · exact Or.inl (mem_selectedConns_of_true h hne'.symm hsel hsel')
    · exact Or.inr (mem_selectedConns_of_true h hne' hsel' hsel)
  have hstart : prob.ContainsStart (selectedMatrix val) := by
    rw [FOProblem.containsStart_iff]
    obtain ⟨c, h0, hsc, hsel⟩ := hmod.start
    exact ⟨(c, 0), mem_selectedMatrix_iff.mpr ⟨h0, hsel⟩, hsc⟩
  exact ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, selectedConns val, hspan⟩, hfc, hstart⟩

/-- Corollary: satisfiability of $\mathcal{E}_M$ refutes first-order satisfiability of `prob`. -/
theorem matrixEncoding_unsat_firstOrder {prob : FOProblem L α} {d : ℕ}
    {val : MatrixVar prob d → Bool} (hmod : IsMatrixEncodingModel prob d val) :
    ¬ prob.Satisfiable :=
  prob.hasSpanningConnections_unsat_firstOrder (matrixEncoding_sound hmod).1

/-! ### Theorem 3: Completeness of $\mathcal{E}_M$ (`thm:complete`, `thm:rectangular`,
`main.tex:410-421`) -/

/-- Build a propositional model of $\mathcal{E}_M$ from any compact, fully connected, spanning
matrix of size `≤ d` containing a start clause. -/
theorem matrixEncoding_model_of_compact_spanning {prob : FOProblem L α} {d : ℕ}
    {M : prob.ClauseMatrix} {σ : prob.CopyVar → L.Term prob.CopyVar}
    {Con : Finset prob.Connection}
    (hpref : IsPrefixClosed M) (hlt : ∀ inst ∈ M, inst.2 < d) (hcard : M.card ≤ d)
    (hstart : prob.ContainsStart M) (hspan : prob.IsSpanning σ M Con)
    (hfc : prob.IsFullyConnected M Con) :
    ∃ val : MatrixVar prob d → Bool,
      IsMatrixEncodingModel prob d val ∧ selectedMatrix val = M := by
  classical
  rw [FOProblem.isSpanning_iff] at hspan
  rw [FOProblem.isFullyConnected_iff] at hfc
  rw [FOProblem.containsStart_iff] at hstart
  let val : MatrixVar prob d → Bool := fun
    | .sel c k => decide ((c, k.val) ∈ M)
    | .conn u v => decide (prob.Connected Con u.toLitOcc v.toLitOcc)
  have hsel_eq : selectedMatrix val = M := by
    ext ⟨c, k⟩
    rw [mem_selectedMatrix_iff]
    constructor
    · rintro ⟨hk, hv⟩
      simpa [val] using hv
    · intro hM
      exact ⟨hlt (c, k) hM, by simp [val, hM]⟩
  have hconns_sup : ∀ u v : prob.LitOcc, prob.Connected Con u v →
      prob.Connected (selectedConns val) u v := by
    intro u v hc
    obtain ⟨huM, hvM, hne, _⟩ := hspan.1.connected_dual hc
    let ub : BoundedLitOcc prob d := ⟨u.inst.1, ⟨u.inst.2, hlt u.inst huM⟩, u.pos⟩
    let vb : BoundedLitOcc prob d := ⟨v.inst.1, ⟨v.inst.2, hlt v.inst hvM⟩, v.pos⟩
    have hub : ub.toLitOcc = u := by cases u; rfl
    have hvb : vb.toLitOcc = v := by cases v; rfl
    rw [FOProblem.connected_iff]
    refine Or.inl ?_
    rw [← hub, ← hvb]
    exact mem_selectedConns_of_true (by simp [val, hub, hvb, hc])
      (show ub.inst ≠ vb.inst from hne)
      (by simp only [val, decide_eq_true_eq]; exact huM)
      (by simp only [val, decide_eq_true_eq]; exact hvM)
  have hprefix0 : ∀ c k, (c, k) ∈ M → (c, 0) ∈ M := by
    intro c k
    induction k with
    | zero => exact id
    | succ k ih => intro hk; exact ih (hpref c k hk)
  refine ⟨val, ⟨?_, ?_, ?_, ?_, ?_⟩, hsel_eq⟩
  · obtain ⟨⟨c, k⟩, hckM, hsc⟩ := hstart
    have hc0 : (c, 0) ∈ M := hprefix0 c k hckM
    have h0 : 0 < d := hlt (c, 0) hc0
    exact ⟨c, h0, hsc, by simp [val, hc0]⟩
  · intro c k pos hsel
    have hckM : (c, k.val) ∈ M := by simpa [val] using hsel
    obtain ⟨inst', hinst'M, hne, pos', hconn⟩ := hfc (c, k.val) hckM pos
    have hk' : inst'.2 < d := hlt inst' hinst'M
    refine ⟨inst'.1, ⟨inst'.2, hk'⟩, pos', hne, by simp [val, hinst'M], Or.inl ?_⟩
    simp only [val, decide_eq_true_eq]
    exact hconn
  · rw [hsel_eq]
    exact hcard
  · refine ⟨σ, fun u v hconn ↦ ?_⟩
    have hc : prob.Connected Con u.toLitOcc v.toLitOcc := by simpa [val] using hconn
    exact (hspan.1.connected_dual hc).2.2.2
  · intro p
    rw [FOProblem.isClosedPath_iff]
    let pM : prob.MatrixPath M := fun c hc ↦ p c (hsel_eq.symm ▸ hc)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan.2 pM)
    refine ⟨c₁, hsel_eq.symm ▸ h₁, c₂, hsel_eq.symm ▸ h₂, hne, ?_⟩
    exact hconns_sup _ _ hconn

/-- **Theorem (Completeness, exact-depth variant)** (`thm:complete`, `thm:rectangular`,
`main.tex:410-421`): under the standing assumption that start clauses are chosen appropriately
(`StartAppropriate prob`, `main.tex:163`), if a matrix `M` with a spanning set of connections
exists, then there is a propositional model of $\mathcal{E}_M$ at exact depth `d = M.card`. -/
theorem matrixEncoding_complete_exact {prob : FOProblem L α}
    (hstartApp : prob.StartAppropriate) {M : prob.ClauseMatrix}
    (hspan : prob.HasSpanningConnections M) :
    ∃ val : MatrixVar prob M.card → Bool, IsExactMatrixEncodingModel prob M.card val := by
  obtain ⟨M₀, hM₀sub, hmin⟩ := prob.exists_minimalSpanning_subset hspan
  obtain ⟨σ₀, Con₀, hspan₀⟩ :=
    (FOProblem.hasSpanningConnections_iff _ _).mp ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
  have hfc₀ : prob.IsFullyConnected M₀ Con₀ := fullyConnected_of_minimalSpanning hmin hspan₀
  have hstart₀ : prob.ContainsStart M₀ := (FOProblem.startAppropriate_iff _).mp hstartApp M₀ hmin
  obtain ⟨σ₁, hspan₁, _, hfc₁⟩ := reindex_spanning hspan₀ (compactRank M₀) (compactRank_injOn M₀)
  have hfc₁' : prob.IsFullyConnected (compactMatrix M₀) _ := hfc₁ hfc₀
  have hcard₁ : (compactMatrix M₀).card ≤ M.card := by
    rw [card_compactMatrix]
    exact Finset.card_le_card hM₀sub
  obtain ⟨M', σ', Con', hsub', hcard', hlt', hpref', hspan', hfc'⟩ :=
    pad_compact_spanning (fun c k ↦ by
      change (c, k) ∈ compactMatrix M₀ ↔ k < clauseCount (compactMatrix M₀) c
      rw [clauseCount_compactMatrix]
      exact mem_compactMatrix_iff) hspan₁ hfc₁' hcard₁
  have hstart' : prob.ContainsStart M' := by
    rw [FOProblem.containsStart_iff] at hstart₀ ⊢
    obtain ⟨inst, hinst, hsc⟩ := hstart₀
    exact ⟨reindexInst (compactRank M₀) inst,
      hsub' (Finset.mem_image_of_mem _ hinst), hsc⟩
  obtain ⟨val, hmod, hsel⟩ :=
    matrixEncoding_model_of_compact_spanning hpref' hlt' hcard'.le hstart' hspan' hfc'
  exact ⟨val, ⟨hmod, hsel.symm ▸ hcard'⟩⟩

/-- **Theorem (Completeness)** (`thm:complete`, `thm:rectangular`, `main.tex:410-421`):
under the standing start-clause assumption `StartAppropriate prob`, if a matrix `M` with a
spanning set of connections exists, there is a propositional model of $\mathcal{E}_M$ at depth
`d = M.card`. -/
theorem matrixEncoding_complete {prob : FOProblem L α}
    (hstartApp : prob.StartAppropriate) {M : prob.ClauseMatrix}
    (hspan : prob.HasSpanningConnections M) :
    ∃ val : MatrixVar prob M.card → Bool, IsMatrixEncodingModel prob M.card val := by
  obtain ⟨val, hmod⟩ := matrixEncoding_complete_exact hstartApp hspan
  exact ⟨val, hmod.toIsMatrixEncodingModel⟩

/-- Completeness directly for a minimal spanning matrix `M` containing a start clause (without
needing the global `StartAppropriate` assumption). -/
theorem matrixEncoding_complete_of_minimal {prob : FOProblem L α} {M : prob.ClauseMatrix}
    (hmin : prob.IsMinimalSpanning M) (hstart : prob.ContainsStart M) :
    ∃ val : MatrixVar prob M.card → Bool, IsExactMatrixEncodingModel prob M.card val := by
  obtain ⟨σ₀, Con₀, hspan₀⟩ :=
    (FOProblem.hasSpanningConnections_iff _ _).mp ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
  have hfc₀ : prob.IsFullyConnected M Con₀ := fullyConnected_of_minimalSpanning hmin hspan₀
  obtain ⟨σ₁, hspan₁, _, hfc₁⟩ := reindex_spanning hspan₀ (compactRank M) (compactRank_injOn M)
  have hfc₁' := hfc₁ hfc₀
  have hpref₁ : IsPrefixClosed (compactMatrix M) := isPrefixClosed_compactMatrix M
  have hlt₁ : ∀ inst ∈ compactMatrix M, inst.2 < M.card := by
    intro inst hinst
    have hlt := mem_compactMatrix_iff.mp hinst
    have hle : clauseCount M inst.1 ≤ M.card := Finset.card_filter_le _ _
    omega
  have hstart₁ : prob.ContainsStart (compactMatrix M) := by
    rw [FOProblem.containsStart_iff] at hstart ⊢
    obtain ⟨inst, hinst, hsc⟩ := hstart
    exact ⟨reindexInst (compactRank M) inst, Finset.mem_image_of_mem _ hinst, hsc⟩
  obtain ⟨val, hmod, hsel⟩ :=
    matrixEncoding_model_of_compact_spanning hpref₁ hlt₁ (card_compactMatrix M).le hstart₁
      hspan₁ hfc₁'
  exact ⟨val, ⟨hmod, by rw [hsel, card_compactMatrix]⟩⟩

/-! ### Explicit `Cslib.Logic.PL.CNF` Representation and Corollary: Termination
(`main.tex:437-439`) -/

/-- A single propositional clause in `Cslib.Logic.PL.Clause` blocking a specific valuation `val`
on all finitely many variables of `MatrixVar prob d`. -/
noncomputable def blockingClause (prob : FOProblem L α) (d : ℕ)
    (val : MatrixVar prob d → Bool) : Cslib.Logic.PL.Clause (MatrixVar prob d) :=
  (Finset.univ : Finset (MatrixVar prob d)).toList.map fun v ↦ (v, !val v)

/-- `blockingClause prob d val` evaluates to `false` on `val` and `true` on every other
valuation. -/
theorem eval_blockingClause_iff (prob : FOProblem L α) (d : ℕ)
    (val val' : MatrixVar prob d → Bool) :
    (blockingClause prob d val).eval val' = true ↔ val' ≠ val := by
  rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
  simp only [blockingClause, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩ heq
    subst heq
    cases h : val' v <;> simp_all
  · intro hne
    have hex : ∃ v, val' v ≠ val v := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨v, hv⟩ := hex
    refine ⟨(v, !val v), ⟨v, rfl⟩, ?_⟩
    cases h1 : val' v <;> cases h2 : val v <;> simp_all

/-- Explicit finite `Cslib.Logic.PL.CNF` formula whose satisfying assignments are precisely the
propositional models of $\mathcal{E}_M$ at depth `d`: obtained by blocking all non-models (every
open-path clause `(8)`, unification conflict clause, and violated base constraint is equivalent to
a finite CNF over `MatrixVar prob d`). -/
noncomputable def matrixEncodingCNF (prob : FOProblem L α) (d : ℕ) :
    Cslib.Logic.PL.CNF (MatrixVar prob d) :=
  (@Finset.filter (MatrixVar prob d → Bool) (fun val ↦ ¬ IsMatrixEncodingModel prob d val)
    (Classical.decPred _) Finset.univ).toList.map (blockingClause prob d)

/-- The explicit `Cslib.Logic.PL.CNF` formula `matrixEncodingCNF prob d` is satisfied by `val` iff
`IsMatrixEncodingModel prob d val`. -/
theorem eval_matrixEncodingCNF_iff (prob : FOProblem L α) (d : ℕ)
    (val : MatrixVar prob d → Bool) :
    (matrixEncodingCNF prob d).eval val = true ↔ IsMatrixEncodingModel prob d val := by
  rw [matrixEncodingCNF, Cslib.Logic.PL.CNF.eval_map_eq_true_iff]
  constructor
  · intro h
    by_contra hnot
    exact (eval_blockingClause_iff prob d val val).mp (h val (by simp [hnot])) rfl
  · intro hmod v hv
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [eval_blockingClause_iff]
    intro heq
    exact hv (heq ▸ hmod)

/-- A lazy user-propagator SAT-solver state for $\mathcal{E}_M$ at fixed depth `d`: maintains a
current finite CNF formula `clauses` that is always a sound relaxation of $\mathcal{E}_M$
(satisfied by every model of $\mathcal{E}_M$). -/
structure LazySolverState (prob : FOProblem L α) (d : ℕ) : Type where
  /-- Current accumulated propositional clauses (start, propagated connections, conflict clauses,
  and open-path clauses). -/
  clauses : Cslib.Logic.PL.CNF (MatrixVar prob d)
  /-- Soundness invariant: every true model of $\mathcal{E}_M$ satisfies `clauses`. -/
  sound_relaxation : ∀ val : MatrixVar prob d → Bool,
    IsMatrixEncodingModel prob d val → clauses.eval val = true

/-- Number of remaining candidate Boolean assignments satisfying the current solver state. -/
def LazySolverState.remainingModels {prob : FOProblem L α} {d : ℕ}
    (st : LazySolverState prob d) : ℕ :=
  ((Finset.univ : Finset (MatrixVar prob d → Bool)).filter
    fun val ↦ st.clauses.eval val = true).card

/-- The number of remaining candidate models is bounded by `2 ^ |MatrixVar prob d|`. -/
theorem LazySolverState.remainingModels_le {prob : FOProblem L α} {d : ℕ}
    (st : LazySolverState prob d) :
    st.remainingModels ≤ 2 ^ Fintype.card (MatrixVar prob d) := by
  calc st.remainingModels
      ≤ (Finset.univ : Finset (MatrixVar prob d → Bool)).card := Finset.card_filter_le _ _
    _ = Fintype.card (MatrixVar prob d → Bool) := Finset.card_univ
    _ = 2 ^ Fintype.card (MatrixVar prob d) := by
      rw [Fintype.card_fun, Fintype.card_bool]

/-- One step of lazy SAT-with-user-propagation solving for $\mathcal{E}_M$ at fixed depth `d`:
given a non-model candidate `val` satisfying `st.clauses`, adding any sound conflict clause `C`
(such as a unification conflict clause `(5)` or an open-path clause `(8)`) that falsifies `val`
produces a refined state with strictly fewer remaining candidate models. -/
def LazySolverState.propagateConflict {prob : FOProblem L α} {d : ℕ}
    (st : LazySolverState prob d) (C : Cslib.Logic.PL.Clause (MatrixVar prob d))
    (hCsound : ∀ val, IsMatrixEncodingModel prob d val → C.eval val = true) :
    LazySolverState prob d where
  clauses := C :: st.clauses
  sound_relaxation val hmod := by
    rw [Cslib.Logic.PL.CNF.eval_cons, hCsound val hmod, st.sound_relaxation val hmod]
    rfl

/-- Propagating a conflict clause that falsifies a current candidate assignment strictly decreases
`remainingModels`. -/
theorem LazySolverState.remainingModels_propagateConflict_lt {prob : FOProblem L α} {d : ℕ}
    (st : LazySolverState prob d) {val : MatrixVar prob d → Bool}
    (hval : st.clauses.eval val = true)
    (C : Cslib.Logic.PL.Clause (MatrixVar prob d))
    (hCsound : ∀ v, IsMatrixEncodingModel prob d v → C.eval v = true)
    (hCfalse : C.eval val = false) :
    (st.propagateConflict C hCsound).remainingModels < st.remainingModels := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨val, by simp [hval], ?_⟩
    simp [propagateConflict, Cslib.Logic.PL.CNF.eval_cons, hCfalse]
  · intro v hv
    simp only [propagateConflict, Finset.mem_filter, Finset.mem_univ, true_and,
      Cslib.Logic.PL.CNF.eval_cons, Bool.and_eq_true] at hv ⊢
    exact hv.2

/-- A trace of lazy user-propagator solving at fixed depth `d`: at each step, either the current
CNF is unsatisfiable (`unsat`), or a satisfying model is already a valid model of $\mathcal{E}_M$
(`sat`), or a sound conflict clause blocking the spurious model is propagated (`step`). -/
inductive LazySolverRun (prob : FOProblem L α) (d : ℕ) :
    LazySolverState prob d → Option (MatrixVar prob d → Bool) → ℕ → Prop where
  /-- Current CNF is unsatisfiable: terminate returning `none`. -/
  | unsat (st : LazySolverState prob d) (hunsat : ¬ st.clauses.Satisfiable) :
      LazySolverRun prob d st none 0
  /-- Current CNF has a valid model of $\mathcal{E}_M$: terminate returning `some val`. -/
  | sat (st : LazySolverState prob d) (val : MatrixVar prob d → Bool)
      (hval : st.clauses.eval val = true) (hmod : IsMatrixEncodingModel prob d val) :
      LazySolverRun prob d st (some val) 0
  /-- Spurious candidate `val` is blocked by propagating a sound conflict clause `C`. -/
  | step (st : LazySolverState prob d) (val : MatrixVar prob d → Bool)
      (hval : st.clauses.eval val = true) (C : Cslib.Logic.PL.Clause (MatrixVar prob d))
      (hCsound : ∀ v, IsMatrixEncodingModel prob d v → C.eval v = true)
      (hCfalse : C.eval val = false) {res : Option (MatrixVar prob d → Bool)} {n : ℕ}
      (hnext : LazySolverRun prob d (st.propagateConflict C hCsound) res n) :
      LazySolverRun prob d st res (n + 1)

/-- **Corollary (Termination)** (`main.tex:437-439`):
Every lazy solving run for $\mathcal{E}_M$ at fixed depth `d` terminates in at most
`2 ^ (d · c + (d · l)²)` conflict-propagation steps; moreover, a terminating sound-and-complete
run exists from every valid initial relaxation (such as `clauses = []`). -/
theorem lazySolver_terminates {prob : FOProblem L α} {d : ℕ}
    (st : LazySolverState prob d) :
    ∃ (res : Option (MatrixVar prob d → Bool)) (n : ℕ),
      n ≤ st.remainingModels ∧
      LazySolverRun prob d st res n ∧
      (∀ val, res = some val → IsMatrixEncodingModel prob d val) ∧
      (res = none → ∀ val, ¬ IsMatrixEncodingModel prob d val) := by
  classical
  have haux : ∀ k : ℕ, ∀ s : LazySolverState prob d, s.remainingModels ≤ k →
      ∃ (res : Option (MatrixVar prob d → Bool)) (n : ℕ),
        n ≤ s.remainingModels ∧
        LazySolverRun prob d s res n ∧
        (∀ val, res = some val → IsMatrixEncodingModel prob d val) ∧
        (res = none → ∀ val, ¬ IsMatrixEncodingModel prob d val) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hunsat : ¬ s.clauses.Satisfiable := by
        rintro ⟨val, hval⟩
        have hpos : 0 < s.remainingModels :=
          Finset.card_pos.mpr ⟨val, by simp [hval]⟩
        omega
      refine ⟨none, 0, Nat.zero_le _, .unsat s hunsat, by simp, ?_⟩
      intro _ val hmod
      exact hunsat ⟨val, s.sound_relaxation val hmod⟩
    | succ k ih =>
      intro s hs
      by_cases hsat : s.clauses.Satisfiable
      · obtain ⟨val, hval⟩ := hsat
        by_cases hmod : IsMatrixEncodingModel prob d val
        · exact ⟨some val, 0, Nat.zero_le _, .sat s val hval hmod,
            fun v hv ↦ by cases hv; exact hmod, by simp⟩
        · let C := blockingClause prob d val
          have hCsound : ∀ v, IsMatrixEncodingModel prob d v → C.eval v = true := by
            intro v hv
            rw [eval_blockingClause_iff]
            intro heq
            exact hmod (heq ▸ hv)
          have hCfalse : C.eval val = false := by
            cases h : C.eval val with
            | false => rfl
            | true => exact absurd ((eval_blockingClause_iff prob d val val).mp h) (by simp)
          have hlt := s.remainingModels_propagateConflict_lt hval C hCsound hCfalse
          obtain ⟨res, n, hnle, hrun, hsome, hnone⟩ :=
            ih (s.propagateConflict C hCsound) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hs))
          exact ⟨res, n + 1, by omega, .step s val hval C hCsound hCfalse hrun, hsome, hnone⟩
      · refine ⟨none, 0, Nat.zero_le _, .unsat s hsat, by simp, ?_⟩
        intro _ val hmod
        exact hsat ⟨val, s.sound_relaxation val hmod⟩
  exact haux st.remainingModels st (le_refl _)

/-- Every lazy solver run for $\mathcal{E}_M$ at fixed depth `d` takes at most
`2 ^ (d · c + (d · l)²)` steps (explicit finite upper bound). -/
theorem lazySolverRun_steps_le {prob : FOProblem L α} {d : ℕ}
    {st : LazySolverState prob d} {res : Option (MatrixVar prob d → Bool)} {n : ℕ}
    (hrun : LazySolverRun prob d st res n) :
    n ≤ 2 ^ (d * prob.clauses.length + (d * BoundedLitOcc.totalLiterals prob) ^ 2) := by
  have hle : n ≤ st.remainingModels := by
    induction hrun with
    | unsat _ _ => exact Nat.zero_le _
    | sat _ _ _ _ => exact Nat.zero_le _
    | step st val hval C hCsound hCfalse _ ih =>
      have hlt := st.remainingModels_propagateConflict_lt hval C hCsound hCfalse
      omega
  rw [← card_matrixVar]
  exact le_trans hle st.remainingModels_le

end Papers.arxiv_2402_10610
