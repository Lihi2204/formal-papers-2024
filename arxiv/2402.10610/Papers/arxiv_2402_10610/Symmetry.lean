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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Redundancy Elimination and Symmetry Avoidance (Sections 6.1–6.3)

This module formalizes Sections 6.1–6.3 (`main.tex:510-590`) of Eisenhofer, Rawson, and Kovács,
*Spanning Matrices via Satisfiability Solving* (`arXiv:2402.10610`):

1. **Multiplicity Symmetry** (Section 6.1, `main.tex:514-524`): clause-index monotonicity
   `S^{i+1}_C ⊩ S^i_C` (`eq:clauseIndexOrder`) preserves completeness of $\mathcal{E}_M$.
2. **Instance Symmetry** (Section 6.2, `main.tex:543-556`): **Lemma (Instance Symmetry)**
   (`instance_symmetry`) and **Corollary (Instance Symmetry Completeness)**
   (`instance_symmetry_completeness`).
3. **Substitution Symmetry** (Section 6.3, `main.tex:559-590`): the substitution-stable
   lexicographic function-symbol order `TermLt` / `TermListLt`, **Lemma (Spanning Order)**
   (`lem:reorder`, `spanning_order`), **Corollary (Substitution Symmetry Completeness)**
   (`substitution_symmetry_completeness`), and combined completeness under all Section 6.1–6.3
   restrictions (`combined_symmetry_completeness`).

## Main definitions

* `Papers.arxiv_2402_10610.IsPrefixClosedModel`: $\mathcal{E}_M$ model obeying
  `\eqref{eq:clauseIndexOrder}`.
* `Papers.arxiv_2402_10610.IsStartMinimalOrder`, `HasInstanceSymmetry`: input-clause order
  with start clauses minimal and instance-symmetry predicate.
* `Papers.arxiv_2402_10610.TermLt`, `TermListLt`, `TermListGe`, `clauseVars`,
  `RespectsSubstOrder`: substitution-stable lexicographic term ordering on clause copies.

## Main results

* `Papers.arxiv_2402_10610.matrixEncoding_prefixClosed_complete`: completeness with
  multiplicity-symmetry constraint `\eqref{eq:clauseIndexOrder}`.
* `Papers.arxiv_2402_10610.instance_symmetry` & `instance_symmetry_completeness`:
  **Lemma (Instance Symmetry)** and **Corollary (Instance Symmetry Completeness)**.
* `Papers.arxiv_2402_10610.termLt_subst`, `spanning_order`,
  `substitution_symmetry_completeness`, `combined_symmetry_completeness`:
  **Lemma (`lem:reorder`)** and **Corollary (Substitution Symmetry Completeness)**.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w

variable {L : Language.{u, v}} {α : Type w}

/-! ### Section 6.1: Multiplicity Symmetry (`eq:clauseIndexOrder`, `main.tex:514-524`) -/

/-- A model `val` of the matrix encoding $\mathcal{E}_M$ satisfies the multiplicity-symmetry
constraint `\eqref{eq:clauseIndexOrder}` (`S^{i+1}_C ⊩ S^i_C`) when selecting copy `i + 1` of
clause `c` implies copy `i` is also selected. -/
def IsPrefixClosedModel (prob : FOProblem L α) (d : ℕ)
    (val : MatrixVar prob d → Bool) : Prop :=
  IsMatrixEncodingModel prob d val ∧
    ∀ (c : Fin prob.clauses.length) (i : ℕ) (hi : i + 1 < d),
      val (.sel c ⟨i + 1, hi⟩) = true → val (.sel c ⟨i, by omega⟩) = true

/-- Characterization of `IsPrefixClosedModel`. -/
theorem isPrefixClosedModel_iff {prob : FOProblem L α} {d : ℕ}
    {val : MatrixVar prob d → Bool} :
    IsPrefixClosedModel prob d val ↔
      IsMatrixEncodingModel prob d val ∧
        ∀ (c : Fin prob.clauses.length) (i : ℕ) (hi : i + 1 < d),
          val (.sel c ⟨i + 1, hi⟩) = true → val (.sel c ⟨i, by omega⟩) = true :=
  Iff.rfl

/-- **Multiplicity Symmetry Completeness** (Section 6.1, `main.tex:514-524`):
adding `\eqref{eq:clauseIndexOrder}` (`S^{i+1}_C ⊩ S^i_C`) to $\mathcal{E}_M$ preserves
completeness whenever `prob.StartAppropriate` holds. -/
theorem matrixEncoding_prefixClosed_complete
    {prob : FOProblem L α} (hstart : prob.StartAppropriate)
    {M : prob.ClauseMatrix} (hspan : prob.HasSpanningConnections M)
    {d : ℕ} (hd : M.card ≤ d) :
    ∃ val : MatrixVar prob d → Bool, IsPrefixClosedModel prob d val := by
  classical
  obtain ⟨M₀, hsub, hmin⟩ := prob.exists_minimalSpanning_subset hspan
  obtain ⟨σ, Con, hspan₀⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp
    ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
  have hfc := fullyConnected_of_minimalSpanning hmin hspan₀
  have hcard₀ : M₀.card ≤ d := le_trans (Finset.card_le_card hsub) hd
  have hst₀ : prob.ContainsStart M₀ := (FOProblem.startAppropriate_iff _).mp hstart M₀ hmin
  let Mc := compactMatrix M₀
  have hprefMc : IsPrefixClosed Mc := isPrefixClosed_compactMatrix M₀
  have hcardMc : Mc.card = M₀.card := card_compactMatrix M₀
  have hlt_d : ∀ inst ∈ Mc, inst.2 < d := by
    intro inst hinst
    have hlt := mem_compactMatrix_iff.mp hinst
    have hle : clauseCount M₀ inst.1 ≤ M₀.card := clauseCount_le_card M₀ inst.1
    omega
  obtain ⟨σc, hspanc_img, _, hfc_img⟩ :=
    reindex_spanning hspan₀ (compactRank M₀) (compactRank_injOn M₀)
  let Conc : Finset prob.Connection :=
    Con.image fun e ↦ (reindexOcc (compactRank M₀) e.1, reindexOcc (compactRank M₀) e.2)
  have hspanc : prob.IsSpanning σc Mc Conc := by
    simpa [Mc, compactMatrix_eq_image, Conc] using hspanc_img
  have hfcMc : prob.IsFullyConnected Mc Conc := by
    simpa [Mc, compactMatrix_eq_image, Conc] using hfc_img hfc
  let val : MatrixVar prob d → Bool := fun
    | .sel c k => decide ((c, k.val) ∈ Mc)
    | .conn u v => decide ((u.toLitOcc, v.toLitOcc) ∈ Conc)
  have hselM : selectedMatrix val = Mc := by
    ext inst
    rw [mem_selectedMatrix_iff]
    simp only [val, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt_d inst h, h⟩⟩
  have hselCon : selectedConns val = Conc := by
    ext ⟨u, v⟩
    rw [mem_selectedConns_iff]
    constructor
    · rintro ⟨bu, bv, hconn, _, _, _, hpair⟩
      simp only [val, decide_eq_true_eq] at hconn
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact hconn
    · intro hmem
      have hvalid := ((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1
      obtain ⟨huM, hvM, hne, _⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp hvalid _ hmem
      let bu : BoundedLitOcc prob d := ⟨u.inst.1, ⟨u.inst.2, hlt_d _ huM⟩, u.pos⟩
      let bv : BoundedLitOcc prob d := ⟨v.inst.1, ⟨v.inst.2, hlt_d _ hvM⟩, v.pos⟩
      refine ⟨bu, bv, by simpa [val, bu, bv, BoundedLitOcc.toLitOcc_eq] using hmem,
        by simpa [bu, bv, BoundedLitOcc.inst_eq] using hne,
        by simp [val, bu, huM], by simp [val, bv, hvM],
        by simp [bu, bv, BoundedLitOcc.toLitOcc_eq]⟩
  refine ⟨val, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨instS, hinstSM₀, hscS⟩ := (FOProblem.containsStart_iff _ _).mp hst₀
    have hpos : 0 < clauseCount M₀ instS.1 :=
      lt_of_le_of_lt (Nat.zero_le _) (compactRank_lt_clauseCount hinstSM₀)
    have h0Mc : (instS.1, 0) ∈ Mc := mem_compactMatrix_iff.mpr hpos
    exact ⟨instS.1, hlt_d _ h0Mc, hscS, by simp [val, h0Mc]⟩
  · intro c k pos hsel
    have hcMc : (c, k.val) ∈ Mc := by simpa [val] using hsel
    obtain ⟨inst', hvMc, hne, pos', hconn⟩ :=
      (FOProblem.isFullyConnected_iff _ _ _).mp hfcMc (c, k.val) hcMc pos
    refine ⟨inst'.1, ⟨inst'.2, hlt_d _ hvMc⟩, pos', hne, by simp [val, hvMc], ?_⟩
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h1 | h2
    · exact Or.inl (by simpa [val, BoundedLitOcc.toLitOcc_eq] using h1)
    · exact Or.inr (by simpa [val, BoundedLitOcc.toLitOcc_eq] using h2)
  · rw [hselM, hcardMc]; exact hcard₀
  · refine ⟨σc, fun u v hconn ↦ ?_⟩
    have hmem : (u.toLitOcc, v.toLitOcc) ∈ Conc := by simpa [val] using hconn
    exact (((FOProblem.isValidConnSet_iff _ _ _ _).mp
      ((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).1) _ hmem).2.2.2
  · intro p
    let pMc : prob.MatrixPath Mc := fun x hx ↦ p x (hselM.symm ▸ hx)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ :=
      (FOProblem.isClosedPath_iff _ _ _ _).mp (((FOProblem.isSpanning_iff _ _ _ _).mp hspanc).2 pMc)
    rw [FOProblem.isClosedPath_iff]
    refine ⟨c₁, hselM.symm ▸ h₁, c₂, hselM.symm ▸ h₂, hne, ?_⟩
    simpa [hselCon, pMc] using hconn
  · intro c i hi hsel
    have hmem : (c, i + 1) ∈ Mc := by simpa [val] using hsel
    have hmem' : (c, i) ∈ Mc := (isPrefixClosed_iff Mc).mp hprefMc c i hmem
    simp [val, hmem']

/-! ### Section 6.2: Instance Symmetry (`main.tex:543-556`) -/

/-- A total order `ord` on input clause indices is *start-minimal* (`main.tex:544`) when every
start clause precedes every non-start clause. -/
def IsStartMinimalOrder (prob : FOProblem L α) (ord : LinearOrder (Fin prob.clauses.length)) :
    Prop :=
  ∀ c d : Fin prob.clauses.length, prob.isStart c = true → prob.isStart d = false → ord.lt c d

/-- A clause matrix `M` with substitution `σ` exhibits an *instance symmetry* with respect to
input-clause order `ord` when some copy `inst ∈ M` has a strictly smaller input clause
`cIdx < inst.1` and a substitution `ρ` such that `ρ(cIdx) = σ(inst)` as sets of literals. -/
def HasInstanceSymmetry [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] (prob : FOProblem L α)
    (ord : LinearOrder (Fin prob.clauses.length))
    (σ : prob.CopyVar → L.Term prob.CopyVar) (M : prob.ClauseMatrix) : Prop :=
  ∃ inst ∈ M, ∃ cIdx : Fin prob.clauses.length, ord.lt cIdx inst.1 ∧
    ∃ ρ : α → L.Term prob.CopyVar,
      (prob.clauses[cIdx].map (·.subst ρ)).toFinset = prob.substClauseSet σ inst

/-- **Lemma (Instance Symmetry)** (`main.tex:546-553`):
if `M` has a spanning set of connections under `σ`, contains clause copy `inst ∈ M`, and there
exist an input clause `cIdx` and substitution `ρ` with `ρ(cIdx) = σ(inst)` as sets of literals,
then replacing `inst` by a fresh copy `(cIdx, kFresh)` yields a spanning matrix `M'` of the same
cardinality (preserving `ContainsStart` whenever `ord` is start-minimal and `cIdx ≺ inst.1`). -/
theorem instance_symmetry [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} {σ : prob.CopyVar → L.Term prob.CopyVar}
    {M : prob.ClauseMatrix} {Con : Finset prob.Connection}
    (hspan : prob.IsSpanning σ M Con)
    {inst : prob.ClauseInst} (hinst : inst ∈ M)
    (cIdx : Fin prob.clauses.length)
    (ρ : α → L.Term prob.CopyVar)
    (heqSet : (prob.clauses[cIdx].map (·.subst ρ)).toFinset = prob.substClauseSet σ inst) :
    let kFresh := 1 + M.sup Prod.snd
    let instNew : prob.ClauseInst := (cIdx, kFresh)
    let M' : prob.ClauseMatrix := insert instNew (M.erase inst)
    instNew ∉ M ∧ M'.card = M.card ∧
      ∃ (σ' : prob.CopyVar → L.Term prob.CopyVar) (Con' : Finset prob.Connection),
        prob.IsSpanning σ' M' Con' ∧
        (∀ x ∈ M.erase inst, prob.substClauseSet σ' x = prob.substClauseSet σ x) ∧
        prob.substClauseSet σ' instNew = prob.substClauseSet σ inst := by
  classical
  intro kFresh instNew M'
  have hnotMem : instNew ∉ M := by
    intro hmem
    have hle : kFresh ≤ M.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
    omega
  have hnotMemErase : instNew ∉ M.erase inst := fun h ↦ hnotMem (Finset.mem_of_mem_erase h)
  have hcardEq : M'.card = M.card := by
    rw [Finset.card_insert_of_notMem hnotMemErase, Finset.card_erase_of_mem hinst]
    have hpos : 0 < M.card := Finset.card_pos.mpr ⟨inst, hinst⟩
    omega
  let σ' : prob.CopyVar → L.Term prob.CopyVar := fun v ↦
    if v.1 = instNew then ρ v.2 else σ v
  have hσ'_other : ∀ x ∈ M.erase inst,
      (fun y ↦ σ' (x, y)) = (fun y ↦ σ (x, y)) := by
    intro x hx
    funext y
    have hne : x ≠ instNew := fun h ↦ hnotMemErase (h ▸ hx)
    simp [σ', hne]
  have hσ'_new : (fun y ↦ σ' (instNew, y)) = ρ := by
    funext y
    simp [σ']
  have hset_other : ∀ x ∈ M.erase inst,
      prob.substClauseSet σ' x = prob.substClauseSet σ x := by
    intro x hx
    ext l
    rw [FOProblem.mem_substClauseSet_iff, FOProblem.mem_substClauseSet_iff]
    simp only [FOProblem.instLiteral_subst, hσ'_other x hx]
  have hset_new : prob.substClauseSet σ' instNew = prob.substClauseSet σ inst := by
    rw [← heqSet]
    ext l
    rw [FOProblem.mem_substClauseSet_iff, List.mem_toFinset, List.mem_map]
    simp only [FOProblem.instLiteral_subst, hσ'_new]
    constructor
    · rintro ⟨pos, rfl⟩
      exact ⟨prob.clauses[cIdx][pos], List.getElem_mem pos.isLt, rfl⟩
    · rintro ⟨lit, hlitMem, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hlitMem
      exact ⟨⟨idx, hidx⟩, rfl⟩
  -- Position translators between `inst` (under `σ`) and `instNew` (under `σ'`).
  have htoNew : ∀ pos : Fin (prob.clauses[inst.1]).length,
      ∃ pos' : Fin (prob.clauses[cIdx]).length,
        ((prob.occLiteral ⟨instNew, pos'⟩).subst σ') =
          ((prob.occLiteral ⟨inst, pos⟩).subst σ) := by
    intro pos
    have hmem : (prob.instLiteral inst pos).subst σ ∈ prob.substClauseSet σ' instNew := by
      rw [hset_new, FOProblem.mem_substClauseSet_iff]
      exact ⟨pos, rfl⟩
    rw [FOProblem.mem_substClauseSet_iff] at hmem
    obtain ⟨pos', hpos'⟩ := hmem
    refine ⟨pos', ?_⟩
    simpa [FOProblem.occLiteral_mk] using hpos'
  have hfromNew : ∀ pos' : Fin (prob.clauses[cIdx]).length,
      ∃ pos : Fin (prob.clauses[inst.1]).length,
        ((prob.occLiteral ⟨inst, pos⟩).subst σ) =
          ((prob.occLiteral ⟨instNew, pos'⟩).subst σ') := by
    intro pos'
    have hmem : (prob.instLiteral instNew pos').subst σ' ∈ prob.substClauseSet σ inst := by
      rw [← hset_new, FOProblem.mem_substClauseSet_iff]
      exact ⟨pos', rfl⟩
    rw [FOProblem.mem_substClauseSet_iff] at hmem
    obtain ⟨pos, hpos⟩ := hmem
    refine ⟨pos, ?_⟩
    simpa [FOProblem.occLiteral_mk] using hpos
  let mapOcc (u : prob.LitOcc) : prob.LitOcc :=
    if h : u.inst = inst then ⟨instNew, Classical.choose (htoNew (h ▸ u.pos))⟩
    else u
  have hmapOcc_subst : ∀ u : prob.LitOcc, u.inst ∈ M →
      (prob.occLiteral (mapOcc u)).subst σ' = (prob.occLiteral u).subst σ := by
    intro u huM
    by_cases h : u.inst = inst
    · simp only [mapOcc, h, ↓reduceDIte]
      have hspec := Classical.choose_spec (htoNew (h ▸ u.pos))
      rw [hspec]
      rcases u with ⟨ui, up⟩
      dsimp only at h
      subst h
      rfl
    · simp only [mapOcc, h, ↓reduceDIte]
      have huEr : u.inst ∈ M.erase inst := Finset.mem_erase.mpr ⟨h, huM⟩
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, hσ'_other u.inst huEr]
  have hmapOcc_mem : ∀ u : prob.LitOcc, u.inst ∈ M → (mapOcc u).inst ∈ M' := by
    intro u huM
    by_cases h : u.inst = inst
    · simp [mapOcc, h, M']
    · simp only [mapOcc, h, ↓reduceDIte]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, huM⟩)
  -- Only redirect connections whose endpoints are in `M` and preserve `u.inst ≠ v.inst`.
  -- Wait: if `u.inst ≠ v.inst`, then `mapOcc u` and `mapOcc v` ALSO have distinct `.inst`,
  -- because `instNew ∉ M.erase inst`!
  have hmapOcc_ne : ∀ u v : prob.LitOcc, u.inst ∈ M → v.inst ∈ M → u.inst ≠ v.inst →
      (mapOcc u).inst ≠ (mapOcc v).inst := by
    intro u v huM hvM hne
    by_cases hu : u.inst = inst <;> by_cases hv : v.inst = inst
    · exact (hne (hu.trans hv.symm)).elim
    · simp only [mapOcc, hu, hv, ↓reduceDIte]
      intro heq
      exact hnotMemErase (heq ▸ Finset.mem_erase.mpr ⟨hv, hvM⟩)
    · simp only [mapOcc, hu, hv, ↓reduceDIte]
      intro heq
      exact hnotMemErase (heq.symm ▸ Finset.mem_erase.mpr ⟨hu, huM⟩)
    · simp only [mapOcc, hu, hv, ↓reduceDIte]
      exact hne
  -- Note: `mapOcc` picks a single position on `instNew` for each `pos` of `inst`, while `fromNew`
  -- maps any `pos'` of `instNew` to some `pos` of `inst`. To close EVERY path through `M'`, we
  -- include connections for ALL positions `pos'` of `instNew` that share the same substituted
  -- literal as `pos` of `inst`!
  let Con' : Finset prob.Connection :=
    Con.biUnion fun e ↦
      let us : Finset prob.LitOcc :=
        if e.1.inst = inst then
          ((Finset.univ : Finset (Fin (prob.clauses[cIdx]).length)).image
              fun pos' ↦ ⟨instNew, pos'⟩).filter
            fun u' ↦ (prob.occLiteral u').subst σ' = (prob.occLiteral e.1).subst σ
        else {e.1}
      let vs : Finset prob.LitOcc :=
        if e.2.inst = inst then
          ((Finset.univ : Finset (Fin (prob.clauses[cIdx]).length)).image
              fun pos' ↦ ⟨instNew, pos'⟩).filter
            fun v' ↦ (prob.occLiteral v').subst σ' = (prob.occLiteral e.2).subst σ
        else {e.2}
      us ×ˢ vs
  have hvalidCon := ((FOProblem.isSpanning_iff _ _ _ _).mp hspan).1
  refine ⟨hnotMem, hcardEq, σ', Con', ?_, hset_other, hset_new⟩
  rw [FOProblem.isSpanning_iff]
  refine ⟨?_, ?_⟩
  · rw [FOProblem.isValidConnSet_iff]
    intro e' he'
    simp only [Con', Finset.mem_biUnion, Finset.mem_product] at he'
    obtain ⟨e, heCon, hu', hv'⟩ := he'
    obtain ⟨he1M, he2M, heNe, heDual⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp hvalidCon e heCon
    have h1 : e'.1.inst ∈ M' ∧ (prob.occLiteral e'.1).subst σ' = (prob.occLiteral e.1).subst σ ∧
        (e.1.inst = inst → e'.1.inst = instNew) ∧ (e.1.inst ≠ inst → e'.1.inst = e.1.inst) := by
      by_cases h : e.1.inst = inst
      · simp only [h, ↓reduceIte, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hu'
        obtain ⟨⟨pos', hposEq⟩, hsub⟩ := hu'
        rw [← hposEq]
        exact ⟨Finset.mem_insert_self _ _, hposEq ▸ hsub, fun _ ↦ rfl, fun hne ↦ (hne h).elim⟩
      · simp only [h, ↓reduceIte, Finset.mem_singleton] at hu'
        rw [hu']
        have hEr : e.1.inst ∈ M.erase inst := Finset.mem_erase.mpr ⟨h, he1M⟩
        refine ⟨Finset.mem_insert_of_mem hEr, ?_, fun h' ↦ (h h').elim, fun _ ↦ rfl⟩
        rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, hσ'_other e.1.inst hEr]
    have h2 : e'.2.inst ∈ M' ∧ (prob.occLiteral e'.2).subst σ' = (prob.occLiteral e.2).subst σ ∧
        (e.2.inst = inst → e'.2.inst = instNew) ∧ (e.2.inst ≠ inst → e'.2.inst = e.2.inst) := by
      by_cases h : e.2.inst = inst
      · simp only [h, ↓reduceIte, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hv'
        obtain ⟨⟨pos', hposEq⟩, hsub⟩ := hv'
        rw [← hposEq]
        exact ⟨Finset.mem_insert_self _ _, hposEq ▸ hsub, fun _ ↦ rfl, fun hne ↦ (hne h).elim⟩
      · simp only [h, ↓reduceIte, Finset.mem_singleton] at hv'
        rw [hv']
        have hEr : e.2.inst ∈ M.erase inst := Finset.mem_erase.mpr ⟨h, he2M⟩
        refine ⟨Finset.mem_insert_of_mem hEr, ?_, fun h' ↦ (h h').elim, fun _ ↦ rfl⟩
        rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, hσ'_other e.2.inst hEr]
    refine ⟨h1.1, h2.1, ?_, ?_⟩
    · by_cases ha : e.1.inst = inst <;> by_cases hb : e.2.inst = inst
      · exact (heNe (ha.trans hb.symm)).elim
      · rw [h1.2.2.1 ha, h2.2.2.2 hb]
        intro heq; exact hnotMem (heq ▸ he2M)
      · rw [h1.2.2.2 ha, h2.2.2.1 hb]
        intro heq; exact hnotMem (heq.symm ▸ he1M)
      · rw [h1.2.2.2 ha, h2.2.2.2 hb]
        exact heNe
    · rw [h1.2.1, h2.2.1]
      exact heDual
  · intro p'
    -- Lift path `p'` on `M'` back to a path `p` on `M`!
    let p : prob.MatrixPath M := fun x hx ↦
      if h : x = inst then
        h ▸ Classical.choose (hfromNew (p' instNew (Finset.mem_insert_self _ _)))
      else
        p' x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hx⟩))
    obtain ⟨x₁, hx₁, x₂, hx₂, hne, hconn⟩ :=
      (FOProblem.isClosedPath_iff _ _ _ _).mp (((FOProblem.isSpanning_iff _ _ _ _).mp hspan).2 p)
    let liftInst (x : prob.ClauseInst) : prob.ClauseInst := if x = inst then instNew else x
    have hliftMem : ∀ x ∈ M, liftInst x ∈ M' := by
      intro x hx
      by_cases h : x = inst
      · simp [liftInst, h, M']
      · simp [liftInst, h, M', Finset.mem_erase.mpr ⟨h, hx⟩]
    have hliftNe : liftInst x₁ ≠ liftInst x₂ := by
      by_cases h1 : x₁ = inst <;> by_cases h2 : x₂ = inst
      · exact (hne (h1.trans h2.symm)).elim
      · simp only [liftInst, h1, h2, ↓reduceIte]
        intro heq; exact hnotMem (heq ▸ hx₂)
      · simp only [liftInst, h1, h2, ↓reduceIte]
        intro heq; exact hnotMem (heq.symm ▸ hx₁)
      · simp [liftInst, h1, h2, hne]
    have hlit_p'_eq : ∀ {a b : prob.ClauseInst} (hab : a = b) (ha : a ∈ M') (hb : b ∈ M'),
        (⟨a, p' a ha⟩ : prob.LitOcc) = ⟨b, p' b hb⟩ := by
      rintro a _ rfl ha hb; rfl
    have hmatch : ∀ (x : prob.ClauseInst) (hx : x ∈ M),
        (prob.occLiteral ⟨liftInst x, p' (liftInst x) (hliftMem x hx)⟩).subst σ' =
          (prob.occLiteral ⟨x, p x hx⟩).subst σ := by
      intro x hx
      by_cases h : x = inst
      · subst h
        have hpx : p x hx =
            Classical.choose (hfromNew (p' instNew (Finset.mem_insert_self _ _))) := by
          simp [p]
        have hlitL := hlit_p'_eq (show liftInst x = instNew by simp [liftInst])
          (hliftMem x hx) (Finset.mem_insert_self _ _)
        rw [hlitL, hpx]
        exact (Classical.choose_spec (hfromNew (p' instNew (Finset.mem_insert_self _ _)))).symm
      · have hEr : x ∈ M.erase inst := Finset.mem_erase.mpr ⟨h, hx⟩
        have hpx : p x hx = p' x (Finset.mem_insert_of_mem hEr) := by simp [p, h]
        have hlitL := hlit_p'_eq (show liftInst x = x by simp [liftInst, h])
          (hliftMem x hx) (Finset.mem_insert_of_mem hEr)
        rw [hlitL, hpx, FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, hσ'_other x hEr]
    have hlift_conn : ∀ (a : prob.ClauseInst) (ha : a ∈ M) (b : prob.ClauseInst) (hb : b ∈ M),
        (⟨a, p a ha⟩, ⟨b, p b hb⟩) ∈ Con →
        (⟨liftInst a, p' (liftInst a) (hliftMem a ha)⟩,
         ⟨liftInst b, p' (liftInst b) (hliftMem b hb)⟩) ∈ Con' := by
      intro a ha b hb hmem
      simp only [Con', Finset.mem_biUnion, Finset.mem_product]
      refine ⟨(⟨a, p a ha⟩, ⟨b, p b hb⟩), hmem, ?_, ?_⟩
      · by_cases h : a = inst
        · subst h
          have hlitL := hlit_p'_eq (show liftInst a = instNew by simp [liftInst])
            (hliftMem a ha) (Finset.mem_insert_self _ _)
          simp only [↓reduceIte, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨p' instNew (Finset.mem_insert_self _ _), hlitL.symm⟩, hmatch a ha⟩
        · have hEr : a ∈ M.erase inst := Finset.mem_erase.mpr ⟨h, ha⟩
          have hpa : p a ha = p' a (Finset.mem_insert_of_mem hEr) := by simp [p, h]
          have hlitL := hlit_p'_eq (show liftInst a = a by simp [liftInst, h])
            (hliftMem a ha) (Finset.mem_insert_of_mem hEr)
          simp [h, hlitL, hpa]
      · by_cases h : b = inst
        · subst h
          have hlitL := hlit_p'_eq (show liftInst b = instNew by simp [liftInst])
            (hliftMem b hb) (Finset.mem_insert_self _ _)
          simp only [↓reduceIte, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨p' instNew (Finset.mem_insert_self _ _), hlitL.symm⟩, hmatch b hb⟩
        · have hEr : b ∈ M.erase inst := Finset.mem_erase.mpr ⟨h, hb⟩
          have hpb : p b hb = p' b (Finset.mem_insert_of_mem hEr) := by simp [p, h]
          have hlitL := hlit_p'_eq (show liftInst b = b by simp [liftInst, h])
            (hliftMem b hb) (Finset.mem_insert_of_mem hEr)
          simp [h, hlitL, hpb]
    rw [FOProblem.isClosedPath_iff]
    refine ⟨liftInst x₁, hliftMem x₁ hx₁, liftInst x₂, hliftMem x₂ hx₂, hliftNe,
      (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h12 | h21
    · exact Or.inl (hlift_conn x₁ hx₁ x₂ hx₂ h12)
    · exact Or.inr (hlift_conn x₂ hx₂ x₁ hx₁ h21)

private def ordRank {n : ℕ} (ord : LinearOrder (Fin n)) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun x ↦ ord.lt x c).card

private theorem ordRank_lt {n : ℕ} (ord : LinearOrder (Fin n)) {a b : Fin n} (hab : ord.lt a b) :
    ordRank ord a < ordRank ord b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp [hab]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact @lt_irrefl (Fin n) ord.toPreorder a
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact @lt_trans (Fin n) ord.toPreorder x a b hx hab

/-- **Corollary (Instance Symmetry Completeness)** (`main.tex:554-556`):
forbidding every clause instance `D` that is equal (modulo `σ`) to some instance of a strictly
smaller input clause `C ≺ D` under a start-minimal order `ord` preserves completeness (and yields
a minimal, subsumption-free spanning matrix of cardinality at most `M.card`). -/
theorem instance_symmetry_completeness [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {prob : FOProblem L α} (ord : LinearOrder (Fin prob.clauses.length))
    {M : prob.ClauseMatrix} (hspan : prob.HasSpanningConnections M) :
    ∃ (M' : prob.ClauseMatrix) (σ' : prob.CopyVar → L.Term prob.CopyVar)
      (Con' : Finset prob.Connection),
      M'.card ≤ M.card ∧
      prob.IsMinimalSpanning M' ∧
      prob.IsSpanning σ' M' Con' ∧
      ¬ HasInstanceSymmetry prob ord σ' M' := by
  classical
  -- Outer strong induction on `n = M.card`, inner strong induction on `r = ∑ inst, ordRank inst.1`.
  have hmain : ∀ (n : ℕ) (r : ℕ) (M : prob.ClauseMatrix),
      M.card = n → (∑ inst ∈ M, ordRank ord inst.1) = r → prob.HasSpanningConnections M →
      ∃ (M' : prob.ClauseMatrix) (σ' : prob.CopyVar → L.Term prob.CopyVar)
        (Con' : Finset prob.Connection),
        M'.card ≤ n ∧
        prob.IsMinimalSpanning M' ∧
        prob.IsSpanning σ' M' Con' ∧
        ¬ HasInstanceSymmetry prob ord σ' M' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        intro M hcard hsum hM
        obtain ⟨M₀, hsub, hmin⟩ := prob.exists_minimalSpanning_subset hM
        by_cases hltCard : M₀.card < n
        · obtain ⟨M', σ', Con', hle, hmin', hsp', hno⟩ :=
            ihn M₀.card hltCard (∑ inst ∈ M₀, ordRank ord inst.1) M₀ rfl rfl
              ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
          exact ⟨M', σ', Con', le_trans hle (le_of_lt hltCard), hmin', hsp', hno⟩
        · have hM₀eq : M₀ = M := Finset.eq_of_subset_of_card_le hsub (by omega)
          subst hM₀eq
          obtain ⟨σ, Con, hsp⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp
            ((FOProblem.isMinimalSpanning_iff _ _).mp hmin).1
          by_cases hsym : HasInstanceSymmetry prob ord σ M₀
          · obtain ⟨inst, hinst, cIdx, hltOrd, ρ, heqSet⟩ := hsym
            obtain ⟨hnotMem, hcardNew, σ₁, Con₁, hsp₁, _, _⟩ :=
              instance_symmetry hsp hinst cIdx ρ heqSet
            set M₁ : prob.ClauseMatrix := insert (cIdx, 1 + M₀.sup Prod.snd) (M₀.erase inst)
            have hnotMemEr : (cIdx, 1 + M₀.sup Prod.snd) ∉ M₀.erase inst :=
              fun h ↦ hnotMem (Finset.mem_of_mem_erase h)
            have hsumLt : (∑ x ∈ M₁, ordRank ord x.1) < r := by
              rw [Finset.sum_insert hnotMemEr, ← hsum,
                ← Finset.add_sum_erase M₀ (fun x ↦ ordRank ord x.1) hinst]
              exact Nat.add_lt_add_right (ordRank_lt ord hltOrd) _
            exact ihr (∑ x ∈ M₁, ordRank ord x.1) hsumLt M₁ (hcardNew.trans hcard) rfl
              ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ₁, Con₁, hsp₁⟩)
          · exact ⟨M₀, σ, Con, le_of_eq hcard, hmin, hsp, hsym⟩
  exact hmain M.card (∑ inst ∈ M, ordRank ord inst.1) M rfl rfl hspan

/-! ### Section 6.3: Substitution Symmetry (`lem:reorder`, `main.tex:559-590`) -/

/-- Substitution-stable lexicographic function-symbol order `TermLt` (`main.tex:571-573`):
`f(t̄) ≺ g(s̄)` iff `f ≺ g` in the total order `funcOrd` on function symbols, or `f = g` and
`t̄ ≺ s̄` lexicographically; variables are incomparable with all terms (guaranteeing substitution
stability). -/
inductive TermLt (funcOrd : LinearOrder (Σ n, L.Functions n)) {β : Type*} :
    L.Term β → L.Term β → Prop where
  /-- Head function symbol strictly smaller: `f ≺ g`. -/
  | head {n₁ n₂ : ℕ} {f : L.Functions n₁} {g : L.Functions n₂}
      {ts : Fin n₁ → L.Term β} {ss : Fin n₂ → L.Term β} :
      funcOrd.lt ⟨n₁, f⟩ ⟨n₂, g⟩ →
      TermLt funcOrd (Term.func f ts) (Term.func g ss)
  /-- Equal head function symbol and lexicographically smaller argument tuple. -/
  | args {n : ℕ} {f : L.Functions n} {ts ss : Fin n → L.Term β} (i : Fin n) :
      (∀ j : Fin n, j < i → ts j = ss j) →
      TermLt funcOrd (ts i) (ss i) →
      TermLt funcOrd (Term.func f ts) (Term.func f ss)

/-- `TermLt` is irreflexive. -/
theorem termLt_irrefl (funcOrd : LinearOrder (Σ n, L.Functions n)) {β : Type*} (t : L.Term β) :
    ¬ TermLt funcOrd t t := by
  induction t with
  | var _ => intro h; cases h
  | func f ts ih =>
    intro h
    cases h with
    | head hlt => exact @lt_irrefl _ funcOrd.toPreorder _ hlt
    | args i _ hlt => exact ih i hlt

/-- `TermLt` is transitive. -/
theorem termLt_trans {funcOrd : LinearOrder (Σ n, L.Functions n)} {β : Type*}
    {t₁ t₂ t₃ : L.Term β}
    (h₁₂ : TermLt funcOrd t₁ t₂) (h₂₃ : TermLt funcOrd t₂ t₃) : TermLt funcOrd t₁ t₃ := by
  induction h₁₂ generalizing t₃ with
  | head hlt₁ =>
    cases h₂₃ with
    | head hlt₂ => exact TermLt.head (@lt_trans _ funcOrd.toPreorder _ _ _ hlt₁ hlt₂)
    | args _ _ _ => exact TermLt.head hlt₁
  | @args n f ts₁ ts₂ i heq₁ hlt₁ ih =>
    cases h₂₃ with
    | head hlt₂ => exact TermLt.head hlt₂
    | @args _ _ _ ts₃ j heq₂ hlt₂ =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · refine TermLt.args i (fun k hk ↦ (heq₁ k hk).trans (heq₂ k (lt_trans hk hij))) ?_
        rw [← heq₂ i hij]
        exact hlt₁
      · refine TermLt.args i (fun k hk ↦ (heq₁ k hk).trans (heq₂ k hk)) (ih hlt₂)
      · refine TermLt.args j (fun k hk ↦ (heq₁ k (lt_trans hk hji)).trans (heq₂ k hk)) ?_
        rw [heq₁ j hji]
        exact hlt₂

/-- `TermLt` is asymmetric. -/
theorem termLt_asymm {funcOrd : LinearOrder (Σ n, L.Functions n)} {β : Type*}
    {t₁ t₂ : L.Term β} (h : TermLt funcOrd t₁ t₂) : ¬ TermLt funcOrd t₂ t₁ :=
  fun h' ↦ termLt_irrefl funcOrd t₁ (termLt_trans h h')

/-- **Stability under substitution** (`main.tex:568`):
if `t₁ ≺ t₂` in `TermLt`, then `t₁[σ] ≺ t₂[σ]` for every substitution `σ`. -/
theorem termLt_subst {funcOrd : LinearOrder (Σ n, L.Functions n)} {β γ : Type*}
    {t₁ t₂ : L.Term β} (σ : β → L.Term γ) (h : TermLt funcOrd t₁ t₂) :
    TermLt funcOrd (t₁.subst σ) (t₂.subst σ) := by
  induction h with
  | head hlt => exact TermLt.head hlt
  | args i heq _ ih =>
    exact TermLt.args i (fun j hj ↦ congrArg (·.subst σ) (heq j hj)) ih

/-- On ground terms (`L.Term Empty`), `TermLt` is trichotomous (hence a strict total order). -/
theorem termLt_trichotomous_ground (funcOrd : LinearOrder (Σ n, L.Functions n))
    (t₁ t₂ : L.Term Empty) :
    TermLt funcOrd t₁ t₂ ∨ t₁ = t₂ ∨ TermLt funcOrd t₂ t₁ := by
  classical
  induction t₁ generalizing t₂ with
  | var x => exact x.elim
  | @func n₁ f₁ ts₁ ih =>
    cases t₂ with
    | var y => exact y.elim
    | @func n₂ f₂ ts₂ =>
      rcases @lt_trichotomy _ funcOrd (⟨n₁, f₁⟩ : Σ n, L.Functions n) ⟨n₂, f₂⟩ with
        hlt | heq | hgt
      · exact Or.inl (TermLt.head hlt)
      · obtain ⟨rfl, hf⟩ := Sigma.mk.inj heq
        have hf' : f₁ = f₂ := eq_of_heq hf
        subst hf'
        by_cases hall : ∀ i : Fin n₁, ts₁ i = ts₂ i
        · exact Or.inr (Or.inl (by congr 1; funext i; exact hall i))
        · push Not at hall
          have hexNat : ∃ k : ℕ, ∃ hk : k < n₁, ts₁ ⟨k, hk⟩ ≠ ts₂ ⟨k, hk⟩ := by
            obtain ⟨i, hi⟩ := hall
            exact ⟨i.val, i.isLt, hi⟩
          let k₀ := Nat.find hexNat
          obtain ⟨hk₀, hne₀⟩ := Nat.find_spec hexNat
          let i₀ : Fin n₁ := ⟨k₀, hk₀⟩
          have hprev : ∀ j : Fin n₁, j < i₀ → ts₁ j = ts₂ j := by
            intro j hj
            by_contra hne
            exact Nat.find_min hexNat hj ⟨j.isLt, hne⟩
          rcases ih i₀ (ts₂ i₀) with hlt | heq' | hgt
          · exact Or.inl (TermLt.args i₀ hprev hlt)
          · exact (hne₀ heq').elim
          · exact Or.inr (Or.inr (TermLt.args i₀ (fun j hj ↦ (hprev j hj).symm) hgt))
      · exact Or.inr (Or.inr (TermLt.head hgt))

/-- Lexicographic extension of `TermLt` to sequences of terms (`main.tex:573`). -/
def TermListLt (funcOrd : LinearOrder (Σ n, L.Functions n)) {β : Type*} :
    List (L.Term β) → List (L.Term β) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | t :: ts, s :: ss => TermLt funcOrd t s ∨ (t = s ∧ TermListLt funcOrd ts ss)

/-- Reflexive closure of the reversed order: `a ⪰ b` iff `b ≺ a ∨ a = b`. -/
def TermListGe (funcOrd : LinearOrder (Σ n, L.Functions n)) {β : Type*}
    (a b : List (L.Term β)) : Prop :=
  TermListLt funcOrd b a ∨ a = b

/-- `TermListLt` is irreflexive. -/
theorem termListLt_irrefl (funcOrd : LinearOrder (Σ n, L.Functions n)) {β : Type*}
    (l : List (L.Term β)) : ¬ TermListLt funcOrd l l := by
  induction l with
  | nil => exact id
  | cons t ts ih =>
    rintro (hlt | ⟨_, hrest⟩)
    · exact termLt_irrefl funcOrd t hlt
    · exact ih hrest

/-- `TermListLt` is transitive. -/
theorem termListLt_trans {funcOrd : LinearOrder (Σ n, L.Functions n)} {β : Type*}
    {l₁ l₂ l₃ : List (L.Term β)}
    (h₁₂ : TermListLt funcOrd l₁ l₂) (h₂₃ : TermListLt funcOrd l₂ l₃) :
    TermListLt funcOrd l₁ l₃ := by
  induction l₁ generalizing l₂ l₃ with
  | nil =>
    cases l₂ with
    | nil => exact h₁₂.elim
    | cons _ _ =>
      cases l₃ with
      | nil => exact h₂₃.elim
      | cons _ _ => trivial
  | cons a as ih =>
    cases l₂ with
    | nil => exact h₁₂.elim
    | cons b bs =>
      cases l₃ with
      | nil => exact h₂₃.elim
      | cons c cs =>
        rcases h₁₂ with hlt₁ | ⟨rfl, hrest₁⟩
        · rcases h₂₃ with hlt₂ | ⟨rfl, _⟩
          · exact Or.inl (termLt_trans hlt₁ hlt₂)
          · exact Or.inl hlt₁
        · rcases h₂₃ with hlt₂ | ⟨rfl, hrest₂⟩
          · exact Or.inl hlt₂
          · exact Or.inr ⟨rfl, ih hrest₁ hrest₂⟩

/-- `TermListLt` is asymmetric. -/
theorem termListLt_asymm {funcOrd : LinearOrder (Σ n, L.Functions n)} {β : Type*}
    {l₁ l₂ : List (L.Term β)} (h : TermListLt funcOrd l₁ l₂) : ¬ TermListLt funcOrd l₂ l₁ :=
  fun h' ↦ termListLt_irrefl funcOrd l₁ (termListLt_trans h h')

/-- `TermListLt` is stable under simultaneous substitution. -/
theorem termListLt_subst {funcOrd : LinearOrder (Σ n, L.Functions n)} {β γ : Type*}
    {l₁ l₂ : List (L.Term β)} (σ : β → L.Term γ) (h : TermListLt funcOrd l₁ l₂) :
    TermListLt funcOrd (l₁.map (·.subst σ)) (l₂.map (·.subst σ)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact h.elim
    | cons _ _ => trivial
  | cons a as ih =>
    cases l₂ with
    | nil => exact h.elim
    | cons b bs =>
      rcases h with hlt | ⟨rfl, hrest⟩
      · exact Or.inl (termLt_subst σ hlt)
      · exact Or.inr ⟨rfl, ih hrest⟩

/-- Left-to-right list of variable occurrences in a term. -/
noncomputable def termVarsList (t : L.Term α) : List α :=
  Term.rec (motive := fun _ ↦ List α) (fun x ↦ [x])
    (fun {n} _ _ recArgs ↦ (List.finRange n).flatMap recArgs) t

private theorem mem_termVarsList_iff [DecidableEq α] (t : L.Term α) (x : α) :
    x ∈ termVarsList t ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp [termVarsList, Term.varFinset]
  | func f ts ih =>
    simp only [termVarsList, List.mem_flatMap, List.mem_finRange, true_and,
      Term.varFinset, Finset.mem_biUnion, Finset.mem_univ]
    exact exists_congr fun i ↦ ih i

/-- Left-to-right list of variables occurring in a clause `cl` (`main.tex:574`). -/
noncomputable def clauseVars (cl : Clause L α) : List α :=
  cl.flatMap fun lit ↦ (List.finRange lit.atom.arity).flatMap fun i ↦ termVarsList (lit.atom.args i)

private theorem clause_subst_eq_of_agree_clauseVars {β : Type*}
    {cl : Clause L α} {σ τ : α → L.Term β}
    (h : (clauseVars cl).map σ = (clauseVars cl).map τ) :
    cl.map (·.subst σ) = cl.map (·.subst τ) := by
  classical
  have hpoint : ∀ x ∈ clauseVars cl, σ x = τ x := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hget := congrArg (fun l ↦ l[idx]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
      Option.some.injEq] at hget
    exact hget
  apply List.map_congr_left
  intro lit hlit
  apply Literal.subst_congr
  intro x hx
  rw [Literal.mem_varFinset_iff, Atom.mem_varFinset_iff] at hx
  obtain ⟨i, hi⟩ := hx
  apply hpoint x
  simp only [clauseVars, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨lit, hlit, i, (mem_termVarsList_iff _ _).mpr hi⟩

/-- Substituted left-to-right variable tuple `σ(x̄_k)` of copy `k` of clause `cIdx`. -/
noncomputable def copySubstTuple (prob : FOProblem L α)
    (σ : prob.CopyVar → L.Term prob.CopyVar) (inst : prob.ClauseInst) :
    List (L.Term prob.CopyVar) :=
  (clauseVars prob.clauses[inst.1]).map fun x ↦ σ (inst, x)

/-- Substitution-symmetry ordering predicate (`main.tex:575`):
for all pairs of copies `i < j` of the same clause `cIdx` in `M`, `σ(x̄_i) ⋡ σ(x̄_j)`. -/
def RespectsSubstOrder (funcOrd : LinearOrder (Σ n, L.Functions n)) (prob : FOProblem L α)
    (σ : prob.CopyVar → L.Term prob.CopyVar) (M : prob.ClauseMatrix) : Prop :=
  ∀ (cIdx : Fin prob.clauses.length) (i j : ℕ),
    (cIdx, i) ∈ M → (cIdx, j) ∈ M → i < j →
    ¬ TermListGe funcOrd (copySubstTuple prob σ (cIdx, i)) (copySubstTuple prob σ (cIdx, j))

/-- **Lemma (Spanning Order, `lem:reorder`, `main.tex:576-586`)**:
if `M` is a duplicate-free spanning matrix (in particular, any minimal spanning matrix) containing
two copies `(cIdx, i)` and `(cIdx, j)` with `i < j`, then swapping `C^i` and `C^j` if necessary
produces a spanning set of connections on the SAME matrix `M` satisfying
`σ'(x̄_i) ⋡ σ'(x̄_j)`. -/
theorem spanning_order [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] (funcOrd : LinearOrder (Σ n, L.Functions n))
    {prob : FOProblem L α} {σ : prob.CopyVar → L.Term prob.CopyVar}
    {M : prob.ClauseMatrix} {Con : Finset prob.Connection}
    (hspan : prob.IsSpanning σ M Con)
    (hdup : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → prob.substClauseSet σ x ≠ prob.substClauseSet σ y)
    {cIdx : Fin prob.clauses.length} {i j : ℕ}
    (hi : (cIdx, i) ∈ M) (hj : (cIdx, j) ∈ M) (hij : i < j) :
    ∃ (σ' : prob.CopyVar → L.Term prob.CopyVar) (Con' : Finset prob.Connection),
      prob.IsSpanning σ' M Con' ∧
      ¬ TermListGe funcOrd (copySubstTuple prob σ' (cIdx, i))
          (copySubstTuple prob σ' (cIdx, j)) := by
  classical
  by_cases hge :
      TermListGe funcOrd (copySubstTuple prob σ (cIdx, i)) (copySubstTuple prob σ (cIdx, j))
  · -- By duplicate-freeness, `copySubstTuple σ (cIdx, i) ≠ copySubstTuple σ (cIdx, j)`,
    -- so `TermListLt (copySubstTuple σ (cIdx, j)) (copySubstTuple σ (cIdx, i))` strictly holds!
    have hlt : TermListLt funcOrd (copySubstTuple prob σ (cIdx, j))
        (copySubstTuple prob σ (cIdx, i)) := by
      rcases hge with hlt | heq
      · exact hlt
      · exfalso
        have hpoint : ∀ x ∈ clauseVars prob.clauses[cIdx],
            σ ((cIdx, i), x) = σ ((cIdx, j), x) := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          have hget := congrArg (fun l ↦ l[idx]?) heq
          simp only [copySubstTuple, List.getElem?_map, List.getElem?_eq_getElem hidx,
            Option.map_some, Option.some.injEq] at hget
          exact hget
        have hsetEq : prob.substClauseSet σ (cIdx, i) = prob.substClauseSet σ (cIdx, j) := by
          ext l
          rw [FOProblem.mem_substClauseSet_iff, FOProblem.mem_substClauseSet_iff]
          have hlit : ∀ pos : Fin (prob.clauses[cIdx]).length,
              (prob.instLiteral (cIdx, i) pos).subst σ =
                (prob.instLiteral (cIdx, j) pos).subst σ := by
            intro pos
            rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst]
            apply Literal.subst_congr
            intro x hx
            rw [Literal.mem_varFinset_iff, Atom.mem_varFinset_iff] at hx
            obtain ⟨t, ht⟩ := hx
            apply hpoint x
            simp only [clauseVars, List.mem_flatMap, List.mem_finRange, true_and]
            exact ⟨prob.clauses[cIdx][pos], List.getElem_mem pos.isLt, t,
              (mem_termVarsList_iff _ _).mpr ht⟩
          simp only [hlit]
        exact hdup (cIdx, i) hi (cIdx, j) hj (fun h ↦ by cases h; omega) hsetEq
    let swapF (inst : prob.ClauseInst) : ℕ :=
      if inst.1 = cIdx then
        if inst.2 = i then j else if inst.2 = j then i else inst.2
      else inst.2
    have hswap_invol : ∀ c k, swapF (c, swapF (c, k)) = k := by
      intro c k
      by_cases hc : c = cIdx
      · subst hc
        by_cases hki : k = i
        · subst hki; simp [swapF, Nat.ne_of_gt hij]
        · by_cases hkj : k = j
          · subst hkj; simp [swapF, hki]
          · simp [swapF, hki, hkj]
      · simp [swapF, hc]
    have hswap_inj : ∀ a b : prob.ClauseInst, a.1 = b.1 → swapF a = swapF b → a.2 = b.2 := by
      intro ⟨ca, ka⟩ ⟨cb, kb⟩ hcl heq
      dsimp only at hcl
      subst hcl
      have := congrArg (fun k ↦ swapF (ca, k)) heq
      simpa [hswap_invol] using this
    have hMimg : M.image (reindexInst swapF) = M := by
      ext ⟨c, k⟩
      simp only [Finset.mem_image, reindexInst_eq_pair]
      constructor
      · rintro ⟨⟨c', k'⟩, hmem, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        by_cases hc : c' = cIdx
        · subst hc
          by_cases h1 : k' = i
          · subst h1; simpa [swapF] using hj
          · by_cases h2 : k' = j
            · subst h2; simpa [swapF, h1] using hi
            · simpa [swapF, h1, h2] using hmem
        · simpa [swapF, hc] using hmem
      · intro hmem
        refine ⟨(c, swapF (c, k)), ?_, by simp [hswap_invol]⟩
        by_cases hc : c = cIdx
        · subst hc
          by_cases h1 : k = i
          · subst h1; simpa [swapF] using hj
          · by_cases h2 : k = j
            · subst h2; simpa [swapF, h1] using hi
            · simpa [swapF, h1, h2] using hmem
        · simpa [swapF, hc] using hmem
    let σ' : prob.CopyVar → L.Term prob.CopyVar := fun v ↦
      σ ((v.1.1, swapF v.1), v.2)
    let Con' : Finset prob.Connection :=
      Con.image fun e ↦ (reindexOcc swapF e.1, reindexOcc swapF e.2)
    have hocc_eq : ∀ u : prob.LitOcc,
        (prob.occLiteral (reindexOcc swapF u)).subst σ' = (prob.occLiteral u).subst σ := by
      intro u
      rw [occLiteral_reindexOcc_subst, FOProblem.occLiteral_subst]
      simp only [reindexInst_eq_pair, σ', hswap_invol]
    have hspan' : prob.IsSpanning σ' M Con' := by
      rw [FOProblem.isSpanning_iff]
      refine ⟨?_, ?_⟩
      · rw [FOProblem.isValidConnSet_iff]
        intro e' he'
        obtain ⟨e, heCon, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨huM, hvM, hne, hdual⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp
          ((FOProblem.isSpanning_iff _ _ _ _).mp hspan).1 e heCon
        refine ⟨hMimg ▸ Finset.mem_image_of_mem _ huM,
          hMimg ▸ Finset.mem_image_of_mem _ hvM, ?_, ?_⟩
        · intro heq
          apply hne
          rcases Prod.mk.inj heq with ⟨hcl, hk⟩
          exact Prod.ext hcl (hswap_inj e.1.inst e.2.inst hcl hk)
        · rw [hocc_eq, hocc_eq]; exact hdual
      · intro p'
        let p : prob.MatrixPath M := fun x hx ↦
          p' (reindexInst swapF x) (hMimg ▸ Finset.mem_image_of_mem _ hx)
        obtain ⟨x₁, hx₁, x₂, hx₂, hne, hconn⟩ :=
          (FOProblem.isClosedPath_iff _ _ _ _).mp
            (((FOProblem.isSpanning_iff _ _ _ _).mp hspan).2 p)
        rw [FOProblem.isClosedPath_iff]
        refine ⟨reindexInst swapF x₁, hMimg ▸ Finset.mem_image_of_mem _ hx₁,
          reindexInst swapF x₂, hMimg ▸ Finset.mem_image_of_mem _ hx₂, ?_,
          (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
        · intro heq
          apply hne
          rcases Prod.mk.inj heq with ⟨hcl, hk⟩
          exact Prod.ext hcl (hswap_inj x₁ x₂ hcl hk)
        · rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h12 | h21
          · exact Or.inl (Finset.mem_image.mpr ⟨(⟨x₁, p x₁ hx₁⟩, ⟨x₂, p x₂ hx₂⟩), h12, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨(⟨x₂, p x₂ hx₂⟩, ⟨x₁, p x₁ hx₁⟩), h21, rfl⟩)
    refine ⟨σ', Con', hspan', ?_⟩
    have hti : copySubstTuple prob σ' (cIdx, i) = copySubstTuple prob σ (cIdx, j) := by
      simp [copySubstTuple, σ', swapF]
    have htj : copySubstTuple prob σ' (cIdx, j) = copySubstTuple prob σ (cIdx, i) := by
      simp [copySubstTuple, σ', swapF, Nat.ne_of_gt hij]
    rw [hti, htj]
    rintro (hlt' | heq')
    · exact termListLt_asymm hlt hlt'
    · exact termListLt_irrefl funcOrd _ (heq' ▸ hlt)
  · exact ⟨σ, Con, hspan, hge⟩

/-- Topological linear extension of any strict partial order on a finite set `S`. -/
private theorem exists_topological_order {ι : Type*}
    (lt : ι → ι → Prop) (hirrefl : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n →
      ∃ f : Fin n → ι,
        Function.Injective f ∧
        (∀ k, f k ∈ S) ∧
        (∀ x ∈ S, ∃ k, f k = x) ∧
        (∀ a b : Fin n, a < b → ¬ lt (f b) (f a)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨fun k ↦ k.elim0, fun a ↦ a.elim0, fun k ↦ k.elim0,
      fun x hx ↦ by simp [hS] at hx, fun a ↦ a.elim0⟩
  | succ n ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick a `lt`-minimal element `m ∈ S` by strong induction on `{x ∈ S | lt x y}.card`.
    have hmin : ∃ m ∈ S, ∀ x ∈ S, ¬ lt x m := by
      have aux : ∀ (k : ℕ) (y : ι), y ∈ S → (S.filter fun x ↦ lt x y).card ≤ k →
          ∃ m ∈ S, ∀ x ∈ S, ¬ lt x m := by
        intro k
        induction k with
        | zero =>
          intro y hy hle
          refine ⟨y, hy, fun x hx hlt ↦ ?_⟩
          have hmem : x ∈ S.filter fun z ↦ lt z y := Finset.mem_filter.mpr ⟨hx, hlt⟩
          have hpos : 0 < (S.filter fun z ↦ lt z y).card := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        | succ k ihk =>
          intro y hy hle
          by_cases hminY : ∀ x ∈ S, ¬ lt x y
          · exact ⟨y, hy, hminY⟩
          · push Not at hminY
            obtain ⟨x, hxS, hltXY⟩ := hminY
            have hss : (S.filter fun z ↦ lt z x) ⊂ (S.filter fun z ↦ lt z y) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hltXY⟩, by simp [hirrefl x]⟩
              · intro z hz
                simp only [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, htrans z x y hz.2 hltXY⟩
            have hcardLt := Finset.card_lt_card hss
            exact ihk x hxS (by omega)
      obtain ⟨y, hy⟩ := hne
      exact aux S.card y hy (Finset.card_filter_le _ _)
    obtain ⟨m, hmS, hmMin⟩ := hmin
    have hcardEr : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmS, hcard]; omega
    obtain ⟨f', hinj', hmem', hsurj', hord'⟩ := ih (S.erase m) hcardEr
    let f : Fin (n + 1) → ι := Fin.cases m f'
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ b' =>
          exfalso
          have hmemB : f' b' ∈ S.erase m := hmem' b'
          have heqB : f' b' = m := by simpa [f] using hab.symm
          exact (Finset.mem_erase.mp hmemB).1 heqB
      | succ a' =>
        induction b using Fin.cases with
        | zero =>
          exfalso
          have hmemA : f' a' ∈ S.erase m := hmem' a'
          have heqA : f' a' = m := by simpa [f] using hab
          exact (Finset.mem_erase.mp hmemA).1 heqA
        | succ b' =>
          have heqAB : f' a' = f' b' := by simpa [f] using hab
          exact congrArg Fin.succ (hinj' heqAB)
    · intro k
      refine Fin.cases hmS (fun k' ↦ Finset.mem_of_mem_erase (hmem' k')) k
    · intro x hx
      by_cases hxm : x = m
      · exact ⟨0, by simp [f, hxm]⟩
      · obtain ⟨k', hk'⟩ := hsurj' x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
        exact ⟨k'.succ, by simpa [f] using hk'⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact (lt_irrefl _ hab).elim
        | succ b' => exact hmMin (f' b') (Finset.mem_of_mem_erase (hmem' b'))
      | succ a' =>
        induction b using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hab).elim
        | succ b' => exact hord' a' b' (Fin.succ_lt_succ_iff.mp hab)

/-- **Corollary (Substitution Symmetry Completeness)** (`main.tex:588-590`) and
**Combined Redundancy-Elimination Completeness** (Sections 6.1–6.3):
any spanning matrix `M` reduces to a minimal spanning matrix `M'` (of size `≤ M.card`) together
with a substitution `σ'` and connections `Con'` that simultaneously satisfies:
1. minimality (hence full connectivity, subsumption-freeness, and duplicate-freeness),
2. multiplicity prefix-closedness (`IsPrefixClosed M'`, `\eqref{eq:clauseIndexOrder}`),
3. instance-symmetry-freeness (`¬ HasInstanceSymmetry prob ord σ' M'`), and
4. substitution-symmetry ordering (`RespectsSubstOrder funcOrd prob σ' M'`). -/
theorem combined_symmetry_completeness [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] (funcOrd : LinearOrder (Σ n, L.Functions n))
    {prob : FOProblem L α} (ord : LinearOrder (Fin prob.clauses.length))
    {M : prob.ClauseMatrix} (hspan : prob.HasSpanningConnections M) :
    ∃ (M' : prob.ClauseMatrix) (σ' : prob.CopyVar → L.Term prob.CopyVar)
      (Con' : Finset prob.Connection),
      M'.card ≤ M.card ∧
      prob.IsMinimalSpanning M' ∧
      IsPrefixClosed M' ∧
      prob.IsSpanning σ' M' Con' ∧
      ¬ HasInstanceSymmetry prob ord σ' M' ∧
      RespectsSubstOrder funcOrd prob σ' M' := by
  classical
  -- Step 1: Obtain minimal, instance-symmetry-free `(M₁, σ₁, Con₁)`.
  obtain ⟨M₁, σ₁, Con₁, hcard₁, hmin₁, hsp₁, hnoSym₁⟩ :=
    instance_symmetry_completeness ord hspan
  have hdup₁ : ∀ x ∈ M₁, ∀ y ∈ M₁, x ≠ y →
      prob.substClauseSet σ₁ x ≠ prob.substClauseSet σ₁ y :=
    fun _ hx _ hy hne ↦ duplicateFree_of_minimalSpanning hmin₁ hsp₁ hx hy hne
  -- Step 2: For each clause `c`, topologically sort its copy indices in `M₁` by `TermListLt`
  -- into `0 .. clauseCount M₁ c - 1`!
  let copiesOf (c : Fin prob.clauses.length) : Finset ℕ :=
    (M₁.filter fun inst ↦ inst.1 = c).image Prod.snd
  have hmem_copiesOf : ∀ c k, k ∈ copiesOf c ↔ (c, k) ∈ M₁ := by
    intro c k
    simp only [copiesOf, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c', k'⟩, ⟨hm, rfl⟩, rfl⟩; exact hm
    · intro hm; exact ⟨(c, k), ⟨hm, rfl⟩, rfl⟩
  have htopo : ∀ c : Fin prob.clauses.length,
      ∃ g : Fin (copiesOf c).card → ℕ,
        Function.Injective g ∧
        (∀ i, g i ∈ copiesOf c) ∧
        (∀ k ∈ copiesOf c, ∃ i, g i = k) ∧
        (∀ a b : Fin (copiesOf c).card, a < b →
          ¬ TermListLt funcOrd (copySubstTuple prob σ₁ (c, g b))
              (copySubstTuple prob σ₁ (c, g a))) := by
    intro c
    exact exists_topological_order
      (fun k₁ k₂ ↦ TermListLt funcOrd (copySubstTuple prob σ₁ (c, k₁))
        (copySubstTuple prob σ₁ (c, k₂)))
      (fun k ↦ termListLt_irrefl funcOrd _)
      (fun _ _ _ ↦ termListLt_trans)
      (copiesOf c).card (copiesOf c) rfl
  let gOf (c : Fin prob.clauses.length) : Fin (copiesOf c).card → ℕ :=
    Classical.choose (htopo c)
  have hgOf_spec (c : Fin prob.clauses.length) := Classical.choose_spec (htopo c)
  let rankOf (inst : prob.ClauseInst) : ℕ :=
    if h : inst.2 ∈ copiesOf inst.1 then
      (Classical.choose ((hgOf_spec inst.1).2.2.1 inst.2 h)).val
    else inst.2
  have hrank_eq : ∀ c k (hk : k ∈ copiesOf c),
      gOf c ⟨rankOf (c, k), by simp [rankOf, hk]⟩ = k := by
    intro c k hk
    simp only [rankOf, hk, ↓reduceDIte]
    exact Classical.choose_spec ((hgOf_spec c).2.2.1 k hk)
  have hrank_g : ∀ c (i : Fin (copiesOf c).card), rankOf (c, gOf c i) = i.val := by
    intro c i
    have hmem : gOf c i ∈ copiesOf c := (hgOf_spec c).2.1 i
    have heq : gOf c ⟨rankOf (c, gOf c i), by simp [rankOf, hmem]⟩ = gOf c i :=
      hrank_eq c (gOf c i) hmem
    exact congrArg Fin.val ((hgOf_spec c).1 heq)
  have hrank_inj : ∀ a ∈ M₁, ∀ b ∈ M₁, a.1 = b.1 →
      rankOf a = rankOf b → a.2 = b.2 := by
    intro a ha b hb hcl hreq
    rcases a with ⟨ca, ka⟩; rcases b with ⟨cb, kb⟩
    dsimp only at hcl hreq
    subst hcl
    have hka : ka ∈ copiesOf ca := (hmem_copiesOf ca ka).mpr ha
    have hkb : kb ∈ copiesOf ca := (hmem_copiesOf ca kb).mpr hb
    have hfin : (⟨rankOf (ca, ka), by simp [rankOf, hka]⟩ : Fin (copiesOf ca).card) =
        ⟨rankOf (ca, kb), by simp [rankOf, hkb]⟩ := Fin.ext hreq
    rw [← hrank_eq ca ka hka, ← hrank_eq ca kb hkb, hfin]
  let M' : prob.ClauseMatrix := M₁.image (reindexInst rankOf)
  have hM'_mem : ∀ c i, (c, i) ∈ M' ↔ i < (copiesOf c).card := by
    intro c i
    simp only [M', Finset.mem_image, reindexInst_eq_pair]
    constructor
    · rintro ⟨⟨c', k'⟩, hm, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hk' : k' ∈ copiesOf c' := (hmem_copiesOf c' k').mpr hm
      simp only [rankOf, hk', ↓reduceDIte]
      exact (Classical.choose ((hgOf_spec c').2.2.1 k' hk')).isLt
    · intro hi
      refine ⟨(c, gOf c ⟨i, hi⟩), (hmem_copiesOf c _).mp ((hgOf_spec c).2.1 ⟨i, hi⟩), ?_⟩
      simp [hrank_g c ⟨i, hi⟩]
  have hcardM' : M'.card = M₁.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    rcases Prod.mk.inj hab with ⟨hcl, hk⟩
    exact Prod.ext hcl (hrank_inj a ha b hb hcl hk)
  have hprefM' : IsPrefixClosed M' := by
    rw [isPrefixClosed_iff]
    intro c k hk
    rw [hM'_mem] at hk ⊢
    omega
  let σ' : prob.CopyVar → L.Term prob.CopyVar := fun v ↦
    if h : v.1.2 < (copiesOf v.1.1).card then
      σ₁ ((v.1.1, gOf v.1.1 ⟨v.1.2, h⟩), v.2)
    else
      σ₁ v
  let Con' : Finset prob.Connection :=
    Con₁.image fun e ↦ (reindexOcc rankOf e.1, reindexOcc rankOf e.2)
  have hσ'_eq : ∀ inst ∈ M₁,
      (fun x ↦ σ' (reindexInst rankOf inst, x)) = (fun x ↦ σ₁ (inst, x)) := by
    intro inst hinst
    funext x
    have hk : inst.2 ∈ copiesOf inst.1 := (hmem_copiesOf inst.1 inst.2).mpr hinst
    have hlt : rankOf inst < (copiesOf inst.1).card := by
      simp only [rankOf, hk, ↓reduceDIte]
      exact (Classical.choose ((hgOf_spec inst.1).2.2.1 inst.2 hk)).isLt
    rw [reindexInst_eq_pair]
    simp only [σ', hlt, ↓reduceDIte]
    rw [hrank_eq inst.1 inst.2 hk]
  have hocc_eq : ∀ u : prob.LitOcc, u.inst ∈ M₁ →
      (prob.occLiteral (reindexOcc rankOf u)).subst σ' = (prob.occLiteral u).subst σ₁ := by
    intro u huM
    rw [occLiteral_reindexOcc_subst, FOProblem.occLiteral_subst, hσ'_eq u.inst huM]
  have hsp' : prob.IsSpanning σ' M' Con' := by
    rw [FOProblem.isSpanning_iff]
    refine ⟨?_, ?_⟩
    · rw [FOProblem.isValidConnSet_iff]
      intro e' he'
      obtain ⟨e, heCon, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨huM, hvM, hne, hdual⟩ := (FOProblem.isValidConnSet_iff _ _ _ _).mp
        ((FOProblem.isSpanning_iff _ _ _ _).mp hsp₁).1 e heCon
      refine ⟨Finset.mem_image_of_mem _ huM, Finset.mem_image_of_mem _ hvM, ?_, ?_⟩
      · intro heq
        apply hne
        rcases Prod.mk.inj heq with ⟨hcl, hk⟩
        exact Prod.ext hcl (hrank_inj e.1.inst huM e.2.inst hvM hcl hk)
      · rw [hocc_eq e.1 huM, hocc_eq e.2 hvM]
        exact hdual
    · intro p'
      let p : prob.MatrixPath M₁ := fun x hx ↦
        p' (reindexInst rankOf x) (Finset.mem_image_of_mem _ hx)
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp
          (((FOProblem.isSpanning_iff _ _ _ _).mp hsp₁).2 p)
      rw [FOProblem.isClosedPath_iff]
      refine ⟨reindexInst rankOf x₁, Finset.mem_image_of_mem _ hx₁,
        reindexInst rankOf x₂, Finset.mem_image_of_mem _ hx₂, ?_,
        (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
      · intro heq
        apply hne
        rcases Prod.mk.inj heq with ⟨hcl, hk⟩
        exact Prod.ext hcl (hrank_inj x₁ hx₁ x₂ hx₂ hcl hk)
      · rcases (FOProblem.connected_iff _ _ _ _).mp hconn with h12 | h21
        · exact Or.inl (Finset.mem_image.mpr ⟨(⟨x₁, p x₁ hx₁⟩, ⟨x₂, p x₂ hx₂⟩), h12, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨(⟨x₂, p x₂ hx₂⟩, ⟨x₁, p x₁ hx₁⟩), h21, rfl⟩)
  have hmin' : prob.IsMinimalSpanning M' := by
    rw [FOProblem.isMinimalSpanning_iff]
    refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ', Con', hsp'⟩, ?_⟩
    intro M'' hsub'' hM''
    obtain ⟨σ'', Con'', hsp''⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hM''
    let invF (inst : prob.ClauseInst) : ℕ :=
      if h : inst.2 < (copiesOf inst.1).card then gOf inst.1 ⟨inst.2, h⟩ else inst.2
    have hinv_inj : Set.InjOn (reindexInst invF) (M'' : Set prob.ClauseInst) := by
      intro a ha b hb heq
      have haM : a ∈ M'' := Finset.mem_coe.mp ha
      have hbM : b ∈ M'' := Finset.mem_coe.mp hb
      have ha' := (hM'_mem a.1 a.2).mp (hsub''.subset haM)
      have hb' := (hM'_mem b.1 b.2).mp (hsub''.subset hbM)
      rcases a with ⟨ca, ia⟩; rcases b with ⟨cb, ib⟩
      rcases Prod.mk.inj heq with ⟨hcl, hk⟩
      dsimp only at hcl hk ha' hb'
      subst hcl
      simp only [invF, ha', hb', ↓reduceDIte] at hk
      exact Prod.ext rfl (congrArg Fin.val ((hgOf_spec ca).1 hk))
    obtain ⟨σ₀, hsp₀, _, _⟩ := reindex_spanning hsp'' invF hinv_inj
    have hsub₁ : M''.image (reindexInst invF) ⊂ M₁ := by
      rw [Finset.ssubset_iff_of_subset]
      · have hcardLt : (M''.image (reindexInst invF)).card < M₁.card := by
          calc (M''.image (reindexInst invF)).card ≤ M''.card := Finset.card_image_le
            _ < M'.card := Finset.card_lt_card hsub''
            _ = M₁.card := hcardM'
        obtain ⟨x, hx₁, hxNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardLt
        exact ⟨x, hx₁, hxNot⟩
      · intro x hx
        obtain ⟨⟨c, i⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
        have hi := (hM'_mem c i).mp (hsub''.subset hmem)
        rw [reindexInst_eq_pair]
        simp only [invF, hi, ↓reduceDIte]
        exact (hmem_copiesOf c _).mp ((hgOf_spec c).2.1 ⟨i, hi⟩)
    exact ((FOProblem.isMinimalSpanning_iff _ _).mp hmin₁).2 _ hsub₁
      ((FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ₀, _, hsp₀⟩)
  have hnoSym' : ¬ HasInstanceSymmetry prob ord σ' M' := by
    rintro ⟨⟨c, i⟩, hiM', cIdx, hltOrd, ρ, heqSet⟩
    have hi : i < (copiesOf c).card := (hM'_mem c i).mp hiM'
    have horig : (c, gOf c ⟨i, hi⟩) ∈ M₁ := (hmem_copiesOf c _).mp ((hgOf_spec c).2.1 ⟨i, hi⟩)
    have hsetEq : prob.substClauseSet σ' (c, i) = prob.substClauseSet σ₁ (c, gOf c ⟨i, hi⟩) := by
      have heqFn : (fun x ↦ σ' ((c, i), x)) = (fun x ↦ σ₁ ((c, gOf c ⟨i, hi⟩), x)) := by
        funext x; simp [σ', hi]
      ext l
      rw [FOProblem.mem_substClauseSet_iff, FOProblem.mem_substClauseSet_iff]
      simp only [FOProblem.instLiteral_subst, heqFn]
    exact hnoSym₁ ⟨(c, gOf c ⟨i, hi⟩), horig, cIdx, hltOrd, ρ, heqSet.trans hsetEq⟩
  have hsubstOrd : RespectsSubstOrder funcOrd prob σ' M' := by
    intro c i j hiM' hjM' hij
    have hi : i < (copiesOf c).card := (hM'_mem c i).mp hiM'
    have hj : j < (copiesOf c).card := (hM'_mem c j).mp hjM'
    have hti : copySubstTuple prob σ' (c, i) = copySubstTuple prob σ₁ (c, gOf c ⟨i, hi⟩) := by
      simp [copySubstTuple, σ', hi]
    have htj : copySubstTuple prob σ' (c, j) = copySubstTuple prob σ₁ (c, gOf c ⟨j, hj⟩) := by
      simp [copySubstTuple, σ', hj]
    rw [hti, htj]
    rintro (hlt | heq)
    · exact (hgOf_spec c).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij hlt
    · have hpoint : ∀ x ∈ clauseVars prob.clauses[c],
          σ₁ ((c, gOf c ⟨i, hi⟩), x) = σ₁ ((c, gOf c ⟨j, hj⟩), x) := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
        have hget := congrArg (fun l ↦ l[idx]?) heq
        simp only [copySubstTuple, List.getElem?_map, List.getElem?_eq_getElem hidx,
          Option.map_some, Option.some.injEq] at hget
        exact hget
      have hsetEq : prob.substClauseSet σ₁ (c, gOf c ⟨i, hi⟩) =
          prob.substClauseSet σ₁ (c, gOf c ⟨j, hj⟩) := by
        ext l
        rw [FOProblem.mem_substClauseSet_iff, FOProblem.mem_substClauseSet_iff]
        have hlit : ∀ pos : Fin (prob.clauses[c]).length,
            (prob.instLiteral (c, gOf c ⟨i, hi⟩) pos).subst σ₁ =
              (prob.instLiteral (c, gOf c ⟨j, hj⟩) pos).subst σ₁ := by
          intro pos
          rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst]
          apply Literal.subst_congr
          intro x hx
          rw [Literal.mem_varFinset_iff, Atom.mem_varFinset_iff] at hx
          obtain ⟨t, ht⟩ := hx
          apply hpoint x
          simp only [clauseVars, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨prob.clauses[c][pos], List.getElem_mem pos.isLt, t,
            (mem_termVarsList_iff _ _).mpr ht⟩
        simp only [hlit]
      have hne : (c, gOf c ⟨i, hi⟩) ≠ (c, gOf c ⟨j, hj⟩) := by
        intro h
        have hgEq : gOf c ⟨i, hi⟩ = gOf c ⟨j, hj⟩ := congrArg Prod.snd h
        have hfin : (⟨i, hi⟩ : Fin (copiesOf c).card) = ⟨j, hj⟩ := (hgOf_spec c).1 hgEq
        have hijEq : i = j := congrArg Fin.val hfin
        omega
      exact hdup₁ _ ((hmem_copiesOf c _).mp ((hgOf_spec c).2.1 ⟨i, hi⟩))
        _ ((hmem_copiesOf c _).mp ((hgOf_spec c).2.1 ⟨j, hj⟩)) hne hsetEq
  exact ⟨M', σ', Con', by omega, hmin', hprefM', hsp', hnoSym', hsubstOrd⟩

/-- **Corollary (Substitution Symmetry Completeness)** (`main.tex:588-590`):
enforcing the substitution ordering `RespectsSubstOrder` on copies of the same clause preserves
completeness (proved directly from `combined_symmetry_completeness`). -/
theorem substitution_symmetry_completeness (funcOrd : LinearOrder (Σ n, L.Functions n))
    {prob : FOProblem L α} {M : prob.ClauseMatrix} (hspan : prob.HasSpanningConnections M) :
    ∃ (M' : prob.ClauseMatrix) (σ' : prob.CopyVar → L.Term prob.CopyVar)
      (Con' : Finset prob.Connection),
      M'.card ≤ M.card ∧
      prob.IsMinimalSpanning M' ∧
      prob.IsSpanning σ' M' Con' ∧
      RespectsSubstOrder funcOrd prob σ' M' := by
  classical
  obtain ⟨M', σ', Con', hcard, hmin, _, hsp, _, hord⟩ :=
    combined_symmetry_completeness funcOrd
      (inferInstance : LinearOrder (Fin prob.clauses.length)) hspan
  exact ⟨M', σ', Con', hcard, hmin, hsp, hord⟩

end Papers.arxiv_2402_10610
