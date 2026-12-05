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

public import Papers.arxiv_2402_10610.Tableau
public import Papers.arxiv_2402_10610.UnsatCore

/-!
# Worked Paper Examples: Figures 2 & 3, Unsat-Core Fairness (`ex:infExt`), and Input Subsumption

This module formalizes the worked examples from Sections 2.3, 5, and 6.2 of Eisenhofer, Rawson,
and Kovács, *Spanning Matrices via Satisfiability Solving* (`arXiv:2402.10610`):

1. **Figures 2 & 3 (`fig:tabvsmat`, `fig:openPath`, `main.tex:191-263`)**: the non-EPR 2-clause
   problem `∀ z. P(z) ∨ P(f(z))`, `∀ x y. ¬P(x) ∨ ¬P(f(y))`, its 3-clause minimal spanning matrix,
   matching closed connection tableau, $\mathcal{E}_M$ model, and the Fig. 3 fully connected
   unifiable matrix that fails to be spanning due to the bold open path.
2. **Unsat-core fairness example (`ex:infExt`, `main.tex:477-485`)**: `C := P(a)`,
   `D := ¬P(x) ∨ P(f(x))`, `E := ¬P(y)` illustrating why fairness over non-minimal unsat cores
   containing `κ_D` is required to eventually increment `κ_E` and find the 2-clause proof.
3. **Input-subsumption failure example (`main.tex:533-541`)**: the 4-clause problem `C := P(a)`,
   `D := Q(a)`, `E := ¬P(x) ∨ Q(x)`, `F := ¬Q(y)` showing `{C^0, E^0, F^0}` is minimal spanning,
   every minimal spanning matrix containing `C` uses `E`, and `σ(E)` is subsumed by `D`.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

private theorem dual_of_pos_atom {L : Language} {β : Type*} {l₁ l₂ : Literal L β}
    (hpos : l₁.pos = !l₂.pos) (hatom : l₁.atom = l₂.atom) : l₁.IsDual l₂ :=
  (Literal.isDual_iff l₁ l₂).mpr ⟨hatom, hpos⟩

private theorem const_subst {L : Language} {β γ : Type*} (c : L.Constants) (σ : β → L.Term γ) :
    (Constants.term c).subst σ = Constants.term c := by
  simp only [Constants.term, Term.subst]
  congr 1
  funext i
  exact i.elim0

private theorem exists_matrixModel_of_eq {L : Language} {α : Type*} {prob : FOProblem L α}
    {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (hex : ∃ val : MatrixVar prob d₁ → Bool, IsMatrixEncodingModel prob d₁ val) :
    ∃ val : MatrixVar prob d₂ → Bool, IsMatrixEncodingModel prob d₂ val :=
  h ▸ hex

/-! ### 1. Figures 2 & 3 (`fig:tabvsmat`, `fig:openPath`, `main.tex:191-263`) -/

/-- Signature for Figures 2 and 3: one unary function symbol `f` and one unary predicate `P`. -/
@[expose]
def Fig2Lang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

/-- Unary function application `f(t)` in `Fig2Lang`. -/
def fig2F {β : Type*} (t : Fig2Lang.Term β) : Fig2Lang.Term β :=
  Term.func (l := 1) () (fun _ ↦ t)

/-- Signed unary predicate literal `(pos, P(t))` in `Fig2Lang`. -/
def fig2Lit {β : Type*} (pos : Bool) (t : Fig2Lang.Term β) : Literal Fig2Lang β :=
  ⟨pos, ⟨1, (), fun _ ↦ t⟩⟩

private theorem fig2Lit_subst_atom {β γ : Type*} (pos : Bool) (t : Fig2Lang.Term β)
    (σ : β → Fig2Lang.Term γ) :
    ((fig2Lit pos t).subst σ).atom = Atom.mk (L := Fig2Lang) 1 () (fun _ ↦ t.subst σ) := by
  rw [Literal.subst_atom]
  exact Atom.subst_mk (L := Fig2Lang) (n := 1) () (fun _ ↦ t) σ

private theorem fig2Lit_subst_pos {β γ : Type*} (pos : Bool) (t : Fig2Lang.Term β)
    (σ : β → Fig2Lang.Term γ) :
    ((fig2Lit pos t).subst σ).pos = pos := by
  rw [Literal.subst_pos]
  rfl

private theorem fig2Atom_inj {β : Type*} {t₁ t₂ : Fig2Lang.Term β}
    (h : Atom.mk (L := Fig2Lang) 1 () (fun _ ↦ t₁) = Atom.mk 1 () (fun _ ↦ t₂)) :
    t₁ = t₂ := by
  injection h with _ _ ht
  exact congrFun ht 0

/-- The non-EPR 2-clause problem of Figures 2 and 3 (`main.tex:191-198`):
* Clause `0` (start): `∀ z. P(z) ∨ P(f(z))`
* Clause `1` (non-start): `∀ x y. ¬P(x) ∨ ¬P(f(y))` -/
def fig2Problem : FOProblem Fig2Lang ℕ where
  clauses :=
    [ [fig2Lit true (Term.var 0), fig2Lit true (fig2F (Term.var 0))],
      [fig2Lit false (Term.var 0), fig2Lit false (fig2F (Term.var 1))] ]
  isStart i := decide (i.val = 0)

/-- Clause index `0` (`P(z) ∨ P(f(z))`) in `fig2Problem`. -/
def fig2C0 : Fin fig2Problem.clauses.length := ⟨0, by decide⟩

/-- Clause index `1` (`¬P(x) ∨ ¬P(f(y))`) in `fig2Problem`. -/
def fig2C1 : Fin fig2Problem.clauses.length := ⟨1, by decide⟩

private theorem fig2_clause_len (i : Fin fig2Problem.clauses.length) :
    (fig2Problem.clauses[i]).length = 2 := by
  have hi : i.val < 2 := i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
  · rw [show i = fig2C0 from Fin.ext h]; rfl
  · rw [show i = fig2C1 from Fin.ext h]; rfl

private theorem fig2_lit00 (p : Fin (fig2Problem.clauses[fig2C0]).length) (hp : p.val = 0) :
    fig2Problem.clauses[fig2C0][p] = fig2Lit true (Term.var 0) := by
  have : p = ⟨0, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem fig2_lit01 (p : Fin (fig2Problem.clauses[fig2C0]).length) (hp : p.val = 1) :
    fig2Problem.clauses[fig2C0][p] = fig2Lit true (fig2F (Term.var 0)) := by
  have : p = ⟨1, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem fig2_lit10 (p : Fin (fig2Problem.clauses[fig2C1]).length) (hp : p.val = 0) :
    fig2Problem.clauses[fig2C1][p] = fig2Lit false (Term.var 0) := by
  have : p = ⟨0, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem fig2_lit11 (p : Fin (fig2Problem.clauses[fig2C1]).length) (hp : p.val = 1) :
    fig2Problem.clauses[fig2C1][p] = fig2Lit false (fig2F (Term.var 1)) := by
  have : p = ⟨1, by decide⟩ := Fin.ext hp; subst this; rfl

/-- The non-start clause `¬P(x) ∨ ¬P(f(y))` is satisfiable (interpreting `P` as `False`), so
`fig2Problem.StartAppropriate` holds. -/
theorem fig2Problem_startAppropriate : fig2Problem.StartAppropriate := by
  apply FOProblem.startAppropriate_of_nonStart_satisfiable
  rw [FOProblem.nonStartSatisfiable_iff]
  let str : Fig2Lang.Structure PUnit :=
    { funMap := fun {n} _ _ ↦ PUnit.unit
      RelMap := fun {n} _ _ ↦ False }
  refine ⟨PUnit, ⟨PUnit.unit⟩, str, fun i hi v ↦ ?_⟩
  have hlt : i.val < 2 := i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
  · simp [fig2Problem, h0] at hi
  · have hiEq : i = fig2C1 := Fin.ext h1
    subst hiEq
    rw [Clause.realize_iff]
    refine ⟨fig2Lit false (Term.var 0), by simp [fig2Problem, fig2C1], ?_⟩
    rw [Literal.realize_iff]
    simp only [fig2Lit, Bool.false_eq_true, ↓reduceIte, Atom.realize_iff]
    exact id

/-- The 3-clause matrix `{C₀⁰, C₁⁰, C₁¹}` of Figures 2 and 3. -/
def fig2Matrix : fig2Problem.ClauseMatrix :=
  {(fig2C0, 0), (fig2C1, 0), (fig2C1, 1)}

/-- The global unifier `σ` for Figure 2 (`main.tex:237`): `σ(z⁰) = f(y⁰)`, `σ(x⁰) = f(y⁰)`,
`σ(x¹) = f(f(y⁰))`, `σ(y¹) = f(y⁰)`. -/
def fig2Subst : fig2Problem.CopyVar → Fig2Lang.Term fig2Problem.CopyVar :=
  let y0 : Fig2Lang.Term fig2Problem.CopyVar := Term.var ((fig2C1, 0), 1)
  fun
  | (inst, x) =>
    if inst = (fig2C0, 0) then fig2F y0
    else if inst = (fig2C1, 0) then
      if x = 0 then fig2F y0 else y0
    else if inst = (fig2C1, 1) then
      if x = 0 then fig2F (fig2F y0) else fig2F y0
    else Term.var (inst, x)

/-- The four connections of Figure 2 (`main.tex:211-215`). -/
def fig2Conns : Finset fig2Problem.Connection :=
  let u0 : fig2Problem.LitOcc := ⟨(fig2C0, 0), ⟨0, by decide⟩⟩
  let u1 : fig2Problem.LitOcc := ⟨(fig2C0, 0), ⟨1, by decide⟩⟩
  let v00 : fig2Problem.LitOcc := ⟨(fig2C1, 0), ⟨0, by decide⟩⟩
  let v01 : fig2Problem.LitOcc := ⟨(fig2C1, 0), ⟨1, by decide⟩⟩
  let v10 : fig2Problem.LitOcc := ⟨(fig2C1, 1), ⟨0, by decide⟩⟩
  let v11 : fig2Problem.LitOcc := ⟨(fig2C1, 1), ⟨1, by decide⟩⟩
  {(u0, v00), (u0, v01), (u1, v10), (u1, v11)}

private theorem fig2_duals :
    let u0 : fig2Problem.LitOcc := ⟨(fig2C0, 0), ⟨0, by decide⟩⟩
    let u1 : fig2Problem.LitOcc := ⟨(fig2C0, 0), ⟨1, by decide⟩⟩
    let v00 : fig2Problem.LitOcc := ⟨(fig2C1, 0), ⟨0, by decide⟩⟩
    let v01 : fig2Problem.LitOcc := ⟨(fig2C1, 0), ⟨1, by decide⟩⟩
    let v10 : fig2Problem.LitOcc := ⟨(fig2C1, 1), ⟨0, by decide⟩⟩
    let v11 : fig2Problem.LitOcc := ⟨(fig2C1, 1), ⟨1, by decide⟩⟩
    ((fig2Problem.occLiteral u0).subst fig2Subst).IsDual
      ((fig2Problem.occLiteral v00).subst fig2Subst) ∧
    ((fig2Problem.occLiteral u0).subst fig2Subst).IsDual
      ((fig2Problem.occLiteral v01).subst fig2Subst) ∧
    ((fig2Problem.occLiteral u1).subst fig2Subst).IsDual
      ((fig2Problem.occLiteral v10).subst fig2Subst) ∧
    ((fig2Problem.occLiteral u1).subst fig2Subst).IsDual
      ((fig2Problem.occLiteral v11).subst fig2Subst) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply dual_of_pos_atom
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
        fig2_lit10 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
        fig2_lit10 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
      congr 1
  · apply dual_of_pos_atom
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
        fig2_lit11 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
        fig2_lit11 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
      congr 1
  · apply dual_of_pos_atom
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
        fig2_lit10 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
        fig2_lit10 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
      congr 1
  · apply dual_of_pos_atom
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
        fig2_lit11 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
    · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
        fig2_lit11 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
      congr 1

/-- **Figure 2 (Matrix Proof, `fig:tabvsmat`, `main.tex:200-217`)**:
`fig2Conns` is a spanning set of connections for `fig2Matrix` under `fig2Subst`. -/
theorem fig2_isSpanning : fig2Problem.IsSpanning fig2Subst fig2Matrix fig2Conns := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := fig2_duals
  rw [FOProblem.isSpanning_iff, FOProblem.isValidConnSet_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [fig2Conns, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, hd1⟩
    · exact ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, hd2⟩
    · exact ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, hd3⟩
    · exact ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, hd4⟩
  · intro p
    have hm0 : (fig2C0, 0) ∈ fig2Matrix := by simp [fig2Matrix]
    have hm1 : (fig2C1, 0) ∈ fig2Matrix := by simp [fig2Matrix]
    have hm2 : (fig2C1, 1) ∈ fig2Matrix := by simp [fig2Matrix]
    rw [FOProblem.isClosedPath_iff]
    have hlt0 : (p (fig2C0, 0) hm0).val < 2 := (p (fig2C0, 0) hm0).isLt
    rcases (by omega : (p (fig2C0, 0) hm0).val = 0 ∨ (p (fig2C0, 0) hm0).val = 1) with h0 | h0
    · have hp0Eq : p (fig2C0, 0) hm0 = ⟨0, by decide⟩ := Fin.ext h0
      have hlt1 : (p (fig2C1, 0) hm1).val < 2 := (p (fig2C1, 0) hm1).isLt
      rcases (by omega : (p (fig2C1, 0) hm1).val = 0 ∨ (p (fig2C1, 0) hm1).val = 1) with h1 | h1
      · refine ⟨(fig2C0, 0), hm0, (fig2C1, 0), hm1, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        rw [hp0Eq, show p (fig2C1, 0) hm1 = ⟨0, by decide⟩ from Fin.ext h1]; simp [fig2Conns]
      · refine ⟨(fig2C0, 0), hm0, (fig2C1, 0), hm1, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        rw [hp0Eq, show p (fig2C1, 0) hm1 = ⟨1, by decide⟩ from Fin.ext h1]; simp [fig2Conns]
    · have hp0Eq : p (fig2C0, 0) hm0 = ⟨1, by decide⟩ := Fin.ext h0
      have hlt2 : (p (fig2C1, 1) hm2).val < 2 := (p (fig2C1, 1) hm2).isLt
      rcases (by omega : (p (fig2C1, 1) hm2).val = 0 ∨ (p (fig2C1, 1) hm2).val = 1) with h2 | h2
      · refine ⟨(fig2C0, 0), hm0, (fig2C1, 1), hm2, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        rw [hp0Eq, show p (fig2C1, 1) hm2 = ⟨0, by decide⟩ from Fin.ext h2]; simp [fig2Conns]
      · refine ⟨(fig2C0, 0), hm0, (fig2C1, 1), hm2, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        rw [hp0Eq, show p (fig2C1, 1) hm2 = ⟨1, by decide⟩ from Fin.ext h2]; simp [fig2Conns]

private def fig2TermDepth {β : Type*} : Fig2Lang.Term β → ℕ
  | .var _ => 0
  | @Term.func _ _ n f ts =>
    match n, f with
    | 1, () => fig2TermDepth (ts 0) + 1
    | 0, f => f.elim
    | _ + 2, f => f.elim

private theorem fig2Term_ne_fig2F {β : Type*} (t : Fig2Lang.Term β) : t ≠ fig2F t := by
  intro h
  have hd := congrArg fig2TermDepth h
  simp only [fig2F, fig2TermDepth] at hd
  omega

/-- **Figure 2 (Minimal Spanning Matrix, `fig:tabvsmat`)**: `fig2Matrix` is minimal spanning
(removing any of the 3 clauses destroys spanningness). -/
theorem fig2_minimalSpanning : fig2Problem.IsMinimalSpanning fig2Matrix := by
  rw [FOProblem.isMinimalSpanning_iff]
  refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨fig2Subst, fig2Conns, fig2_isSpanning⟩,
    fun M' hsub hspan' ↦ ?_⟩
  obtain ⟨σ, Con, hsp⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hspan'
  rw [FOProblem.isSpanning_iff] at hsp
  have hM'sub : M' ⊆ fig2Matrix := hsub.subset
  by_cases h0 : (fig2C0, 0) ∈ M'
  · have hnotBoth : ¬ ((fig2C1, 0) ∈ M' ∧ (fig2C1, 1) ∈ M') := by
      intro ⟨h1, h2⟩
      apply hsub.ne
      apply Finset.Subset.antisymm hM'sub
      intro x hx
      simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    by_cases hexC1 : ∃ k : ℕ, (fig2C1, k) ∈ M'
    · obtain ⟨k, hkM'⟩ := hexC1
      have hne01 : (fig2C1, k) ≠ (fig2C0, 0) := by
        intro h; have h1 := congrArg (fun p : fig2Problem.ClauseInst ↦ p.1.val) h
        simp [fig2C0, fig2C1] at h1
      have honly : ∀ c ∈ M', c = (fig2C0, 0) ∨ c = (fig2C1, k) := by
        intro c hc
        have hmem := hM'sub hc
        have hkMem := hM'sub hkM'
        simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hmem hkMem
        rcases hkMem with hk0 | hk0 | hk1
        · exact (hne01 hk0).elim
        · have hkeq : k = 0 := congrArg Prod.snd hk0
          subst hkeq
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnotBoth ⟨hkM', hc⟩).elim
        · have hkeq : k = 1 := congrArg Prod.snd hk1
          subst hkeq
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hnotBoth ⟨hc, hkM'⟩).elim
          · exact Or.inr rfl
      have hdualAt : ∀ (p0 p1 : Fin 2),
          ((fig2Problem.occLiteral ⟨(fig2C0, 0), ⟨p0.val, by
            rw [fig2_clause_len]; exact p0.isLt⟩⟩).subst σ).IsDual
            ((fig2Problem.occLiteral ⟨(fig2C1, k), ⟨p1.val, by
              rw [fig2_clause_len]; exact p1.isLt⟩⟩).subst σ) := by
        intro p0 p1
        let path : fig2Problem.MatrixPath M' := fun inst _ ↦
          if inst = (fig2C0, 0) then ⟨p0.val, by rw [fig2_clause_len]; exact p0.isLt⟩
          else ⟨p1.val, by rw [fig2_clause_len]; exact p1.isLt⟩
        obtain ⟨c₁, hc₁, c₂, hc₂, hne, hconn⟩ :=
          (FOProblem.isClosedPath_iff _ _ _ _).mp (hsp.2 path)
        have hdual := (hsp.1.connected_dual hconn).2.2.2
        rcases honly c₁ hc₁ with rfl | rfl <;> rcases honly c₂ hc₂ with rfl | rfl
        · exact (hne rfl).elim
        · simpa [path, hne01] using hdual
        · simpa [path, hne01] using hdual.symm
        · exact (hne rfl).elim
      have hd00 := ((Literal.isDual_iff _ _).mp (hdualAt 0 0)).1
      have hd10 := ((Literal.isDual_iff _ _).mp (hdualAt 1 0)).1
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
        fig2_lit10 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom] at hd00
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
        fig2_lit10 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom] at hd10
      have heq0 : σ ((fig2C0, 0), 0) = σ ((fig2C1, k), 0) := by
        simpa [Term.subst] using fig2Atom_inj hd00
      have heq1 : fig2F (σ ((fig2C0, 0), 0)) = σ ((fig2C1, k), 0) := by
        simpa [fig2F, Term.subst] using fig2Atom_inj hd10
      exact fig2Term_ne_fig2F (σ ((fig2C0, 0), 0)) (heq0.trans heq1.symm)
    · let path : fig2Problem.MatrixPath M' := fun inst _ ↦ ⟨0, by rw [fig2_clause_len]; omega⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, _⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hsp.2 path)
      have hc1Eq : c₁ = (fig2C0, 0) := by
        have hm := hM'sub hc₁
        simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact (hexC1 ⟨0, hc₁⟩).elim
        · exact (hexC1 ⟨1, hc₁⟩).elim
      have hc2Eq : c₂ = (fig2C0, 0) := by
        have hm := hM'sub hc₂
        simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact (hexC1 ⟨0, hc₂⟩).elim
        · exact (hexC1 ⟨1, hc₂⟩).elim
      exact hne (hc1Eq.trans hc2Eq.symm)
  · let path : fig2Problem.MatrixPath M' := fun inst _ ↦ ⟨0, by rw [fig2_clause_len]; omega⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, _, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp (hsp.2 path)
    have hdual := (hsp.1.connected_dual hconn).2.2.2
    have hneg : ∀ c (hc : c ∈ M'),
        ((fig2Problem.occLiteral ⟨c, path c hc⟩).subst σ).pos = false := by
      intro c hc
      have hm := hM'sub hc
      simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (h0 hc).elim
      · rw [FOProblem.occLiteral_subst, fig2_lit10 _ rfl, fig2Lit_subst_pos]
      · rw [FOProblem.occLiteral_subst, fig2_lit10 _ rfl, fig2Lit_subst_pos]
    have hp := ((Literal.isDual_iff _ _).mp hdual).2
    rw [hneg c₁ hc₁, hneg c₂ hc₂] at hp
    simp at hp

/-- **Figure 2 (Closed Connection Tableau, `fig:tabvsmat`, `main.tex:218-236`)**:
the matching connection tableau of depth `1` under `fig2Subst`. -/
theorem fig2_closedTableau : ClosedTableau fig2Problem fig2Subst 1 := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := fig2_duals
  rw [closedTableau_iff]
  refine ⟨(fig2C0, 0), by decide, fun pos ↦ ?_⟩
  have hlt : pos.val < 2 := pos.isLt
  rcases (by omega : pos.val = 0 ∨ pos.val = 1) with h0 | h1
  · have hpEq : pos = ⟨0, by decide⟩ := Fin.ext h0
    subst hpEq
    refine .extension (fig2C1, 0) ⟨0, by decide⟩ (by decide) (by simpa using hd1) fun p' hp' ↦ ?_
    have hlt' : p'.val < 2 := by rw [← fig2_clause_len fig2C1]; exact p'.isLt
    have hne : p'.val ≠ 0 := fun h ↦ hp' (Fin.ext h)
    have hp'1 : p' = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
    subst hp'1
    exact .reduction (by simp) (by decide) hd2.symm
  · have hpEq : pos = ⟨1, by decide⟩ := Fin.ext h1
    subst hpEq
    refine .extension (fig2C1, 1) ⟨0, by decide⟩ (by decide) (by simpa using hd3) fun p' hp' ↦ ?_
    have hlt' : p'.val < 2 := by rw [← fig2_clause_len fig2C1]; exact p'.isLt
    have hne : p'.val ≠ 0 := fun h ↦ hp' (Fin.ext h)
    have hp'1 : p' = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
    subst hp'1
    exact .reduction (by simp) (by decide) hd4.symm

/-- Non-vacuity witness for Theorems 2 & 3 (`matrixEncoding_complete` and
`matrixEncoding_unsat_firstOrder`) on Figure 2. -/
theorem fig2_matrixEncodingModel :
    (∃ val : MatrixVar fig2Problem 3 → Bool, IsMatrixEncodingModel fig2Problem 3 val) ∧
      ¬ fig2Problem.Satisfiable := by
  have hex : ∃ val : MatrixVar fig2Problem 3 → Bool, IsMatrixEncodingModel fig2Problem 3 val :=
    exists_matrixModel_of_eq (by decide : fig2Matrix.card = 3)
      (matrixEncoding_complete fig2Problem_startAppropriate
        ((FOProblem.isMinimalSpanning_iff _ _).mp fig2_minimalSpanning).1)
  obtain ⟨val, hval⟩ := hex
  exact ⟨⟨val, hval⟩, matrixEncoding_unsat_firstOrder hval⟩

/-- Global unifier for the unfinished matrix of Figure 3 (`fig:openPath`, `main.tex:240-263`):
`σ(z⁰) = f(y⁰)`, `σ(x⁰) = f(y⁰)`, `σ(x¹) = f(y⁰)`, `σ(y¹) = f(y⁰)`. -/
def fig3Subst : fig2Problem.CopyVar → Fig2Lang.Term fig2Problem.CopyVar :=
  let y0 : Fig2Lang.Term fig2Problem.CopyVar := Term.var ((fig2C1, 0), 1)
  fun
  | (inst, x) =>
    if inst = (fig2C0, 0) then fig2F y0
    else if inst = (fig2C1, 0) then
      if x = 0 then fig2F y0 else y0
    else if inst = (fig2C1, 1) then fig2F y0
    else Term.var (inst, x)

/-- The four connections of Figure 3 (`main.tex:253-257`). -/
def fig3Conns : Finset fig2Problem.Connection :=
  let u0 : fig2Problem.LitOcc := ⟨(fig2C0, 0), ⟨0, by decide⟩⟩
  let u1 : fig2Problem.LitOcc := ⟨(fig2C0, 0), ⟨1, by decide⟩⟩
  let v00 : fig2Problem.LitOcc := ⟨(fig2C1, 0), ⟨0, by decide⟩⟩
  let v01 : fig2Problem.LitOcc := ⟨(fig2C1, 0), ⟨1, by decide⟩⟩
  let v10 : fig2Problem.LitOcc := ⟨(fig2C1, 1), ⟨0, by decide⟩⟩
  let v11 : fig2Problem.LitOcc := ⟨(fig2C1, 1), ⟨1, by decide⟩⟩
  {(u0, v00), (u0, v01), (u0, v10), (u1, v11)}

/-- **Figure 3 (`fig:openPath`, `main.tex:240-263`)**: `fig3Conns` is fully connected and
unifiable under `fig3Subst`, yet **not** spanning because the bold path
`{P(f(z⁰)), ¬P(f(y⁰)), ¬P(x¹)}` is open. This witnesses sharpness of Theorem 1 and the necessity
of open-path elimination `(8)`. -/
theorem fig3_fullyConnected_unifiable_not_spanning :
    fig2Problem.IsFullyConnected fig2Matrix fig3Conns ∧
    fig2Problem.IsValidConnSet fig3Subst fig2Matrix fig3Conns ∧
    ¬ fig2Problem.IsSpanning fig3Subst fig2Matrix fig3Conns := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FOProblem.isFullyConnected_iff]
    intro inst hinst pos
    simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hinst
    rcases hinst with rfl | rfl | rfl
    · have hlt : pos.val < 2 := pos.isLt
      rcases (by omega : pos.val = 0 ∨ pos.val = 1) with h0 | h1
      · refine ⟨(fig2C1, 0), by simp [fig2Matrix], by decide, ⟨0, by decide⟩,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        rw [show pos = ⟨0, by decide⟩ from Fin.ext h0]; simp [fig3Conns]
      · refine ⟨(fig2C1, 1), by simp [fig2Matrix], by decide, ⟨1, by decide⟩,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        rw [show pos = ⟨1, by decide⟩ from Fin.ext h1]; simp [fig3Conns]
    · have hlt : pos.val < 2 := pos.isLt
      rcases (by omega : pos.val = 0 ∨ pos.val = 1) with h0 | h1
      · refine ⟨(fig2C0, 0), by simp [fig2Matrix], by decide, ⟨0, by decide⟩,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inr ?_)⟩
        rw [show pos = ⟨0, by decide⟩ from Fin.ext h0]; simp [fig3Conns]
      · refine ⟨(fig2C0, 0), by simp [fig2Matrix], by decide, ⟨0, by decide⟩,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inr ?_)⟩
        rw [show pos = ⟨1, by decide⟩ from Fin.ext h1]; simp [fig3Conns]
    · have hlt : pos.val < 2 := pos.isLt
      rcases (by omega : pos.val = 0 ∨ pos.val = 1) with h0 | h1
      · refine ⟨(fig2C0, 0), by simp [fig2Matrix], by decide, ⟨0, by decide⟩,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inr ?_)⟩
        rw [show pos = ⟨0, by decide⟩ from Fin.ext h0]; simp [fig3Conns]
      · refine ⟨(fig2C0, 0), by simp [fig2Matrix], by decide, ⟨1, by decide⟩,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inr ?_)⟩
        rw [show pos = ⟨1, by decide⟩ from Fin.ext h1]; simp [fig3Conns]
  · rw [FOProblem.isValidConnSet_iff]
    intro c hc
    simp only [fig3Conns, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, dual_of_pos_atom ?_ ?_⟩
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
          fig2_lit10 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
          fig2_lit10 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
        congr 1
    · refine ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, dual_of_pos_atom ?_ ?_⟩
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
          fig2_lit11 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
          fig2_lit11 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
        congr 1
    · refine ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, dual_of_pos_atom ?_ ?_⟩
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
          fig2_lit10 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit00 _ rfl,
          fig2_lit10 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
        congr 1
    · refine ⟨by simp [fig2Matrix], by simp [fig2Matrix], by decide, dual_of_pos_atom ?_ ?_⟩
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
          fig2_lit11 _ rfl, fig2Lit_subst_pos, fig2Lit_subst_pos]; rfl
      · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, fig2_lit01 _ rfl,
          fig2_lit11 _ rfl, fig2Lit_subst_atom, fig2Lit_subst_atom]
        congr 1
  · intro hspan
    rw [FOProblem.isSpanning_iff] at hspan
    let openPath : fig2Problem.MatrixPath fig2Matrix := fun inst _ ↦
      if inst = (fig2C0, 0) then ⟨1, by rw [fig2_clause_len]; omega⟩
      else if inst = (fig2C1, 0) then ⟨1, by rw [fig2_clause_len]; omega⟩
      else ⟨0, by rw [fig2_clause_len]; omega⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, _, hconn⟩ :=
      (FOProblem.isClosedPath_iff _ _ _ _).mp (hspan.2 openPath)
    have hmem : ∀ a b : fig2Problem.LitOcc, (a, b) ∈ fig3Conns →
        (a.inst = (fig2C0, 0) ∧ a.pos.val = 0) ∨ (b.inst = (fig2C1, 1) ∧ b.pos.val = 1) := by
      intro a b hab
      simp only [fig3Conns, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hnotOpen : ∀ c (hc : c ∈ fig2Matrix),
        ¬ (c = (fig2C0, 0) ∧ (openPath c hc).val = 0) ∧
        ¬ (c = (fig2C1, 1) ∧ (openPath c hc).val = 1) := by
      intro c hc
      simp only [fig2Matrix, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨by simp [openPath], by intro ⟨h, _⟩; exact absurd h (by decide)⟩
      · exact ⟨by intro ⟨h, _⟩; exact absurd h (by decide),
          by intro ⟨h, _⟩; exact absurd h (by decide)⟩
      · have hne0 : (fig2C1, 1) ≠ (fig2C0, 0) := by decide
        have hne1 : (fig2C1, 1) ≠ (fig2C1, 0) := by decide
        exact ⟨by intro ⟨h, _⟩; exact absurd h hne0, by simp [openPath, hne0, hne1]⟩
    rcases (FOProblem.connected_iff _ _ _ _).mp hconn with hm | hm
    · rcases hmem _ _ hm with h | h
      · exact (hnotOpen c₁ hc₁).1 h
      · exact (hnotOpen c₂ hc₂).2 h
    · rcases hmem _ _ hm with h | h
      · exact (hnotOpen c₂ hc₂).1 h
      · exact (hnotOpen c₁ hc₁).2 h

/-! ### 2. Unsat-Core Fairness Example (`ex:infExt`, `main.tex:477-485`) -/

/-- Signature for Example `ex:infExt` (`main.tex:477-485`) and Section 6.4 (`main.tex:598-599`):
constant `a`, unary function `f`, and unary predicate `P`. -/
@[expose]
def AFLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

/-- Constant `a` in `AFLang`. -/
@[expose]
def afConstA {β : Type*} : AFLang.Term β := Constants.term ()

/-- Any 0-ary `AFLang` function application equals `afConstA`. -/
theorem afConstA_eq_func {β : Type*} (ts : Fin 0 → AFLang.Term β) :
    Term.func (L := AFLang) (l := 0) () ts = afConstA := by
  simp only [afConstA, Constants.term]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Unary function `f(t)` in `AFLang`. -/
@[expose]
def afFuncF {β : Type*} (t : AFLang.Term β) : AFLang.Term β := Term.func (l := 1) () (fun _ ↦ t)

/-- Unary predicate literal `(pos, P(t))` in `AFLang`. -/
def afLit {β : Type*} (pos : Bool) (t : AFLang.Term β) : Literal AFLang β :=
  ⟨pos, ⟨1, (), fun _ ↦ t⟩⟩

private theorem afLit_subst_atom {β γ : Type*} (pos : Bool) (t : AFLang.Term β)
    (σ : β → AFLang.Term γ) :
    ((afLit pos t).subst σ).atom = Atom.mk (L := AFLang) 1 () (fun _ ↦ t.subst σ) := by
  rw [Literal.subst_atom]
  exact Atom.subst_mk (L := AFLang) (n := 1) () (fun _ ↦ t) σ

private theorem afLit_subst_pos {β γ : Type*} (pos : Bool) (t : AFLang.Term β)
    (σ : β → AFLang.Term γ) :
    ((afLit pos t).subst σ).pos = pos := by
  rw [Literal.subst_pos]
  rfl

/-- The 3-clause fairness example (`ex:infExt`, `main.tex:477-485`):
* `0` (`C`, start): `P(a)`
* `1` (`D`): `∀ x. ¬P(x) ∨ P(f(x))`
* `2` (`E`): `∀ y. ¬P(y)` -/
def infExtProblem : FOProblem AFLang ℕ where
  clauses :=
    [ [afLit true afConstA],
      [afLit false (Term.var 0), afLit true (afFuncF (Term.var 0))],
      [afLit false (Term.var 0)] ]
  isStart i := decide (i.val = 0)

/-- **Fairness Example (`ex:infExt`, `main.tex:477-485`)**:
1. At every multiplicity `μ_n = (1, n, 0)` (no copies of `E`), `{D, E}` is an unsat core
   containing `κ_D` regardless of how large `n = μ(D)` grows, and
2. As soon as `μ(E) ≥ 1` (and `μ(C) ≥ 1`), the obvious 2-clause proof `{C⁰, E⁰}` yields a
   `κ`-satisfying model of $\mathcal{E}_U(\mu)$. -/
theorem infExt_fairness_example :
    (∀ n : ℕ,
      let μ : Fin infExtProblem.clauses.length → ℕ :=
        fun i ↦ match i.val with | 0 => 1 | 1 => n | _ => 0
      IsUnsatCore infExtProblem μ {⟨1, by decide⟩, ⟨2, by decide⟩}) ∧
    (∀ μ : Fin infExtProblem.clauses.length → ℕ,
      1 ≤ μ ⟨0, by decide⟩ → 1 ≤ μ ⟨2, by decide⟩ →
      ∃ val : UnsatCoreVar infExtProblem μ → Bool,
        IsUnsatCoreModel infExtProblem μ val ∧ SatisfiesKappa Finset.univ val) := by
  let c0 : Fin infExtProblem.clauses.length := ⟨0, by decide⟩
  let c1 : Fin infExtProblem.clauses.length := ⟨1, by decide⟩
  let c2 : Fin infExtProblem.clauses.length := ⟨2, by decide⟩
  have hl0 : ∀ p : Fin (infExtProblem.clauses[c0]).length, p.val = 0 →
      infExtProblem.clauses[c0][p] = afLit true afConstA := by
    intro ⟨v, _⟩ h; subst h; rfl
  have hl11 : ∀ p : Fin (infExtProblem.clauses[c1]).length, p.val = 1 →
      infExtProblem.clauses[c1][p] = afLit true (afFuncF (Term.var 0)) := by
    intro ⟨v, _⟩ h; subst h; rfl
  have hl2 : ∀ p : Fin (infExtProblem.clauses[c2]).length, p.val = 0 →
      infExtProblem.clauses[c2][p] = afLit false (Term.var 0) := by
    intro ⟨v, _⟩ h; subst h; rfl
  constructor
  · intro n μ
    rw [isUnsatCore_iff]
    intro val hmod hkap
    rw [satisfiesKappa_iff] at hkap
    have hkap1 : val (.overflow c1) = false := hkap c1 (by simp [c1])
    have hkap2 : val (.overflow c2) = false := hkap c2 (by simp [c2])
    obtain ⟨σ, hσ⟩ := hmod.unifiable
    let M := selectedRealMatrix val
    have hnoC2M : ∀ inst ∈ M, inst.1 ≠ c2 := by
      intro inst hinst hEq
      obtain ⟨hk, _⟩ := mem_selectedRealMatrix_iff.mp hinst
      rw [hEq] at hk
      simp [μ, c2] at hk
    have hposIdx : ∀ inst ∈ M, ∃ pos : Fin (infExtProblem.clauses[inst.1]).length,
        ((infExtProblem.occLiteral ⟨inst, pos⟩).subst σ).pos = true := by
      intro inst hinst
      have hlt : inst.1.val < 3 := inst.1.isLt
      rcases (by omega : inst.1.val = 0 ∨ inst.1.val = 1 ∨ inst.1.val = 2) with h0 | h1 | h2
      · have hEq : inst.1 = c0 := Fin.ext h0
        rcases inst with ⟨ic, ik⟩; dsimp only at hEq; subst hEq
        refine ⟨⟨0, by change 0 < 1; omega⟩, ?_⟩
        rw [FOProblem.occLiteral_subst, hl0 _ rfl, afLit_subst_pos]
      · have hEq : inst.1 = c1 := Fin.ext h1
        rcases inst with ⟨ic, ik⟩; dsimp only at hEq; subst hEq
        refine ⟨⟨1, by change 1 < 2; omega⟩, ?_⟩
        rw [FOProblem.occLiteral_subst, hl11 _ rfl, afLit_subst_pos]
      · exact (hnoC2M inst hinst (Fin.ext h2)).elim
    let path : infExtProblem.MatrixPath M := fun inst hinst ↦ Classical.choose (hposIdx inst hinst)
    have hpathPos : ∀ inst hinst,
        ((infExtProblem.occLiteral ⟨inst, path inst hinst⟩).subst σ).pos = true :=
      fun inst hinst ↦ Classical.choose_spec (hposIdx inst hinst)
    rcases hmod.openPath path with hclosed | ⟨inst, hinst, d', pos', hcan, hover⟩
    · obtain ⟨i₁, hi₁, i₂, hi₂, _, hconn⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp hclosed
      have hdual : ((infExtProblem.occLiteral ⟨i₁, path i₁ hi₁⟩).subst σ).IsDual
          ((infExtProblem.occLiteral ⟨i₂, path i₂ hi₂⟩).subst σ) := by
        rcases (FOProblem.connected_iff _ _ _ _).mp hconn with hm | hm
        · obtain ⟨u, v, hvu, _, _, _, heq⟩ := mem_selectedRealConns_iff.mp hm
          rcases Prod.mk.inj heq with ⟨hu, hv⟩; rw [← hu, ← hv]; exact hσ u v hvu
        · obtain ⟨u, v, hvu, _, _, _, heq⟩ := mem_selectedRealConns_iff.mp hm
          rcases Prod.mk.inj heq with ⟨hu, hv⟩; rw [← hu, ← hv]; exact (hσ u v hvu).symm
      have hp := ((Literal.isDual_iff _ _).mp hdual).2
      rw [hpathPos i₁ hi₁, hpathPos i₂ hi₂] at hp
      simp at hp
    · have hlt : d'.val < 3 := d'.isLt
      rcases (by omega : d'.val = 0 ∨ d'.val = 1 ∨ d'.val = 2) with h0 | h1 | h2
      · have hEq : d' = c0 := Fin.ext h0; subst hEq
        obtain ⟨σ₁, σ₂, hdual⟩ := (canConnectFresh_iff _ _ _ _ _).mp hcan
        have hp' : pos'.val = 0 := by have hlt' : pos'.val < 1 := pos'.isLt; omega
        have hp'Eq : pos' = ⟨0, by decide⟩ := Fin.ext hp'
        subst hp'Eq
        have hpos1 : ((infExtProblem.clauses[inst.1][path inst hinst]).subst σ₁).pos = true := by
          have hp := hpathPos inst hinst
          rw [FOProblem.occLiteral_subst, Literal.subst_pos] at hp
          rw [Literal.subst_pos]; exact hp
        have hp := ((Literal.isDual_iff _ _).mp hdual).2
        rw [hpos1, Literal.subst_pos] at hp
        change true = !true at hp
        cases hp
      · rw [show d' = c1 from Fin.ext h1, hkap1] at hover; cases hover
      · rw [show d' = c2 from Fin.ext h2, hkap2] at hover; cases hover
  · intro μ hμ0 hμ2
    let M : infExtProblem.ClauseMatrix := {(c0, 0), (c2, 0)}
    let σ : infExtProblem.CopyVar → AFLang.Term infExtProblem.CopyVar := fun _ ↦ afConstA
    let u0 : infExtProblem.LitOcc := ⟨(c0, 0), ⟨0, by decide⟩⟩
    let u2 : infExtProblem.LitOcc := ⟨(c2, 0), ⟨0, by decide⟩⟩
    let Con : Finset infExtProblem.Connection := {(u0, u2)}
    have hsp : infExtProblem.IsSpanning σ M Con := by
      rw [FOProblem.isSpanning_iff, FOProblem.isValidConnSet_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [Con, Finset.mem_singleton] at he; subst he
        refine ⟨by simp [M, u0], by simp [M, u2], by decide, dual_of_pos_atom ?_ ?_⟩
        · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, hl0 _ rfl, hl2 _ rfl,
            afLit_subst_pos, afLit_subst_pos]; rfl
        · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst, hl0 _ rfl, hl2 _ rfl,
            afLit_subst_atom, afLit_subst_atom]
          congr 1; funext _
          simp only [afConstA, Term.subst, σ]
          exact const_subst (L := AFLang) () _
      · intro p
        have hm0 : (c0, 0) ∈ M := by simp [M]
        have hm2 : (c2, 0) ∈ M := by simp [M]
        rw [FOProblem.isClosedPath_iff]
        refine ⟨(c0, 0), hm0, (c2, 0), hm2, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        have hlt0 : (p (c0, 0) hm0).val < 1 := (p (c0, 0) hm0).isLt
        have hlt2 : (p (c2, 0) hm2).val < 1 := (p (c2, 0) hm2).isLt
        have hp0 : p (c0, 0) hm0 = ⟨0, by change 0 < 1; omega⟩ := Fin.ext (by dsimp only; omega)
        have hp2 : p (c2, 0) hm2 = ⟨0, by change 0 < 1; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hp0, hp2]; simp [Con, u0, u2]
    have hmin : infExtProblem.IsMinimalSpanning M := by
      rw [FOProblem.isMinimalSpanning_iff]
      refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, Con, hsp⟩, fun M' hsub hsp' ↦ ?_⟩
      obtain ⟨σ', Con', hsp'⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hsp'
      have hcard : M'.card ≤ 1 := by
        have hlt := Finset.card_lt_card hsub
        have hM : M.card = 2 := by simp [M, c0, c2]
        omega
      have hneCl : ∀ c : Fin infExtProblem.clauses.length, 0 < (infExtProblem.clauses[c]).length :=
        fun c ↦ by
          have hi : c.val < 3 := c.isLt
          rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with h | h | h
          · have hEq : c = c0 := Fin.ext h; subst hEq; change 0 < 1; omega
          · have hEq : c = c1 := Fin.ext h; subst hEq; change 0 < 2; omega
          · have hEq : c = c2 := Fin.ext h; subst hEq; change 0 < 1; omega
      let path : infExtProblem.MatrixPath M' := fun inst _ ↦ ⟨0, hneCl inst.1⟩
      have hcl := ((FOProblem.isSpanning_iff _ _ _ _).mp hsp').2 path
      obtain ⟨i₁, hi₁, i₂, hi₂, hne, _⟩ := (FOProblem.isClosedPath_iff _ _ _ _).mp hcl
      have h2 : 2 ≤ M'.card := Finset.one_lt_card.mpr ⟨i₁, hi₁, i₂, hi₂, hne⟩
      omega
    have hstartM : infExtProblem.ContainsStart M :=
      (FOProblem.containsStart_iff _ _).mpr ⟨(c0, 0), by simp [M], rfl⟩
    have hperm : ∀ c : Fin infExtProblem.clauses.length, clauseCount M c ≤ μ c := by
      intro c
      have hlt : c.val < 3 := c.isLt
      rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with h0 | h1 | h2
      · rw [show c = c0 from Fin.ext h0, clauseCount_eq]
        have hEq : (M.filter fun inst ↦ inst.1 = c0) = {(c0, 0)} := by
          ext ⟨a, b⟩
          simp only [M, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha⟩
            · exact ⟨rfl, rfl⟩
            · exact absurd ha (by decide)
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
        rw [hEq, Finset.card_singleton]; exact hμ0
      · rw [show c = c1 from Fin.ext h1, clauseCount_eq]
        have hEq : (M.filter fun inst ↦ inst.1 = c1) = ∅ := by
          ext ⟨a, b⟩
          simp only [M, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha⟩ <;> exact absurd ha (by decide)
        rw [hEq, Finset.card_empty]; exact Nat.zero_le _
      · rw [show c = c2 from Fin.ext h2, clauseCount_eq]
        have hEq : (M.filter fun inst ↦ inst.1 = c2) = {(c2, 0)} := by
          ext ⟨a, b⟩
          simp only [M, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha⟩
            · exact absurd ha (by decide)
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
        rw [hEq, Finset.card_singleton]; exact hμ2
    exact unsatCoreEncoding_model_of_permits hmin hstartM hperm

/-! ### 3. Input-Subsumption Failure Example (`main.tex:533-541`) -/

/-- Signature for the input-subsumption and AVATAR examples: one constant `a` and two unary
predicates `P` (`0`) and `Q` (`1`). -/
@[expose]
def SubLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => PEmpty
  Relations
    | 1 => Fin 2
    | _ => PEmpty

/-- Decidable equality on function symbols of `SubLang`. -/
@[instance_reducible]
def subLangFuncsDecEq : ∀ n, DecidableEq (SubLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | _ + 1 => inferInstanceAs (DecidableEq PEmpty)

/-- Decidable equality on relation symbols of `SubLang`. -/
@[instance_reducible]
def subLangRelsDecEq : ∀ n, DecidableEq (SubLang.Relations n)
  | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 0 => inferInstanceAs (DecidableEq PEmpty)
  | _ + 2 => inferInstanceAs (DecidableEq PEmpty)

/-- Local `DecidableEq` instance for function symbols of `SubLang`. -/
local instance instDecEqSubLangFuncs : ∀ n, DecidableEq (SubLang.Functions n) := subLangFuncsDecEq

/-- Local `DecidableEq` instance for relation symbols of `SubLang`. -/
local instance instDecEqSubLangRels : ∀ n, DecidableEq (SubLang.Relations n) := subLangRelsDecEq

/-- Constant `a` in `SubLang`. -/
@[expose]
def subConstA {β : Type*} : SubLang.Term β := Constants.term ()

/-- Unary predicate literal `P(t)` / `¬P(t)` (`r = 0`) or `Q(t)` / `¬Q(t)` (`r = 1`). -/
@[expose]
def subLit {β : Type*} (pos : Bool) (r : Fin 2) (t : SubLang.Term β) : Literal SubLang β :=
  ⟨pos, ⟨1, r, fun _ ↦ t⟩⟩

/-- Substitution atom equation for `subLit`. -/
theorem subLit_subst_atom {β γ : Type*} (pos : Bool) (r : Fin 2) (t : SubLang.Term β)
    (σ : β → SubLang.Term γ) :
    ((subLit pos r t).subst σ).atom = Atom.mk (L := SubLang) 1 r (fun _ ↦ t.subst σ) := by
  rw [Literal.subst_atom]
  exact Atom.subst_mk (L := SubLang) (n := 1) r (fun _ ↦ t) σ

/-- Substitution polarity equation for `subLit`. -/
theorem subLit_subst_pos {β γ : Type*} (pos : Bool) (r : Fin 2) (t : SubLang.Term β)
    (σ : β → SubLang.Term γ) :
    ((subLit pos r t).subst σ).pos = pos := by
  rw [Literal.subst_pos]
  rfl

/-- Substituting into constant `subConstA` yields `subConstA`. -/
theorem subConstA_subst {β γ : Type*} (σ : β → SubLang.Term γ) :
    (subConstA (β := β)).subst σ = subConstA := by
  simp only [subConstA, Constants.term, Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

/-- A `subLit` applied to constant `subConstA` has no free variables. -/
theorem subLit_subConstA_varFinset {β : Type*} [DecidableEq β] (pos : Bool) (r : Fin 2) :
    (subLit pos r (subConstA (β := β))).varFinset = ∅ := by
  ext x
  simp [Literal.mem_varFinset_iff, Atom.mem_varFinset_iff, subLit, subConstA, Constants.term,
    Term.varFinset]

/-- Realization characterization of a negative `subLit` literal. -/
theorem subLit_realize_false_iff {β : Type*} {M : Type*} [str : SubLang.Structure M]
    (r : Fin 2) (t : SubLang.Term β) (v : β → M) :
    (subLit false r t).Realize v ↔ ¬ str.RelMap (n := 1) r (fun _ ↦ t.realize v) := by
  rw [Literal.realize_iff]
  simp only [subLit, Bool.false_eq_true, ↓reduceIte, Atom.realize_iff]

private theorem subAtom_rel_inj {β : Type*} {r₁ r₂ : Fin 2} {t₁ t₂ : SubLang.Term β}
    (h : Atom.mk (L := SubLang) 1 r₁ (fun _ ↦ t₁) = Atom.mk 1 r₂ (fun _ ↦ t₂)) :
    r₁ = r₂ := by
  injection h with _ hr _

/-- The 4-clause input-subsumption example (`main.tex:533-541`):
* `0` (`C`, sole start): `P(a)`
* `1` (`D`): `Q(a)`
* `2` (`E`): `¬P(x) ∨ Q(x)`
* `3` (`F`): `¬Q(y)` -/
def subProblem : FOProblem SubLang ℕ where
  clauses :=
    [ [subLit true 0 subConstA],
      [subLit true 1 subConstA],
      [subLit false 0 (Term.var 0), subLit true 1 (Term.var 0)],
      [subLit false 1 (Term.var 0)] ]
  isStart i := decide (i.val = 0)

/-- Clause index `C := P(a)` in `subProblem`. -/
def subC : Fin subProblem.clauses.length := ⟨0, by decide⟩
/-- Clause index `D := Q(a)` in `subProblem`. -/
def subD : Fin subProblem.clauses.length := ⟨1, by decide⟩
/-- Clause index `E := ¬P(x) ∨ Q(x)` in `subProblem`. -/
def subE : Fin subProblem.clauses.length := ⟨2, by decide⟩
/-- Clause index `F := ¬Q(y)` in `subProblem`. -/
def subF : Fin subProblem.clauses.length := ⟨3, by decide⟩

private theorem sub_litC (p : Fin (subProblem.clauses[subC]).length) (hp : p.val = 0) :
    subProblem.clauses[subC][p] = subLit true 0 subConstA := by
  have : p = ⟨0, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem sub_litD (p : Fin (subProblem.clauses[subD]).length) (hp : p.val = 0) :
    subProblem.clauses[subD][p] = subLit true 1 subConstA := by
  have : p = ⟨0, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem sub_litE0 (p : Fin (subProblem.clauses[subE]).length) (hp : p.val = 0) :
    subProblem.clauses[subE][p] = subLit false 0 (Term.var 0) := by
  have : p = ⟨0, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem sub_litE1 (p : Fin (subProblem.clauses[subE]).length) (hp : p.val = 1) :
    subProblem.clauses[subE][p] = subLit true 1 (Term.var 0) := by
  have : p = ⟨1, by decide⟩ := Fin.ext hp; subst this; rfl

private theorem sub_litF (p : Fin (subProblem.clauses[subF]).length) (hp : p.val = 0) :
    subProblem.clauses[subF][p] = subLit false 1 (Term.var 0) := by
  have : p = ⟨0, by decide⟩ := Fin.ext hp; subst this; rfl

/-- The 3-clause matrix `{C⁰, E⁰, F⁰}` of the input-subsumption example. -/
def subMatrix : subProblem.ClauseMatrix := {(subC, 0), (subE, 0), (subF, 0)}

/-- **Input-Subsumption Failure Example (`main.tex:533-541`)**:
1. `{C⁰, E⁰, F⁰}` is a minimal spanning matrix for `subProblem`,
2. every minimal spanning matrix containing a copy of `C` must contain a copy of `E`, yet
3. under `σ(v) = a`, `σ(E⁰)` is subsumed by input clause `D = {Q(a)}`. -/
theorem subProblem_subsumption_failure :
    let σ : subProblem.CopyVar → SubLang.Term subProblem.CopyVar := fun _ ↦ subConstA
    subProblem.IsMinimalSpanning subMatrix ∧
    (∀ M : subProblem.ClauseMatrix, subProblem.IsMinimalSpanning M →
      (∃ k, (subC, k) ∈ M) → ∃ k, (subE, k) ∈ M) ∧
    subProblem.substClauseSet σ (subD, 0) ⊆ subProblem.substClauseSet σ (subE, 0) := by
  let σ : subProblem.CopyVar → SubLang.Term subProblem.CopyVar := fun _ ↦ subConstA
  let uC : subProblem.LitOcc := ⟨(subC, 0), ⟨0, by decide⟩⟩
  let uE0 : subProblem.LitOcc := ⟨(subE, 0), ⟨0, by decide⟩⟩
  let uE1 : subProblem.LitOcc := ⟨(subE, 0), ⟨1, by decide⟩⟩
  let uF : subProblem.LitOcc := ⟨(subF, 0), ⟨0, by decide⟩⟩
  let Con : Finset subProblem.Connection := {(uC, uE0), (uE1, uF)}
  have hsp : subProblem.IsSpanning σ subMatrix Con := by
    rw [FOProblem.isSpanning_iff, FOProblem.isValidConnSet_iff]
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [Con, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · refine ⟨by simp [subMatrix, uC], by simp [subMatrix, uE0], by decide,
          dual_of_pos_atom ?_ ?_⟩
        · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
            sub_litC _ rfl, sub_litE0 _ rfl, subLit_subst_pos, subLit_subst_pos]; rfl
        · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
            sub_litC _ rfl, sub_litE0 _ rfl, subLit_subst_atom, subLit_subst_atom]
          congr 1; funext _; simp only [subConstA, Term.subst, σ]
          exact const_subst (L := SubLang) () _
      · refine ⟨by simp [subMatrix, uE1], by simp [subMatrix, uF], by decide,
          dual_of_pos_atom ?_ ?_⟩
        · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
            sub_litE1 _ rfl, sub_litF _ rfl, subLit_subst_pos, subLit_subst_pos]; rfl
        · rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
            sub_litE1 _ rfl, sub_litF _ rfl, subLit_subst_atom, subLit_subst_atom]
    · intro p
      have hC : (subC, 0) ∈ subMatrix := by simp [subMatrix]
      have hE : (subE, 0) ∈ subMatrix := by simp [subMatrix]
      have hF : (subF, 0) ∈ subMatrix := by simp [subMatrix]
      have hltC : (p (subC, 0) hC).val < 1 := (p (subC, 0) hC).isLt
      have hltF : (p (subF, 0) hF).val < 1 := (p (subF, 0) hF).isLt
      have hltE : (p (subE, 0) hE).val < 2 := (p (subE, 0) hE).isLt
      have hpC : p (subC, 0) hC = ⟨0, by change 0 < 1; omega⟩ := Fin.ext (by dsimp only; omega)
      have hpF : p (subF, 0) hF = ⟨0, by change 0 < 1; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [FOProblem.isClosedPath_iff]
      rcases (by omega : (p (subE, 0) hE).val = 0 ∨ (p (subE, 0) hE).val = 1) with h0 | h1
      · refine ⟨(subC, 0), hC, (subE, 0), hE, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        have hpE0 : p (subE, 0) hE = ⟨0, by change 0 < 2; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hpC, hpE0]; simp [Con, uC, uE0]
      · refine ⟨(subE, 0), hE, (subF, 0), hF, by decide,
          (FOProblem.connected_iff _ _ _ _).mpr (Or.inl ?_)⟩
        have hpE1 : p (subE, 0) hE = ⟨1, by change 1 < 2; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hpE1, hpF]; simp [Con, uE1, uF]
  have hmin : subProblem.IsMinimalSpanning subMatrix := by
    rw [FOProblem.isMinimalSpanning_iff]
    refine ⟨(FOProblem.hasSpanningConnections_iff _ _).mpr ⟨σ, Con, hsp⟩, fun M' hsub hsp' ↦ ?_⟩
    obtain ⟨σ', Con', hsp'⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp hsp'
    rw [FOProblem.isSpanning_iff] at hsp'
    have hM'sub : M' ⊆ subMatrix := hsub.subset
    have hmissing : (subC, 0) ∉ M' ∨ (subE, 0) ∉ M' ∨ (subF, 0) ∉ M' := by
      by_contra hall
      push Not at hall
      apply hsub.ne
      apply Finset.Subset.antisymm hM'sub
      intro x hx
      simp only [subMatrix, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    have hnonempty : ∀ i : Fin subProblem.clauses.length, 0 < (subProblem.clauses[i]).length := by
      intro i
      have hi : i.val < 4 := i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h
      · have hEq : i = subC := Fin.ext h; subst hEq; change 0 < 1; omega
      · have hEq : i = subD := Fin.ext h; subst hEq; change 0 < 1; omega
      · have hEq : i = subE := Fin.ext h; subst hEq; change 0 < 2; omega
      · have hEq : i = subF := Fin.ext h; subst hEq; change 0 < 1; omega
    rcases hmissing with hnoC | hnoE | hnoF
    · let path : subProblem.MatrixPath M' := fun inst _ ↦ ⟨0, hnonempty inst.1⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, _, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp (hsp'.2 path)
      have hdual := (hsp'.1.connected_dual hconn).2.2.2
      have hneg : ∀ c (hc : c ∈ M'),
          ((subProblem.occLiteral ⟨c, path c hc⟩).subst σ').pos = false := by
        intro c hc
        have hm := hM'sub hc
        simp only [subMatrix, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact (hnoC hc).elim
        · rw [FOProblem.occLiteral_subst, sub_litE0 _ rfl, subLit_subst_pos]
        · rw [FOProblem.occLiteral_subst, sub_litF _ rfl, subLit_subst_pos]
      have hp := ((Literal.isDual_iff _ _).mp hdual).2
      rw [hneg c₁ hc₁, hneg c₂ hc₂] at hp; simp at hp
    · let path : subProblem.MatrixPath M' := fun inst _ ↦ ⟨0, hnonempty inst.1⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp (hsp'.2 path)
      have hdual := (hsp'.1.connected_dual hconn).2.2.2
      have hm1 := hM'sub hc₁
      have hm2 := hM'sub hc₂
      simp only [subMatrix, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact (hnoE hc₂).elim
      · have ha := ((Literal.isDual_iff _ _).mp hdual).1
        rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
          sub_litC _ rfl, sub_litF _ rfl, subLit_subst_atom, subLit_subst_atom] at ha
        exact absurd (subAtom_rel_inj ha) (by decide)
      · exact (hnoE hc₁).elim
      · exact (hnoE hc₁).elim
      · exact (hnoE hc₁).elim
      · have ha := ((Literal.isDual_iff _ _).mp hdual).1
        rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
          sub_litF _ rfl, sub_litC _ rfl, subLit_subst_atom, subLit_subst_atom] at ha
        exact absurd (subAtom_rel_inj ha) (by decide)
      · exact (hnoE hc₂).elim
      · exact (hne rfl).elim
    · let path : subProblem.MatrixPath M' := fun inst _ ↦
        if h : inst = (subE, 0) then ⟨1, by rw [h]; change 1 < 2; omega⟩ else ⟨0, hnonempty inst.1⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, _, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp (hsp'.2 path)
      have hdual := (hsp'.1.connected_dual hconn).2.2.2
      have hpos : ∀ c (hc : c ∈ M'),
          ((subProblem.occLiteral ⟨c, path c hc⟩).subst σ').pos = true := by
        intro c hc
        have hm := hM'sub hc
        simp only [subMatrix, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [FOProblem.occLiteral_subst]
          have hneCE : (subC, 0) ≠ (subE, 0) := by decide
          have hpEq : (path (subC, 0) hc).val = 0 := by simp [path, hneCE]
          rw [sub_litC _ hpEq, subLit_subst_pos]
        · rw [FOProblem.occLiteral_subst]
          have hpEq : (path (subE, 0) hc).val = 1 := by simp [path]
          rw [sub_litE1 _ hpEq, subLit_subst_pos]
        · exact (hnoF hc).elim
      have hp := ((Literal.isDual_iff _ _).mp hdual).2
      rw [hpos c₁ hc₁, hpos c₂ hc₂] at hp; simp at hp
  refine ⟨hmin, ?_, ?_⟩
  · intro M hminM ⟨k₀, hk₀⟩
    obtain ⟨σ', Con', hsp'⟩ := (FOProblem.hasSpanningConnections_iff _ _).mp
      ((FOProblem.isMinimalSpanning_iff _ _).mp hminM).1
    have hfc := fullyConnected_of_minimalSpanning hminM hsp'
    have hlenC : 0 < (subProblem.clauses[(subC, k₀).1]).length := by change 0 < 1; omega
    obtain ⟨inst', hinst', _, pos', hconn⟩ :=
      (FOProblem.isFullyConnected_iff _ _ _).mp hfc (subC, k₀) hk₀ ⟨0, hlenC⟩
    have hdual := (((FOProblem.isSpanning_iff _ _ _ _).mp hsp').1.connected_dual hconn).2.2.2
    have hi : inst'.1.val < 4 := inst'.1.isLt
    rcases (by omega : inst'.1.val = 0 ∨ inst'.1.val = 1 ∨ inst'.1.val = 2 ∨ inst'.1.val = 3)
      with hc | hc | hc | hc
    · exfalso
      rcases inst' with ⟨ic, ik⟩
      have hEq : ic = subC := Fin.ext hc; subst hEq
      have hp0 : pos'.val = 0 := by have hlt' : pos'.val < 1 := pos'.isLt; omega
      have hp := ((Literal.isDual_iff _ _).mp hdual).2
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
        sub_litC _ rfl, sub_litC _ hp0, subLit_subst_pos, subLit_subst_pos] at hp
      simp at hp
    · exfalso
      rcases inst' with ⟨ic, ik⟩
      have hEq : ic = subD := Fin.ext hc; subst hEq
      have hp0 : pos'.val = 0 := by have hlt' : pos'.val < 1 := pos'.isLt; omega
      have hp := ((Literal.isDual_iff _ _).mp hdual).2
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
        sub_litC _ rfl, sub_litD _ hp0, subLit_subst_pos, subLit_subst_pos] at hp
      simp at hp
    · exact ⟨inst'.2, by rwa [← show inst'.1 = subE from Fin.ext hc]⟩
    · exfalso
      rcases inst' with ⟨ic, ik⟩
      have hEq : ic = subF := Fin.ext hc; subst hEq
      have hp0 : pos'.val = 0 := by have hlt' : pos'.val < 1 := pos'.isLt; omega
      have ha := ((Literal.isDual_iff _ _).mp hdual).1
      rw [FOProblem.occLiteral_subst, FOProblem.occLiteral_subst,
        sub_litC _ rfl, sub_litF _ hp0, subLit_subst_atom, subLit_subst_atom] at ha
      exact absurd (subAtom_rel_inj ha) (by decide)
  · intro lit hlit
    rw [FOProblem.mem_substClauseSet_iff] at hlit ⊢
    obtain ⟨pos, rfl⟩ := hlit
    have hp0 : pos.val = 0 := by have hlt' : pos.val < 1 := pos.isLt; omega
    refine ⟨⟨1, by decide⟩, ?_⟩
    rw [FOProblem.instLiteral_subst, FOProblem.instLiteral_subst, sub_litE1 _ rfl, sub_litD _ hp0]
    cases h1 : (subLit true 1 (Term.var 0)).subst (fun x ↦ σ ((subE, 0), x)) with
    | mk p1 a1 =>
      have hp1 : p1 = true := by
        have := congrArg Literal.pos h1; rw [subLit_subst_pos] at this; exact this.symm
      have ha1 : a1 = Atom.mk (L := SubLang) 1 (1 : Fin 2) (fun _ ↦ subConstA) := by
        have := congrArg Literal.atom h1; rw [subLit_subst_atom] at this
        simpa [σ, Term.subst] using this.symm
      subst hp1; subst ha1
      cases h2 : (subLit true 1 subConstA).subst (fun x ↦ σ ((subD, 0), x)) with
      | mk p2 a2 =>
        have hp2 : p2 = true := by
          have := congrArg Literal.pos h2; rw [subLit_subst_pos] at this; exact this.symm
        have ha2 : a2 = Atom.mk (L := SubLang) 1 (1 : Fin 2) (fun _ ↦ subConstA) := by
          have := congrArg Literal.atom h2; rw [subLit_subst_atom] at this
          dsimp only at this
          rw [← this]
          congr 1; funext _; exact const_subst (L := SubLang) () _
        subst hp2; subst ha2; rfl

end Papers.arxiv_2402_10610
