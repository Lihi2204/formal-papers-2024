module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00542.XorClauses
import Mathlib.Data.List.Perm.Basic

/-!
# DRAT and Extended Resolution Switching Lemmas

This module formalizes the local XOR-switching gadgets of Section *Sorting and Upper Bounds*
(`arXiv:2402.00542`, lines 904–1004, Figure `\label{fig:switch}`):

* **DRAT permutation invariance & helpers**: `DRATStep.of_perm`, `DRATDerives.of_perm`,
  `DRATMinusDerives.of_perm`, `isAT_mono_clause`, `isRAT_of_pivot_pairs`.
* **Lemma `\label{switching}` (lines 904–993, Figure `\label{fig:switch}`)**:
  `switching_perm4_dratMinus` (32-step DRAT⁻ derivation transforming
  `xor3 x y (p, true) ++ xor3 (p, true) z q ++ F` into
  `xor3 a b (p', true) ++ xor3 (p', true) c d ++ F` for any permutation `[d, a, b, c]` of
  `[q, x, y, z]`) and the exact paper specialization `lemma_switching`.
* **Lemma `\label{switchingER}` (lines 997–1003)**:
  `HasXor3`, `switching_perm4_er` (`≤ 48` Extended Resolution lines using 4 fresh extension
  variables), and the paper specialization `lemma_switchingER`.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL

section DRATHelpers

variable {V : Type*}

private theorem negate_negate' (l : Literal V) :
    Std.Sat.Literal.negate (Std.Sat.Literal.negate l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

private theorem lit_ne_negate' (l : Literal V) : l ≠ Std.Sat.Literal.negate l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate]

variable [DecidableEq V]

/-- `IsAT` is monotone under clause literal inclusion: if `d ⊆ c` and `IsAT φ d`, then
`IsAT φ c`. -/
theorem isAT_mono_clause {φ : CNF V} {d c : Clause V} (h : IsAT φ d)
    (hsub : ∀ l ∈ d, l ∈ c) : IsAT φ c := by
  rw [isAT_iff] at h ⊢
  refine UnitPropRefutes.mono h fun e he => ?_
  rcases List.mem_append.1 he with he | he
  · exact List.mem_append_left _ he
  · obtain ⟨l, hl, rfl⟩ := mem_negateClause.1 he
    exact List.mem_append_right _ (mem_negateClause.2 ⟨l, hsub l hl, rfl⟩)

/-- If `c₁, c₂ ∈ φ` and every literal of `c₁.resolvent c₂ v` belongs to `c`, then `IsAT φ c`. -/
theorem isAT_of_subclause_resolvent {φ : CNF V} {c₁ c₂ c : Clause V} {v : V}
    (h₁ : c₁ ∈ φ) (h₂ : c₂ ∈ φ) (hsub : ∀ l ∈ c₁.resolvent c₂ v, l ∈ c) : IsAT φ c :=
  isAT_mono_clause (isAT_resolvent h₁ h₂) hsub

/-- Convenient RAT criterion: `c` is RAT w.r.t. `φ` on pivot `l ∈ c` if for every clause `e ∈ φ`
containing `l.negate`, letting `D = e.filter (· ≠ l.negate)`, either `D` and `c` contain a
complementary literal pair, or some clause `d ∈ φ` is contained in `D ++ c`. -/
theorem isRAT_of_pivot_pairs {φ : CNF V} {c : Clause V} {l : Literal V} (hl : l ∈ c)
    (hcheck : ∀ e ∈ φ, Std.Sat.Literal.negate l ∈ e →
      (∃ m ∈ e.filter (· ≠ Std.Sat.Literal.negate l), Std.Sat.Literal.negate m ∈ c) ∨
      (∃ d ∈ φ, ∀ m ∈ d, m ∈ e.filter (· ≠ Std.Sat.Literal.negate l) ∨ m ∈ c)) :
    IsRAT φ c := by
  rw [isRAT_iff]
  refine ⟨l, hl, fun e he hneg => ?_⟩
  set D := e.filter (· ≠ Std.Sat.Literal.negate l)
  rcases hcheck e he hneg with ⟨m, hmD, hmc⟩ | ⟨d, hdφ, hdsub⟩
  · have h1 : [Std.Sat.Literal.negate m] ∈ φ ++ negateClause D ++ negateClause c :=
      List.mem_append_left _ (List.mem_append_right _ (mem_negateClause.2 ⟨m, hmD, rfl⟩))
    have h2 : [m] ∈ φ ++ negateClause D ++ negateClause c := by
      have hm' : [Std.Sat.Literal.negate (Std.Sat.Literal.negate m)] ∈ negateClause c :=
        mem_negateClause.2 ⟨Std.Sat.Literal.negate m, hmc, rfl⟩
      rw [negate_negate'] at hm'
      exact List.mem_append_right _ hm'
    refine UnitPropRefutes.singleton h2 (.nil ?_)
    refine CNF.mem_restrict.2 ⟨[Std.Sat.Literal.negate m], h1, ?_, ?_⟩
    · simpa using lit_ne_negate' m
    · rcases m with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]
  · have hat : UnitPropRefutes (φ ++ negateClause (D ++ c)) :=
      isAT_iff.1 (isAT_of_subclause hdφ fun m hm => List.mem_append.2 (hdsub m hm))
    refine UnitPropRefutes.mono hat fun cl hcl => ?_
    rcases List.mem_append.1 hcl with hcl | hcl
    · exact List.mem_append_left _ (List.mem_append_left _ hcl)
    · obtain ⟨m, hm, rfl⟩ := mem_negateClause.1 hcl
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ (List.mem_append_right _ (mem_negateClause.2 ⟨m, hm, rfl⟩))
      · exact List.mem_append_right _ (mem_negateClause.2 ⟨m, hm, rfl⟩)

/-- `IsRAT` is monotone under list permutations of the formula. -/
theorem IsRAT.of_perm {φ ψ : CNF V} {c : Clause V} (h : IsRAT φ c) (hp : List.Perm φ ψ) :
    IsRAT ψ c := by
  rw [isRAT_iff] at h ⊢
  obtain ⟨l, hl, hrat⟩ := h
  refine ⟨l, hl, fun e he hneg =>
    UnitPropRefutes.mono (hrat e (hp.mem_iff.2 he) hneg) fun d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · exact List.mem_append_left _ (List.mem_append_left _ (hp.mem_iff.1 hd))
    · exact List.mem_append_left _ (List.mem_append_right _ hd)
  · exact List.mem_append_right _ hd

/-- Single DRAT step respects list permutations. -/
theorem DRATStep.of_perm {φ₁ φ₂ φ₁' : CNF V} (h : DRATStep φ₁ φ₂) (hp : List.Perm φ₁ φ₁') :
    ∃ φ₂', List.Perm φ₂ φ₂' ∧ DRATStep φ₁' φ₂' := by
  cases h with
  | @ata φ c hat =>
    exact ⟨c :: φ₁', hp.cons c, .ata (hat.mono hp.subset)⟩
  | @rata φ c hrat =>
    exact ⟨c :: φ₁', hp.cons c, .rata (hrat.of_perm hp)⟩
  | @ate A B c hat =>
    have hc : c ∈ φ₁' := hp.mem_iff.1 (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨A', B', rfl⟩ := List.append_of_mem hc
    have hperm_rem : List.Perm (A ++ B) (A' ++ B') := by
      have h1 : List.Perm (c :: (A ++ B)) (c :: (A' ++ B')) :=
        (List.perm_middle.symm.trans hp).trans List.perm_middle
      exact h1.cons_inv
    exact ⟨A' ++ B', hperm_rem, .ate (hat.mono hperm_rem.subset)⟩
  | @rate A B c hrat =>
    have hc : c ∈ φ₁' := hp.mem_iff.1 (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨A', B', rfl⟩ := List.append_of_mem hc
    have hperm_rem : List.Perm (A ++ B) (A' ++ B') := by
      have h1 : List.Perm (c :: (A ++ B)) (c :: (A' ++ B')) :=
        (List.perm_middle.symm.trans hp).trans List.perm_middle
      exact h1.cons_inv
    exact ⟨A' ++ B', hperm_rem, .rate (hrat.of_perm hperm_rem)⟩

/-- Multi-step DRAT derivation respects list permutations. -/
theorem DRATDerives.of_perm {φ₁ φ₂ φ₁' : CNF V} {k : ℕ} (h : DRATDerives φ₁ φ₂ k)
    (hp : List.Perm φ₁ φ₁') : ∃ φ₂', List.Perm φ₂ φ₂' ∧ DRATDerives φ₁' φ₂' k := by
  induction h generalizing φ₁' with
  | refl => exact ⟨φ₁', hp, .refl _⟩
  | step hs _ ih =>
    obtain ⟨ψ', hp', hs'⟩ := hs.of_perm hp
    obtain ⟨φ₂', hp₂, hrest⟩ := ih hp'
    exact ⟨φ₂', hp₂, .step hs' hrest⟩

/-- Multi-step DRAT⁻ derivation respects list permutations. -/
theorem DRATMinusDerives.of_perm {allowed : Finset V} {φ₁ φ₂ φ₁' : CNF V} {k : ℕ}
    (h : DRATMinusDerives allowed φ₁ φ₂ k) (hp : List.Perm φ₁ φ₁') :
    ∃ φ₂', List.Perm φ₂ φ₂' ∧ DRATMinusDerives allowed φ₁' φ₂' k := by
  induction h generalizing φ₁' with
  | refl => exact ⟨φ₁', hp, .refl _⟩
  | step hs hvars _ ih =>
    obtain ⟨ψ', hp', hs'⟩ := hs.of_perm hp
    obtain ⟨φ₂', hp₂, hrest⟩ := ih hp'
    refine ⟨φ₂', hp₂, .step hs' (fun d hd => hvars d (hp'.mem_iff.2 hd)) hrest⟩

/-- Adding a list of clauses `cs` each AT w.r.t. `φ` takes `cs.length` DRAT⁻ steps. -/
theorem dratMinus_add_list_at {allowed : Finset V} {φ cs : CNF V}
    (hφ : ∀ d ∈ φ, ∀ l ∈ d, l.1 ∈ allowed)
    (hcs : ∀ c ∈ cs, ∀ l ∈ c, l.1 ∈ allowed)
    (hat : ∀ c ∈ cs, IsAT φ c) :
    DRATMinusDerives allowed φ (cs ++ φ) cs.length := by
  induction cs with
  | nil => exact .refl φ
  | cons c cs ih =>
    have h1 := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
      (fun d hd => hat d (List.mem_cons_of_mem _ hd))
    have hstep : DRATMinusDerives allowed (cs ++ φ) (c :: (cs ++ φ)) 1 :=
      dratMinus_ata
        (fun d hd => (List.mem_append.1 hd).elim
          (fun hd' => hcs d (List.mem_cons_of_mem _ hd')) (hφ d))
        (hcs c List.mem_cons_self)
        ((hat c List.mem_cons_self).mono fun d hd => List.mem_append_right _ hd)
    simpa only [List.cons_append, List.length_cons] using h1.trans hstep

/-- Deleting a prefix list of clauses `cs` each AT w.r.t. `φ` takes `cs.length` DRAT⁻ steps. -/
theorem dratMinus_del_list_at {allowed : Finset V} {φ cs : CNF V}
    (hφ : ∀ d ∈ φ, ∀ l ∈ d, l.1 ∈ allowed)
    (hcs : ∀ c ∈ cs, ∀ l ∈ c, l.1 ∈ allowed)
    (hat : ∀ c ∈ cs, IsAT φ c) :
    DRATMinusDerives allowed (cs ++ φ) φ cs.length := by
  induction cs with
  | nil => exact .refl φ
  | cons c cs ih =>
    have h1 : DRATStep ([] ++ c :: (cs ++ φ)) ([] ++ (cs ++ φ)) :=
      .ate ((hat c List.mem_cons_self).mono fun d hd => List.mem_append_right cs hd)
    have hvars : ∀ d ∈ cs ++ φ, ∀ l ∈ d, l.1 ∈ allowed := fun d hd =>
      (List.mem_append.1 hd).elim (fun hd' => hcs d (List.mem_cons_of_mem _ hd')) (hφ d)
    have hrest := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
      (fun d hd => hat d (List.mem_cons_of_mem _ hd))
    simpa only [List.nil_append, List.cons_append, List.length_cons] using
      DRATMinusDerives.step h1 hvars hrest

end DRATHelpers

/-! ### Boolean-Sign Parameterization of `xor3` and `xor4` -/

section XorSignParam

variable {V : Type*}

/-- Flip literal `l` when `b = false`, keep `l` when `b = true`. -/
def flipLit (l : Literal V) (b : Bool) : Literal V :=
  if b then l else Std.Sat.Literal.negate l

@[simp] theorem flipLit_true (l : Literal V) : flipLit l true = l := by rfl
@[simp] theorem flipLit_false (l : Literal V) : flipLit l false = Std.Sat.Literal.negate l := by rfl

@[simp] theorem flipLit_fst (l : Literal V) (b : Bool) : (flipLit l b).1 = l.1 := by
  cases b <;> rcases l with ⟨v, s⟩ <;> cases s <;> rfl

@[simp] theorem flipLit_negate (l : Literal V) (b : Bool) :
    Std.Sat.Literal.negate (flipLit l b) = flipLit l (!b) := by
  cases b <;> rcases l with ⟨v, s⟩ <;> cases s <;> rfl

theorem flipLit_var_true (p : V) (b : Bool) : flipLit (p, true) b = (p, b) := by
  cases b <;> rfl

/-- Membership characterization of `xor3 a b c` via `flipLit`: clauses with
`ba ^^ bb ^^ bc = false`. -/
theorem mem_xor3_iff (a b c : Literal V) (cl : Clause V) :
    cl ∈ xor3 a b c ↔
      ∃ ba bb bc : Bool, (ba ^^ bb ^^ bc) = false ∧
        cl = [flipLit a ba, flipLit b bb, flipLit c bc] := by
  constructor
  · intro h
    simp only [xor3_eq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨false, false, false, rfl, rfl⟩
    · exact ⟨false, true, true, rfl, rfl⟩
    · exact ⟨true, false, true, rfl, rfl⟩
    · exact ⟨true, true, false, rfl, rfl⟩
  · rintro ⟨ba, bb, bc, hpar, rfl⟩
    cases ba <;> cases bb <;> cases bc <;> simp_all [xor3_eq]

/-- Membership characterization of `xor4 q x y z` via `flipLit`: clauses with
`bq ^^ bx ^^ by' ^^ bz = true`. -/
theorem mem_xor4_iff (q x y z : Literal V) (cl : Clause V) :
    cl ∈ xor4 q x y z ↔
      ∃ bq bx by' bz : Bool, (bq ^^ bx ^^ by' ^^ bz) = true ∧
        cl = [flipLit q bq, flipLit x bx, flipLit y by', flipLit z bz] := by
  constructor
  · intro h
    simp only [xor4_eq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨false, true, true, true, rfl, rfl⟩
    · exact ⟨false, false, false, true, rfl, rfl⟩
    · exact ⟨false, true, false, false, rfl, rfl⟩
    · exact ⟨false, false, true, false, rfl, rfl⟩
    · exact ⟨true, false, true, true, rfl, rfl⟩
    · exact ⟨true, true, false, true, rfl, rfl⟩
    · exact ⟨true, true, true, false, rfl, rfl⟩
    · exact ⟨true, false, false, false, rfl, rfl⟩
  · rintro ⟨bq, bx, by', bz, hpar, rfl⟩
    cases bq <;> cases bx <;> cases by' <;> cases bz <;> simp_all [xor4_eq]

/-- Permuting the 4 literals of `xor4` yields `ClauseEquiv` clauses. -/
theorem xor4_clauseEquiv_of_perm {q x y z d a b c : Literal V}
    (hperm : List.Perm [q, x, y, z] [d, a, b, c]) :
    ∀ cl ∈ xor4 d a b c, ∃ cl' ∈ xor4 q x y z, ClauseEquiv cl cl' := by
  -- Prove for the three generating transpositions of 4-element lists, then induct on `hperm` via
  -- a symmetric predicate on 4-element lists.
  let xor4List : List (Literal V) → CNF V
    | [l₁, l₂, l₃, l₄] => xor4 l₁ l₂ l₃ l₄
    | _ => []
  have hmem_zip : ∀ (l₁ l₂ l₃ l₄ : Literal V) (cl : Clause V),
      cl ∈ xor4List [l₁, l₂, l₃, l₄] ↔
        ∃ bs : List Bool, bs.length = 4 ∧ bs.foldl xor false = true ∧
          cl = List.zipWith flipLit [l₁, l₂, l₃, l₄] bs := by
    intro l₁ l₂ l₃ l₄ cl
    simp only [xor4List, mem_xor4_iff]
    constructor
    · rintro ⟨b1, b2, b3, b4, hpar, rfl⟩
      refine ⟨[b1, b2, b3, b4], rfl, ?_, rfl⟩
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all
    · rintro ⟨bs, hlen, hfold, rfl⟩
      match bs, hlen, hfold with
      | [b1, b2, b3, b4], _, hfold =>
        refine ⟨b1, b2, b3, b4, ?_, rfl⟩
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all
  -- General permutation lemma on arbitrary-length lists with odd parity of `false`s.
  have hgen : ∀ {L₁ L₂ : List (Literal V)}, List.Perm L₁ L₂ →
      ∀ bs : List Bool, bs.length = L₂.length →
        ∃ bs' : List Bool, bs'.length = L₁.length ∧ bs'.foldl xor false = bs.foldl xor false ∧
          List.Perm (List.zipWith flipLit L₂ bs) (List.zipWith flipLit L₁ bs') := by
    intro L₁ L₂ hp
    induction hp with
    | nil =>
      intro bs hbs
      cases bs with
      | nil => exact ⟨[], rfl, rfl, .nil⟩
      | cons _ _ => simp at hbs
    | @cons x l₁ l₂ hp ih =>
      intro bs hbs
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hbs
        obtain ⟨bs', hlen', hfold', hzp⟩ := ih bs hbs
        refine ⟨b :: bs', by simp [hlen'], ?_, by simpa using hzp.cons (flipLit x b)⟩
        have hfold_cons : ∀ (init : Bool) (ks : List Bool),
            ks.foldl xor init = (init ^^ ks.foldl xor false) := by
          intro init ks
          induction ks generalizing init with
          | nil => simp
          | cons k ks ihk =>
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ihk (init ^^ k), ihk k]
            cases init <;> cases k <;> cases ks.foldl xor false <;> decide
        simp only [List.foldl_cons, Bool.false_xor]
        rw [hfold_cons b bs', hfold_cons b bs, hfold']
    | @swap x y l =>
      intro bs hbs
      match bs, hbs with
      | b1 :: b2 :: bs, hbs =>
        simp only [List.length_cons] at hbs ⊢
        refine ⟨b2 :: b1 :: bs, by omega, ?_, ?_⟩
        · simp only [List.foldl_cons, Bool.false_xor]
          have : (b2 ^^ b1) = (b1 ^^ b2) := Bool.xor_comm b2 b1
          rw [this]
        · simpa using List.Perm.swap (flipLit y b2) (flipLit x b1) (List.zipWith flipLit l bs)
    | trans _ _ ih1 ih2 =>
      intro bs hbs
      obtain ⟨bs₁, hlen₁, hfold₁, hp₁⟩ := ih2 bs hbs
      obtain ⟨bs₂, hlen₂, hfold₂, hp₂⟩ := ih1 bs₁ hlen₁
      exact ⟨bs₂, hlen₂, hfold₂.trans hfold₁, hp₁.trans hp₂⟩
  intro cl hcl
  obtain ⟨bs, hlen, hfold, rfl⟩ := (hmem_zip d a b c cl).1 hcl
  obtain ⟨bs', hlen', hfold', hzp⟩ := hgen hperm bs hlen
  refine ⟨List.zipWith flipLit [q, x, y, z] bs',
    (hmem_zip q x y z _).2 ⟨bs', hlen', hfold'.trans hfold, rfl⟩,
    clauseEquiv_iff.2 fun l => hzp.mem_iff⟩

end XorSignParam

/-! ### Lemma `\label{switching}`: 32-Step DRAT⁻ Switching Gadget -/

section DRATSwitching

variable {V : Type*} [DecidableEq V]

/-- Every clause of `xor4 q x y z` is an Asymmetric Tautology w.r.t.
`xor3 x y (p, true) ++ xor3 (p, true) z q ++ F`. -/
theorem isAT_xor4_of_xor3 {x y z q : Literal V} {p : V} {F : CNF V}
    {cl : Clause V} (hcl : cl ∈ xor4 q x y z) :
    IsAT (xor3 x y (p, true) ++ xor3 (p, true) z q ++ F) cl := by
  obtain ⟨bq, bx, by', bz, hpar, rfl⟩ := (mem_xor4_iff q x y z cl).1 hcl
  let bp : Bool := bx ^^ by'
  have h1 : [flipLit x bx, flipLit y by', flipLit (p, true) bp] ∈
      xor3 x y (p, true) ++ xor3 (p, true) z q ++ F :=
    List.mem_append_left _ (List.mem_append_left _ ((mem_xor3_iff x y (p, true) _).2
      ⟨bx, by', bp, by cases bx <;> cases by' <;> decide, rfl⟩))
  have h2 : [flipLit (p, true) (!bp), flipLit z bz, flipLit q bq] ∈
      xor3 x y (p, true) ++ xor3 (p, true) z q ++ F :=
    List.mem_append_left _ (List.mem_append_right _ ((mem_xor3_iff (p, true) z q _).2
      ⟨!bp, bz, bq, by
        dsimp only [bp]
        cases bq <;> cases bx <;> cases by' <;> cases bz <;> simp_all, rfl⟩))
  cases hbp : bp
  · refine isAT_of_subclause_resolvent (v := p) (hbp ▸ h2) (hbp ▸ h1) fun l hl => ?_
    rcases Clause.mem_resolvent.1 hl with ⟨hl2, hne⟩ | ⟨hl1, hne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
      rcases hl2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp
      · simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1
      rcases hl1 with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl hne
  · refine isAT_of_subclause_resolvent (v := p) (hbp ▸ h1) (hbp ▸ h2) fun l hl => ?_
    rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1
      rcases hl1 with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
      rcases hl2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp
      · simp

/-- Helper for RAT checks on a `xor3` clause containing `(p, bp)`: any other `xor3` clause on the
same pair of literals with opposite `p`-polarity contains a complementary literal. -/
private theorem exists_compl_of_xor3_opp {u v : Literal V} {p : V}
    (hpu : p ≠ u.1) (hpv : p ≠ v.1) {bu bv bp bu' bv' bp' : Bool}
    (h1 : (bu ^^ bv ^^ bp) = false) (h2 : (bu' ^^ bv' ^^ bp') = false)
    (hopp : bp' = !bp) :
    ∃ m ∈ ([flipLit u bu', flipLit v bv', flipLit (p, true) bp'] : Clause V).filter
        (· ≠ Std.Sat.Literal.negate (flipLit (p, true) bp)),
      Std.Sat.Literal.negate m ∈
        ([flipLit u bu, flipLit v bv, flipLit (p, true) bp] : Clause V) := by
  have hne : bu' ≠ bu ∨ bv' ≠ bv := by
    revert h1 h2 hopp
    cases bu <;> cases bv <;> cases bp <;> cases bu' <;> cases bv' <;> cases bp' <;> decide
  rcases hne with hu | hv
  · have hbu' : bu' = !bu := by revert hu; cases bu <;> cases bu' <;> decide
    refine ⟨flipLit u bu', List.mem_filter.2 ⟨by simp, decide_eq_true fun heq => ?_⟩, ?_⟩
    · have := congrArg Prod.fst heq
      simp only [flipLit_fst, flipLit_negate] at this
      exact hpu this.symm
    · rw [hbu', flipLit_negate, Bool.not_not]
      simp
  · have hbv' : bv' = !bv := by revert hv; cases bv <;> cases bv' <;> decide
    refine ⟨flipLit v bv', List.mem_filter.2 ⟨by simp, decide_eq_true fun heq => ?_⟩, ?_⟩
    · have := congrArg Prod.fst heq
      simp only [flipLit_fst, flipLit_negate] at this
      exact hpv this.symm
    · rw [hbv', flipLit_negate, Bool.not_not]
      simp

/-- **Stage 1 + Stage 2 (8 ATA + 8 RATE = 16 DRAT⁻ steps)**: eliminates `xor3 x y (p, true)` and
`xor3 (p, true) z q` in favor of `xor4 q x y z`, leaving `F` untouched. -/
private theorem switching_stage12 {allowed : Finset V} {x y z q : Literal V} {p : V} {F : CNF V}
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hpF : ∀ d ∈ F, ∀ l ∈ d, l.1 ≠ p)
    (hallow_lits : x.1 ∈ allowed ∧ y.1 ∈ allowed ∧ z.1 ∈ allowed ∧ q.1 ∈ allowed ∧ p ∈ allowed)
    (hallow_F : ∀ d ∈ F, ∀ l ∈ d, l.1 ∈ allowed) :
    DRATMinusDerives allowed
      (xor3 x y (p, true) ++ xor3 (p, true) z q ++ F)
      (xor4 q x y z ++ F) 16 := by
  have hallow_x1 : ∀ d ∈ xor3 x y (p, true), ∀ l ∈ d, l.1 ∈ allowed := by
    intro d hd l hl
    obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hallow_lits]
  have hallow_x2 : ∀ d ∈ xor3 (p, true) z q, ∀ l ∈ d, l.1 ∈ allowed := by
    intro d hd l hl
    obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hallow_lits]
  have hallow_x4 : ∀ d ∈ xor4 q x y z, ∀ l ∈ d, l.1 ∈ allowed := by
    intro d hd l hl
    obtain ⟨bq, bx, by', bz, -, rfl⟩ := (mem_xor4_iff _ _ _ _ _).1 hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [hallow_lits]
  -- Stage 1: add `xor4 q x y z` in 8 ATA steps.
  have hstage1 : DRATMinusDerives allowed
      (xor3 x y (p, true) ++ xor3 (p, true) z q ++ F)
      (xor4 q x y z ++ (xor3 x y (p, true) ++ xor3 (p, true) z q ++ F)) 8 := by
    simpa only [length_xor4] using dratMinus_add_list_at
      (fun d hd => by
        simp only [List.mem_append] at hd
        rcases hd with (hd | hd) | hd
        · exact hallow_x1 d hd
        · exact hallow_x2 d hd
        · exact hallow_F d hd)
      hallow_x4
      (fun cl hcl => isAT_xor4_of_xor3 hcl)
  -- Stage 2a: delete the 4 clauses of `xor3 x y (p, true)` via RATE (pivot `(p, bp)`).
  have hdel1 : ∀ (cs : CNF V), (∀ c ∈ cs, c ∈ xor3 x y (p, true)) →
      DRATMinusDerives allowed
        (xor4 q x y z ++ cs ++ xor3 (p, true) z q ++ F)
        (xor4 q x y z ++ xor3 (p, true) z q ++ F) cs.length := by
    intro cs
    induction cs with
    | nil => intro _; simp only [List.append_nil, List.append_assoc, List.length_nil]; exact .refl _
    | cons c cs ih =>
      intro hsub
      have hc : c ∈ xor3 x y (p, true) := hsub c List.mem_cons_self
      obtain ⟨bx, by', bp, hpar1, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hc
      have hrat : IsRAT (xor4 q x y z ++ (cs ++ xor3 (p, true) z q ++ F))
          [flipLit x bx, flipLit y by', flipLit (p, true) bp] := by
        refine isRAT_of_pivot_pairs (l := flipLit (p, true) bp) (by simp) fun e he hneg => ?_
        simp only [List.mem_append] at he
        rcases he with he | ((he | he) | he)
        · exfalso
          obtain ⟨bq, bx', by'', bz, -, rfl⟩ := (mem_xor4_iff _ _ _ _ _).1 he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
          rcases hneg with h | h | h | h <;>
            (have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf;
             first | exact hpq hf | exact hpx hf | exact hpy hf | exact hpz hf)
        · obtain ⟨bx', by'', bp', hpar', rfl⟩ :=
            (mem_xor3_iff _ _ _ _).1 (hsub e (List.mem_cons_of_mem _ he))
          have hbp' : bp' = !bp := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
            rcases hneg with h | h | h
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpx
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpy
            · rw [flipLit_negate, flipLit_var_true, flipLit_var_true] at h
              exact (Prod.mk.inj h).2.symm
          exact Or.inl (exists_compl_of_xor3_opp hpx hpy hpar1 hpar' hbp')
        · obtain ⟨bp', bz, bq, hpar', rfl⟩ := (mem_xor3_iff _ _ _ _).1 he
          have hbp' : bp' = !bp := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
            rcases hneg with h | h | h
            · rw [flipLit_negate, flipLit_var_true, flipLit_var_true] at h
              exact (Prod.mk.inj h).2.symm
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpz
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpq
          right
          refine ⟨[flipLit q bq, flipLit x bx, flipLit y by', flipLit z bz],
            List.mem_append_left _ ((mem_xor4_iff _ _ _ _ _).2 ⟨bq, bx, by', bz, by
              revert hpar1 hpar' hbp'
              cases bq <;> cases bx <;> cases by' <;> cases bz <;> cases bp <;> cases bp' <;>
                decide, rfl⟩), fun m hm => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · left; refine List.mem_filter.2 ⟨by simp, decide_eq_true fun h => ?_⟩
            have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
            exact hpq hf.symm
          · right; simp
          · right; simp
          · left; refine List.mem_filter.2 ⟨by simp, decide_eq_true fun h => ?_⟩
            have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
            exact hpz hf.symm
        · exfalso
          have hf := hpF e he _ hneg
          simp only [flipLit_negate, flipLit_fst] at hf
          exact hf rfl
      have hstep : DRATStep
          (xor4 q x y z ++ [flipLit x bx, flipLit y by', flipLit (p, true) bp] ::
            (cs ++ xor3 (p, true) z q ++ F))
          (xor4 q x y z ++ (cs ++ xor3 (p, true) z q ++ F)) := .rate hrat
      have hvars : ∀ d ∈ xor4 q x y z ++ (cs ++ xor3 (p, true) z q ++ F),
          ∀ l ∈ d, l.1 ∈ allowed := by
        intro d hd
        simp only [List.mem_append] at hd
        rcases hd with hd | ((hd | hd) | hd)
        · exact hallow_x4 d hd
        · exact hallow_x1 d (hsub d (List.mem_cons_of_mem _ hd))
        · exact hallow_x2 d hd
        · exact hallow_F d hd
      have hrest := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      simpa only [List.append_assoc, List.cons_append, List.length_cons] using
        DRATMinusDerives.step hstep hvars (by simpa only [List.append_assoc] using hrest)
  -- Stage 2b: delete the 4 clauses of `xor3 (p, true) z q` via RATE (pivot `(p, bp)`).
  have hdel2 : ∀ (cs : CNF V), (∀ c ∈ cs, c ∈ xor3 (p, true) z q) →
      DRATMinusDerives allowed (xor4 q x y z ++ cs ++ F) (xor4 q x y z ++ F) cs.length := by
    intro cs
    induction cs with
    | nil => intro _; simp only [List.append_nil, List.length_nil]; exact .refl _
    | cons c cs ih =>
      intro hsub
      have hc : c ∈ xor3 (p, true) z q := hsub c List.mem_cons_self
      obtain ⟨bp, bz, bq, hpar2, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hc
      have hrat : IsRAT (xor4 q x y z ++ (cs ++ F))
          [flipLit (p, true) bp, flipLit z bz, flipLit q bq] := by
        refine isRAT_of_pivot_pairs (l := flipLit (p, true) bp) (by simp) fun e he hneg => ?_
        simp only [List.mem_append] at he
        rcases he with he | (he | he)
        · exfalso
          obtain ⟨bq', bx', by'', bz', -, rfl⟩ := (mem_xor4_iff _ _ _ _ _).1 he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
          rcases hneg with h | h | h | h <;>
            (have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf;
             first | exact hpq hf | exact hpx hf | exact hpy hf | exact hpz hf)
        · obtain ⟨bp', bz', bq', hpar', rfl⟩ :=
            (mem_xor3_iff _ _ _ _).1 (hsub e (List.mem_cons_of_mem _ he))
          have hbp' : bp' = !bp := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
            rcases hneg with h | h | h
            · rw [flipLit_negate, flipLit_var_true, flipLit_var_true] at h
              exact (Prod.mk.inj h).2.symm
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpz
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpq
          left
          obtain ⟨m, hm1, hm2⟩ := exists_compl_of_xor3_opp hpz hpq
            (bu := bz) (bv := bq) (bp := bp) (bu' := bz') (bv' := bq') (bp' := bp')
            (by revert hpar2; cases bp <;> cases bz <;> cases bq <;> decide)
            (by revert hpar'; cases bp' <;> cases bz' <;> cases bq' <;> decide) hbp'
          obtain ⟨hm1_mem, hm1_ne⟩ := List.mem_filter.1 hm1
          refine ⟨m, List.mem_filter.2 ⟨?_, hm1_ne⟩, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1_mem ⊢
            tauto
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢
            tauto
        · exfalso
          have hf := hpF e he _ hneg
          simp only [flipLit_negate, flipLit_fst] at hf
          exact hf rfl
      have hstep : DRATStep
          (xor4 q x y z ++ [flipLit (p, true) bp, flipLit z bz, flipLit q bq] :: (cs ++ F))
          (xor4 q x y z ++ (cs ++ F)) := .rate hrat
      have hvars : ∀ d ∈ xor4 q x y z ++ (cs ++ F), ∀ l ∈ d, l.1 ∈ allowed := by
        intro d hd
        simp only [List.mem_append] at hd
        rcases hd with hd | (hd | hd)
        · exact hallow_x4 d hd
        · exact hallow_x2 d (hsub d (List.mem_cons_of_mem _ hd))
        · exact hallow_F d hd
      have hrest := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      simpa only [List.append_assoc, List.cons_append, List.length_cons] using
        DRATMinusDerives.step hstep hvars (by simpa only [List.append_assoc] using hrest)
  have h2a := hdel1 (xor3 x y (p, true)) (fun _ h => h)
  have h2b := hdel2 (xor3 (p, true) z q) (fun _ h => h)
  rw [length_xor3] at h2a h2b
  have hcomb := (hstage1.trans (by simpa only [List.append_assoc] using h2a)).trans
    (by simpa only [List.append_assoc] using h2b)
  exact hcomb

/-- **Stage 3 + Stage 4 (8 RATA + 8 ATE = 16 DRAT⁻ steps)**: introduces
`xor3 a b (p', true) ++ xor3 (p', true) c d` and deletes `xor4 q x y z`, where `[d, a, b, c]` is
any permutation of `[q, x, y, z]`. -/
private theorem switching_stage34 {allowed : Finset V} {q x y z d a b c : Literal V} {p' : V}
    {F : CNF V} (hperm : List.Perm [q, x, y, z] [d, a, b, c])
    (hpa : p' ≠ a.1) (hpb : p' ≠ b.1) (hpc : p' ≠ c.1) (hpd : p' ≠ d.1)
    (hpF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p')
    (hallow_lits : a.1 ∈ allowed ∧ b.1 ∈ allowed ∧ c.1 ∈ allowed ∧ d.1 ∈ allowed ∧ p' ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATMinusDerives allowed
      (xor4 q x y z ++ F)
      (xor3 (p', true) c d ++ xor3 a b (p', true) ++ F) 16 := by
  have hp_qxyz : p' ≠ q.1 ∧ p' ≠ x.1 ∧ p' ≠ y.1 ∧ p' ≠ z.1 := by
    have hmem : ∀ l ∈ [q, x, y, z], p' ≠ l.1 := fun l hl => by
      have hl' := hperm.mem_iff.1 hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl | rfl <;> assumption
    exact ⟨hmem q (by simp), hmem x (by simp), hmem y (by simp), hmem z (by simp)⟩
  have hallow_x4 : ∀ cl ∈ xor4 q x y z, ∀ l ∈ cl, l.1 ∈ allowed := by
    have hmem : ∀ l ∈ [q, x, y, z], l.1 ∈ allowed := fun l hl => by
      have hl' := hperm.mem_iff.1 hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl | rfl <;> simp [hallow_lits]
    intro cl hcl l hl
    obtain ⟨bq, bx, by', bz, -, rfl⟩ := (mem_xor4_iff _ _ _ _ _).1 hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · simpa using hmem q (by simp)
    · simpa using hmem x (by simp)
    · simpa using hmem y (by simp)
    · simpa using hmem z (by simp)
  have hallow_ab : ∀ cl ∈ xor3 a b (p', true), ∀ l ∈ cl, l.1 ∈ allowed := by
    intro cl hcl l hl
    obtain ⟨ba, bb, bp, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hallow_lits]
  have hallow_cd : ∀ cl ∈ xor3 (p', true) c d, ∀ l ∈ cl, l.1 ∈ allowed := by
    intro cl hcl l hl
    obtain ⟨bp, bc, bd, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hallow_lits]
  -- Stage 3a: add the 4 clauses of `xor3 a b (p', true)` via RATA.
  have hadd1 : ∀ (cs : CNF V), (∀ cl ∈ cs, cl ∈ xor3 a b (p', true)) →
      DRATMinusDerives allowed (xor4 q x y z ++ F) (cs ++ xor4 q x y z ++ F) cs.length := by
    intro cs
    induction cs with
    | nil => intro _; exact .refl _
    | cons cl cs ih =>
      intro hsub
      have hrest := ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
      obtain ⟨ba, bb, bp, hpar, rfl⟩ := (mem_xor3_iff _ _ _ _).1 (hsub cl List.mem_cons_self)
      have hrat : IsRAT (cs ++ xor4 q x y z ++ F)
          [flipLit a ba, flipLit b bb, flipLit (p', true) bp] := by
        refine isRAT_of_pivot_pairs (l := flipLit (p', true) bp) (by simp) fun e he hneg => ?_
        simp only [List.mem_append] at he
        rcases he with (he | he) | he
        · obtain ⟨ba', bb', bp', hpar', rfl⟩ :=
            (mem_xor3_iff _ _ _ _).1 (hsub e (List.mem_cons_of_mem _ he))
          have hbp' : bp' = !bp := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
            rcases hneg with h | h | h
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpa
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpb
            · rw [flipLit_negate, flipLit_var_true, flipLit_var_true] at h
              exact (Prod.mk.inj h).2.symm
          exact Or.inl (exists_compl_of_xor3_opp hpa hpb hpar hpar' hbp')
        · exfalso
          obtain ⟨bq', bx', by', bz', -, rfl⟩ := (mem_xor4_iff _ _ _ _ _).1 he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
          rcases hneg with h | h | h | h <;>
            (have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf;
             first | exact hp_qxyz.1 hf | exact hp_qxyz.2.1 hf |
               exact hp_qxyz.2.2.1 hf | exact hp_qxyz.2.2.2 hf)
        · exfalso
          have hf := hpF e he _ hneg
          simp only [flipLit_negate, flipLit_fst] at hf
          exact hf rfl
      have hstep : DRATMinusDerives allowed (cs ++ xor4 q x y z ++ F)
          ([flipLit a ba, flipLit b bb, flipLit (p', true) bp] :: (cs ++ xor4 q x y z ++ F)) 1 :=
        .step (.rata hrat) (fun e he => by
          rcases List.mem_cons.1 he with rfl | he'
          · exact hallow_ab _ (hsub _ List.mem_cons_self)
          · simp only [List.mem_append] at he'
            rcases he' with (he' | he') | he'
            · exact hallow_ab _ (hsub _ (List.mem_cons_of_mem _ he'))
            · exact hallow_x4 _ he'
            · exact hallow_F _ he') (.refl _)
      simpa only [List.cons_append, List.length_cons] using hrest.trans hstep
  -- Stage 3b: add the 4 clauses of `xor3 (p', true) c d` via RATA.
  have hadd2 : ∀ (cs : CNF V), (∀ cl ∈ cs, cl ∈ xor3 (p', true) c d) →
      DRATMinusDerives allowed
        (xor3 a b (p', true) ++ xor4 q x y z ++ F)
        (cs ++ xor3 a b (p', true) ++ xor4 q x y z ++ F) cs.length := by
    intro cs
    induction cs with
    | nil => intro _; exact .refl _
    | cons cl cs ih =>
      intro hsub
      have hrest := ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
      obtain ⟨bp, bc, bd, hpar, rfl⟩ := (mem_xor3_iff _ _ _ _).1 (hsub cl List.mem_cons_self)
      have hrat : IsRAT (cs ++ xor3 a b (p', true) ++ xor4 q x y z ++ F)
          [flipLit (p', true) bp, flipLit c bc, flipLit d bd] := by
        refine isRAT_of_pivot_pairs (l := flipLit (p', true) bp) (by simp) fun e he hneg => ?_
        simp only [List.mem_append] at he
        rcases he with ((he | he) | he) | he
        · obtain ⟨bp', bc', bd', hpar', rfl⟩ :=
            (mem_xor3_iff _ _ _ _).1 (hsub e (List.mem_cons_of_mem _ he))
          have hbp' : bp' = !bp := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
            rcases hneg with h | h | h
            · rw [flipLit_negate, flipLit_var_true, flipLit_var_true] at h
              exact (Prod.mk.inj h).2.symm
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpc
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpd
          left
          obtain ⟨m, hm1, hm2⟩ := exists_compl_of_xor3_opp hpc hpd
            (bu := bc) (bv := bd) (bp := bp) (bu' := bc') (bv' := bd') (bp' := bp')
            (by revert hpar; cases bp <;> cases bc <;> cases bd <;> decide)
            (by revert hpar'; cases bp' <;> cases bc' <;> cases bd' <;> decide) hbp'
          obtain ⟨hm1_mem, hm1_ne⟩ := List.mem_filter.1 hm1
          refine ⟨m, List.mem_filter.2 ⟨?_, hm1_ne⟩, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1_mem ⊢; tauto
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; tauto
        · obtain ⟨ba, bb, bp', hpar', rfl⟩ := (mem_xor3_iff _ _ _ _).1 he
          have hbp' : bp' = !bp := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
            rcases hneg with h | h | h
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpa
            · have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
              exact absurd hf hpb
            · rw [flipLit_negate, flipLit_var_true, flipLit_var_true] at h
              exact (Prod.mk.inj h).2.symm
          have hmem4 : [flipLit d bd, flipLit a ba, flipLit b bb, flipLit c bc] ∈ xor4 d a b c :=
            (mem_xor4_iff _ _ _ _ _).2 ⟨bd, ba, bb, bc, by
              revert hpar hpar' hbp'
              cases bd <;> cases ba <;> cases bb <;> cases bc <;> cases bp <;> cases bp' <;>
                decide, rfl⟩
          obtain ⟨cl4, hcl4, heqv⟩ := xor4_clauseEquiv_of_perm hperm _ hmem4
          right
          refine ⟨cl4, List.mem_append_left _ (List.mem_append_right _ hcl4), fun m hm => ?_⟩
          have hm' := (heqv.mem_iff m).2 hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with rfl | rfl | rfl | rfl
          · right; simp
          · left; refine List.mem_filter.2 ⟨by simp, decide_eq_true fun h => ?_⟩
            have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
            exact hpa hf.symm
          · left; refine List.mem_filter.2 ⟨by simp, decide_eq_true fun h => ?_⟩
            have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf
            exact hpb hf.symm
          · right; simp
        · exfalso
          obtain ⟨bq', bx', by', bz', -, rfl⟩ := (mem_xor4_iff _ _ _ _ _).1 he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
          rcases hneg with h | h | h | h <;>
            (have hf := congrArg Prod.fst h; simp only [flipLit_negate, flipLit_fst] at hf;
             first | exact hp_qxyz.1 hf | exact hp_qxyz.2.1 hf |
               exact hp_qxyz.2.2.1 hf | exact hp_qxyz.2.2.2 hf)
        · exfalso
          have hf := hpF e he _ hneg
          simp only [flipLit_negate, flipLit_fst] at hf
          exact hf rfl
      have hstep : DRATMinusDerives allowed
          (cs ++ xor3 a b (p', true) ++ xor4 q x y z ++ F)
          ([flipLit (p', true) bp, flipLit c bc, flipLit d bd] ::
            (cs ++ xor3 a b (p', true) ++ xor4 q x y z ++ F)) 1 :=
        .step (.rata hrat) (fun e he => by
          rcases List.mem_cons.1 he with rfl | he'
          · exact hallow_cd _ (hsub _ List.mem_cons_self)
          · simp only [List.mem_append] at he'
            rcases he' with ((he' | he') | he') | he'
            · exact hallow_cd _ (hsub _ (List.mem_cons_of_mem _ he'))
            · exact hallow_ab _ he'
            · exact hallow_x4 _ he'
            · exact hallow_F _ he') (.refl _)
      simpa only [List.cons_append, List.length_cons] using hrest.trans hstep
  -- Stage 4: delete `xor4 q x y z` in 8 ATE steps.
  have hdel4 : ∀ (cs : CNF V), (∀ cl ∈ cs, cl ∈ xor4 q x y z) →
      DRATMinusDerives allowed
        (xor3 (p', true) c d ++ xor3 a b (p', true) ++ cs ++ F)
        (xor3 (p', true) c d ++ xor3 a b (p', true) ++ F) cs.length := by
    intro cs
    induction cs with
    | nil => intro _; simp only [List.append_nil, List.append_assoc, List.length_nil]; exact .refl _
    | cons cl cs ih =>
      intro hsub
      obtain ⟨cl', hcl', heqv⟩ :=
        xor4_clauseEquiv_of_perm hperm.symm cl (hsub cl List.mem_cons_self)
      have hat' : IsAT (xor3 a b (p', true) ++ xor3 (p', true) c d ++ F) cl' :=
        isAT_xor4_of_xor3 hcl'
      have hat : IsAT ((xor3 (p', true) c d ++ xor3 a b (p', true)) ++ (cs ++ F)) cl :=
        (isAT_mono_clause hat' fun l hl => (heqv.mem_iff l).2 hl).mono fun e he => by
          simp only [List.mem_append] at he ⊢; tauto
      have hstep : DRATStep
          ((xor3 (p', true) c d ++ xor3 a b (p', true)) ++ cl :: (cs ++ F))
          ((xor3 (p', true) c d ++ xor3 a b (p', true)) ++ (cs ++ F)) := .ate hat
      have hvars : ∀ e ∈ (xor3 (p', true) c d ++ xor3 a b (p', true)) ++ (cs ++ F),
          ∀ l ∈ e, l.1 ∈ allowed := by
        intro e he
        simp only [List.mem_append] at he
        rcases he with (he | he) | (he | he)
        · exact hallow_cd e he
        · exact hallow_ab e he
        · exact hallow_x4 e (hsub e (List.mem_cons_of_mem _ he))
        · exact hallow_F e he
      have hrest := ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
      simpa only [List.append_assoc, List.cons_append, List.length_cons] using
        DRATMinusDerives.step hstep hvars (by simpa only [List.append_assoc] using hrest)
  have h3a := hadd1 (xor3 a b (p', true)) (fun _ h => h)
  have h3b := hadd2 (xor3 (p', true) c d) (fun _ h => h)
  have h4 := hdel4 (xor4 q x y z) (fun _ h => h)
  rw [length_xor3] at h3a h3b
  rw [length_xor4] at h4
  have h3 := h3a.trans h3b
  -- `h3` ends at `xor3 (p', true) c d ++ xor3 a b (p', true) ++ xor4 q x y z ++ F`!
  exact h3.trans h4

/-- **General 32-step DRAT⁻ switching lemma**: for any permutation `[d, a, b, c]` of
`[q, x, y, z]` and any auxiliary variable `p'` (possibly equal to `p`, or a fresh target variable),
`xor3 x y (p, true) ++ xor3 (p, true) z q ++ F` transforms into
`xor3 a b (p', true) ++ xor3 (p', true) c d ++ F` (up to list permutation of the two `xor3` blocks)
in **32 DRAT⁻ steps**. -/
theorem switching_perm4_dratMinus {allowed : Finset V} {q x y z d a b c : Literal V} {p p' : V}
    {F : CNF V} (hperm : List.Perm [q, x, y, z] [d, a, b, c])
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hpa : p' ≠ a.1) (hpb : p' ≠ b.1) (hpc : p' ≠ c.1) (hpd : p' ≠ d.1)
    (hpF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p)
    (hp'F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p')
    (hallow_lits : x.1 ∈ allowed ∧ y.1 ∈ allowed ∧ z.1 ∈ allowed ∧ q.1 ∈ allowed ∧
      p ∈ allowed ∧ p' ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATMinusDerives allowed
      (xor3 x y (p, true) ++ xor3 (p, true) z q ++ F)
      (xor3 (p', true) c d ++ xor3 a b (p', true) ++ F) 32 := by
  have hallow_abcd : a.1 ∈ allowed ∧ b.1 ∈ allowed ∧ c.1 ∈ allowed ∧ d.1 ∈ allowed ∧
      p' ∈ allowed := by
    have hmem : ∀ l ∈ [d, a, b, c], l.1 ∈ allowed := fun l hl => by
      have hl' := hperm.mem_iff.2 hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl | rfl <;> simp [hallow_lits]
    exact ⟨hmem a (by simp), hmem b (by simp), hmem c (by simp), hmem d (by simp),
      hallow_lits.2.2.2.2.2⟩
  have h12 := switching_stage12 hpx hpy hpz hpq hpF
    ⟨hallow_lits.1, hallow_lits.2.1, hallow_lits.2.2.1, hallow_lits.2.2.2.1, hallow_lits.2.2.2.2.1⟩
    hallow_F
  have h34 := switching_stage34 hperm hpa hpb hpc hpd hp'F hallow_abcd hallow_F
  exact h12.trans h34

/-- **Lemma (`\label{switching}`, Section *Sorting and Upper Bounds*, lines 904–993, Figure
`\label{fig:switch}`)**: Given a CNF `F` and two XOR blocks `xor3 x y (p, true)` and
`xor3 (p, true) z q` where variable `p` appears nowhere in `F` (and differs from `x, y, z, q`),
we can derive `xor3 (p, true) x q ++ xor3 y z (p, true) ++ F` in **32 DRAT⁻ steps** without adding
any new variables. -/
theorem lemma_switching {x y z q : Literal V} {p : V} {F : CNF V}
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hpF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p) :
    let φ := xor3 x y (p, true) ++ xor3 (p, true) z q ++ F
    DRATMinusDerives φ.vars.toFinset φ
      (xor3 (p, true) x q ++ xor3 y z (p, true) ++ F) 32 := by
  intro φ
  have hmem_var : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 ∈ φ.vars.toFinset := fun cl hcl l hl =>
    List.mem_toFinset.2 (CNF.mem_vars.2 ⟨cl, hcl, l.2, hl⟩)
  have hx : x.1 ∈ φ.vars.toFinset :=
    hmem_var [x, y, (p, false)]
      (List.mem_append_left _ (List.mem_append_left _ (by simp [xor3_eq, Std.Sat.Literal.negate])))
      x (by simp)
  have hy : y.1 ∈ φ.vars.toFinset :=
    hmem_var [x, y, (p, false)]
      (List.mem_append_left _ (List.mem_append_left _ (by simp [xor3_eq, Std.Sat.Literal.negate])))
      y (by simp)
  have hp : p ∈ φ.vars.toFinset :=
    hmem_var [x, y.negate, (p, true)]
      (List.mem_append_left _ (List.mem_append_left _ (by simp [xor3_eq]))) (p, true) (by simp)
  have hz : z.1 ∈ φ.vars.toFinset :=
    hmem_var [(p, true), z, q.negate]
      (List.mem_append_left _ (List.mem_append_right _ (by simp [xor3_eq]))) z (by simp)
  have hq : q.1 ∈ φ.vars.toFinset :=
    hmem_var [(p, true), z.negate, q]
      (List.mem_append_left _ (List.mem_append_right _ (by simp [xor3_eq]))) q (by simp)
  have hperm : List.Perm [q, x, y, z] [q, y, z, x] := by
    refine List.Perm.cons q ?_
    exact (List.Perm.swap y x [z]).trans (List.Perm.cons y (List.Perm.swap z x []))
  exact switching_perm4_dratMinus hperm hpx hpy hpz hpq hpy hpz hpx hpq hpF hpF
    ⟨hx, hy, hz, hq, hp, hp⟩ (fun cl hcl => hmem_var cl (List.mem_append_right _ hcl))

end DRATSwitching

/-! ### Lemma `\label{switchingER}`: Constant-Size Extended Resolution Switching -/

section ERSwitching

variable {V : Type*}

/-- Formula `ls` contains a `ClauseEquiv` representative of every clause of `xor3 a b c`. -/
@[expose] def HasXor3 (ls : CNF V) (a b c : Literal V) : Prop :=
  ∀ cl ∈ xor3 a b c, ∃ d ∈ ls, ClauseEquiv cl d

/-- Formula `ls` contains a `ClauseEquiv` representative of every clause of `xor4 q x y z`. -/
@[expose] def HasXor4 (ls : CNF V) (q x y z : Literal V) : Prop :=
  ∀ cl ∈ xor4 q x y z, ∃ d ∈ ls, ClauseEquiv cl d

/-- `HasXor3` is monotone when extending `ls`. -/
theorem HasXor3.mono {ls ls' : CNF V} {a b c : Literal V}
    (h : HasXor3 ls a b c) (hsub : ∀ d ∈ ls, d ∈ ls') : HasXor3 ls' a b c :=
  fun cl hcl => let ⟨d, hd, heq⟩ := h cl hcl; ⟨d, hsub d hd, heq⟩

/-- `HasXor3` holds immediately when `xor3 a b c ⊆ ls`. -/
theorem hasXor3_of_subset {ls : CNF V} {a b c : Literal V}
    (hsub : ∀ cl ∈ xor3 a b c, cl ∈ ls) : HasXor3 ls a b c :=
  fun cl hcl => ⟨cl, hsub cl hcl, ClauseEquiv.refl cl⟩

/-- `HasXor4` is invariant under permuting the 4 literals. -/
theorem HasXor4.of_perm {ls : CNF V} {q x y z d a b c : Literal V}
    (h : HasXor4 ls q x y z) (hperm : List.Perm [q, x, y, z] [d, a, b, c]) :
    HasXor4 ls d a b c := by
  intro cl hcl
  obtain ⟨cl', hcl', heq1⟩ := xor4_clauseEquiv_of_perm hperm cl hcl
  obtain ⟨e, he, heq2⟩ := h cl' hcl'
  exact ⟨e, he, heq1.trans heq2⟩

variable [DecidableEq V]

/-- Helper: resolving two clauses `d₁, d₂ ∈ ls` equivalent to `[u₁, u₂, (v, true)]` and
`[(v, false), w₁, w₂]` (with `v` absent from `u₁, u₂, w₁, w₂`) adds 1 line to `ERProof φ ls`
equivalent to `[u₁, u₂, w₁, w₂]`. -/
private theorem er_resolve_step {φ ls : CNF V} (hp : ERProof φ ls) {c₁ c₂ d₁ d₂ : Clause V} {v : V}
    (hd₁ : d₁ ∈ ls) (hd₂ : d₂ ∈ ls) (heq₁ : ClauseEquiv c₁ d₁) (heq₂ : ClauseEquiv c₂ d₂)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    ∃ r : Clause V, ERProof φ (r :: ls) ∧ ClauseEquiv (c₁.resolvent c₂ v) r :=
  ⟨d₁.resolvent d₂ v,
    hp.resolvent v hd₁ hd₂ ((heq₁.mem_iff _).1 hv₁) ((heq₂.mem_iff _).1 hv₂),
    heq₁.resolvent heq₂⟩

/-- Step 1 of ER switching: from `HasXor3 ls x y (p, true)` and `HasXor3 ls (p, true) z q`
(with `p ∉ {x.1, y.1, z.1, q.1}`), derive `HasXor4 (ext ++ ls) q x y z` in 8 binary resolution
steps using no new variables. -/
private theorem er_derive_xor4 {φ ls : CNF V} (hp : ERProof φ ls)
    {x y z q : Literal V} {p : V}
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (h1 : HasXor3 ls x y (p, true)) (h2 : HasXor3 ls (p, true) z q) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ 8 ∧
      HasXor4 (ext ++ ls) q x y z ∧
      (∀ c ∈ ext, ∀ l ∈ c, ∃ d ∈ ls, ∃ b, (l.1, b) ∈ d) := by
  have hone : ∀ cl ∈ xor4 q x y z, ∀ ks : CNF V, ERProof φ ks →
      (∀ d ∈ ls, d ∈ ks) →
      ∃ r : Clause V, ERProof φ (r :: ks) ∧ ClauseEquiv cl r ∧
        (∀ l ∈ r, ∃ d ∈ ls, ∃ b, (l.1, b) ∈ d) := by
    intro cl hcl ks hks hsub
    obtain ⟨bq, bx, by', bz, hpar, rfl⟩ := (mem_xor4_iff q x y z cl).1 hcl
    let bp : Bool := bx ^^ by'
    have hm1 : [flipLit x bx, flipLit y by', flipLit (p, true) bp] ∈ xor3 x y (p, true) :=
      (mem_xor3_iff _ _ _ _).2 ⟨bx, by', bp, by cases bx <;> cases by' <;> decide, rfl⟩
    have hm2 : [flipLit (p, true) (!bp), flipLit z bz, flipLit q bq] ∈ xor3 (p, true) z q :=
      (mem_xor3_iff _ _ _ _).2 ⟨!bp, bz, bq, by
        dsimp only [bp]; cases bq <;> cases bx <;> cases by' <;> cases bz <;> simp_all, rfl⟩
    obtain ⟨d₁, hd₁, heq₁⟩ := h1 _ hm1
    obtain ⟨d₂, hd₂, heq₂⟩ := h2 _ hm2
    have hvars_res : ∀ d_a d_b : Clause V, d_a ∈ ls → d_b ∈ ls →
        ∀ l ∈ d_a.resolvent d_b p, ∃ d ∈ ls, ∃ b, (l.1, b) ∈ d := fun da db ha hb l hl => by
      rcases Clause.mem_resolvent.1 hl with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨da, ha, l.2, h⟩
      · exact ⟨db, hb, l.2, h⟩
    cases hbp : bp
    · rw [hbp] at hm1 hm2 heq₁ heq₂
      have hv1 : (p, true) ∈ [flipLit (p, true) (!false), flipLit z bz, flipLit q bq] := by simp
      have hv2 : (p, false) ∈ [flipLit x bx, flipLit y by', flipLit (p, true) false] := by
        simp [Std.Sat.Literal.negate]
      refine ⟨d₂.resolvent d₁ p,
        hks.resolvent p (hsub d₂ hd₂) (hsub d₁ hd₁)
          ((heq₂.mem_iff _).1 hv1) ((heq₁.mem_iff _).1 hv2),
        ?_, hvars_res d₂ d₁ hd₂ hd₁⟩
      refine ClauseEquiv.trans ?_ (heq₂.resolvent heq₁)
      refine clauseEquiv_iff.2 fun l => ?_
      simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨Or.inr (Or.inr rfl),
            fun h => hpq (by simpa using (congrArg Prod.fst h).symm)⟩
        · exact Or.inr ⟨Or.inl rfl,
            fun h => hpx (by simpa using (congrArg Prod.fst h).symm)⟩
        · exact Or.inr ⟨Or.inr (Or.inl rfl),
            fun h => hpy (by simpa using (congrArg Prod.fst h).symm)⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl),
            fun h => hpz (by simpa using (congrArg Prod.fst h).symm)⟩
      · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd rfl hne
    · rw [hbp] at hm1 hm2 heq₁ heq₂
      have hv1 : (p, true) ∈ [flipLit x bx, flipLit y by', flipLit (p, true) true] := by simp
      have hv2 : (p, false) ∈ [flipLit (p, true) (!true), flipLit z bz, flipLit q bq] := by
        simp [Std.Sat.Literal.negate]
      refine ⟨d₁.resolvent d₂ p,
        hks.resolvent p (hsub d₁ hd₁) (hsub d₂ hd₂)
          ((heq₁.mem_iff _).1 hv1) ((heq₂.mem_iff _).1 hv2),
        ?_, hvars_res d₁ d₂ hd₁ hd₂⟩
      refine ClauseEquiv.trans ?_ (heq₁.resolvent heq₂)
      refine clauseEquiv_iff.2 fun l => ?_
      simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr ⟨Or.inr (Or.inr rfl),
            fun h => hpq (by simpa using (congrArg Prod.fst h).symm)⟩
        · exact Or.inl ⟨Or.inl rfl,
            fun h => hpx (by simpa using (congrArg Prod.fst h).symm)⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl),
            fun h => hpy (by simpa using (congrArg Prod.fst h).symm)⟩
        · exact Or.inr ⟨Or.inr (Or.inl rfl),
            fun h => hpz (by simpa using (congrArg Prod.fst h).symm)⟩
      · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
  -- Fold over the 8 clauses of `xor4 q x y z`.
  suffices ∀ cs : CNF V, (∀ cl ∈ cs, cl ∈ xor4 q x y z) →
      ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ cs.length ∧
        (∀ cl ∈ cs, ∃ d ∈ ext ++ ls, ClauseEquiv cl d) ∧
        (∀ c ∈ ext, ∀ l ∈ c, ∃ d ∈ ls, ∃ b, (l.1, b) ∈ d) by
    obtain ⟨ext, hp', hlen, hcov, hv⟩ := this (xor4 q x y z) (fun _ h => h)
    rw [length_xor4] at hlen
    exact ⟨ext, hp', hlen, hcov, hv⟩
  intro cs
  induction cs with
  | nil => intro _; exact ⟨[], hp, le_rfl, by simp, by simp⟩
  | cons cl cs ih =>
    intro hsub
    obtain ⟨ext, hext, hlen, hcov, hvars⟩ := ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
    obtain ⟨r, hrp, hreq, hrv⟩ := hone cl (hsub cl List.mem_cons_self) (ext ++ ls) hext
      (fun d hd => List.mem_append_right _ hd)
    refine ⟨r :: ext, hrp, Nat.succ_le_succ hlen, fun e he => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he'
      · exact ⟨r, List.mem_cons_self, hreq⟩
      · obtain ⟨d, hd, hde⟩ := hcov e he'
        exact ⟨d, List.mem_cons_of_mem _ hd, hde⟩
    · rcases List.mem_cons.1 hc with rfl | hc'
      · exact hrv
      · exact hvars c hc'

/-- Step 3 of ER switching: from `HasXor4 ls d a b c` and `HasXor3 ls a b (p', true)` (where
`a.1, b.1` are distinct from each other and from `c.1, d.1, p'`), derive `HasXor3 (ext ++ ls)
(p', true) c d` in at most `12` binary resolution steps using no new variables. -/
private theorem er_derive_xor3_from_xor4 {φ ls : CNF V} (hp : ERProof φ ls)
    {a b c d : Literal V} {p' : V}
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hap : a.1 ≠ p')
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hbp : b.1 ≠ p')
    (h4 : HasXor4 ls d a b c) (h3 : HasXor3 ls a b (p', true)) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ 12 ∧
      HasXor3 (ext ++ ls) (p', true) c d ∧
      (∀ cl ∈ ext, ∀ l ∈ cl, ∃ e ∈ ls, ∃ s, (l.1, s) ∈ e) := by
  have hone : ∀ cl ∈ xor3 (p', true) c d, ∀ ks : CNF V, ERProof φ ks →
      (∀ e ∈ ls, e ∈ ks) →
      ∃ ext3 : CNF V, ERProof φ (ext3 ++ ks) ∧ ext3.length ≤ 3 ∧
        (∃ r ∈ ext3 ++ ks, ClauseEquiv cl r) ∧
        (∀ e ∈ ext3, ∀ l ∈ e, ∃ f ∈ ls, ∃ s, (l.1, s) ∈ f) := by
    intro cl hcl ks hks hsub
    obtain ⟨sp, sc, sd, hpar, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hcl
    -- Helper: eliminate `a` for a fixed sign `sb` of `b`, deriving
    -- `[flipLit b sb, flipLit (p', true) sp, flipLit c sc, flipLit d sd]` in 1 resolution step.
    have helimA : ∀ (sb : Bool) (ks' : CNF V), ERProof φ ks' → (∀ e ∈ ls, e ∈ ks') →
        ∃ r : Clause V, ERProof φ (r :: ks') ∧
          ClauseEquiv [flipLit b sb, flipLit (p', true) sp, flipLit c sc, flipLit d sd] r ∧
          (∀ l ∈ r, ∃ f ∈ ls, ∃ s, (l.1, s) ∈ f) := by
      intro sb ks' hks' hsub'
      let sa : Bool := !(sb ^^ sp)
      -- `xor3 a b (p', true)` uses `sa3 = sb ^^ sp`; `xor4 d a b c` uses `sa4 = !sa3`.
      have hm3 : [flipLit a (sb ^^ sp), flipLit b sb, flipLit (p', true) sp] ∈
          xor3 a b (p', true) :=
        (mem_xor3_iff _ _ _ _).2 ⟨sb ^^ sp, sb, sp, by cases sb <;> cases sp <;> decide, rfl⟩
      have hm4 : [flipLit d sd, flipLit a (!(sb ^^ sp)), flipLit b sb, flipLit c sc] ∈
          xor4 d a b c :=
        (mem_xor4_iff _ _ _ _ _).2 ⟨sd, !(sb ^^ sp), sb, sc, by
          revert hpar; cases sp <;> cases sc <;> cases sd <;> cases sb <;> decide, rfl⟩
      obtain ⟨e3, he3, heq3⟩ := h3 _ hm3
      obtain ⟨e4, he4, heq4⟩ := h4 _ hm4
      have hne_a : ∀ l : Literal V, l.1 ≠ a.1 → l ≠ (a.1, true) ∧ l ≠ (a.1, false) :=
        fun l hl => ⟨fun h => hl (by rw [h]), fun h => hl (by rw [h])⟩
      -- Case split on polarity of `flipLit a (sb ^^ sp)`.
      by_cases hpol : (flipLit a (sb ^^ sp)).2 = true
      · have htrue : flipLit a (sb ^^ sp) = (a.1, true) := Prod.ext (flipLit_fst a _) hpol
        have hfalse : flipLit a (!(sb ^^ sp)) = (a.1, false) := by
          rw [← flipLit_negate, htrue]; rfl
        have hv1 : (a.1, true) ∈ [flipLit a (sb ^^ sp), flipLit b sb, flipLit (p', true) sp] := by
          simp [htrue]
        have hv2 : (a.1, false) ∈
            [flipLit d sd, flipLit a (!(sb ^^ sp)), flipLit b sb, flipLit c sc] := by
          simp [hfalse]
        refine ⟨e3.resolvent e4 a.1,
          hks'.resolvent a.1 (hsub' e3 he3) (hsub' e4 he4)
            ((heq3.mem_iff _).1 hv1) ((heq4.mem_iff _).1 hv2), ?_, fun l hl => ?_⟩
        · refine ClauseEquiv.trans ?_ (heq3.resolvent heq4)
          refine clauseEquiv_iff.2 fun l => ?_
          simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl ⟨Or.inr (Or.inl rfl), (hne_a _ (by simpa using hab.symm)).1⟩
            · exact Or.inl ⟨Or.inr (Or.inr rfl), (hne_a _ (by simpa using hap.symm)).1⟩
            · exact Or.inr ⟨Or.inr (Or.inr (Or.inr rfl)), (hne_a _ (by simpa using hac.symm)).2⟩
            · exact Or.inr ⟨Or.inl rfl, (hne_a _ (by simpa using had.symm)).2⟩
          · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl | rfl, hne⟩)
            · exact absurd htrue hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd hfalse hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases Clause.mem_resolvent.1 hl with ⟨h, -⟩ | ⟨h, -⟩
          · exact ⟨e3, he3, l.2, h⟩
          · exact ⟨e4, he4, l.2, h⟩
      · have hfalse : flipLit a (sb ^^ sp) = (a.1, false) :=
          Prod.ext (flipLit_fst a _) (Bool.eq_false_iff.2 hpol)
        have htrue : flipLit a (!(sb ^^ sp)) = (a.1, true) := by
          rw [← flipLit_negate, hfalse]; rfl
        have hv1 : (a.1, true) ∈
            [flipLit d sd, flipLit a (!(sb ^^ sp)), flipLit b sb, flipLit c sc] := by
          simp [htrue]
        have hv2 : (a.1, false) ∈ [flipLit a (sb ^^ sp), flipLit b sb, flipLit (p', true) sp] := by
          simp [hfalse]
        refine ⟨e4.resolvent e3 a.1,
          hks'.resolvent a.1 (hsub' e4 he4) (hsub' e3 he3)
            ((heq4.mem_iff _).1 hv1) ((heq3.mem_iff _).1 hv2), ?_, fun l hl => ?_⟩
        · refine ClauseEquiv.trans ?_ (heq4.resolvent heq3)
          refine clauseEquiv_iff.2 fun l => ?_
          simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inr ⟨Or.inr (Or.inl rfl), (hne_a _ (by simpa using hab.symm)).2⟩
            · exact Or.inr ⟨Or.inr (Or.inr rfl), (hne_a _ (by simpa using hap.symm)).2⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), (hne_a _ (by simpa using hac.symm)).1⟩
            · exact Or.inl ⟨Or.inl rfl, (hne_a _ (by simpa using had.symm)).1⟩
          · rintro (⟨rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd htrue hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd hfalse hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        · rcases Clause.mem_resolvent.1 hl with ⟨h, -⟩ | ⟨h, -⟩
          · exact ⟨e4, he4, l.2, h⟩
          · exact ⟨e3, he3, l.2, h⟩
    obtain ⟨rT, hp1, heqT, hvT⟩ := helimA true ks hks hsub
    obtain ⟨rF, hp2, heqF, hvF⟩ := helimA false (rT :: ks) hp1
      (fun e he => List.mem_cons_of_mem _ (hsub e he))
    -- Resolve `rT` and `rF` on `b.1`.
    have hne_b : ∀ l : Literal V, l.1 ≠ b.1 → l ≠ (b.1, true) ∧ l ≠ (b.1, false) :=
      fun l hl => ⟨fun h => hl (by rw [h]), fun h => hl (by rw [h])⟩
    cases hb2 : b.2
    · have hTb : flipLit b true = (b.1, false) := Prod.ext rfl hb2
      have hFb : flipLit b false = (b.1, true) := by
        rcases b with ⟨vb, pb⟩; dsimp at hb2; subst hb2; rfl
      have hv1 : (b.1, true) ∈
          [flipLit b false, flipLit (p', true) sp, flipLit c sc, flipLit d sd] := by
        simp [hFb]
      have hv2 : (b.1, false) ∈
          [flipLit b true, flipLit (p', true) sp, flipLit c sc, flipLit d sd] := by
        simp [hTb]
      let r := rF.resolvent rT b.1
      refine ⟨[r, rF, rT], hp2.resolvent b.1 List.mem_cons_self
          (List.mem_cons_of_mem _ List.mem_cons_self)
          ((heqF.mem_iff _).1 hv1) ((heqT.mem_iff _).1 hv2), le_rfl,
        ⟨r, List.mem_cons_self, ?_⟩, fun e he l hl => ?_⟩
      · refine ClauseEquiv.trans ?_ (heqF.resolvent heqT)
        refine clauseEquiv_iff.2 fun l => ?_
        simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ⟨Or.inr (Or.inl rfl), (hne_b _ (by simpa using hbp.symm)).1⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), (hne_b _ (by simpa using hbc.symm)).1⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), (hne_b _ (by simpa using hbd.symm)).1⟩
        · rintro (⟨rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl | rfl, hne⟩)
          · exact absurd hFb hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hTb hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rcases Clause.mem_resolvent.1 hl with ⟨h, -⟩ | ⟨h, -⟩
          · exact hvF l h
          · exact hvT l h
        · exact hvF l hl
        · exact hvT l hl
    · have hTb : flipLit b true = (b.1, true) := Prod.ext rfl hb2
      have hFb : flipLit b false = (b.1, false) := by
        rcases b with ⟨vb, pb⟩; dsimp at hb2; subst hb2; rfl
      have hv1 : (b.1, true) ∈
          [flipLit b true, flipLit (p', true) sp, flipLit c sc, flipLit d sd] := by
        simp [hTb]
      have hv2 : (b.1, false) ∈
          [flipLit b false, flipLit (p', true) sp, flipLit c sc, flipLit d sd] := by
        simp [hFb]
      let r := rT.resolvent rF b.1
      refine ⟨[r, rF, rT], hp2.resolvent b.1 (List.mem_cons_of_mem _ List.mem_cons_self)
          List.mem_cons_self
          ((heqT.mem_iff _).1 hv1) ((heqF.mem_iff _).1 hv2), le_rfl,
        ⟨r, List.mem_cons_self, ?_⟩, fun e he l hl => ?_⟩
      · refine ClauseEquiv.trans ?_ (heqT.resolvent heqF)
        refine clauseEquiv_iff.2 fun l => ?_
        simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ⟨Or.inr (Or.inl rfl), (hne_b _ (by simpa using hbp.symm)).1⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), (hne_b _ (by simpa using hbc.symm)).1⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), (hne_b _ (by simpa using hbd.symm)).1⟩
        · rintro (⟨rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl | rfl, hne⟩)
          · exact absurd hTb hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hFb hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rcases Clause.mem_resolvent.1 hl with ⟨h, -⟩ | ⟨h, -⟩
          · exact hvT l h
          · exact hvF l h
        · exact hvF l hl
        · exact hvT l hl
  -- Fold over the 4 clauses of `xor3 (p', true) c d`.
  suffices ∀ cs : CNF V, (∀ cl ∈ cs, cl ∈ xor3 (p', true) c d) →
      ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ 3 * cs.length ∧
        (∀ cl ∈ cs, ∃ r ∈ ext ++ ls, ClauseEquiv cl r) ∧
        (∀ e ∈ ext, ∀ l ∈ e, ∃ f ∈ ls, ∃ s, (l.1, s) ∈ f) by
    obtain ⟨ext, hp', hlen, hcov, hv⟩ := this (xor3 (p', true) c d) (fun _ h => h)
    rw [length_xor3] at hlen
    exact ⟨ext, hp', hlen, hcov, hv⟩
  intro cs
  induction cs with
  | nil => intro _; exact ⟨[], hp, le_rfl, by simp, by simp⟩
  | cons cl cs ih =>
    intro hsub
    obtain ⟨ext, hext, hlen, hcov, hvars⟩ := ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
    obtain ⟨ext3, hp3, hlen3, ⟨r, hr, hreq⟩, hvars3⟩ := hone cl (hsub cl List.mem_cons_self)
      (ext ++ ls) hext (fun e he => List.mem_append_right _ he)
    refine ⟨ext3 ++ ext, by simpa only [List.append_assoc] using hp3, ?_, fun e he => ?_,
      fun e he => ?_⟩
    · rw [List.length_append, List.length_cons]; omega
    · rcases List.mem_cons.1 he with rfl | he'
      · exact ⟨r, by simpa only [List.append_assoc] using hr, hreq⟩
      · obtain ⟨d', hd', hde⟩ := hcov e he'
        exact ⟨d', List.mem_append_right _ hd' |> fun h => by
          simpa only [List.append_assoc] using h, hde⟩
    · rcases List.mem_append.1 he with he1 | he2
      · exact hvars3 e he1
      · exact hvars e he2

/-- **General Extended Resolution switching lemma (`≤ 48` lines, 4 fresh variables)**:
from `ERProof φ ls` containing `HasXor3 ls x y (p, true)` and `HasXor3 ls (p, true) z q`, given 4
fresh variables `(h₁, h₂, h₃, p')` absent from `φ`, `ls`, and `{a.1, b.1, c.1, d.1}`, derives
`HasXor3 (ext ++ ls) a b (p', true)` and `HasXor3 (ext ++ ls) (p', true) c d` in at most `48` ER
lines, with every new variable drawn from `{h₁, h₂, h₃, p'}`. -/
theorem switching_perm4_er {φ ls : CNF V} (hp : ERProof φ ls)
    {q x y z d a b c : Literal V} {p h₁ h₂ h₃ p' : V}
    (hperm : List.Perm [q, x, y, z] [d, a, b, c])
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h1p : h₁ ≠ p')
    (h23 : h₂ ≠ h₃) (h2p : h₂ ≠ p') (h3p : h₃ ≠ p')
    (hfresh_φ : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), v ∉ φ.vars)
    (hfresh_ls : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), ∀ cl ∈ ls, ∀ l ∈ cl, l.1 ≠ v)
    (hfresh_lits : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V),
      v ≠ a.1 ∧ v ≠ b.1 ∧ v ≠ c.1 ∧ v ≠ d.1)
    (hx1 : HasXor3 ls x y (p, true)) (hx2 : HasXor3 ls (p, true) z q) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ 48 ∧
      HasXor3 (ext ++ ls) a b (p', true) ∧
      HasXor3 (ext ++ ls) (p', true) c d ∧
      ∀ cl ∈ ext, ∀ l ∈ cl,
        l.1 ∈ ({h₁, h₂, h₃, p'} : Finset V) ∨ ∃ e ∈ ls, ∃ s, (l.1, s) ∈ e := by
  -- Step 1: derive `HasXor4` (≤ 8 resolution lines, no new variables).
  obtain ⟨ext1, hp1, hlen1, h4_qxyz, hv1⟩ := er_derive_xor4 hp hpx hpy hpz hpq hx1 hx2
  have h4_dabc : HasXor4 (ext1 ++ ls) d a b c := h4_qxyz.of_perm hperm
  -- Freshness survives `ext1` because `ext1` only uses variables already in `ls`.
  have hfresh1 : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), ∀ cl ∈ ext1 ++ ls, ∀ l ∈ cl, l.1 ≠ v := by
    intro v hv cl hcl l hl
    rcases List.mem_append.1 hcl with hcl1 | hcl2
    · obtain ⟨e, he, s, hls⟩ := hv1 cl hcl1 l hl
      exact hfresh_ls v hv e he (l.1, s) hls
    · exact hfresh_ls v hv cl hcl2 l hl
  -- Step 2: introduce `xor3 a b (p', true)` via `er_xor3_extension` (≤ 28 lines).
  have ha_ne : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), v ≠ a.1 := fun v hv => (hfresh_lits v hv).1
  have hb_ne : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), v ≠ b.1 := fun v hv => (hfresh_lits v hv).2.1
  obtain ⟨ext2, hp2, hlen2, hab_mem, hv2⟩ := er_xor3_extension hp1 a b h₁ h₂ h₃ p'
    (fun v hv => ⟨hfresh_φ v hv, hfresh1 v hv⟩)
    ⟨h12, h13, h1p, h23, h2p, h3p⟩
    (fun ha => ha_ne a.1 ha rfl)
    (fun hb => hb_ne b.1 hb rfl)
  -- Step 3: derive `HasXor3 _ (p', true) c d` (≤ 12 resolution lines).
  have h4_2 : HasXor4 (ext2 ++ (ext1 ++ ls)) d a b c :=
    fun cl hcl => let ⟨e, he, heq⟩ := h4_dabc cl hcl; ⟨e, List.mem_append_right _ he, heq⟩
  have h3_2 : HasXor3 (ext2 ++ (ext1 ++ ls)) a b (p', true) :=
    fun cl hcl => hab_mem cl hcl
  obtain ⟨ext3, hp3, hlen3, hcd_has, hv3⟩ := er_derive_xor3_from_xor4 hp2
    hab hac had (ha_ne p' (by simp)).symm hbc hbd (hb_ne p' (by simp)).symm h4_2 h3_2
  refine ⟨ext3 ++ ext2 ++ ext1, by simpa only [List.append_assoc] using hp3, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append]; omega
  · exact h3_2.mono fun e he => by simpa only [List.append_assoc] using List.mem_append_right _ he
  · simpa only [List.append_assoc] using hcd_has
  · intro cl hcl l hl
    have hcl_vars2 : ∀ cl ∈ ext2, ∀ l ∈ cl,
        l.1 ∈ ({h₁, h₂, h₃, p'} : Finset V) ∨ ∃ e ∈ ls, ∃ s, (l.1, s) ∈ e := by
      intro cl hcl l hl
      have hmem2 := hv2 cl hcl l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h | h | h | h | hya | hzb
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · right
        obtain ⟨e, he, heq⟩ := hx1 [x, y, (p, false)] (by simp [xor3_eq, Std.Sat.Literal.negate])
        obtain ⟨e', he', heq'⟩ := hx2 [(p, true), z, q.negate] (by simp [xor3_eq])
        obtain ⟨e0, he0, heq0⟩ := hx2 [(p, true), z.negate, q] (by simp [xor3_eq])
        have ha_mem : a ∈ [q, x, y, z] := hperm.mem_iff.2 (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
        rcases ha_mem with hq' | hx' | hy' | hz'
        · exact ⟨e0, he0, q.2, by rw [hya, hq']; exact (heq0.mem_iff q).1 (by simp)⟩
        · exact ⟨e, he, x.2, by rw [hya, hx']; exact (heq.mem_iff x).1 (by simp)⟩
        · exact ⟨e, he, y.2, by rw [hya, hy']; exact (heq.mem_iff y).1 (by simp)⟩
        · exact ⟨e', he', z.2, by rw [hya, hz']; exact (heq'.mem_iff z).1 (by simp)⟩
      · right
        obtain ⟨e, he, heq⟩ := hx1 [x, y, (p, false)] (by simp [xor3_eq, Std.Sat.Literal.negate])
        obtain ⟨e', he', heq'⟩ := hx2 [(p, true), z, q.negate] (by simp [xor3_eq])
        obtain ⟨e0, he0, heq0⟩ := hx2 [(p, true), z.negate, q] (by simp [xor3_eq])
        have hb_mem : b ∈ [q, x, y, z] := hperm.mem_iff.2 (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
        rcases hb_mem with hq' | hx' | hy' | hz'
        · exact ⟨e0, he0, q.2, by rw [hzb, hq']; exact (heq0.mem_iff q).1 (by simp)⟩
        · exact ⟨e, he, x.2, by rw [hzb, hx']; exact (heq.mem_iff x).1 (by simp)⟩
        · exact ⟨e, he, y.2, by rw [hzb, hy']; exact (heq.mem_iff y).1 (by simp)⟩
        · exact ⟨e', he', z.2, by rw [hzb, hz']; exact (heq'.mem_iff z).1 (by simp)⟩
    simp only [List.mem_append] at hcl
    rcases hcl with (hcl3 | hcl2) | hcl1
    · obtain ⟨f, hf, s, hls⟩ := hv3 cl hcl3 l hl
      rcases List.mem_append.1 hf with hf2 | hf1
      · exact hcl_vars2 f hf2 (l.1, s) hls
      · rcases List.mem_append.1 hf1 with hf1a | hf1b
        · exact Or.inr (hv1 f hf1a (l.1, s) hls)
        · exact Or.inr ⟨f, hf1b, s, hls⟩
    · exact hcl_vars2 cl hcl2 l hl
    · exact Or.inr (hv1 cl hcl1 l hl)

/-- **Lemma (`\label{switchingER}`, Section *Sorting and Upper Bounds*, lines 997–1003)**:
Given `ERProof φ ls` containing `xor3 x y (p, true)` and `xor3 (p, true) z q` (with distinct
variables `x.1, y.1, z.1, q.1, p`), introducing fresh extension variables derives (up to
`ClauseEquiv`) all clauses of `xor3 y z (p', true)` and `xor3 (p', true) x q` in at most `48`
Extended Resolution steps. -/
theorem lemma_switchingER {φ ls : CNF V} (hp : ERProof φ ls)
    {x y z q : Literal V} {p h₁ h₂ h₃ p' : V}
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hyz : y.1 ≠ z.1) (hyx : y.1 ≠ x.1) (hyq : y.1 ≠ q.1)
    (hzx : z.1 ≠ x.1) (hzq : z.1 ≠ q.1)
    (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h1p : h₁ ≠ p')
    (h23 : h₂ ≠ h₃) (h2p : h₂ ≠ p') (h3p : h₃ ≠ p')
    (hfresh_φ : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), v ∉ φ.vars)
    (hfresh_ls : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V), ∀ cl ∈ ls, ∀ l ∈ cl, l.1 ≠ v)
    (hfresh_lits : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset V),
      v ≠ x.1 ∧ v ≠ y.1 ∧ v ≠ z.1 ∧ v ≠ q.1)
    (hx1 : HasXor3 ls x y (p, true)) (hx2 : HasXor3 ls (p, true) z q) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ 48 ∧
      HasXor3 (ext ++ ls) y z (p', true) ∧
      HasXor3 (ext ++ ls) (p', true) x q := by
  have hperm : List.Perm [q, x, y, z] [q, y, z, x] :=
    List.Perm.cons q ((List.Perm.swap y x [z]).trans (List.Perm.cons y (List.Perm.swap z x [])))
  obtain ⟨ext, hpe, hlen, ha, hb, -⟩ := switching_perm4_er hp hperm hpx hpy hpz hpq
    hyz hyx hyq hzx hzq h12 h13 h1p h23 h2p h3p hfresh_φ hfresh_ls
    (fun v hv => ⟨(hfresh_lits v hv).2.1, (hfresh_lits v hv).2.2.1,
      (hfresh_lits v hv).1, (hfresh_lits v hv).2.2.2⟩) hx1 hx2
  exact ⟨ext, hpe, hlen, ha, hb⟩

end ERSwitching

end Papers.arxiv_2402_00542
