module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.WeakExpander
public import Papers.arxiv_2403_02275.FormulaAssignment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Live and Forced Formulas over Weakly Expanding Linear Systems

Formalizes Section 3.3 and Section 5 of S. Gryaznov and N. Talebanfard, *Bounded-Depth Frege Lower
Bounds for Random 3-CNFs via Deterministic Restrictions* (`arXiv:2403.02275`,
`new1.tex:291-334, 622-658`):

* Partial variable assignments `VarAssign V` and restricted linear systems
  `LinearSystem.restrictOnV` (`L|_ρ`).
* **Definition (Live and forced formulas, `new1.tex:299-301`)**: `LinearSystem.IsForced` and
  `LinearSystem.IsLive`.
* **Proposition 17 (`proposition new axioms`, `new1.tex:305-307`)**:
  `semantic_derivation_of_isForced`.
* **Lemma 18 (`lm:sat remains sat`, `new1.tex:311-313, 626-633`)**: `sat_remains_sat`, via the
  finite `𝔽₂` linear-system Farkas lemma.
* **Corollary 31 (`lm:unsat implies forced`, `new1.tex:637-639`)**: `isForced_of_unsat_small`.
* **Lemma 19 (`lm:forced remains forced`, `new1.tex:317-323, 643-650`)**: `isForced_restrictOnV`
  and `isForced_restrict_formulaAssignment`.
* **Lemma 20 (`lm:how forcedness propagates`, `new1.tex:327-333, 652-657`)**: `isForced_neg_iff`
  and `isForced_false_of_mem_disj`.
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib Cslib.Logic.PL Finset FormulaAssignment

/-! ### Partial variable assignments `VarAssign` -/

/-- A finite partial variable assignment `ρ` with domain `dom` and values `val`. -/
@[ext]
structure VarAssign (V : Type*) where
  /-- Assigned variables `dom(ρ)`. -/
  dom : Finset V
  /-- Assigned truth value on `dom(ρ)` (arbitrary outside `dom(ρ)`). -/
  val : V → Bool

namespace VarAssign

variable {V : Type*}

/-- Empty variable assignment. -/
@[expose] def empty : VarAssign V := ⟨∅, fun _ => false⟩

/-- Patch a total assignment `x` by overwriting `ρ.dom` with `ρ.val`. -/
@[expose] def patch [DecidableEq V] (ρ : VarAssign V) (x : V → Bool) : V → Bool :=
  fun v => if v ∈ ρ.dom then ρ.val v else x v

@[simp] theorem patch_of_mem [DecidableEq V] {ρ : VarAssign V} {x : V → Bool} {v : V}
    (hv : v ∈ ρ.dom) : ρ.patch x v = ρ.val v := by simp [patch, hv]

@[simp] theorem patch_of_notMem [DecidableEq V] {ρ : VarAssign V} {x : V → Bool} {v : V}
    (hv : v ∉ ρ.dom) : ρ.patch x v = x v := by simp [patch, hv]

/-- A total assignment `x` agrees with `ρ` on `ρ.dom`. -/
@[expose] def Agrees (ρ : VarAssign V) (x : V → Bool) : Prop :=
  ∀ v ∈ ρ.dom, x v = ρ.val v

theorem agrees_patch [DecidableEq V] (ρ : VarAssign V) (x : V → Bool) :
    ρ.Agrees (ρ.patch x) := fun v hv => by simp [patch, hv]

theorem patch_eq_self [DecidableEq V] {ρ : VarAssign V} {x : V → Bool} (h : ρ.Agrees x) :
    ρ.patch x = x := by
  funext v
  by_cases hv : v ∈ ρ.dom
  · simp [patch, hv, h v hv]
  · simp [patch, hv]

/-- `ρ₂` extends `ρ₁`: `ρ₁.dom ⊆ ρ₂.dom` and they agree on `ρ₁.dom`. -/
@[expose] def Extends (ρ₂ ρ₁ : VarAssign V) : Prop :=
  ρ₁.dom ⊆ ρ₂.dom ∧ ∀ v ∈ ρ₁.dom, ρ₂.val v = ρ₁.val v

theorem extends_refl (ρ : VarAssign V) : ρ.Extends ρ :=
  ⟨Subset.rfl, fun _ _ => rfl⟩

theorem extends_trans {ρ₁ ρ₂ ρ₃ : VarAssign V} (h₃₂ : ρ₃.Extends ρ₂) (h₂₁ : ρ₂.Extends ρ₁) :
    ρ₃.Extends ρ₁ :=
  ⟨h₂₁.1.trans h₃₂.1, fun v hv => (h₃₂.2 v (h₂₁.1 hv)).trans (h₂₁.2 v hv)⟩

theorem extends_empty (ρ : VarAssign V) : ρ.Extends empty :=
  ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- Extend `ρ₁` by `ρ₂` (keeping `ρ₁`'s values on `ρ₁.dom`). -/
@[expose] def union [DecidableEq V] (ρ₁ ρ₂ : VarAssign V) : VarAssign V :=
  ⟨ρ₁.dom ∪ ρ₂.dom, fun v => if v ∈ ρ₁.dom then ρ₁.val v else ρ₂.val v⟩

theorem extends_union_left [DecidableEq V] (ρ₁ ρ₂ : VarAssign V) :
    (ρ₁.union ρ₂).Extends ρ₁ :=
  ⟨Finset.subset_union_left, fun v hv => by simp [union, hv]⟩

theorem patch_union [DecidableEq V] (ρ₁ ρ₂ : VarAssign V) (x : V → Bool) :
    (ρ₁.union ρ₂).patch x = ρ₁.patch (ρ₂.patch x) := by
  funext v
  by_cases h1 : v ∈ ρ₁.dom
  · simp [patch, union, h1]
  · by_cases h2 : v ∈ ρ₂.dom <;> simp [patch, union, h1, h2]

/-- Graph of `ρ` as a finite set of `(variable, value)` pairs. -/
@[expose] def toPairs [DecidableEq V] (ρ : VarAssign V) : Finset (V × Bool) :=
  ρ.dom.image fun v => (v, ρ.val v)

theorem toPairs_functional [DecidableEq V] (ρ : VarAssign V) :
    ∀ v a b, (v, a) ∈ ρ.toPairs → (v, b) ∈ ρ.toPairs → a = b := by
  intro v a b ha hb
  obtain ⟨v₁, -, heq₁⟩ := Finset.mem_image.1 ha
  obtain ⟨v₂, -, heq₂⟩ := Finset.mem_image.1 hb
  simp only [Prod.mk.injEq] at heq₁ heq₂
  rw [← heq₁.2, ← heq₂.2, heq₁.1, heq₂.1]

/-- View `ρ` as a `FormulaAssignment V`. -/
@[expose] def toFormulaAssignment [DecidableEq V] (ρ : VarAssign V) : FormulaAssignment V :=
  FormulaAssignment.ofVarPairs ρ.toPairs ρ.toPairs_functional

/-- `ρ.toFormulaAssignment` equals `ofVarPairs ρ.toPairs ρ.toPairs_functional`. -/
theorem toFormulaAssignment_eq [DecidableEq V] (ρ : VarAssign V) :
    ρ.toFormulaAssignment = FormulaAssignment.ofVarPairs ρ.toPairs ρ.toPairs_functional := rfl

/-- Apply variable restriction `ρ` to a merged formula `C`. -/
@[expose] noncomputable def restrictFormula [DecidableEq V] (ρ : VarAssign V)
    (C : MFormula V) : MFormula V :=
  FormulaAssignment.restrict ρ.toFormulaAssignment C

/-- `ρ.restrictFormula C` equals `FormulaAssignment.restrict ρ.toFormulaAssignment C`. -/
theorem restrictFormula_eq [DecidableEq V] (ρ : VarAssign V) (C : MFormula V) :
    ρ.restrictFormula C = FormulaAssignment.restrict ρ.toFormulaAssignment C := rfl

theorem restrictFormula_empty [DecidableEq V] {C : MFormula V} (hC : C.IsNormal) :
    empty.restrictFormula C = C := by
  classical
  match C with
  | .const b => exact restrict_const _ b
  | .var v =>
    apply restrict_var_of_notMem
    intro b hmem
    rw [toFormulaAssignment, mem_ofVarPairs_pairs] at hmem
    obtain ⟨_, _, hpair, _⟩ := hmem
    simp [toPairs, empty] at hpair
  | .neg a =>
    rw [restrictFormula, restrict_neg]
    have ha := restrictFormula_empty hC.neg_left
    rw [restrictFormula] at ha
    rw [ha]
    have hnc := hC.neg_not_const
    cases a <;> simp at hnc ⊢
  | .disj cs =>
    rw [restrictFormula, restrict_disj_eq]
    have hall : ∀ c ∈ cs, restrict empty.toFormulaAssignment c = c := fun c hc =>
      restrictFormula_empty (hC.disj_mem hc).1
    have himg : cs.toFinset.image (restrict empty.toFormulaAssignment) = cs.toFinset := by
      ext x; simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩; rwa [hall c hc]
      · intro hx; exact ⟨x, hx, hall x hx⟩
    have hbi : cs.toFinset.biUnion MFormula.disjuncts =
        ({MFormula.disj cs} : Finset _).biUnion MFormula.disjuncts := by
      ext u; simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_singleton,
        exists_eq_left, MFormula.disjuncts_disj]
      constructor
      · rintro ⟨c, hc, huc⟩
        have hat := (hC.disj_mem hc).2
        cases c with
        | const _ | disj _ => simp at hat
        | var _ | neg _ =>
          simp only [MFormula.disjuncts_var, MFormula.disjuncts_neg, Finset.mem_singleton] at huc
          exact huc ▸ hc
      · intro hu
        refine ⟨u, hu, ?_⟩
        have hat := (hC.disj_mem hu).2
        cases u with
        | const _ | disj _ => simp at hat
        | var _ | neg _ => simp
    have hmk : MFormula.mkOr (cs.toFinset.image (restrict empty.toFormulaAssignment)) =
      .disj cs := by
      rw [himg, MFormula.mkOr_eq_of_biUnion_eq hbi, MFormula.mkOr_singleton hC]
    rw [hmk]
    dsimp only [applyWeakening]
    have hnowk : ¬ ∃ ds, (MFormula.disj ds, true) ∈ empty.toFormulaAssignment.pairs ∧
        ds.toFinset ⊆ cs.toFinset := by
      rintro ⟨ds, hds, -⟩
      rw [toFormulaAssignment, mem_ofVarPairs_pairs] at hds
      obtain ⟨_, _, _, heq⟩ := hds
      cases (Prod.mk.inj heq).1
    simp only [hnowk, ↓reduceIte]
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf; omega

/-- Restricting by `ρ` eliminates every variable in `ρ.dom`. -/
theorem vars_restrictFormula_subset [DecidableEq V] (ρ : VarAssign V) (C : MFormula V) :
    (ρ.restrictFormula C).vars ⊆ C.vars \ ρ.dom := by
  match C with
  | .const b =>
    rw [restrictFormula, restrict_const]; simp
  | .var v =>
    by_cases hv : v ∈ ρ.dom
    · have hmem : (MFormula.var v, ρ.val v) ∈ ρ.toFormulaAssignment.pairs :=
        Finset.mem_image.2 ⟨(v, ρ.val v), Finset.mem_image.2 ⟨v, hv, rfl⟩, rfl⟩
      rw [restrictFormula, restrict_var_of_mem _ hmem]; simp
    · have hnot : ∀ b, (MFormula.var v, b) ∉ ρ.toFormulaAssignment.pairs := by
        intro b hmem
        obtain ⟨⟨u, b'⟩, hub, heq⟩ := Finset.mem_image.1 hmem
        obtain ⟨w, hw, heq'⟩ := Finset.mem_image.1 hub
        simp only [Prod.mk.injEq, MFormula.var.injEq] at heq heq'
        exact hv (heq'.1.trans heq.1 ▸ hw)
      rw [restrictFormula, restrict_var_of_notMem _ hnot]
      intro u hu
      simp only [MFormula.vars_var, Finset.mem_singleton] at hu; subst hu
      rw [MFormula.vars_var]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_singleton_self _, hv⟩
  | .neg a =>
    rw [restrictFormula, restrict_neg, MFormula.vars_mkNeg, MFormula.vars_neg]
    exact vars_restrictFormula_subset ρ a
  | .disj cs =>
    rw [restrictFormula, restrict_disj_eq]
    have hnodisj : ∀ ds, (MFormula.disj ds, true) ∉ ρ.toFormulaAssignment.pairs := by
      intro ds hmem
      obtain ⟨⟨v, b⟩, -, heq⟩ := Finset.mem_image.1 hmem; simp at heq
    have hc'_vars : (MFormula.mkOr (cs.toFinset.image (restrict ρ.toFormulaAssignment))).vars ⊆
        (MFormula.disj cs).vars \ ρ.dom := by
      refine (MFormula.vars_mkOr_subset _).trans ?_
      intro v hv
      obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      have hsub := vars_restrictFormula_subset ρ c hvs
      rw [Finset.mem_sdiff] at hsub ⊢
      exact ⟨MFormula.mem_vars_disj.2 ⟨c, List.mem_toFinset.1 hc, hsub.1⟩, hsub.2⟩
    generalize MFormula.mkOr (cs.toFinset.image (restrict ρ.toFormulaAssignment)) = c' at hc'_vars ⊢
    cases c' with
    | const _ | var _ | neg _ => exact hc'_vars
    | disj us =>
      dsimp only [applyWeakening]
      have hnowk : ¬ ∃ ds, (MFormula.disj ds, true) ∈ ρ.toFormulaAssignment.pairs ∧
          ds.toFinset ⊆ us.toFinset := by
        rintro ⟨ds, hds, -⟩; exact hnodisj ds hds
      simp only [hnowk, ↓reduceIte]
      exact hc'_vars
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- Evaluating `ρ.restrictFormula C` at `x` equals evaluating `C` at `ρ.patch x`. -/
theorem eval_restrictFormula [DecidableEq V] (ρ : VarAssign V) (C : MFormula V) (x : V → Bool) :
    (ρ.restrictFormula C).eval x = C.eval (ρ.patch x) := by
  have h1 : (ρ.restrictFormula C).eval x = (ρ.restrictFormula C).eval (ρ.patch x) := by
    apply MFormula.eval_congr
    intro v hv
    have hvnot : v ∉ ρ.dom := (Finset.mem_sdiff.1 (vars_restrictFormula_subset ρ C hv)).2
    simp [patch, hvnot]
  rw [h1]
  apply eval_restrict_of_eval_axiomSet
  intro A hA
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
  obtain ⟨⟨v, b⟩, hvb, heq⟩ := Finset.mem_image.1 hp
  obtain ⟨u, hu, heq'⟩ := Finset.mem_image.1 hvb
  simp only [Prod.mk.injEq] at heq'
  rcases heq' with ⟨rfl, rfl⟩
  rw [← heq]
  rw [eval_signedFormula]
  simp [patch, hu]

/-- Any normal formula with empty variable set is a Boolean constant. -/
theorem eq_const_of_vars_eq_empty [DecidableEq V] {E : MFormula V} (hE : E.IsNormal)
    (hvars : E.vars = ∅) (x : V → Bool) : E = .const (E.eval x) := by
  cases E with
  | const b => simp
  | var v => simp at hvars
  | neg a =>
    have ha_vars : a.vars = ∅ := by simpa using hvars
    have ha_eq := eq_const_of_vars_eq_empty hE.neg_left ha_vars x
    have := hE.neg_not_const; rw [ha_eq] at this; simp at this
  | disj cs =>
    have hlen := hE.disj_len
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      have hc_vars : c.vars = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hv
        have : v ∈ (MFormula.disj (c :: rest)).vars :=
          MFormula.mem_vars_disj.2 ⟨c, List.mem_cons_self, hv⟩
        rw [hvars] at this; exact Finset.notMem_empty _ this
      have hc_eq := eq_const_of_vars_eq_empty (hE.disj_mem List.mem_cons_self).1 hc_vars x
      have hat := (hE.disj_mem List.mem_cons_self).2
      rw [hc_eq] at hat; simp at hat

/-- If `C.vars ⊆ ρ.dom`, then `ρ.restrictFormula C = const (C.eval ρ.val)`. -/
theorem restrictFormula_eq_const_of_vars_subset [DecidableEq V] (ρ : VarAssign V) {C : MFormula V}
    (hsub : C.vars ⊆ ρ.dom) :
    ρ.restrictFormula C = .const (C.eval ρ.val) := by
  have hvars : (ρ.restrictFormula C).vars = ∅ :=
    Finset.subset_empty.1 ((vars_restrictFormula_subset ρ C).trans
      (Finset.sdiff_eq_empty_iff_subset.2 hsub).subset)
  have heq : ρ.restrictFormula C = .const ((ρ.restrictFormula C).eval ρ.val) :=
    eq_const_of_vars_eq_empty (isNormal_restrict _ C) hvars ρ.val
  rw [eval_restrictFormula] at heq
  have hcongr : C.eval (ρ.patch ρ.val) = C.eval ρ.val :=
    MFormula.eval_congr fun v hv => by simp [patch, hsub hv]
  rwa [hcongr] at heq

/-- Applying an extending variable assignment `ρ₂` after `ρ₁` equals applying `ρ₂` directly. -/
theorem restrictFormula_restrictFormula_of_extends [DecidableEq V] {ρ₁ ρ₂ : VarAssign V}
    (hext : ρ₂.Extends ρ₁) {C : MFormula V} (hC : C.IsNormal) :
    ρ₂.restrictFormula (ρ₁.restrictFormula C) = ρ₂.restrictFormula C := by
  match C with
  | .const b => simp [restrictFormula, restrict_const]
  | .var v =>
    by_cases h1 : v ∈ ρ₁.dom
    · have h2 : v ∈ ρ₂.dom := hext.1 h1
      have hm1 : (MFormula.var v, ρ₁.val v) ∈ ρ₁.toFormulaAssignment.pairs :=
        Finset.mem_image.2 ⟨(v, ρ₁.val v), Finset.mem_image.2 ⟨v, h1, rfl⟩, rfl⟩
      have hm2 : (MFormula.var v, ρ₂.val v) ∈ ρ₂.toFormulaAssignment.pairs :=
        Finset.mem_image.2 ⟨(v, ρ₂.val v), Finset.mem_image.2 ⟨v, h2, rfl⟩, rfl⟩
      simp only [restrictFormula, restrict_var_of_mem _ hm1, restrict_var_of_mem _ hm2,
        restrict_const, hext.2 v h1]
    · have hnot1 : ∀ b, (MFormula.var v, b) ∉ ρ₁.toFormulaAssignment.pairs := by
        intro b hm
        obtain ⟨⟨u, b'⟩, hub, heq⟩ := Finset.mem_image.1 hm
        obtain ⟨w, hw, heq'⟩ := Finset.mem_image.1 hub
        simp only [Prod.mk.injEq, MFormula.var.injEq] at heq heq'
        exact h1 (heq'.1.trans heq.1 ▸ hw)
      simp only [restrictFormula, restrict_var_of_notMem _ hnot1]
  | .neg a =>
    simp only [restrictFormula, restrict_neg, restrict_mkNeg]
    exact congrArg MFormula.mkNeg (restrictFormula_restrictFormula_of_extends hext hC.neg_left)
  | .disj cs =>
    have hnodisj : ∀ (ρ : VarAssign V) ds, (MFormula.disj ds,
      true) ∉ ρ.toFormulaAssignment.pairs := by
      intro ρ ds hmem
      obtain ⟨⟨v, b⟩, -, heq⟩ := Finset.mem_image.1 hmem; simp at heq
    have hdisj_var : ∀ (ρ : VarAssign V) (ls : List (MFormula V)),
        ρ.restrictFormula (.disj ls) = MFormula.mkOr (ls.toFinset.image ρ.restrictFormula) := by
      intro ρ ls
      rw [restrictFormula, restrict_disj_eq]
      change applyWeakening ρ.toFormulaAssignment
        (MFormula.mkOr (ls.toFinset.image ρ.restrictFormula)) = _
      generalize MFormula.mkOr (ls.toFinset.image ρ.restrictFormula) = c'
      cases c' with
      | const _ | var _ | neg _ => rfl
      | disj us =>
        dsimp only [applyWeakening]
        have hnowk : ¬ ∃ ds, (MFormula.disj ds, true) ∈ ρ.toFormulaAssignment.pairs ∧
            ds.toFinset ⊆ us.toFinset := by
          rintro ⟨ds, hds, -⟩; exact hnodisj ρ ds hds
        simp only [hnowk, ↓reduceIte]
    rw [hdisj_var ρ₁ cs, hdisj_var ρ₂ cs]
    have hnorm1 : ∀ s ∈ cs.toFinset.image ρ₁.restrictFormula, s.IsNormal := by
      intro s hs; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ c
    rw [restrictFormula, restrict_mkOr ρ₂.toFormulaAssignment hnorm1]
    have himg : (cs.toFinset.image ρ₁.restrictFormula).image (restrict ρ₂.toFormulaAssignment) =
        cs.toFinset.image ρ₂.restrictFormula := by
      ext x; simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨c, hc1, rfl⟩, rfl⟩
        exact ⟨c, hc1, (restrictFormula_restrictFormula_of_extends hext (hC.disj_mem hc1).1).symm⟩
      · rintro ⟨c, hc2, rfl⟩
        exact ⟨ρ₁.restrictFormula c, ⟨c, hc2, rfl⟩,
          restrictFormula_restrictFormula_of_extends hext (hC.disj_mem hc2).1⟩
    rw [himg]
    have hnorm2 : ∀ s ∈ cs.toFinset.image ρ₂.restrictFormula, s.IsNormal := by
      intro s hs; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ c
    have hfix : ∀ u ∈ (MFormula.mkOr (cs.toFinset.image ρ₂.restrictFormula)).disjuncts,
        u ≠ .const true → restrict ρ₂.toFormulaAssignment u = u := by
      intro u hu hne
      by_cases ht : MFormula.const true ∈
          (cs.toFinset.image ρ₂.restrictFormula).biUnion MFormula.disjuncts
      · have h1 : MFormula.mkOr (cs.toFinset.image ρ₂.restrictFormula) = .const true :=
          MFormula.mkOr_eq_const_true ht
        rw [h1, MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; exact absurd hu hne
      · rw [MFormula.disjuncts_mkOr_of_not_mem hnorm2 ht] at hu
        obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
        exact restrict_disjunct_fixed _ hus hne
    rcases restrict_eq_self_or_weakening_of_disjuncts_fixed ρ₂.toFormulaAssignment
        (MFormula.isNormal_mkOr hnorm2) hfix with heq | ⟨-, ds, -, hds, -⟩
    · exact heq
    · exact absurd hds (hnodisj ρ₂ ds)
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc1
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem hc2
    simp_wf; omega

end VarAssign

/-! ### Restricted linear systems `L|_ρ` (`new1.tex:295`) -/

section RestrictedLinearSystem

variable {L V : Type*}

/-- `ρ` does not falsify any equation of `S` whose variables are completely assigned by `ρ`. -/
@[expose] def LinearSystem.DoesNotFalsify (S : LinearSystem L V) (ρ : VarAssign V) : Prop :=
  ∀ i : L, (S.eqs i).vars ⊆ ρ.dom → parityOn (S.eqs i).vars ρ.val = (S.eqs i).rhs

/-- The linear system `L|_ρ` over the same variable type `V`, retaining all equations not
completely assigned by `ρ` (i.e., `leftRemaining ρ.dom`) and plugging `ρ` into their RHSs. -/
@[expose] noncomputable def LinearSystem.restrictOnV [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V) :
    LinearSystem {i : L // i ∈ S.incidenceGraph.leftRemaining ρ.dom} V where
  eqs i :=
    ⟨(S.eqs i.1).vars \ ρ.dom,
      xor (S.eqs i.1).rhs (parityOn ((S.eqs i.1).vars ∩ ρ.dom) ρ.val)⟩

private theorem parityOn_sdiff_inter [DecidableEq V] (A D : Finset V) (ρ : VarAssign V)
    (x : V → Bool) (hD : D = ρ.dom) :
    parityOn A (ρ.patch x) = xor (parityOn (A \ D) x) (parityOn (A ∩ D) ρ.val) := by
  subst hD
  have hdisj : Disjoint (A \ ρ.dom) (A ∩ ρ.dom) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 hv1).2 (Finset.mem_inter.1 hv2).2
  have hunion : A = (A \ ρ.dom) ∪ (A ∩ ρ.dom) := (Finset.sdiff_union_inter A ρ.dom).symm
  conv_lhs => rw [hunion]
  rw [parityOn_union hdisj]
  congr 1
  · apply parityOn_congr
    intro v hv
    simp [VarAssign.patch, (Finset.mem_sdiff.1 hv).2]
  · apply parityOn_congr
    intro v hv
    simp [VarAssign.patch, (Finset.mem_inter.1 hv).2]

/-- Satisfaction of a single equation in `S.restrictOnV ρ` equals satisfaction in `S` under
`ρ.patch x`. -/
theorem LinearSystem.eq_restrictOnV_iff [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V)
    (i : {i : L // i ∈ S.incidenceGraph.leftRemaining ρ.dom}) (x : V → Bool) :
    parityOn ((S.restrictOnV ρ).eqs i).vars x = ((S.restrictOnV ρ).eqs i).rhs ↔
      parityOn (S.eqs i.1).vars (ρ.patch x) = (S.eqs i.1).rhs := by
  simp only [LinearSystem.restrictOnV]
  rw [parityOn_sdiff_inter (S.eqs i.1).vars ρ.dom ρ x rfl]
  cases parityOn ((S.eqs i.1).vars \ ρ.dom) x <;>
    cases parityOn ((S.eqs i.1).vars ∩ ρ.dom) ρ.val <;>
    cases (S.eqs i.1).rhs <;> decide

/-- Satisfaction of a subsystem `I` of `S.restrictOnV ρ`. -/
theorem LinearSystem.satisfiesOn_restrictOnV_iff [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V)
    (I : Finset {i : L // i ∈ S.incidenceGraph.leftRemaining ρ.dom}) (x : V → Bool) :
    (S.restrictOnV ρ).SatisfiesOn I x ↔
      S.SatisfiesOn (I.map ⟨Subtype.val, Subtype.val_injective⟩) (ρ.patch x) := by
  simp only [LinearSystem.satisfiesOn_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact (S.eq_restrictOnV_iff ρ i x).1 (h i hi)
  · intro h i hi
    exact (S.eq_restrictOnV_iff ρ i x).2 (h i.1 ⟨i, hi, rfl⟩)

/-- Full satisfaction of `S.restrictOnV ρ` when `S.DoesNotFalsify ρ`. -/
theorem LinearSystem.satisfies_restrictOnV_iff [Fintype L] [DecidableEq V] [Fintype V]
    {S : LinearSystem L V} {ρ : VarAssign V} (hDNF : S.DoesNotFalsify ρ) (x : V → Bool) :
    (S.restrictOnV ρ).Satisfies x ↔ S.Satisfies (ρ.patch x) := by
  constructor
  · intro h i
    by_cases hrem : i ∈ S.incidenceGraph.leftRemaining ρ.dom
    · exact (S.eq_restrictOnV_iff ρ ⟨i, hrem⟩ x).1 (h ⟨i, hrem⟩)
    · have hsub : (S.eqs i).vars ⊆ ρ.dom := by
        intro v hv
        by_contra hvnot
        apply hrem
        rw [BipartiteRel.mem_leftRemaining]
        intro hsub'
        exact hvnot (hsub' (S.incidenceGraph.mem_neighbors.2 ⟨i, Finset.mem_singleton_self i, hv⟩))
      have hcongr : parityOn (S.eqs i).vars (ρ.patch x) = parityOn (S.eqs i).vars ρ.val :=
        parityOn_congr fun v hv => by simp [VarAssign.patch, hsub hv]
      rw [hcongr]
      exact hDNF i hsub
  · intro h i
    exact (S.eq_restrictOnV_iff ρ i x).2 (h i.1)

/-- Unsatisfiability transfers from `S` to `S.restrictOnV ρ` whenever `S.DoesNotFalsify ρ`. -/
theorem LinearSystem.unsat_restrictOnV [Fintype L] [DecidableEq V] [Fintype V]
    {S : LinearSystem L V} {ρ : VarAssign V} (hDNF : S.DoesNotFalsify ρ)
    (hunsat : ¬ S.IsSatisfiable) : ¬ (S.restrictOnV ρ).IsSatisfiable := by
  rintro ⟨x, hx⟩
  exact hunsat ⟨ρ.patch x, (S.satisfies_restrictOnV_iff hDNF x).1 hx⟩

/-- By Remark 33, if `ρ.dom = Ext_G(J)` with `|Ext_G(J)| ≤ c * r / 2` and `ρ.val` satisfies
`S^{Cl_G(J)}`, then `S.DoesNotFalsify ρ`. -/
theorem LinearSystem.doesNotFalsify_of_satisfiesOn_closure [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 1 ≤ r)
    {J : Finset V} (hExt : (#(S.incidenceGraph.extension r J) : ℝ) ≤ c * r / 2)
    {ρ : VarAssign V} (hdom : ρ.dom = S.incidenceGraph.extension r J)
    (hsat : S.SatisfiesOn (S.incidenceGraph.closure r J) ρ.val) :
    S.DoesNotFalsify ρ := by
  classical
  have := Fintype.ofFinite L
  intro i hsub
  have hi_cl : i ∈ S.incidenceGraph.closure r J := by
    have hrem := hS.leftRemaining_extension hc hr hExt
    by_contra hnot
    have hi_rem : i ∈ S.incidenceGraph.leftRemaining (S.incidenceGraph.extension r J) := by
      rw [hrem]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩
    rw [BipartiteRel.mem_leftRemaining] at hi_rem
    exact hi_rem fun v hv => by
      obtain ⟨j, hj, hadj⟩ := S.incidenceGraph.mem_neighbors.1 hv
      rw [Finset.mem_singleton.1 hj] at hadj
      exact hdom ▸ hsub hadj
  exact hsat i hi_cl

/-- Boundary in `S.restrictOnV ρ` is the image of boundary in
`S.incidenceGraph.deleteRight ρ.dom`. -/
theorem LinearSystem.boundary_restrictOnV [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V)
    (I : Finset {i : L // i ∈ S.incidenceGraph.leftRemaining ρ.dom}) :
    (S.restrictOnV ρ).incidenceGraph.boundary I =
      ((S.incidenceGraph.deleteRight ρ.dom).boundary I).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext v
  rw [BipartiteRel.mem_boundary, Finset.mem_map]
  constructor
  · rintro ⟨i, ⟨hiI, hvi⟩, huniq⟩
    rw [LinearSystem.incidenceGraph_adj, LinearSystem.restrictOnV, Finset.mem_sdiff] at hvi
    have hvr : v ∈ BipartiteRel.rightRemaining ρ.dom :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvi.2⟩
    refine ⟨⟨v, hvr⟩, ?_, rfl⟩
    rw [BipartiteRel.mem_boundary]
    refine ⟨i, ⟨hiI, hvi.1⟩, fun j ⟨hjI, hvj⟩ => huniq j ⟨hjI, ?_⟩⟩
    rw [LinearSystem.incidenceGraph_adj, LinearSystem.restrictOnV, Finset.mem_sdiff]
    exact ⟨hvj, hvi.2⟩
  · rintro ⟨⟨w, hwr⟩, hbd, rfl⟩
    have hwnot : w ∉ ρ.dom := (Finset.mem_sdiff.1 hwr).2
    rw [BipartiteRel.mem_boundary] at hbd
    obtain ⟨i, ⟨hiI, hwi⟩, huniq⟩ := hbd
    refine ⟨i, ⟨hiI, ?_⟩, fun j ⟨hjI, hwj⟩ => ?_⟩
    · rw [LinearSystem.incidenceGraph_adj, LinearSystem.restrictOnV, Finset.mem_sdiff]
      exact ⟨hwi, hwnot⟩
    · rw [LinearSystem.incidenceGraph_adj, LinearSystem.restrictOnV, Finset.mem_sdiff] at hwj
      exact huniq j ⟨hjI, hwj.1⟩

/-- Neighbors in `S.restrictOnV ρ` equal the image of neighbors in `deleteRight ρ.dom`. -/
theorem LinearSystem.neighbors_restrictOnV [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V)
    (I : Finset {i : L // i ∈ S.incidenceGraph.leftRemaining ρ.dom}) :
    (S.restrictOnV ρ).incidenceGraph.neighbors I =
      ((S.incidenceGraph.deleteRight ρ.dom).neighbors I).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext v
  rw [BipartiteRel.mem_neighbors, Finset.mem_map]
  constructor
  · rintro ⟨i, hiI, hvi⟩
    rw [LinearSystem.incidenceGraph_adj, LinearSystem.restrictOnV, Finset.mem_sdiff] at hvi
    have hvr : v ∈ BipartiteRel.rightRemaining ρ.dom :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvi.2⟩
    refine ⟨⟨v, hvr⟩, ?_, rfl⟩
    rw [BipartiteRel.mem_neighbors]
    exact ⟨i, hiI, hvi.1⟩
  · rintro ⟨⟨w, hwr⟩, hnb, rfl⟩
    have hwnot : w ∉ ρ.dom := (Finset.mem_sdiff.1 hwr).2
    rw [BipartiteRel.mem_neighbors] at hnb
    obtain ⟨i, hiI, hwi⟩ := hnb
    refine ⟨i, hiI, ?_⟩
    rw [LinearSystem.incidenceGraph_adj, LinearSystem.restrictOnV, Finset.mem_sdiff]
    exact ⟨hwi, hwnot⟩

/-- `S.restrictOnV ρ` is an `(r, Δ, c)`-weak expander iff `deleteRight ρ.dom` is! -/
theorem LinearSystem.isWeaklyExpanding_restrictOnV_iff [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V) (r : ℝ) (Δ : ℕ) (c : ℝ) :
    (S.restrictOnV ρ).IsWeaklyExpanding r Δ c ↔
      (S.incidenceGraph.deleteRight ρ.dom).IsWeakExpander r Δ c := by
  have hcard_n : ∀ I, #((S.restrictOnV ρ).incidenceGraph.neighbors I) =
      #((S.incidenceGraph.deleteRight ρ.dom).neighbors I) := fun I => by
    rw [S.neighbors_restrictOnV ρ I, Finset.card_map]
  have hcard_b : ∀ I, #((S.restrictOnV ρ).incidenceGraph.boundary I) =
      #((S.incidenceGraph.deleteRight ρ.dom).boundary I) := fun I => by
    rw [S.boundary_restrictOnV ρ I, Finset.card_map]
  rw [LinearSystem.isWeaklyExpanding_iff]
  exact BipartiteRel.isWeakExpander_iff_of_card_eq hcard_n hcard_b

/-- Closure in `S.restrictOnV ρ` matches closure in `S.incidenceGraph.deleteRight ρ.dom` for any
`J ⊆ V \ ρ.dom` (and in general for the restriction of `J` to `V \ ρ.dom`). -/
theorem LinearSystem.closure_restrictOnV_eq [Fintype L] [DecidableEq V] [Fintype V]
    (S : LinearSystem L V) (ρ : VarAssign V) (r : ℝ) (J : Finset V) :
    (S.restrictOnV ρ).incidenceGraph.closure r J =
      (S.incidenceGraph.deleteRight ρ.dom).closure r
        (J.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)) := by
  classical
  apply BipartiteRel.closure_eq_of_isContained_iff
  intro I
  simp only [BipartiteRel.isContained_iff, S.boundary_restrictOnV ρ I]
  refine and_congr Iff.rfl ⟨fun h w hw => ?_, fun h v hv => ?_⟩
  · exact Finset.mem_preimage.2 (h (Finset.mem_map.2 ⟨w, hw, rfl⟩))
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    exact Finset.mem_preimage.1 (h hw)

end RestrictedLinearSystem

/-! ### Live and forced formulas (`new1.tex:299-301`) and Proposition 17 -/

section LiveForcedDefs

variable {L V : Type*}

/-- A formula `C` is **forced to `α` w.r.t. `S`** (`new1.tex:300-301`) if `C` evaluates to `α` on
every solution of `S^{Cl_r(vars C)}`. -/
@[expose] def LinearSystem.IsForced [Finite L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (C : MFormula V) (α : Bool) : Prop :=
  ∀ x : V → Bool, S.SatisfiesOn (S.incidenceGraph.closure r C.vars) x → C.eval x = α

/-- Characterization of `LinearSystem.IsForced`. -/
theorem LinearSystem.isForced_iff [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r : ℝ} {C : MFormula V} {α : Bool} :
    S.IsForced r C α ↔
      ∀ x : V → Bool, S.SatisfiesOn (S.incidenceGraph.closure r C.vars) x → C.eval x = α := Iff.rfl

/-- A formula `C` is **live w.r.t. `S`** (`new1.tex:300`) if it is forced to neither `false` nor
`true` on the solution set of `S^{Cl_r(vars C)}`. -/
@[expose] def LinearSystem.IsLive [Finite L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (C : MFormula V) : Prop :=
  ¬ S.IsForced r C false ∧ ¬ S.IsForced r C true

/-- Characterization of `LinearSystem.IsLive`. -/
theorem LinearSystem.isLive_iff [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r : ℝ} {C : MFormula V} :
    S.IsLive r C ↔ ¬ S.IsForced r C false ∧ ¬ S.IsForced r C true := Iff.rfl

theorem LinearSystem.isLive_iff_exists [Finite L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (C : MFormula V) :
    S.IsLive r C ↔
      (∃ x : V → Bool, S.SatisfiesOn (S.incidenceGraph.closure r C.vars) x ∧ C.eval x = true) ∧
      (∃ y : V → Bool, S.SatisfiesOn (S.incidenceGraph.closure r C.vars) y ∧ C.eval y = false) := by
  simp only [LinearSystem.IsLive, LinearSystem.IsForced]
  push Not
  constructor
  · rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩
    exact ⟨⟨x, hx, by cases h : C.eval x <;> simp_all⟩,
      ⟨y, hy, by cases h : C.eval y <;> simp_all⟩⟩
  · rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩
    exact ⟨⟨x, hx, by simp [hxt]⟩, ⟨y, hy, by simp [hyf]⟩⟩

/-- **Proposition 17 (`proposition new axioms`, `new1.tex:305-307`)**: If `C` is forced to `α`
w.r.t. `S`, then `C^α` (`signedFormula C α`) has a binary (`c = 2`) semantic derivation from the
canonical CNF encoding of `S` of semantic width at most `|Ext_S(vars C)|`. -/
theorem semantic_derivation_of_isForced [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r : ℝ} {C : MFormula V} {α : Bool}
    (hforced : S.IsForced r C α) :
    ∃ (n : ℕ) (T : Fin n → Set (V → Bool)),
      IsAritySemanticDerivation 2 (cnfModels S.canonicalCNF) T ∧
      (∃ j : Fin n, T j = (signedFormula C α).models) ∧
      ∀ j : Fin n, semWidth (T j) ≤ #(S.incidenceGraph.extension r C.vars) := by
  classical
  let I := S.incidenceGraph.closure r C.vars
  let E := S.incidenceGraph.extension r C.vars
  let cs : List (Clause V) := I.toList.flatMap fun i => CNF.parityOnEq (S.eqs i).vars (S.eqs i).rhs
  have hcs_mem : ∀ c ∈ cs, c ∈ S.canonicalCNF := by
    intro c hc
    obtain ⟨i, -, hci⟩ := List.mem_flatMap.1 hc
    exact List.mem_flatMap.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), hci⟩
  have hcs_dep : ∀ c ∈ cs, DependsOnSet (clauseModels c) E := by
    intro c hc x y hxy
    obtain ⟨i, hi, hci⟩ := List.mem_flatMap.1 hc
    have hiI : i ∈ I := Finset.mem_toList.1 hi
    have hvars_sub : (S.eqs i).vars ⊆ E := fun v hv =>
      S.incidenceGraph.neighbors_closure_subset_extension r C.vars
        (S.incidenceGraph.mem_neighbors.2 ⟨i, hiI, hv⟩)
    have hl_sub : ∀ l ∈ c, l.1 ∈ E := by
      intro l hl
      obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hci
      exact hvars_sub (Clause.mem_exclude.1 hl).1
    simp only [mem_clauseModels, Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l, hl, hval⟩
    · exact ⟨l, hl, by rwa [← hxy l.1 (hl_sub l hl)]⟩
    · exact ⟨l, hl, by rwa [hxy l.1 (hl_sub l hl)]⟩
  let P : ℕ → Set (V → Bool) := fun t => {x | ∀ j : Fin cs.length, j.1 < t → cs[j.1].eval x = true}
  have hP_dep : ∀ t, DependsOnSet (P t) E := by
    intro t x y hxy
    simp only [P, Set.mem_ofPred_eq]
    constructor <;> intro h j hj
    · exact (hcs_dep cs[j.1] (List.getElem_mem j.2) x y hxy).1 (h j hj)
    · exact (hcs_dep cs[j.1] (List.getElem_mem j.2) x y hxy).2 (h j hj)
  let axPart : List (Set (V → Bool)) := cs.map clauseModels
  let prefPart : List (Set (V → Bool)) := (List.range (cs.length + 1)).map P
  let π : List (Set (V → Bool)) := axPart ++ prefPart ++ [(signedFormula C α).models]
  have hget_ax : ∀ (j : ℕ) (hj : j < cs.length),
      π[j]'(by simp [π, axPart, prefPart]; omega) = clauseModels cs[j] := by
    intro j hj
    have h1 : j < (axPart ++ prefPart).length := by simp [axPart, prefPart]; omega
    rw [List.getElem_append_left h1, List.getElem_append_left (by simp [axPart]; omega)]
    simp [axPart]
  have hget_pref : ∀ (t : ℕ) (ht : t ≤ cs.length),
      π[cs.length + t]'(by simp [π, axPart, prefPart]; omega) = P t := by
    intro t ht
    have h1 : cs.length + t < (axPart ++ prefPart).length := by simp [axPart, prefPart]; omega
    have h2 : axPart.length ≤ cs.length + t := by simp [axPart]
    rw [List.getElem_append_left h1, List.getElem_append_right h2]
    simp [prefPart, axPart]
  have hget_last : π[2 * cs.length + 1]'(by simp [π, axPart, prefPart]; omega) =
      (signedFormula C α).models := by
    have hge : (axPart ++ prefPart).length ≤ 2 * cs.length + 1 := by
      simp [axPart, prefPart]; omega
    rw [List.getElem_append_right hge]
    simp [axPart, prefPart]
  refine ⟨π.length, fun j => π[j.1], ?_, ?_, ?_⟩
  · intro ⟨idx, hidx⟩
    dsimp only
    by_cases hlt1 : idx < cs.length
    · left
      rw [hget_ax idx hlt1]
      exact ⟨cs[idx], hcs_mem _ (List.getElem_mem hlt1), rfl⟩
    · by_cases hlt2 : idx < 2 * cs.length + 1
      · right
        have ht : idx - cs.length ≤ cs.length := by omega
        have hidx_eq : idx = cs.length + (idx - cs.length) := by omega
        have hpi : π[idx] = P (idx - cs.length) := by simpa [← hidx_eq] using hget_pref _ ht
        rw [hpi]
        cases ht_eq : idx - cs.length with
        | zero =>
          refine ⟨∅, by simp, by simp, fun x _ => ?_⟩
          simp [P]
        | succ t' =>
          have ht'lt : t' < cs.length := by omega
          have hp1 : t' < idx := by omega
          have hp2 : cs.length + t' < idx := by omega
          refine ⟨{⟨t', lt_trans hp1 hidx⟩, ⟨cs.length + t', lt_trans hp2 hidx⟩},
            Finset.card_le_two, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact hp1
            · rw [Finset.mem_singleton.1 hi]; exact hp2
          · intro x hx
            have h1 := Set.mem_iInter₂.1 hx ⟨t', lt_trans hp1 hidx⟩ (Finset.mem_insert_self _ _)
            have h2 := Set.mem_iInter₂.1 hx ⟨cs.length + t', lt_trans hp2 hidx⟩
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rw [hget_ax t' ht'lt] at h1
            rw [hget_pref t' (by omega)] at h2
            intro j hj
            by_cases hj' : j.1 < t'
            · exact h2 j hj'
            · have hjeq : j.1 = t' := by omega
              simpa [hjeq] using h1
      · right
        have hidx_eq : idx = 2 * cs.length + 1 := by simp [π, axPart, prefPart] at hidx; omega
        have hpi : π[idx] = (signedFormula C α).models := by
          simpa [← hidx_eq] using hget_last
        rw [hpi]
        have hp : cs.length + cs.length < idx := by omega
        refine ⟨{⟨cs.length + cs.length, lt_trans hp hidx⟩}, by simp, ?_, ?_⟩
        · intro i hi; rw [Finset.mem_singleton.1 hi]; exact hp
        · intro x hx
          have hP := Set.mem_iInter₂.1 hx ⟨cs.length + cs.length, lt_trans hp hidx⟩
            (Finset.mem_singleton_self _)
          rw [hget_pref cs.length le_rfl] at hP
          have hsat : S.SatisfiesOn I x := by
            intro i hiI
            rw [← CNF.eval_parityOnEq_eq_true_iff, CNF.eval_eq_true_iff]
            intro c hc
            have hc_cs : c ∈ cs := List.mem_flatMap.2 ⟨i, Finset.mem_toList.2 hiI, hc⟩
            obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hc_cs
            exact hjEq ▸ hP ⟨j, hj⟩ hj
          rw [MFormula.mem_models, eval_signedFormula]
          exact hforced x hsat
  · exact ⟨⟨2 * cs.length + 1, by simp [π, axPart, prefPart]; omega⟩, hget_last⟩
  · intro j
    dsimp only
    have hA : π[j.1] ∈ π := List.getElem_mem j.2
    rcases List.mem_append.1 hA with hA1 | hA2
    · rcases List.mem_append.1 hA1 with hAx | hPr
      · obtain ⟨c, hc, heq⟩ := List.mem_map.1 hAx
        rw [← heq]
        exact semWidth_le_of_dependsOnSet (hcs_dep c hc)
      · obtain ⟨t, -, heq⟩ := List.mem_map.1 hPr
        rw [← heq]
        exact semWidth_le_of_dependsOnSet (hP_dep t)
    · rw [List.mem_singleton.1 hA2]
      have hsub : (signedFormula C α).vars ⊆ E := by
        cases α
        · simpa [signedFormula,
          MFormula.vars_mkNeg] using S.incidenceGraph.subset_extension r C.vars
        · simpa [signedFormula] using S.incidenceGraph.subset_extension r C.vars
      exact semWidth_le_of_dependsOnSet
        ((MFormula.dependsOnSet_models _).mono hsub)

end LiveForcedDefs

/-! ### Finite `𝔽₂` Farkas Lemma and Lemmas 18, 19, 20 & Corollary 31 -/

section SatRemainsSat

variable {L V : Type*}

private def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

private def z2ToBool (a : ZMod 2) : Bool := decide (a = 1)

private theorem boolToZ2_z2ToBool (a : ZMod 2) : boolToZ2 (z2ToBool a) = a := by
  fin_cases a <;> rfl

private theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZ2_parityOn {W : Type*} (s : Finset W) (x : W → Bool) :
    boolToZ2 (parityOn s x) = ∑ v ∈ s, boolToZ2 (x v) := by
  classical
  induction s using Finset.induction with
  | empty => simp [parityOn, boolToZ2]
  | insert a s ha ih =>
    rw [parityOn_insert ha, boolToZ2_xor, ih, Finset.sum_insert ha]

/-- **Finite `𝔽₂` Farkas Lemma**: if a finite system of parity equations over `𝔽₂` has no Boolean
solution, then some subset `T ⊆ S` of equations sums to `0 = 1` over `ZMod 2`. -/
private theorem f2_unsat_exists_zero_sum {ι W : Type*} [DecidableEq W]
    (S : Finset ι) (eqs : ι → ParityEquation W)
    (hunsat : ¬ ∃ x : W → Bool, ∀ i ∈ S, parityOn (eqs i).vars x = (eqs i).rhs) :
    ∃ T ⊆ S,
      (∀ v : W, ∑ i ∈ T, (if v ∈ (eqs i).vars then (1 : ZMod 2) else 0) = 0) ∧
      (∑ i ∈ T, boolToZ2 (eqs i).rhs) = 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : (W → ZMod 2) →ₗ[ZMod 2] ({i // i ∈ S} → ZMod 2) :=
    { toFun := fun x i => ∑ v ∈ (eqs i.1).vars, x v
      map_add' := fun x y => by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [Finset.mul_sum] }
  let bvec : {i // i ∈ S} → ZMod 2 := fun i => boolToZ2 (eqs i.1).rhs
  have hbnot : bvec ∉ LinearMap.range φ := by
    rintro ⟨y, hy⟩
    apply hunsat
    refine ⟨fun v => z2ToBool (y v), fun i hi => ?_⟩
    have hi_eq : (φ y) ⟨i, hi⟩ = bvec ⟨i, hi⟩ := congrFun hy ⟨i, hi⟩
    have hsum : boolToZ2 (parityOn (eqs i).vars (fun v => z2ToBool (y v))) =
        boolToZ2 (eqs i).rhs := by
      rw [boolToZ2_parityOn]
      simpa [φ, bvec, boolToZ2_z2ToBool] using hi_eq
    cases h1 : parityOn (eqs i).vars (fun v => z2ToBool (y v)) <;> cases h2 : (eqs i).rhs <;>
      simp_all [boolToZ2]
  obtain ⟨f, hfb, hfker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hbnot
    (Module.Projective.of_basis (Module.Basis.ofVectorSpace (ZMod 2) _))
  let T : Finset ι := S.filter fun i => ∃ hi : i ∈ S, f (Pi.single ⟨i, hi⟩ 1) = 1
  have hT_sub : T ⊆ S := Finset.filter_subset _ _
  have hf_eq : ∀ w : {i // i ∈ S} → ZMod 2,
      f w = ∑ i ∈ T, (if hi : i ∈ S then w ⟨i, hi⟩ else 0) := by
    intro w
    have hw : w = ∑ i : {i // i ∈ S}, w i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    have hsumS : ∑ i : {i // i ∈ S}, w i * f (Pi.single i 1) =
        ∑ i ∈ S, (if hi : i ∈ S then w ⟨i, hi⟩ * f (Pi.single ⟨i, hi⟩ 1) else 0) := by
      rw [← Finset.sum_attach S
        (fun i => if hi : i ∈ S then w ⟨i, hi⟩ * f (Pi.single ⟨i, hi⟩ 1) else 0)]
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    rw [hsumS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hval : f (Pi.single ⟨i, hi⟩ 1) = 0 ∨ f (Pi.single ⟨i, hi⟩ 1) = 1 := by
      generalize f (Pi.single ⟨i, hi⟩ 1) = z
      fin_cases z
      · left; rfl
      · right; rfl
    rcases hval with h0 | h1
    · simp [hi, h0]
    · simp [hi, h1]
  refine ⟨T, hT_sub, ?_, ?_⟩
  · intro v
    have h0 : f (φ (Pi.single v (1 : ZMod 2))) = 0 := by
      have hmem : f (φ (Pi.single v 1)) ∈ (LinearMap.range φ).map f :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self φ _)
      rw [hfker, Submodule.mem_bot] at hmem
      exact hmem
    rw [hf_eq] at h0
    conv_rhs => rw [← h0]
    refine Finset.sum_congr rfl fun i hiT => ?_
    have hiS : i ∈ S := hT_sub hiT
    simp only [hiS, ↓reduceDIte, φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    rw [Finset.sum_ite_eq']
  · have h1 : f bvec = 1 := by
      generalize h : f bvec = z at hfb
      fin_cases z
      · exact absurd rfl hfb
      · rfl
    rw [hf_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i hiT => ?_
    have hiS : i ∈ S := hT_sub hiT
    simp [hiS, bvec]

/-- **Lemma 18 (`lm:sat remains sat`, `new1.tex:311-313, 626-633`)**:
In an `(r, Δ, c)`-weakly expanding linear system `S` (`c > 0`, `0 ≤ r`), if `C` has width
`#C.vars ≤ c * r / 2` and `(C = α) ∧ S^{Cl(C)}` is satisfiable, then `(C = α) ∧ S^I` is
satisfiable for every subsystem `I` of size `#I ≤ r / 2`. -/
theorem sat_remains_sat [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c * r / 2) {α : Bool}
    (hsatCl : ∃ σ : V → Bool, C.eval σ = α ∧ S.SatisfiesOn (S.incidenceGraph.closure r C.vars) σ)
    {I : Finset L} (hI : (#I : ℝ) ≤ r / 2) :
    ∃ x : V → Bool, C.eval x = α ∧ S.SatisfiesOn I x := by
  classical
  obtain ⟨σ, hCσ, hSσ⟩ := hsatCl
  by_contra hunsat
  let eqs : V ⊕ L → ParityEquation V :=
    Sum.elim (fun v => ⟨{v}, σ v⟩) S.eqs
  let Sys : Finset (V ⊕ L) := C.vars.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    I.map ⟨Sum.inr, Sum.inr_injective⟩
  have hSys_unsat : ¬ ∃ x : V → Bool, ∀ e ∈ Sys, parityOn (eqs e).vars x = (eqs e).rhs := by
    rintro ⟨x, hx⟩
    apply hunsat
    refine ⟨x, ?_, ?_⟩
    · rw [← hCσ]
      apply MFormula.eval_congr
      intro v hv
      have hxv := hx (Sum.inl v) (Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩))
      simpa [eqs, parityOn_singleton] using hxv
    · intro i hi
      exact hx (Sum.inr i) (Finset.mem_union_right _ (Finset.mem_map.2 ⟨i, hi, rfl⟩))
  obtain ⟨T, hTsub, hTvar, hTrhs⟩ := f2_unsat_exists_zero_sum Sys eqs hSys_unsat
  let J : Finset V := T.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
  let I' : Finset L := T.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  have hJ_sub : J ⊆ C.vars := by
    intro v hv
    have hm := hTsub (Finset.mem_preimage.1 hv)
    rcases Finset.mem_union.1 hm with h1 | h2
    · obtain ⟨w, hw, heq⟩ := Finset.mem_map.1 h1
      exact Sum.inl.inj heq ▸ hw
    · obtain ⟨_, _, heq⟩ := Finset.mem_map.1 h2; cases heq
  have hI'_sub : I' ⊆ I := by
    intro i hi
    have hm := hTsub (Finset.mem_preimage.1 hi)
    rcases Finset.mem_union.1 hm with h1 | h2
    · obtain ⟨_, _, heq⟩ := Finset.mem_map.1 h1; cases heq
    · obtain ⟨j, hj, heq⟩ := Finset.mem_map.1 h2
      exact Sum.inr.inj heq ▸ hj
  have hT_split : T = J.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I'.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext e
    cases e with
    | inl v => simp [J]
    | inr i => simp [I']
  have hdisj : Disjoint (J.map ⟨Sum.inl, Sum.inl_injective⟩)
      (I'.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨i, -, heq⟩ := Finset.mem_map.1 h2
    cases heq
  have hbd_sub : S.incidenceGraph.boundary I' ⊆ C.vars := by
    intro v hv
    obtain ⟨i₀, ⟨hi₀, hvi₀⟩, huniq⟩ := S.incidenceGraph.mem_boundary.1 hv
    have hsum0 := hTvar v
    rw [hT_split, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at hsum0
    have hI'_sum : ∑ i ∈ I', (if v ∈ (eqs (Sum.inr i)).vars then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · rw [LinearSystem.incidenceGraph_adj] at hvi₀
        simp [eqs, hvi₀]
      · intro j hj hne
        have hvnot : v ∉ (S.eqs j).vars := fun hvj => hne (huniq j ⟨hj, hvj⟩)
        simp [eqs, hvnot]
      · intro hnot; exact absurd hi₀ hnot
    have hJ_sum : ∑ u ∈ J, (if v ∈ (eqs (Sum.inl u)).vars then (1 : ZMod 2) else 0) =
        if v ∈ J then 1 else 0 := by
      simp [eqs]
    simp only [Function.Embedding.coeFn_mk] at hsum0
    rw [hJ_sum, hI'_sum] at hsum0
    by_cases hvJ : v ∈ J
    · exact hJ_sub hvJ
    · simp [hvJ] at hsum0
  have hI'_cont : S.incidenceGraph.IsContained r C.vars I' :=
    ⟨(Nat.cast_le.2 (Finset.card_le_card hI'_sub)).trans (hI.trans (by linarith)), hbd_sub⟩
  have hI'_cl : I' ⊆ S.incidenceGraph.closure r C.vars :=
    hS.subset_of_isContained_of_isClosure hc hCw hI'_cont
      (S.incidenceGraph.isClosure_closure hr C.vars)
  -- Now `σ` satisfies every equation in `T` (both `J` and `I' ⊆ Cl(C)`), contradicting `hTrhs = 1`!
  have hσ_sat : ∀ e ∈ T, parityOn (eqs e).vars σ = (eqs e).rhs := by
    intro e he
    rw [hT_split] at he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 h1
      simp only [Function.Embedding.coeFn_mk, eqs, Sum.elim_inl, parityOn_singleton]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 h2
      exact hSσ i (hI'_cl hi)
  have hsum_eq : ∑ e ∈ T, boolToZ2 (eqs e).rhs = 0 := by
    calc ∑ e ∈ T, boolToZ2 (eqs e).rhs
        = ∑ e ∈ T, boolToZ2 (parityOn (eqs e).vars σ) :=
            Finset.sum_congr rfl fun e he => by rw [hσ_sat e he]
      _ = ∑ e ∈ T, ∑ v ∈ (eqs e).vars, boolToZ2 (σ v) :=
            Finset.sum_congr rfl fun e _ => boolToZ2_parityOn _ _
      _ = ∑ e ∈ T, ∑ v : V, (if v ∈ (eqs e).vars then boolToZ2 (σ v) else 0) :=
            Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
      _ = ∑ v : V, ∑ e ∈ T, (if v ∈ (eqs e).vars then boolToZ2 (σ v) else 0) :=
            Finset.sum_comm
      _ = ∑ v : V, boolToZ2 (σ v) * ∑ e ∈ T, (if v ∈ (eqs e).vars then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun v _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      _ = 0 := by
            simp only [hTvar, mul_zero, Finset.sum_const_zero]
  rw [hsum_eq] at hTrhs
  exact zero_ne_one hTrhs

/-- **Corollary 31 (`lm:unsat implies forced`, `new1.tex:637-639`)**:
In an `(r, Δ, c)`-weakly expanding linear system `S` (`c > 0`, `0 ≤ r`), if `#C.vars ≤ c * r / 2`
and there is a subsystem `I` of size `#I ≤ r / 2` such that `(C = !α) ∧ S^I` is unsatisfiable, then
`C` is forced to `α` w.r.t. `S`. -/
theorem isForced_of_unsat_small [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c * r / 2) {α : Bool}
    {I : Finset L} (hI : (#I : ℝ) ≤ r / 2)
    (hunsat : ∀ x : V → Bool, S.SatisfiesOn I x → C.eval x ≠ !α) :
    S.IsForced r C α := by
  intro σ hσ
  by_contra hne
  have hneg : C.eval σ = !α := by cases h : C.eval σ <;> cases α <;> simp_all
  obtain ⟨x, hxC, hxI⟩ := sat_remains_sat hS hc hr hCw ⟨σ, hneg, hσ⟩ hI
  exact hunsat x hxI hxC

/-- **Lemma 19, Part 1 (`lm:forced remains forced`, `new1.tex:317-320, 643-647`)**:
If `C` is forced to `α` w.r.t. an `(r, Δ, c)`-weakly expanding linear system `S` and `S|_ρ` is
`(r, Δ, c')`-weakly expanding (`S.DoesNotFalsify ρ`, `#C.vars ≤ c * r / 2`,
`#(C|_ρ).vars ≤ c' * r / 2`), then `C|_ρ` is forced to `α` w.r.t. `S|_ρ`. -/
theorem isForced_restrictOnV [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c c' : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c * r / 2) {α : Bool}
    (hforced : S.IsForced r C α)
    {ρ : VarAssign V} (hDNF : S.DoesNotFalsify ρ)
    (hS' : (S.restrictOnV ρ).IsWeaklyExpanding r Δ c') (hc' : 0 < c')
    (hC'w : (#(ρ.restrictFormula C).vars : ℝ) ≤ c' * r / 2) :
    (S.restrictOnV ρ).IsForced r (ρ.restrictFormula C) α := by
  classical
  let I_S := S.incidenceGraph.closure r C.vars
  have hI_S_card : (#I_S : ℝ) ≤ r / 2 :=
    BipartiteRel.IsWeakExpander.card_le_half_of_isContained hS hc hCw
      (S.incidenceGraph.isClosure_closure hr C.vars).1
  let I' : Finset {i : L // i ∈ S.incidenceGraph.leftRemaining ρ.dom} :=
    I_S.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
  have hI'_card : (#I' : ℝ) ≤ r / 2 := by
    have hle : #I' ≤ #I_S := Finset.card_le_card_of_injOn Subtype.val
      (fun i hi => Finset.mem_preimage.1 hi) (Set.injOn_of_injective Subtype.val_injective)
    exact (Nat.cast_le.2 hle).trans hI_S_card
  apply isForced_of_unsat_small hS' hc' hr hC'w hI'_card
  intro x hxI'
  have hpatch : S.SatisfiesOn I_S (ρ.patch x) := by
    intro i hi
    by_cases hrem : i ∈ S.incidenceGraph.leftRemaining ρ.dom
    · exact (S.eq_restrictOnV_iff ρ ⟨i, hrem⟩ x).1 (hxI' ⟨i, hrem⟩ (Finset.mem_preimage.2 hi))
    · have hsub : (S.eqs i).vars ⊆ ρ.dom := by
        intro v hv
        by_contra hvnot
        apply hrem
        rw [BipartiteRel.mem_leftRemaining]
        intro hsub'
        exact hvnot (hsub' (S.incidenceGraph.mem_neighbors.2 ⟨i, Finset.mem_singleton_self i, hv⟩))
      have hcongr : parityOn (S.eqs i).vars (ρ.patch x) = parityOn (S.eqs i).vars ρ.val :=
        parityOn_congr fun v hv => by simp [VarAssign.patch, hsub hv]
      rw [hcongr]
      exact hDNF i hsub
  rw [ρ.eval_restrictFormula C x, hforced (ρ.patch x) hpatch]
  cases α <;> decide

/-- **Lemma 19, Part 2 (`lm:forced remains forced`, `new1.tex:321-322, 649-650`)**, generalized to
any formula assignment `σ` whose pairs `(D, β)` all have `D.vars ⊆ C.vars` and are forced to `β`
w.r.t. `S` (in particular, a singleton `{(D, β)}` for a forced subformula `D ∈ C.subformulas`). -/
theorem isForced_restrict_formulaAssignment [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c * r / 2) {α : Bool}
    (hforced : S.IsForced r C α)
    {σ : FormulaAssignment V}
    (hσ : ∀ p ∈ σ.pairs, p.1.vars ⊆ C.vars ∧ S.IsForced r p.1 p.2) :
    S.IsForced r (restrict σ C) α := by
  have hC'w : (#(restrict σ C).vars : ℝ) ≤ c * r / 2 :=
    (Nat.cast_le.2 (Finset.card_le_card (vars_restrict_subset σ C))).trans hCw
  have hI_card : (#(S.incidenceGraph.closure r C.vars) : ℝ) ≤ r / 2 :=
    BipartiteRel.IsWeakExpander.card_le_half_of_isContained hS hc hCw
      (S.incidenceGraph.isClosure_closure hr C.vars).1
  apply isForced_of_unsat_small hS hc hr hC'w hI_card
  intro x hxCl
  have hax : ∀ A ∈ σ.axiomSet, A.eval x = true := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    rw [eval_signedFormula]
    have hcl_sub : S.incidenceGraph.closure r p.1.vars ⊆ S.incidenceGraph.closure r C.vars :=
      hS.closure_mono hc hr hCw (hσ p hp).1
    exact (hσ p hp).2 x fun i hi => hxCl i (hcl_sub hi)
  rw [eval_restrict_of_eval_axiomSet σ hax C, hforced x hxCl]
  cases α <;> decide

/-- **Lemma 20, Part 1 (`lm:how forcedness propagates`, `new1.tex:330, 654`)**:
`¬D` is forced to `α` iff `D` is forced to `!α`. -/
theorem isForced_neg_iff [Finite L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (D : MFormula V) (α : Bool) :
    S.IsForced r (.neg D) α ↔ S.IsForced r D (!α) := by
  simp only [LinearSystem.IsForced, MFormula.vars_neg, MFormula.eval_neg]
  constructor <;> intro h x hx
  · have := h x hx; cases hD : D.eval x <;> cases α <;> simp_all
  · rw [h x hx]; cases α <;> rfl

/-- **Lemma 20, Part 2 (`lm:how forcedness propagates`, `new1.tex:331, 656`)**:
If `disj cs` is forced to `false` w.r.t. `S` (`#(disj cs).vars ≤ c * r / 2`), then every child
`c' ∈ cs` is forced to `false` w.r.t. `S`. -/
theorem isForced_false_of_mem_disj [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {cs : List (MFormula V)} (hCw : (#(MFormula.disj cs).vars : ℝ) ≤ c * r / 2)
    (hforced : S.IsForced r (.disj cs) false) {d : MFormula V} (hd : d ∈ cs) :
    S.IsForced r d false := by
  have hsub : d.vars ⊆ (MFormula.disj cs).vars := fun v hv => MFormula.mem_vars_disj.2 ⟨d, hd, hv⟩
  have hdw : (#d.vars : ℝ) ≤ c * r / 2 := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hCw
  have hI_card : (#(S.incidenceGraph.closure r (MFormula.disj cs).vars) : ℝ) ≤ r / 2 :=
    BipartiteRel.IsWeakExpander.card_le_half_of_isContained hS hc hCw
      (S.incidenceGraph.isClosure_closure hr _).1
  apply isForced_of_unsat_small hS hc hr hdw hI_card
  intro x hxCl
  have hdisj := hforced x hxCl
  simp only [MFormula.eval_disj, List.any_eq_false] at hdisj
  have hdf : d.eval x = false := by
    have := hdisj d hd; cases h : d.eval x <;> simp_all
  simp [hdf]

/-- Corollary of Lemma 20 + Corollary 31: if `C` is forced to `false` and `C` is forced to `true`,
contradiction on any `(r, Δ, c)`-weakly expanding linear system with `#C.vars ≤ c * r / 2`! -/
theorem not_isForced_both [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c * r / 2) :
    ¬ (S.IsForced r C false ∧ S.IsForced r C true) := by
  rintro ⟨hf, ht⟩
  have hcard : (#(S.incidenceGraph.closure r C.vars) : ℝ) ≤ r :=
    (BipartiteRel.IsWeakExpander.card_le_half_of_isContained hS hc hCw
      (S.incidenceGraph.isClosure_closure hr C.vars).1).trans (by linarith)
  obtain ⟨x, hx⟩ := S.isSatisfiableOn_of_le hS hc hcard
  have h1 := hf x hx
  have h2 := ht x hx
  rw [h1] at h2; exact Bool.false_ne_true h2

/-- Extension form of Lemma 19 Part 1: if `C` is forced to `α` w.r.t. `S|_{ρ₁}` and `ρ₂` extends
`ρ₁` without falsifying `S`, then `C|_{ρ₂}` is forced to `α` w.r.t. `S|_{ρ₂}`. -/
theorem isForced_restrictOnV_of_extends [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c₁ c₂ : ℝ} {Δ : ℕ}
    {ρ₁ ρ₂ : VarAssign V} (hext : ρ₂.Extends ρ₁) (hDNF₂ : S.DoesNotFalsify ρ₂)
    (hS₁ : (S.restrictOnV ρ₁).IsWeaklyExpanding r Δ c₁) (hc₁ : 0 < c₁) (hr : 0 ≤ r)
    (hS₂ : (S.restrictOnV ρ₂).IsWeaklyExpanding r Δ c₂) (hc₂ : 0 < c₂)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c₁ * r / 2) {α : Bool}
    (hforced : (S.restrictOnV ρ₁).IsForced r C α)
    (hC'w : (#(ρ₂.restrictFormula C).vars : ℝ) ≤ c₂ * r / 2) :
    (S.restrictOnV ρ₂).IsForced r (ρ₂.restrictFormula C) α := by
  classical
  let I₁ := (S.restrictOnV ρ₁).incidenceGraph.closure r C.vars
  have hI₁_card : (#I₁ : ℝ) ≤ r / 2 :=
    BipartiteRel.IsWeakExpander.card_le_half_of_isContained hS₁ hc₁ hCw
      ((S.restrictOnV ρ₁).incidenceGraph.isClosure_closure hr C.vars).1
  let I₁L : Finset L := I₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let I₂ : Finset {i : L // i ∈ S.incidenceGraph.leftRemaining ρ₂.dom} :=
    I₁L.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
  have hI₂_card : (#I₂ : ℝ) ≤ r / 2 := by
    have h1 : #I₂ ≤ #I₁L := Finset.card_le_card_of_injOn Subtype.val
      (fun i hi => Finset.mem_preimage.1 hi) (Set.injOn_of_injective Subtype.val_injective)
    have h2 : #I₁L = #I₁ := Finset.card_map _
    exact (Nat.cast_le.2 (h2 ▸ h1)).trans hI₁_card
  apply isForced_of_unsat_small hS₂ hc₂ hr hC'w hI₂_card
  intro x hxI₂
  have hpatch_eq : ρ₁.patch (ρ₂.patch x) = ρ₂.patch x := by
    funext v
    by_cases hv₁ : v ∈ ρ₁.dom
    · simp [VarAssign.patch, hv₁, hext.1 hv₁, hext.2 v hv₁]
    · simp [VarAssign.patch, hv₁]
  have hsat₁ : (S.restrictOnV ρ₁).SatisfiesOn I₁ (ρ₂.patch x) := by
    intro i hi
    rw [S.eq_restrictOnV_iff ρ₁ i (ρ₂.patch x), hpatch_eq]
    by_cases hrem : i.1 ∈ S.incidenceGraph.leftRemaining ρ₂.dom
    · have hi₂ : ⟨i.1, hrem⟩ ∈ I₂ :=
        Finset.mem_preimage.2 (Finset.mem_map.2 ⟨i, hi, rfl⟩)
      exact (S.eq_restrictOnV_iff ρ₂ ⟨i.1, hrem⟩ x).1 (hxI₂ ⟨i.1, hrem⟩ hi₂)
    · have hsub : (S.eqs i.1).vars ⊆ ρ₂.dom := by
        intro v hv
        by_contra hvnot
        apply hrem
        rw [BipartiteRel.mem_leftRemaining]
        intro hsub'
        exact hvnot
          (hsub' (S.incidenceGraph.mem_neighbors.2 ⟨i.1, Finset.mem_singleton_self i.1, hv⟩))
      have hcongr : parityOn (S.eqs i.1).vars (ρ₂.patch x) = parityOn (S.eqs i.1).vars ρ₂.val :=
        parityOn_congr fun v hv => by simp [VarAssign.patch, hsub hv]
      rw [hcongr]
      exact hDNF₂ i.1 hsub
  rw [ρ₂.eval_restrictFormula C x, hforced (ρ₂.patch x) hsat₁]
  cases α <;> decide

end SatRemainsSat

end Papers.arxiv_2403_02275
