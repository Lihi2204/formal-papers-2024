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

public import Papers.arxiv_2403_02275.Frege
public import Papers.arxiv_2403_02275.MFormula
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Formula Assignments and Restriction Algebra

Formalizes Definitions 9–10 and Lemmas 25–26 of S. Gryaznov and N. Talebanfard, *Bounded-Depth
Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions* (`arXiv:2403.02275`,
`new1.tex:201-224, 540-563`):

* `FormulaAssignment V`, `dom`, `signedFormula`, `axiomSet` (`𝒜_σ`), `ofVarPairs`, `restrict`
  (`C|_σ`), normality, semantic preservation, variable/depth/fan-in/size monotonicity.
* **Lemma 25 (`lem:restriction is idempotent`, `new1.tex:540-543`)**: `restrict_idempotent`.
* **Lemma 26 (`lem:restriction is distributive`, `new1.tex:550-553`)**: `restrict_mkOr`,
  `restrict_mkOr2`, `restrict_mkOr2_of_not_isConst`.
* Variable substitutions `varSubstOfPairs` and `merge_subst_varSubstOfPairs`.
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib.Logic.PL Finset


/-! ### Formula assignments and restricted formulas (Definitions 9 & 10) -/

/-- A **formula assignment** (`new1.tex:201-208`): a finite functional set of pairs `(C, α)` where
every `C` in the domain is normal, is either a variable or a disjunction (never a negation or
constant), and every disjunction is assigned `true` (`1`). -/
@[ext]
structure FormulaAssignment (V : Type*) [DecidableEq V] where
  /-- The graph of the partial assignment as a finite set of `(formula, value)` pairs. -/
  pairs : Finset (MFormula V × Bool)
  /-- Each formula in the domain receives a unique truth value. -/
  functional : ∀ C α β, (C, α) ∈ pairs → (C, β) ∈ pairs → α = β
  /-- Every formula in the domain is in normal merged form. -/
  normal_dom : ∀ p ∈ pairs, p.1.IsNormal
  /-- Top-gate condition: variables may get `0` or `1`, disjunctions must get `1`. -/
  valid_top : ∀ p ∈ pairs,
    (∃ v, p.1 = MFormula.var v) ∨ (∃ cs, p.1 = MFormula.disj cs ∧ p.2 = true)

namespace FormulaAssignment

variable {V : Type*} [DecidableEq V]

/-- The empty formula assignment. -/
def empty : FormulaAssignment V where
  pairs := ∅
  functional := by simp
  normal_dom := by simp
  valid_top := by simp

/-- The domain `dom(σ)` of a formula assignment (`new1.tex:202`). -/
@[expose] def dom (σ : FormulaAssignment V) : Finset (MFormula V) :=
  σ.pairs.image Prod.fst

/-- Signed formula `D^1 = D`, `D^0 = ¬D` (`new1.tex:235`). -/
@[expose] def signedFormula (D : MFormula V) (α : Bool) : MFormula V :=
  if α then D else MFormula.mkNeg D

omit [DecidableEq V] in
theorem eval_signedFormula (β : V → Bool) (D : MFormula V) (α : Bool) :
    (signedFormula D α).eval β = true ↔ D.eval β = α := by
  cases α <;> simp [signedFormula, MFormula.eval_mkNeg]

/-- The **axiom set** `𝒜_σ := { D^α | (D, α) ∈ σ }` of a formula assignment (`new1.tex:235`). -/
@[expose] def axiomSet (σ : FormulaAssignment V) : Finset (MFormula V) :=
  σ.pairs.image fun p => signedFormula p.1 p.2

/-- Variable assignment as a special case of `FormulaAssignment`: given a finite partial assignment
`ρ : Finset (V × Bool)` (functional), lift each `(v, b)` to `(MFormula.var v, b)`. -/
@[expose] def ofVarPairs (ρ : Finset (V × Bool))
    (hfun : ∀ v a b, (v, a) ∈ ρ → (v, b) ∈ ρ → a = b) : FormulaAssignment V where
  pairs := ρ.image fun p => (MFormula.var p.1, p.2)
  functional := by
    intro C a b ha hb
    obtain ⟨⟨v₁, b₁⟩, h₁, heq₁⟩ := Finset.mem_image.1 ha
    obtain ⟨⟨v₂, b₂⟩, h₂, heq₂⟩ := Finset.mem_image.1 hb
    simp only [Prod.mk.injEq] at heq₁ heq₂
    rcases heq₁ with ⟨hC1, rfl⟩
    rcases heq₂ with ⟨hC2, rfl⟩
    have hv : v₁ = v₂ := MFormula.var.inj (hC1.trans hC2.symm)
    exact hfun v₁ b₁ b₂ h₁ (hv ▸ h₂)
  normal_dom := by
    intro p hp
    obtain ⟨⟨v, b⟩, -, rfl⟩ := Finset.mem_image.1 hp
    exact MFormula.IsNormal.var v
  valid_top := by
    intro p hp
    obtain ⟨⟨v, b⟩, -, rfl⟩ := Finset.mem_image.1 hp
    exact Or.inl ⟨v, rfl⟩

/-- Pairs of `ofVarPairs ρ hfun`. -/
theorem mem_ofVarPairs_pairs {ρ : Finset (V × Bool)}
    {hfun : ∀ v a b, (v, a) ∈ ρ → (v, b) ∈ ρ → a = b} {p : MFormula V × Bool} :
    p ∈ (ofVarPairs ρ hfun).pairs ↔ ∃ v b, (v, b) ∈ ρ ∧ p = (MFormula.var v, b) := by
  simp only [ofVarPairs, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨v, b, hmem, rfl⟩; exact ⟨v, b, hmem, rfl⟩
  · rintro ⟨v, b, hmem, rfl⟩; exact ⟨v, b, hmem, rfl⟩

/-- Apply the disjunctive weakening rule of `σ` to a merged formula `c'`: if `c' = disj us` is a
weakening of some `(disj ds, true) ∈ σ.pairs`, return `const true`, else return `c'`. -/
@[expose] noncomputable def applyWeakening (σ : FormulaAssignment V) : MFormula V → MFormula V
  | .disj us =>
      @ite _ (∃ ds, (MFormula.disj ds, true) ∈ σ.pairs ∧ ds.toFinset ⊆ us.toFinset)
        (Classical.propDecidable _) (.const true) (.disj us)
  | other => other

theorem applyWeakening_eq_self_of_ne_disj (σ : FormulaAssignment V) {x : MFormula V}
    (hx : ∀ us, x ≠ MFormula.disj us) :
    applyWeakening σ x = x := by
  cases x with
  | const _ | var _ | neg _ => rfl
  | disj us => exact absurd rfl (hx us)

private theorem applyWeakening_eq_self_or_const_true (σ : FormulaAssignment V) (x : MFormula V) :
    applyWeakening σ x = x ∨ applyWeakening σ x = .const true := by
  cases x with
  | const _ | var _ | neg _ => exact Or.inl rfl
  | disj us =>
    dsimp only [applyWeakening]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem isNormal_applyWeakening (σ : FormulaAssignment V) {x : MFormula V}
    (hx : x.IsNormal) : (applyWeakening σ x).IsNormal := by
  rcases applyWeakening_eq_self_or_const_true σ x with h | h <;> rw [h]
  · exact hx
  · exact MFormula.IsNormal.const true

private theorem vars_applyWeakening_subset (σ : FormulaAssignment V) (x : MFormula V) :
    (applyWeakening σ x).vars ⊆ x.vars := by
  rcases applyWeakening_eq_self_or_const_true σ x with h | h
  · rw [h]
  · rw [h]; simp

private theorem orDepth_applyWeakening_le (σ : FormulaAssignment V) (x : MFormula V) :
    (applyWeakening σ x).orDepth ≤ x.orDepth := by
  rcases applyWeakening_eq_self_or_const_true σ x with h | h
  · rw [h]
  · rw [h]; simp

private theorem mkOr_toFinset_of_normal_disj {us : List (MFormula V)}
    (hEn : (MFormula.disj us).IsNormal) :
    MFormula.mkOr us.toFinset = .disj us := by
  have hbi : us.toFinset.biUnion MFormula.disjuncts =
      ({MFormula.disj us} : Finset _).biUnion MFormula.disjuncts := by
    ext u; simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_singleton,
      exists_eq_left, MFormula.disjuncts_disj]
    constructor
    · rintro ⟨a, ha, hua⟩
      have hat := (hEn.disj_mem ha).2
      cases a with
      | const _ | disj _ => simp at hat
      | var _ | neg _ => simp only [MFormula.disjuncts_var, MFormula.disjuncts_neg,
          Finset.mem_singleton] at hua; exact hua ▸ ha
    · intro hu
      refine ⟨u, hu, ?_⟩
      have hat := (hEn.disj_mem hu).2
      cases u with
      | const _ | disj _ => simp at hat
      | var _ | neg _ => simp
  rw [MFormula.mkOr_eq_of_biUnion_eq hbi, MFormula.mkOr_singleton hEn]

/-- **Restricted formula `C|_σ`** (`new1.tex:212-224`), defined structurally on `MFormula V`:
1. `const b ↦ const b`;
2. `var v ↦ const b` if `(var v, b) ∈ σ`, else `var v`;
3. `neg a ↦ mkNeg (restrict σ a)`;
4. `disj cs`: compute `C' = mkOr (cs.toFinset.image (restrict σ))`; if `C' = disj us` is a
   weakening of some `disj ds ∈ dom(σ)` (`ds.toFinset ⊆ us.toFinset`), return `const true`,
   else return `C'`. -/
noncomputable def restrict (σ : FormulaAssignment V) : MFormula V → MFormula V
  | .const b => .const b
  | .var v =>
      @dite _ (∃ b, (MFormula.var v, b) ∈ σ.pairs) (Classical.propDecidable _)
        (fun h => .const h.choose) (fun _ => .var v)
  | .neg a => MFormula.mkNeg (restrict σ a)
  | .disj cs =>
      applyWeakening σ (MFormula.mkOr (cs.attach.map (fun ⟨c, _⟩ => restrict σ c)).toFinset)
termination_by C => sizeOf C
decreasing_by
  · simp_wf
  · rename_i hmem
    have hlt := List.sizeOf_lt_of_mem hmem
    simp_wf
    omega

theorem restrict_const (σ : FormulaAssignment V) (b : Bool) :
    restrict σ (.const b) = .const b := by
  rw [restrict]

theorem restrict_var_of_mem (σ : FormulaAssignment V) {v : V} {b : Bool}
    (h : (MFormula.var v, b) ∈ σ.pairs) :
    restrict σ (.var v) = .const b := by
  classical
  rw [restrict]
  have hex : ∃ b', (MFormula.var v, b') ∈ σ.pairs := ⟨b, h⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact σ.functional _ _ _ hex.choose_spec h

theorem restrict_var_of_notMem (σ : FormulaAssignment V) {v : V}
    (h : ∀ b, (MFormula.var v, b) ∉ σ.pairs) :
    restrict σ (.var v) = .var v := by
  classical
  rw [restrict]
  have hne : ¬ ∃ b, (MFormula.var v, b) ∈ σ.pairs := by push Not; exact h
  simp only [hne, ↓reduceDIte]

theorem restrict_neg (σ : FormulaAssignment V) (a : MFormula V) :
    restrict σ (.neg a) = MFormula.mkNeg (restrict σ a) := by
  rw [restrict]

theorem restrict_mkNeg (σ : FormulaAssignment V) (a : MFormula V) :
    restrict σ (MFormula.mkNeg a) = MFormula.mkNeg (restrict σ a) := by
  cases a with
  | const b => simp [restrict_const]
  | var _ | neg _ | disj _ => exact restrict_neg σ _

theorem restrict_disj_eq (σ : FormulaAssignment V) (cs : List (MFormula V)) :
    restrict σ (.disj cs) =
      applyWeakening σ (MFormula.mkOr (cs.toFinset.image (restrict σ))) := by
  rw [restrict]
  have hset : (cs.attach.map (fun ⟨c, _⟩ => restrict σ c)).toFinset =
      cs.toFinset.image (restrict σ) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      Finset.mem_image, exists_prop]
  rw [hset]

/-- `restrict σ C` is always in normal form. -/
theorem isNormal_restrict (σ : FormulaAssignment V) (C : MFormula V) :
    (restrict σ C).IsNormal := by
  classical
  match C with
  | .const b => rw [restrict_const]; exact MFormula.IsNormal.const b
  | .var v =>
    rw [restrict]
    split_ifs
    · exact MFormula.IsNormal.const _
    · exact MFormula.IsNormal.var v
  | .neg a =>
    rw [restrict_neg]
    exact MFormula.isNormal_mkNeg (isNormal_restrict σ a)
  | .disj cs =>
    rw [restrict_disj_eq]
    have hnorm : (MFormula.mkOr (cs.toFinset.image (restrict σ))).IsNormal := by
      apply MFormula.isNormal_mkOr
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      exact isNormal_restrict σ c
    exact isNormal_applyWeakening σ hnorm
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- If `C` is a `var` or `neg`, then `restrict σ C` is never a `disj`. -/
theorem restrict_not_disj_of_isAtomicOrNeg (σ : FormulaAssignment V) {C : MFormula V}
    (h : C.isAtomicOrNeg = true) (us : List (MFormula V)) :
    restrict σ C ≠ .disj us := by
  cases C with
  | const _ => simp at h
  | var v =>
    rw [restrict]; split_ifs <;> simp
  | neg a =>
    rw [restrict_neg]
    cases restrict σ a <;> simp
  | disj _ => simp at h

/-- Semantic preservation: under any assignment satisfying `σ.axiomSet`, `restrict σ C` evaluates
identically to `C`. -/
theorem eval_restrict_of_eval_axiomSet (σ : FormulaAssignment V) {α : V → Bool}
    (hax : ∀ A ∈ σ.axiomSet, A.eval α = true) (C : MFormula V) :
    (restrict σ C).eval α = C.eval α := by
  classical
  match C with
  | .const _ => rw [restrict_const]
  | .var v =>
    rw [restrict]
    split_ifs with hex
    · have hmem : signedFormula (.var v) hex.choose ∈ σ.axiomSet :=
        Finset.mem_image.2 ⟨(.var v, hex.choose), hex.choose_spec, rfl⟩
      have hev := (eval_signedFormula α (.var v) hex.choose).1 (hax _ hmem)
      simp only [MFormula.eval_const, MFormula.eval_var] at hev ⊢; exact hev.symm
    · rfl
  | .neg a =>
    rw [restrict_neg, MFormula.eval_mkNeg, MFormula.eval_neg]
    exact congrArg (!·) (eval_restrict_of_eval_axiomSet σ hax a)
  | .disj cs =>
    rw [restrict_disj_eq]
    have hc'_eval : (MFormula.mkOr (cs.toFinset.image (restrict σ))).eval α =
        (MFormula.disj cs).eval α := by
      rw [Bool.eq_iff_iff, MFormula.eval_mkOr]
      simp only [Finset.mem_image, List.mem_toFinset, MFormula.eval_disj, List.any_eq_true]
      constructor
      · rintro ⟨_, ⟨c, hc1, rfl⟩, hev⟩
        exact ⟨c, hc1, by rwa [eval_restrict_of_eval_axiomSet σ hax c] at hev⟩
      · rintro ⟨c, hc2, hev⟩
        exact ⟨restrict σ c, ⟨c, hc2, rfl⟩, by rwa [eval_restrict_of_eval_axiomSet σ hax c]⟩
    generalize hc' : MFormula.mkOr (cs.toFinset.image (restrict σ)) = c' at hc'_eval ⊢
    cases c' with
    | const _ | var _ | neg _ => exact hc'_eval
    | disj us =>
      dsimp only [applyWeakening]
      split_ifs with hwk
      · obtain ⟨ds, hds_mem, hds_sub⟩ := hwk
        have hax_ds : (MFormula.disj ds).eval α = true := by
          have hmem : signedFormula (.disj ds) true ∈ σ.axiomSet :=
            Finset.mem_image.2 ⟨(.disj ds, true), hds_mem, rfl⟩
          exact (eval_signedFormula α (.disj ds) true).1 (hax _ hmem)
        simp only [MFormula.eval_disj, List.any_eq_true] at hax_ds
        obtain ⟨d, hd_ds, hd_ev⟩ := hax_ds
        have hd_us : d ∈ us := List.mem_toFinset.1 (hds_sub (List.mem_toFinset.2 hd_ds))
        have hus_ev : (MFormula.disj us).eval α = true := by
          simp only [MFormula.eval_disj, List.any_eq_true]; exact ⟨d, hd_us, hd_ev⟩
        rw [← hc'_eval, hus_ev]; simp
      · exact hc'_eval
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc1
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem hc2
    simp_wf; omega

/-- Restricting never introduces new variables. -/
theorem vars_restrict_subset (σ : FormulaAssignment V) (C : MFormula V) :
    (restrict σ C).vars ⊆ C.vars := by
  classical
  match C with
  | .const _ => rw [restrict_const]
  | .var v =>
    rw [restrict]
    split_ifs
    · simp
    · exact Subset.rfl
  | .neg a =>
    rw [restrict_neg, MFormula.vars_mkNeg, MFormula.vars_neg]
    exact vars_restrict_subset σ a
  | .disj cs =>
    rw [restrict_disj_eq]
    have hc'_vars : (MFormula.mkOr (cs.toFinset.image (restrict σ))).vars ⊆
        (MFormula.disj cs).vars := by
      refine (MFormula.vars_mkOr_subset _).trans ?_
      intro v hv
      obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      exact MFormula.mem_vars_disj.2 ⟨c, List.mem_toFinset.1 hc, vars_restrict_subset σ c hvs⟩
    exact (vars_applyWeakening_subset σ _).trans hc'_vars
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- Helper: every disjunct of `x` has `orDepth ≤ x.orDepth` (and `<` when `x` is a `disj`). -/
theorem orDepth_le_of_mem_disjuncts {x u : MFormula V} (hu : u ∈ x.disjuncts) :
    u.orDepth ≤ x.orDepth := by
  cases x with
  | const b =>
    cases b
    · simp at hu
    · simp only [MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; subst hu; exact le_rfl
  | var v => simp only [MFormula.disjuncts_var, Finset.mem_singleton] at hu; subst hu; exact le_rfl
  | neg a => simp only [MFormula.disjuncts_neg, Finset.mem_singleton] at hu; subst hu; exact le_rfl
  | disj cs =>
    simp only [MFormula.disjuncts_disj, List.mem_toFinset] at hu
    have hfold : ∀ l : List (MFormula V), u ∈ l →
        u.orDepth ≤ l.foldr (fun c acc => max c.orDepth acc) 0 := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a rest ih =>
        rcases List.mem_cons.1 hl with rfl | hl
        · exact le_max_left _ _
        · exact (ih hl).trans (le_max_right _ _)
    have := hfold cs hu
    simp; omega

/-- Restricting never increases `orDepth`. -/
theorem orDepth_restrict_le (σ : FormulaAssignment V) (C : MFormula V) :
    (restrict σ C).orDepth ≤ C.orDepth := by
  classical
  match C with
  | .const _ => rw [restrict_const]
  | .var v =>
    rw [restrict]; split_ifs <;> simp
  | .neg a =>
    rw [restrict_neg, MFormula.orDepth_mkNeg, MFormula.orDepth_neg]
    exact orDepth_restrict_le σ a
  | .disj cs =>
    rw [restrict_disj_eq]
    have hfold_le : ∀ (l : List (MFormula V)) (M : ℕ),
        (∀ x ∈ l, x.orDepth ≤ M) → l.foldr (fun c acc => max c.orDepth acc) 0 ≤ M := by
      intro l M hM
      induction l with
      | nil => exact Nat.zero_le _
      | cons a rest ih =>
        exact max_le (hM a List.mem_cons_self) (ih fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have hmem_fold : ∀ {c : MFormula V}, c ∈ cs →
        c.orDepth ≤ cs.foldr (fun x acc => max x.orDepth acc) 0 := by
      intro c hc
      induction cs with
      | nil => simp at hc
      | cons a rest ih =>
        rcases List.mem_cons.1 hc with rfl | hc
        · exact le_max_left _ _
        · exact (ih hc).trans (le_max_right _ _)
    have hU : ∀ u ∈ (cs.toFinset.image (restrict σ)).biUnion MFormula.disjuncts,
        u.orDepth ≤ cs.foldr (fun x acc => max x.orDepth acc) 0 := by
      intro u hu
      obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      exact (orDepth_le_of_mem_disjuncts hus).trans
        ((orDepth_restrict_le σ c).trans (hmem_fold (List.mem_toFinset.1 hc)))
    have hc'_le : (MFormula.mkOr (cs.toFinset.image (restrict σ))).orDepth ≤
        (MFormula.disj cs).orDepth := by
      rw [MFormula.mkOr_eq_ite]
      split_ifs with ht h0 h1
      · simp
      · simp
      · have hmem := MFormula.choose_mem_of_card_eq_one h1
        rw [MFormula.orDepth_disj]
        exact (hU _ hmem).trans (Nat.le_add_left _ 1)
      · simp only [MFormula.orDepth_disj]
        exact Nat.add_le_add_left (hfold_le _ _ fun u hu => hU u (Finset.mem_toList.1 hu)) 1
    exact (orDepth_applyWeakening_le σ _).trans hc'_le
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- Helper: when every `c ∈ cs` is `var` or `neg`, the disjuncts of `cs.toFinset.image (restrict σ)`
are a subset of `cs.toFinset.image (restrict σ)`. -/
theorem biUnion_disjuncts_image_restrict_subset (σ : FormulaAssignment V)
    {cs : List (MFormula V)} (hcs : ∀ c ∈ cs, c.isAtomicOrNeg = true) :
    (cs.toFinset.image (restrict σ)).biUnion MFormula.disjuncts ⊆
      cs.toFinset.image (restrict σ) := by
  intro u hu
  obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
  have hnot := restrict_not_disj_of_isAtomicOrNeg σ (hcs c (List.mem_toFinset.1 hc))
  cases hrc : restrict σ c with
  | const b =>
    rw [hrc] at hus
    cases b
    · simp at hus
    · simp only [MFormula.disjuncts_const_true, Finset.mem_singleton] at hus
      subst hus
      exact Finset.mem_image.2 ⟨c, hc, hrc⟩
  | var v =>
    rw [hrc] at hus
    simp only [MFormula.disjuncts_var, Finset.mem_singleton] at hus; subst hus
    exact Finset.mem_image.2 ⟨c, hc, hrc⟩
  | neg a =>
    rw [hrc] at hus
    simp only [MFormula.disjuncts_neg, Finset.mem_singleton] at hus; subst hus
    exact Finset.mem_image.2 ⟨c, hc, hrc⟩
  | disj us => exact absurd hrc (hnot us)

/-- Restricting a normal formula never increases its top fan-in (`inDegree`). -/
theorem inDegree_restrict_le (σ : FormulaAssignment V) {C : MFormula V} (hC : C.IsNormal) :
    (restrict σ C).inDegree ≤ C.inDegree := by
  classical
  cases C with
  | const _ => rw [restrict_const]
  | var v => rw [restrict]; split_ifs <;> simp
  | neg a =>
    rw [restrict_neg]
    cases restrict σ a <;> simp
  | disj cs =>
    rw [restrict_disj_eq]
    have hsub := biUnion_disjuncts_image_restrict_subset σ fun c hc => (hC.disj_mem hc).2
    have hc'_deg : (MFormula.mkOr (cs.toFinset.image (restrict σ))).inDegree ≤ cs.length := by
      rw [MFormula.mkOr_eq_ite]
      split_ifs with ht h0 h1
      · simp
      · simp
      · have hmem := MFormula.choose_mem_of_card_eq_one h1
        have hnorm := MFormula.mem_biUnion_disjuncts_normal
          (fun s hs => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict σ c)
          ht hmem
        have hdeg : (Finset.card_eq_one.1 h1).choose.inDegree ≤ 1 := by
          cases hx : (Finset.card_eq_one.1 h1).choose with
          | const _ => simp
          | var _ => simp
          | neg _ => simp
          | disj _ => have := hnorm.2; simp [hx] at this
        have := hC.disj_len; omega
      · simp only [MFormula.inDegree_disj, Finset.length_toList]
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (List.toFinset_card_le cs))
    generalize MFormula.mkOr (cs.toFinset.image (restrict σ)) = c' at hc'_deg ⊢
    cases c' with
    | const _ | var _ | neg _ => exact hc'_deg
    | disj us =>
      dsimp only [applyWeakening]
      split_ifs
      · simp
      · exact hc'_deg

/-- Restricting a normal formula never increases `size`, and strictly decreases `size` whenever
`restrict σ C ≠ C`. -/
theorem size_restrict_le_and_lt (σ : FormulaAssignment V) {C : MFormula V} (hC : C.IsNormal) :
    (restrict σ C).size ≤ C.size ∧ (restrict σ C ≠ C → (restrict σ C).size < C.size) := by
  classical
  match C with
  | .const b =>
    rw [restrict_const]
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  | .var v =>
    rw [restrict]
    split_ifs with hex
    · exact ⟨by simp, fun _ => by simp⟩
    · exact ⟨le_rfl, fun h => absurd rfl h⟩
  | .neg a =>
    obtain ⟨hle, hlt⟩ := size_restrict_le_and_lt σ hC.neg_left
    rw [restrict_neg]
    have hsz_neg : (MFormula.neg a).size = 1 + a.size := by simp
    cases ha : restrict σ a with
    | const b =>
      simp only [MFormula.mkNeg_const, MFormula.size_const, hsz_neg]
      exact ⟨by omega, fun _ => by omega⟩
    | var _ | neg _ | disj _ =>
      have hsz_r : (MFormula.mkNeg (restrict σ a)).size = 1 + (restrict σ a).size := by
        rw [ha]; simp
      rw [← ha, hsz_r, hsz_neg]
      refine ⟨by omega, fun hne => ?_⟩
      have hnea : restrict σ a ≠ a := by
        intro h
        apply hne
        have hmk : MFormula.mkNeg (restrict σ a) = .neg (restrict σ a) := by rw [ha]; rfl
        rw [hmk, h]
      have := hlt hnea
      omega
  | .disj cs =>
    have hcs_norm : ∀ c ∈ cs, c.IsNormal := fun c hc => (hC.disj_mem hc).1
    have hcs_at : ∀ c ∈ cs, c.isAtomicOrNeg = true := fun c hc => (hC.disj_mem hc).2
    have hsub := biUnion_disjuncts_image_restrict_subset σ hcs_at
    have hsum_eq : (cs.map MFormula.size).sum = ∑ c ∈ cs.toFinset, c.size := by
      have hnodup : cs.Nodup := by rw [hC.disj_canon]; exact Finset.nodup_toList _
      rw [← List.sum_toFinset _ hnodup]
    have hU_sum : ∀ U : Finset (MFormula V), U ⊆ cs.toFinset.image (restrict σ) →
        ∑ u ∈ U, u.size ≤ ∑ c ∈ cs.toFinset, (restrict σ c).size := by
      intro U hU
      have h1 : ∑ u ∈ U, u.size ≤ ∑ u ∈ cs.toFinset.image (restrict σ), u.size :=
        Finset.sum_le_sum_of_subset hU
      exact h1.trans (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
    have hcs_sum_le : ∑ c ∈ cs.toFinset, (restrict σ c).size ≤ ∑ c ∈ cs.toFinset, c.size :=
      Finset.sum_le_sum fun c hc =>
        (size_restrict_le_and_lt σ (hcs_norm c (List.mem_toFinset.1 hc))).1
    rw [restrict_disj_eq]
    set S := cs.toFinset.image (restrict σ)
    set U := S.biUnion MFormula.disjuncts
    by_cases ht : MFormula.const true ∈ U
    · rw [MFormula.mkOr_eq_const_true ht]; simp [applyWeakening]
    · by_cases h0 : U = ∅
      · rw [MFormula.mkOr_eq_const_false h0]; simp [applyWeakening]
      · by_cases h1 : #U = 1
        · rw [MFormula.mkOr_eq_choose ht h0 h1]
          set x := (Finset.card_eq_one.1 h1).choose
          have hxU : x ∈ U := MFormula.choose_mem_of_card_eq_one h1
          have hxnorm := MFormula.mem_biUnion_disjuncts_normal
            (fun s hs => by obtain ⟨c, -, rfl⟩ :=
              Finset.mem_image.1 hs; exact isNormal_restrict σ c)
            ht hxU
          have hnotd : ∀ us, x ≠ MFormula.disj us := fun us heq => by
            have := hxnorm.2; simp [heq] at this
          rw [applyWeakening_eq_self_of_ne_disj σ hnotd]
          have hxS : x ∈ S := hsub hxU
          obtain ⟨c₀, hc₀, hc₀eq⟩ := Finset.mem_image.1 hxS
          have hlt_sz : x.size < (MFormula.disj cs).size := by
            rw [← hc₀eq]
            have hle0 := (size_restrict_le_and_lt σ (hcs_norm c₀ (List.mem_toFinset.1 hc₀))).1
            have hle1 : c₀.size ≤ ∑ c ∈ cs.toFinset, c.size :=
              Finset.single_le_sum (f := MFormula.size) (fun _ _ => Nat.zero_le _) hc₀
            simp [hsum_eq]; omega
          exact ⟨hlt_sz.le, fun _ => hlt_sz⟩
        · have hmkD : MFormula.mkOr S = .disj U.toList := MFormula.mkOr_eq_disj ht h0 h1
          rw [hmkD]
          dsimp only [applyWeakening]
          split_ifs with hwk
          · simp only [MFormula.size_const, MFormula.size_disj]
            exact ⟨Nat.zero_le _, fun _ => by omega⟩
          · have hUsz : (U.toList.map MFormula.size).sum = ∑ u ∈ U, u.size := by
              rw [← List.sum_toFinset _ (Finset.nodup_toList U), Finset.toList_toFinset]
            have hle_all : (MFormula.disj U.toList).size ≤ (MFormula.disj cs).size := by
              simp [hUsz, hsum_eq]
              have := hU_sum U hsub
              omega
            refine ⟨hle_all, fun hne => ?_⟩
            by_cases hall : ∀ c ∈ cs, restrict σ c = c
            · exfalso
              have hUeq : U = cs.toFinset := by
                ext u
                simp only [U, S, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
                constructor
                · rintro ⟨_, ⟨c, hc, rfl⟩, hus⟩
                  rw [hall c hc] at hus
                  have hat := hcs_at c hc
                  cases c with
                  | const _ => simp at hat
                  | var _ =>
                    simp only [MFormula.disjuncts_var, Finset.mem_singleton] at hus
                    exact hus ▸ hc
                  | neg _ =>
                    simp only [MFormula.disjuncts_neg, Finset.mem_singleton] at hus
                    exact hus ▸ hc
                  | disj _ => simp at hat
                · intro hu
                  refine ⟨u, ⟨u, hu, hall u hu⟩, ?_⟩
                  have hat := hcs_at u hu
                  cases u <;> simp at hat ⊢
              apply hne
              congr 1
              rw [hUeq, ← hC.disj_canon]
            · push Not at hall
              obtain ⟨c₀, hc₀, hc₀ne⟩ := hall
              have hlt0 := (size_restrict_le_and_lt σ (hcs_norm c₀ hc₀)).2 hc₀ne
              have hsum_lt : ∑ c ∈ cs.toFinset, (restrict σ c).size <
                  ∑ c ∈ cs.toFinset, c.size :=
                Finset.sum_lt_sum (fun c hc =>
                    (size_restrict_le_and_lt σ (hcs_norm c (List.mem_toFinset.1 hc))).1)
                  ⟨c₀, List.mem_toFinset.2 hc₀, hlt0⟩
              simp [hUsz, hsum_eq]
              have := hU_sum U hsub
              omega
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc₀)
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem hc₀
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- If `restrict σ C = C` for a normal formula `C`, then `restrict σ D = D` for every subformula
`D ∈ C.subformulas`. -/
theorem restrict_eq_self_of_mem_subformulas (σ : FormulaAssignment V) {C D : MFormula V}
    (hC : C.IsNormal) (heq : restrict σ C = C) (hDC : D ∈ C.subformulas) :
    restrict σ D = D := by
  classical
  match C with
  | .const _ =>
    simp only [MFormula.subformulas_const, Finset.mem_singleton] at hDC; subst hDC; exact heq
  | .var _ =>
    simp only [MFormula.subformulas_var, Finset.mem_singleton] at hDC; subst hDC; exact heq
  | .neg a =>
    rw [MFormula.subformulas_neg] at hDC
    rcases Finset.mem_insert.1 hDC with rfl | hDa
    · exact heq
    · have ha_eq : restrict σ a = a := by
        rw [restrict_neg] at heq
        cases ha : restrict σ a with
        | const _ => simp [ha] at heq
        | var _ | neg _ | disj _ =>
          have hmk : MFormula.mkNeg (restrict σ a) = .neg (restrict σ a) := by rw [ha]; rfl
          rw [hmk] at heq
          exact ha.symm.trans (MFormula.neg.inj heq)
      exact restrict_eq_self_of_mem_subformulas σ hC.neg_left ha_eq hDa
  | .disj cs =>
    rcases MFormula.mem_subformulas_disj.1 hDC with rfl | ⟨c, hc, hDc⟩
    · exact heq
    · have hc_eq : restrict σ c = c := by
        by_contra hne
        have hlt := (size_restrict_le_and_lt σ (hC.disj_mem hc).1).2 hne
        have hsub := biUnion_disjuncts_image_restrict_subset σ fun x hx => (hC.disj_mem hx).2
        have hsum_eq : (cs.map MFormula.size).sum = ∑ x ∈ cs.toFinset, x.size := by
          have hnodup : cs.Nodup := by rw [hC.disj_canon]; exact Finset.nodup_toList _
          rw [← List.sum_toFinset _ hnodup]
        have hsum_lt : ∑ x ∈ cs.toFinset, (restrict σ x).size < ∑ x ∈ cs.toFinset, x.size :=
          Finset.sum_lt_sum (fun x hx =>
              (size_restrict_le_and_lt σ (hC.disj_mem (List.mem_toFinset.1 hx)).1).1)
            ⟨c, List.mem_toFinset.2 hc, hlt⟩
        have hsz : (restrict σ (.disj cs)).size = (MFormula.disj cs).size :=
          congrArg MFormula.size heq
        rw [restrict_disj_eq] at heq hsz
        set S := cs.toFinset.image (restrict σ)
        set U := S.biUnion MFormula.disjuncts
        rw [MFormula.mkOr_eq_ite] at heq hsz
        split_ifs at heq hsz with ht h0 h1
        · simp [applyWeakening] at heq
        · simp [applyWeakening] at heq
        · have hxU : (Finset.card_eq_one.1 h1).choose ∈ U := MFormula.choose_mem_of_card_eq_one h1
          have hxnorm := MFormula.mem_biUnion_disjuncts_normal
            (fun s hs => by obtain ⟨x, -, rfl⟩ :=
              Finset.mem_image.1 hs; exact isNormal_restrict σ x)
            ht hxU
          have hnotd : ∀ us, (Finset.card_eq_one.1 h1).choose ≠ MFormula.disj us := fun us h => by
            have := hxnorm.2; simp [h] at this
          rw [applyWeakening_eq_self_of_ne_disj σ hnotd] at heq
          exact hnotd cs heq
        · dsimp only [applyWeakening] at heq hsz
          split_ifs at heq hsz
          have hUsz : ((S.biUnion MFormula.disjuncts).toList.map MFormula.size).sum =
              ∑ u ∈ U, u.size := by
            rw [← List.sum_toFinset _ (Finset.nodup_toList U), Finset.toList_toFinset]
          have h1' : ∑ u ∈ U, u.size ≤ ∑ x ∈ cs.toFinset, (restrict σ x).size :=
            (Finset.sum_le_sum_of_subset hsub).trans
              (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
          simp only [MFormula.size_disj, hUsz, hsum_eq] at hsz
          omega
      exact restrict_eq_self_of_mem_subformulas σ (hC.disj_mem hc).1 hc_eq hDc
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf; omega

/-- If `(D, α) ∈ σ.pairs` and `D ∈ C.subformulas` (for normal `C`), then `restrict σ C` is
strictly smaller than `C`! -/
theorem size_restrict_lt_of_mem_subformulas (σ : FormulaAssignment V) {C D : MFormula V} {α : Bool}
    (hC : C.IsNormal) (hDσ : (D, α) ∈ σ.pairs) (hDC : D ∈ C.subformulas) :
    (restrict σ C).size < C.size := by
  classical
  apply (size_restrict_le_and_lt σ hC).2
  intro heq
  have hDeq : restrict σ D = D := restrict_eq_self_of_mem_subformulas σ hC heq hDC
  rcases σ.valid_top (D, α) hDσ with ⟨v, hDv⟩ | ⟨ds, hDd, hα⟩
  · subst hDv
    rw [restrict_var_of_mem σ hDσ] at hDeq
    simp at hDeq
  · dsimp only at hDd hα
    subst hDd hα
    have hDnorm := σ.normal_dom (.disj ds, true) hDσ
    have hall : ∀ c ∈ ds, restrict σ c = c := fun c hc =>
      restrict_eq_self_of_mem_subformulas σ hDnorm hDeq
        (MFormula.mem_subformulas_disj.2 (Or.inr ⟨c, hc, c.self_mem_subformulas⟩))
    have himg : ds.toFinset.image (restrict σ) = ds.toFinset := by
      ext x; simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩; rwa [hall c hc]
      · intro hx; exact ⟨x, hx, hall x hx⟩
    have hmk : MFormula.mkOr (ds.toFinset.image (restrict σ)) = MFormula.disj ds := by
      rw [himg, mkOr_toFinset_of_normal_disj hDnorm]
    rw [restrict_disj_eq, hmk] at hDeq
    dsimp only [applyWeakening] at hDeq
    have hcond : ∃ ds', (MFormula.disj ds', true) ∈ σ.pairs ∧ ds'.toFinset ⊆ ds.toFinset :=
      ⟨ds, hDσ, Subset.rfl⟩
    simp only [hcond, ↓reduceIte] at hDeq
    simp at hDeq

/-- Every non-constant subformula of `restrict σ C` (for normal `C`) is `restrict σ D` for some
non-constant subformula `D ∈ C.subformulas`. -/
theorem mem_subformulas_restrict (σ : FormulaAssignment V) {C x : MFormula V} (hC : C.IsNormal)
    (hx : x ∈ (restrict σ C).subformulas) (hnc : x.isConst = false) :
    ∃ D ∈ C.subformulas, D.isConst = false ∧ restrict σ D = x := by
  classical
  match C with
  | .const b =>
    rw [restrict_const] at hx
    simp only [MFormula.subformulas_const, Finset.mem_singleton] at hx
    subst hx; simp at hnc
  | .var v =>
    rw [restrict] at hx
    split_ifs at hx with hex
    · simp only [MFormula.subformulas_const, Finset.mem_singleton] at hx
      subst hx; simp at hnc
    · simp only [MFormula.subformulas_var, Finset.mem_singleton] at hx
      subst hx
      exact ⟨.var v, MFormula.self_mem_subformulas _, rfl,
        by rw [restrict]; simp only [hex, ↓reduceDIte]⟩
  | .neg a =>
    rw [restrict_neg] at hx
    cases ha : restrict σ a with
    | const b =>
      simp only [ha, MFormula.mkNeg_const, MFormula.subformulas_const, Finset.mem_singleton] at hx
      subst hx; simp at hnc
    | var _ | neg _ | disj _ =>
      have hx' : x ∈ insert (MFormula.neg (restrict σ a)) (restrict σ a).subformulas := by
        rw [ha] at hx ⊢
        simpa using hx
      rcases Finset.mem_insert.1 hx' with rfl | hxs
      · exact ⟨.neg a, MFormula.self_mem_subformulas _, rfl, by rw [restrict_neg, ha]; rfl⟩
      · obtain ⟨D, hDa, hDnc, hDx⟩ := mem_subformulas_restrict σ hC.neg_left hxs hnc
        exact ⟨D, by rw [MFormula.subformulas_neg]; exact Finset.mem_insert_of_mem hDa, hDnc, hDx⟩
  | .disj cs =>
    by_cases htop : x = restrict σ (.disj cs)
    · exact ⟨.disj cs, MFormula.self_mem_subformulas _, rfl, htop.symm⟩
    · have hsub := biUnion_disjuncts_image_restrict_subset σ fun c hc => (hC.disj_mem hc).2
      rw [restrict_disj_eq] at hx htop
      set S := cs.toFinset.image (restrict σ)
      set U := S.biUnion MFormula.disjuncts
      rw [MFormula.mkOr_eq_ite] at hx htop
      split_ifs at hx htop with ht h0 h1
      · simp only [applyWeakening, MFormula.subformulas_const, Finset.mem_singleton] at hx
        subst hx; simp at hnc
      · simp only [applyWeakening, MFormula.subformulas_const, Finset.mem_singleton] at hx
        subst hx; simp at hnc
      · set y := (Finset.card_eq_one.1 h1).choose
        have hyU : y ∈ U := MFormula.choose_mem_of_card_eq_one h1
        have hynorm := MFormula.mem_biUnion_disjuncts_normal
          (fun s hs => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict σ c)
          ht hyU
        have hnotd : ∀ us, y ≠ MFormula.disj us := fun us heq => by
          have := hynorm.2; simp [heq] at this
        rw [applyWeakening_eq_self_of_ne_disj σ hnotd] at hx
        obtain ⟨c, hc1, hcy⟩ := Finset.mem_image.1 (hsub hyU)
        obtain ⟨D, hDc, hDnc, hDx⟩ := mem_subformulas_restrict σ
          (hC.disj_mem (List.mem_toFinset.1 hc1)).1 (hcy ▸ hx) hnc
        exact ⟨D, MFormula.mem_subformulas_disj.2 (Or.inr ⟨c, List.mem_toFinset.1 hc1, hDc⟩),
          hDnc, hDx⟩
      · dsimp only [applyWeakening] at hx htop
        split_ifs at hx htop
        · simp only [MFormula.subformulas_const, Finset.mem_singleton] at hx
          subst hx; simp at hnc
        · rcases MFormula.mem_subformulas_disj.1 hx with rfl | ⟨u, hu, hxu⟩
          · exact absurd rfl htop
          · obtain ⟨c, hc2, hcu⟩ := Finset.mem_image.1 (hsub (Finset.mem_toList.1 hu))
            obtain ⟨D, hDc, hDnc, hDx⟩ := mem_subformulas_restrict σ
              (hC.disj_mem (List.mem_toFinset.1 hc2)).1 (hcu ▸ hxu) hnc
            exact ⟨D, MFormula.mem_subformulas_disj.2 (Or.inr ⟨c, List.mem_toFinset.1 hc2, hDc⟩),
              hDnc, hDx⟩
termination_by sizeOf C
decreasing_by
  · simp_wf
  · simp_wf
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc1)
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc2)
    simp_wf; omega

/-! ### Lemma 25 (Idempotence) and Lemma 26 (Distributivity) -/

/-- Combined inductive invariant for idempotence of `restrict σ` (`new1.tex:540-546`). -/
private theorem restrict_idempotent_aux (σ : FormulaAssignment V) (C : MFormula V) :
    restrict σ (restrict σ C) = restrict σ C ∧
    ∀ u ∈ (restrict σ C).disjuncts, u ≠ .const true → restrict σ u = u := by
  classical
  match C with
  | .const b =>
    rw [restrict_const]
    refine ⟨restrict_const σ b, fun u hu hne => ?_⟩
    cases b
    · simp at hu
    · simp only [MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; exact absurd hu hne
  | .var v =>
    by_cases hex : ∃ b, (MFormula.var v, b) ∈ σ.pairs
    · obtain ⟨b, hb⟩ := hex
      rw [restrict_var_of_mem σ hb, restrict_const]
      refine ⟨rfl, fun u hu hne => ?_⟩
      cases b
      · simp at hu
      · simp only [MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; exact absurd hu hne
    · push Not at hex
      rw [restrict_var_of_notMem σ hex]
      refine ⟨restrict_var_of_notMem σ hex, fun u hu _ => ?_⟩
      simp only [MFormula.disjuncts_var, Finset.mem_singleton] at hu; subst hu
      exact restrict_var_of_notMem σ hex
  | .neg a =>
    have iha := restrict_idempotent_aux σ a
    rw [restrict_neg]
    cases ha : restrict σ a with
    | const b =>
      rw [MFormula.mkNeg_const, restrict_const]
      refine ⟨rfl, fun u hu hne => ?_⟩
      cases b
      · simp only [Bool.not_false, MFormula.disjuncts_const_true, Finset.mem_singleton] at hu
        exact absurd hu hne
      · simp at hu
    | var _ | neg _ | disj _ =>
      have hmk : MFormula.mkNeg (restrict σ a) = .neg (restrict σ a) := by rw [ha]; rfl
      rw [← ha, hmk]
      have heq : restrict σ (.neg (restrict σ a)) = .neg (restrict σ a) := by
        rw [restrict_neg, iha.1, ha]; rfl
      refine ⟨heq, fun u hu _ => ?_⟩
      simp only [MFormula.disjuncts_neg, Finset.mem_singleton] at hu; subst hu
      exact heq
  | .disj cs =>
    rw [restrict_disj_eq]
    set S := cs.toFinset.image (restrict σ)
    set U := S.biUnion MFormula.disjuncts
    have hSnorm : ∀ s ∈ S, s.IsNormal := by
      intro s hs; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict σ c
    by_cases ht : MFormula.const true ∈ U
    · rw [MFormula.mkOr_eq_const_true ht]
      simp only [applyWeakening]
      rw [restrict_const]
      refine ⟨rfl, fun u hu hne => ?_⟩
      simp only [MFormula.disjuncts_const_true, Finset.mem_singleton] at hu
      exact absurd hu hne
    · have hU_fix : ∀ u ∈ U, restrict σ u = u := by
        intro u hu
        obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
        exact (restrict_idempotent_aux σ c).2 u hus (fun heq => ht (heq ▸ hu))
      by_cases h0 : U = ∅
      · rw [MFormula.mkOr_eq_const_false h0]
        simp only [applyWeakening]
        rw [restrict_const]
        exact ⟨rfl, fun u hu _ => by simp at hu⟩
      · by_cases h1 : #U = 1
        · rw [MFormula.mkOr_eq_choose ht h0 h1]
          set x := (Finset.card_eq_one.1 h1).choose
          have hxU : x ∈ U := MFormula.choose_mem_of_card_eq_one h1
          have hxnorm := MFormula.mem_biUnion_disjuncts_normal hSnorm ht hxU
          have hnotd : ∀ us, x ≠ MFormula.disj us := fun us heq => by
            have := hxnorm.2; simp [heq] at this
          rw [applyWeakening_eq_self_of_ne_disj σ hnotd]
          refine ⟨hU_fix x hxU, fun u hu _ => ?_⟩
          have hxd : x.disjuncts = {x} := by
            cases hx : x with
            | const _ | disj _ => have := hxnorm.2; simp [hx] at this
            | var _ | neg _ => rfl
          rw [hxd, Finset.mem_singleton] at hu; subst hu
          exact hU_fix x hxU
        · have hmkD : MFormula.mkOr S = .disj U.toList := MFormula.mkOr_eq_disj ht h0 h1
          rw [hmkD]
          dsimp only [applyWeakening]
          split_ifs with hwk
          · refine ⟨restrict_const σ true, fun u hu hne => ?_⟩
            simp only [MFormula.disjuncts_const_true, Finset.mem_singleton] at hu
            exact absurd hu hne
          · have himg : U.toList.toFinset.image (restrict σ) = U := by
              ext u
              simp only [Finset.mem_image, Finset.toList_toFinset]
              constructor
              · rintro ⟨a, ha, rfl⟩; rwa [hU_fix a ha]
              · intro hu; exact ⟨u, hu, hU_fix u hu⟩
            have hbi : U.biUnion MFormula.disjuncts = U := by
              ext u
              simp only [Finset.mem_biUnion]
              constructor
              · rintro ⟨a, ha, hua⟩
                have hat := (MFormula.mem_biUnion_disjuncts_normal hSnorm ht ha).2
                cases a with
                | const _ | disj _ => simp at hat
                | var _ | neg _ =>
                  simp only [MFormula.disjuncts_var, MFormula.disjuncts_neg,
                    Finset.mem_singleton] at hua
                  exact hua ▸ ha
              · intro hu
                refine ⟨u, hu, ?_⟩
                have hat := (MFormula.mem_biUnion_disjuncts_normal hSnorm ht hu).2
                cases u with
                | const _ | disj _ => simp at hat
                | var _ | neg _ => simp
            have hmkU : MFormula.mkOr (U.toList.toFinset.image (restrict σ)) =
                MFormula.disj U.toList := by
              rw [himg, MFormula.mkOr_eq_disj (hbi.symm ▸ ht) (hbi.symm ▸ h0) (hbi.symm ▸ h1), hbi]
            refine ⟨?_, fun u hu _ => hU_fix u (by simpa [U] using hu)⟩
            rw [restrict_disj_eq, hmkU]
            dsimp only [applyWeakening]
            simp only [hwk, ↓reduceIte]
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- **Lemma 25 (`lem:restriction is idempotent`, `new1.tex:540-543`)**: applying any formula
assignment `σ` twice produces the exact same formula: `(C|_σ)|_σ = C|_σ`. -/
theorem restrict_idempotent (σ : FormulaAssignment V) (C : MFormula V) :
    restrict σ (restrict σ C) = restrict σ C :=
  (restrict_idempotent_aux σ C).1

/-- Every non-`true` disjunct of `restrict σ C` is a fixed point of `restrict σ`. -/
theorem restrict_disjunct_fixed (σ : FormulaAssignment V) {C u : MFormula V}
    (hu : u ∈ (restrict σ C).disjuncts) (hne : u ≠ .const true) :
    restrict σ u = u :=
  (restrict_idempotent_aux σ C).2 u hu hne

/-- General distributivity of `restrict σ` over `mkOr S` for any finite set `S` of normal
formulas. -/
theorem restrict_mkOr (σ : FormulaAssignment V) {S : Finset (MFormula V)}
    (hS : ∀ s ∈ S, s.IsNormal) :
    restrict σ (MFormula.mkOr S) = restrict σ (MFormula.mkOr (S.image (restrict σ))) := by
  classical
  set U := S.biUnion MFormula.disjuncts
  set S' := S.image (restrict σ)
  set U' := S'.biUnion MFormula.disjuncts
  have hS'norm : ∀ s ∈ S', s.IsNormal := by
    intro s hs; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict σ a
  by_cases htU : MFormula.const true ∈ U
  · have hL : MFormula.mkOr S = .const true := MFormula.mkOr_eq_const_true htU
    obtain ⟨s, hsS, hst⟩ := Finset.mem_biUnion.1 htU
    have hs_eq : s = .const true := by
      have hsn := hS s hsS
      cases s with
      | const b => cases b <;> simp at hst; rfl
      | var _ => simp at hst
      | neg _ => simp at hst
      | disj cs =>
        simp only [MFormula.disjuncts_disj, List.mem_toFinset] at hst
        have := (hsn.disj_mem hst).2; simp at this
    have htU' : MFormula.const true ∈ U' := by
      refine Finset.mem_biUnion.2 ⟨.const true, ?_, by simp⟩
      exact Finset.mem_image.2 ⟨s, hsS, by rw [hs_eq, restrict_const]⟩
    have hR : MFormula.mkOr S' = .const true := MFormula.mkOr_eq_const_true htU'
    rw [hL, hR]
  · set Uimg := (U.image (restrict σ)).biUnion MFormula.disjuncts
    have hUnorm : ∀ u ∈ U, u.IsNormal ∧ u.isAtomicOrNeg = true :=
      fun u hu => MFormula.mem_biUnion_disjuncts_normal hS htU hu
    by_cases htU' : MFormula.const true ∈ U'
    · have hR : MFormula.mkOr S' = .const true := MFormula.mkOr_eq_const_true htU'
      rw [hR, restrict_const]
      obtain ⟨r, hrS', hrt⟩ := Finset.mem_biUnion.1 htU'
      obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hrS'
      have hrs_true : restrict σ s = .const true := by
        have hrn := isNormal_restrict σ s
        cases hr : restrict σ s with
        | const b => rw [hr] at hrt; cases b <;> simp at hrt; rfl
        | var _ => rw [hr] at hrt; simp at hrt
        | neg _ => rw [hr] at hrt; simp at hrt
        | disj us =>
          rw [hr] at hrt hrn
          simp only [MFormula.disjuncts_disj, List.mem_toFinset] at hrt
          have := (hrn.disj_mem hrt).2; simp at this
      have hsn := hS s hsS
      cases s with
      | const b =>
        cases b
        · rw [restrict_const] at hrs_true; simp at hrs_true
        · exfalso; exact htU (Finset.mem_biUnion.2 ⟨.const true, hsS, by simp⟩)
      | var v =>
        have hvU : MFormula.var v ∈ U :=
          Finset.mem_biUnion.2 ⟨.var v, hsS, by simp⟩
        have htImg : MFormula.const true ∈ Uimg :=
          Finset.mem_biUnion.2 ⟨.const true, Finset.mem_image.2 ⟨.var v, hvU, hrs_true⟩,
            by simp⟩
        have h0 : S.biUnion MFormula.disjuncts ≠ ∅ := fun h =>
          Finset.notMem_empty _ (by
            change MFormula.var v ∈ S.biUnion MFormula.disjuncts at hvU; rwa [h] at hvU)
        by_cases h1 : #(S.biUnion MFormula.disjuncts) = 1
        · rw [MFormula.mkOr_eq_choose htU h0 h1]
          have hx : (Finset.card_eq_one.1 h1).choose = .var v := by
            have hspec := (Finset.card_eq_one.1 h1).choose_spec
            change MFormula.var v ∈ S.biUnion MFormula.disjuncts at hvU
            rw [hspec, Finset.mem_singleton] at hvU; exact hvU.symm
          rw [hx]; exact hrs_true
        · rw [MFormula.mkOr_eq_disj htU h0 h1, restrict_disj_eq]
          have hmk1 : MFormula.mkOr (U.toList.toFinset.image (restrict σ)) = .const true := by
            exact MFormula.mkOr_eq_const_true (by simpa [Finset.toList_toFinset, Uimg] using htImg)
          change applyWeakening σ (MFormula.mkOr (U.toList.toFinset.image (restrict σ))) = _
          rw [hmk1]; rfl
      | neg a =>
        have haU : MFormula.neg a ∈ U :=
          Finset.mem_biUnion.2 ⟨.neg a, hsS, by simp⟩
        have htImg : MFormula.const true ∈ Uimg :=
          Finset.mem_biUnion.2 ⟨.const true, Finset.mem_image.2 ⟨.neg a, haU, hrs_true⟩,
            by simp⟩
        have h0 : S.biUnion MFormula.disjuncts ≠ ∅ := fun h =>
          Finset.notMem_empty _ (by
            change MFormula.neg a ∈ S.biUnion MFormula.disjuncts at haU; rwa [h] at haU)
        by_cases h1 : #(S.biUnion MFormula.disjuncts) = 1
        · rw [MFormula.mkOr_eq_choose htU h0 h1]
          have hx : (Finset.card_eq_one.1 h1).choose = .neg a := by
            have hspec := (Finset.card_eq_one.1 h1).choose_spec
            change MFormula.neg a ∈ S.biUnion MFormula.disjuncts at haU
            rw [hspec, Finset.mem_singleton] at haU; exact haU.symm
          rw [hx]; exact hrs_true
        · rw [MFormula.mkOr_eq_disj htU h0 h1, restrict_disj_eq]
          have hmk1 : MFormula.mkOr (U.toList.toFinset.image (restrict σ)) = .const true := by
            exact MFormula.mkOr_eq_const_true (by simpa [Finset.toList_toFinset, Uimg] using htImg)
          change applyWeakening σ (MFormula.mkOr (U.toList.toFinset.image (restrict σ))) = _
          rw [hmk1]; rfl
      | disj cs =>
        have hcsU : cs.toFinset ⊆ U := fun c hc =>
          Finset.mem_biUnion.2 ⟨.disj cs, hsS, by simpa using hc⟩
        have hcardU : 2 ≤ #U := by
          have hcardcs : 2 ≤ #cs.toFinset := by
            have hlen : #cs.toFinset = cs.length := by
              rw [← Finset.length_toList cs.toFinset, ← hsn.disj_canon]
            rw [hlen]; exact hsn.disj_len
          exact hcardcs.trans (Finset.card_le_card hcsU)
        have hmkS : MFormula.mkOr S = .disj U.toList :=
          MFormula.mkOr_eq_disj htU
            (by intro h; change U = ∅ at h; rw [h] at hcardU; simp at hcardU)
            (by change #U ≠ 1; omega)
        rw [hmkS, restrict_disj_eq]
        rw [restrict_disj_eq] at hrs_true
        have hcs_sub_Uimg : (cs.toFinset.image (restrict σ)).biUnion MFormula.disjuncts ⊆ Uimg :=
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.image_subset_image hcsU)
        by_cases htImg : MFormula.const true ∈ Uimg
        · have hmk1 : MFormula.mkOr (U.toList.toFinset.image (restrict σ)) = .const true := by
            exact MFormula.mkOr_eq_const_true (by simpa [Finset.toList_toFinset, Uimg] using htImg)
          rw [hmk1]; rfl
        · have hnt_cs : MFormula.const true ∉
              (cs.toFinset.image (restrict σ)).biUnion MFormula.disjuncts :=
            fun h => htImg (hcs_sub_Uimg h)
          cases hc's : MFormula.mkOr (cs.toFinset.image (restrict σ)) with
          | const b =>
            rw [hc's] at hrs_true; cases b
            · simp [applyWeakening] at hrs_true
            · exfalso
              have hdisj_cs := MFormula.disjuncts_mkOr_of_not_mem
                (fun x hx => by obtain ⟨c, -, rfl⟩ :=
                  Finset.mem_image.1 hx; exact isNormal_restrict σ c)
                hnt_cs
              rw [hc's] at hdisj_cs
              exact hnt_cs (hdisj_cs ▸ Finset.mem_singleton_self _)
          | var _ | neg _ => rw [hc's] at hrs_true; simp [applyWeakening] at hrs_true
          | disj us =>
            rw [hc's] at hrs_true
            dsimp only [applyWeakening] at hrs_true
            split_ifs at hrs_true with hwk
            obtain ⟨ds, hds_mem, hds_sub⟩ := hwk
            have hus_sub : us.toFinset ⊆ Uimg := by
              have hdisj_cs := MFormula.disjuncts_mkOr_of_not_mem
                (fun x hx => by obtain ⟨c, -, rfl⟩ :=
                  Finset.mem_image.1 hx; exact isNormal_restrict σ c)
                hnt_cs
              rw [hc's, MFormula.disjuncts_disj] at hdisj_cs
              exact hdisj_cs ▸ hcs_sub_Uimg
            have hds_norm := σ.normal_dom (.disj ds, true) hds_mem
            have hcard_Uimg : 2 ≤ #Uimg := by
              have hcardds : 2 ≤ #ds.toFinset := by
                have hlen : #ds.toFinset = ds.length := by
                  rw [← Finset.length_toList ds.toFinset, ← hds_norm.disj_canon]
                rw [hlen]; exact hds_norm.disj_len
              exact hcardds.trans (Finset.card_le_card (hds_sub.trans hus_sub))
            have hmkUimg : MFormula.mkOr (U.toList.toFinset.image (restrict σ)) =
                .disj Uimg.toList := by
              rw [Finset.toList_toFinset]
              exact MFormula.mkOr_eq_disj htImg
                (by intro h; change Uimg = ∅ at h; rw [h] at hcard_Uimg; simp at hcard_Uimg)
                (by change #Uimg ≠ 1; omega)
            rw [hmkUimg]
            dsimp only [applyWeakening]
            have hcond : ∃ ds', (MFormula.disj ds', true) ∈ σ.pairs ∧
                ds'.toFinset ⊆ Uimg.toList.toFinset :=
              ⟨ds, hds_mem, by simpa using hds_sub.trans hus_sub⟩
            simp only [hcond, ↓reduceIte]
    · -- `const true ∉ U'` and `const true ∉ U`, so `U' = Uimg`!
      have hU'_eq : U' = Uimg := by
        ext u
        simp only [U', S', Uimg, U, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨s, hsS, rfl⟩, hus⟩
          have hnottrue : restrict σ s ≠ .const true := fun heq =>
            htU' (Finset.mem_biUnion.2 ⟨.const true, Finset.mem_image.2 ⟨s, hsS, heq⟩,
              by simp⟩)
          have hsn := hS s hsS
          cases s with
          | const b =>
            cases b
            · rw [restrict_const] at hus; simp at hus
            · exact absurd (restrict_const σ true) hnottrue
          | var v =>
            exact ⟨restrict σ (.var v), ⟨.var v, ⟨.var v, hsS, by simp⟩, rfl⟩,
              hus⟩
          | neg a =>
            exact ⟨restrict σ (.neg a), ⟨.neg a, ⟨.neg a, hsS, by simp⟩, rfl⟩,
              hus⟩
          | disj cs =>
            rw [restrict_disj_eq] at hus hnottrue
            have hnt_cs : MFormula.const true ∉
                (cs.toFinset.image (restrict σ)).biUnion MFormula.disjuncts := by
              intro hct
              have hmk1 : MFormula.mkOr (cs.toFinset.image (restrict σ)) = .const true := by
                exact MFormula.mkOr_eq_const_true hct
              rw [hmk1] at hnottrue; exact hnottrue rfl
            have hcs_eq : applyWeakening σ (MFormula.mkOr (cs.toFinset.image (restrict σ))) =
                MFormula.mkOr (cs.toFinset.image (restrict σ)) := by
              generalize MFormula.mkOr (cs.toFinset.image (restrict σ)) = c' at hnottrue ⊢
              cases c' with
              | const _ | var _ | neg _ => rfl
              | disj vs =>
                dsimp only [applyWeakening] at hnottrue ⊢
                split_ifs at hnottrue ⊢
                · exact absurd rfl hnottrue
                · rfl
            rw [hcs_eq, MFormula.disjuncts_mkOr_of_not_mem
              (fun x hx => by obtain ⟨c, -, rfl⟩ :=
                Finset.mem_image.1 hx; exact isNormal_restrict σ c)
              hnt_cs] at hus
            obtain ⟨y, hy, huy⟩ := Finset.mem_biUnion.1 hus
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
            exact ⟨restrict σ c, ⟨c, ⟨.disj cs, hsS, by simpa using hc⟩, rfl⟩,
              huy⟩
        · rintro ⟨_, ⟨a, ⟨s, hsS, has⟩, rfl⟩, hua⟩
          have hnottrue : restrict σ s ≠ .const true := fun heq =>
            htU' (Finset.mem_biUnion.2 ⟨.const true, Finset.mem_image.2 ⟨s, hsS, heq⟩,
              by simp⟩)
          have hsn := hS s hsS
          cases s with
          | const b =>
            cases b
            · simp at has
            · exact absurd (restrict_const σ true) hnottrue
          | var v =>
            simp only [MFormula.disjuncts_var, Finset.mem_singleton] at has; subst has
            exact ⟨restrict σ (.var v), ⟨.var v, hsS, rfl⟩, hua⟩
          | neg b =>
            simp only [MFormula.disjuncts_neg, Finset.mem_singleton] at has; subst has
            exact ⟨restrict σ (.neg b), ⟨.neg b, hsS, rfl⟩, hua⟩
          | disj cs =>
            simp only [MFormula.disjuncts_disj, List.mem_toFinset] at has
            refine ⟨restrict σ (.disj cs), ⟨.disj cs, hsS, rfl⟩, ?_⟩
            rw [restrict_disj_eq] at hnottrue ⊢
            have hnt_cs : MFormula.const true ∉
                (cs.toFinset.image (restrict σ)).biUnion MFormula.disjuncts := by
              intro hct
              have hmk1 : MFormula.mkOr (cs.toFinset.image (restrict σ)) = .const true := by
                exact MFormula.mkOr_eq_const_true hct
              rw [hmk1] at hnottrue; exact hnottrue rfl
            have hcs_eq : applyWeakening σ (MFormula.mkOr (cs.toFinset.image (restrict σ))) =
                MFormula.mkOr (cs.toFinset.image (restrict σ)) := by
              generalize MFormula.mkOr (cs.toFinset.image (restrict σ)) = c' at hnottrue ⊢
              cases c' with
              | const _ | var _ | neg _ => rfl
              | disj vs =>
                dsimp only [applyWeakening] at hnottrue ⊢
                split_ifs at hnottrue ⊢
                · exact absurd rfl hnottrue
                · rfl
            rw [hcs_eq, MFormula.disjuncts_mkOr_of_not_mem
              (fun x hx => by obtain ⟨c, -, rfl⟩ :=
                Finset.mem_image.1 hx; exact isNormal_restrict σ c)
              hnt_cs]
            exact Finset.mem_biUnion.2 ⟨restrict σ a,
              Finset.mem_image.2 ⟨a, List.mem_toFinset.2 has, rfl⟩, hua⟩
      have hU'_fix : ∀ u ∈ U', restrict σ u = u := by
        intro u hu
        obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hr
        exact restrict_disjunct_fixed σ hur (fun h => htU' (h ▸ hu))
      by_cases h0 : U = ∅
      · have hL : MFormula.mkOr S = .const false := MFormula.mkOr_eq_const_false h0
        have hU'0 : U' = ∅ := by rw [hU'_eq]; simp [Uimg, h0]
        have hR : MFormula.mkOr S' = .const false := MFormula.mkOr_eq_const_false hU'0
        rw [hL, hR]
      · by_cases h1 : #U = 1
        · set x := (Finset.card_eq_one.1 h1).choose
          have hxspec : U = {x} := (Finset.card_eq_one.1 h1).choose_spec
          have hL : MFormula.mkOr S = x := MFormula.mkOr_eq_choose htU h0 h1
          have hR_bi : S'.biUnion MFormula.disjuncts =
              ({restrict σ x} : Finset (MFormula V)).biUnion MFormula.disjuncts := by
            change U' = _
            rw [hU'_eq]
            simp [Uimg, hxspec]
          have hR : MFormula.mkOr S' = restrict σ x := by
            rw [MFormula.mkOr_eq_of_biUnion_eq hR_bi,
              MFormula.mkOr_singleton (isNormal_restrict σ x)]
          rw [hL, hR, restrict_idempotent]
        · have hL : MFormula.mkOr S = .disj U.toList := MFormula.mkOr_eq_disj htU h0 h1
          have hmk_eq : MFormula.mkOr (U.toList.toFinset.image (restrict σ)) =
            MFormula.mkOr S' := by
            apply MFormula.mkOr_eq_of_biUnion_eq
            simpa [Finset.toList_toFinset, Uimg, U'] using hU'_eq.symm
          rw [hL, restrict_disj_eq, hmk_eq]
          cases hE : MFormula.mkOr S' with
          | const b => rw [restrict_const]; rfl
          | var v =>
            have hvU' : MFormula.var v ∈ U' := by
              have hdisj := MFormula.disjuncts_mkOr_of_not_mem hS'norm htU'
              rw [hE, MFormula.disjuncts_var] at hdisj
              change {MFormula.var v} = U' at hdisj
              exact hdisj ▸ Finset.mem_singleton_self _
            exact (hU'_fix _ hvU').symm
          | neg a =>
            have haU' : MFormula.neg a ∈ U' := by
              have hdisj := MFormula.disjuncts_mkOr_of_not_mem hS'norm htU'
              rw [hE, MFormula.disjuncts_neg] at hdisj
              change {MFormula.neg a} = U' at hdisj
              exact hdisj ▸ Finset.mem_singleton_self _
            exact (hU'_fix _ haU').symm
          | disj us =>
            have hus_eq : us.toFinset = U' := by
              have := MFormula.disjuncts_mkOr_of_not_mem hS'norm htU'
              rw [hE, MFormula.disjuncts_disj] at this
              exact this
            have himg : us.toFinset.image (restrict σ) = us.toFinset := by
              ext u; simp only [Finset.mem_image]
              constructor
              · rintro ⟨a, ha, rfl⟩; rwa [hU'_fix a (hus_eq ▸ ha)]
              · intro hu; exact ⟨u, hu, hU'_fix u (hus_eq ▸ hu)⟩
            have hEnorm : (MFormula.disj us).IsNormal := hE ▸ MFormula.isNormal_mkOr hS'norm
            have hmk_us : MFormula.mkOr (us.toFinset.image (restrict σ)) = .disj us := by
              rw [himg, mkOr_toFinset_of_normal_disj hEnorm]
            rw [restrict_disj_eq, hmk_us]

/-- **Lemma 26, Part 1 (`lem:restriction is distributive`, `new1.tex:550-552`)**:
`(C ∨ D)|_σ = (C|_σ ∨ D|_σ)|_σ`. -/
theorem restrict_mkOr2 (σ : FormulaAssignment V) {C D : MFormula V}
    (hC : C.IsNormal) (hD : D.IsNormal) :
    restrict σ (MFormula.mkOr2 C D) =
      restrict σ (MFormula.mkOr2 (restrict σ C) (restrict σ D)) := by
  have hS : ∀ s ∈ ({C, D} : Finset (MFormula V)), s.IsNormal := by
    intro s hs; rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hC
    · exact Finset.mem_singleton.1 hs ▸ hD
  have himg : ({C, D} : Finset (MFormula V)).image (restrict σ) = {restrict σ C, restrict σ D} := by
    ext x; simp
  simpa [MFormula.mkOr2_eq_mkOr, himg] using restrict_mkOr σ hS

/-- Core classification when every non-`true` disjunct of a normal formula `E` is fixed by
`restrict σ`: either `restrict σ E = E`, or `E` is a disjunction weakened by some axiom
`(disj ds, true) ∈ σ.pairs` and `restrict σ E = const true`. -/
theorem restrict_eq_self_or_weakening_of_disjuncts_fixed (σ : FormulaAssignment V)
    {E : MFormula V} (hEn : E.IsNormal)
    (hfix : ∀ u ∈ E.disjuncts, u ≠ .const true → restrict σ u = u) :
    restrict σ E = E ∨
      (restrict σ E = .const true ∧
        ∃ ds us, (MFormula.disj ds, true) ∈ σ.pairs ∧ E = .disj us ∧
          ds.toFinset ⊆ us.toFinset) := by
  classical
  cases E with
  | const b => left; exact restrict_const σ b
  | var v => left; exact hfix (.var v) (by simp) (by simp)
  | neg a => left; exact hfix (.neg a) (by simp) (by simp)
  | disj us =>
    have himg : us.toFinset.image (restrict σ) = us.toFinset := by
      ext u; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hne : a ≠ .const true := fun h => by
          have := (hEn.disj_mem (List.mem_toFinset.1 ha)).2
          simp [h] at this
        rwa [hfix a (by simpa using ha) hne]
      · intro hu
        have hne : u ≠ .const true := fun h => by
          have := (hEn.disj_mem (List.mem_toFinset.1 hu)).2
          simp [h] at this
        exact ⟨u, hu, hfix u (by simpa using hu) hne⟩
    have hmk_us : MFormula.mkOr (us.toFinset.image (restrict σ)) = .disj us := by
      rw [himg, mkOr_toFinset_of_normal_disj hEn]
    rw [restrict_disj_eq, hmk_us]
    dsimp only [applyWeakening]
    split_ifs with hwk
    · obtain ⟨ds, hds_mem, hds_sub⟩ := hwk
      exact Or.inr ⟨rfl, ds, us, hds_mem, rfl, hds_sub⟩
    · exact Or.inl rfl

/-- Every non-`true` disjunct of `mkOr2 (restrict σ C) (restrict σ D)` is fixed by `restrict σ`. -/
theorem disjuncts_fixed_mkOr2_restrict (σ : FormulaAssignment V) (C D : MFormula V) :
    ∀ u ∈ (MFormula.mkOr2 (restrict σ C) (restrict σ D)).disjuncts,
      u ≠ .const true → restrict σ u = u := by
  intro u hu hne
  set S' : Finset (MFormula V) := {restrict σ C, restrict σ D}
  have hS'norm : ∀ s ∈ S', s.IsNormal := by
    intro s hs; rcases Finset.mem_insert.1 hs with rfl | hs
    · exact isNormal_restrict σ C
    · exact Finset.mem_singleton.1 hs ▸ isNormal_restrict σ D
  by_cases ht : MFormula.const true ∈ S'.biUnion MFormula.disjuncts
  · have hmk : MFormula.mkOr2 (restrict σ C) (restrict σ D) = .const true := by
      rw [MFormula.mkOr2_eq_mkOr]; exact MFormula.mkOr_eq_const_true ht
    rw [hmk, MFormula.disjuncts_const_true, Finset.mem_singleton] at hu
    exact absurd hu hne
  · rw [MFormula.mkOr2_eq_mkOr, MFormula.disjuncts_mkOr_of_not_mem hS'norm ht] at hu
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact restrict_disjunct_fixed σ hus hne
    · rw [Finset.mem_singleton.1 hs] at hus
      exact restrict_disjunct_fixed σ hus hne

/-- **Lemma 26, Part 2 (`lem:restriction is distributive`, `new1.tex:552-553`)**:
if `(C ∨ D)|_σ` is not a constant, then `(C ∨ D)|_σ = C|_σ ∨ D|_σ`. -/
theorem restrict_mkOr2_of_not_isConst (σ : FormulaAssignment V) {C D : MFormula V}
    (hC : C.IsNormal) (hD : D.IsNormal)
    (hnc : (restrict σ (MFormula.mkOr2 C D)).isConst = false) :
    restrict σ (MFormula.mkOr2 C D) = MFormula.mkOr2 (restrict σ C) (restrict σ D) := by
  rw [restrict_mkOr2 σ hC hD] at hnc ⊢
  rcases restrict_eq_self_or_weakening_of_disjuncts_fixed σ
      (MFormula.isNormal_mkOr2 (isNormal_restrict σ C) (isNormal_restrict σ D))
      (disjuncts_fixed_mkOr2_restrict σ C D) with heq | ⟨ht, -⟩
  · exact heq
  · rw [ht] at hnc; simp at hnc

/-- If `(C ∨ D)|_σ = 0`, then `C|_σ = 0` and `D|_σ = 0`. -/
theorem restrict_eq_false_of_restrict_mkOr2_false (σ : FormulaAssignment V) {C D : MFormula V}
    (hC : C.IsNormal) (hD : D.IsNormal)
    (h0 : restrict σ (MFormula.mkOr2 C D) = .const false) :
    restrict σ C = .const false ∧ restrict σ D = .const false := by
  rw [restrict_mkOr2 σ hC hD] at h0
  have hE0 : MFormula.mkOr2 (restrict σ C) (restrict σ D) = .const false := by
    rcases restrict_eq_self_or_weakening_of_disjuncts_fixed σ
        (MFormula.isNormal_mkOr2 (isNormal_restrict σ C) (isNormal_restrict σ D))
        (disjuncts_fixed_mkOr2_restrict σ C D) with heq | ⟨ht, -⟩
    · exact heq.symm.trans h0
    · rw [ht] at h0; simp at h0
  have hS'norm : ∀ s ∈ ({restrict σ C, restrict σ D} : Finset _), s.IsNormal := by
    intro s hs; rcases Finset.mem_insert.1 hs with rfl | hs
    · exact isNormal_restrict σ C
    · exact Finset.mem_singleton.1 hs ▸ isNormal_restrict σ D
  have hnt : MFormula.const true ∉
      ({restrict σ C, restrict σ D} : Finset _).biUnion MFormula.disjuncts := by
    intro ht
    have : MFormula.mkOr2 (restrict σ C) (restrict σ D) = .const true := by
      rw [MFormula.mkOr2_eq_mkOr]; exact MFormula.mkOr_eq_const_true ht
    rw [hE0] at this; simp at this
  have hU0 : ({restrict σ C, restrict σ D} : Finset _).biUnion MFormula.disjuncts = ∅ := by
    have := MFormula.disjuncts_mkOr_of_not_mem hS'norm hnt
    change (MFormula.mkOr2 (restrict σ C) (restrict σ D)).disjuncts = _ at this
    rw [hE0, MFormula.disjuncts_const_false] at this; exact this.symm
  have hdisj_empty : ∀ X : MFormula V, X.IsNormal → X.disjuncts = ∅ → X = .const false := by
    intro X hXn hXd
    cases X with
    | const b =>
      cases b
      · rfl
      · simp at hXd
    | var _ | neg _ => simp at hXd
    | disj us =>
      have : us.toFinset = ∅ := hXd
      have hlen : us.length = 0 := by rw [hXn.disj_canon, this]; simp
      have := hXn.disj_len; omega
  exact ⟨hdisj_empty _ (isNormal_restrict σ C) (Finset.subset_empty.1
      (hU0 ▸ Finset.subset_biUnion_of_mem MFormula.disjuncts (Finset.mem_insert_self _ _))),
    hdisj_empty _ (isNormal_restrict σ D) (Finset.subset_empty.1
      (hU0 ▸ Finset.subset_biUnion_of_mem MFormula.disjuncts
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩

/-- Key Cut-rule helper: if `(A ∨ B)|_σ = 1` while `A|_σ ∨ B|_σ ≠ 1`, then some axiom
`D ∈ σ.axiomSet` semantically implies `A|_σ ∨ B|_σ`. -/
theorem exists_axiom_models_subset_of_restrict_mkOr2_true (σ : FormulaAssignment V)
    {A B : MFormula V} (hA : A.IsNormal) (hB : B.IsNormal)
    (ht : restrict σ (MFormula.mkOr2 A B) = .const true)
    (hEne : MFormula.mkOr2 (restrict σ A) (restrict σ B) ≠ .const true) :
    ∃ D ∈ σ.axiomSet, D.models ⊆ (MFormula.mkOr2 (restrict σ A) (restrict σ B)).models := by
  rw [restrict_mkOr2 σ hA hB] at ht
  rcases restrict_eq_self_or_weakening_of_disjuncts_fixed σ
      (MFormula.isNormal_mkOr2 (isNormal_restrict σ A) (isNormal_restrict σ B))
      (disjuncts_fixed_mkOr2_restrict σ A B) with heq | ⟨-, ds, us, hds_mem, hEus, hds_sub⟩
  · exact absurd (heq.symm.trans ht) hEne
  · refine ⟨.disj ds, Finset.mem_image.2 ⟨(.disj ds, true), hds_mem, rfl⟩, ?_⟩
    intro α hα
    change (MFormula.mkOr2 (restrict σ A) (restrict σ B)).eval α = true
    rw [hEus]
    simp only [MFormula.mem_models, MFormula.eval_disj, List.any_eq_true] at hα ⊢
    obtain ⟨d, hd, hdev⟩ := hα
    exact ⟨d, List.mem_toFinset.1 (hds_sub (List.mem_toFinset.2 hd)), hdev⟩

end FormulaAssignment

end Papers.arxiv_2403_02275
