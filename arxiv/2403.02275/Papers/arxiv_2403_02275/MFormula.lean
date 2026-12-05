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
public import Papers.arxiv_2403_02275.Frege
public import Papers.arxiv_2403_02275.SemanticWidth
import Mathlib.Data.Finset.Image

/-!
# Canonical Merged Boolean Formulas

Defines canonical merged unbounded-fan-in formulas `MFormula V` in `{¬, ⋁, 0, 1}`, normalization
`MFormula.IsNormal`, smart constructors `mkNeg`, `mkOr`, `mkOr2`, and the merging homomorphism
`merge : BFormula V → MFormula V` used throughout Sections 3–4 of `arXiv:2403.02275`.
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib.Logic.PL Finset

/-! ### Merged formulas `MFormula` -/

/-- Merged unbounded-fan-in Boolean formulas over `{¬, ⋁, 0, 1}` (`new1.tex:153`). -/
inductive MFormula (V : Type*) : Type _ where
  /-- Boolean constant `0` (`false`) or `1` (`true`). -/
  | const (b : Bool)
  /-- Propositional variable. -/
  | var (v : V)
  /-- Negation `¬A`. -/
  | neg (a : MFormula V)
  /-- Unbounded fan-in disjunction `⋁ cs`. -/
  | disj (cs : List (MFormula V))

namespace MFormula

variable {V : Type*}

mutual
  /-- Decidable equality on `MFormula V`. -/
  def decEq [DecidableEq V] : (a b : MFormula V) → Decidable (a = b)
    | const b₁, const b₂ =>
        if h : b₁ = b₂ then isTrue (by subst h; rfl)
        else isFalse (by intro h'; cases h'; exact h rfl)
    | var v₁, var v₂ =>
        if h : v₁ = v₂ then isTrue (by subst h; rfl)
        else isFalse (by intro h'; cases h'; exact h rfl)
    | neg a₁, neg a₂ =>
        match decEq a₁ a₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | disj cs₁, disj cs₂ =>
        match decEqList cs₁ cs₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | const _, var _ | const _, neg _ | const _, disj _
    | var _, const _ | var _, neg _ | var _, disj _
    | neg _, const _ | neg _, var _ | neg _, disj _
    | disj _, const _ | disj _, var _ | disj _, neg _ => isFalse (by intro h; cases h)

  /-- Auxiliary decidable equality on `List (MFormula V)`. -/
  def decEqList [DecidableEq V] : (l₁ l₂ : List (MFormula V)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse (by intro h; cases h)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | a :: as, b :: bs =>
        match decEq a b, decEqList as bs with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro h; cases h; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro h; cases h; exact h₂ rfl)
end

instance [DecidableEq V] : DecidableEq (MFormula V) := decEq

/-- Boolean evaluation of a merged formula under an assignment `α`. -/
@[expose] def eval (α : V → Bool) : MFormula V → Bool
  | const b => b
  | var v => α v
  | neg a => !(eval α a)
  | disj cs => cs.any (eval α)

@[simp] theorem eval_const (α : V → Bool) (b : Bool) : (const b).eval α = b := by simp [eval]
@[simp] theorem eval_var (α : V → Bool) (v : V) : (var v).eval α = α v := by simp [eval]
@[simp] theorem eval_neg (α : V → Bool) (a : MFormula V) : (neg a).eval α = !(a.eval α) := by
  simp [eval]
@[simp] theorem eval_disj (α : V → Bool) (cs : List (MFormula V)) :
    (disj cs).eval α = cs.any (eval α) := by simp [eval]

/-- The model set `{α | C.eval α = true}` of a merged formula `C`. -/
@[expose] def models (C : MFormula V) : Set (V → Bool) :=
  {α | C.eval α = true}

@[simp] theorem mem_models {C : MFormula V} {α : V → Bool} :
    α ∈ C.models ↔ C.eval α = true := Iff.rfl

/-- Whether `C` is a Boolean constant. -/
@[expose] def isConst : MFormula V → Bool
  | const _ => true
  | _ => false

@[simp] theorem isConst_const (b : Bool) : (const b : MFormula V).isConst = true := rfl
@[simp] theorem isConst_var (v : V) : (var v).isConst = false := rfl
@[simp] theorem isConst_neg (a : MFormula V) : (neg a).isConst = false := rfl
@[simp] theorem isConst_disj (cs : List (MFormula V)) : (disj cs).isConst = false := rfl

/-- Whether `C` is a variable or a negation (the allowed disjuncts of a normalized `disj`). -/
@[expose] def isAtomicOrNeg : MFormula V → Bool
  | var _ => true
  | neg _ => true
  | _ => false

@[simp] theorem isAtomicOrNeg_const (b : Bool) : (const b : MFormula V).isAtomicOrNeg = false := rfl
@[simp] theorem isAtomicOrNeg_var (v : V) : (var v).isAtomicOrNeg = true := rfl
@[simp] theorem isAtomicOrNeg_neg (a : MFormula V) : (neg a).isAtomicOrNeg = true := rfl
@[simp] theorem isAtomicOrNeg_disj (cs : List (MFormula V)) :
    (disj cs).isAtomicOrNeg = false := rfl

/-- Structural size of a merged formula (`0` for constants, `≥ 1` for non-constants). -/
@[expose] def size : MFormula V → ℕ
  | const _ => 0
  | var _ => 1
  | neg a => 1 + size a
  | disj cs => 1 + (cs.map size).sum

@[simp] theorem size_const (b : Bool) : (const b : MFormula V).size = 0 := by simp [size]
@[simp] theorem size_var (v : V) : (var v).size = 1 := by simp [size]
@[simp] theorem size_neg (a : MFormula V) : (neg a).size = 1 + a.size := by simp [size]
@[simp] theorem size_disj (cs : List (MFormula V)) :
    (disj cs).size = 1 + (cs.map size).sum := by simp [size]

theorem size_eq_zero_iff (C : MFormula V) : C.size = 0 ↔ C.isConst = true := by
  cases C <;> simp

theorem size_pos_of_not_isConst {C : MFormula V} (h : C.isConst = false) : 0 < C.size := by
  cases C <;> simp at h ⊢

/-- Disjunction-layer depth (`orDepth`) of a merged formula: constants and variables have depth
`0`, negations preserve depth, and `disj cs` adds `1` above the maximum child depth. -/
@[expose] def orDepth : MFormula V → ℕ
  | const _ => 0
  | var _ => 0
  | neg a => orDepth a
  | disj cs => 1 + cs.foldr (fun c acc => max (orDepth c) acc) 0

@[simp] theorem orDepth_const (b : Bool) : (const b : MFormula V).orDepth = 0 := by simp [orDepth]
@[simp] theorem orDepth_var (v : V) : (var v).orDepth = 0 := by simp [orDepth]
@[simp] theorem orDepth_neg (a : MFormula V) : (neg a).orDepth = a.orDepth := by simp [orDepth]
@[simp] theorem orDepth_disj (cs : List (MFormula V)) :
    (disj cs).orDepth = 1 + cs.foldr (fun c acc => max (orDepth c) acc) 0 := by simp [orDepth]

/-- In-degree (fan-in of the top gate) of a merged formula (`new1.tex:339`). -/
@[expose] def inDegree : MFormula V → ℕ
  | const _ => 0
  | var _ => 0
  | neg _ => 1
  | disj cs => cs.length

@[simp] theorem inDegree_const (b : Bool) : (const b : MFormula V).inDegree = 0 := rfl
@[simp] theorem inDegree_var (v : V) : (var v).inDegree = 0 := rfl
@[simp] theorem inDegree_neg (a : MFormula V) : (neg a).inDegree = 1 := rfl
@[simp] theorem inDegree_disj (cs : List (MFormula V)) : (disj cs).inDegree = cs.length := rfl

/-- Variables occurring in a merged formula. -/
@[expose] def vars [DecidableEq V] : MFormula V → Finset V
  | const _ => ∅
  | var v => {v}
  | neg a => vars a
  | disj cs => cs.foldr (fun c acc => vars c ∪ acc) ∅

@[simp] theorem vars_const [DecidableEq V] (b : Bool) :
    (const b : MFormula V).vars = ∅ := by simp [vars]
@[simp] theorem vars_var [DecidableEq V] (v : V) : (var v).vars = {v} := by simp [vars]
@[simp] theorem vars_neg [DecidableEq V] (a : MFormula V) : (neg a).vars = a.vars := by simp [vars]
@[simp] theorem vars_disj [DecidableEq V] (cs : List (MFormula V)) :
    (disj cs).vars = cs.foldr (fun c acc => vars c ∪ acc) ∅ := by simp [vars]

/-- Membership in `vars (disj cs)`. -/
theorem mem_vars_disj [DecidableEq V] {cs : List (MFormula V)} {v : V} :
    v ∈ (disj cs).vars ↔ ∃ c ∈ cs, v ∈ c.vars := by
  simp only [vars]
  induction cs with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Evaluation depends only on `C.vars`. -/
theorem eval_congr [DecidableEq V] {α β : V → Bool} {C : MFormula V}
    (h : ∀ v ∈ C.vars, α v = β v) : C.eval α = C.eval β := by
  match C with
  | const _ => simp
  | var v => simp only [eval]; exact h v (by simp)
  | neg a =>
    simp only [eval]
    exact congrArg (!·) (eval_congr (by simpa [vars] using h))
  | disj cs =>
    simp only [eval]
    have hmem : ∀ c ∈ cs, c.eval α = c.eval β := fun c hc =>
      eval_congr fun v hv => h v (mem_vars_disj.2 ⟨c, hc, hv⟩)
    clear h
    induction cs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.any_cons, hmem a List.mem_cons_self,
        ih fun c hc => hmem c (List.mem_cons_of_mem _ hc)]

/-- `C.models` depends only on `C.vars`. -/
theorem dependsOnSet_models [DecidableEq V] (C : MFormula V) :
    DependsOnSet C.models C.vars := fun α β h => by
  simp only [models, Set.mem_ofPred_eq, eval_congr h]

/-- Subformulas of a merged formula. -/
@[expose] def subformulas [DecidableEq V] : MFormula V → Finset (MFormula V)
  | const b => {const b}
  | var v => {var v}
  | neg a => insert (neg a) (subformulas a)
  | disj cs => insert (disj cs) (cs.foldr (fun c acc => subformulas c ∪ acc) ∅)

@[simp] theorem subformulas_const [DecidableEq V] (b : Bool) :
    (const b : MFormula V).subformulas = {const b} := by simp [subformulas]
@[simp] theorem subformulas_var [DecidableEq V] (v : V) :
    (var v).subformulas = {var v} := by simp [subformulas]
@[simp] theorem subformulas_neg [DecidableEq V] (a : MFormula V) :
    (neg a).subformulas = insert (neg a) a.subformulas := by simp [subformulas]
@[simp] theorem subformulas_disj [DecidableEq V] (cs : List (MFormula V)) :
    (disj cs).subformulas = insert (disj cs) (cs.foldr (fun c acc => subformulas c ∪ acc) ∅) := by
  simp [subformulas]

theorem self_mem_subformulas [DecidableEq V] (C : MFormula V) : C ∈ C.subformulas := by
  cases C <;> simp

theorem mem_subformulas_disj [DecidableEq V] {cs : List (MFormula V)} {x : MFormula V} :
    x ∈ (disj cs).subformulas ↔ x = disj cs ∨ ∃ c ∈ cs, x ∈ c.subformulas := by
  simp only [subformulas, Finset.mem_insert]
  refine or_congr Iff.rfl ?_
  induction cs with
  | nil => simp
  | cons a rest ih => simp [ih]

theorem subformulas_trans [DecidableEq V] {A B C : MFormula V}
    (hAB : A ∈ B.subformulas) (hBC : B ∈ C.subformulas) : A ∈ C.subformulas := by
  match C with
  | const _ =>
    simp only [subformulas, Finset.mem_singleton] at hBC
    exact hBC ▸ hAB
  | var _ =>
    simp only [subformulas, Finset.mem_singleton] at hBC
    exact hBC ▸ hAB
  | neg a =>
    simp only [subformulas, Finset.mem_insert] at hBC ⊢
    rcases hBC with rfl | hBC
    · simp only [subformulas, Finset.mem_insert] at hAB
      exact hAB
    · exact Or.inr (subformulas_trans hAB hBC)
  | disj cs =>
    rw [mem_subformulas_disj] at hBC ⊢
    rcases hBC with rfl | ⟨c, hc, hBc⟩
    · exact mem_subformulas_disj.1 hAB
    · exact Or.inr ⟨c, hc, subformulas_trans hAB hBc⟩

theorem vars_subset_of_mem_subformulas [DecidableEq V] {A B : MFormula V}
    (hAB : A ∈ B.subformulas) : A.vars ⊆ B.vars := by
  match B with
  | const _ =>
    simp only [subformulas, Finset.mem_singleton] at hAB
    exact hAB ▸ Subset.rfl
  | var _ =>
    simp only [subformulas, Finset.mem_singleton] at hAB
    exact hAB ▸ Subset.rfl
  | neg a =>
    simp only [subformulas, Finset.mem_insert] at hAB
    rcases hAB with rfl | hAB
    · exact Subset.rfl
    · simpa [vars] using vars_subset_of_mem_subformulas hAB
  | disj cs =>
    rcases mem_subformulas_disj.1 hAB with rfl | ⟨c, hc, hAc⟩
    · exact Subset.rfl
    · intro v hv
      exact mem_vars_disj.2 ⟨c, hc, vars_subset_of_mem_subformulas hAc hv⟩

/-- Canonical **normal form** invariant for merged formulas:
* `neg a` never wraps a constant;
* `disj cs` has at least `2` disjuncts, each a normal `var` or `neg`, and `cs = cs.toFinset.toList`
  so that two normal disjunctions with the same set of disjuncts are literally equal. -/
@[expose] def IsNormal [DecidableEq V] : MFormula V → Prop
  | const _ => True
  | var _ => True
  | neg a => IsNormal a ∧ a.isConst = false
  | disj cs =>
      (∀ c ∈ cs, IsNormal c ∧ c.isAtomicOrNeg = true) ∧
      2 ≤ cs.length ∧ cs = cs.toFinset.toList

theorem IsNormal.const [DecidableEq V] (b : Bool) : (const b : MFormula V).IsNormal := by
  rw [IsNormal]; trivial

theorem IsNormal.var [DecidableEq V] (v : V) : (var v : MFormula V).IsNormal := by
  rw [IsNormal]; trivial

theorem IsNormal.neg_left [DecidableEq V] {a : MFormula V} (h : (neg a).IsNormal) :
    a.IsNormal := by
  rw [IsNormal] at h; exact h.1

theorem IsNormal.neg_not_const [DecidableEq V] {a : MFormula V} (h : (neg a).IsNormal) :
    a.isConst = false := by
  rw [IsNormal] at h; exact h.2

theorem IsNormal.disj_mem [DecidableEq V] {cs : List (MFormula V)} (h : (disj cs).IsNormal)
    {c : MFormula V} (hc : c ∈ cs) : c.IsNormal ∧ c.isAtomicOrNeg = true := by
  rw [IsNormal] at h; exact h.1 c hc

theorem IsNormal.disj_len [DecidableEq V] {cs : List (MFormula V)} (h : (disj cs).IsNormal) :
    2 ≤ cs.length := by
  rw [IsNormal] at h; exact h.2.1

theorem IsNormal.disj_canon [DecidableEq V] {cs : List (MFormula V)} (h : (disj cs).IsNormal) :
    cs = cs.toFinset.toList := by
  rw [IsNormal] at h; exact h.2.2

theorem choose_mem_of_card_eq_one {α : Type*} {s : Finset α} (h : #s = 1) :
    (Finset.card_eq_one.1 h).choose ∈ s := by
  set x := (Finset.card_eq_one.1 h).choose
  have hx : s = {x} := (Finset.card_eq_one.1 h).choose_spec
  rw [hx]; exact Finset.mem_singleton_self x

theorem isNormal_disj_eq [DecidableEq V] {cs₁ cs₂ : List (MFormula V)}
    (h₁ : (disj cs₁).IsNormal) (h₂ : (disj cs₂).IsNormal)
    (heq : cs₁.toFinset = cs₂.toFinset) : disj cs₁ = disj cs₂ := by
  congr 1
  rw [h₁.disj_canon, h₂.disj_canon, heq]

/-- Smart negation with constant propagation (`new1.tex:218`). -/
@[expose] def mkNeg : MFormula V → MFormula V
  | const b => const (!b)
  | a => neg a

@[simp] theorem mkNeg_const (b : Bool) : mkNeg (const b : MFormula V) = const (!b) := rfl
@[simp] theorem mkNeg_var (v : V) : mkNeg (var v) = neg (var v) := rfl
@[simp] theorem mkNeg_neg (a : MFormula V) : mkNeg (neg a) = neg (neg a) := rfl
@[simp] theorem mkNeg_disj (cs : List (MFormula V)) : mkNeg (disj cs) = neg (disj cs) := rfl

theorem eval_mkNeg (α : V → Bool) (a : MFormula V) : (mkNeg a).eval α = !(a.eval α) := by
  cases a <;> simp

theorem isNormal_mkNeg [DecidableEq V] {a : MFormula V} (ha : a.IsNormal) :
    (mkNeg a).IsNormal := by
  cases a with
  | const _ => exact IsNormal.const _
  | var _ | neg _ | disj _ =>
    change (neg _).IsNormal
    rw [IsNormal]
    exact ⟨ha, rfl⟩

theorem vars_mkNeg [DecidableEq V] (a : MFormula V) : (mkNeg a).vars = a.vars := by
  cases a <;> simp

theorem orDepth_mkNeg (a : MFormula V) : (mkNeg a).orDepth = a.orDepth := by
  cases a <;> simp

/-- Disjunct set of a merged formula (`const false ↦ ∅`, `disj cs ↦ cs.toFinset`, else `{C}`). -/
@[expose] def disjuncts [DecidableEq V] : MFormula V → Finset (MFormula V)
  | const false => ∅
  | const true => {const true}
  | var v => {var v}
  | neg a => {neg a}
  | disj cs => cs.toFinset

@[simp] theorem disjuncts_const_false [DecidableEq V] :
    disjuncts (const false : MFormula V) = ∅ := rfl
@[simp] theorem disjuncts_const_true [DecidableEq V] :
    disjuncts (const true : MFormula V) = {const true} := rfl
@[simp] theorem disjuncts_var [DecidableEq V] (v : V) : disjuncts (var v) = {var v} := rfl
@[simp] theorem disjuncts_neg [DecidableEq V] (a : MFormula V) :
    disjuncts (neg a) = {neg a} := rfl
@[simp] theorem disjuncts_disj [DecidableEq V] (cs : List (MFormula V)) :
    disjuncts (disj cs) = cs.toFinset := rfl

/-- Smart unbounded disjunction of a finite set of normal formulas, with flattening, deduplication,
and constant propagation (`0` dropped, `1` absorbs, singleton unwrapped). -/
@[expose] noncomputable def mkOr [DecidableEq V] (S : Finset (MFormula V)) : MFormula V := by
  classical
  let U : Finset (MFormula V) := S.biUnion disjuncts
  exact if const true ∈ U then const true
    else if h0 : U = ∅ then const false
    else if h1 : #U = 1 then (Finset.card_eq_one.1 h1).choose
    else disj U.toList

/-- Case characterization of `mkOr S`. -/
theorem mkOr_eq_ite [DecidableEq V] (S : Finset (MFormula V)) :
    let U := S.biUnion disjuncts
    mkOr S =
      @ite _ (const true ∈ U) (Classical.propDecidable _) (const true)
        (@dite _ (U = ∅) (Classical.propDecidable _) (fun _ => const false)
          (fun _ => @dite _ (#U = 1) (Classical.propDecidable _)
            (fun h1 => (Finset.card_eq_one.1 h1).choose)
            (fun _ => disj U.toList))) := by
  classical
  unfold mkOr; dsimp only
  split_ifs <;> rfl

theorem mkOr_eq_const_true [DecidableEq V] {S : Finset (MFormula V)}
    (ht : const true ∈ S.biUnion disjuncts) : mkOr S = const true := by
  classical
  unfold mkOr; dsimp only; simp only [ht, ↓reduceIte]

theorem mkOr_eq_const_false [DecidableEq V] {S : Finset (MFormula V)}
    (h0 : S.biUnion disjuncts = ∅) : mkOr S = const false := by
  classical
  unfold mkOr; dsimp only; simp only [h0, Finset.notMem_empty, ↓reduceIte, ↓reduceDIte]

theorem mkOr_eq_choose [DecidableEq V] {S : Finset (MFormula V)}
    (ht : const true ∉ S.biUnion disjuncts) (h0 : S.biUnion disjuncts ≠ ∅)
    (h1 : #(S.biUnion disjuncts) = 1) :
    mkOr S = (Finset.card_eq_one.1 h1).choose := by
  classical
  unfold mkOr; dsimp only; simp only [ht, ↓reduceIte, h0, ↓reduceDIte, h1]

theorem mkOr_eq_disj [DecidableEq V] {S : Finset (MFormula V)}
    (ht : const true ∉ S.biUnion disjuncts) (h0 : S.biUnion disjuncts ≠ ∅)
    (h1 : #(S.biUnion disjuncts) ≠ 1) :
    mkOr S = disj (S.biUnion disjuncts).toList := by
  classical
  unfold mkOr; dsimp only; simp only [ht, ↓reduceIte, h0, ↓reduceDIte, h1]

/-- Binary smart disjunction `mkOr2 a b = mkOr {a, b}`. -/
@[expose] noncomputable def mkOr2 [DecidableEq V] (a b : MFormula V) : MFormula V :=
  mkOr {a, b}

/-- `mkOr2 a b` equals `mkOr {a, b}`. -/
theorem mkOr2_eq_mkOr [DecidableEq V] (a b : MFormula V) : mkOr2 a b = mkOr {a, b} := rfl

/-- Helper: every element of `U = S.biUnion disjuncts` when `const true ∉ U` and all `s ∈ S` are
normal is normal and `isAtomicOrNeg = true`. -/
theorem mem_biUnion_disjuncts_normal [DecidableEq V] {S : Finset (MFormula V)}
    (hS : ∀ s ∈ S, s.IsNormal) (hnt : const true ∉ S.biUnion disjuncts)
    {u : MFormula V} (hu : u ∈ S.biUnion disjuncts) :
    u.IsNormal ∧ u.isAtomicOrNeg = true := by
  obtain ⟨s, hsS, hus⟩ := Finset.mem_biUnion.1 hu
  have hsn := hS s hsS
  cases s with
  | const b =>
    cases b
    · simp [disjuncts] at hus
    · exfalso; exact hnt (Finset.mem_biUnion.2 ⟨const true, hsS, by simp [disjuncts]⟩)
  | var v =>
    simp only [disjuncts, Finset.mem_singleton] at hus; subst hus
    exact ⟨IsNormal.var v, rfl⟩
  | neg a =>
    simp only [disjuncts, Finset.mem_singleton] at hus; subst hus
    exact ⟨hsn, rfl⟩
  | disj cs =>
    simp only [disjuncts, List.mem_toFinset] at hus
    exact hsn.disj_mem hus

/-- `mkOr S` is always normal when all elements of `S` are normal. -/
theorem isNormal_mkOr [DecidableEq V] {S : Finset (MFormula V)}
    (hS : ∀ s ∈ S, s.IsNormal) : (mkOr S).IsNormal := by
  classical
  unfold mkOr
  dsimp only
  split_ifs with ht h0 h1
  · exact IsNormal.const _
  · exact IsNormal.const _
  · exact (mem_biUnion_disjuncts_normal hS ht (choose_mem_of_card_eq_one h1)).1
  · rw [IsNormal]
    refine ⟨fun c hc => mem_biUnion_disjuncts_normal hS ht (Finset.mem_toList.1 hc), ?_, ?_⟩
    · rw [Finset.length_toList]
      have hne : (S.biUnion disjuncts).Nonempty := Finset.nonempty_iff_ne_empty.2 h0
      have hpos : 0 < #(S.biUnion disjuncts) := hne.card_pos
      omega
    · simp

theorem isNormal_mkOr2 [DecidableEq V] {a b : MFormula V} (ha : a.IsNormal) (hb : b.IsNormal) :
    (mkOr2 a b).IsNormal :=
  isNormal_mkOr fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ha
    · exact Finset.mem_singleton.1 hs ▸ hb

/-- Key characterization: `disjuncts (mkOr S)` equals `S.biUnion disjuncts` when `const true` is
not in `S.biUnion disjuncts`. -/
theorem disjuncts_mkOr_of_not_mem [DecidableEq V] {S : Finset (MFormula V)}
    (hS : ∀ s ∈ S, s.IsNormal) (hnt : const true ∉ S.biUnion disjuncts) :
    (mkOr S).disjuncts = S.biUnion disjuncts := by
  classical
  unfold mkOr
  dsimp only
  simp only [hnt, ↓reduceIte]
  split_ifs with h0 h1
  · simp [disjuncts, h0]
  · set x := (Finset.card_eq_one.1 h1).choose
    have hxspec : S.biUnion disjuncts = {x} := (Finset.card_eq_one.1 h1).choose_spec
    have hxmem : x ∈ S.biUnion disjuncts := hxspec ▸ Finset.mem_singleton_self x
    have hxat := (mem_biUnion_disjuncts_normal hS hnt hxmem).2
    rw [hxspec]
    cases hx : x <;> simp [hx, isAtomicOrNeg, disjuncts] at hxat ⊢
  · simp [disjuncts]

/-- Key characterization: `mkOr S` depends ONLY on `S.biUnion disjuncts`! -/
theorem mkOr_eq_of_biUnion_eq [DecidableEq V] {S₁ S₂ : Finset (MFormula V)}
    (heq : S₁.biUnion disjuncts = S₂.biUnion disjuncts) : mkOr S₁ = mkOr S₂ := by
  classical
  unfold mkOr
  simp only [heq]

/-- `mkOr {a} = a` for any normal formula `a`. -/
theorem mkOr_singleton [DecidableEq V] {a : MFormula V} (ha : a.IsNormal) :
    mkOr {a} = a := by
  classical
  unfold mkOr
  cases a with
  | const b =>
    cases b <;> simp [disjuncts]
  | var v =>
    have hU : ({var v} : Finset (MFormula V)).biUnion disjuncts = {var v} := by simp [disjuncts]
    have hnt : const true ∉ ({var v} : Finset (MFormula V)).biUnion disjuncts := by
      rw [hU]; simp
    have hne : ({var v} : Finset (MFormula V)).biUnion disjuncts ≠ ∅ := by rw [hU]; simp
    have h1 : #(({var v} : Finset (MFormula V)).biUnion disjuncts) = 1 := by rw [hU]; simp
    simp only [hnt, ↓reduceIte, hne, ↓reduceDIte, h1]
    set x := (Finset.card_eq_one.1 h1).choose
    have hmem : x ∈ ({var v} : Finset (MFormula V)).biUnion disjuncts :=
      choose_mem_of_card_eq_one h1
    rw [hU, Finset.mem_singleton] at hmem
    exact hmem
  | neg a =>
    have hU : ({neg a} : Finset (MFormula V)).biUnion disjuncts = {neg a} := by simp [disjuncts]
    have hnt : const true ∉ ({neg a} : Finset (MFormula V)).biUnion disjuncts := by
      rw [hU]; simp
    have hne : ({neg a} : Finset (MFormula V)).biUnion disjuncts ≠ ∅ := by rw [hU]; simp
    have h1 : #(({neg a} : Finset (MFormula V)).biUnion disjuncts) = 1 := by rw [hU]; simp
    simp only [hnt, ↓reduceIte, hne, ↓reduceDIte, h1]
    set x := (Finset.card_eq_one.1 h1).choose
    have hmem : x ∈ ({neg a} : Finset (MFormula V)).biUnion disjuncts :=
      choose_mem_of_card_eq_one h1
    rw [hU, Finset.mem_singleton] at hmem
    exact hmem
  | disj cs =>
    have hU : ({disj cs} : Finset (MFormula V)).biUnion disjuncts = cs.toFinset := by
      simp [disjuncts]
    have hnt : const true ∉ ({disj cs} : Finset (MFormula V)).biUnion disjuncts := by
      rw [hU, List.mem_toFinset]
      intro hmem
      have := (ha.disj_mem hmem).2
      simp [isAtomicOrNeg] at this
    have hcard : #cs.toFinset = cs.length := by
      have hlen : #cs.toFinset = cs.toFinset.toList.length := (Finset.length_toList _).symm
      rw [← ha.disj_canon] at hlen; exact hlen
    have hne : ({disj cs} : Finset (MFormula V)).biUnion disjuncts ≠ ∅ := by
      rw [hU]
      intro hempty
      have : cs.length = 0 := by rw [← hcard, hempty]; simp
      have := ha.disj_len; omega
    have h1 : #(({disj cs} : Finset (MFormula V)).biUnion disjuncts) ≠ 1 := by
      rw [hU, hcard]; have := ha.disj_len; omega
    simp only [hnt, ↓reduceIte, hne, ↓reduceDIte, h1]
    congr 1
    rw [hU, ← ha.disj_canon]

/-- `mkOr (S₁ ∪ S₂) = mkOr2 (mkOr S₁) (mkOr S₂)` for sets of normal formulas! -/
theorem mkOr_union [DecidableEq V] {S₁ S₂ : Finset (MFormula V)}
    (h₁ : ∀ s ∈ S₁, s.IsNormal) (h₂ : ∀ s ∈ S₂, s.IsNormal) :
    mkOr (S₁ ∪ S₂) = mkOr2 (mkOr S₁) (mkOr S₂) := by
  classical
  unfold mkOr2
  by_cases ht1 : const true ∈ S₁.biUnion disjuncts
  · have htU : const true ∈ (S₁ ∪ S₂).biUnion disjuncts := by
      rw [Finset.union_biUnion]; exact Finset.mem_union_left _ ht1
    have hmk1 : mkOr S₁ = const true := by unfold mkOr; dsimp only; simp only [ht1, ↓reduceIte]
    have hL : mkOr (S₁ ∪ S₂) = const true := by unfold mkOr; dsimp only; simp only [htU, ↓reduceIte]
    have hR : mkOr {mkOr S₁, mkOr S₂} = const true := by
      rw [hmk1]; unfold mkOr; simp [disjuncts]
    rw [hL, hR]
  · by_cases ht2 : const true ∈ S₂.biUnion disjuncts
    · have htU : const true ∈ (S₁ ∪ S₂).biUnion disjuncts := by
        rw [Finset.union_biUnion]; exact Finset.mem_union_right _ ht2
      have hmk2 : mkOr S₂ = const true := by unfold mkOr; dsimp only; simp only [ht2, ↓reduceIte]
      have hL : mkOr (S₁ ∪ S₂) = const true := by
        unfold mkOr; dsimp only; simp only [htU, ↓reduceIte]
      have hR : mkOr {mkOr S₁, mkOr S₂} = const true := by
        rw [hmk2]; unfold mkOr; simp [disjuncts]
      rw [hL, hR]
    · apply mkOr_eq_of_biUnion_eq
      rw [Finset.union_biUnion, Finset.biUnion_insert, Finset.singleton_biUnion,
        disjuncts_mkOr_of_not_mem h₁ ht1, disjuncts_mkOr_of_not_mem h₂ ht2]

/-- Algebraic laws of `mkOr2` on normal formulas: idempotence, commutativity, associativity,
and constant absorption/identity! -/
theorem mkOr2_idem [DecidableEq V] {a : MFormula V} (ha : a.IsNormal) : mkOr2 a a = a := by
  simp [mkOr2, mkOr_singleton ha]

theorem mkOr2_comm [DecidableEq V] (a b : MFormula V) : mkOr2 a b = mkOr2 b a := by
  simp only [mkOr2, Finset.pair_comm]

theorem mkOr2_assoc [DecidableEq V] {a b c : MFormula V}
    (ha : a.IsNormal) (hb : b.IsNormal) (hc : c.IsNormal) :
    mkOr2 (mkOr2 a b) c = mkOr2 a (mkOr2 b c) := by
  have h1 : mkOr2 (mkOr2 a b) c = mkOr ({a, b} ∪ {c}) := by
    rw [mkOr_union
      (fun s hs => by
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact ha
        · exact Finset.mem_singleton.1 hs ▸ hb)
      (fun s hs => Finset.mem_singleton.1 hs ▸ hc), mkOr_singleton hc]
    simp only [mkOr2]
  have h2 : mkOr2 a (mkOr2 b c) = mkOr ({a} ∪ {b, c}) := by
    rw [mkOr_union (fun s hs => Finset.mem_singleton.1 hs ▸ ha)
      (fun s hs => by
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hb
        · exact Finset.mem_singleton.1 hs ▸ hc),
      mkOr_singleton ha]
    simp only [mkOr2]
  have hset : ({a, b} : Finset (MFormula V)) ∪ {c} = {a} ∪ {b, c} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  rw [h1, h2, hset]

theorem mkOr2_const_true_left [DecidableEq V] (a : MFormula V) :
    mkOr2 (const true) a = const true := by
  unfold mkOr2 mkOr; simp [disjuncts]

theorem mkOr2_const_true_right [DecidableEq V] (a : MFormula V) :
    mkOr2 a (const true) = const true := by
  rw [mkOr2_comm, mkOr2_const_true_left]

theorem mkOr2_const_false_left [DecidableEq V] {a : MFormula V} (ha : a.IsNormal) :
    mkOr2 (const false) a = a := by
  have : ({const false, a} : Finset (MFormula V)).biUnion disjuncts =
    ({a} : Finset (MFormula V)).biUnion disjuncts := by
    simp [disjuncts]
  rw [mkOr2, mkOr_eq_of_biUnion_eq this, mkOr_singleton ha]

theorem mkOr2_const_false_right [DecidableEq V] {a : MFormula V} (ha : a.IsNormal) :
    mkOr2 a (const false) = a := by
  rw [mkOr2_comm, mkOr2_const_false_left ha]

/-- Boolean evaluation of `mkOr S`. -/
theorem eval_mkOr [DecidableEq V] (α : V → Bool) (S : Finset (MFormula V)) :
    (mkOr S).eval α = true ↔ ∃ s ∈ S, s.eval α = true := by
  classical
  have hdisj_eval : ∀ x : MFormula V, x.eval α = true ↔ ∃ u ∈ x.disjuncts, u.eval α = true := by
    intro x
    cases x with
    | const b => cases b <;> simp
    | var v => simp
    | neg a => simp
    | disj cs => simp
  have hU_eval : (∃ u ∈ S.biUnion disjuncts, u.eval α = true) ↔ ∃ s ∈ S, s.eval α = true := by
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, ⟨s, hs, hus⟩, hu⟩
      exact ⟨s, hs, (hdisj_eval s).2 ⟨u, hus, hu⟩⟩
    · rintro ⟨s, hs, hse⟩
      obtain ⟨u, hus, hu⟩ := (hdisj_eval s).1 hse
      exact ⟨u, ⟨s, hs, hus⟩, hu⟩
  rw [← hU_eval]
  unfold mkOr
  dsimp only
  split_ifs with ht h0 h1
  · simp only [eval, true_iff]
    exact ⟨const true, ht, by simp⟩
  · simp [h0]
  · set x := (Finset.card_eq_one.1 h1).choose
    have hxspec : S.biUnion disjuncts = {x} := (Finset.card_eq_one.1 h1).choose_spec
    simp [hxspec]
  · simp

theorem eval_mkOr2 [DecidableEq V] (α : V → Bool) (a b : MFormula V) :
    (mkOr2 a b).eval α = (a.eval α || b.eval α) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  simpa [mkOr2] using eval_mkOr α {a, b}

/-- Merge a binary formula `BFormula V` into canonical normal merged form `MFormula V`. -/
@[expose] noncomputable def merge [DecidableEq V] : BFormula V → MFormula V
  | .const b => const b
  | .var v => var v
  | .neg a => mkNeg (merge a)
  | .or a b => mkOr2 (merge a) (merge b)

@[simp] theorem merge_const [DecidableEq V] (b : Bool) :
    merge (BFormula.const b : BFormula V) = const b := rfl
@[simp] theorem merge_var [DecidableEq V] (v : V) : merge (BFormula.var v) = var v := rfl
@[simp] theorem merge_neg [DecidableEq V] (a : BFormula V) :
    merge (BFormula.neg a) = mkNeg (merge a) := rfl
@[simp] theorem merge_or [DecidableEq V] (a b : BFormula V) :
    merge (BFormula.or a b) = mkOr2 (merge a) (merge b) := rfl

theorem isNormal_merge [DecidableEq V] (f : BFormula V) : (merge f).IsNormal := by
  induction f with
  | const b => exact IsNormal.const b
  | var v => exact IsNormal.var v
  | neg _ ih => exact isNormal_mkNeg ih
  | or _ _ iha ihb => exact isNormal_mkOr2 iha ihb

theorem eval_merge [DecidableEq V] (α : V → Bool) (f : BFormula V) :
    (merge f).eval α = f.eval α := by
  induction f with
  | const _ => simp
  | var _ => simp
  | neg _ ih => simp [eval_mkNeg, ih]
  | or _ _ iha ihb => simp [eval_mkOr2, iha, ihb]

/-- `vars (mkOr S) ⊆ S.biUnion vars`. -/
theorem vars_mkOr_subset [DecidableEq V] (S : Finset (MFormula V)) :
    (mkOr S).vars ⊆ S.biUnion vars := by
  classical
  have hdisj_vars : ∀ x : MFormula V, ∀ u ∈ x.disjuncts, u.vars ⊆ x.vars := by
    intro x u hu
    cases x with
    | const b =>
      cases b
      · simp [disjuncts] at hu
      · simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
    | var v => simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
    | neg a => simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
    | disj cs =>
      simp only [disjuncts, List.mem_toFinset] at hu
      intro v hv; exact mem_vars_disj.2 ⟨u, hu, hv⟩
  have hU_vars : ∀ u ∈ S.biUnion disjuncts, u.vars ⊆ S.biUnion vars := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
    exact (hdisj_vars s u hus).trans (Finset.subset_biUnion_of_mem vars hs)
  unfold mkOr
  dsimp only
  split_ifs with ht h0 h1
  · simp
  · simp
  · exact hU_vars _ (choose_mem_of_card_eq_one h1)
  · intro v hv
    obtain ⟨u, hu, hvu⟩ := mem_vars_disj.1 hv
    exact hU_vars u (Finset.mem_toList.1 hu) hvu

theorem vars_merge_subset [DecidableEq V] (f : BFormula V) : (merge f).vars ⊆ f.vars := by
  induction f with
  | const _ => simp
  | var _ => simp
  | neg _ ih => simpa [vars_mkNeg] using ih
  | or a b iha ihb =>
    refine (vars_mkOr_subset _).trans ?_
    intro v hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact Finset.mem_union_left _ (iha hvs)
    · exact Finset.mem_union_right _ (ihb (Finset.mem_singleton.1 hs ▸ hvs))

/-- `orDepth (merge f) ≤ f.orDepth` (hence `≤ f.altDepth`). -/
theorem orDepth_merge_le [DecidableEq V] (f : BFormula V) : (merge f).orDepth ≤ f.orDepth := by
  suffices h : (merge f).orDepth ≤ BFormula.orDepthAux false f ∧
      (∀ u ∈ (merge f).disjuncts, u.orDepth ≤ BFormula.orDepthAux true f) from h.1
  induction f with
  | const b =>
    cases b <;> simp
  | var v =>
    simp
  | neg a ih =>
    refine ⟨?_, ?_⟩
    · simpa [orDepth_mkNeg] using ih.1
    · intro u hu
      cases hm : merge a with
      | const b =>
        rw [merge_neg, hm, mkNeg_const] at hu
        cases b
        · simp only [Bool.not_false, disjuncts_const_true, Finset.mem_singleton] at hu
          subst hu; simp
        · simp at hu
      | var v =>
        rw [merge_neg, hm] at hu
        simp only [mkNeg_var, disjuncts_neg, Finset.mem_singleton] at hu; subst hu
        simp
      | neg a' =>
        rw [merge_neg, hm] at hu
        simp only [mkNeg_neg, disjuncts_neg, Finset.mem_singleton] at hu; subst hu
        simpa [hm] using ih.1
      | disj cs =>
        rw [merge_neg, hm] at hu
        simp only [mkNeg_disj, disjuncts_neg, Finset.mem_singleton] at hu; subst hu
        simpa [hm] using ih.1
  | or a b iha ihb =>
    have hU : ∀ u ∈ ({merge a, merge b} : Finset (MFormula V)).biUnion disjuncts,
        u.orDepth ≤ max (BFormula.orDepthAux true a) (BFormula.orDepthAux true b) := by
      intro u hu
      obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact (iha.2 u hus).trans (le_max_left _ _)
      · exact (ihb.2 u (Finset.mem_singleton.1 hs ▸ hus)).trans (le_max_right _ _)
    have hfold : ∀ l : List (MFormula V), (∀ u ∈ l, u.orDepth ≤
        max (BFormula.orDepthAux true a) (BFormula.orDepthAux true b)) →
        l.foldr (fun c acc => max c.orDepth acc) 0 ≤
        max (BFormula.orDepthAux true a) (BFormula.orDepthAux true b) := by
      intro l hl
      induction l with
      | nil => simp
      | cons x rest ihr =>
        simp only [List.foldr_cons]
        exact max_le (hl x List.mem_cons_self) (ihr fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, ?_⟩
    · simp only [merge_or, mkOr2, BFormula.orDepthAux_or_false]
      unfold mkOr; dsimp only
      split_ifs with ht h0 h1
      · simp
      · simp
      · exact (hU _ (choose_mem_of_card_eq_one h1)).trans (Nat.le_add_left _ 1)
      · simp only [orDepth_disj]
        exact Nat.add_le_add_left (hfold _ fun u hu => hU u (Finset.mem_toList.1 hu)) 1
    · intro u hu
      simp only [merge_or, mkOr2, BFormula.orDepthAux_or_true] at hu ⊢
      by_cases ht : const true ∈ ({merge a, merge b} : Finset (MFormula V)).biUnion disjuncts
      · have hmk : mkOr {merge a, merge b} = const true := by
          unfold mkOr; dsimp only; simp only [ht, ↓reduceIte]
        rw [hmk] at hu
        simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; simp
      · rw [disjuncts_mkOr_of_not_mem (fun s hs => by
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact isNormal_merge a
          · exact Finset.mem_singleton.1 hs ▸ isNormal_merge b) ht] at hu
        exact hU u hu

/-- Every non-constant subformula of `merge f` is `merge g` for some `g ∈ f.subformulas`. -/
theorem mem_subformulas_merge [DecidableEq V] {f : BFormula V} {x : MFormula V}
    (hx : x ∈ (merge f).subformulas) (hnc : x.isConst = false) :
    ∃ g ∈ f.subformulas, merge g = x := by
  induction f generalizing x with
  | const b =>
    simp only [merge, subformulas, Finset.mem_singleton] at hx
    subst hx; simp [isConst] at hnc
  | var v =>
    simp only [merge, subformulas, Finset.mem_singleton] at hx
    subst hx; exact ⟨BFormula.var v, BFormula.self_mem_subformulas _, rfl⟩
  | neg a ih =>
    cases hm : merge a with
    | const b =>
      rw [merge, hm, mkNeg] at hx
      simp only [subformulas, Finset.mem_singleton] at hx
      subst hx; simp [isConst] at hnc
    | var _ | neg _ | disj _ =>
      rw [merge, hm] at hx
      change x ∈ (neg _).subformulas at hx
      rw [subformulas] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact ⟨BFormula.neg a, BFormula.self_mem_subformulas _, by simp [merge, hm, mkNeg]⟩
      · obtain ⟨g, hga, hgx⟩ := ih (hm ▸ hx') hnc
        exact ⟨g, Finset.mem_insert_of_mem hga, hgx⟩
  | or a b iha ihb =>
    by_cases heq : x = merge (BFormula.or a b)
    · exact ⟨BFormula.or a b, BFormula.self_mem_subformulas _, heq.symm⟩
    · -- `x` is a proper subformula of `mkOr2 (merge a) (merge b)`, so `x` lies in
      -- `(merge a).subformulas` or `(merge b).subformulas`.
      have hprop : x ∈ (merge a).subformulas ∨ x ∈ (merge b).subformulas := by
        have hdisj_sub : ∀ {y : MFormula V}, ∀ u ∈ y.disjuncts, u.subformulas ⊆ y.subformulas := by
          intro y u hu
          cases y with
          | const c =>
            cases c
            · simp [disjuncts] at hu
            · simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
          | var v => simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
          | neg a' => simp only [disjuncts, Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
          | disj cs =>
            simp only [disjuncts, List.mem_toFinset] at hu
            intro z hz; exact mem_subformulas_disj.2 (Or.inr ⟨u, hu, hz⟩)
        rw [merge, mkOr2] at hx heq
        unfold mkOr at hx heq; dsimp only at hx heq
        split_ifs at hx heq with ht h0 h1
        · simp only [subformulas, Finset.mem_singleton] at hx; exact absurd hx heq
        · simp only [subformulas, Finset.mem_singleton] at hx; exact absurd hx heq
        · have hmem := choose_mem_of_card_eq_one h1
          obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hmem
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact Or.inl (hdisj_sub _ hus hx)
          · exact Or.inr (hdisj_sub _ (Finset.mem_singleton.1 hs ▸ hus) hx)
        · rcases mem_subformulas_disj.1 hx with htop | ⟨u, hu, hxu⟩
          · exact absurd htop heq
          · obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 (Finset.mem_toList.1 hu)
            rcases Finset.mem_insert.1 hs with rfl | hs
            · exact Or.inl (hdisj_sub _ hus hxu)
            · exact Or.inr (hdisj_sub _ (Finset.mem_singleton.1 hs ▸ hus) hxu)
      rcases hprop with hxa | hxb
      · obtain ⟨g, hg, hgx⟩ := iha hxa hnc
        exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_left _ hg), hgx⟩
      · obtain ⟨g, hg, hgx⟩ := ihb hxb hnc
        exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_right _ hg), hgx⟩

end MFormula

end Papers.arxiv_2403_02275
