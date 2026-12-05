module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Pezlar, "A logic of judgmental
   existence and its relation to proof irrelevance", arXiv:2405.14481 (v1),
   https://arxiv.org/abs/2405.14481v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14481.AlphaBisimulation

import Mathlib.Tactic.SplitIfs

/-!
# Capture-Avoiding Parallel Substitution and Typing Preservation

Formalization of simultaneous capture-avoiding parallel substitution (`Expr.psubst`), context
domain lists (`CompCtx.domVars`), commutation with locally-nameless erasure (`Expr.toLN_psubst`),
binder-opening equivalence bridges modulo `Expr.AlphaEquiv`, and typing preservation
(`HasType.psubst` and binder body typing lemmas) supporting the fundamental lemma of reducibility in
Ivo Pezlar, *A logic of judgmental existence and its relation to proof irrelevance*
(`arXiv:2405.14481v1`), verified under standard Lean axioms.

## Main declarations

- `CompCtx.domVars`, `CompCtx.mem_domVars_of_lookup`: bound variable names of a computational
  typing context.
- `Expr.psubst`, `Expr.psubst_nil`, `Expr.psubst_var_id`, `Expr.IsTerm.psubst`: simultaneous
  capture-avoiding parallel substitution and preservation of `Expr.IsTerm`.
- `Expr.toLN_psubst`, `Expr.psubst_lam_subst_alphaEquiv`, `Expr.psubst_lamJ_subst_alphaEquiv`,
  `Expr.psubst_letBox_subst_alphaEquiv`, `Expr.psubst_letBoxJ_subst_alphaEquiv`: commutation with
  `Expr.toLN` and single-binder substitution bridges modulo `Expr.AlphaEquiv`.
- `HasType.psubst`, `HasType.psubst_lam_body`, `HasType.psubst_lamJ_body`,
  `HasType.psubst_letBox_body`, `HasType.psubst_letBoxJ_body`: typing preservation under parallel
  substitution on whole expressions and under bound constructors.

## Source correspondence

- `main.tex`, Section 3.2.3, Lemma 8 (lines 1265–1375):
  `CompCtx.domVars`, `Expr.psubst`, `Expr.psubst_lam_subst_alphaEquiv`,
  `Expr.psubst_lamJ_subst_alphaEquiv`, `Expr.psubst_letBox_subst_alphaEquiv`,
  `Expr.psubst_letBoxJ_subst_alphaEquiv`, `HasType.psubst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14481

universe u

/-! ### Context Domains and Capture-Avoiding Parallel Substitution -/

/-- List of bound variable names occurring in a computational context `Γ : CompCtx P`. -/
def CompCtx.domVars {P : Type u} (Γ : CompCtx P) : List Nat := Γ.map Prod.fst

/-- Definitional unfolding of `CompCtx.domVars`. -/
theorem CompCtx.domVars_def {P : Type u} (Γ : CompCtx P) :
    CompCtx.domVars Γ = Γ.map Prod.fst := by rfl

/-- Domain variables of the empty context. -/
@[simp] theorem CompCtx.domVars_nil {P : Type u} :
    CompCtx.domVars ([] : CompCtx P) = [] := by rfl

/-- Domain variables of a cons context `(x, φ) :: Γ`. -/
@[simp] theorem CompCtx.domVars_cons {P : Type u} (x : Nat) (φ : PropForm P) (Γ : CompCtx P) :
    CompCtx.domVars ((x, φ) :: Γ) = x :: CompCtx.domVars Γ := by rfl

/-- Any variable successfully looked up in `Γ` belongs to `CompCtx.domVars Γ`. -/
theorem CompCtx.mem_domVars_of_lookup {P : Type u} {Γ : CompCtx P} {x : Nat} {φ : PropForm P}
    (h : CompCtx.lookup Γ x = some φ) : x ∈ CompCtx.domVars Γ := by
  induction Γ with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨y, ψ⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [lookup_cons_ne _ _ hxy] at h
        exact List.mem_cons_of_mem _ (ih h)

namespace Expr

/-- Capture-avoiding simultaneous parallel substitution `e.psubst xs σ`, substituting `σ x` for
each free variable `x ∈ xs` in `e` while $\alpha$-renaming binders that capture free variables
of active substitutions. -/
def psubst (xs : List Nat) (σ : Nat → Expr) (e : Expr) : Expr :=
  match e with
  | .var x => if x ∈ xs then σ x else .var x
  | .ap e₁ e₂ => .ap (e₁.psubst xs σ) (e₂.psubst xs σ)
  | .apJ e₁ e₂ => .apJ (e₁.psubst xs σ) (e₂.psubst xs σ)
  | .box e₀ => .box (e₀.psubst xs σ)
  | .boxJ e₀ => .boxJ (e₀.psubst xs σ)
  | .lam y body =>
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .lam z ((body.renameVar y z).psubst xs' σ)
      else .lam y (body.psubst xs' σ)
  | .lamJ y body =>
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .lamJ z ((body.renameVar y z).psubst xs' σ)
      else .lamJ y (body.psubst xs' σ)
  | .letBox y t body =>
      let t' := t.psubst xs σ
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .letBox z t' ((body.renameVar y z).psubst xs' σ)
      else .letBox y t' (body.psubst xs' σ)
  | .letBoxJ y e₁ body =>
      let e₁' := e₁.psubst xs σ
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .letBoxJ z e₁' ((body.renameVar y z).psubst xs' σ)
      else .letBoxJ y e₁' (body.psubst xs' σ)
termination_by e.size

/-- Parallel substitution on `.var x`. -/
@[simp] theorem psubst_var (xs : List Nat) (σ : Nat → Expr) (x : Nat) :
    (var x).psubst xs σ = if x ∈ xs then σ x else .var x := by rw [psubst]
/-- Parallel substitution distributes over `.ap`. -/
@[simp] theorem psubst_ap (xs : List Nat) (σ : Nat → Expr) (e₁ e₂ : Expr) :
    (ap e₁ e₂).psubst xs σ = ap (e₁.psubst xs σ) (e₂.psubst xs σ) := by rw [psubst]
/-- Parallel substitution distributes over `.apJ`. -/
@[simp] theorem psubst_apJ (xs : List Nat) (σ : Nat → Expr) (e₁ e₂ : Expr) :
    (apJ e₁ e₂).psubst xs σ = apJ (e₁.psubst xs σ) (e₂.psubst xs σ) := by rw [psubst]
/-- Parallel substitution commutes with `.box`. -/
@[simp] theorem psubst_box (xs : List Nat) (σ : Nat → Expr) (e₀ : Expr) :
    (box e₀).psubst xs σ = box (e₀.psubst xs σ) := by rw [psubst]
/-- Parallel substitution commutes with `.boxJ`. -/
@[simp] theorem psubst_boxJ (xs : List Nat) (σ : Nat → Expr) (e₀ : Expr) :
    (boxJ e₀).psubst xs σ = boxJ (e₀.psubst xs σ) := by rw [psubst]

/-- Full unfolding equation for `Expr.psubst` on `.lam y body`. -/
theorem psubst_lam_eq (xs : List Nat) (σ : Nat → Expr) (y : Nat) (body : Expr) :
    (lam y body).psubst xs σ =
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .lam z ((body.renameVar y z).psubst xs' σ)
      else .lam y (body.psubst xs' σ) := by rw [psubst]

/-- Full unfolding equation for `Expr.psubst` on `.lamJ y body`. -/
theorem psubst_lamJ_eq (xs : List Nat) (σ : Nat → Expr) (y : Nat) (body : Expr) :
    (lamJ y body).psubst xs σ =
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .lamJ z ((body.renameVar y z).psubst xs' σ)
      else .lamJ y (body.psubst xs' σ) := by rw [psubst]

/-- Full unfolding equation for `Expr.psubst` on `.letBox y t body`. -/
theorem psubst_letBox_eq (xs : List Nat) (σ : Nat → Expr) (y : Nat) (t body : Expr) :
    (letBox y t body).psubst xs σ =
      let t' := t.psubst xs σ
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .letBox z t' ((body.renameVar y z).psubst xs' σ)
      else .letBox y t' (body.psubst xs' σ) := by rw [psubst]

/-- Full unfolding equation for `Expr.psubst` on `.letBoxJ y e₁ body`. -/
theorem psubst_letBoxJ_eq (xs : List Nat) (σ : Nat → Expr) (y : Nat) (e₁ body : Expr) :
    (letBoxJ y e₁ body).psubst xs σ =
      let e₁' := e₁.psubst xs σ
      let xs' := xs.filter (· != y)
      if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
        let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
        .letBoxJ z e₁' ((body.renameVar y z).psubst xs' σ)
      else .letBoxJ y e₁' (body.psubst xs' σ) := by rw [psubst]

/-- Parallel substitution over the empty variable list `[]` is the identity. -/
@[simp] theorem psubst_nil (σ : Nat → Expr) (e : Expr) : e.psubst [] σ = e := by
  induction e with
  | var x => simp
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | boxJ _ ih => simp [ih]
  | lam y body ih => rw [psubst_lam_eq]; simp [ih]
  | lamJ y body ih => rw [psubst_lamJ_eq]; simp [ih]
  | letBox y t body iht ihb => rw [psubst_letBox_eq]; simp [iht, ihb]
  | letBoxJ y e₁ body ih₁ ih₂ => rw [psubst_letBoxJ_eq]; simp [ih₁, ih₂]

/-- Parallel substitution with the identity variable map `Expr.var` is the identity. -/
@[simp] theorem psubst_var_id (xs : List Nat) (e : Expr) : e.psubst xs var = e := by
  have hf : ∀ (xs : List Nat) (y : Nat),
      (xs.filter (· != y)).any (fun x ↦ decide (y ∈ (var x).freeVars)) = false := by
    intro xs y; rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨x, hx, hd⟩; simp only [List.mem_filter, bne_iff_ne] at hx
    simp only [freeVars_var, List.mem_singleton, decide_eq_true_eq] at hd
    exact hx.2 hd.symm
  induction e generalizing xs with
  | var x => simp
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | boxJ _ ih => simp [ih]
  | lam y body ih => rw [psubst_lam_eq]; dsimp only; rw [hf]; simp [ih]
  | lamJ y body ih => rw [psubst_lamJ_eq]; dsimp only; rw [hf]; simp [ih]
  | letBox y t body iht ihb => rw [psubst_letBox_eq]; dsimp only; rw [hf]; simp [iht, ihb]
  | letBoxJ y e₁ body ih₁ ih₂ => rw [psubst_letBoxJ_eq]; dsimp only; rw [hf]; simp [ih₁, ih₂]

private theorem isTerm_psubst_aux (σ : Nat → Expr) :
    ∀ n (xs : List Nat) (e : Expr), e.size = n →
      (∀ x ∈ xs, (σ x).IsTerm) → e.IsTerm → (e.psubst xs σ).IsTerm := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro xs e hn hσ he; subst hn
      match e with
      | .var x => rw [psubst_var]; split_ifs with hx <;> simp [hσ, hx]
      | .ap e₁ e₂ =>
          simp only [isTerm_ap] at he; rw [psubst_ap, isTerm_ap]
          exact ⟨ih e₁.size (by simp; omega) xs e₁ rfl hσ he.1,
            ih e₂.size (by simp; omega) xs e₂ rfl hσ he.2⟩
      | .box _ => simp
      | .lam y body =>
          simp only [isTerm_lam] at he; rw [psubst_lam_eq]; dsimp only
          have hσ' : ∀ x ∈ xs.filter (· != y), (σ x).IsTerm :=
            fun x hx ↦ hσ x (List.mem_filter.mp hx).1
          split_ifs
          · simp only [isTerm_lam]
            exact ih (body.renameVar y _).size (by simp) _ _ rfl hσ'
              ((isTerm_renameVar y _ body).mpr he)
          · simp only [isTerm_lam]; exact ih body.size (by simp) _ _ rfl hσ' he
      | .letBox _ _ _ | .lamJ _ _ | .apJ _ _ | .boxJ _ | .letBoxJ _ _ _ => simp at he

/-- Parallel substitution of proof terms into a proof term produces a proof term. -/
theorem IsTerm.psubst {xs : List Nat} {σ : Nat → Expr} {e : Expr}
    (hσ : ∀ x ∈ xs, (σ x).IsTerm) (he : e.IsTerm) : (e.psubst xs σ).IsTerm :=
  isTerm_psubst_aux σ e.size xs e rfl hσ he

private theorem psubst_foldr_le (σ : Nat → Expr) (y : Nat) (xs : List Nat) :
    y ≤ xs.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y ∧
      ∀ x ∈ xs, x ≤ xs.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y ∧
        (σ x).maxVar ≤ xs.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldr_cons, List.mem_cons]
      refine ⟨Nat.le_trans ih.1 (by omega), fun x hx ↦ ?_⟩
      rcases hx with rfl | htl
      · exact ⟨by omega, by omega⟩
      · exact ⟨Nat.le_trans (ih.2 x htl).1 (by omega), Nat.le_trans (ih.2 x htl).2 (by omega)⟩

/-! ### Commutation with `Expr.toLN` and Binder-Opening Bridges -/

private theorem closeFVar_psubst_binder (xs : List Nat) (σ : Nat → Expr) (y : Nat) (body : Expr)
    (ih_ren :
      let xs' := xs.filter (· != y)
      let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
      ((body.renameVar y z).psubst xs' σ).toLN =
        (body.renameVar y z).toLN.psubstFVar
          (fun x ↦ if x ∈ xs' then (σ x).toLN else .fvar x))
    (ih_body :
      let xs' := xs.filter (· != y)
      (body.psubst xs' σ).toLN =
        body.toLN.psubstFVar (fun x ↦ if x ∈ xs' then (σ x).toLN else .fvar x)) :
    (let xs' := xs.filter (· != y)
     if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
       let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
       ((body.renameVar y z).psubst xs' σ).toLN.closeFVar 0 z
     else (body.psubst xs' σ).toLN.closeFVar 0 y) =
      (body.toLN.closeFVar 0 y).psubstFVar
        (fun x ↦ if x ∈ xs then (σ x).toLN else .fvar x) := by
  let xs' := xs.filter (· != y)
  let ρ : Nat → LNExpr := fun x ↦ if x ∈ xs then (σ x).toLN else .fvar x
  have hρ' : (fun x ↦ if x ∈ xs' then (σ x).toLN else .fvar x) =
      (fun x ↦ if x = y then .fvar y else ρ x) := by
    funext x; by_cases hxy : x = y
    · subst hxy; simp [xs', List.mem_filter]
    · simp [xs', ρ, List.mem_filter, bne_iff_ne, hxy]
  dsimp only
  split_ifs with hany
  · let M := xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y
    let z := max body.maxVar M + 1
    have hfold := psubst_foldr_le σ y xs'
    have hzM : M < z := by omega
    have hz_body : body.maxVar < z := by omega
    have hfresh : ∀ x ∈ body.toLN.fvars, x ≠ y → z ∉ (ρ x).fvars := by
      intro x hx hxy
      by_cases hxs : x ∈ xs
      · have hxs' : x ∈ xs' := List.mem_filter.mpr ⟨hxs, bne_iff_ne.mpr hxy⟩
        have hzσ : (σ x).maxVar < z := Nat.lt_of_le_of_lt (hfold.2 x hxs').2 hzM
        simp only [ρ, hxs, ↓reduceIte]
        exact mt mem_fvars_toLN.mp (not_mem_freeVars_of_maxVar_lt hzσ)
      · simp only [ρ, hxs, ↓reduceIte, LNExpr.fvars_fvar, List.mem_singleton]
        have hle := le_maxVar_of_mem_freeVars (mem_fvars_toLN.mp hx); omega
    have hρz : ρ z = .fvar z := by
      have hzx : z ∉ xs := fun hm ↦ by
        have hzy : z ≠ y := by omega
        have hle := (hfold.2 z (List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hzy⟩)).1
        omega
      simp [ρ, hzx]
    rw [ih_ren, hρ', toLN_renameVar hz_body,
      LNExpr.psubstFVar_substFVar_fvar
        (mt mem_fvars_toLN.mp (not_mem_freeVars_of_maxVar_lt hz_body)) hρz,
      LNExpr.psubstFVar_closeFVar hfresh]
  · have hfresh : ∀ x ∈ body.toLN.fvars, x ≠ y → y ∉ (ρ x).fvars := by
      intro x _ hxy
      by_cases hxs : x ∈ xs
      · have hxs' : x ∈ xs' := List.mem_filter.mpr ⟨hxs, bne_iff_ne.mpr hxy⟩
        have hny : y ∉ (σ x).freeVars := fun hm ↦
          hany (List.any_eq_true.mpr ⟨x, hxs', decide_eq_true hm⟩)
        simpa [ρ, hxs, mem_fvars_toLN] using hny
      · simp [ρ, hxs, hxy.symm]
    rw [ih_body, hρ', LNExpr.psubstFVar_closeFVar hfresh]

private theorem toLN_psubst_aux (σ : Nat → Expr) :
    ∀ n (xs : List Nat) (e : Expr), e.size = n →
      (e.psubst xs σ).toLN =
        e.toLN.psubstFVar (fun x ↦ if x ∈ xs then (σ x).toLN else .fvar x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro xs e hn; subst hn
      match e with
      | .var x => by_cases hx : x ∈ xs <;> simp [hx]
      | .box e₀ | .boxJ e₀ => simp [ih e₀.size (by simp) xs e₀ rfl]
      | .ap e₁ e₂ | .apJ e₁ e₂ =>
          simp [ih e₁.size (by simp; omega) xs e₁ rfl,
            ih e₂.size (by simp; omega) xs e₂ rfl]
      | .lam y body =>
          rw [psubst_lam_eq]
          have hb := closeFVar_psubst_binder xs σ y body
            (ih _ (by simp) _ _ rfl) (ih body.size (by simp) _ body rfl)
          dsimp only at hb ⊢
          split_ifs at hb ⊢ <;>
            · simp only [toLN_lam, LNExpr.psubstFVar_lam]
              exact congrArg (LNExpr.lam false) hb
      | .lamJ y body =>
          rw [psubst_lamJ_eq]
          have hb := closeFVar_psubst_binder xs σ y body
            (ih _ (by simp) _ _ rfl) (ih body.size (by simp) _ body rfl)
          dsimp only at hb ⊢
          split_ifs at hb ⊢ <;>
            · simp only [toLN_lamJ, LNExpr.psubstFVar_lam]
              exact congrArg (LNExpr.lam true) hb
      | .letBox y t body =>
          rw [psubst_letBox_eq]
          have iht := ih t.size (by simp; omega) xs t rfl
          have hb := closeFVar_psubst_binder xs σ y body
            (ih _ (by simp; omega) _ _ rfl) (ih body.size (by simp; omega) _ body rfl)
          dsimp only at hb ⊢
          split_ifs at hb ⊢ <;>
            · simp only [toLN_letBox, LNExpr.psubstFVar_letBox]
              exact congrArg₂ (LNExpr.letBox false) iht hb
      | .letBoxJ y t body =>
          rw [psubst_letBoxJ_eq]
          have iht := ih t.size (by simp; omega) xs t rfl
          have hb := closeFVar_psubst_binder xs σ y body
            (ih _ (by simp; omega) _ _ rfl) (ih body.size (by simp; omega) _ body rfl)
          dsimp only at hb ⊢
          split_ifs at hb ⊢ <;>
            · simp only [toLN_letBoxJ, LNExpr.psubstFVar_letBox]
              exact congrArg₂ (LNExpr.letBox true) iht hb

/-- Parallel substitution commutes with locally-nameless erasure `Expr.toLN`. -/
theorem toLN_psubst (xs : List Nat) (σ : Nat → Expr) (e : Expr) :
    (e.psubst xs σ).toLN =
      e.toLN.psubstFVar (fun x ↦ if x ∈ xs then (σ x).toLN else .fvar x) :=
  toLN_psubst_aux σ e.size xs e rfl

private theorem psubst_binder_subst_aux {xs : List Nat} {σ : Nat → Expr} {y z : Nat}
    {body body' a : Expr}
    (hcl : body'.toLN.closeFVar 0 z =
      (body.toLN.closeFVar 0 y).psubstFVar (fun x ↦ if x ∈ xs then (σ x).toLN else .fvar x)) :
    (body'.subst a z).AlphaEquiv (body.psubst (y :: xs) (fun w ↦ if w = y then a else σ w)) := by
  rw [alphaEquiv_iff, toLN_subst, toLN_psubst,
    ← LNExpr.openBVar_closeFVar (lcAt_toLN body'), hcl]
  have hlc : ∀ x, (if x ∈ xs then (σ x).toLN else LNExpr.fvar x).LCAt 0 := fun x ↦ by
    split_ifs
    · exact lcAt_toLN (σ x)
    · simpa only [← Expr.toLN_var] using lcAt_toLN (.var x)
  rw [LNExpr.openBVar_psubstFVar_closeFVar (lcAt_toLN body) hlc]
  congr 1; funext w; by_cases hwy : w = y <;> simp [hwy]

/-- Binder-opening bridge for `.lam`: substituting `a` for `z` in `body'` after
`(lam y body).psubst xs σ = .lam z body'` is $\alpha$-equivalent to parallel substitution under
the extended binder list `y :: xs`. -/
theorem psubst_lam_subst_alphaEquiv {xs : List Nat} {σ : Nat → Expr} {y z : Nat}
    {body body' : Expr} (h : (lam y body).psubst xs σ = .lam z body') (a : Expr) :
    (body'.subst a z).AlphaEquiv (body.psubst (y :: xs) (fun w ↦ if w = y then a else σ w)) := by
  have hln := congrArg Expr.toLN h; rw [toLN_psubst] at hln
  simp only [toLN_lam, LNExpr.psubstFVar_lam, LNExpr.lam.injEq, true_and] at hln
  exact psubst_binder_subst_aux hln.symm

/-- Binder-opening bridge for `.lamJ`. -/
theorem psubst_lamJ_subst_alphaEquiv {xs : List Nat} {σ : Nat → Expr} {y z : Nat}
    {body body' : Expr} (h : (lamJ y body).psubst xs σ = .lamJ z body') (a : Expr) :
    (body'.subst a z).AlphaEquiv (body.psubst (y :: xs) (fun w ↦ if w = y then a else σ w)) := by
  have hln := congrArg Expr.toLN h; rw [toLN_psubst] at hln
  simp only [toLN_lamJ, LNExpr.psubstFVar_lam, LNExpr.lam.injEq, true_and] at hln
  exact psubst_binder_subst_aux hln.symm

/-- Binder-opening bridge for `.letBox`. -/
theorem psubst_letBox_subst_alphaEquiv {xs : List Nat} {σ : Nat → Expr} {y z : Nat}
    {t t' body body' : Expr} (h : (letBox y t body).psubst xs σ = .letBox z t' body') (a : Expr) :
    (body'.subst a z).AlphaEquiv (body.psubst (y :: xs) (fun w ↦ if w = y then a else σ w)) := by
  have hln := congrArg Expr.toLN h; rw [toLN_psubst] at hln
  simp only [toLN_letBox, LNExpr.psubstFVar_letBox, LNExpr.letBox.injEq, true_and] at hln
  exact psubst_binder_subst_aux hln.2.symm

/-- Binder-opening bridge for `.letBoxJ`. -/
theorem psubst_letBoxJ_subst_alphaEquiv {xs : List Nat} {σ : Nat → Expr} {y z : Nat}
    {e₁ e₁' body body' : Expr}
    (h : (letBoxJ y e₁ body).psubst xs σ = .letBoxJ z e₁' body') (a : Expr) :
    (body'.subst a z).AlphaEquiv (body.psubst (y :: xs) (fun w ↦ if w = y then a else σ w)) := by
  have hln := congrArg Expr.toLN h; rw [toLN_psubst] at hln
  simp only [toLN_letBoxJ, LNExpr.psubstFVar_letBox, LNExpr.letBox.injEq, true_and] at hln
  exact psubst_binder_subst_aux hln.2.symm

private theorem mem_freeVars_renameVar {e : Expr} {old new x : Nat}
    (hx : x ∈ (e.renameVar old new).freeVars) : x = new ∨ (x ≠ old ∧ x ∈ e.freeVars) := by
  induction e with
  | var y =>
      by_cases hy : y = old
      · subst hy
        simp only [renameVar_var_self, freeVars_var, List.mem_singleton] at hx
        exact Or.inl hx
      · simp only [renameVar_var_ne hy, freeVars_var, List.mem_singleton] at hx
        refine Or.inr ⟨hx ▸ hy, ?_⟩
        simp only [freeVars_var, List.mem_singleton]
        exact hx
  | box _ ih | boxJ _ ih =>
      simp only [renameVar_box, renameVar_boxJ, freeVars_box, freeVars_boxJ] at hx ⊢
      exact ih hx
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ =>
      simp only [renameVar_ap, renameVar_apJ, freeVars_ap, freeVars_apJ, List.mem_append] at hx ⊢
      rcases hx with h₁ | h₂
      · exact (ih₁ h₁).imp_right fun h ↦ ⟨h.1, Or.inl h.2⟩
      · exact (ih₂ h₂).imp_right fun h ↦ ⟨h.1, Or.inr h.2⟩
  | lam y _ ih =>
      by_cases hy : y = old
      · subst hy
        simp only [renameVar_lam_self, freeVars_lam, List.mem_filter, bne_iff_ne] at hx ⊢
        exact Or.inr ⟨hx.2, hx⟩
      · simp only [renameVar_lam_ne hy, freeVars_lam, List.mem_filter, bne_iff_ne] at hx ⊢
        exact (ih hx.1).imp_right fun h ↦ ⟨h.1, ⟨h.2, hx.2⟩⟩
  | lamJ y _ ih =>
      by_cases hy : y = old
      · subst hy
        simp only [renameVar_lamJ_self, freeVars_lamJ, List.mem_filter, bne_iff_ne] at hx ⊢
        exact Or.inr ⟨hx.2, hx⟩
      · simp only [renameVar_lamJ_ne hy, freeVars_lamJ, List.mem_filter, bne_iff_ne] at hx ⊢
        exact (ih hx.1).imp_right fun h ↦ ⟨h.1, ⟨h.2, hx.2⟩⟩
  | letBox y _ _ iht ihb =>
      by_cases hy : y = old
      · subst hy
        simp only [renameVar_letBox_self, freeVars_letBox, List.mem_append, List.mem_filter,
          bne_iff_ne] at hx ⊢
        rcases hx with h₁ | ⟨h₂, hxy⟩
        · exact (iht h₁).imp_right fun h ↦ ⟨h.1, Or.inl h.2⟩
        · exact Or.inr ⟨hxy, Or.inr ⟨h₂, hxy⟩⟩
      · simp only [renameVar_letBox_ne hy, freeVars_letBox, List.mem_append, List.mem_filter,
          bne_iff_ne] at hx ⊢
        rcases hx with h₁ | ⟨h₂, hxy⟩
        · exact (iht h₁).imp_right fun h ↦ ⟨h.1, Or.inl h.2⟩
        · exact (ihb h₂).imp_right fun h ↦ ⟨h.1, Or.inr ⟨h.2, hxy⟩⟩
  | letBoxJ y _ _ iht ihb =>
      by_cases hy : y = old
      · subst hy
        simp only [renameVar_letBoxJ_self, freeVars_letBoxJ, List.mem_append, List.mem_filter,
          bne_iff_ne] at hx ⊢
        rcases hx with h₁ | ⟨h₂, hxy⟩
        · exact (iht h₁).imp_right fun h ↦ ⟨h.1, Or.inl h.2⟩
        · exact Or.inr ⟨hxy, Or.inr ⟨h₂, hxy⟩⟩
      · simp only [renameVar_letBoxJ_ne hy, freeVars_letBoxJ, List.mem_append, List.mem_filter,
          bne_iff_ne] at hx ⊢
        rcases hx with h₁ | ⟨h₂, hxy⟩
        · exact (iht h₁).imp_right fun h ↦ ⟨h.1, Or.inl h.2⟩
        · exact (ihb h₂).imp_right fun h ↦ ⟨h.1, Or.inr ⟨h.2, hxy⟩⟩

end Expr

/-! ### Parallel Typing Preservation (`HasType.psubst` and Binder Bodies) -/

private theorem lookup_isSome_of_mem_freeVars {P : Type u} {Γ : CompCtx P} {e : Expr}
    {m : TypingMode} {φ : PropForm P} (ht : HasType Γ e m φ) :
    ∀ {x : Nat}, x ∈ e.freeVars → ∃ γ, CompCtx.lookup Γ x = some γ := by
  induction ht with
  | @hyp _ y ψ hl =>
      intro x hx; simp only [Expr.freeVars_var, List.mem_singleton] at hx; subst hx; exact ⟨ψ, hl⟩
  | just _ ih => exact ih
  | impIntro _ ih =>
      intro x hx; simp only [Expr.freeVars_lam, List.mem_filter, bne_iff_ne] at hx
      rcases ih hx.1 with ⟨γ, hγ⟩; simp only [CompCtx.lookup_cons_ne _ _ hx.2] at hγ; exact ⟨γ, hγ⟩
  | impElim _ _ ih₁ ih₂ | impElimJ _ _ ih₁ ih₂ =>
      intro x hx; simp only [Expr.freeVars_ap, Expr.freeVars_apJ, List.mem_append] at hx
      exact hx.elim (fun h ↦ ih₁ h) (fun h ↦ ih₂ h)
  | exiIntro _ ih | exiIntroJ _ ih =>
      intro x hx; simp only [Expr.freeVars_box, Expr.freeVars_boxJ] at hx; exact ih hx
  | exiElim _ _ ih₁ ih₂ | exiElimJ _ _ ih₁ ih₂ =>
      intro x hx
      simp only [Expr.freeVars_letBox, Expr.freeVars_letBoxJ, List.mem_append, List.mem_filter,
        bne_iff_ne] at hx
      rcases hx with h₁ | ⟨h₂, hne⟩
      · exact ih₁ h₁
      · rcases ih₂ h₂ with ⟨γ, hγ⟩
        simp only [CompCtx.lookup_cons_ne _ _ hne] at hγ
        exact ⟨γ, hγ⟩
  | impIntroJ _ ih =>
      intro x hx; simp only [Expr.freeVars_lamJ, List.mem_filter, bne_iff_ne] at hx
      rcases ih hx.1 with ⟨γ, hγ⟩; simp only [CompCtx.lookup_cons_ne _ _ hx.2] at hγ; exact ⟨γ, hγ⟩

private theorem psubst_binder_sub_keep {P : Type u} {Γ Δ : CompCtx P} {xs : List Nat}
    {σ : Nat → Expr} {y : Nat} {ψ₁ : PropForm P} {body : Expr}
    (hsub : ∀ x ∈ body.freeVars.filter (· != y), x ∈ xs →
      ∃ γ, CompCtx.lookup Γ x = some γ ∧ HasType Δ (σ x) .rel γ)
    (hkeep : ∀ x ∈ body.freeVars.filter (· != y), x ∉ xs →
      CompCtx.lookup Γ x = CompCtx.lookup Δ x) :
    let xs' := xs.filter (· != y)
    (¬ xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) = true →
      (∀ x ∈ body.freeVars, x ∈ xs' →
        ∃ γ, CompCtx.lookup ((y, ψ₁) :: Γ) x = some γ ∧ HasType ((y, ψ₁) :: Δ) (σ x) .rel γ) ∧
      (∀ x ∈ body.freeVars, x ∉ xs' →
        CompCtx.lookup ((y, ψ₁) :: Γ) x = CompCtx.lookup ((y, ψ₁) :: Δ) x)) ∧
    (let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1;
      (∀ x ∈ (body.renameVar y z).freeVars, x ∈ xs' →
        ∃ γ, CompCtx.lookup ((z, ψ₁) :: Γ) x = some γ ∧ HasType ((z, ψ₁) :: Δ) (σ x) .rel γ) ∧
      (∀ x ∈ (body.renameVar y z).freeVars, x ∉ xs' →
        CompCtx.lookup ((z, ψ₁) :: Γ) x = CompCtx.lookup ((z, ψ₁) :: Δ) x)) := by
  let xs' := xs.filter (· != y)
  refine ⟨fun hany ↦ ⟨fun x hx hmem ↦ ?_, fun x hx hmem ↦ ?_⟩, ?_⟩
  · have hfilt : x ∈ body.freeVars.filter (· != y) :=
      List.mem_filter.mpr ⟨hx, (List.mem_filter.mp hmem).2⟩
    have hxy : x ≠ y := bne_iff_ne.mp (List.mem_filter.mp hmem).2
    rcases hsub x hfilt (List.mem_filter.mp hmem).1 with ⟨γ, hl, ht⟩
    have hny : y ∉ (σ x).freeVars := fun hm ↦
      hany (List.any_eq_true.mpr ⟨x, hmem, decide_eq_true hm⟩)
    exact ⟨γ, by simp [hxy, hl], ht.weaken_fresh hny⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hfilt : x ∈ body.freeVars.filter (· != y) :=
        List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hxy⟩
      have hnx : x ∉ xs := fun hxs ↦ hmem (List.mem_filter.mpr ⟨hxs, bne_iff_ne.mpr hxy⟩)
      simp [hxy, hkeep x hfilt hnx]
  · let z := max body.maxVar (xs'.foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
    have hfold := Expr.psubst_foldr_le σ y xs'
    refine ⟨fun x hx hmem ↦ ?_, fun x hx hmem ↦ ?_⟩
    · have hxy : x ≠ y := bne_iff_ne.mp (List.mem_filter.mp hmem).2
      have hxz : x ≠ z := by have := (hfold.2 x hmem).1; omega
      have hxb : x ∈ body.freeVars := by
        rcases Expr.mem_freeVars_renameVar hx with rfl | ⟨_, hb⟩
        · exact (hxz rfl).elim
        · exact hb
      rcases hsub x (List.mem_filter.mpr ⟨hxb, bne_iff_ne.mpr hxy⟩)
        (List.mem_filter.mp hmem).1 with ⟨γ, hl, ht⟩
      have hnz : z ∉ (σ x).freeVars :=
        Expr.not_mem_freeVars_of_maxVar_lt (Nat.lt_of_le_of_lt (hfold.2 x hmem).2 (by omega))
      exact ⟨γ, by rw [CompCtx.lookup_cons_ne _ _ hxz, hl], ht.weaken_fresh hnz⟩
    · by_cases hxz : x = z
      · rw [hxz, CompCtx.lookup_cons_self, CompCtx.lookup_cons_self]
      · rcases Expr.mem_freeVars_renameVar hx with rfl | ⟨hxy, hb⟩
        · exact (hxz rfl).elim
        · have hnx : x ∉ xs := fun hxs ↦ hmem (List.mem_filter.mpr ⟨hxs, bne_iff_ne.mpr hxy⟩)
          rw [CompCtx.lookup_cons_ne _ _ hxz, CompCtx.lookup_cons_ne _ _ hxz]
          exact hkeep x (List.mem_filter.mpr ⟨hb, bne_iff_ne.mpr hxy⟩) hnx

private theorem hasType_psubst_aux {P : Type u} (σ : Nat → Expr) :
    ∀ n {Γ Δ : CompCtx P} {xs : List Nat} {e : Expr} {m : TypingMode} {φ : PropForm P},
      2 * e.size + (match m with | .rel => 0 | .irr => 1) = n →
      HasType Γ e m φ →
      (∀ x ∈ e.freeVars, x ∈ xs → ∃ γ, CompCtx.lookup Γ x = some γ ∧ HasType Δ (σ x) .rel γ) →
      (∀ x ∈ e.freeVars, x ∉ xs → CompCtx.lookup Γ x = CompCtx.lookup Δ x) →
      HasType Δ (e.psubst xs σ) m φ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro Γ Δ xs e m φ hn ht hsub hkeep; subst hn
      cases ht with
      | @hyp _ x _ hl =>
          rw [Expr.psubst_var]
          by_cases hx : x ∈ xs
          · simp only [hx, ↓reduceIte]
            rcases hsub x (by simp) hx with ⟨γ, hl', hσ⟩
            rw [hl] at hl'; cases hl'; exact hσ
          · simp only [hx, ↓reduceIte]; exact .hyp ((hkeep x (by simp) hx).symm.trans hl)
      | just hrel =>
          exact .just (ih (2 * e.size + 0) (by dsimp only; omega) rfl hrel hsub hkeep)
      | @impIntro _ y body ψ₁ ψ₂ hbody =>
          rw [Expr.psubst_lam_eq]; dsimp only
          have hbk := psubst_binder_sub_keep (y := y) (ψ₁ := ψ₁) (body := body)
            (fun x hx ↦ hsub x (by rw [Expr.freeVars_lam]; exact hx))
            (fun x hx ↦ hkeep x (by rw [Expr.freeVars_lam]; exact hx))
          split_ifs with hany
          · let z := max body.maxVar
              ((xs.filter (· != y)).foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
            exact .impIntro (ih (2 * (body.renameVar y z).size + 0) (by simp) rfl
              (hbody.renameVar_fresh (by omega)) hbk.2.1 hbk.2.2)
          · exact .impIntro (ih (2 * body.size + 0) (by simp) rfl hbody
              (hbk.1 hany).1 (hbk.1 hany).2)
      | @impElim _ e₁ e₂ ψ _ he₁ he₂ =>
          rw [Expr.psubst_ap]
          exact .impElim
            (ih (2 * e₁.size + 0) (by simp; omega) rfl he₁
              (fun x hx ↦ hsub x (by simp [hx])) (fun x hx ↦ hkeep x (by simp [hx])))
            (ih (2 * e₂.size + 0) (by simp; omega) rfl he₂
              (fun x hx ↦ hsub x (by simp [hx])) (fun x hx ↦ hkeep x (by simp [hx])))
      | @exiIntro _ e₀ _ he₀ =>
          rw [Expr.psubst_box]
          exact .exiIntro (ih (2 * e₀.size + 1) (by simp; omega) rfl he₀
            (fun x hx ↦ hsub x (by simpa using hx)) (fun x hx ↦ hkeep x (by simpa using hx)))
      | @exiElim _ y t body ψ _ ht₀ hbody =>
          rw [Expr.psubst_letBox_eq]; dsimp only
          have ht₀' := ih (2 * t.size + 0) (by simp; omega) rfl ht₀
            (fun x hx ↦ hsub x (by simp [hx])) (fun x hx ↦ hkeep x (by simp [hx]))
          have hbk := psubst_binder_sub_keep (y := y) (ψ₁ := ψ) (body := body)
            (fun x hx ↦ hsub x (by rw [Expr.freeVars_letBox]; exact List.mem_append_right _ hx))
            (fun x hx ↦ hkeep x (by rw [Expr.freeVars_letBox]; exact List.mem_append_right _ hx))
          split_ifs with hany
          · let z := max body.maxVar
              ((xs.filter (· != y)).foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
            exact .exiElim ht₀' (ih (2 * (body.renameVar y z).size + 1) (by simp; omega) rfl
              (hbody.renameVar_fresh (by omega)) hbk.2.1 hbk.2.2)
          · exact .exiElim ht₀' (ih (2 * body.size + 1) (by simp; omega) rfl hbody
              (hbk.1 hany).1 (hbk.1 hany).2)
      | @impIntroJ _ y body ψ₁ ψ₂ hbody =>
          rw [Expr.psubst_lamJ_eq]; dsimp only
          have hbk := psubst_binder_sub_keep (y := y) (ψ₁ := ψ₁) (body := body)
            (fun x hx ↦ hsub x (by rw [Expr.freeVars_lamJ]; exact hx))
            (fun x hx ↦ hkeep x (by rw [Expr.freeVars_lamJ]; exact hx))
          split_ifs with hany
          · let z := max body.maxVar
              ((xs.filter (· != y)).foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
            exact .impIntroJ (ih (2 * (body.renameVar y z).size + 1) (by simp) rfl
              (hbody.renameVar_fresh (by omega)) hbk.2.1 hbk.2.2)
          · exact .impIntroJ (ih (2 * body.size + 1) (by simp) rfl hbody
              (hbk.1 hany).1 (hbk.1 hany).2)
      | @impElimJ _ e₁ e₂ ψ _ he₁ he₂ =>
          rw [Expr.psubst_apJ]
          exact .impElimJ
            (ih (2 * e₁.size + 1) (by simp; omega) rfl he₁
              (fun x hx ↦ hsub x (by simp [hx])) (fun x hx ↦ hkeep x (by simp [hx])))
            (ih (2 * e₂.size + 0) (by simp; omega) rfl he₂
              (fun x hx ↦ hsub x (by simp [hx])) (fun x hx ↦ hkeep x (by simp [hx])))
      | @exiIntroJ _ e₀ _ he₀ =>
          rw [Expr.psubst_boxJ]
          exact .exiIntroJ (ih (2 * e₀.size + 1) (by simp) rfl he₀
            (fun x hx ↦ hsub x (by simpa using hx)) (fun x hx ↦ hkeep x (by simpa using hx)))
      | @exiElimJ _ y e₁ body ψ _ he₁ hbody =>
          rw [Expr.psubst_letBoxJ_eq]; dsimp only
          have he₁' := ih (2 * e₁.size + 1) (by simp; omega) rfl he₁
            (fun x hx ↦ hsub x (by simp [hx])) (fun x hx ↦ hkeep x (by simp [hx]))
          have hbk := psubst_binder_sub_keep (y := y) (ψ₁ := ψ) (body := body)
            (fun x hx ↦ hsub x (by rw [Expr.freeVars_letBoxJ]; exact List.mem_append_right _ hx))
            (fun x hx ↦ hkeep x (by rw [Expr.freeVars_letBoxJ]; exact List.mem_append_right _ hx))
          split_ifs with hany
          · let z := max body.maxVar
              ((xs.filter (· != y)).foldr (fun x m ↦ max x (max (σ x).maxVar m)) y) + 1
            exact .exiElimJ he₁' (ih (2 * (body.renameVar y z).size + 1) (by simp; omega) rfl
              (hbody.renameVar_fresh (by omega)) hbk.2.1 hbk.2.2)
          · exact .exiElimJ he₁' (ih (2 * body.size + 1) (by simp; omega) rfl hbody
              (hbk.1 hany).1 (hbk.1 hany).2)

/-- Parallel typing preservation: substituting well-typed terms `Δ ⊢ σ x : γ` for all variables
`x : γ` in `Γ` transforms any derivation `Γ ⊢ e ⋆ φ` into `Δ ⊢ e.psubst Γ.domVars σ ⋆ φ`. -/
theorem HasType.psubst {P : Type u} {Γ Δ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} {σ : Nat → Expr} (ht : HasType Γ e m φ)
    (hσ : ∀ x γ, CompCtx.lookup Γ x = some γ → HasType Δ (σ x) .rel γ) :
    HasType Δ (e.psubst (CompCtx.domVars Γ) σ) m φ :=
  hasType_psubst_aux σ _ rfl ht
    (fun x hx _ ↦ by
      rcases lookup_isSome_of_mem_freeVars ht hx with ⟨γ, hl⟩; exact ⟨γ, hl, hσ x γ hl⟩)
    (fun x hx hnx ↦ by
      rcases lookup_isSome_of_mem_freeVars ht hx with ⟨γ, hl⟩
      exact (hnx (CompCtx.mem_domVars_of_lookup hl)).elim)

private theorem hasType_psubst_binder {P : Type u} {Γ Δ : CompCtx P} {σ : Nat → Expr} {y : Nat}
    {φ γ : PropForm P} {m : TypingMode} {body : Expr}
    (hbody : HasType ((y, φ) :: Γ) body m γ)
    (hσ : ∀ x ψ, CompCtx.lookup Γ x = some ψ → HasType Δ (σ x) .rel ψ) :
    let xs' := (CompCtx.domVars Γ).filter (· != y)
    if xs'.any (fun x ↦ decide (y ∈ (σ x).freeVars)) then
      let z := max body.maxVar (xs'.foldr (fun x k ↦ max x (max (σ x).maxVar k)) y) + 1
      HasType ((z, φ) :: Δ) ((body.renameVar y z).psubst xs' σ) m γ
    else
      HasType ((y, φ) :: Δ) (body.psubst xs' σ) m γ := by
  have hsub : ∀ x ∈ body.freeVars.filter (· != y), x ∈ CompCtx.domVars Γ →
      ∃ ψ, CompCtx.lookup Γ x = some ψ ∧ HasType Δ (σ x) .rel ψ := by
    intro x hx _
    simp only [List.mem_filter, bne_iff_ne] at hx
    rcases lookup_isSome_of_mem_freeVars hbody hx.1 with ⟨ψ, hl⟩
    simp only [CompCtx.lookup_cons_ne _ _ hx.2] at hl
    exact ⟨ψ, hl, hσ x ψ hl⟩
  have hkeep : ∀ x ∈ body.freeVars.filter (· != y), x ∉ CompCtx.domVars Γ →
      CompCtx.lookup Γ x = CompCtx.lookup Δ x := by
    intro x hx hnx
    simp only [List.mem_filter, bne_iff_ne] at hx
    rcases lookup_isSome_of_mem_freeVars hbody hx.1 with ⟨ψ, hl⟩
    simp only [CompCtx.lookup_cons_ne _ _ hx.2] at hl
    exact (hnx (CompCtx.mem_domVars_of_lookup hl)).elim
  have hbk := psubst_binder_sub_keep (ψ₁ := φ) hsub hkeep
  dsimp only
  split_ifs with hany
  · let xs' := (CompCtx.domVars Γ).filter (· != y)
    let z := max body.maxVar (xs'.foldr (fun x k ↦ max x (max (σ x).maxVar k)) y) + 1
    exact hasType_psubst_aux σ _ rfl (hbody.renameVar_fresh (by omega)) hbk.2.1 hbk.2.2
  · exact hasType_psubst_aux σ _ rfl hbody (hbk.1 hany).1 (hbk.1 hany).2

/-- Typed binder body preservation for `.lam`: if `(Expr.lam y body).psubst Γ.domVars σ = .lam z
body'`, then `body'` remains typed in `(z, φ) :: Δ`. -/
theorem HasType.psubst_lam_body {P : Type u} {Γ Δ : CompCtx P} {body body' : Expr} {y z : Nat}
    {φ γ : PropForm P} {σ : Nat → Expr}
    (hbody : HasType ((y, φ) :: Γ) body .rel γ)
    (hσ : ∀ x ψ, CompCtx.lookup Γ x = some ψ → HasType Δ (σ x) .rel ψ)
    (heq : (Expr.lam y body).psubst (CompCtx.domVars Γ) σ = .lam z body') :
    HasType ((z, φ) :: Δ) body' .rel γ := by
  have hb := hasType_psubst_binder hbody hσ
  rw [Expr.psubst_lam_eq] at heq; dsimp only at heq hb
  split_ifs at heq hb <;> cases heq <;> exact hb

/-- Typed binder body preservation for `.lamJ`: if `(Expr.lamJ y body).psubst Γ.domVars σ =
.lamJ z body'`, then `body'` remains typed in `(z, φ) :: Δ`. -/
theorem HasType.psubst_lamJ_body {P : Type u} {Γ Δ : CompCtx P} {body body' : Expr} {y z : Nat}
    {φ γ : PropForm P} {σ : Nat → Expr}
    (hbody : HasType ((y, φ) :: Γ) body .irr γ)
    (hσ : ∀ x ψ, CompCtx.lookup Γ x = some ψ → HasType Δ (σ x) .rel ψ)
    (heq : (Expr.lamJ y body).psubst (CompCtx.domVars Γ) σ = .lamJ z body') :
    HasType ((z, φ) :: Δ) body' .irr γ := by
  have hb := hasType_psubst_binder hbody hσ
  rw [Expr.psubst_lamJ_eq] at heq; dsimp only at heq hb
  split_ifs at heq hb <;> cases heq <;> exact hb

/-- Typed binder body preservation for `.letBox`: if `(Expr.letBox y t body).psubst Γ.domVars σ =
.letBox z t' body'`, then `body'` remains typed in `(z, φ) :: Δ`. -/
theorem HasType.psubst_letBox_body {P : Type u} {Γ Δ : CompCtx P} {t t' body body' : Expr}
    {y z : Nat} {φ γ : PropForm P} {σ : Nat → Expr}
    (hbody : HasType ((y, φ) :: Γ) body .irr γ)
    (hσ : ∀ x ψ, CompCtx.lookup Γ x = some ψ → HasType Δ (σ x) .rel ψ)
    (heq : (Expr.letBox y t body).psubst (CompCtx.domVars Γ) σ = .letBox z t' body') :
    HasType ((z, φ) :: Δ) body' .irr γ := by
  have hb := hasType_psubst_binder hbody hσ
  rw [Expr.psubst_letBox_eq] at heq; dsimp only at heq hb
  split_ifs at heq hb <;> cases heq <;> exact hb

/-- Typed binder body preservation for `.letBoxJ`: if
`(Expr.letBoxJ y e₁ body).psubst Γ.domVars σ = .letBoxJ z e₁' body'`, then `body'` remains typed
in `(z, φ) :: Δ`. -/
theorem HasType.psubst_letBoxJ_body {P : Type u} {Γ Δ : CompCtx P} {e₁ e₁' body body' : Expr}
    {y z : Nat} {φ γ : PropForm P} {σ : Nat → Expr}
    (hbody : HasType ((y, φ) :: Γ) body .irr γ)
    (hσ : ∀ x ψ, CompCtx.lookup Γ x = some ψ → HasType Δ (σ x) .rel ψ)
    (heq : (Expr.letBoxJ y e₁ body).psubst (CompCtx.domVars Γ) σ = .letBoxJ z e₁' body') :
    HasType ((z, φ) :: Δ) body' .irr γ := by
  have hb := hasType_psubst_binder hbody hσ
  rw [Expr.psubst_letBoxJ_eq] at heq; dsimp only at heq hb
  split_ifs at heq hb <;> cases heq <;> exact hb

end Papers.arxiv_2405_14481
