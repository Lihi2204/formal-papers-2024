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

public import Papers.arxiv_2405_14481.LocallyNameless

import Mathlib.Tactic.SplitIfs

/-!
# Alpha-Equivalence of Substitution and Operational Bisimulation

Formalization of $\alpha$-invariance for variable renaming, capture-avoiding single substitution
(`Expr.subst`), and hereditary substitution (`Expr.hereditarySubst`), associativity of hereditary
substitution modulo $\alpha$-equivalence, and operational bisimulation of `RedStep` along
`Expr.AlphaEquiv` for Ivo Pezlar, *A logic of judgmental existence and its relation to proof
irrelevance* (`arXiv:2405.14481v1`), verified under standard Lean axioms.

## Main declarations

- `Expr.toLN_renameVar`, `Expr.toLN_subst`, `Expr.toLN_subst_congr`, `Expr.AlphaEquiv.subst`:
  commutation of renaming and single substitution with `Expr.toLN` and congruence modulo
  `Expr.AlphaEquiv`.
- `Expr.toLN_hereditarySubst_congr`, `Expr.AlphaEquiv.hereditarySubst`,
  `alphaEquiv_hereditarySubst_assoc`: congruence and associativity of `Expr.hereditarySubst`
  modulo $\alpha$-equivalence.
- `Expr.AlphaEquiv.redStep_bisim`, `Expr.AlphaEquiv.redStar_bisim`: single-step and multi-step
  operational bisimulation of `RedStep` along `Expr.AlphaEquiv`.

## Source correspondence

- `main.tex`, Section 3.2.1 and Section 3.2.3 (lines 1126–1375):
  `Expr.toLN_subst`, `Expr.AlphaEquiv.hereditarySubst`, `alphaEquiv_hereditarySubst_assoc`,
  `Expr.AlphaEquiv.redStep_bisim`, `Expr.AlphaEquiv.redStar_bisim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14481

namespace Expr

/-! ### Uniform Binder Helpers, Renaming, and Single Substitution Modulo $\alpha$ -/

private def mkLam (irr : Bool) (y : Nat) (b : Expr) : Expr :=
  if irr then .lamJ y b else .lam y b

private def mkLet (irr : Bool) (y : Nat) (t b : Expr) : Expr :=
  if irr then .letBoxJ y t b else .letBox y t b

@[simp] private theorem mkLam_false (y : Nat) (b : Expr) : mkLam false y b = .lam y b := rfl
@[simp] private theorem mkLam_true (y : Nat) (b : Expr) : mkLam true y b = .lamJ y b := rfl
@[simp] private theorem mkLet_false (y : Nat) (t b : Expr) :
    mkLet false y t b = .letBox y t b := rfl
@[simp] private theorem mkLet_true (y : Nat) (t b : Expr) :
    mkLet true y t b = .letBoxJ y t b := rfl

@[simp] private theorem size_mkLet (irr : Bool) (y : Nat) (t b : Expr) :
    (mkLet irr y t b).size = t.size + b.size + 1 := by cases irr <;> simp
@[simp] private theorem toLN_mkLam (irr : Bool) (y : Nat) (b : Expr) :
    (mkLam irr y b).toLN = .lam irr (b.toLN.closeFVar 0 y) := by cases irr <;> simp
@[simp] private theorem toLN_mkLet (irr : Bool) (y : Nat) (t b : Expr) :
    (mkLet irr y t b).toLN = .letBox irr t.toLN (b.toLN.closeFVar 0 y) := by cases irr <;> simp
@[simp] private theorem maxVar_mkLet (irr : Bool) (y : Nat) (t b : Expr) :
    (mkLet irr y t b).maxVar = max y (max t.maxVar b.maxVar) := by cases irr <;> simp
@[simp] private theorem isSubstitutable_mkLet (irr : Bool) (y : Nat) (t b : Expr) :
    (mkLet irr y t b).IsSubstitutable ↔ b.IsSubstitutable := by cases irr <;> simp
@[simp] private theorem not_isTerm_mkLet (irr : Bool) (y : Nat) (t b : Expr) :
    ¬ (mkLet irr y t b).IsTerm := by cases irr <;> simp

private theorem renameVar_mkLet_ne (irr : Bool) {y u w : Nat} (h : y ≠ u) (t b : Expr) :
    (mkLet irr y t b).renameVar u w = mkLet irr y (t.renameVar u w) (b.renameVar u w) := by
  cases irr <;> simp [h]

private theorem hereditarySubst_mkLet_eq (irr : Bool) (y x : Nat) (t b body : Expr) :
    (mkLet irr y t b).hereditarySubst x body =
      if y ≠ x ∧ y ∉ body.freeVars then mkLet irr y t (b.hereditarySubst x body)
      else let z := max b.maxVar (max body.maxVar x) + 1
        mkLet irr z t ((b.renameVar y z).hereditarySubst x body) := by
  cases irr <;> simp [hereditarySubst_letBox_eq, hereditarySubst_letBoxJ_eq]

private theorem hereditarySubst_mkLet_of_not_mem (irr : Bool) (y : Nat) {x : Nat}
    (t b body : Expr) (hyx : y ≠ x) (hyb : y ∉ body.freeVars) :
    (mkLet irr y t b).hereditarySubst x body = mkLet irr y t (b.hereditarySubst x body) := by
  cases irr <;> simp [hyx, hyb]

private def maxBinder : Expr → Nat
  | .var _ => 0
  | .box e | .boxJ e => maxBinder e
  | .ap a b | .apJ a b => max (maxBinder a) (maxBinder b)
  | .lam y b | .lamJ y b => max y (maxBinder b)
  | .letBox y a b | .letBoxJ y a b => max y (max (maxBinder a) (maxBinder b))

@[simp] private theorem maxBinder_mkLet (irr : Bool) (y : Nat) (t b : Expr) :
    maxBinder (mkLet irr y t b) = max y (max (maxBinder t) (maxBinder b)) := by
  cases irr <;> simp [maxBinder]

private theorem maxBinder_le_maxVar (e : Expr) : maxBinder e ≤ e.maxVar := by
  induction e <;> simp [maxBinder] <;> omega

private theorem maxBinder_renameVar (old new : Nat) (e : Expr) :
    maxBinder (e.renameVar old new) = maxBinder e := by
  induction e with
  | var x => by_cases h : x = old <;> simp [maxBinder, h]
  | box _ ih | boxJ _ ih => simpa [maxBinder] using ih
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ => simp [maxBinder, ih₁, ih₂]
  | lam y _ ih | lamJ y _ ih => by_cases h : y = old <;> simp [maxBinder, h, ih]
  | letBox y _ _ ih₁ ih₂ | letBoxJ y _ _ ih₁ ih₂ =>
      by_cases h : y = old <;> simp [maxBinder, h, ih₁, ih₂]

private theorem toLN_renameVar_lam_case (irr : Bool) {y old new : Nat} {body : Expr}
    (hmax : max y (maxBinder body) < new)
    (ih : (body.renameVar old new).toLN = body.toLN.substFVar (.fvar new) old) :
    ((mkLam irr y body).renameVar old new).toLN =
      (mkLam irr y body).toLN.substFVar (.fvar new) old := by
  by_cases hy : y = old
  · subst hy
    have hsha : (mkLam irr y body).renameVar y new = mkLam irr y body := by cases irr <;> simp
    rw [hsha]
    exact (LNExpr.substFVar_of_not_mem fun hm ↦ by
      simp [LNExpr.mem_fvars_closeFVar] at hm).symm
  · have hne : (mkLam irr y body).renameVar old new = mkLam irr y (body.renameVar old new) := by
      cases irr <;> simp [hy]
    rw [hne, toLN_mkLam, toLN_mkLam, ih, LNExpr.substFVar_lam]
    rw [LNExpr.substFVar_closeFVar hy (by simp; omega)]

private theorem toLN_renameVar_let_case (irr : Bool) {y old new : Nat} {t body : Expr}
    (hmax : max y (max (maxBinder t) (maxBinder body)) < new)
    (iht : (t.renameVar old new).toLN = t.toLN.substFVar (.fvar new) old)
    (ihb : (body.renameVar old new).toLN = body.toLN.substFVar (.fvar new) old) :
    ((mkLet irr y t body).renameVar old new).toLN =
      (mkLet irr y t body).toLN.substFVar (.fvar new) old := by
  by_cases hy : y = old
  · subst hy
    have hsha : (mkLet irr y t body).renameVar y new = mkLet irr y (t.renameVar y new) body := by
      cases irr <;> simp
    rw [hsha, toLN_mkLet, toLN_mkLet, iht, LNExpr.substFVar_letBox]; congr 1
    exact (LNExpr.substFVar_of_not_mem fun hm ↦ by
      simp [LNExpr.mem_fvars_closeFVar] at hm).symm
  · rw [renameVar_mkLet_ne irr hy, toLN_mkLet, toLN_mkLet, iht, ihb, LNExpr.substFVar_letBox]
    rw [LNExpr.substFVar_closeFVar hy (by simp; omega)]

private theorem toLN_renameVar_of_maxBinder_lt {e : Expr} {old new : Nat}
    (h : maxBinder e < new) :
    (e.renameVar old new).toLN = e.toLN.substFVar (.fvar new) old := by
  induction e with
  | var x => by_cases hx : x = old <;> simp [hx]
  | box _ ih | boxJ _ ih => simp [ih h]
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ =>
      simp only [maxBinder, Nat.max_lt] at h; simp [ih₁ h.1, ih₂ h.2]
  | lam y _ ih => exact toLN_renameVar_lam_case false h (ih (by simp [maxBinder] at h; omega))
  | lamJ y _ ih => exact toLN_renameVar_lam_case true h (ih (by simp [maxBinder] at h; omega))
  | letBox y _ _ iht ihb =>
      simp only [maxBinder] at h
      exact toLN_renameVar_let_case false h (iht (by omega)) (ihb (by omega))
  | letBoxJ y _ _ iht ihb =>
      simp only [maxBinder] at h
      exact toLN_renameVar_let_case true h (iht (by omega)) (ihb (by omega))

/-- Fresh variable renaming `e.renameVar old new` commutes with `Expr.toLN` as free-variable
substitution by `.fvar new`. -/
theorem toLN_renameVar {e : Expr} {old new : Nat} (h : e.maxVar < new) :
    (e.renameVar old new).toLN = e.toLN.substFVar (.fvar new) old :=
  toLN_renameVar_of_maxBinder_lt (Nat.lt_of_le_of_lt (maxBinder_le_maxVar e) h)

private theorem closeFVar_renameVar_fresh {b : Expr} {y z : Nat} (hz : b.maxVar < z) :
    (b.renameVar y z).toLN.closeFVar 0 z = b.toLN.closeFVar 0 y := by
  rw [toLN_renameVar hz]
  exact LNExpr.closeFVar_substFVar_self
    (mt mem_fvars_toLN.mp (not_mem_freeVars_of_maxVar_lt hz)) 0

private theorem closeFVar_subst_binder (y x : Nat) (body u : Expr)
    (ih_ren :
      ((body.renameVar y (max body.maxVar (max u.maxVar x) + 1)).subst u x).toLN =
        (body.renameVar y (max body.maxVar (max u.maxVar x) + 1)).toLN.substFVar u.toLN x)
    (ih_body : (body.subst u x).toLN = body.toLN.substFVar u.toLN x) :
    (if y = x ∨ x ∉ body.freeVars then body.toLN.closeFVar 0 y
     else if y ∈ u.freeVars then
       let z := max body.maxVar (max u.maxVar x) + 1
       ((body.renameVar y z).subst u x).toLN.closeFVar 0 z
     else (body.subst u x).toLN.closeFVar 0 y) =
      (body.toLN.closeFVar 0 y).substFVar u.toLN x := by
  split_ifs with h₁ h₂
  · symm
    refine LNExpr.substFVar_of_not_mem fun hm ↦ ?_
    simp only [LNExpr.mem_fvars_closeFVar, mem_fvars_toLN] at hm
    exact h₁.elim (fun hyx ↦ hm.2 hyx.symm) (fun hnxb ↦ hnxb hm.1)
  · dsimp only
    let z := max body.maxVar (max u.maxVar x) + 1
    rw [ih_ren, LNExpr.substFVar_closeFVar (by omega)
      (mt mem_fvars_toLN.mp (not_mem_freeVars_of_maxVar_lt (by omega))),
      closeFVar_renameVar_fresh (by omega : body.maxVar < z)]
  · rw [ih_body, LNExpr.substFVar_closeFVar (fun hyx ↦ h₁ (Or.inl hyx)) (mt mem_fvars_toLN.mp h₂)]

private theorem toLN_subst_aux (u : Expr) (x : Nat) :
    ∀ n (e : Expr), e.size = n → (e.subst u x).toLN = e.toLN.substFVar u.toLN x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro e hn; subst hn
      match e with
      | .var y => by_cases hy : y = x <;> simp [hy]
      | .box e₀ | .boxJ e₀ => simp [ih e₀.size (by simp) e₀ rfl]
      | .ap e₁ e₂ | .apJ e₁ e₂ =>
          simp [ih e₁.size (by simp; omega) e₁ rfl, ih e₂.size (by simp; omega) e₂ rfl]
      | .lam y body =>
          rw [subst_lam_eq]
          have hb := closeFVar_subst_binder y x body u
            (ih _ (by simp) _ rfl) (ih body.size (by simp) body rfl)
          split_ifs at hb ⊢ <;>
            · simp only [toLN_lam, LNExpr.substFVar_lam]
              exact congrArg (LNExpr.lam false) hb
      | .lamJ y body =>
          rw [subst_lamJ_eq]
          have hb := closeFVar_subst_binder y x body u
            (ih _ (by simp) _ rfl) (ih body.size (by simp) body rfl)
          split_ifs at hb ⊢ <;>
            · simp only [toLN_lamJ, LNExpr.substFVar_lam]
              exact congrArg (LNExpr.lam true) hb
      | .letBox y t body =>
          rw [subst_letBox_eq]
          have iht := ih t.size (by simp; omega) t rfl
          have hb := closeFVar_subst_binder y x body u
            (ih _ (by simp; omega) _ rfl) (ih body.size (by simp; omega) body rfl)
          split_ifs at hb ⊢ <;>
            · simp only [toLN_letBox, LNExpr.substFVar_letBox]
              exact congrArg₂ (LNExpr.letBox false) iht hb
      | .letBoxJ y t body =>
          rw [subst_letBoxJ_eq]
          have iht := ih t.size (by simp; omega) t rfl
          have hb := closeFVar_subst_binder y x body u
            (ih _ (by simp; omega) _ rfl) (ih body.size (by simp; omega) body rfl)
          split_ifs at hb ⊢ <;>
            · simp only [toLN_letBoxJ, LNExpr.substFVar_letBox]
              exact congrArg₂ (LNExpr.letBox true) iht hb

/-- Single substitution commutes with locally-nameless erasure `Expr.toLN`. -/
theorem toLN_subst (e u : Expr) (x : Nat) :
    (e.subst u x).toLN = e.toLN.substFVar u.toLN x :=
  toLN_subst_aux u x e.size e rfl

/-- Congruence of `Expr.subst` with respect to locally-nameless $\alpha$-equivalence. -/
theorem toLN_subst_congr {body₁ body₂ u₁ u₂ : Expr} {x₁ x₂ : Nat}
    (hb : body₁.toLN.closeFVar 0 x₁ = body₂.toLN.closeFVar 0 x₂)
    (hu : u₁.toLN = u₂.toLN) :
    (body₁.subst u₁ x₁).toLN = (body₂.subst u₂ x₂).toLN := by
  rw [toLN_subst, toLN_subst, ← LNExpr.openBVar_closeFVar (lcAt_toLN body₁),
    ← LNExpr.openBVar_closeFVar (lcAt_toLN body₂), hb, hu]

/-- Single substitution preserves `Expr.AlphaEquiv`. -/
theorem AlphaEquiv.subst {e₁ e₂ u₁ u₂ : Expr} {x : Nat} (he : e₁.AlphaEquiv e₂)
    (hu : u₁.AlphaEquiv u₂) : (e₁.subst u₁ x).AlphaEquiv (e₂.subst u₂ x) := by
  rw [alphaEquiv_iff] at he hu ⊢; exact toLN_subst_congr (by rw [he]) hu

/-! ### Hereditary Substitution Modulo $\alpha$-Equivalence and Associativity -/

private theorem mkLet_hereditarySubst_unpack (irr : Bool) (y x : Nat) (t b body : Expr) :
    ∃ (u : Nat) (c : Expr),
      (mkLet irr y t b).hereditarySubst x body = mkLet irr u t (c.hereditarySubst x body) ∧
        c.size = b.size ∧ (b.IsSubstitutable → c.IsSubstitutable) ∧ u ≠ x ∧
        u ∉ body.freeVars ∧ c.toLN.closeFVar 0 u = b.toLN.closeFVar 0 y := by
  rw [hereditarySubst_mkLet_eq]
  by_cases hcond : y ≠ x ∧ y ∉ body.freeVars
  · exact ⟨y, b, by simp [hcond], rfl, id, hcond.1, hcond.2, rfl⟩
  · let z := max b.maxVar (max body.maxVar x) + 1
    exact ⟨z, b.renameVar y z, by simp [hcond, z], size_renameVar y z b,
      (isSubstitutable_renameVar y z b).mpr, by omega,
      not_mem_freeVars_of_maxVar_lt (by omega), closeFVar_renameVar_fresh (by omega : b.maxVar < z)⟩

private theorem mem_freeVars_hereditarySubst_aux (x : Nat) (body : Expr) :
    ∀ n (c : Expr), c.size = n → c.IsSubstitutable →
      ∀ {v : Nat}, v ∈ (c.hereditarySubst x body).toLN.fvars →
        v ∈ c.freeVars ∨ (v ∈ body.freeVars ∧ v ≠ x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro c hn hs v hv; subst hn
      by_cases ht : c.IsTerm
      · rw [hereditarySubst_of_isTerm ht, toLN_subst] at hv
        exact (LNExpr.mem_fvars_substFVar hv).symm.imp mem_fvars_toLN.mp fun h ↦
          ⟨mem_fvars_toLN.mp h.1, h.2⟩
      · have hmk : ∀ (irr : Bool) (y : Nat) (t b : Expr),
            (mkLet irr y t b).size = c.size → b.IsSubstitutable →
            v ∈ ((mkLet irr y t b).hereditarySubst x body).toLN.fvars →
            v ∈ (mkLet irr y t b).freeVars ∨ (v ∈ body.freeVars ∧ v ≠ x) := by
          intro irr y t b hcsz hbs hvm
          rcases mkLet_hereditarySubst_unpack irr y x t b body with
            ⟨u, c₀, hEq, hsz, hsub, _, _, hclose⟩
          rw [hEq, toLN_mkLet] at hvm
          simp only [LNExpr.fvars_letBox, List.mem_append, LNExpr.mem_fvars_closeFVar] at hvm
          rcases hvm with h₁ | ⟨h₂, hvu⟩
          · rw [mem_fvars_toLN] at h₁
            exact Or.inl (by cases irr <;> simp [h₁])
          · rcases ih c₀.size (by rw [← hcsz, hsz]; simp; omega) c₀ rfl (hsub hbs) h₂ with
                hc₀ | hbody
            · have hm : v ∈ (c₀.toLN.closeFVar 0 u).fvars :=
                LNExpr.mem_fvars_closeFVar.mpr ⟨mem_fvars_toLN.mpr hc₀, hvu⟩
              rw [hclose, LNExpr.mem_fvars_closeFVar, mem_fvars_toLN] at hm
              exact Or.inl (by cases irr <;> simp [hm.1, hm.2])
            · exact Or.inr hbody
        cases c with
        | var _ | box _ => simp at ht
        | lam _ _ | ap _ _ => exact (ht (by simpa using hs)).elim
        | lamJ _ _ | apJ _ _ => simp at hs
        | boxJ a =>
            rw [hereditarySubst_boxJ, toLN_subst] at hv
            exact (LNExpr.mem_fvars_substFVar hv).symm.imp (by simp [mem_fvars_toLN])
              fun h ↦ ⟨mem_fvars_toLN.mp h.1, h.2⟩
        | letBox y t b => exact hmk false y t b rfl (by simpa using hs) hv
        | letBoxJ y t b => exact hmk true y t b rfl (by simpa using hs) hv

private theorem not_mem_fvars_hereditarySubst {c body : Expr} {x w : Nat}
    (hs : c.IsSubstitutable) (hc : c.maxVar < w) (hb : body.maxVar < w) :
    w ∉ (c.hereditarySubst x body).toLN.fvars := fun hm ↦ by
  rcases mem_freeVars_hereditarySubst_aux x body c.size c rfl hs hm with h₁ | ⟨h₂, _⟩
  · exact not_mem_freeVars_of_maxVar_lt hc h₁
  · exact not_mem_freeVars_of_maxVar_lt hb h₂

private theorem toLN_hereditarySubst_congr_and_ren :
    ∀ n : Nat,
      (∀ {e₁' e₂' body₁ body₂ : Expr} {x₁ x₂ : Nat},
        e₁'.size = n → e₁'.IsSubstitutable → e₁'.toLN = e₂'.toLN →
        body₁.toLN.closeFVar 0 x₁ = body₂.toLN.closeFVar 0 x₂ →
        (e₁'.hereditarySubst x₁ body₁).toLN = (e₂'.hereditarySubst x₂ body₂).toLN) ∧
      (∀ {c body : Expr} {x u w : Nat},
        c.size = n → c.IsSubstitutable → u ≠ x → u ∉ body.freeVars →
        max (maxBinder c) (max body.maxVar (max u x)) < w →
        ((c.renameVar u w).hereditarySubst x body).toLN =
          (c.hereditarySubst x body).toLN.substFVar (.fvar w) u) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have hcongr : ∀ {e₁' e₂' body₁ body₂ : Expr} {x₁ x₂ : Nat},
          e₁'.size = n → e₁'.IsSubstitutable → e₁'.toLN = e₂'.toLN →
          body₁.toLN.closeFVar 0 x₁ = body₂.toLN.closeFVar 0 x₂ →
          (e₁'.hereditarySubst x₁ body₁).toLN = (e₂'.hereditarySubst x₂ body₂).toLN := by
        intro e₁' e₂' body₁ body₂ x₁ x₂ hn hs₁ he' hb
        have hmk : ∀ (irr : Bool) (y₁ y₂ : Nat) (t₁ t₂ b₁ b₂ : Expr),
            (mkLet irr y₁ t₁ b₁).size = n → b₁.IsSubstitutable → b₂.IsSubstitutable →
            t₁.toLN = t₂.toLN → b₁.toLN.closeFVar 0 y₁ = b₂.toLN.closeFVar 0 y₂ →
            ((mkLet irr y₁ t₁ b₁).hereditarySubst x₁ body₁).toLN =
              ((mkLet irr y₂ t₂ b₂).hereditarySubst x₂ body₂).toLN := by
          intro irr y₁ y₂ t₁ t₂ b₁ b₂ hn_mk hb₁ hb₂ ht_eq hb_eq
          rcases mkLet_hereditarySubst_unpack irr y₁ x₁ t₁ b₁ body₁ with
            ⟨u₁, c₁, hEq₁, hsz₁, hsub₁, hu₁x, hu₁b, hcl₁⟩
          rcases mkLet_hereditarySubst_unpack irr y₂ x₂ t₂ b₂ body₂ with
            ⟨u₂, c₂, hEq₂, hsz₂, hsub₂, hu₂x, hu₂b, hcl₂⟩
          rw [hEq₁, hEq₂, toLN_mkLet, toLN_mkLet, ht_eq]; congr 1
          let w := max c₁.maxVar (max c₂.maxVar
            (max body₁.maxVar (max body₂.maxVar (max u₁ (max u₂ (max x₁ x₂)))))) + 1
          have hren_eq : (c₁.renameVar u₁ w).toLN = (c₂.renameVar u₂ w).toLN := by
            rw [toLN_renameVar (by omega), toLN_renameVar (by omega),
              ← LNExpr.openBVar_closeFVar (lcAt_toLN c₁),
              ← LNExpr.openBVar_closeFVar (lcAt_toLN c₂), hcl₁, hcl₂, hb_eq]
          have hlt₁ : c₁.size < n := by rw [← hn_mk, hsz₁]; simp; omega
          have hlt₂ : c₂.size < n := by
            have hsz_mk : (mkLet irr y₁ t₁ b₁).size = (mkLet irr y₂ t₂ b₂).size := by
              rw [← size_toLN, ← size_toLN, toLN_mkLet, toLN_mkLet, ht_eq, hb_eq]
            rw [← hn_mk, hsz_mk, hsz₂]; simp; omega
          have hbnd₁ := maxBinder_le_maxVar c₁
          have hbnd₂ := maxBinder_le_maxVar c₂
          have hmid := (ih (c₁.renameVar u₁ w).size (by simpa using hlt₁)).1 rfl
            ((isSubstitutable_renameVar u₁ w c₁).mpr (hsub₁ hb₁)) hren_eq hb
          rw [(ih c₁.size hlt₁).2 rfl (hsub₁ hb₁) hu₁x hu₁b (by omega),
            (ih c₂.size hlt₂).2 rfl (hsub₂ hb₂) hu₂x hu₂b (by omega)] at hmid
          rw [← LNExpr.closeFVar_substFVar_self
              (not_mem_fvars_hereditarySubst (hsub₁ hb₁) (by omega) (by omega)) 0 (z := w),
            hmid, LNExpr.closeFVar_substFVar_self
              (not_mem_fvars_hereditarySubst (hsub₂ hb₂) (by omega) (by omega)) 0]
        by_cases ht₁ : e₁'.IsTerm
        · rw [hereditarySubst_of_isTerm ht₁,
            hereditarySubst_of_isTerm ((AlphaEquiv.isTerm_iff (alphaEquiv_iff.mpr he')).mp ht₁)]
          exact toLN_subst_congr hb he'
        · cases e₁' with
          | var _ | box _ => simp at ht₁
          | lam _ _ | ap _ _ => exact (ht₁ (by simpa using hs₁)).elim
          | lamJ _ _ | apJ _ _ => simp at hs₁
          | boxJ a₁ =>
              cases e₂' with
              | boxJ a₂ =>
                  simp only [toLN_boxJ, LNExpr.box.injEq, true_and] at he'
                  rw [hereditarySubst_boxJ, hereditarySubst_boxJ]
                  exact toLN_subst_congr hb (by simp [he'])
              | _ => simp at he'
          | letBox y₁ t₁ b₁ =>
              cases e₂' with
              | letBox y₂ t₂ b₂ =>
                  have hs₂ : b₂.IsSubstitutable := by
                    have := (AlphaEquiv.isSubstitutable_iff (alphaEquiv_iff.mpr he')).mp hs₁
                    simpa using this
                  simp only [toLN_letBox, LNExpr.letBox.injEq, true_and] at he'
                  exact hmk false y₁ y₂ t₁ t₂ b₁ b₂ hn (by simpa using hs₁) hs₂ he'.1 he'.2
              | _ => simp at he'
          | letBoxJ y₁ t₁ b₁ =>
              cases e₂' with
              | letBoxJ y₂ t₂ b₂ =>
                  have hs₂ : b₂.IsSubstitutable := by
                    have := (AlphaEquiv.isSubstitutable_iff (alphaEquiv_iff.mpr he')).mp hs₁
                    simpa using this
                  simp only [toLN_letBoxJ, LNExpr.letBox.injEq, true_and] at he'
                  exact hmk true y₁ y₂ t₁ t₂ b₁ b₂ hn (by simpa using hs₁) hs₂ he'.1 he'.2
              | _ => simp at he'
      refine ⟨hcongr, ?_⟩
      intro c body x u w hn hs hux hub hw
      by_cases ht : c.IsTerm
      · rw [hereditarySubst_of_isTerm ((isTerm_renameVar u w c).mpr ht),
          hereditarySubst_of_isTerm ht, toLN_subst, toLN_subst,
          toLN_renameVar_of_maxBinder_lt (by omega : maxBinder c < w),
          LNExpr.substFVar_comm (mt mem_fvars_toLN.mp hub)]
      · have hmk_ren : ∀ (irr : Bool) (y : Nat) (t b : Expr),
            (mkLet irr y t b).size = n → b.IsSubstitutable →
            max (maxBinder (mkLet irr y t b)) (max body.maxVar (max u x)) < w →
            (((mkLet irr y t b).renameVar u w).hereditarySubst x body).toLN =
              ((mkLet irr y t b).hereditarySubst x body).toLN.substFVar (.fvar w) u := by
          intro irr y t b hn_mk hb_sub hw_mk
          simp only [maxBinder_mkLet] at hw_mk
          let z := max b.maxVar (max body.maxVar (max w (max u (max x y)))) + 1
          have hc_eq : (mkLet irr y t b).toLN = (mkLet irr z t (b.renameVar y z)).toLN := by
            simp [closeFVar_renameVar_fresh (by omega : b.maxVar < z)]
          have hren_eq : ((mkLet irr y t b).renameVar u w).toLN =
              (mkLet irr z (t.renameVar u w) ((b.renameVar y z).renameVar u w)).toLN := by
            rw [toLN_renameVar_of_maxBinder_lt (by simp; omega), hc_eq]
            simp only [toLN_mkLet, LNExpr.substFVar_letBox,
              toLN_renameVar_of_maxBinder_lt (by omega : maxBinder t < w),
              toLN_renameVar_of_maxBinder_lt
                (by rw [maxBinder_renameVar]; omega : maxBinder (b.renameVar y z) < w)]
            rw [LNExpr.substFVar_closeFVar (by omega) (by simp; omega)]
          have hlhs := hcongr (e₁' := (mkLet irr y t b).renameVar u w)
            (e₂' := mkLet irr z (t.renameVar u w) ((b.renameVar y z).renameVar u w))
            (body₁ := body) (body₂ := body) (x₁ := x) (x₂ := x)
            (by simpa [size_renameVar] using hn_mk)
            ((isSubstitutable_renameVar u w (mkLet irr y t b)).mpr (by simpa using hb_sub))
            hren_eq rfl
          have hrhs := hcongr (e₁' := mkLet irr y t b)
            (e₂' := mkLet irr z t (b.renameVar y z))
            (body₁ := body) (body₂ := body) (x₁ := x) (x₂ := x)
            hn_mk (by simpa using hb_sub) hc_eq rfl
          rw [hereditarySubst_mkLet_of_not_mem irr z _ _ _ (by omega)
            (not_mem_freeVars_of_maxVar_lt (by omega))] at hlhs hrhs
          have hlt : (b.renameVar y z).size < n := by rw [← hn_mk]; simp; omega
          have hsub_ih := (ih (b.renameVar y z).size hlt).2 (c := b.renameVar y z) (body := body)
            (x := x) (u := u) (w := w) rfl ((isSubstitutable_renameVar y z b).mpr hb_sub) hux hub
            (by rw [maxBinder_renameVar]; omega)
          rw [hlhs, hrhs]; simp only [toLN_mkLet, LNExpr.substFVar_letBox,
            toLN_renameVar_of_maxBinder_lt (by omega : maxBinder t < w), hsub_ih]
          rw [LNExpr.substFVar_closeFVar (by omega) (by simp; omega)]
        cases c with
        | var _ | box _ => simp at ht
        | lam _ _ | ap _ _ => exact (ht (by simpa using hs)).elim
        | lamJ _ _ | apJ _ _ => simp at hs
        | boxJ a =>
            simp only [maxBinder] at hw
            rw [renameVar_boxJ, hereditarySubst_boxJ, hereditarySubst_boxJ,
              toLN_subst, toLN_subst, LNExpr.substFVar_comm (mt mem_fvars_toLN.mp hub)]
            simp [LNExpr.substFVar_box, toLN_renameVar_of_maxBinder_lt (by omega : maxBinder a < w)]
        | letBox y t b => exact hmk_ren false y t b hn (by simpa using hs) hw
        | letBoxJ y t b => exact hmk_ren true y t b hn (by simpa using hs) hw

/-- Congruence of `Expr.hereditarySubst` modulo locally-nameless $\alpha$-equivalence. -/
theorem toLN_hereditarySubst_congr {e₁' e₂' body₁ body₂ : Expr} {x₁ x₂ : Nat}
    (hs₁ : e₁'.IsSubstitutable) (he' : e₁'.toLN = e₂'.toLN)
    (hb : body₁.toLN.closeFVar 0 x₁ = body₂.toLN.closeFVar 0 x₂) :
    (e₁'.hereditarySubst x₁ body₁).toLN = (e₂'.hereditarySubst x₂ body₂).toLN :=
  (toLN_hereditarySubst_congr_and_ren e₁'.size).1 rfl hs₁ he' hb

/-- `Expr.hereditarySubst` preserves `Expr.AlphaEquiv` when the substituted expression is
substitutable. -/
theorem AlphaEquiv.hereditarySubst {e₁' e₂' body₁ body₂ : Expr} {x : Nat}
    (hs₁ : e₁'.IsSubstitutable) (he' : e₁'.AlphaEquiv e₂') (hb : body₁.AlphaEquiv body₂) :
    (e₁'.hereditarySubst x body₁).AlphaEquiv (e₂'.hereditarySubst x body₂) := by
  rw [alphaEquiv_iff] at he' hb ⊢; exact toLN_hereditarySubst_congr hs₁ he' (by rw [hb])

private theorem toLN_hereditarySubst_subst_aux {t body : Expr} {u z : Nat} (ht : t.IsTerm)
    (hub : u ∉ body.freeVars) :
    ∀ n (c : Expr), c.size = n → c.IsSubstitutable →
      ((c.subst t u).hereditarySubst z body).toLN =
        (c.hereditarySubst z body).toLN.substFVar t.toLN u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro c hn hsc; subst hn
      by_cases hc : c.IsTerm
      · rw [hereditarySubst_of_isTerm (ht.subst hc), hereditarySubst_of_isTerm hc,
          toLN_subst, toLN_subst, toLN_subst,
          LNExpr.substFVar_comm (mt mem_fvars_toLN.mp hub)]
      · have hmk : ∀ (irr : Bool) (y : Nat) (s b : Expr),
            (mkLet irr y s b).size = c.size → b.IsSubstitutable →
            (((mkLet irr y s b).subst t u).hereditarySubst z body).toLN =
              ((mkLet irr y s b).hereditarySubst z body).toLN.substFVar t.toLN u := by
          intro irr y s b hsz hbs
          let w := max b.maxVar (max t.maxVar (max body.maxVar (max u (max z y)))) + 1
          let b' := b.renameVar y w
          have hsb' : b'.IsSubstitutable := (isSubstitutable_renameVar y w b).mpr hbs
          have hc_eq : (mkLet irr y s b).toLN = (mkLet irr w s b').toLN := by
            simp [b', closeFVar_renameVar_fresh (by omega : b.maxVar < w)]
          have hsub_eq : ((mkLet irr y s b).subst t u).toLN =
              (mkLet irr w (s.subst t u) (b'.subst t u)).toLN := by
            rw [toLN_subst, hc_eq]; simp only [toLN_mkLet, LNExpr.substFVar_letBox, toLN_subst]
            rw [LNExpr.substFVar_closeFVar (by omega)
              (mt mem_fvars_toLN.mp (not_mem_freeVars_of_maxVar_lt (by omega)))]
          rw [toLN_hereditarySubst_congr (IsSubstitutable.subst ht (by simpa using hbs))
              hsub_eq rfl,
            toLN_hereditarySubst_congr (by simpa using hbs) hc_eq rfl,
            hereditarySubst_mkLet_of_not_mem irr w _ _ _ (by omega)
              (not_mem_freeVars_of_maxVar_lt (by omega)),
            hereditarySubst_mkLet_of_not_mem irr w _ _ _ (by omega)
              (not_mem_freeVars_of_maxVar_lt (by omega))]
          simp only [toLN_mkLet, LNExpr.substFVar_letBox, toLN_subst,
            ih b'.size (by rw [← hsz]; simp [b']; omega) b' rfl hsb']
          rw [LNExpr.substFVar_closeFVar (by omega)
            (mt mem_fvars_toLN.mp (not_mem_freeVars_of_maxVar_lt (by omega)))]
        cases c with
        | var _ | box _ => simp at hc
        | lam _ _ | ap _ _ => exact (hc (by simpa using hsc)).elim
        | lamJ _ _ | apJ _ _ => simp at hsc
        | boxJ d =>
            rw [subst_boxJ, hereditarySubst_boxJ, hereditarySubst_boxJ,
              toLN_subst, toLN_subst, LNExpr.substFVar_comm (mt mem_fvars_toLN.mp hub)]
            simp [LNExpr.substFVar_box, toLN_subst]
        | letBox y s b => exact hmk false y s b rfl (by simpa using hsc)
        | letBoxJ y s b => exact hmk true y s b rfl (by simpa using hsc)

private theorem toLN_hereditarySubst_assoc_aux {c body : Expr} {u z : Nat}
    (hsc : c.IsSubstitutable) (hub : u ∉ body.freeVars) :
    ∀ n (a : Expr), a.size = n → a.IsSubstitutable →
      ((a.hereditarySubst u c).hereditarySubst z body).toLN =
        (a.hereditarySubst u (c.hereditarySubst z body)).toLN := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro a hn hsa; subst hn
      by_cases ha : a.IsTerm
      · rw [hereditarySubst_of_isTerm ha, hereditarySubst_of_isTerm ha, toLN_subst]
        exact toLN_hereditarySubst_subst_aux ha hub c.size c rfl hsc
      · have hmk : ∀ (irr : Bool) (y : Nat) (s d : Expr),
            (mkLet irr y s d).size = a.size → d.IsSubstitutable →
            (((mkLet irr y s d).hereditarySubst u c).hereditarySubst z body).toLN =
              ((mkLet irr y s d).hereditarySubst u (c.hereditarySubst z body)).toLN := by
          intro irr y s d hsz hsd
          let w := max d.maxVar (max c.maxVar (max body.maxVar (max u (max z y)))) + 1
          let d' := d.renameVar y w
          have hsd' : d'.IsSubstitutable := (isSubstitutable_renameVar y w d).mpr hsd
          have ha_eq : (mkLet irr y s d).toLN = (mkLet irr w s d').toLN := by
            simp [d', closeFVar_renameVar_fresh (by omega : d.maxVar < w)]
          have hw_cb : w ∉ (c.hereditarySubst z body).freeVars :=
            mt mem_fvars_toLN.mpr (not_mem_fvars_hereditarySubst hsc (by omega) (by omega))
          have hw_body : w ∉ body.freeVars := not_mem_freeVars_of_maxVar_lt (by omega)
          have hlhs₁ := toLN_hereditarySubst_congr (by simpa using hsd) ha_eq
            (x₁ := u) (x₂ := u) (body₁ := c) (body₂ := c) rfl
          rw [hereditarySubst_mkLet_of_not_mem irr w s d' c (by omega)
            (not_mem_freeVars_of_maxVar_lt (by omega))] at hlhs₁
          rw [toLN_hereditarySubst_congr (IsSubstitutable.hereditarySubst
              (by simpa using hsd) hsc u) hlhs₁ rfl,
            hereditarySubst_mkLet_of_not_mem irr w s (d'.hereditarySubst u c) body (by omega)
              hw_body,
            toLN_hereditarySubst_congr (by simpa using hsd) ha_eq rfl,
            hereditarySubst_mkLet_of_not_mem irr w s d' (c.hereditarySubst z body) (by omega) hw_cb]
          simp [ih d'.size (by rw [← hsz]; simp [d']; omega) d' rfl hsd']
        cases a with
        | var _ | box _ => simp at ha
        | lam _ _ | ap _ _ => exact (ha (by simpa using hsa)).elim
        | lamJ _ _ | apJ _ _ => simp at hsa
        | boxJ d =>
            rw [hereditarySubst_boxJ, hereditarySubst_boxJ, toLN_subst]
            exact toLN_hereditarySubst_subst_aux (by simp) hub c.size c rfl hsc
        | letBox y s d => exact hmk false y s d rfl (by simpa using hsa)
        | letBoxJ y s d => exact hmk true y s d rfl (by simpa using hsa)

/-- Associativity of `Expr.hereditarySubst` up to $\alpha$-equivalence for substitutable
expressions `a`, `c` with `u ∉ body.freeVars`. -/
theorem alphaEquiv_hereditarySubst_assoc {a c body : Expr} {u z : Nat}
    (hsa : a.IsSubstitutable) (hsc : c.IsSubstitutable) (hub : u ∉ body.freeVars) :
    ((a.hereditarySubst u c).hereditarySubst z body).AlphaEquiv
      (a.hereditarySubst u (c.hereditarySubst z body)) :=
  alphaEquiv_iff.mpr (toLN_hereditarySubst_assoc_aux hsc hub a.size a rfl hsa)

/-! ### Operational Bisimulation Modulo $\alpha$-Equivalence -/

/-- Operational single-step reduction `RedStep` is bisimilar with respect to `Expr.AlphaEquiv`. -/
theorem AlphaEquiv.redStep_bisim {e₁ e₂ e₁' : Expr} (h : e₁.AlphaEquiv e₂)
    (hr : RedStep e₁ e₁') : ∃ e₂' : Expr, RedStep e₂ e₂' ∧ e₁'.AlphaEquiv e₂' := by
  rw [alphaEquiv_iff] at h
  induction hr generalizing e₂ with
  | impBeta x t₁ a₁ ha₁ =>
      cases e₂ with
      | ap f₂ a₂ =>
          cases f₂ with
          | lam y t₂ =>
              simp only [toLN_ap, toLN_lam, LNExpr.ap.injEq, LNExpr.lam.injEq, true_and] at h
              exact ⟨t₂.subst a₂ y,
                .impBeta y t₂ a₂ ((isTerm_iff (alphaEquiv_iff.mpr h.2)).mp ha₁),
                alphaEquiv_iff.mpr (toLN_subst_congr h.1 h.2)⟩
          | _ => simp at h
      | _ => simp at h
  | apCongr a₁ _ ih =>
      cases e₂ with
      | ap f₂ a₂ =>
          simp only [toLN_ap, LNExpr.ap.injEq, true_and] at h
          rcases ih h.1 with ⟨f₂', hrf, hfEq⟩
          exact ⟨.ap f₂' a₂, .apCongr a₂ hrf, by simp [alphaEquiv_iff.mp hfEq, h.2]⟩
      | _ => simp at h
  | exiBeta x a₁ b₁ hsa₁ =>
      cases e₂ with
      | letBox y s₂ b₂ =>
          cases s₂ with
          | box a₂ =>
              simp only [toLN_letBox, toLN_box, LNExpr.letBox.injEq, LNExpr.box.injEq,
                true_and] at h
              exact ⟨a₂.hereditarySubst y b₂,
                .exiBeta y a₂ b₂ ((isSubstitutable_iff (alphaEquiv_iff.mpr h.1)).mp hsa₁),
                alphaEquiv_iff.mpr (toLN_hereditarySubst_congr hsa₁ h.1 h.2)⟩
          | _ => simp at h
      | _ => simp at h
  | letCongr x b₁ _ ih =>
      cases e₂ with
      | letBox y t₂ b₂ =>
          simp only [toLN_letBox, LNExpr.letBox.injEq, true_and] at h
          rcases ih h.1 with ⟨t₂', hrt, htEq⟩
          exact ⟨.letBox y t₂' b₂, .letCongr y b₂ hrt, by simp [alphaEquiv_iff.mp htEq, h.2]⟩
      | _ => simp at h
  | impBetaJ x t₁ a₁ ha₁ =>
      cases e₂ with
      | apJ f₂ a₂ =>
          cases f₂ with
          | lamJ y t₂ =>
              simp only [toLN_apJ, toLN_lamJ, LNExpr.ap.injEq, LNExpr.lam.injEq, true_and] at h
              exact ⟨t₂.subst a₂ y,
                .impBetaJ y t₂ a₂ ((isTerm_iff (alphaEquiv_iff.mpr h.2)).mp ha₁),
                alphaEquiv_iff.mpr (toLN_subst_congr h.1 h.2)⟩
          | _ => simp at h
      | _ => simp at h
  | apCongrJ a₁ _ ih =>
      cases e₂ with
      | apJ f₂ a₂ =>
          simp only [toLN_apJ, LNExpr.ap.injEq, true_and] at h
          rcases ih h.1 with ⟨f₂', hrf, hfEq⟩
          exact ⟨.apJ f₂' a₂, .apCongrJ a₂ hrf, by simp [alphaEquiv_iff.mp hfEq, h.2]⟩
      | _ => simp at h
  | exiBetaJ x a₁ b₁ hsa₁ =>
      cases e₂ with
      | letBoxJ y s₂ b₂ =>
          cases s₂ with
          | boxJ a₂ =>
              simp only [toLN_letBoxJ, toLN_boxJ, LNExpr.letBox.injEq, LNExpr.box.injEq,
                true_and] at h
              exact ⟨a₂.hereditarySubst y b₂,
                .exiBetaJ y a₂ b₂ ((isSubstitutable_iff (alphaEquiv_iff.mpr h.1)).mp hsa₁),
                alphaEquiv_iff.mpr (toLN_hereditarySubst_congr hsa₁ h.1 h.2)⟩
          | _ => simp at h
      | _ => simp at h
  | letCongrJ x b₁ _ ih =>
      cases e₂ with
      | letBoxJ y t₂ b₂ =>
          simp only [toLN_letBoxJ, LNExpr.letBox.injEq, true_and] at h
          rcases ih h.1 with ⟨t₂', hrt, htEq⟩
          exact ⟨.letBoxJ y t₂' b₂, .letCongrJ y b₂ hrt, by simp [alphaEquiv_iff.mp htEq, h.2]⟩
      | _ => simp at h

/-- Multi-step operational reduction `Relation.ReflTransGen RedStep` is bisimilar with respect to
`Expr.AlphaEquiv`. -/
theorem AlphaEquiv.redStar_bisim {e₁ e₂ e₁' : Expr} (h : e₁.AlphaEquiv e₂)
    (hr : Relation.ReflTransGen RedStep e₁ e₁') :
    ∃ e₂' : Expr, Relation.ReflTransGen RedStep e₂ e₂' ∧ e₁'.AlphaEquiv e₂' := by
  induction hr using Relation.ReflTransGen.head_induction_on generalizing e₂ with
  | refl => exact ⟨e₂, .refl, h⟩
  | head hstep _ ih =>
      rcases h.redStep_bisim hstep with ⟨d₂, hrd, hdEq⟩
      rcases ih hdEq with ⟨e₂', hstar, heEq⟩
      exact ⟨e₂', .head hrd hstar, heEq⟩

end Expr

end Papers.arxiv_2405_14481
