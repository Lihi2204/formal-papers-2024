module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Syntax
public import Papers.arxiv_2405_00440.Substitution.LTerm
public import Papers.arxiv_2405_00440.Substitution.Term

import Mathlib.Data.Nat.Notation

/-!
# Substitution on Restrictions, Declarations, and Contexts

This module extends capture-avoiding substitution to finite-set restrictions
`Restriction.subst`, declarations `Decl.subst`, typing contexts `Context.subst`, restricted
declarations `RDecl.subst`, and restriction contexts `RContext.subst`, and proves that
restriction extraction `rdec` commutes with substitution (`rdec_subst`).

## Main declarations

- `Papers.arxiv_2405_00440.Restriction.subst`: substitution on finite-set restrictions.
- `Papers.arxiv_2405_00440.Decl.subst`, `Papers.arxiv_2405_00440.Context.subst`:
  substitution on declarations and typing contexts.
- `Papers.arxiv_2405_00440.RDecl.subst`, `Papers.arxiv_2405_00440.RContext.subst`:
  substitution on restricted declarations and restriction contexts.
- `Papers.arxiv_2405_00440.rdec_subst`: commutation of `rdec` and context substitution.

## Source correspondence

Corresponds to `main.tex` (`\label{def:synt}`,
Figure `fig:restrsat`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

namespace Restriction

/-- Capture-avoiding substitution $\rho[x := N]$ on a finite-set restriction. -/
noncomputable def subst (ρ : Restriction) (x : Var) (N : Term) : Restriction :=
  by classical exact ρ.image fun A ↦ A.subst x N

lemma subst_def (ρ : Restriction) (x : Var) (N : Term) :
    subst ρ x N = by classical exact ρ.image fun A ↦ A.subst x N := by
  classical rfl

@[simp]
lemma mem_subst_iff {ρ : Restriction} {x : Var} {N t : Term} :
    t ∈ subst ρ x N ↔ ∃ a ∈ ρ, a.subst x N = t := by
  classical
  simp [subst]

@[simp]
lemma subst_empty (x : Var) (N : Term) : subst ∅ x N = ∅ := by
  classical
  simp [subst]

@[simp]
lemma subst_insert (a : Term) (ρ : Restriction) (x : Var) (N : Term) :
    subst (insert a ρ) x N = insert (a.subst x N) (subst ρ x N) := by
  classical
  simp [subst]

@[simp]
lemma subst_id (ρ : Restriction) (x : Var) : subst ρ x (Term.var x) = ρ := by
  classical
  ext t
  simp

lemma subst_nonempty_iff {ρ : Restriction} {x : Var} {N : Term} :
    (subst ρ x N).Nonempty ↔ ρ.Nonempty := by
  classical
  simp [subst]

lemma subst_eq_diamond_iff {ρ : Restriction} {x : Var} {N : Term} :
    subst ρ x N = diamond ↔ ρ = diamond := by
  classical
  simp [subst]

lemma subst_of_notMem_freeVars {ρ : Restriction} {x : Var}
    (hx : ∀ a ∈ ρ, x ∉ a.freeVars) (N : Term) : subst ρ x N = ρ := by
  classical
  ext t
  simp only [mem_subst_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Term.subst_of_notMem_freeVars (hx a ha)]
  · intro ht
    exact ⟨t, ht, Term.subst_of_notMem_freeVars (hx t ht) N⟩

lemma subst_comm (ρ : Restriction) (N L : Term) {x y : Var}
    (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    subst (subst ρ x N) y L = subst (subst ρ y L) x (N.subst y L) := by
  classical
  ext t
  simp only [mem_subst_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a.subst y L, ⟨a, ha, rfl⟩, (Term.subst_comm a N L hxy hxL).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a.subst x N, ⟨a, ha, rfl⟩, Term.subst_comm a N L hxy hxL⟩

end Restriction

namespace Decl

/-- Capture-avoiding substitution $\delta[x := N]$ on a declaration. -/
noncomputable def subst (δ : Decl) (x : Var) (N : Term) : Decl :=
  ⟨δ.var, Restriction.subst δ.restr x N, δ.type.subst x N⟩

lemma subst_def (δ : Decl) (x : Var) (N : Term) :
    δ.subst x N = ⟨δ.var, Restriction.subst δ.restr x N, δ.type.subst x N⟩ := by rfl

@[simp]
lemma subst_var (δ : Decl) (x : Var) (N : Term) : (δ.subst x N).var = δ.var := by rfl

@[simp]
lemma subst_restr (δ : Decl) (x : Var) (N : Term) :
    (δ.subst x N).restr = Restriction.subst δ.restr x N := by rfl

@[simp]
lemma subst_type (δ : Decl) (x : Var) (N : Term) :
    (δ.subst x N).type = δ.type.subst x N := by rfl

@[simp]
lemma subst_id (δ : Decl) (x : Var) : δ.subst x (Term.var x) = δ := by
  ext <;> simp

lemma subst_ofVar (y : Var) (A : Term) (x : Var) (N : Term) :
    (ofVar y A).subst x N = ofVar y (A.subst x N) := by
  ext <;> simp

lemma subst_comm (δ : Decl) (N L : Term) {x y : Var}
    (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    (δ.subst x N).subst y L = (δ.subst y L).subst x (N.subst y L) :=
  Decl.ext rfl (Restriction.subst_comm δ.restr N L hxy hxL)
    (Term.subst_comm δ.type N L hxy hxL)

end Decl

namespace Context

/-- Capture-avoiding substitution $\Delta[x := N]$ on a typing context. -/
noncomputable def subst (Δ : Context) (x : Var) (N : Term) : Context :=
  Δ.map fun δ ↦ δ.subst x N

lemma subst_def (Δ : Context) (x : Var) (N : Term) :
    subst Δ x N = Δ.map fun δ ↦ δ.subst x N := by rfl

@[simp]
lemma subst_nil (x : Var) (N : Term) : subst [] x N = [] := by rfl

@[simp]
lemma subst_cons (δ : Decl) (Δ : Context) (x : Var) (N : Term) :
    subst (δ :: Δ) x N = δ.subst x N :: subst Δ x N := by rfl

@[simp]
lemma subst_append (Δ₁ Δ₂ : Context) (x : Var) (N : Term) :
    subst (Δ₁ ++ Δ₂) x N = subst Δ₁ x N ++ subst Δ₂ x N := by
  simp [subst]

lemma subst_snoc (Δ : Context) (δ : Decl) (x : Var) (N : Term) :
    subst (Δ.snoc δ) x N = (subst Δ x N).snoc (δ.subst x N) := by
  simp [subst]

@[simp]
lemma vars_subst (Δ : Context) (x : Var) (N : Term) :
    vars (subst Δ x N) = vars Δ := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih => simp [ih]

@[simp]
lemma subst_id (Δ : Context) (x : Var) : subst Δ x (Term.var x) = Δ := by
  induction Δ with
  | nil => rfl
  | cons δ Δ ih => simp [ih]

lemma subst_comm (Δ : Context) (N L : Term) {x y : Var}
    (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    subst (subst Δ x N) y L = subst (subst Δ y L) x (N.subst y L) := by
  induction Δ with
  | nil => rfl
  | cons δ Δ ih =>
    simp [Decl.subst_comm δ N L hxy hxL, ih]

end Context

namespace RDecl

/-- Capture-avoiding substitution $\gamma[x := N]$ on a restricted declaration. -/
noncomputable def subst (γ : RDecl) (x : Var) (N : Term) : RDecl :=
  ⟨γ.var, Restriction.subst γ.restr x N, Restriction.subst_nonempty_iff.mpr γ.nonempty⟩

lemma subst_def (γ : RDecl) (x : Var) (N : Term) :
    γ.subst x N =
      ⟨γ.var, Restriction.subst γ.restr x N, Restriction.subst_nonempty_iff.mpr γ.nonempty⟩ := by
  rfl

@[simp]
lemma subst_var (γ : RDecl) (x : Var) (N : Term) : (γ.subst x N).var = γ.var := by rfl

@[simp]
lemma subst_restr (γ : RDecl) (x : Var) (N : Term) :
    (γ.subst x N).restr = Restriction.subst γ.restr x N := by rfl

@[simp]
lemma subst_id (γ : RDecl) (x : Var) : γ.subst x (Term.var x) = γ := by
  ext <;> simp

lemma subst_comm (γ : RDecl) (N L : Term) {x y : Var}
    (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    (γ.subst x N).subst y L = (γ.subst y L).subst x (N.subst y L) :=
  RDecl.ext rfl (Restriction.subst_comm γ.restr N L hxy hxL)

end RDecl

namespace RContext

/-- Capture-avoiding substitution $\Gamma[x := N]$ on a restriction context. -/
noncomputable def subst (Γ : RContext) (x : Var) (N : Term) : RContext :=
  Γ.map fun γ ↦ γ.subst x N

lemma subst_def (Γ : RContext) (x : Var) (N : Term) :
    subst Γ x N = Γ.map fun γ ↦ γ.subst x N := by rfl

@[simp]
lemma subst_nil (x : Var) (N : Term) : subst [] x N = [] := by rfl

@[simp]
lemma subst_cons (γ : RDecl) (Γ : RContext) (x : Var) (N : Term) :
    subst (γ :: Γ) x N = γ.subst x N :: subst Γ x N := by rfl

@[simp]
lemma subst_append (Γ₁ Γ₂ : RContext) (x : Var) (N : Term) :
    subst (Γ₁ ++ Γ₂) x N = subst Γ₁ x N ++ subst Γ₂ x N := by
  simp [subst]

@[simp]
lemma vars_subst (Γ : RContext) (x : Var) (N : Term) :
    vars (subst Γ x N) = vars Γ := by
  induction Γ with
  | nil => simp
  | cons γ Γ ih => simp [ih]

@[simp]
lemma subst_id (Γ : RContext) (x : Var) : subst Γ x (Term.var x) = Γ := by
  induction Γ with
  | nil => rfl
  | cons γ Γ ih => simp [ih]

lemma subst_comm (Γ : RContext) (N L : Term) {x y : Var}
    (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    subst (subst Γ x N) y L = subst (subst Γ y L) x (N.subst y L) := by
  induction Γ with
  | nil => rfl
  | cons γ Γ ih =>
    simp [RDecl.subst_comm γ N L hxy hxL, ih]

end RContext

/-- Extraction of restriction declarations $\mathrm{rdec}(\Delta)$ commutes with substitution. -/
@[simp]
lemma rdec_subst (Δ : Context) (x : Var) (N : Term) :
    rdec (Context.subst Δ x N) = RContext.subst (rdec Δ) x N := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih =>
    by_cases h : δ.restr.Nonempty
    · have hs : (δ.subst x N).restr.Nonempty := Restriction.subst_nonempty_iff.mpr h
      simp only [Context.subst_cons, rdec_cons_nonempty h, rdec_cons_nonempty hs,
        RContext.subst_cons, ih, List.cons.injEq, and_true]
      exact RDecl.ext rfl rfl
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hse : (δ.subst x N).restr = ∅ := by simp [he]
      simp [rdec_cons_empty he, rdec_cons_empty hse, ih]

end

end Papers.arxiv_2405_00440
