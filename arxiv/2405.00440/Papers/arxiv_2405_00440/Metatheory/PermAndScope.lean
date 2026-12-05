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

public import Papers.arxiv_2405_00440.TypeSystem

import Mathlib.Data.Nat.Notation

/-!
# Equivariance, Context Scoping, and `NoBox` Invariants

This module defines sort-preserving variable permutations on `Restriction`, `Decl`, `Context`,
`RDecl`, and `RContext`, establishes permutation equivariance for `RestrSat` and `HasType`,
proves context snoc inversion (`HasType.snoc_inv`), establishes variable well-scopedness
(`Context.WellScoped`, `HasType.wellScoped`), and proves the syntactic `NoBox` invariant
(`HasType.noBox`, `RestrSat.not_box_right`).

## Main declarations

- `Papers.arxiv_2405_00440.Restriction.perm`, `Papers.arxiv_2405_00440.Decl.perm`,
  `Papers.arxiv_2405_00440.Context.perm`, `Papers.arxiv_2405_00440.RDecl.perm`,
  `Papers.arxiv_2405_00440.RContext.perm`: sort-preserving variable permutations on contexts and
  restrictions.
- `Papers.arxiv_2405_00440.RestrSat.perm`, `Papers.arxiv_2405_00440.HasType.perm`,
  `Papers.arxiv_2405_00440.HasType.swapVar`: equivariance of `RestrSat` and `HasType`.
- `Papers.arxiv_2405_00440.HasType.snoc_inv`,
  `Papers.arxiv_2405_00440.Context.WellScoped`, `Papers.arxiv_2405_00440.HasType.wellScoped`:
  distinct declared variables and free-variable containment.
- `Papers.arxiv_2405_00440.Term.NoBox`, `Papers.arxiv_2405_00440.Context.NoBox`,
  `Papers.arxiv_2405_00440.HasType.noBox`,
  `Papers.arxiv_2405_00440.RestrSat.not_box_right`: absence of $\square$ inside well-typed
  terms and contexts.

## Source correspondence

Supports the PTS metatheory used in `main.tex` (Section 3,
Definition `defsystems`, Figure `newsimplifiedtypes`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Permutation Actions on Terms, Restrictions, Declarations, and Contexts -/

lemma Term.swapVar_eq_self_of_notMem {u v : Var} {t : Term}
    (hu : u ∉ t.freeVars) (hv : v ∉ t.freeVars) : Term.swapVar u v t = t := by
  classical
  induction t using Term.recOn_fresh {u, v} with
  | hsort _ => simp
  | hvar w =>
    have hwu : w ≠ u := fun h ↦ hu (by simp [h])
    have hwv : w ≠ v := fun h ↦ hv (by simp [h])
    rw [Term.swapVar_var, VarPerm.swap_apply_of_ne hwu hwv]
  | happ A B ihA ihB =>
    rw [Term.swapVar_app, ihA (fun h ↦ hu (by simp [h])) (fun h ↦ hv (by simp [h])),
      ihB (fun h ↦ hu (by simp [h])) (fun h ↦ hv (by simp [h]))]
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyu : y ≠ u := fun h ↦ hy (by simp [h])
    have hyv : y ≠ v := fun h ↦ hy (by simp [h])
    rw [Term.swapVar_bind, VarPerm.swap_apply_of_ne hyu hyv,
      ihA (fun h ↦ hu (by simp [h])) (fun h ↦ hv (by simp [h])),
      ihB (fun h ↦ hu (by simp [h, hyu.symm])) (fun h ↦ hv (by simp [h, hyv.symm]))]
    congr 1
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [ihρ a ha (fun h ↦ hu (Term.mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, h⟩)))
        (fun h ↦ hv (Term.mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, h⟩)))]
    · intro hx
      exact ⟨x, hx, ihρ x hx (fun h ↦ hu (Term.mem_freeVars_bind_iff.mpr (Or.inl ⟨x, hx, h⟩)))
        (fun h ↦ hv (Term.mem_freeVars_bind_iff.mpr (Or.inl ⟨x, hx, h⟩)))⟩

namespace Restriction

/-- Apply a sort-preserving variable permutation to a finite-set restriction. -/
noncomputable def perm (π : VarPerm) (ρ : Restriction) : Restriction :=
  by classical exact ρ.image (Term.perm π)

lemma perm_def (π : VarPerm) (ρ : Restriction) :
    perm π ρ = by classical exact ρ.image (Term.perm π) := by
  classical rfl

@[simp]
lemma mem_perm_iff {π : VarPerm} {ρ : Restriction} {t : Term} :
    t ∈ perm π ρ ↔ ∃ a ∈ ρ, a.perm π = t := by
  classical simp [perm]

@[simp]
lemma perm_empty (π : VarPerm) : perm π ∅ = ∅ := by
  classical simp [perm]

@[simp]
lemma perm_insert (π : VarPerm) (a : Term) (ρ : Restriction) :
    perm π (insert a ρ) = insert (a.perm π) (perm π ρ) := by
  classical simp [perm]

@[simp]
lemma perm_singleton (π : VarPerm) (a : Term) : perm π {a} = {a.perm π} := by
  classical simp [perm]

@[simp]
lemma perm_refl (ρ : Restriction) : perm VarPerm.refl ρ = ρ := by
  classical
  ext t
  simp

lemma perm_nonempty_iff {π : VarPerm} {ρ : Restriction} :
    (perm π ρ).Nonempty ↔ ρ.Nonempty := by
  classical simp [perm]

lemma perm_eq_diamond_iff {π : VarPerm} {ρ : Restriction} :
    perm π ρ = diamond ↔ ρ = diamond := by
  classical simp [perm]

lemma perm_subst (π : VarPerm) (ρ : Restriction) (x : Var) (N : Term) :
    perm π (subst ρ x N) = subst (perm π ρ) (π.apply x) (N.perm π) := by
  classical
  ext t
  simp only [mem_perm_iff, mem_subst_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a.perm π, ⟨a, ha, rfl⟩, (Term.perm_subst π a x N).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a.subst x N, ⟨a, ha, rfl⟩, Term.perm_subst π a x N⟩

lemma swapVar_eq_self_of_notMem {ρ : Restriction} {u v : Var}
    (hu : ∀ a ∈ ρ, u ∉ a.freeVars) (hv : ∀ a ∈ ρ, v ∉ a.freeVars) :
    perm (VarPerm.swap u v) ρ = ρ := by
  classical
  ext t
  simp only [mem_perm_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← Term.swapVar_def, Term.swapVar_eq_self_of_notMem (hu a ha) (hv a ha)]
    exact ha
  · intro ht
    exact ⟨t, ht, by rw [← Term.swapVar_def, Term.swapVar_eq_self_of_notMem (hu t ht) (hv t ht)]⟩

end Restriction

namespace Decl

/-- Apply a sort-preserving variable permutation to a declaration. -/
noncomputable def perm (π : VarPerm) (δ : Decl) : Decl :=
  ⟨π.apply δ.var, Restriction.perm π δ.restr, δ.type.perm π⟩

lemma perm_def (π : VarPerm) (δ : Decl) :
    δ.perm π = ⟨π.apply δ.var, Restriction.perm π δ.restr, δ.type.perm π⟩ := by rfl

@[simp]
lemma perm_var (π : VarPerm) (δ : Decl) : (δ.perm π).var = π.apply δ.var := by rfl

@[simp]
lemma perm_restr (π : VarPerm) (δ : Decl) :
    (δ.perm π).restr = Restriction.perm π δ.restr := by rfl

@[simp]
lemma perm_type (π : VarPerm) (δ : Decl) : (δ.perm π).type = δ.type.perm π := by rfl

@[simp]
lemma perm_refl (δ : Decl) : δ.perm VarPerm.refl = δ := by
  ext <;> simp

lemma perm_subst (π : VarPerm) (δ : Decl) (x : Var) (N : Term) :
    (δ.subst x N).perm π = (δ.perm π).subst (π.apply x) (N.perm π) := by
  ext <;> simp [Restriction.perm_subst, Term.perm_subst]

lemma swapVar_eq_self_of_notMem {δ : Decl} {u v : Var}
    (hvaru : δ.var ≠ u) (hvarv : δ.var ≠ v)
    (hru : ∀ a ∈ δ.restr, u ∉ a.freeVars) (hrv : ∀ a ∈ δ.restr, v ∉ a.freeVars)
    (htu : u ∉ δ.type.freeVars) (htv : v ∉ δ.type.freeVars) :
    δ.perm (VarPerm.swap u v) = δ := by
  refine Decl.ext (VarPerm.swap_apply_of_ne hvaru hvarv)
    (Restriction.swapVar_eq_self_of_notMem hru hrv) ?_
  rw [perm_type, ← Term.swapVar_def, Term.swapVar_eq_self_of_notMem htu htv]

end Decl

namespace Context

/-- Apply a sort-preserving variable permutation to a typing context. -/
noncomputable def perm (π : VarPerm) (Δ : Context) : Context :=
  Δ.map (Decl.perm π)

lemma perm_def (π : VarPerm) (Δ : Context) : perm π Δ = Δ.map (Decl.perm π) := by rfl

@[simp]
lemma perm_nil (π : VarPerm) : perm π [] = [] := by rfl

@[simp]
lemma perm_cons (π : VarPerm) (δ : Decl) (Δ : Context) :
    perm π (δ :: Δ) = δ.perm π :: perm π Δ := by rfl

@[simp]
lemma perm_append (π : VarPerm) (Δ₁ Δ₂ : Context) :
    perm π (Δ₁ ++ Δ₂) = perm π Δ₁ ++ perm π Δ₂ := by
  simp [perm]

lemma perm_snoc (π : VarPerm) (Δ : Context) (δ : Decl) :
    perm π (Δ.snoc δ) = (perm π Δ).snoc (δ.perm π) := by
  simp [perm]

@[simp]
lemma vars_perm (π : VarPerm) (Δ : Context) :
    vars (perm π Δ) = (vars Δ).image π.apply := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih => simp [ih]

lemma mem_vars_perm_iff (π : VarPerm) (Δ : Context) (x : Var) :
    π.apply x ∈ vars (perm π Δ) ↔ x ∈ vars Δ := by
  simp [Finset.mem_image, π.apply_injective.eq_iff]

lemma perm_subst (π : VarPerm) (Δ : Context) (x : Var) (N : Term) :
    perm π (subst Δ x N) = subst (perm π Δ) (π.apply x) (N.perm π) := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih => simp [Decl.perm_subst, ih]

end Context

namespace RDecl

/-- Apply a sort-preserving variable permutation to a restricted declaration. -/
noncomputable def perm (π : VarPerm) (γ : RDecl) : RDecl :=
  ⟨π.apply γ.var, Restriction.perm π γ.restr,
    Restriction.perm_nonempty_iff.mpr γ.nonempty⟩

@[simp]
lemma perm_var (π : VarPerm) (γ : RDecl) : (γ.perm π).var = π.apply γ.var := by rfl

@[simp]
lemma perm_restr (π : VarPerm) (γ : RDecl) :
    (γ.perm π).restr = Restriction.perm π γ.restr := by rfl

lemma perm_subst (π : VarPerm) (γ : RDecl) (x : Var) (N : Term) :
    (γ.subst x N).perm π = (γ.perm π).subst (π.apply x) (N.perm π) := by
  ext <;> simp [Restriction.perm_subst]

end RDecl

namespace RContext

/-- Apply a sort-preserving variable permutation to a restriction context. -/
noncomputable def perm (π : VarPerm) (Γ : RContext) : RContext :=
  Γ.map (RDecl.perm π)

lemma perm_def (π : VarPerm) (Γ : RContext) : perm π Γ = Γ.map (RDecl.perm π) := by rfl

@[simp]
lemma perm_nil (π : VarPerm) : perm π [] = [] := by rfl

@[simp]
lemma perm_cons (π : VarPerm) (γ : RDecl) (Γ : RContext) :
    perm π (γ :: Γ) = γ.perm π :: perm π Γ := by rfl

@[simp]
lemma perm_append (π : VarPerm) (Γ₁ Γ₂ : RContext) :
    perm π (Γ₁ ++ Γ₂) = perm π Γ₁ ++ perm π Γ₂ := by
  simp [perm]

@[simp]
lemma vars_perm (π : VarPerm) (Γ : RContext) :
    vars (perm π Γ) = (vars Γ).image π.apply := by
  induction Γ with
  | nil => simp
  | cons γ Γ ih => simp [ih]

lemma mem_vars_perm_iff (π : VarPerm) (Γ : RContext) (x : Var) :
    π.apply x ∈ vars (perm π Γ) ↔ x ∈ vars Γ := by
  simp [Finset.mem_image, π.apply_injective.eq_iff]

lemma perm_subst (π : VarPerm) (Γ : RContext) (x : Var) (N : Term) :
    perm π (subst Γ x N) = subst (perm π Γ) (π.apply x) (N.perm π) := by
  induction Γ with
  | nil => simp
  | cons γ Γ ih => simp [RDecl.perm_subst, ih]

end RContext

@[simp]
lemma rdec_perm (π : VarPerm) (Δ : Context) :
    rdec (Context.perm π Δ) = RContext.perm π (rdec Δ) := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih =>
    by_cases h : δ.restr.Nonempty
    · have hp : (δ.perm π).restr.Nonempty := Restriction.perm_nonempty_iff.mpr h
      simp only [Context.perm_cons, rdec_cons_nonempty h, rdec_cons_nonempty hp,
        RContext.perm_cons, ih, List.cons.injEq, and_true]
      ext <;> rfl
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hpe : (δ.perm π).restr = ∅ := by simp [he]
      simp [rdec_cons_empty he, rdec_cons_empty hpe, ih]

/-! ### Permutation Equivariance for `RestrSat` and `HasType` -/

theorem RestrSat.perm (π : VarPerm) {Γ : RContext} {B : Term} {ρ : Restriction}
    (h : RestrSat Γ B ρ) :
    RestrSat (RContext.perm π Γ) (B.perm π) (Restriction.perm π ρ) := by
  induction h with
  | ref ha hconv =>
    exact .ref (Restriction.mem_perm_iff.mpr ⟨_, ha, rfl⟩) (Term.betaConv_perm π hconv)
  | @ctR γ Γ B ρ hnot _ ih =>
    rw [RContext.perm_cons]
    refine .ctR ?_ fun a' ha' ↦ ?_
    · simpa [RContext.mem_vars_perm_iff] using hnot
    · rcases Restriction.mem_perm_iff.mp ha' with ⟨a, ha, rfl⟩
      simpa [RContext.perm_subst, Term.perm_subst, Restriction.perm_subst] using ih a ha

theorem RestrSat.swapVar (u v : Var) {Γ : RContext} {B : Term} {ρ : Restriction}
    (h : RestrSat Γ B ρ) :
    RestrSat (RContext.perm (VarPerm.swap u v) Γ) (Term.swapVar u v B)
      (Restriction.perm (VarPerm.swap u v) ρ) := by
  rw [Term.swapVar_def]
  exact RestrSat.perm (VarPerm.swap u v) h

theorem HasType.perm (π : VarPerm) {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) :
    HasType isFCube R (Context.perm π Δ) (A.perm π) (B.perm π) := by
  induction h with
  | ax => simpa using HasType.ax
  | weak _ _ ih₁ ih₂ =>
    rw [Context.perm_snoc] at ih₁ ⊢
    exact .weak ih₁ ih₂
  | @start Δ x ρ A hnot hA hρ hdiam ihA ihρ =>
    rw [Context.perm_snoc, Decl.perm_def]
    simp only [Term.perm_var]
    refine .start ?_ ?_ (fun hc hne b' hb' ↦ ?_) (fun hfc ↦ ?_)
    · simpa [Context.mem_vars_perm_iff] using hnot
    · simpa using ihA
    · rcases Restriction.mem_perm_iff.mp hb' with ⟨b, hb, rfl⟩
      exact ihρ hc (Restriction.perm_nonempty_iff.mp hne) b hb
    · simp [hdiam hfc]
  | pi _ _ hR ihB ihA =>
    rw [Context.perm_snoc, Decl.perm_def] at ihB
    rw [Term.perm_sort] at ihB ihA
    rw [Term.perm_bind, Term.perm_sort, ← Restriction.perm_def]
    exact .pi ihB ihA hR
  | lam _ _ ihB' ihPi =>
    rw [Context.perm_snoc] at ihB'
    simp only [Term.perm_bind, Term.perm_sort] at ihPi ⊢
    exact .lam ihB' ihPi
  | @app Δ x ρ F A C B _ _ hsat ihF ihA =>
    simp only [Term.perm_bind] at ihF
    simp only [Term.perm_app, Term.perm_subst]
    refine .app ihF ihA fun hc hne ↦ ?_
    rw [rdec_perm]
    exact RestrSat.perm π (hsat hc (Restriction.perm_nonempty_iff.mp hne))
  | conv _ _ hsat hconv ihA ihC =>
    rw [Term.perm_sort] at ihC
    refine .conv ihA ihC (fun hc ↦ ?_) (fun hfc ↦ Term.betaConv_perm π (hconv hfc))
    rw [rdec_perm, ← Restriction.perm_singleton]
    exact RestrSat.perm π (hsat hc)

theorem HasType.swapVar (u v : Var) {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) :
    HasType isFCube R (Context.perm (VarPerm.swap u v) Δ)
      (Term.swapVar u v A) (Term.swapVar u v B) := by
  rw [Term.swapVar_def, Term.swapVar_def]
  exact HasType.perm (VarPerm.swap u v) h

/-! ### Snoc Inversion and Variable Well-Scopedness -/

theorem HasType.snoc_inv {isFCube : Bool} {R : RuleSet} {Δ : Context} {δ : Decl} {M T : Term}
    (h : HasType isFCube R (Δ.snoc δ) M T) :
    δ.var ∉ Δ.vars ∧
      HasType isFCube R Δ δ.type (Term.sort δ.var.sort) ∧
      (isFCube = true → δ.restr.Nonempty → ∀ b ∈ δ.restr, HasType isFCube R Δ b δ.type) ∧
      (isFCube = false → δ.restr = diamond) := by
  have aux : ∀ Δ₀ M₀ T₀, HasType isFCube R Δ₀ M₀ T₀ → ∀ Δ' δ', Δ₀ = Δ'.snoc δ' →
      δ'.var ∉ Δ'.vars ∧
        HasType isFCube R Δ' δ'.type (Term.sort δ'.var.sort) ∧
        (isFCube = true → δ'.restr.Nonempty →
          ∀ b ∈ δ'.restr, HasType isFCube R Δ' b δ'.type) ∧
        (isFCube = false → δ'.restr = diamond) := by
    intro Δ₀ M₀ T₀ h
    induction h with
    | ax =>
      intro Δ' δ' hΔ
      rw [Context.snoc_eq_append] at hΔ
      simp at hΔ
    | weak _ _ ih₁ _ =>
      intro Δ' δ' hΔ
      exact ih₁ Δ' δ' hΔ
    | @start Δ₀ x ρ A hnot hA hρ hdiam _ _ =>
      intro Δ' δ' hΔ
      simp only [Context.snoc_eq_append] at hΔ
      have hlen : Δ₀.length = Δ'.length := by
        have := congrArg List.length hΔ
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hδ := List.singleton_inj.mp (List.append_inj_right hΔ hlen)
      obtain rfl := List.append_inj_left hΔ hlen
      subst hδ
      exact ⟨hnot, hA, hρ, hdiam⟩
    | pi _ _ _ _ ihA => intro Δ' δ' hΔ; exact ihA Δ' δ' hΔ
    | lam _ _ _ ihPi => intro Δ' δ' hΔ; exact ihPi Δ' δ' hΔ
    | app _ _ _ ihF _ => intro Δ' δ' hΔ; exact ihF Δ' δ' hΔ
    | conv _ _ _ _ ihA _ => intro Δ' δ' hΔ; exact ihA Δ' δ' hΔ
  exact aux (Δ.snoc δ) M T h Δ δ rfl

/-- Well-scopedness of a typing context $\Delta$: distinct variable names and each declaration's
free variables occur only in strictly earlier declarations. -/
inductive Context.WellScoped : Context → Prop
  /-- Empty context is well-scoped. -/
  | nil : Context.WellScoped []
  /-- Snoc preserves well-scopedness when `δ` uses only variables in `Δ` and `δ.var ∉ Δ.vars`. -/
  | snoc {Δ : Context} {δ : Decl} :
      Context.WellScoped Δ →
      δ.var ∉ Δ.vars →
      (∀ b ∈ δ.restr, b.freeVars ⊆ Δ.vars) →
      δ.type.freeVars ⊆ Δ.vars →
      Context.WellScoped (Δ.snoc δ)

lemma Context.WellScoped.snoc_inv {Δ : Context} {δ : Decl} (h : Context.WellScoped (Δ.snoc δ)) :
    Context.WellScoped Δ ∧ δ.var ∉ Δ.vars ∧
      (∀ b ∈ δ.restr, b.freeVars ⊆ Δ.vars) ∧ δ.type.freeVars ⊆ Δ.vars := by
  have aux : ∀ Δ₀, Context.WellScoped Δ₀ → ∀ Δ' δ', Δ₀ = Δ'.snoc δ' →
      Context.WellScoped Δ' ∧ δ'.var ∉ Δ'.vars ∧
        (∀ b ∈ δ'.restr, b.freeVars ⊆ Δ'.vars) ∧ δ'.type.freeVars ⊆ Δ'.vars := by
    intro Δ₀ h
    cases h with
    | nil =>
      intro Δ' δ' hΔ
      rw [Context.snoc_eq_append] at hΔ
      simp at hΔ
    | @snoc Δ₀ δ₀ hws hnot hρ ht =>
      intro Δ' δ' hΔ
      simp only [Context.snoc_eq_append] at hΔ
      have hlen : Δ₀.length = Δ'.length := by
        have := congrArg List.length hΔ
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hδ := List.singleton_inj.mp (List.append_inj_right hΔ hlen)
      obtain rfl := List.append_inj_left hΔ hlen
      subst hδ
      exact ⟨hws, hnot, hρ, ht⟩
  exact aux (Δ.snoc δ) h Δ δ rfl

lemma Context.WellScoped.append_disjoint {Δ₁ Δ₂ : Context} (h : Context.WellScoped (Δ₁ ++ Δ₂)) :
    Context.WellScoped Δ₁ ∧ ∀ x ∈ Δ₁.vars, x ∉ Δ₂.vars := by
  induction Δ₂ using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, Context.vars_nil, Finset.notMem_empty, not_false_eq_true,
      implies_true, and_true] at h ⊢
    exact h
  | append_singleton Δ₂ δ ih =>
    rw [← List.append_assoc, ← Context.snoc_eq_append] at h
    obtain ⟨hws, hnot, _, _⟩ := h.snoc_inv
    obtain ⟨h1, hdisj⟩ := ih hws
    refine ⟨h1, fun x hx hmem ↦ ?_⟩
    simp only [Context.vars_append, Context.vars_cons, Context.vars_nil,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
    rcases hmem with h2 | rfl
    · exact hdisj x hx h2
    · exact hnot (by simp [hx])

lemma Context.WellScoped.freeVars_earlier_notMem {Δ₁ : Context} {δ : Decl} {Δ₂ : Context}
    (h : Context.WellScoped (Δ₁.snoc δ ++ Δ₂)) :
    ∀ δ₁ ∈ Δ₁, (∀ b ∈ δ₁.restr, δ.var ∉ b.freeVars) ∧ δ.var ∉ δ₁.type.freeVars := by
  have hws : Context.WellScoped (Δ₁.snoc δ) := (Context.WellScoped.append_disjoint h).1
  obtain ⟨h1, hnot, hρ_top, ht_top⟩ := hws.snoc_inv
  clear h hws hρ_top ht_top
  induction Δ₁ using List.reverseRecOn with
  | nil => intro _ hm; cases hm
  | append_singleton Δ₁ δ₀ ih =>
    rw [← Context.snoc_eq_append] at h1
    obtain ⟨hws0, _, hρ0, ht0⟩ := h1.snoc_inv
    have hnot0 : δ.var ∉ Context.vars Δ₁ := fun hm ↦ hnot (by simp [hm])
    intro δ₁ hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hmem | rfl
    · exact ih hws0 hnot0 δ₁ hmem
    · exact ⟨fun b hb hmem ↦ hnot0 (hρ0 b hb hmem), fun hmem ↦ hnot0 (ht0 hmem)⟩

theorem HasType.wellScoped {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) :
    Context.WellScoped Δ ∧ A.freeVars ⊆ Δ.vars ∧ B.freeVars ⊆ Δ.vars := by
  induction h with
  | ax => exact ⟨.nil, by simp, by simp⟩
  | weak _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1, Finset.Subset.trans ih₂.2.1 ?_, Finset.Subset.trans ih₂.2.2 ?_⟩ <;>
    · intro x hx; simp [hx]
  | @start Δ x ρ A hnot _ hρ hdiam ihA ihρ =>
    have hρfv : ∀ b ∈ ρ, b.freeVars ⊆ Δ.vars := by
      intro b hb
      cases isFCube
      · rw [hdiam rfl] at hb; exact absurd hb (Finset.notMem_empty _)
      · exact (ihρ rfl ⟨b, hb⟩ b hb).2.1
    refine ⟨.snoc ihA.1 hnot hρfv ihA.2.1, ?_, ?_⟩
    · intro u hu
      simp only [Term.freeVars_var, Finset.mem_singleton] at hu
      subst hu
      simp
    · intro u hu
      simp [ihA.2.1 hu]
  | @pi Δ x ρ A B ς ς' _ _ _ ihB ihA =>
    obtain ⟨_, _, hρfv, _⟩ := ihB.1.snoc_inv
    refine ⟨ihA.1, ?_, by simp⟩
    intro u hu
    rw [Term.mem_freeVars_bind_iff] at hu
    rcases hu with ⟨a, ha, hua⟩ | huA | ⟨huB, hux⟩
    · exact hρfv a ha hua
    · exact ihA.2.1 huA
    · have := ihB.2.1 huB
      simp only [Context.vars_snoc, Finset.mem_insert] at this
      rcases this with rfl | hm
      · exact absurd rfl hux
      · exact hm
  | @lam Δ δ B' B ς _ _ ihB' ihPi =>
    obtain ⟨_, _, hρfv, htfv⟩ := ihB'.1.snoc_inv
    refine ⟨ihPi.1, ?_, ihPi.2.1⟩
    intro u hu
    rw [Term.mem_freeVars_bind_iff] at hu
    rcases hu with ⟨a, ha, hua⟩ | huT | ⟨huB', hux⟩
    · exact hρfv a ha hua
    · exact htfv huT
    · have := ihB'.2.1 huB'
      simp only [Context.vars_snoc, Finset.mem_insert] at this
      rcases this with rfl | hm
      · exact absurd rfl hux
      · exact hm
  | @app Δ x ρ F A C B _ _ _ ihF ihA =>
    refine ⟨ihF.1, ?_, ?_⟩
    · intro u hu
      simp only [Term.freeVars_app, Finset.mem_union] at hu
      rcases hu with huF | huA
      · exact ihF.2.1 huF
      · exact ihA.2.1 huA
    · intro u hu
      have hsub := Term.freeVars_subst_subset B x A hu
      simp only [Finset.mem_union, Finset.mem_erase] at hsub
      rcases hsub with ⟨hne, huB⟩ | huA
      · exact ihF.2.2 (Term.mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨huB, hne⟩)))
      · exact ihA.2.1 huA
  | conv _ _ _ _ ihA ihC =>
    exact ⟨ihA.1, ihA.2.1, ihC.2.1⟩

/-! ### The `NoBox` Syntactic Invariant -/

private def RawTerm.noBox : RawTerm → Bool
  | .sort .star => true
  | .sort .box => false
  | .var _ => true
  | .app A B => A.noBox && B.noBox
  | .bind _ _ ρ A B => ρ.all RawTerm.noBox && A.noBox && B.noBox

private lemma RawTerm.noBox_perm (π : VarPerm) (r : RawTerm) :
    (r.perm π).noBox = r.noBox := by
  induction r using RawTerm.recOn_strong with
  | hsort s => cases s <;> simp [RawTerm.perm_sort, RawTerm.noBox]
  | hvar v => simp [RawTerm.perm_var, RawTerm.noBox]
  | happ A B ihA ihB => simp [RawTerm.perm_app, RawTerm.noBox, ihA, ihB]
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [RawTerm.perm_bind, RawTerm.noBox, ihA, ihB, List.all_map]
    congr 2
    induction ρ with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.all_cons, Function.comp_apply, ihρ a List.mem_cons_self]
      rw [ihas fun c hc ↦ ihρ c (List.mem_cons_of_mem _ hc)]

private lemma RawTerm.noBox_alphaEq_aux :
    ∀ n : ℕ, ∀ r₁ r₂ : RawTerm, r₁.size ≤ n → AlphaEq r₁ r₂ → r₁.noBox = r₂.noBox := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r₁ r₂ hsz h
    cases h with
    | sort _ | var _ => rfl
    | @app A₁ A₂ B₁ B₂ hA hB =>
      simp only [RawTerm.size_app] at hsz
      simp only [RawTerm.noBox]
      rw [ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA,
        ih B₁.size (by omega) B₁ B₂ (Nat.le_refl _) hB]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L _ hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      have hAeq := ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hBeq := ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
        (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [RawTerm.swapVar_def, RawTerm.noBox_perm] at hBeq
      have hρeq : ρ₁.all RawTerm.noBox = ρ₂.all RawTerm.noBox := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro h1 c hc
          rcases alphaEqSub_iff.mp hρ₂ c hc with ⟨a, ha, hca⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          have hna := ih a.size hlt a c (Nat.le_refl _) hca.symm
          exact hna ▸ h1 a ha
        · intro h2 a ha
          rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨c, hc, hac⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          have hna := ih a.size hlt a c (Nat.le_refl _) hac
          exact hna.symm ▸ h2 c hc
      simp [RawTerm.noBox, hρeq, hAeq, hBeq]

private lemma RawTerm.noBox_alphaEq {r₁ r₂ : RawTerm} (h : AlphaEq r₁ r₂) :
    r₁.noBox = r₂.noBox :=
  RawTerm.noBox_alphaEq_aux r₁.size r₁ r₂ (Nat.le_refl _) h

/-- Predicate stating that the sort constant $\square$ does not occur anywhere inside a `Term`. -/
def Term.NoBox : Term → Prop :=
  Quotient.lift (fun r ↦ r.noBox = true) fun _ _ h ↦
    propext (by rw [RawTerm.noBox_alphaEq h])

@[simp]
lemma Term.noBox_sort_star : (Term.sort .star).NoBox := by
  rw [Term.NoBox, Term.sort_mk, Quotient.lift_mk]; simp [RawTerm.noBox]

@[simp]
lemma Term.not_noBox_sort_box : ¬ (Term.sort .box).NoBox := by
  rw [Term.NoBox, Term.sort_mk, Quotient.lift_mk]; simp [RawTerm.noBox]

@[simp]
lemma Term.noBox_var (v : Var) : (Term.var v).NoBox := by
  rw [Term.NoBox, Term.var_mk, Quotient.lift_mk]; simp [RawTerm.noBox]

@[simp]
lemma Term.noBox_app_iff {A B : Term} :
    (Term.app A B).NoBox ↔ A.NoBox ∧ B.NoBox := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [Term.NoBox]
    rw [Term.app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    simp [RawTerm.noBox]

private lemma exists_rawList' (ρ : Finset Term) :
    ∃ l : List RawTerm, ∀ t : Term, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
  classical
  induction ρ using Finset.induction_on with
  | empty => exact ⟨[], fun t ↦ by simp⟩
  | @insert u s _ ih =>
    obtain ⟨ru, hru⟩ := Quotient.exists_rep u
    rcases ih with ⟨ls, hls⟩
    refine ⟨ru :: ls, fun t ↦ ?_⟩
    simp only [Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (rfl | hts)
      · exact ⟨ru, Or.inl rfl, hru⟩
      · rcases (hls t).mp hts with ⟨a, ha, rfl⟩
        exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl hru
      · exact Or.inr ((hls _).mpr ⟨a, ha, rfl⟩)

@[simp]
lemma Term.noBox_bind_iff {b : Binder} {x : Var} {ρ : Finset Term} {A B : Term} :
    (Term.bind b x ρ A B).NoBox ↔ (∀ a ∈ ρ, a.NoBox) ∧ A.NoBox ∧ B.NoBox := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    obtain ⟨l, hl⟩ := exists_rawList' ρ
    have hlall : l.all RawTerm.noBox = true ↔ ∀ a ∈ ρ, a.NoBox := by
      rw [List.all_eq_true]
      constructor
      · intro h a ha
        rcases (hl a).mp ha with ⟨ra, hra, rfl⟩
        rw [Term.NoBox, Quotient.lift_mk]
        exact h ra hra
      · intro h ra hra
        have := h (Quotient.mk AlphaEq.setoid ra) ((hl _).mpr ⟨ra, hra, rfl⟩)
        rwa [Term.NoBox, Quotient.lift_mk] at this
    rw [← hlall, Term.bind_mk b x hl rA rB]
    simp only [Term.NoBox, Quotient.lift_mk, RawTerm.noBox, Bool.and_eq_true, and_assoc]

lemma Term.noBox_subst {M N : Term} (hM : M.NoBox) (hN : N.NoBox) (x : Var) :
    (M.subst x N).NoBox := by
  induction M using Term.recOn_fresh (insert x N.freeVars) with
  | hsort s =>
    cases s
    · simp
    · exact absurd hM Term.not_noBox_sort_box
  | hvar v =>
    rw [Term.subst_var]
    split_ifs
    · exact hN
    · simp
  | happ A B ihA ihB =>
    simp only [Term.noBox_app_iff] at hM
    simp only [Term.subst_app, Term.noBox_app_iff]
    exact ⟨ihA hM.1, ihB hM.2⟩
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    simp only [Term.noBox_bind_iff] at hM
    rw [Term.subst_bind b hyx hyN, Term.noBox_bind_iff]
    refine ⟨?_, ihA hM.2.1, ihB hM.2.2⟩
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    exact ihρ a ha (hM.1 a ha)

lemma Term.noBox_betaStep {M N : Term} (hM : M.NoBox) (h : Term.BetaStep M N) : N.NoBox := by
  induction h with
  | beta x ρ A B C =>
    simp only [Term.noBox_app_iff, Term.noBox_bind_iff] at hM
    exact Term.noBox_subst hM.1.2.2 hM.2 x
  | appL B _ ih =>
    simp only [Term.noBox_app_iff] at hM ⊢
    exact ⟨ih hM.1, hM.2⟩
  | appR A _ ih =>
    simp only [Term.noBox_app_iff] at hM ⊢
    exact ⟨hM.1, ih hM.2⟩
  | @bindRestrErase b x ρ a a' A B ha _ ih =>
    simp only [Term.noBox_bind_iff] at hM ⊢
    refine ⟨fun t ht ↦ ?_, hM.2⟩
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ih (hM.1 a ha)
    · exact hM.1 t (Finset.mem_erase.mp ht').2
  | bindType b x ρ B _ ih =>
    simp only [Term.noBox_bind_iff] at hM ⊢
    exact ⟨hM.1, ih hM.2.1, hM.2.2⟩
  | bindBody b x ρ A _ ih =>
    simp only [Term.noBox_bind_iff] at hM ⊢
    exact ⟨hM.1, hM.2.1, ih hM.2.2⟩

lemma Term.noBox_multiBeta {M N : Term} (hM : M.NoBox) (h : Term.MultiBeta M N) : N.NoBox := by
  induction h with
  | refl => exact hM
  | tail _ hstep ih => exact Term.noBox_betaStep ih hstep

private lemma Term.noBox_parStep {M N : Term} (hM : M.NoBox) (h : Term.ParStep M N) :
    N.NoBox := by
  have hall := Term.parStep_and_restr_rec
    (motive₁ := fun A B ↦ A.NoBox → B.NoBox)
    (motive₂ := fun ρ ρ' ↦ (∀ a ∈ ρ, a.NoBox) → ∀ b ∈ ρ', b.NoBox)
    (fun _ h ↦ h)
    (fun _ h ↦ h)
    (fun _ _ ihA ihB hAB ↦ by
      simp only [Term.noBox_app_iff] at hAB ⊢
      exact ⟨ihA hAB.1, ihB hAB.2⟩)
    (fun _ _ _ _ _ ihρ ihA ihB hbind ↦ by
      simp only [Term.noBox_bind_iff] at hbind ⊢
      exact ⟨ihρ hbind.1, ihA hbind.2.1, ihB hbind.2.2⟩)
    (fun x _ _ _ _ ihB ihC hred ↦ by
      simp only [Term.noBox_app_iff, Term.noBox_bind_iff] at hred
      exact Term.noBox_subst (ihB hred.1.2.2) (ihC hred.2) x)
    (fun _ _ hb ↦ absurd hb (Finset.notMem_empty _))
    (fun _ _ iha ihρ hρ b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact iha (hρ _ (Finset.mem_insert_self _ _))
      · exact ihρ (fun c hc ↦ hρ c (Finset.mem_insert_of_mem hc)) b hb')
  exact hall.1 h hM

private lemma Term.noBox_parMulti {M N : Term} (hM : M.NoBox) (h : Term.ParMulti M N) :
    N.NoBox := by
  induction h with
  | refl => exact hM
  | tail _ hstep ih => exact Term.noBox_parStep ih hstep

lemma Term.multiBeta_sort_inv {s : CubeSort} {N : Term} (h : Term.MultiBeta (Term.sort s) N) :
    N = Term.sort s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    have aux : ∀ A B : Term, Term.BetaStep A B → A = Term.sort s → False := by
      intro A B hs hA
      cases hs with
      | beta _ _ _ _ _ | appL _ _ | appR _ _ => exact absurd hA.symm (Term.sort_ne_app _ _ _)
      | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
        exact absurd hA.symm (Term.sort_ne_bind _ _ _ _ _ _)
    exact absurd rfl fun h0 ↦ aux (Term.sort s) _ hstep h0

/-- Predicate asserting that no $\square$ constant appears in a typing context. -/
def Context.NoBox (Δ : Context) : Prop :=
  ∀ δ ∈ Δ, (∀ b ∈ δ.restr, b.NoBox) ∧ δ.type.NoBox

/-- Predicate asserting that no $\square$ constant appears in a restriction context. -/
def RContext.NoBox (Γ : RContext) : Prop :=
  ∀ γ ∈ Γ, ∀ b ∈ γ.restr, b.NoBox

lemma Context.NoBox.rdec {Δ : Context} (h : Context.NoBox Δ) : RContext.NoBox (rdec Δ) := by
  induction Δ with
  | nil =>
    intro _ hm
    rw [rdec_nil] at hm
    cases hm
  | cons δ Δ ih =>
    have hΔ : Context.NoBox Δ := fun δ' hmem ↦ h δ' (List.mem_cons_of_mem _ hmem)
    by_cases hne : δ.restr.Nonempty
    · rw [rdec_cons_nonempty hne]
      intro γ hmem b hb
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact (h δ List.mem_cons_self).1 b hb
      · exact ih hΔ γ hrest b hb
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [rdec_cons_empty he]
      exact ih hΔ

lemma RContext.NoBox.subst {Γ : RContext} (h : RContext.NoBox Γ) {x : Var} {a : Term}
    (ha : a.NoBox) : RContext.NoBox (RContext.subst Γ x a) := by
  intro γ hmem b hb
  rw [RContext.subst_def] at hmem
  rcases List.mem_map.mp hmem with ⟨γ₀, hγ₀, rfl⟩
  simp only [RDecl.subst_restr, Restriction.mem_subst_iff] at hb
  rcases hb with ⟨b₀, hb₀, rfl⟩
  exact Term.noBox_subst (h γ₀ hγ₀ b₀ hb₀) ha x

theorem HasType.noBox {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) :
    Context.NoBox Δ ∧ A.NoBox ∧ (B = Term.sort .box ∨ B.NoBox) := by
  induction h with
  | ax => exact ⟨fun _ hm ↦ (by cases hm), Term.noBox_sort_star, Or.inl rfl⟩
  | weak _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ih₂.2.2⟩
  | @start Δ x ρ A _ _ _ hdiam ihA ihρ =>
    have hρnb : ∀ b ∈ ρ, b.NoBox := by
      intro b hb
      cases isFCube
      · rw [hdiam rfl] at hb; exact absurd hb (Finset.notMem_empty _)
      · exact (ihρ rfl ⟨b, hb⟩ b hb).2.1
    refine ⟨fun δ hm ↦ ?_, Term.noBox_var x, Or.inr ihA.2.1⟩
    simp only [Context.snoc_eq_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with hmem | rfl
    · exact ihA.1 δ hmem
    · exact ⟨hρnb, ihA.2.1⟩
  | @pi Δ x ρ A B ς ς' _ _ _ ihB ihA =>
    have hδ := ihB.1 ⟨x, ρ, A⟩ (by simp)
    refine ⟨ihA.1, ?_, ?_⟩
    · simp only [Term.noBox_bind_iff]
      exact ⟨hδ.1, ihA.2.1, ihB.2.1⟩
    · cases ς
      · exact Or.inr Term.noBox_sort_star
      · exact Or.inl rfl
  | @lam Δ δ B' B ς _ _ ihB' ihPi =>
    have hδ := ihB'.1 δ (by simp)
    refine ⟨ihPi.1, ?_, Or.inr ihPi.2.1⟩
    simp only [Term.noBox_bind_iff]
    exact ⟨hδ.1, hδ.2, ihB'.2.1⟩
  | @app Δ x ρ F A C B _ _ _ ihF ihA =>
    rcases ihF.2.2 with heq | hPi
    · exact absurd heq (Term.sort_ne_bind _ _ _ _ _ _).symm
    · simp only [Term.noBox_bind_iff] at hPi
      exact ⟨ihF.1, Term.noBox_app_iff.mpr ⟨ihF.2.1, ihA.2.1⟩,
        Or.inr (Term.noBox_subst hPi.2.2 ihA.2.1 x)⟩
  | @conv Δ A B C ς _ _ _ _ ihA ihC =>
    cases ς
    · exact ⟨ihA.1, ihA.2.1, Or.inr ihC.2.1⟩
    · exact ⟨ihA.1, ihA.2.1, Or.inr ihC.2.1⟩

lemma RestrSat.not_box_left {Γ : RContext} {B : Term} {ρ : Restriction}
    (hΓ : RContext.NoBox Γ) (hρ : ∀ c ∈ ρ, c.NoBox)
    (hsat : RestrSat Γ B ρ) : B ≠ Term.sort .box := by
  intro hB
  subst hB
  have aux : ∀ n (Γ : RContext) {ρ : Restriction}, Γ.length ≤ n →
      RContext.NoBox Γ → (∀ c ∈ ρ, c.NoBox) → RestrSat Γ (Term.sort .box) ρ → False := by
    intro n
    induction n with
    | zero =>
      intro Γ ρ hlen _ hρ hsat
      cases Γ with
      | nil =>
        rcases restrSat_nil_iff.mp hsat with ⟨c, hc, hconv⟩
        rcases Term.betaConv_iff_joinable_parStep.mp hconv with ⟨K, hK₁, hK₂⟩
        have hKeq := Term.parMulti_sort_inv hK₁
        subst hKeq
        exact Term.not_noBox_sort_box (Term.noBox_parMulti (hρ c hc) hK₂)
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro Γ ρ hlen hΓ hρ hsat
      cases Γ with
      | nil =>
        rcases restrSat_nil_iff.mp hsat with ⟨c, hc, hconv⟩
        rcases Term.betaConv_iff_joinable_parStep.mp hconv with ⟨K, hK₁, hK₂⟩
        have hKeq := Term.parMulti_sort_inv hK₁
        subst hKeq
        exact Term.not_noBox_sort_box (Term.noBox_parMulti (hρ c hc) hK₂)
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp hsat with ⟨_, hsub⟩
        obtain ⟨a, ha⟩ := γ.nonempty
        have ha_nb : a.NoBox := hΓ γ List.mem_cons_self a ha
        have hsat' := hsub a ha
        rw [Term.subst_sort] at hsat'
        have hΓ' : RContext.NoBox Γ := fun γ' hγ' b hb ↦ hΓ γ' (List.mem_cons_of_mem _ hγ') b hb
        have hlen' : (RContext.subst Γ γ.var a).length ≤ n := by
          rw [RContext.subst_def, List.length_map]
          simp only [List.length_cons] at hlen
          omega
        refine ih (RContext.subst Γ γ.var a) hlen' (hΓ'.subst ha_nb) (fun c' hc' ↦ ?_) hsat'
        rcases Restriction.mem_subst_iff.mp hc' with ⟨c, hc, rfl⟩
        exact Term.noBox_subst (hρ c hc) ha_nb γ.var
  exact aux Γ.length Γ (Nat.le_refl _) hΓ hρ hsat

lemma RestrSat.not_box_right {Γ : RContext} {C : Term}
    (hΓ : RContext.NoBox Γ) (hC : C.NoBox) : ¬ RestrSat Γ (Term.sort .box) {C} :=
  fun h ↦ RestrSat.not_box_left hΓ
    (fun c hc ↦ by simp only [Finset.mem_singleton] at hc; exact hc ▸ hC) h rfl

end

end Papers.arxiv_2405_00440
