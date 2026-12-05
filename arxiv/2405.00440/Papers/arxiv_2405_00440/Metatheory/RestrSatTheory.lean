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

public import Papers.arxiv_2405_00440.Metatheory.PermAndScope

import Mathlib.Data.Nat.Notation

/-!
# Metatheory of `RestrSat`: Equivalence, Weakening, and Substitution

This module develops the structural metatheory of restriction satisfaction `RestrSat` (Figure
`fig:restrsat`): monotonicity, $\beta$-conversion invariance across terms, restrictions, and
restriction contexts, reflexivity, symmetry, transitivity, sort rigidity, middle weakening
(`RestrSat.weak_middle`), and substitution (`RestrSat.subst_no_x`, `RestrSat.subst_at_x`).

## Main declarations

- `Papers.arxiv_2405_00440.RestrSat.mono`, `Papers.arxiv_2405_00440.RestrSat.of_betaConv_left`,
  `Papers.arxiv_2405_00440.RestrSat.of_ctx_betaStep`: monotonicity and $\beta$-conversion
  invariance of `RestrSat`.
- `Papers.arxiv_2405_00440.RestrSat.refl_rdec`, `Papers.arxiv_2405_00440.RestrSat.symm`,
  `Papers.arxiv_2405_00440.RestrSat.trans`, `Papers.arxiv_2405_00440.RestrSat.sort_eq`:
  reflexivity, symmetry, transitivity, and sort rigidity.
- `Papers.arxiv_2405_00440.RestrSat.weak_middle`,
  `Papers.arxiv_2405_00440.RestrSat.weak_snoc`,
  `Papers.arxiv_2405_00440.RestrSat.subst_no_x`,
  `Papers.arxiv_2405_00440.RestrSat.subst_at_x`: weakening and substitution for `RestrSat`.

## Source correspondence

Supports the PTS metatheory used in `main.tex` (Section 3,
Figure `fig:restrsat`, Figure `newsimplifiedtypes`, and Section 4).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### $\beta$-Conversion Invariance and Equivalence Properties of `RestrSat` -/

lemma restrBetaStep_betaConv_mem {ρ₁ ρ₂ : Restriction} (h : Term.RestrBetaStep ρ₁ ρ₂) :
    (∀ a ∈ ρ₁, ∃ b ∈ ρ₂, Term.BetaConv a b) ∧
      (∀ b ∈ ρ₂, ∃ a ∈ ρ₁, Term.BetaConv b a) := by
  classical
  cases h with
  | @eraseInsert a a' ha hs =>
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hxa : x = a
      · subst hxa; exact ⟨a', Finset.mem_insert_self _ _, .rel _ _ hs⟩
      · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hx⟩), .refl _⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨a, ha, .symm _ _ (.rel _ _ hs)⟩
      · exact ⟨y, (Finset.mem_erase.mp hy').2, .refl _⟩

lemma restrMultiBeta_betaConv_mem {ρ₁ ρ₂ : Restriction} (h : Term.RestrMultiBeta ρ₁ ρ₂) :
    (∀ a ∈ ρ₁, ∃ b ∈ ρ₂, Term.BetaConv a b) ∧
      (∀ b ∈ ρ₂, ∃ a ∈ ρ₁, Term.BetaConv b a) := by
  induction h with
  | refl => exact ⟨fun a ha ↦ ⟨a, ha, .refl _⟩, fun b hb ↦ ⟨b, hb, .refl _⟩⟩
  | tail _ hstep ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨s1, s2⟩ := restrBetaStep_betaConv_mem hstep
    refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
    · rcases h1 a ha with ⟨b, hb, hab⟩
      rcases s1 b hb with ⟨c, hc, hbc⟩
      exact ⟨c, hc, .trans _ _ _ hab hbc⟩
    · rcases s2 c hc with ⟨b, hb, hcb⟩
      rcases h2 b hb with ⟨a, ha, hba⟩
      exact ⟨a, ha, .trans _ _ _ hcb hba⟩

lemma restrMultiBeta_nonempty_iff {ρ₁ ρ₂ : Restriction} (h : Term.RestrMultiBeta ρ₁ ρ₂) :
    ρ₁.Nonempty ↔ ρ₂.Nonempty := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ⟨fun _ ↦ restrBetaStep_nonempty hstep, fun _ ↦ ?_⟩
    cases hstep with
    | eraseInsert ha _ => exact ⟨_, ha⟩

private lemma vars_eq_of_forall₂_var {Γ₁ Γ₂ : RContext}
    (h : List.Forall₂ (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var) Γ₁ Γ₂) :
    Γ₁.vars = Γ₂.vars := by
  induction h with
  | nil => rfl
  | cons hv _ ih =>
    simp only [RContext.vars_cons, hv, ih]

private lemma rcontext_betaRel_subst {Γ₁ Γ₂ : RContext}
    (hΓ : List.Forall₂
      (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ b ∈ γ₂.restr, ∃ a ∈ γ₁.restr, Term.BetaConv a b)
      Γ₁ Γ₂)
    {x : Var} {a b : Term} (hab : Term.BetaConv a b) :
    List.Forall₂
      (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ v ∈ γ₂.restr, ∃ u ∈ γ₁.restr, Term.BetaConv u v)
      (RContext.subst Γ₁ x a) (RContext.subst Γ₂ x b) := by
  induction hΓ with
  | nil => simp
  | cons h0 _ ih =>
    simp only [RContext.subst_cons, List.forall₂_cons]
    refine ⟨⟨by simp [h0.1], fun v hv ↦ ?_⟩, ih⟩
    rw [RDecl.subst_restr] at hv
    rcases Restriction.mem_subst_iff.mp hv with ⟨v₀, hv₀, rfl⟩
    rcases h0.2 v₀ hv₀ with ⟨u₀, hu₀, huv⟩
    exact ⟨u₀.subst x a,
      (by rw [RDecl.subst_restr]; exact Restriction.mem_subst_iff.mpr ⟨u₀, hu₀, rfl⟩),
      Term.betaConv_subst x huv hab⟩

lemma RestrSat.of_betaRel {Γ₁ Γ₂ : RContext} {B₁ B₂ : Term} {ρ₁ ρ₂ : Restriction}
    (hΓ : List.Forall₂
      (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ b ∈ γ₂.restr, ∃ a ∈ γ₁.restr, Term.BetaConv a b)
      Γ₁ Γ₂)
    (hB : Term.BetaConv B₁ B₂)
    (hρ : ∀ a ∈ ρ₁, ∃ b ∈ ρ₂, Term.BetaConv a b)
    (hsat : RestrSat Γ₁ B₁ ρ₁) :
    RestrSat Γ₂ B₂ ρ₂ := by
  have aux : ∀ n : ℕ, ∀ Γ₁ Γ₂ : RContext, ∀ B₁ B₂ : Term, ∀ ρ₁ ρ₂ : Restriction,
      Γ₁.length = n →
      List.Forall₂
        (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ b ∈ γ₂.restr, ∃ a ∈ γ₁.restr, Term.BetaConv a b)
        Γ₁ Γ₂ →
      Term.BetaConv B₁ B₂ → (∀ a ∈ ρ₁, ∃ b ∈ ρ₂, Term.BetaConv a b) →
      RestrSat Γ₁ B₁ ρ₁ → RestrSat Γ₂ B₂ ρ₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ₁ Γ₂ B₁ B₂ ρ₁ ρ₂ hlen hΓ hB hρ hsat
      cases hΓ with
      | nil =>
        rcases restrSat_nil_iff.mp hsat with ⟨a, ha, hBa⟩
        rcases hρ a ha with ⟨b, hb, hab⟩
        exact .ref hb (.trans _ _ _ (.symm _ _ hB) (.trans _ _ _ hBa hab))
      | @cons γ₁ γ₂ Γ₁ Γ₂ h0 hrest =>
        rcases restrSat_cons_iff.mp hsat with ⟨hnot, hsub⟩
        have hvars := vars_eq_of_forall₂_var (hrest.imp fun _ _ h ↦ h.1)
        refine .ctR (by rw [← h0.1, ← hvars]; exact hnot) fun b hb ↦ ?_
        rcases h0.2 b hb with ⟨a, ha, hab⟩
        have hlt : (RContext.subst Γ₁ γ₁.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]
          simp
        rw [← h0.1]
        refine ih _ hlt (RContext.subst Γ₁ γ₁.var a) (RContext.subst Γ₂ γ₁.var b)
          (B₁.subst γ₁.var a) (B₂.subst γ₁.var b)
          (Restriction.subst ρ₁ γ₁.var a) (Restriction.subst ρ₂ γ₁.var b) rfl
          (rcontext_betaRel_subst hrest hab) (Term.betaConv_subst γ₁.var hB hab)
          (fun u hu ↦ ?_) (hsub a ha)
        rcases Restriction.mem_subst_iff.mp hu with ⟨u₀, hu₀, rfl⟩
        rcases hρ u₀ hu₀ with ⟨v₀, hv₀, huv⟩
        exact ⟨v₀.subst γ₁.var b, Restriction.mem_subst_iff.mpr ⟨v₀, hv₀, rfl⟩,
          Term.betaConv_subst γ₁.var huv hab⟩
  exact aux Γ₁.length Γ₁ Γ₂ B₁ B₂ ρ₁ ρ₂ rfl hΓ hB hρ hsat

private lemma forall₂_refl_rctx (Γ : RContext) :
    List.Forall₂
      (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ b ∈ γ₂.restr, ∃ a ∈ γ₁.restr, Term.BetaConv a b)
      Γ Γ :=
  List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ ⟨rfl, fun b hb ↦ ⟨b, hb, .refl _⟩⟩⟩

lemma RestrSat.mono {Γ : RContext} {B : Term} {ρ₁ ρ₂ : Restriction} (hsub : ρ₁ ⊆ ρ₂)
    (h : RestrSat Γ B ρ₁) : RestrSat Γ B ρ₂ :=
  h.of_betaRel (forall₂_refl_rctx Γ) (.refl _) (fun a ha ↦ ⟨a, hsub ha, .refl _⟩)

lemma RestrSat.of_betaConv_left {Γ : RContext} {B₁ B₂ : Term} {ρ : Restriction}
    (hconv : Term.BetaConv B₁ B₂) (h : RestrSat Γ B₁ ρ) : RestrSat Γ B₂ ρ :=
  h.of_betaRel (forall₂_refl_rctx Γ) hconv (fun a ha ↦ ⟨a, ha, .refl _⟩)

lemma RestrSat.betaConv_left_iff {Γ : RContext} {B₁ B₂ : Term} {ρ : Restriction}
    (hconv : Term.BetaConv B₁ B₂) : RestrSat Γ B₁ ρ ↔ RestrSat Γ B₂ ρ :=
  ⟨of_betaConv_left hconv, of_betaConv_left (.symm _ _ hconv)⟩

lemma RestrSat.of_rctx_betaStep {Γ₁ Γ₂ : RContext} {B : Term} {ρ : Restriction}
    (hstep : RContext.BetaStep Γ₁ Γ₂) (h : RestrSat Γ₁ B ρ) : RestrSat Γ₂ B ρ := by
  have hrel : List.Forall₂
      (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ b ∈ γ₂.restr, ∃ a ∈ γ₁.restr, Term.BetaConv a b)
      Γ₁ Γ₂ := by
    clear h
    induction hstep with
    | head _ hγ =>
      cases hγ with
      | restr x _ _ hrs =>
        refine List.Forall₂.cons ⟨rfl, fun b hb ↦ ?_⟩ (forall₂_refl_rctx _)
        rcases (restrBetaStep_betaConv_mem hrs).2 b hb with ⟨a, ha, hba⟩
        exact ⟨a, ha, .symm _ _ hba⟩
    | tail _ _ ih =>
      exact List.Forall₂.cons ⟨rfl, fun b hb ↦ ⟨b, hb, .refl _⟩⟩ ih
  exact h.of_betaRel hrel (.refl _) (fun a ha ↦ ⟨a, ha, .refl _⟩)

lemma RestrSat.of_rctx_betaStep_rev {Γ₁ Γ₂ : RContext} {B : Term} {ρ : Restriction}
    (hstep : RContext.BetaStep Γ₁ Γ₂) (h : RestrSat Γ₂ B ρ) : RestrSat Γ₁ B ρ := by
  have hrel : List.Forall₂
      (fun γ₁ γ₂ ↦ γ₁.var = γ₂.var ∧ ∀ b ∈ γ₂.restr, ∃ a ∈ γ₁.restr, Term.BetaConv a b)
      Γ₂ Γ₁ := by
    clear h
    induction hstep with
    | head _ hγ =>
      cases hγ with
      | restr x _ _ hrs =>
        refine List.Forall₂.cons ⟨rfl, fun a ha ↦ ?_⟩ (forall₂_refl_rctx _)
        rcases (restrBetaStep_betaConv_mem hrs).1 a ha with ⟨b, hb, hab⟩
        exact ⟨b, hb, .symm _ _ hab⟩
    | tail _ _ ih =>
      exact List.Forall₂.cons ⟨rfl, fun b hb ↦ ⟨b, hb, .refl _⟩⟩ ih
  exact h.of_betaRel hrel (.refl _) (fun a ha ↦ ⟨a, ha, .refl _⟩)

lemma RestrSat.rctx_betaConv_iff {Γ₁ Γ₂ : RContext} {B : Term} {ρ : Restriction}
    (hconv : RContext.BetaConv Γ₁ Γ₂) : RestrSat Γ₁ B ρ ↔ RestrSat Γ₂ B ρ := by
  induction hconv with
  | rel _ _ hstep => exact ⟨of_rctx_betaStep hstep, of_rctx_betaStep_rev hstep⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma rdec_betaStep {Δ₁ Δ₂ : Context} (hstep : Context.BetaStep Δ₁ Δ₂) :
    rdec Δ₁ = rdec Δ₂ ∨ RContext.BetaStep (rdec Δ₁) (rdec Δ₂) := by
  induction hstep with
  | @head δ₁ δ₂ Δ hδ =>
    cases hδ with
    | @restr x ρ ρ' A hrs =>
      by_cases hne₁ : ρ.Nonempty
      · have hne₂ : ρ'.Nonempty := restrBetaStep_nonempty hrs
        rw [rdec_cons_nonempty (δ := ⟨x, ρ, A⟩) hne₁, rdec_cons_nonempty (δ := ⟨x, ρ', A⟩) hne₂]
        exact Or.inr (.head _ (.restr x hne₁ hne₂ hrs))
      · exfalso
        cases hrs with
        | eraseInsert ha _ => exact hne₁ ⟨_, ha⟩
    | type x ρ hA =>
      by_cases hne : ρ.Nonempty
      · rw [rdec_cons_nonempty (δ := ⟨x, ρ, _⟩) hne, rdec_cons_nonempty (δ := ⟨x, ρ, _⟩) hne]
        exact Or.inl rfl
      · have he : ρ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [rdec_cons_empty (δ := ⟨x, ρ, _⟩) he, rdec_cons_empty (δ := ⟨x, ρ, _⟩) he]
        exact Or.inl rfl
  | @tail δ Δ₁ Δ₂ _ ih =>
    by_cases hne : δ.restr.Nonempty
    · rw [rdec_cons_nonempty hne, rdec_cons_nonempty hne]
      rcases ih with heq | hs
      · exact Or.inl (by rw [heq])
      · exact Or.inr (.tail _ hs)
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [rdec_cons_empty he, rdec_cons_empty he]
      exact ih

lemma RestrSat.of_ctx_betaStep {Δ₁ Δ₂ : Context} {B : Term} {ρ : Restriction}
    (hstep : Context.BetaStep Δ₁ Δ₂) (h : RestrSat (rdec Δ₁) B ρ) :
    RestrSat (rdec Δ₂) B ρ := by
  rcases rdec_betaStep hstep with heq | hrs
  · rwa [← heq]
  · exact h.of_rctx_betaStep hrs

private lemma notMem_vars_of_notMem_map {x : Var} {Γ : RContext}
    (h : x ∉ Γ.map RDecl.var) : x ∉ RContext.vars Γ := by
  induction Γ with
  | nil => simp
  | cons γ Γ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [RContext.vars_cons, Finset.mem_insert, not_or]
    exact ⟨h.1, ih h.2⟩

private lemma mem_vars_of_mem_map_rdecl {x : Var} {Γ : RContext}
    (h : x ∈ Γ.map RDecl.var) : x ∈ RContext.vars Γ := by
  induction Γ with
  | nil => cases h
  | cons γ Γ ih =>
    simp only [List.map_cons, List.mem_cons] at h
    simp only [RContext.vars_cons, Finset.mem_insert]
    rcases h with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ih hx)

lemma RestrSat.refl_of_nodup {Γ : RContext} (hnodup : (Γ.map RDecl.var).Nodup) (B : Term) :
    RestrSat Γ B {B} := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ B : Term, Γ.length = n →
      (Γ.map RDecl.var).Nodup → RestrSat Γ B {B} := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ B hlen hnd
      cases Γ with
      | nil => exact .ref (Finset.mem_singleton_self B) (.refl B)
      | cons γ Γ =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        refine .ctR (notMem_vars_of_notMem_map hnd.1) fun a _ ↦ ?_
        rw [Restriction.subst_def, Finset.image_singleton]
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]
          simp
        refine ih _ hlt _ (B.subst γ.var a) rfl ?_
        rw [RContext.subst_def, List.map_map]
        simpa [Function.comp_def] using hnd.2
  exact aux Γ.length Γ B rfl hnodup

lemma rdec_nodup_of_wellScoped {Δ : Context} (hws : Context.WellScoped Δ) :
    ((rdec Δ).map RDecl.var).Nodup := by
  induction Δ using List.reverseRecOn with
  | nil => simp
  | append_singleton Δ δ ih =>
    rw [← Context.snoc_eq_append] at hws
    obtain ⟨hws', hnot, _, _⟩ := hws.snoc_inv
    have ih' := ih hws'
    by_cases hne : δ.restr.Nonempty
    · rw [rdec_append, rdec_cons_nonempty hne, rdec_nil, List.map_append, List.map_cons,
        List.map_nil, List.nodup_append]
      refine ⟨ih', List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      subst hxy
      exact hnot (vars_rdec_subset Δ (mem_vars_of_mem_map_rdecl hx))
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [rdec_append, rdec_cons_empty he, rdec_nil, List.append_nil]
      exact ih'

lemma RestrSat.refl_rdec {Δ : Context} (hws : Context.WellScoped Δ) (B : Term) :
    RestrSat (rdec Δ) B {B} :=
  RestrSat.refl_of_nodup (rdec_nodup_of_wellScoped hws) B

lemma RestrSat.symm {Γ : RContext} {B C : Term} (h : RestrSat Γ B {C}) :
    RestrSat Γ C {B} := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ B C : Term, Γ.length = n →
      RestrSat Γ B {C} → RestrSat Γ C {B} := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ B C hlen h
      cases Γ with
      | nil => exact restrSat_nil_singleton_iff.mpr (.symm _ _ (restrSat_nil_singleton_iff.mp h))
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp h with ⟨hnot, hsub⟩
        refine .ctR hnot fun a ha ↦ ?_
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        have h1 := hsub a ha
        rw [Restriction.subst_def, Finset.image_singleton] at h1 ⊢
        exact ih _ hlt _ _ _ rfl h1
  exact aux Γ.length Γ B C rfl h

lemma RestrSat.trans_restr {Γ : RContext} {A B : Term} {ρ : Restriction}
    (h₁ : RestrSat Γ A {B}) (h₂ : RestrSat Γ B ρ) : RestrSat Γ A ρ := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ A B : Term, ∀ ρ : Restriction, Γ.length = n →
      RestrSat Γ A {B} → RestrSat Γ B ρ → RestrSat Γ A ρ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ A B ρ hlen h₁ h₂
      cases Γ with
      | nil =>
        have hAB := restrSat_nil_singleton_iff.mp h₁
        rcases restrSat_nil_iff.mp h₂ with ⟨c, hc, hBc⟩
        exact .ref hc (.trans _ _ _ hAB hBc)
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp h₁ with ⟨hnot, hsub₁⟩
        rcases restrSat_cons_iff.mp h₂ with ⟨_, hsub₂⟩
        refine .ctR hnot fun a ha ↦ ?_
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        have ha₁ := hsub₁ a ha
        rw [Restriction.subst_def, Finset.image_singleton] at ha₁
        exact ih _ hlt _ _ _ _ rfl ha₁ (hsub₂ a ha)
  exact aux Γ.length Γ A B ρ rfl h₁ h₂

lemma RestrSat.trans {Γ : RContext} {A B C : Term}
    (h₁ : RestrSat Γ A {B}) (h₂ : RestrSat Γ B {C}) : RestrSat Γ A {C} :=
  h₁.trans_restr h₂

lemma RestrSat.sort_eq {Γ : RContext} {ς₁ ς₂ : CubeSort}
    (h : RestrSat Γ (Term.sort ς₁) {Term.sort ς₂}) : ς₁ = ς₂ := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, Γ.length = n →
      RestrSat Γ (Term.sort ς₁) {Term.sort ς₂} → ς₁ = ς₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ hlen h
      cases Γ with
      | nil =>
        have hconv := restrSat_nil_singleton_iff.mp h
        rcases Term.betaConv_iff_joinable_parStep.mp hconv with ⟨K, hK₁, hK₂⟩
        exact Term.sort_inj.mp
          ((Term.parMulti_sort_inv hK₁).symm.trans (Term.parMulti_sort_inv hK₂))
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp h with ⟨_, hsub⟩
        obtain ⟨a, ha⟩ := γ.nonempty
        have h' := hsub a ha
        rw [Term.subst_sort, Restriction.subst_def, Finset.image_singleton, Term.subst_sort] at h'
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        exact ih _ hlt _ rfl h'
  exact aux Γ.length Γ rfl h

/-! ### Weakening and Substitution for `RestrSat` -/

lemma RContext.subst_of_notMem_freeVars {Γ : RContext} {x : Var}
    (hx : ∀ γ ∈ Γ, ∀ a ∈ γ.restr, x ∉ a.freeVars) (N : Term) :
    RContext.subst Γ x N = Γ := by
  induction Γ with
  | nil => simp
  | cons γ Γ ih =>
    rw [RContext.subst_cons, ih (fun γ' hγ' a ha ↦ hx γ' (List.mem_cons_of_mem _ hγ') a ha)]
    congr 1
    exact RDecl.ext (RDecl.subst_var γ x N)
      (by rw [RDecl.subst_restr, Restriction.subst_of_notMem_freeVars (hx γ List.mem_cons_self) N])

private lemma notMem_freeVars_subst_of_notMem {y x : Var} {M a : Term}
    (hM : y ∉ M.freeVars) (ha : y ∉ a.freeVars) : y ∉ (M.subst x a).freeVars := by
  intro hm
  rcases Finset.mem_union.mp (Term.freeVars_subst_subset M x a hm) with h1 | h2
  · exact hM (Finset.mem_of_mem_erase h1)
  · exact ha h2

theorem RestrSat.weak_middle {Γ₁ Γ₂ : RContext} {γ : RDecl} {B : Term} {ρ : Restriction}
    (h : RestrSat (Γ₁ ++ Γ₂) B ρ)
    (hnot₁ : γ.var ∉ Γ₁.vars) (hnot₂ : γ.var ∉ Γ₂.vars)
    (hγ₁ : ∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, γ.var ∉ a.freeVars)
    (hγ₂ : ∀ γ₂ ∈ Γ₂, ∀ a ∈ γ₂.restr, γ.var ∉ a.freeVars)
    (hB : γ.var ∉ B.freeVars) (hρ : ∀ c ∈ ρ, γ.var ∉ c.freeVars) :
    RestrSat (Γ₁ ++ γ :: Γ₂) B ρ := by
  have aux : ∀ n : ℕ, ∀ Γ₁ Γ₂ : RContext, ∀ γ : RDecl, ∀ B : Term, ∀ ρ : Restriction,
      Γ₁.length = n → RestrSat (Γ₁ ++ Γ₂) B ρ →
      γ.var ∉ Γ₁.vars → γ.var ∉ Γ₂.vars →
      (∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, γ.var ∉ a.freeVars) →
      (∀ γ₂ ∈ Γ₂, ∀ a ∈ γ₂.restr, γ.var ∉ a.freeVars) →
      γ.var ∉ B.freeVars → (∀ c ∈ ρ, γ.var ∉ c.freeVars) →
      RestrSat (Γ₁ ++ γ :: Γ₂) B ρ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ₁ Γ₂ γ B ρ hlen h hnot₁ hnot₂ hγ₁ hγ₂ hB hρ
      cases Γ₁ with
      | nil =>
        simp only [List.nil_append] at h ⊢
        refine .ctR hnot₂ fun a _ ↦ ?_
        rw [RContext.subst_of_notMem_freeVars hγ₂, Term.subst_of_notMem_freeVars hB,
          Restriction.subst_of_notMem_freeVars hρ]
        exact h
      | cons γ₁ Γ₁ =>
        simp only [List.cons_append] at h ⊢
        rcases restrSat_cons_iff.mp h with ⟨hnot, hsub⟩
        have hne : γ₁.var ≠ γ.var := fun heq ↦ hnot₁ (by simp [heq])
        refine .ctR ?_ fun a ha ↦ ?_
        · simp only [RContext.vars_append, RContext.vars_cons, Finset.mem_union,
            Finset.mem_insert, not_or] at hnot ⊢
          exact ⟨hnot.1, hne, hnot.2⟩
        · have ha_fv : γ.var ∉ a.freeVars := hγ₁ γ₁ List.mem_cons_self a ha
          have hsub_a := hsub a ha
          rw [RContext.subst_append] at hsub_a
          rw [RContext.subst_append, RContext.subst_cons]
          have hlt : (RContext.subst Γ₁ γ₁.var a).length < n := by
            rw [RContext.subst_def, List.length_map, ← hlen]; simp
          refine ih _ hlt (RContext.subst Γ₁ γ₁.var a) (RContext.subst Γ₂ γ₁.var a)
            (γ.subst γ₁.var a) (B.subst γ₁.var a) (Restriction.subst ρ γ₁.var a)
            rfl hsub_a ?_ ?_ ?_ ?_ ?_ ?_
          · simpa only [RDecl.subst_var, RContext.vars_subst] using
              fun hm ↦ hnot₁ (by simp only [RContext.vars_cons, Finset.mem_insert]; exact Or.inr hm)
          · simpa only [RDecl.subst_var, RContext.vars_subst] using hnot₂
          · intro γ' hγ' b hb
            rw [RContext.subst_def] at hγ'
            rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
            rw [RDecl.subst_restr] at hb
            rcases Restriction.mem_subst_iff.mp hb with ⟨b₀, hb₀, rfl⟩
            rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem (hγ₁ γ₀ (List.mem_cons_of_mem _ hγ₀) b₀ hb₀) ha_fv
          · intro γ' hγ' b hb
            rw [RContext.subst_def] at hγ'
            rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
            rw [RDecl.subst_restr] at hb
            rcases Restriction.mem_subst_iff.mp hb with ⟨b₀, hb₀, rfl⟩
            rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem (hγ₂ γ₀ hγ₀ b₀ hb₀) ha_fv
          · rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem hB ha_fv
          · intro c' hc'
            rcases Restriction.mem_subst_iff.mp hc' with ⟨c, hc, rfl⟩
            rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem (hρ c hc) ha_fv
  exact aux Γ₁.length Γ₁ Γ₂ γ B ρ rfl h hnot₁ hnot₂ hγ₁ hγ₂ hB hρ

theorem RestrSat.weak_snoc {Γ : RContext} {γ : RDecl} {B : Term} {ρ : Restriction}
    (h : RestrSat Γ B ρ) (hnot : γ.var ∉ Γ.vars)
    (hγ : ∀ γ₁ ∈ Γ, ∀ a ∈ γ₁.restr, γ.var ∉ a.freeVars)
    (hB : γ.var ∉ B.freeVars) (hρ : ∀ c ∈ ρ, γ.var ∉ c.freeVars) :
    RestrSat (Γ ++ [γ]) B ρ := by
  simpa using RestrSat.weak_middle (Γ₂ := []) (by simpa using h) hnot (by simp) hγ
    (fun _ hm ↦ by cases hm) hB hρ

lemma RestrSat.subst_tail {Γ : RContext} {B : Term} {ρ : Restriction}
    (h : RestrSat Γ B ρ) {x : Var} {N : Term}
    (hx : x ∉ Γ.vars) (hdisj : ∀ γ ∈ Γ, γ.var ∉ N.freeVars) :
    RestrSat (RContext.subst Γ x N) (B.subst x N) (Restriction.subst ρ x N) := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ B : Term, ∀ ρ : Restriction, Γ.length = n →
      RestrSat Γ B ρ → x ∉ Γ.vars → (∀ γ ∈ Γ, γ.var ∉ N.freeVars) →
      RestrSat (RContext.subst Γ x N) (B.subst x N) (Restriction.subst ρ x N) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ B ρ hlen h hx hdisj
      cases Γ with
      | nil =>
        rcases restrSat_nil_iff.mp h with ⟨a, ha, hconv⟩
        rw [RContext.subst_nil]
        exact .ref (Restriction.mem_subst_iff.mpr ⟨a, ha, rfl⟩)
          (Term.betaConv_subst_left x N hconv)
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp h with ⟨hnot, hsub⟩
        rw [RContext.subst_cons]
        refine .ctR (by simpa using hnot) fun a' ha' ↦ ?_
        rw [RDecl.subst_restr] at ha'
        rcases Restriction.mem_subst_iff.mp ha' with ⟨a, ha, rfl⟩
        have hxy : γ.var ≠ x := fun heq ↦ hx (by simp [heq])
        have hyN : γ.var ∉ N.freeVars := hdisj γ List.mem_cons_self
        rw [RDecl.subst_var, ← RContext.subst_comm Γ a N hxy hyN,
          ← Term.subst_comm B a N hxy hyN, ← Restriction.subst_comm ρ a N hxy hyN]
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        exact ih _ hlt _ _ _ rfl (hsub a ha)
          (by simpa only [RContext.vars_subst] using
            fun hm ↦ hx (by simp only [RContext.vars_cons, Finset.mem_insert]; exact Or.inr hm))
          (fun γ' hγ' ↦ by
            rw [RContext.subst_def] at hγ'
            rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
            rw [RDecl.subst_var]
            exact hdisj γ₀ (List.mem_cons_of_mem _ hγ₀))
  exact aux Γ.length Γ B ρ rfl h hx hdisj

theorem RestrSat.subst_no_x {Γ₁ Γ₂ : RContext} {B : Term} {ρ : Restriction}
    (h : RestrSat (Γ₁ ++ Γ₂) B ρ) {x : Var} {N : Term}
    (hx₁ : x ∉ Γ₁.vars) (hx₂ : x ∉ Γ₂.vars)
    (hγ₁ : ∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, x ∉ a.freeVars)
    (hdisj : ∀ γ₂ ∈ Γ₂, γ₂.var ∉ N.freeVars)
    (hdisj₁ : ∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, ∀ γ₂ ∈ Γ₂, γ₂.var ∉ a.freeVars) :
    RestrSat (Γ₁ ++ RContext.subst Γ₂ x N) (B.subst x N) (Restriction.subst ρ x N) := by
  have aux : ∀ n : ℕ, ∀ Γ₁ Γ₂ : RContext, ∀ B : Term, ∀ ρ : Restriction, ∀ N : Term,
      Γ₁.length = n → RestrSat (Γ₁ ++ Γ₂) B ρ → x ∉ Γ₁.vars → x ∉ Γ₂.vars →
      (∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, x ∉ a.freeVars) →
      (∀ γ₂ ∈ Γ₂, γ₂.var ∉ N.freeVars) →
      (∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, ∀ γ₂ ∈ Γ₂, γ₂.var ∉ a.freeVars) →
      RestrSat (Γ₁ ++ RContext.subst Γ₂ x N) (B.subst x N) (Restriction.subst ρ x N) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ₁ Γ₂ B ρ N hlen h hx₁ hx₂ hγ₁ hdisj hdisj₁
      cases Γ₁ with
      | nil =>
        simp only [List.nil_append] at h ⊢
        exact h.subst_tail hx₂ hdisj
      | cons γ₁ Γ₁ =>
        simp only [List.cons_append] at h ⊢
        rcases restrSat_cons_iff.mp h with ⟨hnot, hsub⟩
        refine .ctR (by simpa using hnot) fun a ha ↦ ?_
        have hx₁' : x ∉ RContext.vars Γ₁ := fun hm ↦
          hx₁ (by simp only [RContext.vars_cons, Finset.mem_insert]; exact Or.inr hm)
        have hxa : x ∉ a.freeVars := hγ₁ γ₁ List.mem_cons_self a ha
        have hne : x ≠ γ₁.var := fun heq ↦ hx₁ (by simp [heq])
        rw [RContext.subst_append, RContext.subst_comm Γ₂ N a hne hxa,
          Term.subst_comm B N a hne hxa, Restriction.subst_comm ρ N a hne hxa]
        have hsub_a := hsub a ha
        rw [RContext.subst_append] at hsub_a
        have hlt : (RContext.subst Γ₁ γ₁.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        refine ih _ hlt (RContext.subst Γ₁ γ₁.var a) (RContext.subst Γ₂ γ₁.var a)
          (B.subst γ₁.var a) (Restriction.subst ρ γ₁.var a) (N.subst γ₁.var a)
          rfl hsub_a (by simpa using hx₁') (by simpa using hx₂) ?_ ?_ ?_
        · intro γ' hγ' b hb
          rw [RContext.subst_def] at hγ'
          rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
          rw [RDecl.subst_restr] at hb
          rcases Restriction.mem_subst_iff.mp hb with ⟨b₀, hb₀, rfl⟩
          exact notMem_freeVars_subst_of_notMem (hγ₁ γ₀ (List.mem_cons_of_mem _ hγ₀) b₀ hb₀) hxa
        · intro γ' hγ'
          rw [RContext.subst_def] at hγ'
          rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
          rw [RDecl.subst_var]
          exact notMem_freeVars_subst_of_notMem (hdisj γ₀ hγ₀)
            (hdisj₁ γ₁ List.mem_cons_self a ha γ₀ hγ₀)
        · intro γ' hγ' b hb γ₂ hγ₂
          rw [RContext.subst_def] at hγ' hγ₂
          rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
          rw [RDecl.subst_restr] at hb
          rcases Restriction.mem_subst_iff.mp hb with ⟨b₀, hb₀, rfl⟩
          rcases List.mem_map.mp hγ₂ with ⟨γ₂₀, hγ₂₀, rfl⟩
          rw [RDecl.subst_var]
          exact notMem_freeVars_subst_of_notMem
            (hdisj₁ γ₀ (List.mem_cons_of_mem _ hγ₀) b₀ hb₀ γ₂₀ hγ₂₀)
            (hdisj₁ γ₁ List.mem_cons_self a ha γ₂₀ hγ₂₀)
  exact aux Γ₁.length Γ₁ Γ₂ B ρ N rfl h hx₁ hx₂ hγ₁ hdisj hdisj₁

theorem RestrSat.subst_at_x {Γ₁ Γ₂ : RContext} {γ₀ : RDecl} {B : Term} {ρ : Restriction}
    {N : Term} (h : RestrSat (Γ₁ ++ γ₀ :: Γ₂) B ρ) (hN : RestrSat Γ₁ N γ₀.restr)
    (hx₁ : γ₀.var ∉ Γ₁.vars)
    (hγ₁ : ∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, γ₀.var ∉ a.freeVars)
    (hdisj : ∀ γ₂ ∈ Γ₂, γ₂.var ∉ N.freeVars)
    (hdisj₁ : ∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, ∀ γ₂ ∈ Γ₂, γ₂.var ∉ a.freeVars) :
    RestrSat (Γ₁ ++ RContext.subst Γ₂ γ₀.var N)
      (B.subst γ₀.var N) (Restriction.subst ρ γ₀.var N) := by
  have aux : ∀ n : ℕ, ∀ Γ₁ Γ₂ : RContext, ∀ γ₀ : RDecl, ∀ B : Term, ∀ ρ : Restriction,
      ∀ N : Term, Γ₁.length = n →
      RestrSat (Γ₁ ++ γ₀ :: Γ₂) B ρ → RestrSat Γ₁ N γ₀.restr →
      γ₀.var ∉ Γ₁.vars →
      (∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, γ₀.var ∉ a.freeVars) →
      (∀ γ₂ ∈ Γ₂, γ₂.var ∉ N.freeVars) →
      (∀ γ₁ ∈ Γ₁, ∀ a ∈ γ₁.restr, ∀ γ₂ ∈ Γ₂, γ₂.var ∉ a.freeVars) →
      RestrSat (Γ₁ ++ RContext.subst Γ₂ γ₀.var N)
        (B.subst γ₀.var N) (Restriction.subst ρ γ₀.var N) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ₁ Γ₂ γ₀ B ρ N hlen h hN hx₁ hγ₁ hdisj hdisj₁
      cases Γ₁ with
      | nil =>
        simp only [List.nil_append] at h hN ⊢
        rcases restrSat_nil_iff.mp hN with ⟨a, ha, hNa⟩
        rcases restrSat_cons_iff.mp h with ⟨_, hsub⟩
        refine (hsub a ha).of_betaRel (rcontext_betaRel_subst (forall₂_refl_rctx Γ₂)
          (.symm _ _ hNa)) (Term.betaConv_subst_right B γ₀.var (.symm _ _ hNa)) fun u hu ↦ ?_
        rcases Restriction.mem_subst_iff.mp hu with ⟨u₀, hu₀, rfl⟩
        exact ⟨u₀.subst γ₀.var N, Restriction.mem_subst_iff.mpr ⟨u₀, hu₀, rfl⟩,
          Term.betaConv_subst_right u₀ γ₀.var (.symm _ _ hNa)⟩
      | cons γ₁ Γ₁ =>
        simp only [List.cons_append] at h ⊢
        rcases restrSat_cons_iff.mp h with ⟨hnot, hsub⟩
        rcases restrSat_cons_iff.mp hN with ⟨_, hsubN⟩
        refine .ctR ?_ fun a ha ↦ ?_
        · intro hm
          apply hnot
          simp only [RContext.vars_append, RContext.vars_cons, RContext.vars_subst,
            Finset.mem_union, Finset.mem_insert] at hm ⊢
          rcases hm with hm₁ | hm₂
          · exact Or.inl hm₁
          · exact Or.inr (Or.inr hm₂)
        · have hx₁' : γ₀.var ∉ RContext.vars Γ₁ := fun hm ↦
            hx₁ (by simp only [RContext.vars_cons, Finset.mem_insert]; exact Or.inr hm)
          have hxa : γ₀.var ∉ a.freeVars := hγ₁ γ₁ List.mem_cons_self a ha
          have hne : γ₀.var ≠ γ₁.var := fun heq ↦ hx₁ (by simp [heq])
          rw [RContext.subst_append, RContext.subst_comm Γ₂ N a hne hxa,
            Term.subst_comm B N a hne hxa, Restriction.subst_comm ρ N a hne hxa]
          have hsub_a := hsub a ha
          rw [RContext.subst_append, RContext.subst_cons] at hsub_a
          have hlt : (RContext.subst Γ₁ γ₁.var a).length < n := by
            rw [RContext.subst_def, List.length_map, ← hlen]; simp
          rw [← RDecl.subst_var γ₀ γ₁.var a]
          refine ih _ hlt (RContext.subst Γ₁ γ₁.var a) (RContext.subst Γ₂ γ₁.var a)
            (γ₀.subst γ₁.var a) (B.subst γ₁.var a) (Restriction.subst ρ γ₁.var a)
            (N.subst γ₁.var a) rfl hsub_a (by rw [RDecl.subst_restr]; exact hsubN a ha)
            (by simpa only [RDecl.subst_var, RContext.vars_subst] using hx₁') ?_ ?_ ?_
          · intro γ' hγ' b hb
            rw [RContext.subst_def] at hγ'
            rcases List.mem_map.mp hγ' with ⟨γ₀', hγ₀', rfl⟩
            rw [RDecl.subst_restr] at hb
            rcases Restriction.mem_subst_iff.mp hb with ⟨b₀, hb₀, rfl⟩
            rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem (hγ₁ γ₀' (List.mem_cons_of_mem _ hγ₀') b₀ hb₀)
              hxa
          · intro γ' hγ'
            rw [RContext.subst_def] at hγ'
            rcases List.mem_map.mp hγ' with ⟨γ₂₀, hγ₂₀, rfl⟩
            rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem (hdisj γ₂₀ hγ₂₀)
              (hdisj₁ γ₁ List.mem_cons_self a ha γ₂₀ hγ₂₀)
          · intro γ' hγ' b hb γ₂ hγ₂
            rw [RContext.subst_def] at hγ' hγ₂
            rcases List.mem_map.mp hγ' with ⟨γ₀', hγ₀', rfl⟩
            rw [RDecl.subst_restr] at hb
            rcases Restriction.mem_subst_iff.mp hb with ⟨b₀, hb₀, rfl⟩
            rcases List.mem_map.mp hγ₂ with ⟨γ₂₀, hγ₂₀, rfl⟩
            rw [RDecl.subst_var]
            exact notMem_freeVars_subst_of_notMem
              (hdisj₁ γ₀' (List.mem_cons_of_mem _ hγ₀') b₀ hb₀ γ₂₀ hγ₂₀)
              (hdisj₁ γ₁ List.mem_cons_self a ha γ₂₀ hγ₂₀)
  exact aux Γ₁.length Γ₁ Γ₂ γ₀ B ρ N rfl h hN hx₁ hγ₁ hdisj hdisj₁

end

end Papers.arxiv_2405_00440
