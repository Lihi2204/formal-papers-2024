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

public import Papers.arxiv_2405_00440.Metatheory.RestrSatTheory

import Mathlib.Data.Nat.Notation

/-!
# Binder Inversion and $\Pi$-Inversion for `RestrSat`

This module establishes free-variable monotonicity under $\beta$-reduction, binder inversion
for single-step and multi-step $\beta$-reduction (`Term.betaStep_bind_inv`,
`Term.multiBeta_bind_inv`), and $\Pi$-type inversion for $\beta$-conversion and restriction
satisfaction (`RestrSat.pi_inv_domain`, `RestrSat.pi_nonempty_iff`,
`RestrSat.pi_inv_restr_left`, `RestrSat.pi_inv_restr_right`, `RestrSat.pi_inv_body`).

## Main declarations

- `Papers.arxiv_2405_00440.Term.freeVars_betaStep_subset`,
  `Papers.arxiv_2405_00440.Term.betaStep_bind_inv`,
  `Papers.arxiv_2405_00440.Term.multiBeta_bind_inv`,
  `Papers.arxiv_2405_00440.Term.betaConv_bind_inv`: $\beta$-reduction binder inversion.
- `Papers.arxiv_2405_00440.RestrSat.bind_sort_eq`,
  `Papers.arxiv_2405_00440.RestrSat.pi_inv_domain`,
  `Papers.arxiv_2405_00440.RestrSat.pi_nonempty_iff`,
  `Papers.arxiv_2405_00440.RestrSat.pi_inv_restr_left`,
  `Papers.arxiv_2405_00440.RestrSat.pi_inv_restr_right`,
  `Papers.arxiv_2405_00440.RestrSat.pi_inv_body`: $\Pi$-inversion for `RestrSat`.

## Source correspondence

Supports the PTS metatheory used in `main.tex` (Section 3,
Figure `fig:restrsat`, Figure `newsimplifiedtypes`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Free Variables and Binder Inversion Under $\beta$-Reduction -/

lemma Term.freeVars_betaStep_subset {M N : Term} (h : Term.BetaStep M N) :
    N.freeVars ⊆ M.freeVars := by
  classical
  induction h with
  | beta x ρ A B C =>
    intro u hu
    have hsub := Term.freeVars_subst_subset B x C hu
    simp only [Finset.mem_union, Finset.mem_erase, Term.freeVars_app,
      Term.mem_freeVars_bind_iff] at hsub ⊢
    rcases hsub with ⟨hne, huB⟩ | huC
    · exact Or.inl (Or.inr (Or.inr ⟨huB, hne⟩))
    · exact Or.inr huC
  | appL B _ ih =>
    intro u hu
    simp only [Term.freeVars_app, Finset.mem_union] at hu ⊢
    exact hu.imp (fun h ↦ ih h) id
  | appR A _ ih =>
    intro u hu
    simp only [Term.freeVars_app, Finset.mem_union] at hu ⊢
    exact hu.imp id (fun h ↦ ih h)
  | @bindRestrErase b x ρ a a' A B ha _ ih =>
    intro u hu
    rw [Term.mem_freeVars_bind_iff] at hu ⊢
    rcases hu with ⟨t, ht, hut⟩ | huA | huB
    · rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Or.inl ⟨a, ha, ih hut⟩
      · exact Or.inl ⟨t, (Finset.mem_erase.mp ht').2, hut⟩
    · exact Or.inr (Or.inl huA)
    · exact Or.inr (Or.inr huB)
  | bindType b x ρ B _ ih =>
    intro u hu
    rw [Term.mem_freeVars_bind_iff] at hu ⊢
    rcases hu with hρ | huA | huB
    · exact Or.inl hρ
    · exact Or.inr (Or.inl (ih huA))
    · exact Or.inr (Or.inr huB)
  | bindBody b x ρ A _ ih =>
    intro u hu
    rw [Term.mem_freeVars_bind_iff] at hu ⊢
    rcases hu with hρ | huA | ⟨huB, hux⟩
    · exact Or.inl hρ
    · exact Or.inr (Or.inl huA)
    · exact Or.inr (Or.inr ⟨ih huB, hux⟩)

lemma Term.freeVars_multiBeta_subset {M N : Term} (h : Term.MultiBeta M N) :
    N.freeVars ⊆ M.freeVars := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih => exact Finset.Subset.trans (Term.freeVars_betaStep_subset hstep) ih

lemma Term.multiBeta_swapVar (u v : Var) {A B : Term} (h : Term.MultiBeta A B) :
    Term.MultiBeta (Term.swapVar u v A) (Term.swapVar u v B) := by
  rw [Term.swapVar_def, Term.swapVar_def]
  exact Term.multiBeta_perm (VarPerm.swap u v) h

lemma Term.betaStep_bind_inv {b : Binder} {x : Var} {ρ : Finset Term} {A B N : Term}
    (h : Term.BetaStep (Term.bind b x ρ A B) N) :
    (∃ ρ', Term.RestrBetaStep ρ ρ' ∧ N = Term.bind b x ρ' A B) ∨
    (∃ A', Term.BetaStep A A' ∧ N = Term.bind b x ρ A' B) ∨
    (∃ B', Term.BetaStep B B' ∧ N = Term.bind b x ρ A B') := by
  classical
  have aux : ∀ M N : Term, Term.BetaStep M N → M = Term.bind b x ρ A B →
      (∃ ρ', Term.RestrBetaStep ρ ρ' ∧ N = Term.bind b x ρ' A B) ∨
      (∃ A', Term.BetaStep A A' ∧ N = Term.bind b x ρ A' B) ∨
      (∃ B', Term.BetaStep B B' ∧ N = Term.bind b x ρ A B') := by
    intro M N hs hM
    cases hs with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ =>
      exact absurd hM.symm (Term.bind_ne_app _ _ _ _ _ _ _)
    | @bindRestrErase b₀ x₀ ρ₀ a a' A₀ B₀ ha hstep =>
      obtain ⟨rfl, hxs, rfl, rfl⟩ := Term.bind_inj_head hM.symm
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort ({x, x₀} ∪ B.freeVars ∪ B₀.freeVars)
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      have hzB₀ : z ∉ B₀.freeVars := fun hm ↦ hz (by simp [hm])
      have hsw := Term.bind_inj_of_fresh hM.symm hzs (Or.inr hzB) (Or.inr hzB₀)
      let ρ' : Finset Term := insert a' (ρ.erase a)
      refine Or.inl ⟨ρ', .eraseInsert ha hstep, ?_⟩
      rw [Term.bind_alpha b x₀ z (hzs.trans hxs) ρ' A B₀ (Or.inr hzB₀), ← hsw,
        ← Term.bind_alpha b x z hzs ρ' A B (Or.inr hzB)]
    | @bindType b₀ x₀ ρ₀ A₀ A' B₀ hA =>
      obtain ⟨rfl, hxs, rfl, rfl⟩ := Term.bind_inj_head hM.symm
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort ({x, x₀} ∪ B.freeVars ∪ B₀.freeVars)
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      have hzB₀ : z ∉ B₀.freeVars := fun hm ↦ hz (by simp [hm])
      have hsw := Term.bind_inj_of_fresh hM.symm hzs (Or.inr hzB) (Or.inr hzB₀)
      refine Or.inr (Or.inl ⟨A', hA, ?_⟩)
      rw [Term.bind_alpha b x₀ z (hzs.trans hxs) ρ A' B₀ (Or.inr hzB₀), ← hsw,
        ← Term.bind_alpha b x z hzs ρ A' B (Or.inr hzB)]
    | @bindBody b₀ x₀ ρ₀ A₀ B₀ B₀' hB =>
      obtain ⟨rfl, hxs, rfl, rfl⟩ := Term.bind_inj_head hM.symm
      by_cases hxx : x = x₀
      · subst hxx
        obtain ⟨_, _, rfl⟩ := Term.bind_inj_same.mp hM.symm
        exact Or.inr (Or.inr ⟨B₀', hB, rfl⟩)
      · obtain ⟨z, hzs, hz⟩ :=
          Term.exists_freshVar x.sort ({x, x₀} ∪ B.freeVars ∪ B₀.freeVars ∪ B₀'.freeVars)
        have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
        have hzx₀ : z ≠ x₀ := fun hm ↦ hz (by simp [hm])
        have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
        have hzB₀ : z ∉ B₀.freeVars := fun hm ↦ hz (by simp [hm])
        have hsw := Term.bind_inj_of_fresh hM.symm hzs (Or.inr hzB) (Or.inr hzB₀)
        have hxB₀ : x ∉ B₀.freeVars := by
          intro hxmem
          have hmem : x ∈ (Term.swapVar x₀ z B₀).freeVars := by
            rw [Term.mem_freeVars_swapVar_iff, VarPerm.swap_apply_of_ne hxx hzx.symm]
            exact hxmem
          rw [← hsw, Term.mem_freeVars_swapVar_iff, VarPerm.swap_apply_left hzs.symm] at hmem
          exact hzB hmem
        have hxB₀' : x ∉ B₀'.freeVars := fun hm ↦ hxB₀ (Term.freeVars_betaStep_subset hB hm)
        let B' := Term.swapVar x z (Term.swapVar x₀ z B₀')
        have hzB' : z ∉ B'.freeVars := by
          intro hzmem
          simp only [B', Term.mem_freeVars_swapVar_iff] at hzmem
          rw [VarPerm.swap_apply_right hzs.symm, VarPerm.swap_apply_of_ne hxx hzx.symm] at hzmem
          exact hxB₀' hzmem
        have hstepB : Term.BetaStep B B' := by
          have hs1 := Term.betaStep_swapVar x₀ z hB
          rw [← hsw] at hs1
          simpa [B'] using Term.betaStep_swapVar x z hs1
        refine Or.inr (Or.inr ⟨B', hstepB, ?_⟩)
        rw [Term.bind_alpha b x z hzs ρ A B' (Or.inr hzB'),
          Term.bind_alpha b x₀ z (hzs.trans hxs) ρ A B₀' (Or.inr fun hm ↦ hz (by simp [hm]))]
        simp [B']
  exact aux (Term.bind b x ρ A B) N h rfl

lemma Term.multiBeta_bind_inv {b : Binder} {x : Var} {ρ : Finset Term} {A B N : Term}
    (h : Term.MultiBeta (Term.bind b x ρ A B) N) :
    ∃ ρ' A' B', N = Term.bind b x ρ' A' B' ∧
      Term.RestrMultiBeta ρ ρ' ∧ Term.MultiBeta A A' ∧ Term.MultiBeta B B' := by
  induction h with
  | refl => exact ⟨ρ, A, B, rfl, .refl, .refl, .refl⟩
  | @tail K C _ hstep ih =>
    rcases ih with ⟨ρ', A', B', rfl, hρ, hA, hB⟩
    rcases Term.betaStep_bind_inv hstep with
      ⟨ρ'', hρs, rfl⟩ | ⟨A'', hAs, rfl⟩ | ⟨B'', hBs, rfl⟩
    · exact ⟨ρ'', A', B', rfl, hρ.tail hρs, hA, hB⟩
    · exact ⟨ρ', A'', B', rfl, hρ, hA.tail hAs, hB⟩
    · exact ⟨ρ', A', B'', rfl, hρ, hA, hB.tail hBs⟩

lemma Term.betaConv_bind_inv {b₁ b₂ : Binder} {x₁ x₂ : Var} {ρ₁ ρ₂ : Finset Term}
    {A₁ A₂ B₁ B₂ : Term}
    (h : Term.BetaConv (Term.bind b₁ x₁ ρ₁ A₁ B₁) (Term.bind b₂ x₂ ρ₂ A₂ B₂)) :
    b₁ = b₂ ∧ x₁.sort = x₂.sort ∧ Term.BetaConv A₁ A₂ ∧
      (∀ a ∈ ρ₁, ∃ b ∈ ρ₂, Term.BetaConv a b) ∧
      (∀ b ∈ ρ₂, ∃ a ∈ ρ₁, Term.BetaConv b a) ∧
      (ρ₁.Nonempty ↔ ρ₂.Nonempty) ∧
      ∀ (M₁ M₂ : Term), Term.BetaConv M₁ M₂ →
        Term.BetaConv (B₁.subst x₁ M₁) (B₂.subst x₂ M₂) := by
  rcases Term.betaConv_iff_joinable_parStep.mp h with ⟨K, hK₁, hK₂⟩
  rcases Term.parMulti_bind_inv hK₁ with ⟨ρ₁', A₁', B₁', rfl, hρ₁, hA₁, hB₁⟩
  rcases Term.parMulti_bind_inv hK₂ with ⟨ρ₂', A₂', B₂', heq, hρ₂, hA₂, hB₂⟩
  obtain ⟨rfl, hxs, hρeq, hAeq⟩ := Term.bind_inj_head heq
  subst hρeq
  subst hAeq
  have hAconv : Term.BetaConv A₁ A₂ :=
    Term.betaConv_iff_joinable_parStep.mpr ⟨A₁', hA₁, hA₂⟩
  obtain ⟨h1a, h1b⟩ := Term.restrParMulti_betaConv_mem hρ₁
  obtain ⟨h2a, h2b⟩ := Term.restrParMulti_betaConv_mem hρ₂
  refine ⟨rfl, hxs, hAconv, ?_, ?_, ?_, fun M₁ M₂ hM ↦ ?_⟩
  · intro a ha
    rcases h1a a ha with ⟨k, hk, hak⟩
    rcases h2b k hk with ⟨b, hb, hkb⟩
    exact ⟨b, hb, .trans _ _ _ hak hkb⟩
  · intro b hb
    rcases h2a b hb with ⟨k, hk, hbk⟩
    rcases h1b k hk with ⟨a, ha, hka⟩
    exact ⟨a, ha, .trans _ _ _ hbk hka⟩
  · exact (Term.restrParMulti_nonempty_iff hρ₁).trans (Term.restrParMulti_nonempty_iff hρ₂).symm
  · obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x₁.sort
      (B₁.freeVars ∪ B₂.freeVars ∪ B₁'.freeVars ∪ B₂'.freeVars)
    have hzB₁ : z ∉ B₁.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₂ : z ∉ B₂.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₁' : z ∉ B₁'.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₂' : z ∉ B₂'.freeVars := fun hm ↦ hz (by simp [hm])
    have hsw : Term.swapVar x₁ z B₁' = Term.swapVar x₂ z B₂' :=
      Term.bind_inj_of_fresh heq hzs (Or.inr hzB₁') (Or.inr hzB₂')
    have hBconv : Term.BetaConv (Term.swapVar x₁ z B₁) (Term.swapVar x₂ z B₂) := by
      refine Term.betaConv_iff_joinable_parStep.mpr
        ⟨Term.swapVar x₁ z B₁', Term.parMulti_swapVar x₁ z hB₁, ?_⟩
      rw [hsw]
      exact Term.parMulti_swapVar x₂ z hB₂
    have hs := Term.betaConv_subst z hBconv hM
    rwa [Term.subst_swapVar_fresh hzs B₁ M₁ hzB₁,
      Term.subst_swapVar_fresh (hzs.trans hxs) B₂ M₂ hzB₂] at hs

/-! ### $\Pi$-Type Inversion for `RestrSat` -/

private lemma restrSat_cons_bind_step {γ : RDecl} {Γ : RContext}
    {b₁ b₂ : Binder} {x₁ x₂ : Var} {ρ₁ ρ₂ : Restriction} {A₁ A₂ B₁ B₂ : Term}
    (hsat : RestrSat (γ :: Γ) (Term.bind b₁ x₁ ρ₁ A₁ B₁) {Term.bind b₂ x₂ ρ₂ A₂ B₂})
    {a : Term} (ha : a ∈ γ.restr) :
    ∃ z₁ z₂ B₁' B₂', z₁.sort = x₁.sort ∧ z₂.sort = x₂.sort ∧
      RestrSat (RContext.subst Γ γ.var a)
        (Term.bind b₁ z₁ (Restriction.subst ρ₁ γ.var a) (A₁.subst γ.var a) B₁')
        {Term.bind b₂ z₂ (Restriction.subst ρ₂ γ.var a) (A₂.subst γ.var a) B₂'} := by
  obtain ⟨z₁, hzs₁, hz₁⟩ := Term.exists_freshVar x₁.sort ({γ.var} ∪ B₁.freeVars ∪ a.freeVars)
  obtain ⟨z₂, hzs₂, hz₂⟩ := Term.exists_freshVar x₂.sort ({γ.var} ∪ B₂.freeVars ∪ a.freeVars)
  have h1ne : z₁ ≠ γ.var := fun hm ↦ hz₁ (by simp [hm])
  have h1a : z₁ ∉ a.freeVars := fun hm ↦ hz₁ (by simp [hm])
  have h2ne : z₂ ≠ γ.var := fun hm ↦ hz₂ (by simp [hm])
  have h2a : z₂ ∉ a.freeVars := fun hm ↦ hz₂ (by simp [hm])
  have hs := (restrSat_cons_iff.mp hsat).2 a ha
  rw [Term.bind_alpha b₁ x₁ z₁ hzs₁ ρ₁ A₁ B₁ (Or.inr fun hm ↦ hz₁ (by simp [hm])),
    Term.bind_alpha b₂ x₂ z₂ hzs₂ ρ₂ A₂ B₂ (Or.inr fun hm ↦ hz₂ (by simp [hm])),
    Term.subst_bind b₁ h1ne h1a, Restriction.subst_def, Finset.image_singleton,
    Term.subst_bind b₂ h2ne h2a, ← Restriction.subst_def ρ₁, ← Restriction.subst_def ρ₂] at hs
  exact ⟨z₁, z₂, _, _, hzs₁, hzs₂, hs⟩

lemma RestrSat.bind_sort_eq {Γ : RContext} {b₁ b₂ : Binder} {x₁ x₂ : Var}
    {ρ₁ ρ₂ : Restriction} {A₁ A₂ B₁ B₂ : Term}
    (h : RestrSat Γ (Term.bind b₁ x₁ ρ₁ A₁ B₁) {Term.bind b₂ x₂ ρ₂ A₂ B₂}) :
    b₁ = b₂ ∧ x₁.sort = x₂.sort := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ b₁ b₂ : Binder, ∀ x₁ x₂ : Var,
      ∀ ρ₁ ρ₂ : Restriction, ∀ A₁ A₂ B₁ B₂ : Term, Γ.length = n →
      RestrSat Γ (Term.bind b₁ x₁ ρ₁ A₁ B₁) {Term.bind b₂ x₂ ρ₂ A₂ B₂} →
      b₁ = b₂ ∧ x₁.sort = x₂.sort := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ b₁ b₂ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ hlen h
      cases Γ with
      | nil =>
        have hinv := Term.betaConv_bind_inv (restrSat_nil_singleton_iff.mp h)
        exact ⟨hinv.1, hinv.2.1⟩
      | cons γ Γ =>
        obtain ⟨a, ha⟩ := γ.nonempty
        obtain ⟨z₁, z₂, _, _, hzs₁, hzs₂, hs⟩ := restrSat_cons_bind_step h ha
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        have hres := ih _ hlt _ b₁ b₂ z₁ z₂ _ _ _ _ _ _ rfl hs
        exact ⟨hres.1, hzs₁.symm.trans (hres.2.trans hzs₂)⟩
  exact aux Γ.length Γ b₁ b₂ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ rfl h

lemma RestrSat.pi_inv_domain {Γ : RContext} {x₁ x₂ : Var} {ρ₁ ρ₂ : Restriction}
    {A₁ A₂ B₁ B₂ : Term}
    (h : RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂}) :
    RestrSat Γ A₁ {A₂} := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ x₁ x₂ : Var, ∀ ρ₁ ρ₂ : Restriction,
      ∀ A₁ A₂ B₁ B₂ : Term, Γ.length = n →
      RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂} →
      RestrSat Γ A₁ {A₂} := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ hlen h
      cases Γ with
      | nil =>
        have hinv := Term.betaConv_bind_inv (restrSat_nil_singleton_iff.mp h)
        exact .ref (Finset.mem_singleton_self _) hinv.2.2.1
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp h with ⟨hnot, _⟩
        refine .ctR hnot fun a ha ↦ ?_
        obtain ⟨z₁, z₂, _, _, _, _, hs⟩ := restrSat_cons_bind_step h ha
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        rw [Restriction.subst_def, Finset.image_singleton]
        exact ih _ hlt _ z₁ z₂ _ _ (A₁.subst γ.var a) (A₂.subst γ.var a) _ _ rfl hs
  exact aux Γ.length Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ rfl h

lemma RestrSat.pi_nonempty_iff {Γ : RContext} {x₁ x₂ : Var} {ρ₁ ρ₂ : Restriction}
    {A₁ A₂ B₁ B₂ : Term}
    (h : RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂}) :
    ρ₁.Nonempty ↔ ρ₂.Nonempty := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ x₁ x₂ : Var, ∀ ρ₁ ρ₂ : Restriction,
      ∀ A₁ A₂ B₁ B₂ : Term, Γ.length = n →
      RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂} →
      (ρ₁.Nonempty ↔ ρ₂.Nonempty) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ hlen h
      cases Γ with
      | nil =>
        have hinv := Term.betaConv_bind_inv (restrSat_nil_singleton_iff.mp h)
        exact hinv.2.2.2.2.2.1
      | cons γ Γ =>
        obtain ⟨a, ha⟩ := γ.nonempty
        obtain ⟨z₁, z₂, _, _, _, _, hs⟩ := restrSat_cons_bind_step h ha
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        have hres := ih _ hlt _ z₁ z₂ _ _ _ _ _ _ rfl hs
        simpa [Restriction.subst_nonempty_iff] using hres
  exact aux Γ.length Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ rfl h

lemma RestrSat.pi_inv_restr_left {Γ : RContext} {x₁ x₂ : Var} {ρ₁ ρ₂ : Restriction}
    {A₁ A₂ B₁ B₂ M : Term}
    (h : RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂})
    (hM : RestrSat Γ M ρ₂) :
    RestrSat Γ M ρ₁ := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ x₁ x₂ : Var, ∀ ρ₁ ρ₂ : Restriction,
      ∀ A₁ A₂ B₁ B₂ M : Term, Γ.length = n →
      RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂} →
      RestrSat Γ M ρ₂ → RestrSat Γ M ρ₁ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ M hlen h hM
      cases Γ with
      | nil =>
        rcases restrSat_nil_iff.mp hM with ⟨b, hb, hMb⟩
        have hinv := Term.betaConv_bind_inv (restrSat_nil_singleton_iff.mp h)
        rcases hinv.2.2.2.2.1 b hb with ⟨a, ha, hba⟩
        exact .ref ha (.trans _ _ _ hMb hba)
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp h with ⟨hnot, _⟩
        rcases restrSat_cons_iff.mp hM with ⟨_, hsubM⟩
        refine .ctR hnot fun a ha ↦ ?_
        obtain ⟨z₁, z₂, _, _, _, _, hs⟩ := restrSat_cons_bind_step h ha
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        exact ih _ hlt _ z₁ z₂ (Restriction.subst ρ₁ γ.var a) (Restriction.subst ρ₂ γ.var a)
          _ _ _ _ (M.subst γ.var a) rfl hs (hsubM a ha)
  exact aux Γ.length Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ M rfl h hM

lemma RestrSat.pi_inv_restr_right {Γ : RContext} {x₁ x₂ : Var} {ρ₁ ρ₂ : Restriction}
    {A₁ A₂ B₁ B₂ M : Term}
    (h : RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂})
    (hM : RestrSat Γ M ρ₁) :
    RestrSat Γ M ρ₂ :=
  (RestrSat.symm h).pi_inv_restr_left hM

lemma RestrSat.pi_inv_body {Γ : RContext} {x₁ x₂ : Var} {ρ₁ ρ₂ : Restriction}
    {A₁ A₂ B₁ B₂ M₁ M₂ : Term}
    (h : RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂})
    (hM : RestrSat Γ M₁ {M₂}) :
    RestrSat Γ (B₁.subst x₁ M₁) {B₂.subst x₂ M₂} := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ x₁ x₂ : Var, ∀ ρ₁ ρ₂ : Restriction,
      ∀ A₁ A₂ B₁ B₂ M₁ M₂ : Term, Γ.length = n →
      RestrSat Γ (Term.bind .pi x₁ ρ₁ A₁ B₁) {Term.bind .pi x₂ ρ₂ A₂ B₂} →
      RestrSat Γ M₁ {M₂} →
      RestrSat Γ (B₁.subst x₁ M₁) {B₂.subst x₂ M₂} := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ M₁ M₂ hlen h hM
      cases Γ with
      | nil =>
        have hinv := Term.betaConv_bind_inv (restrSat_nil_singleton_iff.mp h)
        exact .ref (Finset.mem_singleton_self _)
          (hinv.2.2.2.2.2.2 M₁ M₂ (restrSat_nil_singleton_iff.mp hM))
      | cons γ Γ =>
        have hxs : x₁.sort = x₂.sort := (RestrSat.bind_sort_eq h).2
        rcases restrSat_cons_iff.mp h with ⟨hnot, hsub⟩
        rcases restrSat_cons_iff.mp hM with ⟨_, hsubM⟩
        refine .ctR hnot fun a ha ↦ ?_
        obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x₁.sort
          ({γ.var, x₁, x₂} ∪ B₁.freeVars ∪ B₂.freeVars ∪ a.freeVars)
        have hzne : z ≠ γ.var := fun hm ↦ hz (by simp [hm])
        have hza : z ∉ a.freeVars := fun hm ↦ hz (by simp [hm])
        have hzB₁ : z ∉ B₁.freeVars := fun hm ↦ hz (by simp [hm])
        have hzB₂ : z ∉ B₂.freeVars := fun hm ↦ hz (by simp [hm])
        let B₁' := Term.swapVar x₁ z B₁
        let B₂' := Term.swapVar x₂ z B₂
        have hs := hsub a ha
        rw [Term.bind_alpha .pi x₁ z hzs ρ₁ A₁ B₁ (Or.inr hzB₁),
          Term.bind_alpha .pi x₂ z (hzs.trans hxs) ρ₂ A₂ B₂ (Or.inr hzB₂),
          Term.subst_bind .pi hzne hza, Restriction.subst_def, Finset.image_singleton,
          Term.subst_bind .pi hzne hza] at hs
        rw [← Term.subst_swapVar_fresh hzs B₁ M₁ hzB₁,
          ← Term.subst_swapVar_fresh (hzs.trans hxs) B₂ M₂ hzB₂,
          Term.subst_comm B₁' M₁ a hzne hza, Restriction.subst_def, Finset.image_singleton,
          Term.subst_comm B₂' M₂ a hzne hza]
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        exact ih _ hlt _ z z _ _ _ _ (B₁'.subst γ.var a) (B₂'.subst γ.var a)
          (M₁.subst γ.var a) (M₂.subst γ.var a) rfl hs
          (by simpa [Restriction.subst_def] using hsubM a ha)
  exact aux Γ.length Γ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ M₁ M₂ rfl h hM

end

end Papers.arxiv_2405_00440
