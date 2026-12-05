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
# Weakening and Substitution for Typing Judgements

This module establishes Barendregt-style middle weakening (`HasType.weak_middle`), iterated
right-weakening (`HasType.weak_right_append`), and the capture-avoiding substitution lemma
(`HasType.subst`) for both the $\lambda$-cube (`isFCube = false`) and the $\mathsf{f}$-cube
(`isFCube = true`) typing judgements.

## Main declarations

- `Papers.arxiv_2405_00440.HasType.weak_middle`,
  `Papers.arxiv_2405_00440.HasType.weak_right_append`: middle and iterated right weakening
  for `HasType`.
- `Papers.arxiv_2405_00440.HasType.subst`: capture-avoiding substitution lemma for `HasType`.

## Source correspondence

Supports the PTS metatheory used in `main.tex` (Section 3,
Definition `defsystems`, Figure `newsimplifiedtypes`, and Section 4).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Context Scoping and Permutation Helpers -/

private lemma mem_rdec_exists {Δ : Context} {γ : RDecl} (h : γ ∈ rdec Δ) :
    ∃ δ ∈ Δ, γ.var = δ.var ∧ γ.restr = δ.restr := by
  induction Δ with
  | nil => rw [rdec_nil] at h; cases h
  | cons δ Δ ih =>
    by_cases hne : δ.restr.Nonempty
    · rw [rdec_cons_nonempty hne, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨δ, List.mem_cons_self, rfl, rfl⟩
      · rcases ih hrest with ⟨δ', hδ', hv, hr⟩
        exact ⟨δ', List.mem_cons_of_mem _ hδ', hv, hr⟩
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [rdec_cons_empty he] at h
      rcases ih h with ⟨δ', hδ', hv, hr⟩
      exact ⟨δ', List.mem_cons_of_mem _ hδ', hv, hr⟩

private lemma mem_vars_of_mem_decl {δ : Decl} {Δ : Context} (h : δ ∈ Δ) : δ.var ∈ Δ.vars := by
  induction Δ with
  | nil => cases h
  | cons δ' Δ ih =>
    simp only [Context.vars_cons, Finset.mem_insert]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (ih hmem)

private lemma mem_vars_of_mem_rdecl {γ : RDecl} {Γ : RContext} (h : γ ∈ Γ) : γ.var ∈ Γ.vars := by
  induction Γ with
  | nil => cases h
  | cons γ' Γ ih =>
    simp only [RContext.vars_cons, Finset.mem_insert]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (ih hmem)

private lemma wellScoped_freeVars_mem_subset {Δ : Context} (hws : Context.WellScoped Δ) :
    ∀ δ ∈ Δ, (∀ a ∈ δ.restr, a.freeVars ⊆ Δ.vars) ∧ δ.type.freeVars ⊆ Δ.vars := by
  induction Δ using List.reverseRecOn with
  | nil => intro _ hm; cases hm
  | append_singleton Δ δ₀ ih =>
    rw [← Context.snoc_eq_append] at hws
    obtain ⟨hws', _, hρ₀, ht₀⟩ := hws.snoc_inv
    intro δ hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hmem | rfl
    · obtain ⟨hρ, ht⟩ := ih hws' δ hmem
      refine ⟨fun a ha ↦ Finset.Subset.trans (hρ a ha) ?_, Finset.Subset.trans ht ?_⟩ <;>
      · intro v hv; simp [hv]
    · refine ⟨fun a ha ↦ Finset.Subset.trans (hρ₀ a ha) ?_, Finset.Subset.trans ht₀ ?_⟩ <;>
      · intro v hv; simp [hv]

private lemma context_perm_swap_eq_self {Δ : Context} (hws : Context.WellScoped Δ)
    {u v : Var} (hu : u ∉ Δ.vars) (hv : v ∉ Δ.vars) :
    Context.perm (VarPerm.swap u v) Δ = Δ := by
  rw [Context.perm_def]
  conv_rhs => rw [← List.map_id Δ]
  refine List.map_congr_left fun δ hδ ↦ ?_
  obtain ⟨hρ, ht⟩ := wellScoped_freeVars_mem_subset hws δ hδ
  have hvar := mem_vars_of_mem_decl hδ
  exact Decl.swapVar_eq_self_of_notMem
    (fun h ↦ hu (h ▸ hvar)) (fun h ↦ hv (h ▸ hvar))
    (fun a ha hmem ↦ hu (hρ a ha hmem)) (fun a ha hmem ↦ hv (hρ a ha hmem))
    (fun hmem ↦ hu (ht hmem)) (fun hmem ↦ hv (ht hmem))

private lemma decl_perm_swap_eq_fresh {x z : Var} {ρ : Restriction} {A : Term} {Δ : Context}
    (hzs : z.sort = x.sort)
    (hws : Context.WellScoped (Δ.snoc ⟨x, ρ, A⟩))
    (hzΔ : z ∉ Δ.vars) :
    Decl.perm (VarPerm.swap x z) ⟨x, ρ, A⟩ = ⟨z, ρ, A⟩ := by
  obtain ⟨_, hxΔ, hρfv, hAfv⟩ := hws.snoc_inv
  refine Decl.ext (by simp [VarPerm.swap_apply_left hzs.symm]) ?_ ?_
  · rw [Decl.perm_restr]
    exact Restriction.swapVar_eq_self_of_notMem
      (fun a ha hm ↦ hxΔ (hρfv a ha hm)) (fun a ha hm ↦ hzΔ (hρfv a ha hm))
  · rw [Decl.perm_type, ← Term.swapVar_def]
    exact Term.swapVar_eq_self_of_notMem (fun hm ↦ hxΔ (hAfv hm)) (fun hm ↦ hzΔ (hAfv hm))

private lemma context_perm_comp (π₁ π₂ : VarPerm) (Δ : Context) :
    Context.perm (π₁.comp π₂) Δ = Context.perm π₁ (Context.perm π₂ Δ) := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih =>
    rw [Context.perm_cons, Context.perm_cons, Context.perm_cons, ih]
    congr 1
    ext
    · simp
    · simp only [Decl.perm_restr]
      classical
      simp only [Restriction.mem_perm_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.perm π₂, ⟨a, ha, rfl⟩, (Term.perm_comp π₁ π₂ a).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, Term.perm_comp π₁ π₂ a⟩
    · simp [Term.perm_comp]

private lemma decl_perm_comp_swap {x z : Var} {π : VarPerm} (δ : Decl) {Δ : Context}
    (hzs : z.sort = x.sort) (hx : δ.var = x)
    (hws : Context.WellScoped (Δ.snoc δ)) (hzΔ : z ∉ Δ.vars) :
    Decl.perm (π.comp (VarPerm.swap x z)) δ =
      ⟨π.apply z, Restriction.perm π δ.restr, δ.type.perm π⟩ := by
  have hcomp : Decl.perm (π.comp (VarPerm.swap x z)) δ =
      Decl.perm π (Decl.perm (VarPerm.swap x z) δ) := by
    have := congrArg List.head? (context_perm_comp π (VarPerm.swap x z) [δ])
    simpa using this
  have hδ : δ = ⟨x, δ.restr, δ.type⟩ := Decl.ext hx rfl rfl
  rw [hcomp, hδ, decl_perm_swap_eq_fresh hzs (by rw [← hδ]; exact hws) hzΔ, Decl.perm_def]

private lemma context_perm_refl (Δ : Context) : Context.perm VarPerm.refl Δ = Δ := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih => simp [ih]

private lemma apply_notMem_of_notMem_image_symm {π : VarPerm} {z : Var} {s : Finset Var}
    (hz : z ∉ s.image π.symm.apply) : π.apply z ∉ s := fun hm ↦
  hz (Finset.mem_image.mpr ⟨π.apply z, hm, VarPerm.apply_symm_apply π z⟩)

private lemma term_perm_bind_alpha {π : VarPerm} {b : Binder} {x z : Var}
    {ρ : Restriction} {A B : Term} (hzs : z.sort = x.sort) (hzB : z ∉ B.freeVars) :
    (Term.bind b x ρ A B).perm π =
      Term.bind b (π.apply z) (Restriction.perm π ρ) (A.perm π)
        (B.perm (π.comp (VarPerm.swap x z))) := by
  rw [Term.bind_alpha b x z hzs ρ A B (Or.inr hzB), Term.perm_bind,
    ← Restriction.perm_def, Term.swapVar_def, ← Term.perm_comp]

private lemma snoc_inj_left_right {Δ₁ Δ₂ : Context} {δ₁ δ₂ : Decl}
    (h : Δ₁.snoc δ₁ = Δ₂.snoc δ₂) : Δ₁ = Δ₂ ∧ δ₁ = δ₂ := by
  simp only [Context.snoc_eq_append] at h
  have hlen : Δ₁.length = Δ₂.length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  exact ⟨List.append_inj_left h hlen, List.singleton_inj.mp (List.append_inj_right h hlen)⟩

private lemma snoc_eq_append_cases {Δ : Context} {δ : Decl} {Δ₁ Δ₂ : Context}
    (h : Δ.snoc δ = Δ₁ ++ Δ₂) :
    (Δ₂ = [] ∧ Δ₁ = Δ.snoc δ) ∨
      ∃ Δ₂' : Context, Δ₂ = Δ₂'.snoc δ ∧ Δ = Δ₁ ++ Δ₂' := by
  cases Δ₂ using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | append_singleton Δ₂' δ₂ =>
    rw [← List.append_assoc, ← Context.snoc_eq_append] at h
    obtain ⟨hL, hR⟩ := snoc_inj_left_right h
    subst hR
    exact Or.inr ⟨Δ₂', (Context.snoc_eq_append Δ₂' δ).symm, hL⟩

private lemma snoc_eq_append_cons_cases {Δ : Context} {δ : Decl}
    {Δ₁ Δ₂ : Context} {δ₀ : Decl}
    (h : Δ.snoc δ = Δ₁ ++ δ₀ :: Δ₂) :
    (Δ₂ = [] ∧ Δ = Δ₁ ∧ δ = δ₀) ∨
      ∃ Δ₂' : Context, Δ₂ = Δ₂'.snoc δ ∧ Δ = Δ₁ ++ δ₀ :: Δ₂' := by
  cases Δ₂ using List.reverseRecOn with
  | nil =>
    simp only [Context.snoc_eq_append] at h
    have hlen : Δ.length = Δ₁.length := by
      have := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    exact Or.inl ⟨rfl, List.append_inj_left h hlen,
      List.singleton_inj.mp (List.append_inj_right h hlen)⟩
  | append_singleton Δ₂' δ₂ =>
    rw [← List.cons_append, ← List.append_assoc, ← Context.snoc_eq_append] at h
    obtain ⟨hL, hR⟩ := snoc_inj_left_right h
    subst hR
    exact Or.inr ⟨Δ₂', (Context.snoc_eq_append Δ₂' δ).symm, hL⟩

private lemma restrSat_weak_middle_rdec {Δ₁ Δ₂ : Context} {δ : Decl} {M : Term} {ρ : Restriction}
    (hws1 : Context.WellScoped (Δ₁.snoc δ)) (hws : Context.WellScoped (Δ₁ ++ Δ₂))
    (hnot₂ : δ.var ∉ Δ₂.vars)
    (hM : M.freeVars ⊆ (Δ₁ ++ Δ₂).vars) (hρ : ∀ c ∈ ρ, c.freeVars ⊆ (Δ₁ ++ Δ₂).vars)
    (hsat : RestrSat (rdec (Δ₁ ++ Δ₂)) M ρ) :
    RestrSat (rdec (Δ₁.snoc δ ++ Δ₂)) M ρ := by
  rw [rdec_append] at hsat
  rw [Context.snoc_eq_append, List.append_assoc, rdec_append]
  by_cases hne : δ.restr.Nonempty
  · rw [List.singleton_append, rdec_cons_nonempty hne]
    have hws_mid : Context.WellScoped (Δ₁.snoc δ ++ []) := by simpa using hws1
    obtain ⟨_, hnot₁, _, _⟩ := hws1.snoc_inv
    have hnot12 : δ.var ∉ (Δ₁ ++ Δ₂).vars := by
      simp only [Context.vars_append, Finset.mem_union, not_or]
      exact ⟨hnot₁, hnot₂⟩
    refine RestrSat.weak_middle hsat
      (fun hm ↦ hnot₁ (vars_rdec_subset Δ₁ hm))
      (fun hm ↦ hnot₂ (vars_rdec_subset Δ₂ hm))
      (fun γ₁ hγ₁ a ha ↦ ?_)
      (fun γ₂ hγ₂ a ha ↦ ?_)
      (fun hm ↦ hnot12 (hM hm))
      (fun c hc hm ↦ hnot12 (hρ c hc hm))
    · rcases mem_rdec_exists hγ₁ with ⟨δ₁, hδ₁, _, hr⟩
      rw [hr] at ha
      exact (hws_mid.freeVars_earlier_notMem δ₁ hδ₁).1 a ha
    · rcases mem_rdec_exists hγ₂ with ⟨δ₂, hδ₂, _, hr⟩
      rw [hr] at ha
      exact fun hm ↦ hnot12 ((wellScoped_freeVars_mem_subset hws δ₂
        (List.mem_append_right _ hδ₂)).1 a ha hm)
  · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [List.singleton_append, rdec_cons_empty he]
    exact hsat

private lemma restrSat_subst_rdec {Δ₁ Δ₂ : Context} {x : Var} {ρ₀ : Restriction} {P N M : Term}
    {ρ : Restriction}
    (hws : Context.WellScoped (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂))
    (hNfv : N.freeVars ⊆ Δ₁.vars)
    (hsat : RestrSat (rdec (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂)) M ρ)
    (hNsat : ρ₀.Nonempty → RestrSat (rdec Δ₁) N ρ₀) :
    RestrSat (rdec (Δ₁ ++ Context.subst Δ₂ x N)) (M.subst x N) (Restriction.subst ρ x N) := by
  have hws_mid : Context.WellScoped (Δ₁.snoc ⟨x, ρ₀, P⟩ ++ Δ₂) := by
    simpa [Context.snoc_eq_append] using hws
  obtain ⟨hws_top, hdisj⟩ := hws_mid.append_disjoint
  obtain ⟨hws₁, hx₁, _, _⟩ := hws_top.snoc_inv
  have hdisj_vars : ∀ γ₂ ∈ rdec Δ₂, γ₂.var ∉ Δ₁.vars := fun γ₂ hγ₂ hm ↦
    hdisj γ₂.var (by simp [hm]) (vars_rdec_subset Δ₂ (mem_vars_of_mem_rdecl hγ₂))
  have hx₁r : x ∉ (rdec Δ₁).vars := fun hm ↦ hx₁ (vars_rdec_subset Δ₁ hm)
  have hγ₁ : ∀ γ₁ ∈ rdec Δ₁, ∀ a ∈ γ₁.restr, x ∉ a.freeVars := by
    intro γ₁ hγ₁ a ha
    rcases mem_rdec_exists hγ₁ with ⟨δ₁, hδ₁, _, hr⟩
    rw [hr] at ha
    exact (hws_mid.freeVars_earlier_notMem δ₁ hδ₁).1 a ha
  have hNdisj : ∀ γ₂ ∈ rdec Δ₂, γ₂.var ∉ N.freeVars := fun γ₂ hγ₂ hm ↦
    hdisj_vars γ₂ hγ₂ (hNfv hm)
  have hdisj₁ : ∀ γ₁ ∈ rdec Δ₁, ∀ a ∈ γ₁.restr, ∀ γ₂ ∈ rdec Δ₂, γ₂.var ∉ a.freeVars := by
    intro γ₁ hγ₁ a ha γ₂ hγ₂ hm
    rcases mem_rdec_exists hγ₁ with ⟨δ₁, hδ₁, _, hr⟩
    rw [hr] at ha
    exact hdisj_vars γ₂ hγ₂ ((wellScoped_freeVars_mem_subset hws₁ δ₁ hδ₁).1 a ha hm)
  rw [rdec_append] at hsat ⊢
  rw [rdec_subst]
  by_cases hne : ρ₀.Nonempty
  · rw [rdec_cons_nonempty (δ := ⟨x, ρ₀, P⟩) hne] at hsat
    exact RestrSat.subst_at_x hsat (hNsat hne) hx₁r hγ₁ hNdisj hdisj₁
  · have he : ρ₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [rdec_cons_empty (δ := ⟨x, ρ₀, P⟩) he] at hsat
    have hx₂ : x ∉ (rdec Δ₂).vars := fun hm ↦
      hdisj x (by simp) (vars_rdec_subset Δ₂ hm)
    exact RestrSat.subst_no_x hsat hx₁r hx₂ hγ₁ hNdisj hdisj₁

/-! ### Middle and Right Weakening for `HasType` -/

theorem HasType.weak_middle {isFCube : Bool} {R : RuleSet} {Δ₁ Δ₂ : Context} {δ : Decl}
    {M T : Term} (h : HasType isFCube R (Δ₁ ++ Δ₂) M T)
    (hlegal : IsLegalCtx isFCube R (Δ₁.snoc δ)) (hnot₂ : δ.var ∉ Δ₂.vars) :
    HasType isFCube R (Δ₁.snoc δ ++ Δ₂) M T := by
  have aux : ∀ Δ₀ M T, HasType isFCube R Δ₀ M T →
      ∀ (π : VarPerm) (Δ₁ Δ₂ : Context), Context.perm π Δ₀ = Δ₁ ++ Δ₂ →
      IsLegalCtx isFCube R (Δ₁.snoc δ) → δ.var ∉ Δ₂.vars →
      HasType isFCube R (Δ₁.snoc δ ++ Δ₂) (M.perm π) (T.perm π) := by
    intro Δ₀ M T h
    induction h with
    | ax =>
      intro π Δ₁ Δ₂ hΔ hlegal _
      rw [Context.perm_nil] at hΔ
      cases Δ₁ <;> cases Δ₂ <;> simp at hΔ ⊢
      simpa [Context.snoc_eq_append] using hasType_weak_legal hlegal .ax
    | @weak Δ δ₀ A B C D h₁ h₂ ih₁ ih₂ =>
      intro π Δ₁ Δ₂ hΔ hlegal hnot₂
      rw [Context.perm_snoc] at hΔ
      rcases snoc_eq_append_cases hΔ with ⟨rfl, rfl⟩ | ⟨Δ₂', rfl, hΔeq⟩
      · have h₁π := HasType.perm π h₁
        rw [Context.perm_snoc] at h₁π
        simpa using hasType_weak_legal hlegal (.weak h₁π (HasType.perm π h₂))
      · rw [Context.vars_snoc, Decl.perm_var, Finset.mem_insert, not_or] at hnot₂
        rw [Context.snoc_eq_append Δ₂', ← List.append_assoc, ← Context.snoc_eq_append]
        exact .weak
          (by rw [Context.snoc_eq_append, List.append_assoc, ← Context.snoc_eq_append]
              exact ih₁ π Δ₁ (Δ₂'.snoc (δ₀.perm π))
                (by rw [Context.perm_snoc, hΔeq, Context.snoc_eq_append, List.append_assoc,
                  ← Context.snoc_eq_append])
                hlegal (by rw [Context.vars_snoc, Decl.perm_var, Finset.mem_insert, not_or]
                           exact hnot₂))
          (ih₂ π Δ₁ Δ₂' hΔeq hlegal hnot₂.2)
    | @start Δ x ρ A hnot hA hρ hdiam ihA ihρ =>
      intro π Δ₁ Δ₂ hΔ hlegal hnot₂
      rw [Context.perm_snoc] at hΔ
      rcases snoc_eq_append_cases hΔ with ⟨rfl, rfl⟩ | ⟨Δ₂', rfl, hΔeq⟩
      · have hsπ := HasType.perm π (.start hnot hA hρ hdiam)
        rw [Context.perm_snoc] at hsπ
        simpa using hasType_weak_legal hlegal hsπ
      · rw [Context.vars_snoc, Decl.perm_var, Finset.mem_insert, not_or] at hnot₂
        rw [Context.snoc_eq_append Δ₂', ← List.append_assoc, ← Context.snoc_eq_append,
          Decl.perm_def, Term.perm_var]
        have hnot' : π.apply x ∉ (Δ₁.snoc δ ++ Δ₂').vars := by
          have hpx : π.apply x ∉ (Δ₁ ++ Δ₂').vars := by
            rw [← hΔeq]
            simpa [Context.mem_vars_perm_iff] using hnot
          simp only [Context.vars_append, Context.vars_snoc, Finset.mem_union,
            Finset.mem_insert, not_or] at hpx ⊢
          exact ⟨⟨Ne.symm hnot₂.1, hpx.1⟩, hpx.2⟩
        have hA' := ihA π Δ₁ Δ₂' hΔeq hlegal hnot₂.2
        rw [Term.perm_sort, ← VarPerm.sort_apply π x] at hA'
        refine .start hnot' hA' (fun hc hne b' hb' ↦ ?_) (fun hfc ↦ by simp [hdiam hfc])
        rcases Restriction.mem_perm_iff.mp hb' with ⟨b, hb, rfl⟩
        exact ihρ hc (Restriction.perm_nonempty_iff.mp hne) b hb π Δ₁ Δ₂' hΔeq hlegal hnot₂.2
    | @pi Δ x ρ A B ς ς' hB hA _ ihB ihA =>
      intro π Δ₁ Δ₂ hΔ hlegal hnot₂
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort
        ({π.symm.apply δ.var} ∪ Δ.vars ∪ B.freeVars)
      have hzδ : π.apply z ≠ δ.var := fun hm ↦ hz (by
        have : z = π.symm.apply δ.var := by simpa using congrArg π.symm.apply hm
        simp [this])
      have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      let π' := π.comp (VarPerm.swap x z)
      have hΔ' : Context.perm π' Δ = Δ₁ ++ Δ₂ := by
        rw [context_perm_comp, context_perm_swap_eq_self hA.wellScoped.1 hB.snoc_inv.1 hzΔ, hΔ]
      let δz : Decl := ⟨π.apply z, Restriction.perm π ρ, A.perm π⟩
      have hδ' := decl_perm_comp_swap (π := π) ⟨x, ρ, A⟩ hzs rfl hB.wellScoped.1 hzΔ
      have hB' := ihB π' Δ₁ (Δ₂.snoc δz)
        (by rw [Context.perm_snoc, hΔ', hδ', Context.snoc_eq_append, List.append_assoc,
          ← Context.snoc_eq_append])
        hlegal (by rw [Context.vars_snoc, Finset.mem_insert, not_or]; exact ⟨hzδ.symm, hnot₂⟩)
      rw [Context.snoc_eq_append Δ₂, ← List.append_assoc, ← Context.snoc_eq_append,
        Term.perm_sort] at hB'
      have hA' := ihA π Δ₁ Δ₂ hΔ hlegal hnot₂
      rw [Term.perm_sort] at hA'
      rw [Term.perm_sort, term_perm_bind_alpha hzs hzB]
      exact .pi hB' hA' ‹_›
    | @lam Δ δ₀ B' B ς hB' hPi ihB' ihPi =>
      intro π Δ₁ Δ₂ hΔ hlegal hnot₂
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar δ₀.var.sort
        ({π.symm.apply δ.var} ∪ Δ.vars ∪ B'.freeVars ∪ B.freeVars)
      have hzδ : π.apply z ≠ δ.var := fun hm ↦ hz (by
        have : z = π.symm.apply δ.var := by simpa using congrArg π.symm.apply hm
        simp [this])
      have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (by simp [hm])
      have hzB' : z ∉ B'.freeVars := fun hm ↦ hz (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      let π' := π.comp (VarPerm.swap δ₀.var z)
      have hΔ' : Context.perm π' Δ = Δ₁ ++ Δ₂ := by
        rw [context_perm_comp, context_perm_swap_eq_self hPi.wellScoped.1 hB'.snoc_inv.1 hzΔ, hΔ]
      let δz : Decl := ⟨π.apply z, Restriction.perm π δ₀.restr, δ₀.type.perm π⟩
      have hδ' := decl_perm_comp_swap (π := π) δ₀ hzs rfl hB'.wellScoped.1 hzΔ
      have hB'' := ihB' π' Δ₁ (Δ₂.snoc δz)
        (by rw [Context.perm_snoc, hΔ', hδ', Context.snoc_eq_append, List.append_assoc,
          ← Context.snoc_eq_append])
        hlegal (by rw [Context.vars_snoc, Finset.mem_insert, not_or]; exact ⟨hzδ.symm, hnot₂⟩)
      rw [Context.snoc_eq_append Δ₂, ← List.append_assoc, ← Context.snoc_eq_append] at hB''
      have hPi' := ihPi π Δ₁ Δ₂ hΔ hlegal hnot₂
      rw [Term.perm_sort, term_perm_bind_alpha hzs hzB] at hPi'
      rw [term_perm_bind_alpha hzs hzB', term_perm_bind_alpha hzs hzB]
      exact .lam (δ := δz) hB'' hPi'
    | @app Δ x ρ F A C B hF hA hsat ihF ihA =>
      intro π Δ₁ Δ₂ hΔ hlegal hnot₂
      have hF' := ihF π Δ₁ Δ₂ hΔ hlegal hnot₂
      have hA' := ihA π Δ₁ Δ₂ hΔ hlegal hnot₂
      rw [Term.perm_bind, ← Restriction.perm_def] at hF'
      rw [Term.perm_app, Term.perm_subst]
      refine .app hF' hA' fun hc hne ↦ ?_
      have hsatπ := RestrSat.perm π (hsat hc (Restriction.perm_nonempty_iff.mp hne))
      rw [← rdec_perm, hΔ] at hsatπ
      have hws1 : Context.WellScoped (Δ₁.snoc δ) := by
        rw [isLegalCtx_def] at hlegal
        rcases hlegal with ⟨_, _, hl⟩; exact hl.wellScoped.1
      have hws : Context.WellScoped (Δ₁ ++ Δ₂) := by
        rw [← hΔ]; exact (HasType.perm π hA).wellScoped.1
      have hAfv : (A.perm π).freeVars ⊆ (Δ₁ ++ Δ₂).vars := by
        rw [← hΔ]; exact (HasType.perm π hA).wellScoped.2.1
      have hρfv : ∀ c ∈ Restriction.perm π ρ, c.freeVars ⊆ (Δ₁ ++ Δ₂).vars := by
        intro c hc
        have hFfv := (HasType.perm π hF).wellScoped.2.2
        rw [Term.perm_bind, ← Restriction.perm_def, hΔ] at hFfv
        intro u hu
        exact hFfv (Term.mem_freeVars_bind_iff.mpr (Or.inl ⟨c, hc, hu⟩))
      exact restrSat_weak_middle_rdec hws1 hws hnot₂ hAfv hρfv hsatπ
    | @conv Δ A B C ς hA hC hsat hconv ihA ihC =>
      intro π Δ₁ Δ₂ hΔ hlegal hnot₂
      have hA' := ihA π Δ₁ Δ₂ hΔ hlegal hnot₂
      have hC' := ihC π Δ₁ Δ₂ hΔ hlegal hnot₂
      rw [Term.perm_sort] at hC'
      refine .conv hA' hC' (fun hc ↦ ?_) (fun hfc ↦ Term.betaConv_perm π (hconv hfc))
      have hsatπ := RestrSat.perm π (hsat hc)
      rw [← rdec_perm, Restriction.perm_singleton, hΔ] at hsatπ
      have hws1 : Context.WellScoped (Δ₁.snoc δ) := by
        rw [isLegalCtx_def] at hlegal
        rcases hlegal with ⟨_, _, hl⟩; exact hl.wellScoped.1
      have hws : Context.WellScoped (Δ₁ ++ Δ₂) := by
        rw [← hΔ]; exact (HasType.perm π hA).wellScoped.1
      have hBfv : (B.perm π).freeVars ⊆ (Δ₁ ++ Δ₂).vars := by
        rw [← hΔ]; exact (HasType.perm π hA).wellScoped.2.2
      have hCfv : ∀ c ∈ ({C.perm π} : Restriction), c.freeVars ⊆ (Δ₁ ++ Δ₂).vars := by
        intro c hc
        simp only [Finset.mem_singleton] at hc
        subst hc
        rw [← hΔ]; exact (HasType.perm π hC).wellScoped.2.1
      exact restrSat_weak_middle_rdec hws1 hws hnot₂ hBfv hCfv hsatπ
  simpa [context_perm_refl] using aux (Δ₁ ++ Δ₂) M T h VarPerm.refl Δ₁ Δ₂
    (by rw [Context.perm_append, context_perm_refl, context_perm_refl]) hlegal hnot₂

theorem HasType.weak_right_append {isFCube : Bool} {R : RuleSet} {Δ₁ Δ₂ : Context}
    {M T : Term} (h : HasType isFCube R Δ₁ M T)
    (hlegal : IsLegalCtx isFCube R (Δ₁ ++ Δ₂)) :
    HasType isFCube R (Δ₁ ++ Δ₂) M T := by
  induction Δ₂ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton Δ₂ δ ih =>
    rw [← List.append_assoc, ← Context.snoc_eq_append] at hlegal ⊢
    rw [isLegalCtx_def] at hlegal
    obtain ⟨_, _, htop⟩ := hlegal
    have hpre : IsLegalCtx isFCube R (Δ₁ ++ Δ₂) := by
      have ⟨_, hA, _, _⟩ := htop.snoc_inv
      exact hasType_isLegalCtx hA
    exact hasType_weak_legal (hasType_isLegalCtx htop) (ih hpre)

/-! ### Capture-Avoiding Substitution Lemma for `HasType` -/

theorem HasType.subst {isFCube : Bool} {R : RuleSet} {Δ₁ Δ₂ : Context}
    {x : Var} {ρ₀ : Restriction} {P M T N : Term}
    (h : HasType isFCube R (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂) M T)
    (hN : HasType isFCube R Δ₁ N P)
    (hNsat : isFCube = true → ρ₀.Nonempty → RestrSat (rdec Δ₁) N ρ₀) :
    HasType isFCube R (Δ₁ ++ Context.subst Δ₂ x N) (M.subst x N) (T.subst x N) := by
  classical
  have aux : ∀ Δ₀ M T, HasType isFCube R Δ₀ M T →
      ∀ (π : VarPerm) (Δ₁ Δ₂ : Context),
      Context.perm π Δ₀ = Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂ →
      HasType isFCube R Δ₁ N P →
      (isFCube = true → ρ₀.Nonempty → RestrSat (rdec Δ₁) N ρ₀) →
      HasType isFCube R (Δ₁ ++ Context.subst Δ₂ x N)
        ((M.perm π).subst x N) ((T.perm π).subst x N) := by
    intro Δ₀ M T h
    induction h with
    | ax =>
      intro π Δ₁ Δ₂ hΔ _ _
      rw [Context.perm_nil] at hΔ
      cases Δ₁ <;> simp at hΔ
    | @weak Δ δ₀ A B C D h₁ h₂ ih₁ ih₂ =>
      intro π Δ₁ Δ₂ hΔ hN hNsat
      rw [Context.perm_snoc] at hΔ
      rcases snoc_eq_append_cons_cases hΔ with ⟨rfl, hΔeq, hδeq⟩ | ⟨Δ₂', rfl, hΔeq⟩
      · have h₁π := HasType.perm π h₁
        rw [Context.perm_snoc, hΔeq, hδeq] at h₁π
        obtain ⟨hx, _, _, _⟩ := h₁π.snoc_inv
        have h₂π := HasType.perm π h₂
        rw [hΔeq] at h₂π
        obtain ⟨_, hCfv, hDfv⟩ := h₂π.wellScoped
        rw [Context.subst_nil, List.append_nil,
          Term.subst_of_notMem_freeVars (fun hm ↦ hx (hCfv hm)),
          Term.subst_of_notMem_freeVars (fun hm ↦ hx (hDfv hm))]
        exact h₂π
      · rw [Context.subst_snoc, Context.snoc_eq_append (Δ₂'.subst x N),
          ← List.append_assoc, ← Context.snoc_eq_append]
        have h₁' := ih₁ π Δ₁ (Δ₂'.snoc (δ₀.perm π))
          (by rw [Context.perm_snoc, hΔeq, Context.snoc_eq_append, List.append_assoc,
            List.cons_append, ← Context.snoc_eq_append]) hN hNsat
        rw [Context.subst_snoc, Context.snoc_eq_append (Δ₂'.subst x N),
          ← List.append_assoc, ← Context.snoc_eq_append] at h₁'
        exact .weak h₁' (ih₂ π Δ₁ Δ₂' hΔeq hN hNsat)
    | @start Δ y ρ A hnot hA hρ hdiam ihA ihρ =>
      intro π Δ₁ Δ₂ hΔ hN hNsat
      rw [Context.perm_snoc] at hΔ
      rcases snoc_eq_append_cons_cases hΔ with ⟨rfl, hΔeq, hδeq⟩ | ⟨Δ₂', rfl, hΔeq⟩
      · have hyeq : π.apply y = x := by simpa using congrArg Decl.var hδeq
        have hAeq : A.perm π = P := by simpa using congrArg Decl.type hδeq
        have hx : x ∉ Δ₁.vars := by
          rw [← hΔeq, ← hyeq]
          simpa [Context.mem_vars_perm_iff] using hnot
        have hPfv := hN.wellScoped.2.2
        rw [Context.subst_nil, List.append_nil, Term.perm_var, hyeq, Term.subst_var_self,
          hAeq, Term.subst_of_notMem_freeVars (fun hm ↦ hx (hPfv hm))]
        exact hN
      · have hpy : π.apply y ∉ (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂').vars := by
          rw [← hΔeq]
          simpa [Context.mem_vars_perm_iff] using hnot
        have hne : π.apply y ≠ x := fun hm ↦ hpy (by simp [hm])
        have hnot' : π.apply y ∉ (Δ₁ ++ Context.subst Δ₂' x N).vars := by
          simp only [Context.vars_append, Context.vars_subst, Finset.mem_union,
            not_or] at hpy ⊢
          exact ⟨hpy.1, fun hm ↦ hpy.2 (by simp [hm])⟩
        rw [Context.subst_snoc, Context.snoc_eq_append (Δ₂'.subst x N),
          ← List.append_assoc, ← Context.snoc_eq_append,
          Decl.perm_def, Decl.subst_def, Term.perm_var, Term.subst_var_ne hne]
        refine .start hnot' (by simpa [Term.subst_sort] using ihA π Δ₁ Δ₂' hΔeq hN hNsat)
          (fun hc hne' b' hb' ↦ ?_) (fun hfc ↦ by simp [hdiam hfc])
        rw [Restriction.mem_subst_iff] at hb'
        rcases hb' with ⟨b₀, hb₀, rfl⟩
        rcases Restriction.mem_perm_iff.mp hb₀ with ⟨b, hb, rfl⟩
        exact ihρ hc (Restriction.perm_nonempty_iff.mp (Restriction.subst_nonempty_iff.mp hne'))
          b hb π Δ₁ Δ₂' hΔeq hN hNsat
    | @pi Δ y ρ A B ς ς' hB hA _ ihB ihA =>
      intro π Δ₁ Δ₂ hΔ hN hNsat
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar y.sort
        ((insert x N.freeVars).image π.symm.apply ∪ Δ.vars ∪ B.freeVars)
      have hzmem := apply_notMem_of_notMem_image_symm (π := π) (z := z) (s := insert x N.freeVars)
        fun hm ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hzx : π.apply z ≠ x := fun hm ↦ hzmem (by simp [hm])
      have hzN : π.apply z ∉ N.freeVars := fun hm ↦ hzmem (by simp [hm])
      have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      let π' := π.comp (VarPerm.swap y z)
      have hΔ' : Context.perm π' Δ = Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂ := by
        rw [context_perm_comp, context_perm_swap_eq_self hA.wellScoped.1 hB.snoc_inv.1 hzΔ, hΔ]
      let δz : Decl := ⟨π.apply z, Restriction.perm π ρ, A.perm π⟩
      have hδ' := decl_perm_comp_swap (π := π) ⟨y, ρ, A⟩ hzs rfl hB.wellScoped.1 hzΔ
      have hB' := ihB π' Δ₁ (Δ₂.snoc δz)
        (by rw [Context.perm_snoc, hΔ', hδ', Context.snoc_eq_append, List.append_assoc,
          List.cons_append, ← Context.snoc_eq_append]) hN hNsat
      rw [Context.subst_snoc, Decl.subst_def, Context.snoc_eq_append (Δ₂.subst x N),
        ← List.append_assoc, ← Context.snoc_eq_append, Term.perm_sort, Term.subst_sort] at hB'
      have hA' := ihA π Δ₁ Δ₂ hΔ hN hNsat
      rw [Term.perm_sort, Term.subst_sort] at hA' ⊢
      rw [term_perm_bind_alpha hzs hzB, Term.subst_bind .pi hzx hzN, ← Restriction.subst_def]
      exact .pi hB' hA' ‹_›
    | @lam Δ δ₀ B' B ς hB' hPi ihB' ihPi =>
      intro π Δ₁ Δ₂ hΔ hN hNsat
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar δ₀.var.sort
        ((insert x N.freeVars).image π.symm.apply ∪ Δ.vars ∪ B'.freeVars ∪ B.freeVars)
      have hzmem := apply_notMem_of_notMem_image_symm (π := π) (z := z) (s := insert x N.freeVars)
        fun hm ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
      have hzx : π.apply z ≠ x := fun hm ↦ hzmem (by simp [hm])
      have hzN : π.apply z ∉ N.freeVars := fun hm ↦ hzmem (by simp [hm])
      have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (by simp [hm])
      have hzB' : z ∉ B'.freeVars := fun hm ↦ hz (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      let π' := π.comp (VarPerm.swap δ₀.var z)
      have hΔ' : Context.perm π' Δ = Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂ := by
        rw [context_perm_comp, context_perm_swap_eq_self hPi.wellScoped.1 hB'.snoc_inv.1 hzΔ, hΔ]
      let δz : Decl := ⟨π.apply z, Restriction.perm π δ₀.restr, δ₀.type.perm π⟩
      have hδ' := decl_perm_comp_swap (π := π) δ₀ hzs rfl hB'.wellScoped.1 hzΔ
      have hB'' := ihB' π' Δ₁ (Δ₂.snoc δz)
        (by rw [Context.perm_snoc, hΔ', hδ', Context.snoc_eq_append, List.append_assoc,
          List.cons_append, ← Context.snoc_eq_append]) hN hNsat
      rw [Context.subst_snoc, Context.snoc_eq_append (Δ₂.subst x N), ← List.append_assoc,
        ← Context.snoc_eq_append] at hB''
      have hPi' := ihPi π Δ₁ Δ₂ hΔ hN hNsat
      rw [Term.perm_sort, Term.subst_sort, term_perm_bind_alpha hzs hzB,
        Term.subst_bind .pi hzx hzN, ← Restriction.subst_def] at hPi'
      rw [term_perm_bind_alpha hzs hzB', Term.subst_bind .lam hzx hzN, ← Restriction.subst_def,
        term_perm_bind_alpha hzs hzB, Term.subst_bind .pi hzx hzN, ← Restriction.subst_def]
      have hlam := HasType.lam (δ := δz.subst x N) hB'' (by simpa [Decl.subst_def] using hPi')
      simpa [Decl.subst_def] using hlam
    | @app Δ y ρ F A C B hF hA hsat ihF ihA =>
      intro π Δ₁ Δ₂ hΔ hN hNsat
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar y.sort
        ((insert x N.freeVars).image π.symm.apply ∪ B.freeVars)
      have hzmem := apply_notMem_of_notMem_image_symm (π := π) (z := z) (s := insert x N.freeVars)
        fun hm ↦ hz (Finset.mem_union_left _ hm)
      have hzx : π.apply z ≠ x := fun hm ↦ hzmem (by simp [hm])
      have hzN : π.apply z ∉ N.freeVars := fun hm ↦ hzmem (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      have hF' := ihF π Δ₁ Δ₂ hΔ hN hNsat
      have hA' := ihA π Δ₁ Δ₂ hΔ hN hNsat
      rw [term_perm_bind_alpha hzs hzB, Term.subst_bind .pi hzx hzN, ← Restriction.subst_def] at hF'
      rw [← Term.subst_swapVar_fresh hzs B A hzB, Term.perm_app, Term.subst_app,
        Term.perm_subst, Term.swapVar_def, ← Term.perm_comp,
        Term.subst_comm _ (A.perm π) N hzx hzN]
      refine .app hF' hA' fun hc hne ↦ ?_
      have hne' : (Restriction.perm π ρ).Nonempty := Restriction.subst_nonempty_iff.mp hne
      have hsatπ := RestrSat.perm π (hsat hc (Restriction.perm_nonempty_iff.mp hne'))
      rw [← rdec_perm, hΔ] at hsatπ
      have hws : Context.WellScoped (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂) := by
        rw [← hΔ]; exact (HasType.perm π hA).wellScoped.1
      exact restrSat_subst_rdec hws hN.wellScoped.2.1 hsatπ (hNsat hc)
    | @conv Δ A B C ς hA hC hsat hconv ihA ihC =>
      intro π Δ₁ Δ₂ hΔ hN hNsat
      have hA' := ihA π Δ₁ Δ₂ hΔ hN hNsat
      have hC' := ihC π Δ₁ Δ₂ hΔ hN hNsat
      rw [Term.perm_sort, Term.subst_sort] at hC'
      refine .conv hA' hC' (fun hc ↦ ?_) (fun hfc ↦ Term.betaConv_subst_left x N
        (Term.betaConv_perm π (hconv hfc)))
      have hsatπ := RestrSat.perm π (hsat hc)
      rw [← rdec_perm, Restriction.perm_singleton, hΔ] at hsatπ
      have hws : Context.WellScoped (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂) := by
        rw [← hΔ]; exact (HasType.perm π hA).wellScoped.1
      have hres := restrSat_subst_rdec hws hN.wellScoped.2.1 hsatπ (hNsat hc)
      rwa [Restriction.subst_def, Finset.image_singleton] at hres
  simpa [context_perm_refl] using aux (Δ₁ ++ ⟨x, ρ₀, P⟩ :: Δ₂) M T h VarPerm.refl Δ₁ Δ₂
    (by rw [Context.perm_append, context_perm_refl, Context.perm_cons, Decl.perm_refl,
      context_perm_refl]) hN hNsat

end

end Papers.arxiv_2405_00440
