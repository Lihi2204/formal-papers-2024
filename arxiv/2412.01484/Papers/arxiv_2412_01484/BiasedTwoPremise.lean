module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.BiasedHelpers

/-!
# Two-Premise Biased Tableau Steps

This module proves the interpolant construction steps for all two-premise tableau rules
(`negFuture`, `negPast`, `nomRule`, `bridge`, `replRule`) across all four premise-side
combinations (`ll`, `rr`, `lr`, `rl`), together with `IsObjRepl` non-occurrence and branch-form
preservation helpers.

## Main declarations

- `Papers.arxiv_2412_01484.Form.IsObjRepl.eq_of_notMem`,
  `Papers.arxiv_2412_01484.IsBranchForm.of_isObjRepl`: partial-replacement invariance helpers
  (complementing `Form.IsObjRepl.{preds_eq, noms_eq, consSet_subset, fvars_subset}` re-exported
  from `BiasedHelpers`).
- `Papers.arxiv_2412_01484.biasedInterp_negFuture_ll`, `_rr`, `_lr`, `_rl`: two-premise
  interpolant steps for `negFuture`.
- `Papers.arxiv_2412_01484.biasedInterp_negPast_ll`, `_rr`, `_lr`, `_rl`: two-premise
  interpolant steps for `negPast`.
- `Papers.arxiv_2412_01484.biasedInterp_nomRule_ll`, `_rr`, `_lr`, `_rl`: two-premise
  interpolant steps for `nomRule`.
- `Papers.arxiv_2412_01484.biasedInterp_bridge_ll`, `_rr`, `_lr`, `_rl`: two-premise
  interpolant steps for `bridge`.
- `Papers.arxiv_2412_01484.biasedInterp_replRule_ll`, `_rr`, `_lr`, `_rl`: two-premise
  interpolant steps for `replRule`.

## Source correspondence

- `main.tex`: two-premise steps in
  biased tableau interpolation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

/-! ### `IsObjRepl` Non-Occurrence and `IsBranchForm` Preservation -/

section ReplHelpers

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Partial replacement `Form.IsObjRepl b₁ b₂ φ φ'` is the identity when `b₁` (`FVAR ∪ CONS`)
does not occur in `φ`. -/
lemma Form.IsObjRepl.eq_of_notMem {b₁ b₂ : ObjAtom Cons} (hb₁ : b₁.isFreeOrCons = true)
    {φ φ' : Form Pred Cons Nom} (hc : ∀ c ∈ b₁.consSet, c ∉ φ.consSet)
    (hf : ∀ a ∈ b₁.fvarSet, a ∉ φ.fvars) (h : Form.IsObjRepl b₁ b₂ φ φ') : φ' = φ := by
  have hnot : b₁ ∉ BranchObjAtoms ({φ} : Set (Form Pred Cons Nom)) := by
    intro hm
    rcases mem_branchObjAtoms_iff.mp hm with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc'⟩
    · rcases mem_branchFVars_iff.mp ha with ⟨_, hψ, ha'⟩
      rw [Set.mem_singleton_iff] at hψ; subst hψ; exact hf a (by simp) ha'
    · rcases mem_branchCons_iff.mp hc' with ⟨_, hψ, hc''⟩
      rw [Set.mem_singleton_iff] at hψ; subst hψ; exact hc c (by simp) hc''
  exact isObjRepl_eq_self_of_notMem_branchObjAtoms hb₁ hnot (Set.mem_singleton φ) h

/-- Partial object replacement preserves `IsBranchForm`. -/
lemma IsBranchForm.of_isObjRepl {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (hb : IsBranchForm φ) (h : Form.IsObjRepl b₁ b₂ φ φ') : IsBranchForm φ' := by
  cases hb with
  | bot => cases h; exact .bot
  | eq _ _ => cases h; exact .eq _ _
  | neq _ _ =>
    rw [Form.neq_def] at h
    cases h with | neg h1 => cases h1 with | eq _ _ => rw [← Form.neq_def]; exact .neq _ _
  | atNom j _ => cases h with | atAtom _ _ => exact .atNom j _
  | negAtNom j _ =>
    cases h with | neg h1 => cases h1 with | atAtom _ _ => exact .negAtNom j _

end ReplHelpers

/-! ### Generic Nominal Two-Premise Combinators -/

section NominalTwoPremise

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

private lemma noFreeBinders_and {φ ψ : Form Pred Cons Nom}
    (h₁ : φ.NoFreeBinders) (h₂ : ψ.NoFreeBinders) :
    (.and φ ψ : Form Pred Cons Nom).NoFreeBinders := by
  rw [Form.noFreeBinders_iff] at h₁ h₂ ⊢
  simp [h₁.1, h₂.1, h₁.2, h₂.2]

private lemma noFreeBinders_imp {φ ψ : Form Pred Cons Nom}
    (h₁ : φ.NoFreeBinders) (h₂ : ψ.NoFreeBinders) :
    (.imp φ ψ : Form Pred Cons Nom).NoFreeBinders := by
  rw [Form.noFreeBinders_iff] at h₁ h₂ ⊢
  simp [h₁.1, h₂.1, h₁.2, h₂.2]

private lemma branchPreds_singleton_subset {B : Set (Form Pred Cons Nom)}
    {A C : Form Pred Cons Nom} (hA : A ∈ B) (hC : C.preds ⊆ A.preds) :
    BranchPreds ({C} : Set (Form Pred Cons Nom)) ⊆ BranchPreds B := by
  intro _ h; rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
  exact mem_branchPreds_of_mem hA (hC h1)

private lemma branchCons_singleton_subset {B : Set (Form Pred Cons Nom)}
    {A C : Form Pred Cons Nom} (hA : A ∈ B) (hC : C.consSet ⊆ A.consSet) :
    BranchCons ({C} : Set (Form Pred Cons Nom)) ⊆ BranchCons B := by
  intro _ h; rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
  exact mem_branchCons_of_mem hA (hC h1)

private lemma branchFVars_singleton_subset {B : Set (Form Pred Cons Nom)}
    {A C : Form Pred Cons Nom} (hA : A ∈ B) (hC : C.fvars ⊆ A.fvars) :
    BranchFVars ({C} : Set (Form Pred Cons Nom)) ⊆ BranchFVars B := by
  intro _ h; rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩
  exact mem_branchFVars_of_mem hA (hC h1)

private lemma branchNoms_union_insert_subset {B : Set (Form Pred Cons Nom)} {j : Nom}
    {A C : Form Pred Cons Nom} (hA : A ∈ B) (hC : C.noms ⊆ insert j A.noms) :
    BranchNoms (B ∪ {C}) ⊆ insert j (BranchNoms B) := by
  refine branchNoms_union_subset.trans (Set.union_subset
    (fun _ hk ↦ Set.mem_insert_of_mem _ hk) fun _ h ↦ ?_)
  rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
  rcases hC h1 with rfl | hkA
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hA hkA)

private lemma biasedInterp_nom2_same_left {L R : Set (Form Pred Cons Nom)}
    {A B Q : Form Pred Cons Nom} (hA : A ∈ L) (hB : B ∈ L)
    (hsat : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v A → Sat M t v B → Sat M t v Q)
    {χ : Form Pred Cons Nom} (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {Q}) R χ)
    (hp : Q.preds ⊆ A.preds := by simp) (hc : Q.consSet ⊆ A.consSet := by simp)
    (hf : Q.fvars ⊆ A.fvars := by simp)
    (hn : Q.noms ⊆ B.noms ∪ A.noms := by intro _ h; simp at h ⊢; tauto) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_left hχ
    (branchPreds_singleton_subset hA hp) (branchCons_singleton_subset hA hc)
    (branchFVars_singleton_subset hA hf)
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      rcases hn h1 with hB' | hA'
      · exact mem_branchNoms_of_mem hB hB'
      · exact mem_branchNoms_of_mem hA hA')
    (fun M t v hL _ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl
      exact hsat M t v (hL A hA) (hL B hB))

private lemma biasedInterp_nom2_same_right {L R : Set (Form Pred Cons Nom)}
    {A B Q : Form Pred Cons Nom} (hA : A ∈ R) (hB : B ∈ R)
    (hsat : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v A → Sat M t v B → Sat M t v Q)
    {χ : Form Pred Cons Nom} (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {Q}) χ)
    (hp : Q.preds ⊆ A.preds := by simp) (hc : Q.consSet ⊆ A.consSet := by simp)
    (hf : Q.fvars ⊆ A.fvars := by simp)
    (hn : Q.noms ⊆ B.noms ∪ A.noms := by intro _ h; simp at h ⊢; tauto) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (branchPreds_singleton_subset hA hp) (branchCons_singleton_subset hA hc)
    (branchFVars_singleton_subset hA hf)
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      rcases hn h1 with hB' | hA'
      · exact mem_branchNoms_of_mem hB hB'
      · exact mem_branchNoms_of_mem hA hA')
    (fun M t v hR _ hδ ↦ by
      rcases Set.mem_singleton_iff.mp hδ with rfl
      exact hsat M t v (hR A hA) (hR B hB))

private lemma biasedInterp_nom2_cross_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {A B Q : Form Pred Cons Nom} (hA : A ∈ L) (hB : B ∈ R)
    (hsat : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v A → Sat M t v B → Sat M t v Q)
    {χ : Form Pred Cons Nom} (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {Q}) R χ)
    (hnfbB : B.NoFreeBinders := by simp [Form.noFreeBinders_iff])
    (hpB : B.preds = ∅ := by simp) (hcB : B.consSet = ∅ := by simp)
    (hfB : B.fvars = ∅ := by simp)
    (hpQ : Q.preds ⊆ A.preds := by simp) (hcQ : Q.consSet ⊆ A.consSet := by simp)
    (hfQ : Q.fvars ⊆ A.fvars := by simp)
    (hnB : B.noms ⊆ insert j A.noms := by intro _ h; simp at h ⊢; tauto)
    (hnQ : Q.noms ⊆ insert j A.noms := by intro _ h; simp at h ⊢; tauto) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  refine biasedInterp_elim_opt_nom_left (j := j) (χ := B.imp χ)
    (noFreeBinders_imp hnfbB hχ.noFreeBinders) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Form.preds_imp, hpB, Set.empty_union]
    exact hχ.preds_subset.trans (Set.inter_subset_inter_left _
      (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl
        (branchPreds_singleton_subset hA hpQ))))
  · rw [Form.consSet_imp, hcB, Set.empty_union]
    exact hχ.consSet_subset.trans (Set.inter_subset_inter_left _
      (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl
        (branchCons_singleton_subset hA hcQ))))
  · rw [Form.fvars_imp, hfB, Set.empty_union]
    exact hχ.fvars_subset.trans (Set.inter_subset_inter_left _
      (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl
        (branchFVars_singleton_subset hA hfQ))))
  · rw [Form.noms_imp]
    refine Set.union_subset (fun k hk ↦ ⟨?_, mem_branchNoms_of_mem hB hk⟩)
      (hχ.noms_subset.trans (Set.inter_subset_inter_left _
        (branchNoms_union_insert_subset hA hnQ)))
    rcases hnB hk with rfl | hkA
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hA hkA)
  · intro M t v hL
    rw [sat_imp]
    intro hBsat
    refine hχ.left_entails M t v fun γ hγ ↦ ?_
    rcases hγ with hγ | rfl
    · exact hL γ hγ
    · exact hsat M t v (hL A hA) hBsat
  · intro M t v himp hR
    rw [sat_imp] at himp
    exact hχ.right_refutes M t v (himp (hR B hB)) hR

private lemma biasedInterp_nom2_cross_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {A B Q : Form Pred Cons Nom} (hA : A ∈ R) (hB : B ∈ L)
    (hsat : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v A → Sat M t v B → Sat M t v Q)
    {χ : Form Pred Cons Nom} (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {Q}) χ)
    (hnfbB : B.NoFreeBinders := by simp [Form.noFreeBinders_iff])
    (hpB : B.preds = ∅ := by simp) (hcB : B.consSet = ∅ := by simp)
    (hfB : B.fvars = ∅ := by simp)
    (hpQ : Q.preds ⊆ A.preds := by simp) (hcQ : Q.consSet ⊆ A.consSet := by simp)
    (hfQ : Q.fvars ⊆ A.fvars := by simp)
    (hnB : B.noms ⊆ insert j A.noms := by intro _ h; simp at h ⊢; tauto)
    (hnQ : Q.noms ⊆ insert j A.noms := by intro _ h; simp at h ⊢; tauto) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  refine biasedInterp_elim_opt_nom_right (j := j) (χ := B.and χ)
    (noFreeBinders_and hnfbB hχ.noFreeBinders) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Form.preds_and, hpB, Set.empty_union]
    exact hχ.preds_subset.trans (Set.inter_subset_inter_right _
      (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl
        (branchPreds_singleton_subset hA hpQ))))
  · rw [Form.consSet_and, hcB, Set.empty_union]
    exact hχ.consSet_subset.trans (Set.inter_subset_inter_right _
      (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl
        (branchCons_singleton_subset hA hcQ))))
  · rw [Form.fvars_and, hfB, Set.empty_union]
    exact hχ.fvars_subset.trans (Set.inter_subset_inter_right _
      (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl
        (branchFVars_singleton_subset hA hfQ))))
  · rw [Form.noms_and]
    refine Set.union_subset (fun k hk ↦ ⟨mem_branchNoms_of_mem hB hk, ?_⟩)
      (hχ.noms_subset.trans (Set.inter_subset_inter_right _
        (branchNoms_union_insert_subset hA hnQ)))
    rcases hnB hk with rfl | hkA
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hA hkA)
  · intro M t v hL
    rw [sat_and]
    exact ⟨hL B hB, hχ.left_entails M t v hL⟩
  · intro M t v hand hR
    rw [sat_and] at hand
    refine hχ.right_refutes M t v hand.2 fun δ hδ ↦ ?_
    rcases hδ with hδ | rfl
    · exact hR δ hδ
    · exact hsat M t v (hR A hA) hand.1

end NominalTwoPremise

/-! ### Two-Premise Tableau Rules (`negFuture`, `negPast`, `nomRule`, `bridge`) -/

section NominalRules

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

private lemma sat_negFuture_step {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j₁ j₂ : Nom} {φ : Form Pred Cons Nom}
    (h₁ : Sat M t v (.neg (.atNom j₁ (.future φ))))
    (h₂ : Sat M t v (.atNom j₁ (.future (.tenseAtom (.nom j₂))))) :
    Sat M t v (.neg (.atNom j₂ φ)) := by
  rw [sat_neg, sat_atNom_iff, sat_future] at h₁
  rw [sat_atNom_iff, sat_future] at h₂
  rcases h₂ with ⟨s, hprec, hs⟩
  rw [sat_tenseNom_iff] at hs
  subst hs
  rw [sat_neg, sat_atNom_iff]
  exact fun hφ ↦ h₁ ⟨M.interpNom j₂, hprec, hφ⟩

private lemma sat_negPast_step {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j₁ j₂ : Nom} {φ : Form Pred Cons Nom}
    (h₁ : Sat M t v (.neg (.atNom j₁ (.past φ))))
    (h₂ : Sat M t v (.atNom j₂ (.future (.tenseAtom (.nom j₁))))) :
    Sat M t v (.neg (.atNom j₂ φ)) := by
  rw [sat_neg, sat_atNom_iff, sat_past] at h₁
  rw [sat_atNom_iff, sat_future] at h₂
  rcases h₂ with ⟨s, hprec, hs⟩
  rw [sat_tenseNom_iff] at hs
  subst hs
  rw [sat_neg, sat_atNom_iff]
  exact fun hφ ↦ h₁ ⟨M.interpNom j₂, hprec, hφ⟩

private lemma sat_nomRule_step {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j₁ j₂ : Nom} {φ : Form Pred Cons Nom}
    (h₁ : Sat M t v (.atNom j₁ (.tenseAtom (.nom j₂))))
    (h₂ : Sat M t v (.atNom j₁ φ)) :
    Sat M t v (.atNom j₂ φ) := by
  rw [sat_atNom_iff, sat_tenseNom_iff] at h₁
  rw [sat_atNom_iff] at h₂ ⊢
  rwa [← h₁]

private lemma sat_bridge_step {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j₁ j₂ j₃ : Nom}
    (h₁ : Sat M t v (.atNom j₁ (.tenseAtom (.nom j₂))))
    (h₂ : Sat M t v (.atNom j₃ (.future (.tenseAtom (.nom j₁))))) :
    Sat M t v (.atNom j₃ (.future (.tenseAtom (.nom j₂)))) := by
  rw [sat_atNom_iff, sat_tenseNom_iff] at h₁
  rw [sat_atNom_iff, sat_future] at h₂ ⊢
  rcases h₂ with ⟨s, hprec, hs⟩
  rw [sat_tenseNom_iff] at hs
  refine ⟨s, hprec, ?_⟩
  rw [sat_tenseNom_iff]
  exact hs.trans h₁

/-- Interpolant step for `negFuture` (`ll`). -/
lemma biasedInterp_negFuture_ll {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.future φ)) ∈ L)
    (hp₂ : .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ φ)}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_left hp₁ hp₂ (fun _ _ _ ↦ sat_negFuture_step) hχ

/-- Interpolant step for `negFuture` (`rr`). -/
lemma biasedInterp_negFuture_rr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.future φ)) ∈ R)
    (hp₂ : .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ φ)}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_right hp₁ hp₂ (fun _ _ _ ↦ sat_negFuture_step) hχ

/-- Interpolant step for `negFuture` (`lr`). -/
lemma biasedInterp_negFuture_lr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.future φ)) ∈ L)
    (hp₂ : .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ φ)}) R χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_left (j := j₂) hp₁ hp₂ (fun _ _ _ ↦ sat_negFuture_step) hχ

/-- Interpolant step for `negFuture` (`rl`). -/
lemma biasedInterp_negFuture_rl {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.future φ)) ∈ R)
    (hp₂ : .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ φ)}) χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_right (j := j₂) hp₁ hp₂ (fun _ _ _ ↦ sat_negFuture_step) hχ

/-- Interpolant step for `negPast` (`ll`). -/
lemma biasedInterp_negPast_ll {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.past φ)) ∈ L)
    (hp₂ : .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ φ)}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_left hp₁ hp₂ (fun _ _ _ ↦ sat_negPast_step) hχ

/-- Interpolant step for `negPast` (`rr`). -/
lemma biasedInterp_negPast_rr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.past φ)) ∈ R)
    (hp₂ : .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ φ)}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_right hp₁ hp₂ (fun _ _ _ ↦ sat_negPast_step) hχ

/-- Interpolant step for `negPast` (`lr`). -/
lemma biasedInterp_negPast_lr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.past φ)) ∈ L)
    (hp₂ : .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ φ)}) R χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_left (j := j₂) hp₁ hp₂ (fun _ _ _ ↦ sat_negPast_step) hχ

/-- Interpolant step for `negPast` (`rl`). -/
lemma biasedInterp_negPast_rl {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .neg (.atNom j₁ (.past φ)) ∈ R)
    (hp₂ : .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ φ)}) χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_right (j := j₂) hp₁ hp₂ (fun _ _ _ ↦ sat_negPast_step) hχ

/-- Interpolant step for `nomRule` (`ll`). -/
lemma biasedInterp_nomRule_ll {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ L)
    (hp₂ : .atNom j₁ φ ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j₂ φ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_left hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_nomRule_step h₁ h₂) hχ

/-- Interpolant step for `nomRule` (`rr`). -/
lemma biasedInterp_nomRule_rr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ R)
    (hp₂ : .atNom j₁ φ ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j₂ φ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_right hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_nomRule_step h₁ h₂) hχ

/-- Interpolant step for `nomRule` (`lr`). -/
lemma biasedInterp_nomRule_lr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ L)
    (hp₂ : .atNom j₁ φ ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j₂ φ}) χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_right (j := j₂) hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_nomRule_step h₁ h₂) hχ

/-- Interpolant step for `nomRule` (`rl`). -/
lemma biasedInterp_nomRule_rl {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ R)
    (hp₂ : .atNom j₁ φ ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j₂ φ}) R χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_left (j := j₂) hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_nomRule_step h₁ h₂) hχ

/-- Interpolant step for `bridge` (`ll`). -/
lemma biasedInterp_bridge_ll {L R : Set (Form Pred Cons Nom)} {j₁ j₂ j₃ : Nom}
    (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ L)
    (hp₂ : .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom j₃ (.future (.tenseAtom (.nom j₂)))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_left hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_bridge_step h₁ h₂) hχ

/-- Interpolant step for `bridge` (`rr`). -/
lemma biasedInterp_bridge_rr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ j₃ : Nom}
    (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ R)
    (hp₂ : .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom j₃ (.future (.tenseAtom (.nom j₂)))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_nom2_same_right hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_bridge_step h₁ h₂) hχ

/-- Interpolant step for `bridge` (`lr`). -/
lemma biasedInterp_bridge_lr {L R : Set (Form Pred Cons Nom)} {j₁ j₂ j₃ : Nom}
    (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ L)
    (hp₂ : .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom j₃ (.future (.tenseAtom (.nom j₂)))}) χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_right (j := j₂) hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_bridge_step h₁ h₂) hχ

/-- Interpolant step for `bridge` (`rl`). -/
lemma biasedInterp_bridge_rl {L R : Set (Form Pred Cons Nom)} {j₁ j₂ j₃ : Nom}
    (hp₁ : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ R)
    (hp₂ : .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom j₃ (.future (.tenseAtom (.nom j₂)))}) R χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_nom2_cross_left (j := j₂) hp₂ hp₁ (fun _ _ _ h₂ h₁ ↦ sat_bridge_step h₁ h₂) hχ

end NominalRules

/-! ### Partial Replacement Rule (`replRule`) -/

section ReplRule

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

private lemma noFreeBinders_eq {b₁ b₂ : ObjAtom Cons}
    (hb₁ : b₁.isFreeOrCons = true) (hb₂ : b₂.isFreeOrCons = true) :
    (.eq b₁ b₂ : Form Pred Cons Nom).NoFreeBinders := by
  have hbvar : ∀ b : ObjAtom Cons, b.isFreeOrCons = true → b.bvarSet = ∅ := by
    intro b hb
    cases b with
    | fvar _ | cons _ => simp
    | bvar _ => simp at hb
  rw [Form.noFreeBinders_iff]
  simp [hbvar b₁ hb₁, hbvar b₂ hb₂]

private lemma biasedInterp_singleton_mem_left {L R : Set (Form Pred Cons Nom)}
    {φ : Form Pred Cons Nom} (hp : φ ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {φ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl
    (fun _ _ _ h ↦ h) hχ

private lemma biasedInterp_singleton_mem_right {L R : Set (Form Pred Cons Nom)}
    {φ : Form Pred Cons Nom} (hp : φ ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {φ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl
    (fun _ _ _ h ↦ h) hχ

private lemma branchNoms_singleton_subset {B : Set (Form Pred Cons Nom)}
    {A C : Form Pred Cons Nom} (hA : A ∈ B) (hC : C.noms ⊆ A.noms) :
    BranchNoms ({C} : Set (Form Pred Cons Nom)) ⊆ BranchNoms B := by
  intro _ h; rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
  exact mem_branchNoms_of_mem hA (hC h1)

private lemma branchCons_repl_singleton {B : Set (Form Pred Cons Nom)}
    {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (hp₁ : φ ∈ B) (hp₂ : .eq b₁ b₂ ∈ B) (hrepl : Form.IsObjRepl b₁ b₂ φ φ') :
    BranchCons ({φ'} : Set (Form Pred Cons Nom)) ⊆ BranchCons B := by
  intro _ h; rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
  rcases hrepl.consSet_subset h1 with hφ | hb2'
  · exact mem_branchCons_of_mem hp₁ hφ
  · exact mem_branchCons_of_mem hp₂ (by simp [hb2'])

private lemma branchFVars_repl_singleton {B : Set (Form Pred Cons Nom)}
    {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (hp₁ : φ ∈ B) (hp₂ : .eq b₁ b₂ ∈ B) (hrepl : Form.IsObjRepl b₁ b₂ φ φ') :
    BranchFVars ({φ'} : Set (Form Pred Cons Nom)) ⊆ BranchFVars B := by
  intro _ h; rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩
  rcases hrepl.fvars_subset h1 with hφ | hb2'
  · exact mem_branchFVars_of_mem hp₁ hφ
  · exact mem_branchFVars_of_mem hp₂ (by simp [hb2'])

private lemma repl_consSet_mem {B : Set (Form Pred Cons Nom)}
    {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (hp₁ : φ ∈ B) (hb1B : b₁ ∈ BranchObjAtoms B) (hrepl : Form.IsObjRepl b₁ b₂ φ φ')
    {c : Cons} (hc : c ∈ b₁.consSet ∪ b₂.consSet ∨ c ∈ BranchCons (B ∪ {φ'})) :
    c ∈ BranchCons B ∪ (∅ : Set Cons) ∪ b₂.consSet := by
  rcases hc with (hc1 | hc2) | hcB
  · exact .inl (.inl (objAtom_consSet_subset_branch hb1B hc1))
  · exact .inr hc2
  · rcases branchCons_union_subset hcB with hB | hC
    · exact .inl (.inl hB)
    · rcases mem_branchCons_iff.mp hC with ⟨_, rfl, h1⟩
      rcases hrepl.consSet_subset h1 with hφ | hb2'
      · exact .inl (.inl (mem_branchCons_of_mem hp₁ hφ))
      · exact .inr hb2'

private lemma repl_fvars_mem {B : Set (Form Pred Cons Nom)}
    {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (hp₁ : φ ∈ B) (hb1B : b₁ ∈ BranchObjAtoms B) (hrepl : Form.IsObjRepl b₁ b₂ φ φ')
    {a : ℕ} (ha : a ∈ b₁.fvarSet ∪ b₂.fvarSet ∨ a ∈ BranchFVars (B ∪ {φ'})) :
    a ∈ BranchFVars B ∪ (∅ : Set ℕ) ∪ b₂.fvarSet := by
  rcases ha with (hf1 | hf2) | hfB
  · exact .inl (.inl (objAtom_fvarSet_subset_branch hb1B hf1))
  · exact .inr hf2
  · rcases branchFVars_union_subset hfB with hB | hC
    · exact .inl (.inl hB)
    · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl, h1⟩
      rcases hrepl.fvars_subset h1 with hφ | hb2'
      · exact .inl (.inl (mem_branchFVars_of_mem hp₁ hφ))
      · exact .inr hb2'

/-- Interpolant step for `replRule` (`ll`). -/
lemma biasedInterp_replRule_ll {L R : Set (Form Pred Cons Nom)} {b₁ b₂ : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (hp₁ : φ ∈ L) (hp₂ : .eq b₁ b₂ ∈ L)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    (hrepl : Form.IsObjRepl b₁ b₂ φ φ') {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {φ'}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_left hχ
    (branchPreds_singleton_subset hp₁ (by rw [hrepl.preds_eq]))
    (branchCons_repl_singleton hp₁ hp₂ hrepl)
    (branchFVars_repl_singleton hp₁ hp₂ hrepl)
    (branchNoms_singleton_subset hp₁ (by rw [hrepl.noms_eq]))
    (fun M t v hL _ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl
      have heq : evalObjAtom M v b₁ = evalObjAtom M v b₂ := by
        simpa [sat_eq] using hL (.eq b₁ b₂) hp₂
      exact (sat_isObjRepl (mem_branchObjAtoms_isFreeOrCons hb₁)
        (mem_branchObjAtoms_isFreeOrCons hb₂) heq hrepl).mp (hL φ hp₁))

/-- Interpolant step for `replRule` (`rr`). -/
lemma biasedInterp_replRule_rr {L R : Set (Form Pred Cons Nom)} {b₁ b₂ : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (hp₁ : φ ∈ R) (hp₂ : .eq b₁ b₂ ∈ R)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    (hrepl : Form.IsObjRepl b₁ b₂ φ φ') {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {φ'}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (branchPreds_singleton_subset hp₁ (by rw [hrepl.preds_eq]))
    (branchCons_repl_singleton hp₁ hp₂ hrepl)
    (branchFVars_repl_singleton hp₁ hp₂ hrepl)
    (branchNoms_singleton_subset hp₁ (by rw [hrepl.noms_eq]))
    (fun M t v hR _ hδ ↦ by
      rcases Set.mem_singleton_iff.mp hδ with rfl
      have heq : evalObjAtom M v b₁ = evalObjAtom M v b₂ := by
        simpa [sat_eq] using hR (.eq b₁ b₂) hp₂
      exact (sat_isObjRepl (mem_branchObjAtoms_isFreeOrCons hb₁)
        (mem_branchObjAtoms_isFreeOrCons hb₂) heq hrepl).mp (hR φ hp₁))

/-- Interpolant step for `replRule` (`lr`). -/
lemma biasedInterp_replRule_lr {L R : Set (Form Pred Cons Nom)} {b₁ b₂ : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (hp₁ : φ ∈ L) (hp₂ : .eq b₁ b₂ ∈ R)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    (hrepl : Form.IsObjRepl b₁ b₂ φ φ') {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {φ'}) R χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  classical
  have hb₁fc := mem_branchObjAtoms_isFreeOrCons hb₁
  have hb₂fc := mem_branchObjAtoms_isFreeOrCons hb₂
  by_cases hb1L : b₁ ∈ BranchObjAtoms L
  · obtain ⟨χ', hnfb, hp, hc, hf, hn, hl, hr⟩ :=
      biasedInterp_elim_opt_objAtom_left (Sc := ∅) (Sf := ∅) (b := b₂) hb₂fc
        (χ := Form.imp (.eq b₁ b₂) χ)
        (noFreeBinders_imp (noFreeBinders_eq hb₁fc hb₂fc) hχ.noFreeBinders)
        (by
          rw [Form.preds_imp, Form.preds_eq, Set.empty_union]
          exact hχ.preds_subset.trans (Set.inter_subset_inter_left _
            (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl
              (branchPreds_singleton_subset hp₁ (by rw [hrepl.preds_eq]))))))
        (by
          rw [Form.consSet_imp, Form.consSet_eq]
          rintro c (hc12 | hcχ)
          · exact ⟨repl_consSet_mem hp₁ hb1L hrepl (.inl hc12),
              mem_branchCons_of_mem hp₂ (by simp [hc12])⟩
          · exact ⟨repl_consSet_mem hp₁ hb1L hrepl (.inr (hχ.consSet_subset hcχ).1),
              (hχ.consSet_subset hcχ).2⟩)
        (by
          rw [Form.fvars_imp, Form.fvars_eq]
          rintro a (hf12 | hfχ)
          · exact ⟨repl_fvars_mem hp₁ hb1L hrepl (.inl hf12),
              mem_branchFVars_of_mem hp₂ (by simp [hf12])⟩
          · exact ⟨repl_fvars_mem hp₁ hb1L hrepl (.inr (hχ.fvars_subset hfχ).1),
              (hχ.fvars_subset hfχ).2⟩)
        (by
          rw [Form.noms_imp, Form.noms_eq, Set.empty_union]
          exact hχ.noms_subset.trans (Set.inter_subset_inter_left _
            (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl
              (branchNoms_singleton_subset hp₁ (by rw [hrepl.noms_eq]))))))
        (fun M t v hL ↦ by
          rw [sat_imp]
          intro heq
          rw [sat_eq] at heq
          exact hχ.left_entails M t v fun γ hγ ↦ hγ.elim (hL γ)
            (fun h ↦ h ▸ (sat_isObjRepl hb₁fc hb₂fc heq hrepl).mp (hL φ hp₁)))
        (fun M t v himp hR ↦
          hχ.right_refutes M t v ((sat_imp M t v _ _).mp himp (hR (.eq b₁ b₂) hp₂)) hR)
    exact ⟨χ', hnfb, hp, by simpa using hc, by simpa using hf, hn, hl, hr⟩
  · have hφeq : φ' = φ := isObjRepl_eq_self_of_notMem_branchObjAtoms hb₁fc hb1L hp₁ hrepl
    rw [hφeq] at hχ
    exact ⟨χ, biasedInterp_singleton_mem_left hp₁ hχ⟩

/-- Interpolant step for `replRule` (`rl`). -/
lemma biasedInterp_replRule_rl {L R : Set (Form Pred Cons Nom)} {b₁ b₂ : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (hp₁ : φ ∈ R) (hp₂ : .eq b₁ b₂ ∈ L)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    (hrepl : Form.IsObjRepl b₁ b₂ φ φ') {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {φ'}) χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  classical
  have hb₁fc := mem_branchObjAtoms_isFreeOrCons hb₁
  have hb₂fc := mem_branchObjAtoms_isFreeOrCons hb₂
  by_cases hb1R : b₁ ∈ BranchObjAtoms R
  · obtain ⟨χ', hnfb, hp, hc, hf, hn, hl, hr⟩ :=
      biasedInterp_elim_opt_objAtom_right (Sc := ∅) (Sf := ∅) (b := b₂) hb₂fc
        (χ := Form.and (.eq b₁ b₂) χ)
        (noFreeBinders_and (noFreeBinders_eq hb₁fc hb₂fc) hχ.noFreeBinders)
        (by
          rw [Form.preds_and, Form.preds_eq, Set.empty_union]
          exact hχ.preds_subset.trans (Set.inter_subset_inter_right _
            (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl
              (branchPreds_singleton_subset hp₁ (by rw [hrepl.preds_eq]))))))
        (by
          rw [Form.consSet_and, Form.consSet_eq]
          rintro c (hc12 | hcχ)
          · exact ⟨mem_branchCons_of_mem hp₂ (by simp [hc12]),
              repl_consSet_mem hp₁ hb1R hrepl (.inl hc12)⟩
          · exact ⟨(hχ.consSet_subset hcχ).1,
              repl_consSet_mem hp₁ hb1R hrepl (.inr (hχ.consSet_subset hcχ).2)⟩)
        (by
          rw [Form.fvars_and, Form.fvars_eq]
          rintro a (hf12 | hfχ)
          · exact ⟨mem_branchFVars_of_mem hp₂ (by simp [hf12]),
              repl_fvars_mem hp₁ hb1R hrepl (.inl hf12)⟩
          · exact ⟨(hχ.fvars_subset hfχ).1,
              repl_fvars_mem hp₁ hb1R hrepl (.inr (hχ.fvars_subset hfχ).2)⟩)
        (by
          rw [Form.noms_and, Form.noms_eq, Set.empty_union]
          exact hχ.noms_subset.trans (Set.inter_subset_inter_right _
            (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl
              (branchNoms_singleton_subset hp₁ (by rw [hrepl.noms_eq]))))))
        (fun M t v hL ↦ (sat_and M t v _ _).mpr ⟨hL (.eq b₁ b₂) hp₂, hχ.left_entails M t v hL⟩)
        (fun M t v hand hR ↦ by
          rw [sat_and] at hand
          have heq : evalObjAtom M v b₁ = evalObjAtom M v b₂ := by
            simpa [sat_eq] using hand.1
          exact hχ.right_refutes M t v hand.2 fun δ hδ ↦ hδ.elim (hR δ)
            (fun h ↦ h ▸ (sat_isObjRepl hb₁fc hb₂fc heq hrepl).mp (hR φ hp₁)))
    exact ⟨χ', hnfb, hp, by simpa using hc, by simpa using hf, hn, hl, hr⟩
  · have hφeq : φ' = φ := isObjRepl_eq_self_of_notMem_branchObjAtoms hb₁fc hb1R hp₁ hrepl
    rw [hφeq] at hχ
    exact ⟨χ, biasedInterp_singleton_mem_right hp₁ hχ⟩

end ReplRule

end Papers.arxiv_2412_01484
