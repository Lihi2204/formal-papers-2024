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
# Zero-Premise and Symbol-Preserving One-Premise Biased Tableau Steps

This module proves the interpolant construction steps for all zero-premise rules (`ned`, `refObj`,
`refJ`) and all symbol-preserving one-premise rules (`negElim`, `negNeg`, `conj`, `negConj`, `gl`,
`negGl`, `down`, `negDown`, `eqRule`, `negEq`, `iota1T`) of $\mathscr{TC}'_\bot$
(`CalculusVariant.tchflkPrimeAtBot`).

## Main declarations

- `Papers.arxiv_2412_01484.biasedInterp_ned`, `biasedInterp_refObj_left`,
  `biasedInterp_refObj_right`, `biasedInterp_refJ_left`, `biasedInterp_refJ_right`: zero-premise
  rule combinators.
- `Papers.arxiv_2412_01484.biasedInterp_negElim_left`, `biasedInterp_negElim_right`,
  `biasedInterp_negNeg_left`, `biasedInterp_negNeg_right`, `biasedInterp_conj_left`,
  `biasedInterp_conj_right`, `biasedInterp_negConj_left`, `biasedInterp_negConj_right`,
  `biasedInterp_gl_left`, `biasedInterp_gl_right`, `biasedInterp_negGl_left`,
  `biasedInterp_negGl_right`, `biasedInterp_down_left`, `biasedInterp_down_right`,
  `biasedInterp_negDown_left`, `biasedInterp_negDown_right`, `biasedInterp_eqRule_left`,
  `biasedInterp_eqRule_right`, `biasedInterp_negEq_left`, `biasedInterp_negEq_right`,
  `biasedInterp_iota1T_left`, `biasedInterp_iota1T_right`: pure one-premise combinators.

## Source correspondence

- `main.tex`: zero-premise and
  symbol-preserving one-premise steps in biased tableau interpolation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

/-! ### Zero-Premise Rules (`ned`, `refObj`, `refJ`) -/

section ZeroPremise

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Interpolant step for `ned` (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_ned {L R : Set (Form Pred Cons Nom)} {a : ℕ}
    (ha : a ∉ BranchFVars (L ∪ R)) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.eq (.fvar a) (.fvar a)}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset :=
    hχ.preds_subset.trans (Set.inter_subset_inter_left _
      (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ hp ↦ by
        rcases mem_branchPreds_iff.mp hp with ⟨_, rfl, h1⟩; simp at h1)))
  consSet_subset :=
    hχ.consSet_subset.trans (Set.inter_subset_inter_left _
      (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ hc ↦ by
        rcases mem_branchCons_iff.mp hc with ⟨_, rfl, h1⟩; simp at h1)))
  fvars_subset := by
    intro f hf
    have h0 := hχ.fvars_subset hf
    refine ⟨?_, h0.2⟩
    rcases branchFVars_union_subset h0.1 with hL | hC
    · exact hL
    · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl, h1⟩
      simp only [Form.fvars_eq, ObjAtom.fvarSet_fvar, Set.union_self, Set.mem_singleton_iff] at h1
      subst h1
      exact absurd (mem_branchFVars_iff.mpr ⟨_, Set.mem_union_right _
        ((mem_branchFVars_iff.mp h0.2).choose_spec.1),
        (mem_branchFVars_iff.mp h0.2).choose_spec.2⟩) ha
  noms_subset :=
    hχ.noms_subset.trans (Set.inter_subset_inter_left _
      (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ hn ↦ by
        rcases mem_branchNoms_iff.mp hn with ⟨_, rfl, h1⟩; simp at h1)))
  left_entails M t v hL := hχ.left_entails M t v fun γ hγ ↦ by
    rcases hγ with hL' | rfl
    · exact hL γ hL'
    · simp
  right_refutes := hχ.right_refutes

/-- Interpolant step for `refObj` on the left side (`b ∈ BranchObjAtoms L`). -/
lemma biasedInterp_refObj_left {L R : Set (Form Pred Cons Nom)} {b : ObjAtom Cons}
    (hb : b ∈ BranchObjAtoms L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.eq b b}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_left hχ
    (fun _ hp ↦ by rcases mem_branchPreds_iff.mp hp with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hc ↦ by
      rcases mem_branchCons_iff.mp hc with ⟨_, rfl, h1⟩
      simp only [Form.consSet_eq, Set.union_self] at h1
      exact objAtom_consSet_subset_branch hb h1)
    (fun _ ha ↦ by
      rcases mem_branchFVars_iff.mp ha with ⟨_, rfl, h1⟩
      simp only [Form.fvars_eq, Set.union_self] at h1
      exact objAtom_fvarSet_subset_branch hb h1)
    (fun _ hn ↦ by rcases mem_branchNoms_iff.mp hn with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ _ _ _ _ hγ ↦ by rcases Set.mem_singleton_iff.mp hγ with rfl; simp)

/-- Interpolant step for `refObj` on the right side (`b ∈ BranchObjAtoms R`). -/
lemma biasedInterp_refObj_right {L R : Set (Form Pred Cons Nom)} {b : ObjAtom Cons}
    (hb : b ∈ BranchObjAtoms R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.eq b b}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (fun _ hp ↦ by rcases mem_branchPreds_iff.mp hp with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hc ↦ by
      rcases mem_branchCons_iff.mp hc with ⟨_, rfl, h1⟩
      simp only [Form.consSet_eq, Set.union_self] at h1
      exact objAtom_consSet_subset_branch hb h1)
    (fun _ ha ↦ by
      rcases mem_branchFVars_iff.mp ha with ⟨_, rfl, h1⟩
      simp only [Form.fvars_eq, Set.union_self] at h1
      exact objAtom_fvarSet_subset_branch hb h1)
    (fun _ hn ↦ by rcases mem_branchNoms_iff.mp hn with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ _ _ _ _ hδ ↦ by rcases Set.mem_singleton_iff.mp hδ with rfl; simp)

/-- Interpolant step for `refJ` on the left side (`j ∈ BranchNoms L`). -/
lemma biasedInterp_refJ_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    (hj : j ∈ BranchNoms L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j (.tenseAtom (.nom j))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_left hχ
    (fun _ hp ↦ by rcases mem_branchPreds_iff.mp hp with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hc ↦ by rcases mem_branchCons_iff.mp hc with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hf ↦ by rcases mem_branchFVars_iff.mp hf with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hk ↦ by
      rcases mem_branchNoms_iff.mp hk with ⟨_, rfl, h1⟩
      simp only [Form.noms_atAtom, Form.noms_tenseAtom, TenseAtom.nomSet_nom, Set.union_self,
        Set.mem_singleton_iff] at h1
      exact h1 ▸ hj)
    (fun _ _ _ _ _ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl
      rw [sat_atNom_iff, sat_tenseNom_iff])

/-- Interpolant step for `refJ` on the right side (`j ∈ BranchNoms R`). -/
lemma biasedInterp_refJ_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    (hj : j ∈ BranchNoms R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j (.tenseAtom (.nom j))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (fun _ hp ↦ by rcases mem_branchPreds_iff.mp hp with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hc ↦ by rcases mem_branchCons_iff.mp hc with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hf ↦ by rcases mem_branchFVars_iff.mp hf with ⟨_, rfl, h1⟩; simp at h1)
    (fun _ hk ↦ by
      rcases mem_branchNoms_iff.mp hk with ⟨_, rfl, h1⟩
      simp only [Form.noms_atAtom, Form.noms_tenseAtom, TenseAtom.nomSet_nom, Set.union_self,
        Set.mem_singleton_iff] at h1
      exact h1 ▸ hj)
    (fun _ _ _ _ _ hδ ↦ by
      rcases Set.mem_singleton_iff.mp hδ with rfl
      rw [sat_atNom_iff, sat_tenseNom_iff])

end ZeroPremise

/-! ### Pure Symbol-Preserving One-Premise Rules -/

section PureOnePremise

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Interpolant step for `negElim` on the left side. -/
lemma biasedInterp_negElim_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.neg φ) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j φ)}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by rw [sat_atNom_iff, sat_neg] at h0; rwa [sat_neg, sat_atNom_iff]) hχ

/-- Interpolant step for `negElim` on the right side. -/
lemma biasedInterp_negElim_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.neg φ) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j φ)}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by rw [sat_atNom_iff, sat_neg] at h0; rwa [sat_neg, sat_atNom_iff]) hχ

/-- Interpolant step for `negNeg` on the left side. -/
lemma biasedInterp_negNeg_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.neg φ)) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j φ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_neg, not_not] at h0; rwa [sat_atNom_iff]) hχ

/-- Interpolant step for `negNeg` on the right side. -/
lemma biasedInterp_negNeg_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.neg φ)) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j φ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_neg, not_not] at h0; rwa [sat_atNom_iff]) hχ

/-- Interpolant step for `conj` on the left side. -/
lemma biasedInterp_conj_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ ψ : Form Pred Cons Nom} (hp : .atNom j (.and φ ψ) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j φ, .atNom j ψ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_left hχ
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchPreds_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchCons_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchFVars_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))
    (fun M t v hL _ hγ ↦ by
      have h0 := hL _ hp; rw [sat_atNom_iff, sat_and] at h0
      rcases hγ with rfl | rfl
      · rw [sat_atNom_iff]; exact h0.1
      · rw [sat_atNom_iff]; exact h0.2)

/-- Interpolant step for `conj` on the right side. -/
lemma biasedInterp_conj_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ ψ : Form Pred Cons Nom} (hp : .atNom j (.and φ ψ) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j φ, .atNom j ψ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchPreds_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchCons_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchFVars_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl | rfl, h1⟩ <;>
        exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))
    (fun M t v hR _ hδ ↦ by
      have h0 := hR _ hp; rw [sat_atNom_iff, sat_and] at h0
      rcases hδ with rfl | rfl
      · rw [sat_atNom_iff]; exact h0.1
      · rw [sat_atNom_iff]; exact h0.2)

/-- Interpolant step for `negConj` on the left side. -/
lemma biasedInterp_negConj_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ ψ : Form Pred Cons Nom} (hp : .neg (.atNom j (.and φ ψ)) ∈ L)
    {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j φ)}) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j ψ)}) R χ₂) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (χ₁.or χ₂) :=
  biasedInterp_or_two_left h₁ h₂
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchPreds_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchPreds_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchCons_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchCons_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchFVars_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchFVars_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))
    (fun M t v hL ↦ by
      have h0 := hL _ hp; rw [sat_neg, sat_atNom_iff, sat_and, not_and_or] at h0
      rcases h0 with h0 | h0
      · exact .inl fun _ h ↦ by
          rcases Set.mem_singleton_iff.mp h with rfl; rwa [sat_neg, sat_atNom_iff]
      · exact .inr fun _ h ↦ by
          rcases Set.mem_singleton_iff.mp h with rfl; rwa [sat_neg, sat_atNom_iff])

/-- Interpolant step for `negConj` on the right side. -/
lemma biasedInterp_negConj_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {φ ψ : Form Pred Cons Nom} (hp : .neg (.atNom j (.and φ ψ)) ∈ R)
    {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j φ)}) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j ψ)}) χ₂) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (χ₁.and χ₂) :=
  biasedInterp_and_two_right h₁ h₂
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchPreds_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchPreds_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchCons_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchCons_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchFVars_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchFVars_of_mem hp (by simp_all))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩
      exact mem_branchNoms_of_mem hp (by simp at h1 ⊢; tauto))
    (fun M t v hR ↦ by
      have h0 := hR _ hp; rw [sat_neg, sat_atNom_iff, sat_and, not_and_or] at h0
      rcases h0 with h0 | h0
      · exact .inl fun _ h ↦ by
          rcases Set.mem_singleton_iff.mp h with rfl; rwa [sat_neg, sat_atNom_iff]
      · exact .inr fun _ h ↦ by
          rcases Set.mem_singleton_iff.mp h with rfl; rwa [sat_neg, sat_atNom_iff])

/-- Interpolant step for `gl` on the left side. -/
lemma biasedInterp_gl_left {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j₁ (.atNom j₂ φ) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j₂ φ}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simp only [Form.noms_atAtom, TenseAtom.nomSet_nom] at h ⊢; tauto)
    (fun M t v h0 ↦ by rw [sat_atNom_iff, sat_atNom_iff] at h0; rwa [sat_atNom_iff]) hχ

/-- Interpolant step for `gl` on the right side. -/
lemma biasedInterp_gl_right {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp : .atNom j₁ (.atNom j₂ φ) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j₂ φ}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simp only [Form.noms_atAtom, TenseAtom.nomSet_nom] at h ⊢; tauto)
    (fun M t v h0 ↦ by rw [sat_atNom_iff, sat_atNom_iff] at h0; rwa [sat_atNom_iff]) hχ

/-- Interpolant step for `negGl` on the left side. -/
lemma biasedInterp_negGl_left {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j₁ (.atNom j₂ φ)) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ φ)}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simp only [Form.noms_neg, Form.noms_atAtom, TenseAtom.nomSet_nom] at h ⊢; tauto)
    (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_atNom_iff] at h0; rwa [sat_neg, sat_atNom_iff]) hχ

/-- Interpolant step for `negGl` on the right side. -/
lemma biasedInterp_negGl_right {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j₁ (.atNom j₂ φ)) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ φ)}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simp only [Form.noms_neg, Form.noms_atAtom, TenseAtom.nomSet_nom] at h ⊢; tauto)
    (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_atNom_iff] at h0; rwa [sat_neg, sat_atNom_iff]) hχ

/-- Interpolant step for `down` on the left side. -/
lemma biasedInterp_down_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.down x φ) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j (φ.substTVar x (.nom j))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simpa using noms_substTVar_nom_atNom_subset h)
    (fun M t v h0 ↦ by
      rw [sat_atNom_iff, sat_down] at h0
      rw [sat_atNom_iff, sat_substTVar_nom]; exact h0) hχ

/-- Interpolant step for `down` on the right side. -/
lemma biasedInterp_down_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.down x φ) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j (φ.substTVar x (.nom j))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simpa using noms_substTVar_nom_atNom_subset h)
    (fun M t v h0 ↦ by
      rw [sat_atNom_iff, sat_down] at h0
      rw [sat_atNom_iff, sat_substTVar_nom]; exact h0) hχ

/-- Interpolant step for `negDown` on the left side. -/
lemma biasedInterp_negDown_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.down x φ)) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (φ.substTVar x (.nom j)))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by
      rw [Form.noms_neg] at h
      simpa using noms_substTVar_nom_atNom_subset h)
    (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_down] at h0
      rw [sat_neg, sat_atNom_iff, sat_substTVar_nom]; exact h0) hχ

/-- Interpolant step for `negDown` on the right side. -/
lemma biasedInterp_negDown_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .neg (.atNom j (.down x φ)) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (φ.substTVar x (.nom j)))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by
      rw [Form.noms_neg] at h
      simpa using noms_substTVar_nom_atNom_subset h)
    (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_down] at h0
      rw [sat_neg, sat_atNom_iff, sat_substTVar_nom]; exact h0) hχ

/-- Interpolant step for `eqRule` on the left side. -/
lemma biasedInterp_eqRule_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {b₁ b₂ : ObjAtom Cons} (hp : .atNom j (.eq b₁ b₂) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.eq b₁ b₂}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by rw [sat_eq]; rwa [sat_atNom_iff, sat_eq] at h0) hχ

/-- Interpolant step for `eqRule` on the right side. -/
lemma biasedInterp_eqRule_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {b₁ b₂ : ObjAtom Cons} (hp : .atNom j (.eq b₁ b₂) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.eq b₁ b₂}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by rw [sat_eq]; rwa [sat_atNom_iff, sat_eq] at h0) hχ

/-- Interpolant step for `negEq` on the left side. -/
lemma biasedInterp_negEq_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {b₁ b₂ : ObjAtom Cons} (hp : .neg (.atNom j (.eq b₁ b₂)) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neq b₁ b₂}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by rw [sat_neq]; rwa [sat_neg, sat_atNom_iff, sat_eq] at h0) hχ

/-- Interpolant step for `negEq` on the right side. -/
lemma biasedInterp_negEq_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    {b₁ b₂ : ObjAtom Cons} (hp : .neg (.atNom j (.eq b₁ b₂)) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neq b₁ b₂}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp) (by simp)
    (fun M t v h0 ↦ by rw [sat_neq]; rwa [sat_neg, sat_atNom_iff, sat_eq] at h0) hχ

/-- Interpolant step for `iota1T` on the left side. -/
lemma biasedInterp_iota1T_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.tenseIota x φ) ∈ L) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j (φ.substTVar x (.nom j))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simpa using noms_substTVar_nom_atNom_subset h)
    (fun M t v h0 ↦ by
      rw [sat_atNom_iff, sat_tenseIota] at h0
      rw [sat_atNom_iff, sat_substTVar_nom]; exact h0.1) hχ

/-- Interpolant step for `iota1T` on the right side. -/
lemma biasedInterp_iota1T_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j (.tenseIota x φ) ∈ R) {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j (φ.substTVar x (.nom j))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simp) (by simp)
    (fun _ h ↦ by simpa using noms_substTVar_nom_atNom_subset h)
    (fun M t v h0 ↦ by
      rw [sat_atNom_iff, sat_tenseIota] at h0
      rw [sat_atNom_iff, sat_substTVar_nom]; exact h0.1) hχ

end PureOnePremise

end Papers.arxiv_2412_01484
