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
# Parameterized One-Premise and Iota Biased Tableau Steps

This module proves the interpolant preservation steps for the parameterized one-premise and
definite-description rules (`negEx`, `lambdaRule`, `negLambda`, `iota2OPrime`, `negIotaO`,
`iota2TPrime`, `negAtIotaT`) of $\mathscr{TC}'_\bot$ (`CalculusVariant.tchflkPrimeAtBot`).

## Main declarations

- `Papers.arxiv_2412_01484.biasedInterp_negEx_left`,
  `Papers.arxiv_2412_01484.biasedInterp_negEx_right`: negated existential steps.
- `Papers.arxiv_2412_01484.biasedInterp_lambdaRule_left`,
  `Papers.arxiv_2412_01484.biasedInterp_lambdaRule_right`,
  `Papers.arxiv_2412_01484.biasedInterp_negLambda_left`,
  `Papers.arxiv_2412_01484.biasedInterp_negLambda_right`: $\lambda$-atom steps.
- `Papers.arxiv_2412_01484.biasedInterp_iota2OPrime_left`,
  `Papers.arxiv_2412_01484.biasedInterp_iota2OPrime_right`,
  `Papers.arxiv_2412_01484.biasedInterp_negIotaO_left`,
  `Papers.arxiv_2412_01484.biasedInterp_negIotaO_right`: object-description $\iota^o$ steps.
- `Papers.arxiv_2412_01484.biasedInterp_iota2TPrime_left`,
  `Papers.arxiv_2412_01484.biasedInterp_iota2TPrime_right`,
  `Papers.arxiv_2412_01484.biasedInterp_negAtIotaT_left`,
  `Papers.arxiv_2412_01484.biasedInterp_negAtIotaT_right`: tense-description $\iota^t$ steps.

## Source correspondence

- `main.tex`: inductive biased
  tableau interpolant steps for instantiated object-atom and nominal rules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section ParameterizedIotaRules

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

private lemma noFreeBinders_or {φ ψ : Form Pred Cons Nom}
    (hφ : φ.NoFreeBinders) (hψ : ψ.NoFreeBinders) : (φ.or ψ).NoFreeBinders := by
  have h1 := (Form.noFreeBinders_iff _).mp hφ; have h2 := (Form.noFreeBinders_iff _).mp hψ
  rw [Form.noFreeBinders_iff, Form.freeBVars_or, Form.freeTVars_or, h1.1, h2.1, h1.2, h2.2]
  exact ⟨Set.empty_union _, Set.empty_union _⟩

private lemma noFreeBinders_and {φ ψ : Form Pred Cons Nom}
    (hφ : φ.NoFreeBinders) (hψ : ψ.NoFreeBinders) : (φ.and ψ).NoFreeBinders := by
  have h1 := (Form.noFreeBinders_iff _).mp hφ; have h2 := (Form.noFreeBinders_iff _).mp hψ
  rw [Form.noFreeBinders_iff, Form.freeBVars_and, Form.freeTVars_and, h1.1, h2.1, h1.2, h2.2]
  exact ⟨Set.empty_union _, Set.empty_union _⟩

private lemma branchPreds_union_sub {B C : Set (Form Pred Cons Nom)}
    (hC : ∀ φ ∈ C, φ.preds ⊆ BranchPreds B) : BranchPreds (B ∪ C) ⊆ BranchPreds B :=
  branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
    rcases mem_branchPreds_iff.mp h with ⟨φ, hφ, hp⟩; exact hC φ hφ hp)

private lemma branchCons_union_sub {B C : Set (Form Pred Cons Nom)} {S : Set Cons}
    (hC : ∀ φ ∈ C, φ.consSet ⊆ BranchCons B ∪ S) : BranchCons (B ∪ C) ⊆ BranchCons B ∪ S :=
  branchCons_union_subset.trans (Set.union_subset Set.subset_union_left fun _ h ↦ by
    rcases mem_branchCons_iff.mp h with ⟨φ, hφ, hc⟩; exact hC φ hφ hc)

private lemma branchFVars_union_sub {B C : Set (Form Pred Cons Nom)} {S : Set ℕ}
    (hC : ∀ φ ∈ C, φ.fvars ⊆ BranchFVars B ∪ S) : BranchFVars (B ∪ C) ⊆ BranchFVars B ∪ S :=
  branchFVars_union_subset.trans (Set.union_subset Set.subset_union_left fun _ h ↦ by
    rcases mem_branchFVars_iff.mp h with ⟨φ, hφ, hf⟩; exact hC φ hφ hf)

private lemma branchNoms_union_sub_empty {B C : Set (Form Pred Cons Nom)}
    (hC : ∀ φ ∈ C, φ.noms ⊆ BranchNoms B) : BranchNoms (B ∪ C) ⊆ BranchNoms B :=
  branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl fun _ h ↦ by
    rcases mem_branchNoms_iff.mp h with ⟨φ, hφ, hn⟩; exact hC φ hφ hn)

private lemma branchNoms_union_insert {B C : Set (Form Pred Cons Nom)} {j : Nom}
    (hC : ∀ φ ∈ C, φ.noms ⊆ insert j (BranchNoms B)) :
    BranchNoms (B ∪ C) ⊆ insert j (BranchNoms B) :=
  branchNoms_union_subset.trans (Set.union_subset (Set.subset_insert _ _) fun _ h ↦ by
    rcases mem_branchNoms_iff.mp h with ⟨φ, hφ, hn⟩; exact hC φ hφ hn)

private lemma branch_neg_atNom_substBVar {B : Set (Form Pred Cons Nom)} (j : Nom) (x : ℕ)
    (b : ObjAtom Cons) {θ : Form Pred Cons Nom} (φ : Form Pred Cons Nom) (hp : θ ∈ B)
    (hp_sub : φ.preds ⊆ θ.preds) (hc_sub : φ.consSet ⊆ θ.consSet)
    (hf_sub : φ.fvars ⊆ θ.fvars) (hn_sub : φ.noms ⊆ θ.noms) (hj : j ∈ θ.noms) :
    BranchPreds (B ∪ {.neg (.atNom j (φ.substBVar x b))}) ⊆ BranchPreds B ∧
    BranchCons (B ∪ {.neg (.atNom j (φ.substBVar x b))}) ⊆ BranchCons B ∪ b.consSet ∧
    BranchFVars (B ∪ {.neg (.atNom j (φ.substBVar x b))}) ⊆ BranchFVars B ∪ b.fvarSet ∧
    BranchNoms (B ∪ {.neg (.atNom j (φ.substBVar x b))}) ⊆ BranchNoms B := by
  refine ⟨branchPreds_union_sub fun _ h ↦ ?_, branchCons_union_sub fun _ h ↦ ?_,
    branchFVars_union_sub fun _ h ↦ ?_, branchNoms_union_sub_empty fun _ h ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact fun _ hm ↦ mem_branchPreds_of_mem hp (hp_sub (by simpa using hm))
  · rcases Set.mem_singleton_iff.mp h with rfl; intro c hc
    rw [Form.consSet_neg, Form.consSet_atAtom] at hc
    exact (Form.consSet_substBVar_subset x b φ hc).imp
      (fun hm ↦ mem_branchCons_of_mem hp (hc_sub hm)) id
  · rcases Set.mem_singleton_iff.mp h with rfl; intro f hf
    rw [Form.fvars_neg, Form.fvars_atAtom] at hf
    exact (Form.fvars_substBVar_subset x b φ hf).imp
      (fun hm ↦ mem_branchFVars_of_mem hp (hf_sub hm)) id
  · rcases Set.mem_singleton_iff.mp h with rfl; intro k hk
    simp only [Form.noms_neg, Form.noms_atAtom, Form.noms_substBVar, TenseAtom.nomSet_nom,
      Set.mem_union, Set.mem_singleton_iff] at hk
    exact mem_branchNoms_of_mem hp (hk.elim (fun h1 ↦ h1 ▸ hj) (fun h1 ↦ hn_sub h1))

private lemma branch_neg_atNom_sub {B : Set (Form Pred Cons Nom)} (j₂ : Nom)
    {θ : Form Pred Cons Nom} (ξ : Form Pred Cons Nom) (hp : θ ∈ B)
    (hp_sub : ξ.preds ⊆ θ.preds) (hc_sub : ξ.consSet ⊆ θ.consSet)
    (hf_sub : ξ.fvars ⊆ θ.fvars) (hn_sub : ξ.noms ⊆ insert j₂ θ.noms) :
    BranchPreds (B ∪ {.neg (.atNom j₂ ξ)}) ⊆ BranchPreds B ∧
    BranchCons (B ∪ {.neg (.atNom j₂ ξ)}) ⊆ BranchCons B ∧
    BranchFVars (B ∪ {.neg (.atNom j₂ ξ)}) ⊆ BranchFVars B ∧
    BranchNoms (B ∪ {.neg (.atNom j₂ ξ)}) ⊆ insert j₂ (BranchNoms B) := by
  refine ⟨branchPreds_union_sub fun _ h ↦ ?_,
    (branchCons_union_sub (S := ∅) fun _ h ↦ ?_).trans (by simp),
    (branchFVars_union_sub (S := ∅) fun _ h ↦ ?_).trans (by simp),
    branchNoms_union_insert fun _ h ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact fun _ hm ↦ mem_branchPreds_of_mem hp (hp_sub (by simpa using hm))
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact fun _ hm ↦ .inl (mem_branchCons_of_mem hp (hc_sub (by simpa using hm)))
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact fun _ hm ↦ .inl (mem_branchFVars_of_mem hp (hf_sub (by simpa using hm)))
  · rcases Set.mem_singleton_iff.mp h with rfl; intro k hk
    simp only [Form.noms_neg, Form.noms_atAtom, TenseAtom.nomSet_nom, Set.mem_union,
      Set.mem_singleton_iff] at hk
    rcases hk with rfl | hm
    · exact Set.mem_insert _ _
    · exact (hn_sub hm).elim (fun h1 ↦ h1 ▸ Set.mem_insert _ _)
        (fun h1 ↦ Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp h1))

private lemma notMem_branchFVars_left {L R : Set (Form Pred Cons Nom)} {a : ℕ}
    (ha : a ∉ BranchFVars (L ∪ R)) : a ∉ BranchFVars L := fun hm ↦ by
  rcases mem_branchFVars_iff.mp hm with ⟨γ, hγ, h⟩
  exact ha (mem_branchFVars_iff.mpr ⟨γ, Set.mem_union_left _ hγ, h⟩)

private lemma notMem_branchFVars_right {L R : Set (Form Pred Cons Nom)} {a : ℕ}
    (ha : a ∉ BranchFVars (L ∪ R)) : a ∉ BranchFVars R := fun hm ↦ by
  rcases mem_branchFVars_iff.mp hm with ⟨δ, hδ, h⟩
  exact ha (mem_branchFVars_iff.mpr ⟨δ, Set.mem_union_right _ hδ, h⟩)

private lemma evalObjAtom_updateFVar_of_ne {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) {b : ObjAtom Cons} (hb : b.isFreeOrCons = true)
    {a : ℕ} (hne : b ≠ .fvar a) (o : M.frame.Obj) :
    evalObjAtom M (v.updateFVar a o) b = evalObjAtom M v b := by
  cases b with
  | fvar f => have hfa : f ≠ a := fun h ↦ hne (congrArg ObjAtom.fvar h); simp [hfa]
  | cons _ => simp
  | bvar _ => simp at hb

private lemma sat_negEx_substBVar {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} {x : ℕ} {b : ObjAtom Cons}
    {φ : Form Pred Cons Nom} (hb : b.isFreeOrCons = true)
    (h : Sat M t v (.neg (.atNom j (.ex x φ)))) :
    Sat M t v (.neg (.atNom j (φ.substBVar x b))) := by
  rw [sat_neg, sat_atNom_iff, sat_ex] at h; rw [sat_neg, sat_atNom_substBVar_iff hb]
  exact fun hm ↦ h ⟨evalObjAtom M v b, hm⟩

private lemma sat_iota2OPrime_cases {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} {x y : ℕ} {b₁ b₂ : ObjAtom Cons}
    {ψ φ : Form Pred Cons Nom} (hb₁ : b₁.isFreeOrCons = true) (hb₂ : b₂.isFreeOrCons = true)
    (h : Sat M t v (.atNom j (.lambdaIota x ψ y φ))) :
    Sat M t v (.neg (.atNom j (φ.substBVar y b₁))) ∨
      Sat M t v (.neg (.atNom j (φ.substBVar y b₂))) ∨ Sat M t v (.eq b₁ b₂) := by
  rw [sat_atNom_iff, sat_lambdaIota] at h; rcases h with ⟨o, _, _, huniq⟩
  by_cases h1 : Sat M t v (.atNom j (φ.substBVar y b₁))
  · by_cases h2 : Sat M t v (.atNom j (φ.substBVar y b₂))
    · right; right; rw [sat_atNom_substBVar_iff hb₁] at h1; rw [sat_atNom_substBVar_iff hb₂] at h2
      rw [sat_eq, huniq _ h1, huniq _ h2]
    · exact .inr (.inl ((sat_neg M t v _).mpr h2))
  · exact .inl ((sat_neg M t v _).mpr h1)

private lemma sat_iota2TPrime_cases {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j₁ j₂ : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (h : Sat M t v (.atNom j₁ (.tenseIota x φ))) :
    Sat M t v (.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))) ∨
      Sat M t v (.atNom j₁ (.tenseAtom (.nom j₂))) := by
  rw [sat_atNom_iff, sat_tenseIota] at h
  by_cases h2 : Sat M t v (.atNom j₂ (φ.substTVar x (.nom j₂)))
  · right; rw [sat_atNom_substTVar_nom_iff] at h2
    rw [sat_atNom_iff, sat_tenseNom_iff]; exact (h.2 (M.interpNom j₂) h2).symm
  · exact .inl ((sat_neg M t v _).mpr h2)

private lemma sat_negAtIotaT_cases {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j₁ j₂ : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (h : Sat M t v (.neg (.atNom j₁ (.atIota x φ ψ)))) :
    Sat M t v (.neg (.atNom j₂ (.tenseIota x φ))) ∨ Sat M t v (.neg (.atNom j₂ ψ)) := by
  rw [sat_neg, sat_atNom_iff, sat_atIota] at h
  have hnot : ¬ (Sat M (M.interpNom j₂) v (.tenseIota x φ) ∧ Sat M (M.interpNom j₂) v ψ) :=
    fun hm ↦ h ⟨M.interpNom j₂, hm⟩
  rcases not_and_or.mp hnot with h1 | h2
  · exact .inl (by rwa [sat_neg, sat_atNom_iff])
  · exact .inr (by rwa [sat_neg, sat_atNom_iff])

/-! ### Negated Existential (`negEx`) -/

/-- Interpolant step for `negEx` on the left side. -/
lemma biasedInterp_negEx_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {b : ObjAtom Cons} {φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.ex x φ)) ∈ L) (hb : b ∈ BranchObjAtoms (L ∪ R))
    {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (φ.substBVar x b))}) R χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
  obtain ⟨hp1, hc1, hf1, hn1⟩ := branch_neg_atNom_substBVar j x b φ hp
    (by simp) (by simp) (by simp) (by simp) (by simp)
  rcases biasedInterp_elim_opt_objAtom_left hb_fc hχ.noFreeBinders
    (hχ.preds_subset.trans (Set.inter_subset_inter_left _ hp1))
    (by rw [Set.union_empty]; exact hχ.consSet_subset.trans (Set.inter_subset_inter_left _ hc1))
    (by rw [Set.union_empty]; exact hχ.fvars_subset.trans (Set.inter_subset_inter_left _ hf1))
    (hχ.noms_subset.trans (Set.inter_subset_inter_left _ hn1))
    (fun M t v hL ↦ hχ.left_entails M t v fun γ hγ ↦
      hγ.elim (hL γ) (by rintro rfl; exact sat_negEx_substBVar hb_fc (hL _ hp)))
    hχ.right_refutes with ⟨χ', hnfb', hp', hc', hf', hn', hl', hr'⟩
  exact ⟨χ', hnfb', hp', by simpa using hc', by simpa using hf', hn', hl', hr'⟩

/-- Interpolant step for `negEx` on the right side. -/
lemma biasedInterp_negEx_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {b : ObjAtom Cons} {φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.ex x φ)) ∈ R) (hb : b ∈ BranchObjAtoms (L ∪ R))
    {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (φ.substBVar x b))}) χ) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
  obtain ⟨hp1, hc1, hf1, hn1⟩ := branch_neg_atNom_substBVar j x b φ hp
    (by simp) (by simp) (by simp) (by simp) (by simp)
  rcases biasedInterp_elim_opt_objAtom_right hb_fc hχ.noFreeBinders
    (hχ.preds_subset.trans (Set.inter_subset_inter_right _ hp1))
    (by rw [Set.union_empty]; exact hχ.consSet_subset.trans (Set.inter_subset_inter_right _ hc1))
    (by rw [Set.union_empty]; exact hχ.fvars_subset.trans (Set.inter_subset_inter_right _ hf1))
    (hχ.noms_subset.trans (Set.inter_subset_inter_right _ hn1)) hχ.left_entails
    (fun M t v hsat hR ↦ hχ.right_refutes M t v hsat fun δ hδ ↦
      hδ.elim (hR δ) (by rintro rfl; exact sat_negEx_substBVar hb_fc (hR _ hp))) with
    ⟨χ', hnfb', hp', hc', hf', hn', hl', hr'⟩
  exact ⟨χ', hnfb', hp', by simpa using hc', by simpa using hf', hn', hl', hr'⟩

/-! ### Lambda-Atom Rules (`lambdaRule`, `negLambda`) -/

private lemma lambdaAtom_subst_bounds (j : Nom) (x : ℕ) (b : ObjAtom Cons)
    (ψ : Form Pred Cons Nom) :
    (Form.atNom j (ψ.substBVar x b)).consSet ⊆ (Form.atNom j (.lambdaAtom x ψ b)).consSet ∧
    (Form.atNom j (ψ.substBVar x b)).fvars ⊆ (Form.atNom j (.lambdaAtom x ψ b)).fvars :=
  ⟨by
      intro c h
      rw [Form.consSet_atAtom] at h ⊢
      exact (Form.consSet_substBVar_subset x b ψ h).elim
        (fun hm ↦ by simp [hm]) (fun hm ↦ by simp [hm]),
   by
      intro a h
      rw [Form.fvars_atAtom] at h ⊢
      exact (Form.fvars_substBVar_subset x b ψ h).elim
        (fun hm ↦ by simp [hm]) (fun hm ↦ by simp [hm])⟩

/-- Interpolant step for `lambdaRule` on the left side. -/
lemma biasedInterp_lambdaRule_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {b : ObjAtom Cons} {ψ : Form Pred Cons Nom}
    (hp : .atNom j (.lambdaAtom x ψ b) ∈ L) (hb : b ∈ BranchObjAtoms (L ∪ R))
    {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j (ψ.substBVar x b)}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (lambdaAtom_subst_bounds j x b ψ).1
    (lambdaAtom_subst_bounds j x b ψ).2 (by simp) (fun M t v h0 ↦ by
      rw [sat_atNom_iff, sat_lambdaAtom] at h0
      rwa [sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]) hχ

/-- Interpolant step for `lambdaRule` on the right side. -/
lemma biasedInterp_lambdaRule_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {b : ObjAtom Cons} {ψ : Form Pred Cons Nom}
    (hp : .atNom j (.lambdaAtom x ψ b) ∈ R) (hb : b ∈ BranchObjAtoms (L ∪ R))
    {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j (ψ.substBVar x b)}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (lambdaAtom_subst_bounds j x b ψ).1
    (lambdaAtom_subst_bounds j x b ψ).2 (by simp) (fun M t v h0 ↦ by
      rw [sat_atNom_iff, sat_lambdaAtom] at h0
      rwa [sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]) hχ

/-- Interpolant step for `negLambda` on the left side. -/
lemma biasedInterp_negLambda_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {b : ObjAtom Cons} {ψ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaAtom x ψ b)) ∈ L) (hb : b ∈ BranchObjAtoms (L ∪ R))
    {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (ψ.substBVar x b))}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_left hp (by simp) (by simpa using (lambdaAtom_subst_bounds j x b ψ).1)
    (by simpa using (lambdaAtom_subst_bounds j x b ψ).2) (by simp) (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_lambdaAtom] at h0
      rwa [sat_neg, sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]) hχ

/-- Interpolant step for `negLambda` on the right side. -/
lemma biasedInterp_negLambda_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x : ℕ}
    {b : ObjAtom Cons} {ψ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaAtom x ψ b)) ∈ R) (hb : b ∈ BranchObjAtoms (L ∪ R))
    {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (ψ.substBVar x b))}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_mono1_right hp (by simp) (by simpa using (lambdaAtom_subst_bounds j x b ψ).1)
    (by simpa using (lambdaAtom_subst_bounds j x b ψ).2) (by simp) (fun M t v h0 ↦ by
      rw [sat_neg, sat_atNom_iff, sat_lambdaAtom] at h0
      rwa [sat_neg, sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]) hχ

/-! ### Object-Description Iota Rules (`iota2OPrime`, `negIotaO`) -/

private structure BiasedOptLeft (L R : Set (Form Pred Cons Nom))
    (Sc : Set Cons) (Sf : Set ℕ) (χ : Form Pred Cons Nom) : Prop where
  nfb : χ.NoFreeBinders
  preds : χ.preds ⊆ BranchPreds L ∩ BranchPreds R
  cons : χ.consSet ⊆ (BranchCons L ∪ Sc) ∩ BranchCons R
  fvars : χ.fvars ⊆ (BranchFVars L ∪ Sf) ∩ BranchFVars R
  noms : χ.noms ⊆ BranchNoms L ∩ BranchNoms R
  left : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ
  right : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)

private structure BiasedOptRight (L R : Set (Form Pred Cons Nom))
    (Sc : Set Cons) (Sf : Set ℕ) (χ : Form Pred Cons Nom) : Prop where
  nfb : χ.NoFreeBinders
  preds : χ.preds ⊆ BranchPreds L ∩ BranchPreds R
  cons : χ.consSet ⊆ BranchCons L ∩ (BranchCons R ∪ Sc)
  fvars : χ.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ Sf)
  noms : χ.noms ⊆ BranchNoms L ∩ BranchNoms R
  left : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ
  right : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)

private lemma biasedInterp_or3_elim_left {L R C₁ C₂ C₃ : Set (Form Pred Cons Nom)}
    {b : ObjAtom Cons} {Sc : Set Cons} {Sf : Set ℕ} (hb : b.isFreeOrCons = true)
    {χ₁ χ₂ χ₃ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₁) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₂) R χ₂)
    (h₃ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₃) R χ₃)
    (hp : BranchPreds (L ∪ C₁) ⊆ BranchPreds L ∧ BranchPreds (L ∪ C₂) ⊆ BranchPreds L ∧
      BranchPreds (L ∪ C₃) ⊆ BranchPreds L)
    (hc : BranchCons (L ∪ C₁) ⊆ BranchCons L ∪ Sc ∪ b.consSet ∧
      BranchCons (L ∪ C₂) ⊆ BranchCons L ∪ Sc ∪ b.consSet ∧
      BranchCons (L ∪ C₃) ⊆ BranchCons L ∪ Sc ∪ b.consSet)
    (hf : χ₁.fvars ⊆ (BranchFVars L ∪ Sf ∪ b.fvarSet) ∩ BranchFVars R ∧
      χ₂.fvars ⊆ (BranchFVars L ∪ Sf ∪ b.fvarSet) ∩ BranchFVars R ∧
      χ₃.fvars ⊆ (BranchFVars L ∪ Sf ∪ b.fvarSet) ∩ BranchFVars R)
    (hn : BranchNoms (L ∪ C₁) ⊆ BranchNoms L ∧ BranchNoms (L ∪ C₂) ⊆ BranchNoms L ∧
      BranchNoms (L ∪ C₃) ⊆ BranchNoms L)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
      (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v ((χ₁.or χ₂).or χ₃)) :
    ∃ χ', BiasedOptLeft.{u, v, w, u₁, u₂} L R Sc Sf χ' := by
  rcases biasedInterp_elim_opt_objAtom_left hb
    (noFreeBinders_or (noFreeBinders_or h₁.noFreeBinders h₂.noFreeBinders) h₃.noFreeBinders)
    (by
      rw [Form.preds_or, Form.preds_or]
      exact Set.union_subset (Set.union_subset
        (h₁.preds_subset.trans (Set.inter_subset_inter_left _ hp.1))
        (h₂.preds_subset.trans (Set.inter_subset_inter_left _ hp.2.1)))
        (h₃.preds_subset.trans (Set.inter_subset_inter_left _ hp.2.2)))
    (by
      rw [Form.consSet_or, Form.consSet_or]
      exact Set.union_subset (Set.union_subset
        (h₁.consSet_subset.trans (Set.inter_subset_inter_left _ hc.1))
        (h₂.consSet_subset.trans (Set.inter_subset_inter_left _ hc.2.1)))
        (h₃.consSet_subset.trans (Set.inter_subset_inter_left _ hc.2.2)))
    (by
      rw [Form.fvars_or, Form.fvars_or]
      exact Set.union_subset (Set.union_subset hf.1 hf.2.1) hf.2.2)
    (by
      rw [Form.noms_or, Form.noms_or]
      exact Set.union_subset (Set.union_subset
        (h₁.noms_subset.trans (Set.inter_subset_inter_left _ hn.1))
        (h₂.noms_subset.trans (Set.inter_subset_inter_left _ hn.2.1)))
        (h₃.noms_subset.trans (Set.inter_subset_inter_left _ hn.2.2)))
    hl (fun M t v hsat hR ↦ by
      rw [sat_or, sat_or] at hsat; rcases hsat with (hs | hs) | hs
      · exact h₁.right_refutes M t v hs hR
      · exact h₂.right_refutes M t v hs hR
      · exact h₃.right_refutes M t v hs hR) with ⟨χ', h⟩
  exact ⟨χ', ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

private lemma biasedInterp_and3_elim_right {L R C₁ C₂ C₃ : Set (Form Pred Cons Nom)}
    {b : ObjAtom Cons} {Sc : Set Cons} {Sf : Set ℕ} (hb : b.isFreeOrCons = true)
    {χ₁ χ₂ χ₃ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₁) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₂) χ₂)
    (h₃ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₃) χ₃)
    (hp : BranchPreds (R ∪ C₁) ⊆ BranchPreds R ∧ BranchPreds (R ∪ C₂) ⊆ BranchPreds R ∧
      BranchPreds (R ∪ C₃) ⊆ BranchPreds R)
    (hc : BranchCons (R ∪ C₁) ⊆ BranchCons R ∪ Sc ∪ b.consSet ∧
      BranchCons (R ∪ C₂) ⊆ BranchCons R ∪ Sc ∪ b.consSet ∧
      BranchCons (R ∪ C₃) ⊆ BranchCons R ∪ Sc ∪ b.consSet)
    (hf : χ₁.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ Sf ∪ b.fvarSet) ∧
      χ₂.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ Sf ∪ b.fvarSet) ∧
      χ₃.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ Sf ∪ b.fvarSet))
    (hn : BranchNoms (R ∪ C₁) ⊆ BranchNoms R ∧ BranchNoms (R ∪ C₂) ⊆ BranchNoms R ∧
      BranchNoms (R ∪ C₃) ⊆ BranchNoms R)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
      (v : Assignment M.frame), Sat M t v ((χ₁.and χ₂).and χ₃) → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', BiasedOptRight.{u, v, w, u₁, u₂} L R Sc Sf χ' := by
  rcases biasedInterp_elim_opt_objAtom_right hb
    (noFreeBinders_and (noFreeBinders_and h₁.noFreeBinders h₂.noFreeBinders) h₃.noFreeBinders)
    (by
      rw [Form.preds_and, Form.preds_and]
      exact Set.union_subset (Set.union_subset
        (h₁.preds_subset.trans (Set.inter_subset_inter_right _ hp.1))
        (h₂.preds_subset.trans (Set.inter_subset_inter_right _ hp.2.1)))
        (h₃.preds_subset.trans (Set.inter_subset_inter_right _ hp.2.2)))
    (by
      rw [Form.consSet_and, Form.consSet_and]
      exact Set.union_subset (Set.union_subset
        (h₁.consSet_subset.trans (Set.inter_subset_inter_right _ hc.1))
        (h₂.consSet_subset.trans (Set.inter_subset_inter_right _ hc.2.1)))
        (h₃.consSet_subset.trans (Set.inter_subset_inter_right _ hc.2.2)))
    (by
      rw [Form.fvars_and, Form.fvars_and]
      exact Set.union_subset (Set.union_subset hf.1 hf.2.1) hf.2.2)
    (by
      rw [Form.noms_and, Form.noms_and]
      exact Set.union_subset (Set.union_subset
        (h₁.noms_subset.trans (Set.inter_subset_inter_right _ hn.1))
        (h₂.noms_subset.trans (Set.inter_subset_inter_right _ hn.2.1)))
        (h₃.noms_subset.trans (Set.inter_subset_inter_right _ hn.2.2)))
    (fun M t v hL ↦ by
      rw [sat_and, sat_and]
      exact ⟨⟨h₁.left_entails M t v hL, h₂.left_entails M t v hL⟩, h₃.left_entails M t v hL⟩)
    hr with ⟨χ', h⟩
  exact ⟨χ', ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

private lemma iota2OPrime_bounds {B : Set (Form Pred Cons Nom)} {j : Nom} {x y : ℕ}
    {b₁ b₂ : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .atNom j (.lambdaIota x ψ y φ) ∈ B) :
    (BranchPreds (B ∪ {.neg (.atNom j (φ.substBVar y b₁))}) ⊆ BranchPreds B ∧
     BranchPreds (B ∪ {.neg (.atNom j (φ.substBVar y b₂))}) ⊆ BranchPreds B ∧
     BranchPreds (B ∪ {.eq b₁ b₂}) ⊆ BranchPreds B) ∧
    (BranchCons (B ∪ {.neg (.atNom j (φ.substBVar y b₁))}) ⊆
       BranchCons B ∪ b₁.consSet ∪ b₂.consSet ∧
     BranchCons (B ∪ {.neg (.atNom j (φ.substBVar y b₂))}) ⊆
       BranchCons B ∪ b₁.consSet ∪ b₂.consSet ∧
     BranchCons (B ∪ {.eq b₁ b₂}) ⊆ BranchCons B ∪ b₁.consSet ∪ b₂.consSet) ∧
    (BranchFVars (B ∪ {.neg (.atNom j (φ.substBVar y b₁))}) ⊆
       BranchFVars B ∪ b₁.fvarSet ∪ b₂.fvarSet ∧
     BranchFVars (B ∪ {.neg (.atNom j (φ.substBVar y b₂))}) ⊆
       BranchFVars B ∪ b₁.fvarSet ∪ b₂.fvarSet ∧
     BranchFVars (B ∪ {.eq b₁ b₂}) ⊆ BranchFVars B ∪ b₁.fvarSet ∪ b₂.fvarSet) ∧
    (BranchNoms (B ∪ {.neg (.atNom j (φ.substBVar y b₁))}) ⊆ BranchNoms B ∧
     BranchNoms (B ∪ {.neg (.atNom j (φ.substBVar y b₂))}) ⊆ BranchNoms B ∧
     BranchNoms (B ∪ {.eq b₁ b₂}) ⊆ BranchNoms B) := by
  have b1 := branch_neg_atNom_substBVar j y b₁ φ hp (fun _ h ↦ by simp [h])
    (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (by simp)
  have b2 := branch_neg_atNom_substBVar j y b₂ φ hp (fun _ h ↦ by simp [h])
    (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (by simp)
  refine ⟨⟨b1.1, b2.1, branchPreds_union_sub fun _ h ↦ by
      rcases Set.mem_singleton_iff.mp h with rfl; simp⟩,
    ⟨b1.2.1.trans Set.subset_union_left,
     b2.2.1.trans (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
       Set.subset_union_right),
     (branchCons_union_sub (S := b₁.consSet ∪ b₂.consSet) fun _ h ↦ by
       rcases Set.mem_singleton_iff.mp h with rfl; intro c hc
       rw [Form.consSet_eq] at hc; exact .inr hc).trans (Set.union_assoc _ _ _).symm.subset⟩,
    ⟨b1.2.2.1.trans Set.subset_union_left,
     b2.2.2.1.trans (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
       Set.subset_union_right),
     (branchFVars_union_sub (S := b₁.fvarSet ∪ b₂.fvarSet) fun _ h ↦ by
       rcases Set.mem_singleton_iff.mp h with rfl; intro f hf
       rw [Form.fvars_eq] at hf; exact .inr hf).trans (Set.union_assoc _ _ _).symm.subset⟩,
    ⟨b1.2.2.2, b2.2.2.2, branchNoms_union_sub_empty fun _ h ↦ by
      rcases Set.mem_singleton_iff.mp h with rfl; simp⟩⟩

/-- Interpolant step for `iota2OPrime` on the left side. -/
lemma biasedInterp_iota2OPrime_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x y : ℕ}
    {b₁ b₂ : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .atNom j (.lambdaIota x ψ y φ) ∈ L)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    {χ₁ χ₂ χ₃ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (φ.substBVar y b₁))}) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (φ.substBVar y b₂))}) R χ₂)
    (h₃ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.eq b₁ b₂}) R χ₃) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have hb₁_fc := mem_branchObjAtoms_isFreeOrCons hb₁
  have hb₂_fc := mem_branchObjAtoms_isFreeOrCons hb₂
  obtain ⟨hpB, hcB, hfB, hnB⟩ := iota2OPrime_bounds (b₁ := b₁) (b₂ := b₂) hp
  rcases biasedInterp_or3_elim_left (Sc := b₁.consSet) (Sf := b₁.fvarSet) hb₂_fc h₁ h₂ h₃ hpB hcB
    ⟨h₁.fvars_subset.trans (Set.inter_subset_inter_left _ hfB.1),
     h₂.fvars_subset.trans (Set.inter_subset_inter_left _ hfB.2.1),
     h₃.fvars_subset.trans (Set.inter_subset_inter_left _ hfB.2.2)⟩ hnB
    (fun M t v hL ↦ by
      rw [sat_or, sat_or]
      rcases sat_iota2OPrime_cases hb₁_fc hb₂_fc (hL _ hp) with hc | hc | hc
      · exact .inl (.inl (h₁.left_entails M t v fun γ hγ ↦
          hγ.elim (hL γ) (by rintro rfl; exact hc)))
      · exact .inl (.inr (h₂.left_entails M t v fun γ hγ ↦
          hγ.elim (hL γ) (by rintro rfl; exact hc)))
      · exact .inr (h₃.left_entails M t v fun γ hγ ↦ hγ.elim (hL γ) (by rintro rfl; exact hc)))
    with ⟨χ', h⟩
  rcases biasedInterp_elim_opt_objAtom_left hb₁_fc h.nfb h.preds (Sc := ∅) (Sf := ∅)
    (by simpa [Set.union_empty] using h.cons) (by simpa [Set.union_empty] using h.fvars)
    h.noms h.left h.right with ⟨χ'', hnfb'', hp'', hc'', hf'', hn'', hl'', hr''⟩
  exact ⟨χ'', hnfb'', hp'', by simpa using hc'', by simpa using hf'', hn'', hl'', hr''⟩

/-- Interpolant step for `iota2OPrime` on the right side. -/
lemma biasedInterp_iota2OPrime_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x y : ℕ}
    {b₁ b₂ : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .atNom j (.lambdaIota x ψ y φ) ∈ R)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    {χ₁ χ₂ χ₃ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (φ.substBVar y b₁))}) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (φ.substBVar y b₂))}) χ₂)
    (h₃ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.eq b₁ b₂}) χ₃) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have hb₁_fc := mem_branchObjAtoms_isFreeOrCons hb₁
  have hb₂_fc := mem_branchObjAtoms_isFreeOrCons hb₂
  obtain ⟨hpB, hcB, hfB, hnB⟩ := iota2OPrime_bounds (b₁ := b₁) (b₂ := b₂) hp
  rcases biasedInterp_and3_elim_right (Sc := b₁.consSet) (Sf := b₁.fvarSet) hb₂_fc h₁ h₂ h₃ hpB hcB
    ⟨h₁.fvars_subset.trans (Set.inter_subset_inter_right _ hfB.1),
     h₂.fvars_subset.trans (Set.inter_subset_inter_right _ hfB.2.1),
     h₃.fvars_subset.trans (Set.inter_subset_inter_right _ hfB.2.2)⟩ hnB
    (fun M t v hsat hR ↦ by
      rw [sat_and, sat_and] at hsat
      rcases sat_iota2OPrime_cases hb₁_fc hb₂_fc (hR _ hp) with hc | hc | hc
      · exact h₁.right_refutes M t v hsat.1.1 fun δ hδ ↦ hδ.elim (hR δ) (by rintro rfl; exact hc)
      · exact h₂.right_refutes M t v hsat.1.2 fun δ hδ ↦ hδ.elim (hR δ) (by rintro rfl; exact hc)
      · exact h₃.right_refutes M t v hsat.2 fun δ hδ ↦ hδ.elim (hR δ) (by rintro rfl; exact hc))
    with ⟨χ', h⟩
  rcases biasedInterp_elim_opt_objAtom_right hb₁_fc h.nfb h.preds (Sc := ∅) (Sf := ∅)
    (by simpa [Set.union_empty] using h.cons) (by simpa [Set.union_empty] using h.fvars)
    h.noms h.left h.right with ⟨χ'', hnfb'', hp'', hc'', hf'', hn'', hl'', hr''⟩
  exact ⟨χ'', hnfb'', hp'', by simpa using hc'', by simpa using hf'', hn'', hl'', hr''⟩

private lemma negIotaO_bounds {B : Set (Form Pred Cons Nom)} {j : Nom} {x y a : ℕ}
    {b : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ B) :
    (BranchPreds (B ∪ {.neg (.atNom j (ψ.substBVar x b))}) ⊆ BranchPreds B ∧
     BranchPreds (B ∪ {.neg (.atNom j (φ.substBVar y b))}) ⊆ BranchPreds B ∧
     BranchPreds (B ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}) ⊆ BranchPreds B) ∧
    (BranchCons (B ∪ {.neg (.atNom j (ψ.substBVar x b))}) ⊆ BranchCons B ∪ ∅ ∪ b.consSet ∧
     BranchCons (B ∪ {.neg (.atNom j (φ.substBVar y b))}) ⊆ BranchCons B ∪ ∅ ∪ b.consSet ∧
     BranchCons (B ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}) ⊆
       BranchCons B ∪ ∅ ∪ b.consSet) ∧
    (BranchFVars (B ∪ {.neg (.atNom j (ψ.substBVar x b))}) ⊆ BranchFVars B ∪ ∅ ∪ b.fvarSet ∧
     BranchFVars (B ∪ {.neg (.atNom j (φ.substBVar y b))}) ⊆ BranchFVars B ∪ ∅ ∪ b.fvarSet) ∧
    (BranchNoms (B ∪ {.neg (.atNom j (ψ.substBVar x b))}) ⊆ BranchNoms B ∧
     BranchNoms (B ∪ {.neg (.atNom j (φ.substBVar y b))}) ⊆ BranchNoms B ∧
     BranchNoms (B ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}) ⊆ BranchNoms B) := by
  have b1 := branch_neg_atNom_substBVar j x b ψ hp (fun _ h ↦ by simp [h])
    (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (by simp)
  have b2 := branch_neg_atNom_substBVar j y b φ hp (fun _ h ↦ by simp [h])
    (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h]) (by simp)
  refine ⟨⟨b1.1, b2.1, branchPreds_union_sub fun _ h ↦ ?_⟩,
    ⟨by rw [Set.union_empty]; exact b1.2.1, by rw [Set.union_empty]; exact b2.2.1, ?_⟩,
    ⟨by rw [Set.union_empty]; exact b1.2.2.1, by rw [Set.union_empty]; exact b2.2.2.1⟩,
    ⟨b1.2.2.2, b2.2.2.2, branchNoms_union_sub_empty fun _ h ↦ ?_⟩⟩
  · rcases h with rfl | rfl
    · exact fun _ hm ↦ mem_branchPreds_of_mem hp (by
        simp only [Form.preds_atAtom, Form.preds_substBVar] at hm; simp [hm])
    · simp
  · rw [Set.union_empty]; refine branchCons_union_sub fun _ h ↦ ?_
    rcases h with rfl | rfl
    · intro c hc; rw [Form.consSet_atAtom] at hc
      have hm := Form.consSet_substBVar_subset y (.fvar a) φ hc
      simp only [ObjAtom.consSet_fvar, Set.union_empty] at hm
      exact .inl (mem_branchCons_of_mem hp (by simp [hm]))
    · intro c hc; simp only [Form.consSet_neq, ObjAtom.consSet_fvar, Set.empty_union] at hc
      exact .inr hc
  · rcases h with rfl | rfl
    · exact fun _ hm ↦ mem_branchNoms_of_mem hp (by
        simp only [Form.noms_atAtom, Form.noms_substBVar, TenseAtom.nomSet_nom,
          Set.mem_union, Set.mem_singleton_iff] at hm
        rcases hm with rfl | hm <;> [simp; simp [hm]])
    · simp

private lemma negIotaO_fvars_resolve {B : Set (Form Pred Cons Nom)} {j : Nom} {x y a : ℕ}
    {b : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ B)
    {f : ℕ} (hf : f ∈ BranchFVars (B ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}))
    (hne : f ≠ a) : f ∈ BranchFVars B ∪ ∅ ∪ b.fvarSet := by
  rw [Set.union_empty]; rcases branchFVars_union_subset hf with hB | hC
  · exact .inl hB
  · rcases mem_branchFVars_iff.mp hC with ⟨_, rfl | rfl, hm⟩
    · rw [Form.fvars_atAtom] at hm
      rcases Form.fvars_substBVar_subset y (.fvar a) φ hm with hm' | hm'
      · exact .inl (mem_branchFVars_of_mem hp (by simp [hm']))
      · simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at hm'; exact absurd hm' hne
    · simp only [Form.fvars_neq, ObjAtom.fvarSet_fvar, Set.mem_union, Set.mem_singleton_iff] at hm
      exact hm.elim (fun h ↦ absurd h hne) .inr

private lemma sat_negIotaO_cases {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)} {j : Nom}
    {x y a : ℕ} {b : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ B) (hb : b.isFreeOrCons = true)
    (haB : a ∉ BranchFVars B) (hne_ba : b ≠ .fvar a) (hB : ∀ γ ∈ B, Sat M t v γ) :
    Sat M t v (.neg (.atNom j (ψ.substBVar x b))) ∨
      Sat M t v (.neg (.atNom j (φ.substBVar y b))) ∨
      ∃ o' : M.frame.Obj, ∀ γ ∈ B ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b},
        Sat M t (v.updateFVar a o') γ := by
  have hniota := hB _ hp; rw [sat_neg, sat_atNom_iff, sat_lambdaIota] at hniota
  by_cases hψ : Sat M (M.interpNom j) (v.updateBVar x (evalObjAtom M v b)) ψ
  · by_cases hφ : Sat M (M.interpNom j) (v.updateBVar y (evalObjAtom M v b)) φ
    · have hnot : ¬ ∀ o', Sat M (M.interpNom j) (v.updateBVar y o') φ →
          o' = evalObjAtom M v b := fun huniq ↦ hniota ⟨evalObjAtom M v b, hφ, hψ, huniq⟩
      push Not at hnot; rcases hnot with ⟨o', ho', hne⟩
      have haφ : a ∉ φ.fvars := fun hm ↦ haB (mem_branchFVars_of_mem hp (by simp [hm]))
      refine .inr (.inr ⟨o', fun γ hγ ↦ ?_⟩)
      rcases hγ with hγ | rfl | rfl
      · exact (sat_updateFVar_of_notMem (notMem_fvars_of_notMem_branchFVars haB hγ)).mpr (hB γ hγ)
      · rw [sat_atNom_substBVar_iff (by simp), evalObjAtom_fvar,
          Assignment.updateFVar_fvarVal_self, Assignment.updateFVar_updateBVar]
        exact (sat_updateFVar_of_notMem haφ).mpr ho'
      · rw [sat_neq, evalObjAtom_fvar, Assignment.updateFVar_fvarVal_self,
          evalObjAtom_updateFVar_of_ne v hb hne_ba o']
        exact hne
    · exact .inr (.inl (by rwa [sat_neg, sat_atNom_substBVar_iff hb]))
  · exact .inl (by rwa [sat_neg, sat_atNom_substBVar_iff hb])

/-- Interpolant step for `negIotaO` on the left side (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_negIotaO_left {L R : Set (Form Pred Cons Nom)} {j : Nom} {x y a : ℕ}
    {b : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ L)
    (hb : b ∈ BranchObjAtoms (L ∪ R)) (ha : a ∉ BranchFVars (L ∪ R))
    {χ₁ χ₂ χ₃ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (ψ.substBVar x b))}) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j (φ.substBVar y b))}) R χ₂)
    (h₃ : IsBiasedInterp.{u, v, w, u₁, u₂}
      (L ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}) R χ₃) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
  have hne_ba : b ≠ .fvar a := fun heq ↦ ha (mem_branchObjAtoms_fvar.mp (heq ▸ hb))
  have haL := notMem_branchFVars_left ha; have haR := notMem_branchFVars_right ha
  obtain ⟨hpB, hcB, hfB, hnB⟩ := negIotaO_bounds (a := a) (b := b) hp
  rcases biasedInterp_or3_elim_left (Sc := ∅) (Sf := ∅) hb_fc h₁ h₂ h₃ hpB hcB
    ⟨h₁.fvars_subset.trans (Set.inter_subset_inter_left _ hfB.1),
     h₂.fvars_subset.trans (Set.inter_subset_inter_left _ hfB.2),
     fun f hf ↦ by
       have h0 := h₃.fvars_subset hf
       exact ⟨negIotaO_fvars_resolve hp h0.1 (fun hfa ↦ haR (hfa ▸ h0.2)), h0.2⟩⟩
    hnB (fun M t v hL ↦ by
      rw [sat_or, sat_or]
      rcases sat_negIotaO_cases hp hb_fc haL hne_ba hL with hc | hc | ⟨o', ho'⟩
      · exact .inl (.inl (h₁.left_entails M t v fun γ hγ ↦
          hγ.elim (hL γ) (by rintro rfl; exact hc)))
      · exact .inl (.inr (h₂.left_entails M t v fun γ hγ ↦
          hγ.elim (hL γ) (by rintro rfl; exact hc)))
      · have haχ₃ : a ∉ χ₃.fvars := fun hm ↦ haR (h₃.fvars_subset hm).2
        exact .inr ((sat_updateFVar_of_notMem haχ₃).mp
          (h₃.left_entails M t (v.updateFVar a o') ho')))
    with ⟨χ', h⟩
  exact ⟨χ', h.nfb, h.preds, by simpa using h.cons, by simpa using h.fvars, h.noms, h.left, h.right⟩

/-- Interpolant step for `negIotaO` on the right side (`a ∉ BranchFVars (L ∪ R)`). -/
lemma biasedInterp_negIotaO_right {L R : Set (Form Pred Cons Nom)} {j : Nom} {x y a : ℕ}
    {b : ObjAtom Cons} {ψ φ : Form Pred Cons Nom}
    (hp : .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ R)
    (hb : b ∈ BranchObjAtoms (L ∪ R)) (ha : a ∉ BranchFVars (L ∪ R))
    {χ₁ χ₂ χ₃ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (ψ.substBVar x b))}) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j (φ.substBVar y b))}) χ₂)
    (h₃ : IsBiasedInterp.{u, v, w, u₁, u₂}
      L (R ∪ {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}) χ₃) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
  have hne_ba : b ≠ .fvar a := fun heq ↦ ha (mem_branchObjAtoms_fvar.mp (heq ▸ hb))
  have haL := notMem_branchFVars_left ha; have haR := notMem_branchFVars_right ha
  obtain ⟨hpB, hcB, hfB, hnB⟩ := negIotaO_bounds (a := a) (b := b) hp
  rcases biasedInterp_and3_elim_right (Sc := ∅) (Sf := ∅) hb_fc h₁ h₂ h₃ hpB hcB
    ⟨h₁.fvars_subset.trans (Set.inter_subset_inter_right _ hfB.1),
     h₂.fvars_subset.trans (Set.inter_subset_inter_right _ hfB.2),
     fun f hf ↦ by
       have h0 := h₃.fvars_subset hf
       exact ⟨h0.1, negIotaO_fvars_resolve hp h0.2 (fun hfa ↦ haL (hfa ▸ h0.1))⟩⟩
    hnB (fun M t v hsat hR ↦ by
      rw [sat_and, sat_and] at hsat
      rcases sat_negIotaO_cases hp hb_fc haR hne_ba hR with hc | hc | ⟨o', ho'⟩
      · exact h₁.right_refutes M t v hsat.1.1 fun δ hδ ↦ hδ.elim (hR δ) (by rintro rfl; exact hc)
      · exact h₂.right_refutes M t v hsat.1.2 fun δ hδ ↦ hδ.elim (hR δ) (by rintro rfl; exact hc)
      · have haχ₃ : a ∉ χ₃.fvars := fun hm ↦ haL (h₃.fvars_subset hm).1
        exact h₃.right_refutes M t (v.updateFVar a o')
          ((sat_updateFVar_of_notMem haχ₃).mpr hsat.2) ho')
    with ⟨χ', h⟩
  exact ⟨χ', h.nfb, h.preds, by simpa using h.cons, by simpa using h.fvars, h.noms, h.left, h.right⟩

/-! ### Tense-Description Iota Rules (`iota2TPrime`, `negAtIotaT`) -/

private lemma biasedInterp_or2_nom_left {L R C₁ C₂ : Set (Form Pred Cons Nom)}
    {j : Nom} {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₁) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₂) R χ₂)
    (hb₁ : BranchPreds (L ∪ C₁) ⊆ BranchPreds L ∧ BranchCons (L ∪ C₁) ⊆ BranchCons L ∧
      BranchFVars (L ∪ C₁) ⊆ BranchFVars L ∧ BranchNoms (L ∪ C₁) ⊆ insert j (BranchNoms L))
    (hb₂ : BranchPreds (L ∪ C₂) ⊆ BranchPreds L ∧ BranchCons (L ∪ C₂) ⊆ BranchCons L ∧
      BranchFVars (L ∪ C₂) ⊆ BranchFVars L ∧ BranchNoms (L ∪ C₂) ⊆ insert j (BranchNoms L))
    (hor : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
      (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) →
      (∀ γ ∈ C₁, Sat M t v γ) ∨ (∀ γ ∈ C₂, Sat M t v γ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_elim_opt_nom_left (j := j) (χ := χ₁.or χ₂)
    (noFreeBinders_or h₁.noFreeBinders h₂.noFreeBinders)
    (by
      rw [Form.preds_or]
      exact Set.union_subset
        (h₁.preds_subset.trans (Set.inter_subset_inter_left _ hb₁.1))
        (h₂.preds_subset.trans (Set.inter_subset_inter_left _ hb₂.1)))
    (by
      rw [Form.consSet_or]
      exact Set.union_subset
        (h₁.consSet_subset.trans (Set.inter_subset_inter_left _ hb₁.2.1))
        (h₂.consSet_subset.trans (Set.inter_subset_inter_left _ hb₂.2.1)))
    (by
      rw [Form.fvars_or]
      exact Set.union_subset
        (h₁.fvars_subset.trans (Set.inter_subset_inter_left _ hb₁.2.2.1))
        (h₂.fvars_subset.trans (Set.inter_subset_inter_left _ hb₂.2.2.1)))
    (by
      rw [Form.noms_or]
      exact Set.union_subset
        (h₁.noms_subset.trans (Set.inter_subset_inter_left _ hb₁.2.2.2))
        (h₂.noms_subset.trans (Set.inter_subset_inter_left _ hb₂.2.2.2)))
    (fun M t v hL ↦ by
      rw [sat_or]; rcases hor M t v hL with hC₁ | hC₂
      · exact .inl (h₁.left_entails M t v fun γ hγ ↦ hγ.elim (hL γ) (hC₁ γ))
      · exact .inr (h₂.left_entails M t v fun γ hγ ↦ hγ.elim (hL γ) (hC₂ γ)))
    (fun M t v hsat hR ↦ by
      rw [sat_or] at hsat
      exact hsat.elim (fun h ↦ h₁.right_refutes M t v h hR) (fun h ↦ h₂.right_refutes M t v h hR))

private lemma biasedInterp_and2_nom_right {L R C₁ C₂ : Set (Form Pred Cons Nom)}
    {j : Nom} {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₁) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₂) χ₂)
    (hb₁ : BranchPreds (R ∪ C₁) ⊆ BranchPreds R ∧ BranchCons (R ∪ C₁) ⊆ BranchCons R ∧
      BranchFVars (R ∪ C₁) ⊆ BranchFVars R ∧ BranchNoms (R ∪ C₁) ⊆ insert j (BranchNoms R))
    (hb₂ : BranchPreds (R ∪ C₂) ⊆ BranchPreds R ∧ BranchCons (R ∪ C₂) ⊆ BranchCons R ∧
      BranchFVars (R ∪ C₂) ⊆ BranchFVars R ∧ BranchNoms (R ∪ C₂) ⊆ insert j (BranchNoms R))
    (hor : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
      (v : Assignment M.frame), (∀ δ ∈ R, Sat M t v δ) →
      (∀ δ ∈ C₁, Sat M t v δ) ∨ (∀ δ ∈ C₂, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' :=
  biasedInterp_elim_opt_nom_right (j := j) (χ := χ₁.and χ₂)
    (noFreeBinders_and h₁.noFreeBinders h₂.noFreeBinders)
    (by
      rw [Form.preds_and]
      exact Set.union_subset
        (h₁.preds_subset.trans (Set.inter_subset_inter_right _ hb₁.1))
        (h₂.preds_subset.trans (Set.inter_subset_inter_right _ hb₂.1)))
    (by
      rw [Form.consSet_and]
      exact Set.union_subset
        (h₁.consSet_subset.trans (Set.inter_subset_inter_right _ hb₁.2.1))
        (h₂.consSet_subset.trans (Set.inter_subset_inter_right _ hb₂.2.1)))
    (by
      rw [Form.fvars_and]
      exact Set.union_subset
        (h₁.fvars_subset.trans (Set.inter_subset_inter_right _ hb₁.2.2.1))
        (h₂.fvars_subset.trans (Set.inter_subset_inter_right _ hb₂.2.2.1)))
    (by
      rw [Form.noms_and]
      exact Set.union_subset
        (h₁.noms_subset.trans (Set.inter_subset_inter_right _ hb₁.2.2.2))
        (h₂.noms_subset.trans (Set.inter_subset_inter_right _ hb₂.2.2.2)))
    (fun M t v hL ↦ by rw [sat_and]; exact ⟨h₁.left_entails M t v hL, h₂.left_entails M t v hL⟩)
    (fun M t v hsat hR ↦ by
      rw [sat_and] at hsat; rcases hor M t v hR with hC₁ | hC₂
      · exact h₁.right_refutes M t v hsat.1 fun δ hδ ↦ hδ.elim (hR δ) (hC₁ δ)
      · exact h₂.right_refutes M t v hsat.2 fun δ hδ ↦ hδ.elim (hR δ) (hC₂ δ))

private lemma iota2TPrime_bounds {B : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j₁ (.tenseIota x φ) ∈ B) :
    (BranchPreds (B ∪ {.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}) ⊆ BranchPreds B ∧
     BranchCons (B ∪ {.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}) ⊆ BranchCons B ∧
     BranchFVars (B ∪ {.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}) ⊆ BranchFVars B ∧
     BranchNoms (B ∪ {.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}) ⊆ insert j₂ (BranchNoms B)) ∧
    (BranchPreds (B ∪ {.atNom j₁ (.tenseAtom (.nom j₂))}) ⊆ BranchPreds B ∧
     BranchCons (B ∪ {.atNom j₁ (.tenseAtom (.nom j₂))}) ⊆ BranchCons B ∧
     BranchFVars (B ∪ {.atNom j₁ (.tenseAtom (.nom j₂))}) ⊆ BranchFVars B ∧
     BranchNoms (B ∪ {.atNom j₁ (.tenseAtom (.nom j₂))}) ⊆ insert j₂ (BranchNoms B)) := by
  refine ⟨branch_neg_atNom_sub j₂ (φ.substTVar x (.nom j₂)) hp (by simp) (by simp) (by simp)
    (fun k hk ↦ (Form.noms_substTVar_subset x (.nom j₂) φ hk).elim
      (fun hm ↦ Set.mem_insert_of_mem _ (by simp [hm]))
      (fun hm ↦ by simp only [TenseAtom.nomSet_nom, Set.mem_singleton_iff] at hm
                   exact hm ▸ Set.mem_insert _ _)),
    branchPreds_union_sub fun _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; simp,
    (branchCons_union_sub (S := ∅) fun _ h ↦ by
      rcases Set.mem_singleton_iff.mp h with rfl; simp).trans (by simp),
    (branchFVars_union_sub (S := ∅) fun _ h ↦ by
      rcases Set.mem_singleton_iff.mp h with rfl; simp).trans (by simp),
    branchNoms_union_insert fun _ h ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp h with rfl; intro k hk
  simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Form.noms_tenseAtom,
    Set.mem_union, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl
  · exact Set.mem_insert_of_mem _ (mem_branchNoms_of_mem hp (by simp))
  · exact Set.mem_insert _ _

/-- Interpolant step for `iota2TPrime` on the left side. -/
lemma biasedInterp_iota2TPrime_left {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j₁ (.tenseIota x φ) ∈ L)
    (hj₂ : j₂ ∈ BranchNoms (L ∪ R)) {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.atNom j₁ (.tenseAtom (.nom j₂))}) R χ₂) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have _ := hj₂; have hb := iota2TPrime_bounds (j₂ := j₂) hp
  exact biasedInterp_or2_nom_left h₁ h₂ hb.1 hb.2 fun M t v hL ↦
    (sat_iota2TPrime_cases (j₂ := j₂) (hL _ hp)).imp
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)

/-- Interpolant step for `iota2TPrime` on the right side. -/
lemma biasedInterp_iota2TPrime_right {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom} {x : ℕ}
    {φ : Form Pred Cons Nom} (hp : .atNom j₁ (.tenseIota x φ) ∈ R)
    (hj₂ : j₂ ∈ BranchNoms (L ∪ R)) {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.atNom j₁ (.tenseAtom (.nom j₂))}) χ₂) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have _ := hj₂; have hb := iota2TPrime_bounds (j₂ := j₂) hp
  exact biasedInterp_and2_nom_right h₁ h₂ hb.1 hb.2 fun M t v hR ↦
    (sat_iota2TPrime_cases (j₂ := j₂) (hR _ hp)).imp
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)

private lemma negAtIotaT_bounds {B : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (hp : .neg (.atNom j₁ (.atIota x φ ψ)) ∈ B) :
    (BranchPreds (B ∪ {.neg (.atNom j₂ (.tenseIota x φ))}) ⊆ BranchPreds B ∧
     BranchCons (B ∪ {.neg (.atNom j₂ (.tenseIota x φ))}) ⊆ BranchCons B ∧
     BranchFVars (B ∪ {.neg (.atNom j₂ (.tenseIota x φ))}) ⊆ BranchFVars B ∧
     BranchNoms (B ∪ {.neg (.atNom j₂ (.tenseIota x φ))}) ⊆ insert j₂ (BranchNoms B)) ∧
    (BranchPreds (B ∪ {.neg (.atNom j₂ ψ)}) ⊆ BranchPreds B ∧
     BranchCons (B ∪ {.neg (.atNom j₂ ψ)}) ⊆ BranchCons B ∧
     BranchFVars (B ∪ {.neg (.atNom j₂ ψ)}) ⊆ BranchFVars B ∧
     BranchNoms (B ∪ {.neg (.atNom j₂ ψ)}) ⊆ insert j₂ (BranchNoms B)) :=
  ⟨branch_neg_atNom_sub j₂ (.tenseIota x φ) hp
    (fun _ h ↦ by simp only [Form.preds_tenseIota] at h; simp [h])
    (fun _ h ↦ by simp only [Form.consSet_tenseIota] at h; simp [h])
    (fun _ h ↦ by simp only [Form.fvars_tenseIota] at h; simp [h])
    (fun _ h ↦ Set.mem_insert_of_mem _ (by
      simp only [Form.noms_neg, Form.noms_atAtom, Form.noms_tenseIota] at h ⊢; simp [h])),
   branch_neg_atNom_sub j₂ ψ hp (fun _ h ↦ by simp [h]) (fun _ h ↦ by simp [h])
    (fun _ h ↦ by simp [h]) (fun _ h ↦ Set.mem_insert_of_mem _ (by simp [h]))⟩

/-- Interpolant step for `negAtIotaT` on the left side. -/
lemma biasedInterp_negAtIotaT_left {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (hp : .neg (.atNom j₁ (.atIota x φ ψ)) ∈ L)
    (hj₂ : j₂ ∈ BranchNoms (L ∪ R)) {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ (.tenseIota x φ))}) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {.neg (.atNom j₂ ψ)}) R χ₂) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have _ := hj₂; have hb := negAtIotaT_bounds (j₂ := j₂) hp
  exact biasedInterp_or2_nom_left h₁ h₂ hb.1 hb.2 fun M t v hL ↦
    (sat_negAtIotaT_cases (j₂ := j₂) (hL _ hp)).imp
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)

/-- Interpolant step for `negAtIotaT` on the right side. -/
lemma biasedInterp_negAtIotaT_right {L R : Set (Form Pred Cons Nom)} {j₁ j₂ : Nom} {x : ℕ}
    {φ ψ : Form Pred Cons Nom} (hp : .neg (.atNom j₁ (.atIota x φ ψ)) ∈ R)
    (hj₂ : j₂ ∈ BranchNoms (L ∪ R)) {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ (.tenseIota x φ))}) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {.neg (.atNom j₂ ψ)}) χ₂) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  have _ := hj₂; have hb := negAtIotaT_bounds (j₂ := j₂) hp
  exact biasedInterp_and2_nom_right h₁ h₂ hb.1 hb.2 fun M t v hR ↦
    (sat_negAtIotaT_cases (j₂ := j₂) (hR _ hp)).imp
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)
      (fun hc _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hc)

end ParameterizedIotaRules

end Papers.arxiv_2412_01484
