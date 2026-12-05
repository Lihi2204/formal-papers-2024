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

public import Papers.arxiv_2412_01484.BiasedEliminators

/-!
# Shared Combinators and Semantic Helpers for Biased Tableau Interpolation

This module provides shared helper lemmas for the biased tableau proof of Craig Interpolation,
including nominal satisfaction characterizations,
`NoFreeBinders` destructuring and substitution closure, syntactic/semantic override
equivalences, optional object-atom and nominal eliminators, and single-conclusion monotonicity.

## Main declarations

- `Papers.arxiv_2412_01484.sat_atNom_iff`, `Papers.arxiv_2412_01484.sat_tenseNom_iff`,
  `Papers.arxiv_2412_01484.sat_atNom_substBVar_iff`,
  `Papers.arxiv_2412_01484.sat_atNom_substTVar_nom_iff`: nominal-headed satisfaction helpers.
- `Papers.arxiv_2412_01484.sat_replaceObjAtom_withObjAtom`,
  `Papers.arxiv_2412_01484.sat_substNom_nom_withNom`: syntactic/semantic override equivalences.
- `Papers.arxiv_2412_01484.biasedInterp_elim_opt_objAtom_left`,
  `Papers.arxiv_2412_01484.biasedInterp_elim_opt_objAtom_right`,
  `Papers.arxiv_2412_01484.biasedInterp_elim_opt_nom_left`,
  `Papers.arxiv_2412_01484.biasedInterp_elim_opt_nom_right`: optional eliminator combinators.
- `Papers.arxiv_2412_01484.biasedInterp_step_left`,
  `Papers.arxiv_2412_01484.biasedInterp_step_right`,
  `Papers.arxiv_2412_01484.biasedInterp_mono1_left`,
  `Papers.arxiv_2412_01484.biasedInterp_mono1_right`: single-side interpolant lift combinators.

## Source correspondence

- `main.tex`: auxiliary lemmas
  for biased tableau interpolation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section Helpers

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Semantic characterization of `@_j φ`. -/
lemma sat_atNom_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} {φ : Form Pred Cons Nom} :
    Sat M t v (.atNom j φ) ↔ Sat M (M.interpNom j) v φ := by
  rw [sat_atAtom, evalTenseAtom_nom]

/-- Semantic characterization of nominal satisfaction `t = I(j)`. -/
lemma sat_tenseNom_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} :
    Sat M t v (.tenseAtom (.nom j)) ↔ t = M.interpNom j := by
  rw [sat_tenseAtom, evalTenseAtom_nom]

/-- Semantic characterization of `@_j (φ[x/η])` for `η ∈ FVAR ∪ CONS`. -/
lemma sat_atNom_substBVar_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} {x : ℕ} {η : ObjAtom Cons}
    (hη : η.isFreeOrCons = true) {φ : Form Pred Cons Nom} :
    Sat M t v (.atNom j (φ.substBVar x η)) ↔
      Sat M (M.interpNom j) (v.updateBVar x (evalObjAtom M v η)) φ := by
  rw [sat_atNom_iff]
  exact sat_substBVar_of_isFreeOrCons hη φ

/-- Semantic characterization of `@_j (φ[x/k])` for nominal `k`. -/
lemma sat_atNom_substTVar_nom_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j k : Nom} {x : ℕ} {φ : Form Pred Cons Nom} :
    Sat M t v (.atNom j (φ.substTVar x (.nom k))) ↔
      Sat M (M.interpNom j) (v.updateTVar x (M.interpNom k)) φ := by
  rw [sat_atNom_iff]
  exact sat_substTVar_nom x k φ

/-- `NoFreeBinders` destructuring for conjunction (left). -/
lemma noFreeBinders_and_left {φ ψ : Form Pred Cons Nom}
    (h : (.and φ ψ : Form Pred Cons Nom).NoFreeBinders) : φ.NoFreeBinders := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_and, Form.freeTVars_and] at h
  rw [Form.noFreeBinders_iff]
  exact ⟨Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.1.subset),
    Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.2.subset)⟩

/-- `NoFreeBinders` destructuring for conjunction (right). -/
lemma noFreeBinders_and_right {φ ψ : Form Pred Cons Nom}
    (h : (.and φ ψ : Form Pred Cons Nom).NoFreeBinders) : ψ.NoFreeBinders := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_and, Form.freeTVars_and] at h
  rw [Form.noFreeBinders_iff]
  exact ⟨Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h.1.subset),
    Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h.2.subset)⟩

/-- `NoFreeBinders` destructuring for `future`. -/
lemma noFreeBinders_future_mp {φ : Form Pred Cons Nom}
    (h : (.future φ : Form Pred Cons Nom).NoFreeBinders) : φ.NoFreeBinders := by
  simpa [Form.noFreeBinders_iff] using h

/-- `NoFreeBinders` destructuring for `past`. -/
lemma noFreeBinders_past_mp {φ : Form Pred Cons Nom}
    (h : (.past φ : Form Pred Cons Nom).NoFreeBinders) : φ.NoFreeBinders := by
  simpa [Form.noFreeBinders_iff] using h

/-- `NoFreeBinders` destructuring for `ex x φ`. -/
lemma noFreeBinders_ex_mp {x : ℕ} {φ : Form Pred Cons Nom}
    (h : (.ex x φ : Form Pred Cons Nom).NoFreeBinders) :
    φ.freeBVars ⊆ {x} ∧ φ.freeTVars = ∅ := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_ex, Form.freeTVars_ex] at h
  exact ⟨Set.sdiff_eq_empty.mp h.1, h.2⟩

/-- `NoFreeBinders` destructuring for `lambdaAtom x ψ η`. -/
lemma noFreeBinders_lambdaAtom_mp {x : ℕ} {ψ : Form Pred Cons Nom} {η : ObjAtom Cons}
    (h : (.lambdaAtom x ψ η : Form Pred Cons Nom).NoFreeBinders) :
    ψ.freeBVars ⊆ {x} ∧ ψ.freeTVars = ∅ := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_lambdaAtom, Form.freeTVars_lambdaAtom] at h
  exact ⟨Set.sdiff_eq_empty.mp
    (Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.1.subset)), h.2⟩

/-- `NoFreeBinders` destructuring for `lambdaIota x ψ y φ` (left body `ψ`). -/
lemma noFreeBinders_lambdaIota_left {x y : ℕ} {ψ φ : Form Pred Cons Nom}
    (h : (.lambdaIota x ψ y φ : Form Pred Cons Nom).NoFreeBinders) :
    ψ.freeBVars ⊆ {x} ∧ ψ.freeTVars = ∅ := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_lambdaIota, Form.freeTVars_lambdaIota] at h
  exact ⟨Set.sdiff_eq_empty.mp
      (Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.1.subset)),
    Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.2.subset)⟩

/-- `NoFreeBinders` destructuring for `lambdaIota x ψ y φ` (right description `φ`). -/
lemma noFreeBinders_lambdaIota_right {x y : ℕ} {ψ φ : Form Pred Cons Nom}
    (h : (.lambdaIota x ψ y φ : Form Pred Cons Nom).NoFreeBinders) :
    φ.freeBVars ⊆ {y} ∧ φ.freeTVars = ∅ := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_lambdaIota, Form.freeTVars_lambdaIota] at h
  exact ⟨Set.sdiff_eq_empty.mp
      (Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h.1.subset)),
    Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h.2.subset)⟩

/-- `NoFreeBinders` destructuring for `down x φ`. -/
lemma noFreeBinders_down_mp {x : ℕ} {φ : Form Pred Cons Nom}
    (h : (.down x φ : Form Pred Cons Nom).NoFreeBinders) :
    φ.freeBVars = ∅ ∧ φ.freeTVars ⊆ {x} := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_down, Form.freeTVars_down] at h
  exact ⟨h.1, Set.sdiff_eq_empty.mp h.2⟩

/-- `NoFreeBinders` destructuring for `tenseIota x φ`. -/
lemma noFreeBinders_tenseIota_mp {x : ℕ} {φ : Form Pred Cons Nom}
    (h : (.tenseIota x φ : Form Pred Cons Nom).NoFreeBinders) :
    φ.freeBVars = ∅ ∧ φ.freeTVars ⊆ {x} := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_tenseIota, Form.freeTVars_tenseIota] at h
  exact ⟨h.1, Set.sdiff_eq_empty.mp h.2⟩

/-- `NoFreeBinders` destructuring for `atIota x θ φ` (description `θ`). -/
lemma noFreeBinders_atIota_left {x : ℕ} {θ φ : Form Pred Cons Nom}
    (h : (.atIota x θ φ : Form Pred Cons Nom).NoFreeBinders) :
    θ.freeBVars = ∅ ∧ θ.freeTVars ⊆ {x} := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_atIota, Form.freeTVars_atIota] at h
  exact ⟨Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.1.subset),
    Set.sdiff_eq_empty.mp
      (Set.eq_empty_of_subset_empty (Set.subset_union_left.trans h.2.subset))⟩

/-- `NoFreeBinders` destructuring for `atIota x θ φ` (body `φ`). -/
lemma noFreeBinders_atIota_right {x : ℕ} {θ φ : Form Pred Cons Nom}
    (h : (.atIota x θ φ : Form Pred Cons Nom).NoFreeBinders) : φ.NoFreeBinders := by
  rw [Form.noFreeBinders_iff, Form.freeBVars_atIota, Form.freeTVars_atIota] at h
  rw [Form.noFreeBinders_iff]
  exact ⟨Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h.1.subset),
    Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h.2.subset)⟩

/-- `NoFreeBinders` closure for `@_j φ` after `BVAR` substitution. -/
lemma noFreeBinders_atNom_substBVar {j : Nom} {x : ℕ} {b : ObjAtom Cons}
    (hb : b.isFreeOrCons = true) {φ : Form Pred Cons Nom}
    (hf : φ.freeBVars ⊆ {x}) (ht : φ.freeTVars = ∅) :
    (.atNom j (φ.substBVar x b) : Form Pred Cons Nom).NoFreeBinders :=
  noFreeBinders_atNom_of_nfb (Form.NoFreeBinders.substBVar hb hf ht)

/-- `NoFreeBinders` closure for `¬ @_j φ` after `BVAR` substitution. -/
lemma noFreeBinders_neg_atNom_substBVar {j : Nom} {x : ℕ} {b : ObjAtom Cons}
    (hb : b.isFreeOrCons = true) {φ : Form Pred Cons Nom}
    (hf : φ.freeBVars ⊆ {x}) (ht : φ.freeTVars = ∅) :
    (.neg (.atNom j (φ.substBVar x b)) : Form Pred Cons Nom).NoFreeBinders :=
  noFreeBinders_neg_atNom_of_nfb (Form.NoFreeBinders.substBVar hb hf ht)

/-- `NoFreeBinders` closure for `@_j φ` after nominal `TVAR` substitution. -/
lemma noFreeBinders_atNom_substTVar_nom {j k : Nom} {x : ℕ} {φ : Form Pred Cons Nom}
    (hb : φ.freeBVars = ∅) (ht : φ.freeTVars ⊆ {x}) :
    (.atNom j (φ.substTVar x (.nom k)) : Form Pred Cons Nom).NoFreeBinders :=
  noFreeBinders_atNom_of_nfb (Form.NoFreeBinders.substTVar (TenseAtom.tvarSet_nom k) hb ht)

/-- `NoFreeBinders` closure for `¬ @_j φ` after nominal `TVAR` substitution. -/
lemma noFreeBinders_neg_atNom_substTVar_nom {j k : Nom} {x : ℕ} {φ : Form Pred Cons Nom}
    (hb : φ.freeBVars = ∅) (ht : φ.freeTVars ⊆ {x}) :
    (.neg (.atNom j (φ.substTVar x (.nom k))) : Form Pred Cons Nom).NoFreeBinders :=
  noFreeBinders_neg_atNom_of_nfb (Form.NoFreeBinders.substTVar (TenseAtom.tvarSet_nom k) hb ht)

/-- Semantic equivalence between uniform replacement `χ.replaceObjAtom b₂ b₁` and overriding
`b₂` with `evalObjAtom M v b₁`. -/
lemma sat_replaceObjAtom_withObjAtom [DecidableEq Cons]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame}
    {b₁ b₂ : ObjAtom Cons} (hb₁ : b₁.isFreeOrCons = true) (hb₂ : b₂.isFreeOrCons = true)
    (χ : Form Pred Cons Nom) :
    Sat M t v (χ.replaceObjAtom b₂ b₁) ↔
      Sat (M.withObjAtom b₂ (evalObjAtom M v b₁)) t
        (v.withObjAtom b₂ (evalObjAtom M v b₁)) χ := by
  by_cases heq : b₁ = b₂
  · subst heq
    exact (sat_replaceObjAtom_of_eq hb₁ hb₁ rfl χ).trans (sat_withObjAtom_self M t v b₁ χ).symm
  · let o := evalObjAtom M v b₁
    have hev : evalObjAtom (M.withObjAtom b₂ o) (v.withObjAtom b₂ o) b₂ =
        evalObjAtom (M.withObjAtom b₂ o) (v.withObjAtom b₂ o) b₁ := by
      rw [evalObjAtom_withObjAtom_self M v hb₂ o,
        evalObjAtom_withObjAtom_of_ne M v hb₁ heq o]
    have h1 : Sat (M.withObjAtom b₂ o) t (v.withObjAtom b₂ o) (χ.replaceObjAtom b₂ b₁) ↔
        Sat (M.withObjAtom b₂ o) t (v.withObjAtom b₂ o) χ :=
      sat_replaceObjAtom_of_eq hb₂ hb₁ hev χ
    have hc : ∀ c, b₂ = .cons c → c ∉ (χ.replaceObjAtom b₂ b₁).consSet := by
      intro c hc hm; subst hc
      rcases Form.consSet_replaceObjAtom_subset (.cons c) b₁ χ hm with h | h
      · exact h.2 (by simp)
      · cases b₁ with
        | cons c₁ =>
          simp only [ObjAtom.consSet_cons, Set.mem_singleton_iff] at h
          exact heq (congrArg ObjAtom.cons h.symm)
        | fvar _ | bvar _ => simp at h
    have hf : ∀ a, b₂ = .fvar a → a ∉ (χ.replaceObjAtom b₂ b₁).fvars := by
      intro a ha hm; subst ha
      rcases Form.fvars_replaceObjAtom_subset (.fvar a) b₁ χ hm with h | h
      · exact h.2 (by simp)
      · cases b₁ with
        | fvar a₁ =>
          simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at h
          exact heq (congrArg ObjAtom.fvar h.symm)
        | cons _ | bvar _ => simp at h
    exact (sat_withObjAtom_of_notMem M t v o hc hf).symm.trans h1

/-- Semantic equivalence between nominal substitution `χ.substNom j₂ (.nom j₁)` and
overriding `j₂` with `M.interpNom j₁`. -/
lemma sat_substNom_nom_withNom [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame}
    (j₁ j₂ : Nom) (χ : Form Pred Cons Nom) :
    Sat M t v (χ.substNom j₂ (.nom j₁)) ↔
      Sat (M.withNom j₂ (M.interpNom j₁)) t v χ := by
  by_cases heq : j₁ = j₂
  · subst heq
    exact (sat_substNom_of_eq (TenseAtom.tvarSet_nom j₁)
        (by rw [evalTenseAtom_nom]) χ).trans
      (sat_withNom_self M t v j₁ χ).symm
  · have hmeq : (M.withNom j₂ (M.interpNom j₁)).interpNom j₂ =
        evalTenseAtom (M.withNom j₂ (M.interpNom j₁)) v (.nom j₁) := by
      rw [evalTenseAtom_nom (M.withNom j₂ (M.interpNom j₁)) v j₁,
        TenseModel.withNom_interpNom_self, TenseModel.withNom_interpNom_of_ne M heq]
    have h1 : Sat (M.withNom j₂ (M.interpNom j₁)) t v (χ.substNom j₂ (.nom j₁)) ↔
        Sat (M.withNom j₂ (M.interpNom j₁)) t v χ :=
      sat_substNom_of_eq (TenseAtom.tvarSet_nom j₁) hmeq χ
    have hj₂ : j₂ ∉ (χ.substNom j₂ (.nom j₁)).noms := by
      intro hm
      rcases Form.noms_substNom_subset j₂ (.nom j₁) χ hm with h | h
      · exact h.2 rfl
      · simp only [TenseAtom.nomSet_nom, Set.mem_singleton_iff] at h
        exact heq h.symm
    exact (sat_withNom_of_notMem hj₂).symm.trans h1

/-- Constant occurrences of a branch atom lie in `BranchCons`. -/
lemma objAtom_consSet_subset_branch {B : Set (Form Pred Cons Nom)} {b : ObjAtom Cons}
    (hb : b ∈ BranchObjAtoms B) : b.consSet ⊆ BranchCons B := by
  intro c hc; cases b with
  | fvar _ | bvar _ => simp at hc
  | cons c₀ =>
    simp only [ObjAtom.consSet_cons, Set.mem_singleton_iff] at hc
    exact hc ▸ mem_branchObjAtoms_cons.mp hb

/-- Free object-variable occurrences of a branch atom lie in `BranchFVars`. -/
lemma objAtom_fvarSet_subset_branch {B : Set (Form Pred Cons Nom)} {b : ObjAtom Cons}
    (hb : b ∈ BranchObjAtoms B) : b.fvarSet ⊆ BranchFVars B := by
  intro a ha; cases b with
  | cons _ | bvar _ => simp at ha
  | fvar a₀ =>
    simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at ha
    exact ha ▸ mem_branchObjAtoms_fvar.mp hb

/-- Nominal bound for `@_j (φ[x/j])`. -/
lemma noms_substTVar_nom_atNom_subset {j : Nom} {x : ℕ} {φ : Form Pred Cons Nom} :
    (.atNom j (φ.substTVar x (.nom j)) : Form Pred Cons Nom).noms ⊆ ({j} ∪ φ.noms) := by
  intro k hk
  simp only [Form.noms_atAtom, TenseAtom.nomSet_nom, Set.mem_union, Set.mem_singleton_iff] at hk
  rcases hk with rfl | hk
  · exact .inl rfl
  · rcases Form.noms_substTVar_subset x (.nom j) φ hk with h2 | h2
    · exact .inr h2
    · simp only [TenseAtom.nomSet_nom, Set.mem_singleton_iff] at h2; exact .inl h2

/-- Eliminator for one object atom `b` against optional leftover constant/fvar sets `(Sc, Sf)`
on the left side when `χ` holds in every `(M, t, v)` satisfying `L`. -/
lemma biasedInterp_elim_opt_objAtom_left
    {L R : Set (Form Pred Cons Nom)} {Sc : Set Cons} {Sf : Set ℕ} {b : ObjAtom Cons}
    (hb : b.isFreeOrCons = true) {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ (BranchCons L ∪ Sc ∪ b.consSet) ∩ BranchCons R)
    (hf : χ.fvars ⊆ (BranchFVars L ∪ Sf ∪ b.fvarSet) ∩ BranchFVars R)
    (hn : χ.noms ⊆ BranchNoms L ∩ BranchNoms R)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ' : Form Pred Cons Nom, χ'.NoFreeBinders ∧
      χ'.preds ⊆ BranchPreds L ∩ BranchPreds R ∧
      χ'.consSet ⊆ (BranchCons L ∪ Sc) ∩ BranchCons R ∧
      χ'.fvars ⊆ (BranchFVars L ∪ Sf) ∩ BranchFVars R ∧
      χ'.noms ⊆ BranchNoms L ∩ BranchNoms R ∧
      (∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
        (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ') ∧
      (∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
        (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ' → ¬ (∀ δ ∈ R, Sat M t v δ)) := by
  classical
  by_cases hmem : b ∈ BranchObjAtoms L
  · have hbc := objAtom_consSet_subset_branch hmem
    have hbf := objAtom_fvarSet_subset_branch hmem
    refine ⟨χ, hnfb, hp, ?_, ?_, hn, hl, hr⟩
    · intro c hm; have h0 := hc hm
      rcases h0.1 with ((h1 | h1) | h1)
      · exact ⟨.inl h1, h0.2⟩
      · exact ⟨.inr h1, h0.2⟩
      · exact ⟨.inl (hbc h1), h0.2⟩
    · intro a hm; have h0 := hf hm
      rcases h0.1 with ((h1 | h1) | h1)
      · exact ⟨.inl h1, h0.2⟩
      · exact ⟨.inr h1, h0.2⟩
      · exact ⟨.inl (hbf h1), h0.2⟩
  · refine ⟨bindUnivObjAtom b χ, bindUnivObjAtom_noFreeBinders b hnfb,
      by rwa [bindUnivObjAtom_preds], ?_, ?_, by rwa [bindUnivObjAtom_noms], ?_, ?_⟩
    · intro c hm
      have hs := bindUnivObjAtom_consSet_subset b χ hm
      exact ⟨(hc hs.1).1.resolve_right hs.2, (hc hs.1).2⟩
    · intro a hm
      have hs := bindUnivObjAtom_fvars_subset b χ hm
      exact ⟨(hf hs.1).1.resolve_right hs.2, (hf hs.1).2⟩
    · intro M t v hL
      refine (sat_bindUnivObjAtom hb χ).mpr fun o ↦
        hl (M.withObjAtom b o) t (v.withObjAtom b o) ?_
      intro γ hγ
      exact (sat_withObjAtom_branch_of_notMem M t v hmem o hγ).mpr (hL γ hγ)
    · intro M t v hsat hR
      have h1 := (sat_bindUnivObjAtom hb χ).mp hsat (evalObjAtom M v b)
      exact hr M t v ((sat_withObjAtom_self M t v b χ).mp h1) hR

/-- Dual eliminator for one object atom `b` against optional leftover sets `(Sc, Sf)` on the
right side when `χ` refutes `R` in every `(M, t, v)`. -/
lemma biasedInterp_elim_opt_objAtom_right
    {L R : Set (Form Pred Cons Nom)} {Sc : Set Cons} {Sf : Set ℕ} {b : ObjAtom Cons}
    (hb : b.isFreeOrCons = true) {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ BranchCons L ∩ (BranchCons R ∪ Sc ∪ b.consSet))
    (hf : χ.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ Sf ∪ b.fvarSet))
    (hn : χ.noms ⊆ BranchNoms L ∩ BranchNoms R)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ' : Form Pred Cons Nom, χ'.NoFreeBinders ∧
      χ'.preds ⊆ BranchPreds L ∩ BranchPreds R ∧
      χ'.consSet ⊆ BranchCons L ∩ (BranchCons R ∪ Sc) ∧
      χ'.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ Sf) ∧
      χ'.noms ⊆ BranchNoms L ∩ BranchNoms R ∧
      (∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
        (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ') ∧
      (∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
        (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ' → ¬ (∀ δ ∈ R, Sat M t v δ)) := by
  classical
  by_cases hmem : b ∈ BranchObjAtoms R
  · have hbc := objAtom_consSet_subset_branch hmem
    have hbf := objAtom_fvarSet_subset_branch hmem
    refine ⟨χ, hnfb, hp, ?_, ?_, hn, hl, hr⟩
    · intro c hm; have h0 := hc hm
      rcases h0.2 with ((h1 | h1) | h1)
      · exact ⟨h0.1, .inl h1⟩
      · exact ⟨h0.1, .inr h1⟩
      · exact ⟨h0.1, .inl (hbc h1)⟩
    · intro a hm; have h0 := hf hm
      rcases h0.2 with ((h1 | h1) | h1)
      · exact ⟨h0.1, .inl h1⟩
      · exact ⟨h0.1, .inr h1⟩
      · exact ⟨h0.1, .inl (hbf h1)⟩
  · refine ⟨bindExObjAtom b χ, bindExObjAtom_noFreeBinders b hnfb,
      by rwa [bindExObjAtom_preds], ?_, ?_, by rwa [bindExObjAtom_noms], ?_, ?_⟩
    · intro c hm
      have hs := bindExObjAtom_consSet_subset b χ hm
      exact ⟨(hc hs.1).1, (hc hs.1).2.resolve_right hs.2⟩
    · intro a hm
      have hs := bindExObjAtom_fvars_subset b χ hm
      exact ⟨(hf hs.1).1, (hf hs.1).2.resolve_right hs.2⟩
    · intro M t v hL
      exact (sat_bindExObjAtom hb χ).mpr
        ⟨evalObjAtom M v b, (sat_withObjAtom_self M t v b χ).mpr (hl M t v hL)⟩
    · intro M t v hsat hR
      rcases (sat_bindExObjAtom hb χ).mp hsat with ⟨o, ho⟩
      refine hr (M.withObjAtom b o) t (v.withObjAtom b o) ho fun δ hδ ↦ ?_
      exact (sat_withObjAtom_branch_of_notMem M t v hmem o hδ).mpr (hR δ hδ)

/-- Eliminator for nominal `j` on the left side when `χ` holds for every `(M, t, v)` satisfying
`L`, using `bindUnivNom j` whenever `j ∉ BranchNoms L`. -/
lemma biasedInterp_elim_opt_nom_left {L R : Set (Form Pred Cons Nom)}
    {j : Nom} {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ BranchCons L ∩ BranchCons R)
    (hf : χ.fvars ⊆ BranchFVars L ∩ BranchFVars R)
    (hn : χ.noms ⊆ insert j (BranchNoms L) ∩ BranchNoms R)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  classical
  by_cases hmem : j ∈ BranchNoms L
  · exact ⟨χ, hnfb, hp, hc, hf,
      hn.trans (Set.inter_subset_inter_left _ (Set.insert_subset hmem Set.Subset.rfl)), hl, hr⟩
  · refine biasedInterp_elim_nom_left hnfb hp hc hf hn (fun M t v s hL ↦ ?_) hr
    exact hl (M.withNom j s) t v fun γ hγ ↦
      (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hmem hγ)).mpr (hL γ hγ)

/-- Dual eliminator for nominal `j` on the right side when `χ` refutes `R` for every `(M, t, v)`,
using `bindExNom j` whenever `j ∉ BranchNoms R`. -/
lemma biasedInterp_elim_opt_nom_right {L R : Set (Form Pred Cons Nom)}
    {j : Nom} {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ BranchCons L ∩ BranchCons R)
    (hf : χ.fvars ⊆ BranchFVars L ∩ BranchFVars R)
    (hn : χ.noms ⊆ BranchNoms L ∩ insert j (BranchNoms R))
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  classical
  by_cases hmem : j ∈ BranchNoms R
  · exact ⟨χ, hnfb, hp, hc, hf,
      hn.trans (Set.inter_subset_inter_right _ (Set.insert_subset hmem Set.Subset.rfl)), hl, hr⟩
  · refine biasedInterp_elim_nom_right hnfb hp hc hf hn hl (fun M t v s hs hR ↦ ?_)
    exact hr (M.withNom j s) t v hs fun δ hδ ↦
      (sat_withNom_of_notMem (notMem_noms_of_notMem_branchNoms hmem hδ)).mpr (hR δ hδ)

/-- Helper packaging a left-side single-branch implication step when conclusion symbols stay in
`L`. -/
lemma biasedInterp_step_left {L R C : Set (Form Pred Cons Nom)} {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C) R χ)
    (hp : BranchPreds C ⊆ BranchPreds L)
    (hc : BranchCons C ⊆ BranchCons L)
    (hf : BranchFVars C ⊆ BranchFVars L)
    (hn : BranchNoms C ⊆ BranchNoms L)
    (himp : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame),
      (∀ γ ∈ L, Sat M t v γ) → ∀ γ ∈ C, Sat M t v γ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_replace_left hχ
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl hp))
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl hc))
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl hf))
    (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl hn))
    fun M t v hL γ hγ ↦ hγ.elim (hL γ) (himp M t v hL γ)

/-- Helper packaging a right-side single-branch implication step when conclusion symbols stay in
`R`. -/
lemma biasedInterp_step_right {L R C : Set (Form Pred Cons Nom)} {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C) χ)
    (hp : BranchPreds C ⊆ BranchPreds R)
    (hc : BranchCons C ⊆ BranchCons R)
    (hf : BranchFVars C ⊆ BranchFVars R)
    (hn : BranchNoms C ⊆ BranchNoms R)
    (himp : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame),
      (∀ δ ∈ R, Sat M t v δ) → ∀ δ ∈ C, Sat M t v δ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_replace_right hχ
    (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl hp))
    (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl hc))
    (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl hf))
    (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl hn))
    fun M t v hR δ hδ ↦ hδ.elim (hR δ) (himp M t v hR δ)

/-- Single-premise symbol-preserving left lift from `θ₀ ∈ L` to `{θ₁}`. -/
lemma biasedInterp_mono1_left {L R : Set (Form Pred Cons Nom)}
    {θ₀ θ₁ : Form Pred Cons Nom} (hθ : θ₀ ∈ L)
    (hp : θ₁.preds ⊆ θ₀.preds) (hc : θ₁.consSet ⊆ θ₀.consSet)
    (hf : θ₁.fvars ⊆ θ₀.fvars) (hn : θ₁.noms ⊆ θ₀.noms)
    (himp : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v θ₀ → Sat M t v θ₁)
    {χ : Form Pred Cons Nom} (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ {θ₁}) R χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_left hχ
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchPreds_of_mem hθ (hp h1))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchCons_of_mem hθ (hc h1))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchFVars_of_mem hθ (hf h1))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchNoms_of_mem hθ (hn h1))
    (fun M t v hL _ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl; exact himp M t v (hL _ hθ))

/-- Single-premise symbol-preserving right lift from `θ₀ ∈ R` to `{θ₁}`. -/
lemma biasedInterp_mono1_right {L R : Set (Form Pred Cons Nom)}
    {θ₀ θ₁ : Form Pred Cons Nom} (hθ : θ₀ ∈ R)
    (hp : θ₁.preds ⊆ θ₀.preds) (hc : θ₁.consSet ⊆ θ₀.consSet)
    (hf : θ₁.fvars ⊆ θ₀.fvars) (hn : θ₁.noms ⊆ θ₀.noms)
    (himp : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), Sat M t v θ₀ → Sat M t v θ₁)
    {χ : Form Pred Cons Nom} (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {θ₁}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (fun _ h ↦ by
      rcases mem_branchPreds_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchPreds_of_mem hθ (hp h1))
    (fun _ h ↦ by
      rcases mem_branchCons_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchCons_of_mem hθ (hc h1))
    (fun _ h ↦ by
      rcases mem_branchFVars_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchFVars_of_mem hθ (hf h1))
    (fun _ h ↦ by
      rcases mem_branchNoms_iff.mp h with ⟨_, rfl, h1⟩; exact mem_branchNoms_of_mem hθ (hn h1))
    (fun M t v hR _ hδ ↦ by
      rcases Set.mem_singleton_iff.mp hδ with rfl; exact himp M t v (hR _ hθ))

end Helpers

end Papers.arxiv_2412_01484
