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

public import Papers.arxiv_2412_01484.BiasedTableau

/-!
# Object-Atom and Nominal Eliminators for Biased Tableau Interpolants

This module defines the syntactic binder operations (`bindUnivObjAtom`, `bindExObjAtom`,
`bindUnivNom`, `bindExNom`, `bindDownNom`) and proves the high-level interpolant-transport lemmas
for eliminating opposite-side object atoms, nominals, equalities, and hybrid modalities in the
Craig Interpolation proof.

## Main declarations

- `Papers.arxiv_2412_01484.bindUnivObjAtom`, `bindExObjAtom`: fresh `BVAR` quantifiers over an
  object atom.
- `Papers.arxiv_2412_01484.bindUnivNom`, `bindExNom`, `bindDownNom`: definable world
  quantifiers and $\downarrow$-binder over a nominal.
- `Papers.arxiv_2412_01484.biasedInterp_elim_objAtom_left`, `biasedInterp_elim_objAtom_right`,
  `biasedInterp_elim_nom_left`, `biasedInterp_elim_nom_right`: one-step eliminator combinators.

## Source correspondence

- `main.tex`: quantifier and
  nominal-binding steps in constructive tableau interpolation.

## Formalization Notes

- Replaces the four invalid $\downarrow_{\bm{x}}(\dots)[\bm{j}_2/\bm{x}]$ steps in
  Theorem 10 (`main.tex:811`) with `bindUnivNom` / `bindExNom` (`Form.univWorld` / `Form.exWorld`).
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section Eliminators

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-! ### Syntactic Binding Eliminators -/

/-- Fresh `BVAR` universal quantification binding every occurrence of object atom `b`. -/
noncomputable def bindUnivObjAtom [DecidableEq Cons]
    (b : ObjAtom Cons) (χ : Form Pred Cons Nom) : Form Pred Cons Nom :=
  let z := Classical.choose χ.finite_allBVars.exists_notMem
  .all z (χ.replaceObjAtom b (.bvar z))

/-- Fresh `BVAR` existential quantification binding every occurrence of object atom `b`. -/
noncomputable def bindExObjAtom [DecidableEq Cons]
    (b : ObjAtom Cons) (χ : Form Pred Cons Nom) : Form Pred Cons Nom :=
  let z := Classical.choose χ.finite_allBVars.exists_notMem
  .ex z (χ.replaceObjAtom b (.bvar z))

/-- Fresh `TVAR` universal world quantification binding every occurrence of nominal `j`. -/
noncomputable def bindUnivNom [DecidableEq Nom]
    (j : Nom) (χ : Form Pred Cons Nom) : Form Pred Cons Nom :=
  let z := Classical.choose χ.finite_allTVars.exists_notMem
  Form.univWorld z (χ.substNom j (.tvar z))

/-- Fresh `TVAR` existential world quantification binding every occurrence of nominal `j`. -/
noncomputable def bindExNom [DecidableEq Nom]
    (j : Nom) (χ : Form Pred Cons Nom) : Form Pred Cons Nom :=
  let z := Classical.choose χ.finite_allTVars.exists_notMem
  Form.exWorld z (χ.substNom j (.tvar z))

/-- Fresh `TVAR` $\downarrow$-binding of nominal `j` to the evaluation world. -/
noncomputable def bindDownNom [DecidableEq Nom]
    (j : Nom) (χ : Form Pred Cons Nom) : Form Pred Cons Nom :=
  let z := Classical.choose χ.finite_allTVars.exists_notMem
  .down z (χ.substNom j (.tvar z))

lemma bindUnivObjAtom_noFreeBinders [DecidableEq Cons] (b : ObjAtom Cons)
    {χ : Form Pred Cons Nom} (hχ : χ.NoFreeBinders) :
    (bindUnivObjAtom b χ).NoFreeBinders := by
  dsimp only [bindUnivObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  rw [Form.noFreeBinders_iff] at hχ ⊢
  rw [Form.all_def]
  simp only [Form.freeBVars_neg, Form.freeBVars_ex, Form.freeTVars_neg, Form.freeTVars_ex,
    Form.freeTVars_replaceObjAtom, hχ.2]
  refine ⟨Set.sdiff_eq_empty.mpr ?_, trivial⟩
  exact (Form.freeBVars_replaceObjAtom_bvar_subset b z χ).trans (by simp [hχ.1])

lemma bindExObjAtom_noFreeBinders [DecidableEq Cons] (b : ObjAtom Cons)
    {χ : Form Pred Cons Nom} (hχ : χ.NoFreeBinders) :
    (bindExObjAtom b χ).NoFreeBinders := by
  dsimp only [bindExObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  rw [Form.noFreeBinders_iff] at hχ ⊢
  simp only [Form.freeBVars_ex, Form.freeTVars_ex, Form.freeTVars_replaceObjAtom, hχ.2]
  refine ⟨Set.sdiff_eq_empty.mpr ?_, trivial⟩
  exact (Form.freeBVars_replaceObjAtom_bvar_subset b z χ).trans (by simp [hχ.1])

lemma bindUnivObjAtom_preds [DecidableEq Cons] (b : ObjAtom Cons) (χ : Form Pred Cons Nom) :
    (bindUnivObjAtom b χ).preds = χ.preds := by
  simp [bindUnivObjAtom, Form.all_def]

lemma bindExObjAtom_preds [DecidableEq Cons] (b : ObjAtom Cons) (χ : Form Pred Cons Nom) :
    (bindExObjAtom b χ).preds = χ.preds := by
  simp [bindExObjAtom]

lemma bindUnivObjAtom_noms [DecidableEq Cons] (b : ObjAtom Cons) (χ : Form Pred Cons Nom) :
    (bindUnivObjAtom b χ).noms = χ.noms := by
  simp [bindUnivObjAtom, Form.all_def]

lemma bindExObjAtom_noms [DecidableEq Cons] (b : ObjAtom Cons) (χ : Form Pred Cons Nom) :
    (bindExObjAtom b χ).noms = χ.noms := by
  simp [bindExObjAtom]

lemma bindUnivObjAtom_consSet_subset [DecidableEq Cons] (b : ObjAtom Cons)
    (χ : Form Pred Cons Nom) :
    (bindUnivObjAtom b χ).consSet ⊆ χ.consSet \ b.consSet := by
  dsimp only [bindUnivObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  rw [Form.all_def, Form.consSet_neg, Form.consSet_ex, Form.consSet_neg]
  simpa using Form.consSet_replaceObjAtom_subset b (.bvar z) χ

lemma bindExObjAtom_consSet_subset [DecidableEq Cons] (b : ObjAtom Cons)
    (χ : Form Pred Cons Nom) :
    (bindExObjAtom b χ).consSet ⊆ χ.consSet \ b.consSet := by
  dsimp only [bindExObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  rw [Form.consSet_ex]
  simpa using Form.consSet_replaceObjAtom_subset b (.bvar z) χ

lemma bindUnivObjAtom_fvars_subset [DecidableEq Cons] (b : ObjAtom Cons)
    (χ : Form Pred Cons Nom) :
    (bindUnivObjAtom b χ).fvars ⊆ χ.fvars \ b.fvarSet := by
  dsimp only [bindUnivObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  rw [Form.all_def, Form.fvars_neg, Form.fvars_ex, Form.fvars_neg]
  simpa using Form.fvars_replaceObjAtom_subset b (.bvar z) χ

lemma bindExObjAtom_fvars_subset [DecidableEq Cons] (b : ObjAtom Cons)
    (χ : Form Pred Cons Nom) :
    (bindExObjAtom b χ).fvars ⊆ χ.fvars \ b.fvarSet := by
  dsimp only [bindExObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  rw [Form.fvars_ex]
  simpa using Form.fvars_replaceObjAtom_subset b (.bvar z) χ

theorem sat_bindUnivObjAtom [DecidableEq Cons]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {b : ObjAtom Cons} (hb : b.isFreeOrCons = true) (χ : Form Pred Cons Nom) :
    Sat M t v (bindUnivObjAtom b χ) ↔
      ∀ o : M.frame.Obj, Sat (M.withObjAtom b o) t (v.withObjAtom b o) χ := by
  dsimp only [bindUnivObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  have hz : z ∉ χ.allBVars := Classical.choose_spec χ.finite_allBVars.exists_notMem
  rw [sat_all]
  exact forall_congr' fun o ↦ (sat_replaceObjAtom_bvar_withObjAtom M t v hb o χ hz).symm

theorem sat_bindExObjAtom [DecidableEq Cons]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {b : ObjAtom Cons} (hb : b.isFreeOrCons = true) (χ : Form Pred Cons Nom) :
    Sat M t v (bindExObjAtom b χ) ↔
      ∃ o : M.frame.Obj, Sat (M.withObjAtom b o) t (v.withObjAtom b o) χ := by
  dsimp only [bindExObjAtom]
  set z := Classical.choose χ.finite_allBVars.exists_notMem
  have hz : z ∉ χ.allBVars := Classical.choose_spec χ.finite_allBVars.exists_notMem
  rw [sat_ex]
  exact exists_congr fun o ↦ (sat_replaceObjAtom_bvar_withObjAtom M t v hb o χ hz).symm

lemma bindUnivNom_noFreeBinders [DecidableEq Nom] (j : Nom)
    {χ : Form Pred Cons Nom} (hχ : χ.NoFreeBinders) :
    (bindUnivNom j χ).NoFreeBinders := by
  dsimp only [bindUnivNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  rw [Form.noFreeBinders_iff] at hχ
  exact NoFreeBinders.univWorld
    (by rw [Form.freeBVars_substNom, hχ.1])
    ((Form.freeTVars_substNom_tvar_subset j z χ).trans (by simp [hχ.2]))

lemma bindExNom_noFreeBinders [DecidableEq Nom] (j : Nom)
    {χ : Form Pred Cons Nom} (hχ : χ.NoFreeBinders) :
    (bindExNom j χ).NoFreeBinders := by
  dsimp only [bindExNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  rw [Form.noFreeBinders_iff] at hχ
  exact NoFreeBinders.exWorld
    (by rw [Form.freeBVars_substNom, hχ.1])
    ((Form.freeTVars_substNom_tvar_subset j z χ).trans (by simp [hχ.2]))

lemma bindDownNom_noFreeBinders [DecidableEq Nom] (j : Nom)
    {χ : Form Pred Cons Nom} (hχ : χ.NoFreeBinders) :
    (bindDownNom j χ).NoFreeBinders := by
  dsimp only [bindDownNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  rw [Form.noFreeBinders_iff] at hχ
  rw [Form.noFreeBinders_iff, Form.freeBVars_down, Form.freeBVars_substNom, hχ.1,
    Form.freeTVars_down]
  exact ⟨rfl, Set.sdiff_eq_empty.mpr
    ((Form.freeTVars_substNom_tvar_subset j z χ).trans (by simp [hχ.2]))⟩

lemma bindUnivNom_preds [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindUnivNom j χ).preds = χ.preds := by simp [bindUnivNom]

lemma bindExNom_preds [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindExNom j χ).preds = χ.preds := by simp [bindExNom]

lemma bindDownNom_preds [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindDownNom j χ).preds = χ.preds := by simp [bindDownNom]

lemma bindUnivNom_consSet [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindUnivNom j χ).consSet = χ.consSet := by simp [bindUnivNom]

lemma bindExNom_consSet [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindExNom j χ).consSet = χ.consSet := by simp [bindExNom]

lemma bindDownNom_consSet [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindDownNom j χ).consSet = χ.consSet := by simp [bindDownNom]

lemma bindUnivNom_fvars [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindUnivNom j χ).fvars = χ.fvars := by simp [bindUnivNom]

lemma bindExNom_fvars [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindExNom j χ).fvars = χ.fvars := by simp [bindExNom]

lemma bindDownNom_fvars [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindDownNom j χ).fvars = χ.fvars := by simp [bindDownNom]

lemma bindUnivNom_noms_subset [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindUnivNom j χ).noms ⊆ χ.noms \ {j} := by
  dsimp only [bindUnivNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  rw [noms_univWorld]
  simpa using Form.noms_substNom_subset j (.tvar z) χ

lemma bindExNom_noms_subset [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindExNom j χ).noms ⊆ χ.noms \ {j} := by
  dsimp only [bindExNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  rw [noms_exWorld]
  simpa using Form.noms_substNom_subset j (.tvar z) χ

lemma bindDownNom_noms_subset [DecidableEq Nom] (j : Nom) (χ : Form Pred Cons Nom) :
    (bindDownNom j χ).noms ⊆ χ.noms \ {j} := by
  dsimp only [bindDownNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  rw [Form.noms_down]
  simpa using Form.noms_substNom_subset j (.tvar z) χ

theorem sat_bindUnivNom [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    (j : Nom) (χ : Form Pred Cons Nom) :
    Sat M t v (bindUnivNom j χ) ↔ ∀ s : M.frame.Time, Sat (M.withNom j s) t v χ := by
  dsimp only [bindUnivNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  have hz : z ∉ χ.allTVars := Classical.choose_spec χ.finite_allTVars.exists_notMem
  rw [sat_univWorld]
  exact forall_congr' fun s ↦ (sat_substNom_tvar_withNom M t v j s χ hz).symm

theorem sat_bindExNom [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    (j : Nom) (χ : Form Pred Cons Nom) :
    Sat M t v (bindExNom j χ) ↔ ∃ s : M.frame.Time, Sat (M.withNom j s) t v χ := by
  dsimp only [bindExNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  have hz : z ∉ χ.allTVars := Classical.choose_spec χ.finite_allTVars.exists_notMem
  rw [sat_exWorld]
  exact exists_congr fun s ↦ (sat_substNom_tvar_withNom M t v j s χ hz).symm

theorem sat_bindDownNom [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    (j : Nom) (χ : Form Pred Cons Nom) :
    Sat M t v (bindDownNom j χ) ↔ Sat (M.withNom j t) t v χ := by
  dsimp only [bindDownNom]
  set z := Classical.choose χ.finite_allTVars.exists_notMem
  have hz : z ∉ χ.allTVars := Classical.choose_spec χ.finite_allTVars.exists_notMem
  rw [sat_down]
  exact (sat_substNom_tvar_withNom M t v j t χ hz).symm

lemma sat_withNom_self [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) (v : Assignment M.frame)
    (j : Nom) (φ : Form Pred Cons Nom) :
    Sat (M.withNom j (M.interpNom j)) t v φ ↔ Sat M t v φ :=
  sat_model_coincidence (F := M.frame) (v := v) (fun k _ ↦ by
    by_cases hk : k = j <;> simp [hk]) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-! ### High-Level Eliminator Combinators for `IsBiasedInterp` -/

/-- Eliminate a single object atom `b` from the right side of a left-biased interpolant if
`b ∉ BranchObjAtoms L`, via `bindUnivObjAtom`. -/
lemma biasedInterp_elim_objAtom_left [DecidableEq Cons] {L R : Set (Form Pred Cons Nom)}
    {b : ObjAtom Cons} (hb : b.isFreeOrCons = true) {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ (BranchCons L ∪ b.consSet) ∩ BranchCons R)
    (hf : χ.fvars ⊆ (BranchFVars L ∪ b.fvarSet) ∩ BranchFVars R)
    (hn : χ.noms ⊆ BranchNoms L ∩ BranchNoms R)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame) (o : M.frame.Obj),
      (∀ γ ∈ L, Sat M t v γ) → Sat (M.withObjAtom b o) t (v.withObjAtom b o) χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame),
      Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  by_cases hmem : b ∈ BranchObjAtoms L
  · have hbc : b.consSet ⊆ BranchCons L := by
      intro c hcm; cases b with
      | fvar _ | bvar _ => simp at hcm
      | cons c₀ => simp only [ObjAtom.consSet_cons, Set.mem_singleton_iff] at hcm
                   exact hcm ▸ mem_branchObjAtoms_cons.mp hmem
    have hbf : b.fvarSet ⊆ BranchFVars L := by
      intro a ham; cases b with
      | cons _ | bvar _ => simp at ham
      | fvar a₀ => simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at ham
                   exact ham ▸ mem_branchObjAtoms_fvar.mp hmem
    refine ⟨χ, hnfb, hp,
      hc.trans (Set.inter_subset_inter_left _ (Set.union_subset Set.Subset.rfl hbc)),
      hf.trans (Set.inter_subset_inter_left _ (Set.union_subset Set.Subset.rfl hbf)),
      hn, fun M t v hL ↦ ?_, hr⟩
    exact (sat_withObjAtom_self M t v b χ).mp (hl M t v (evalObjAtom M v b) hL)
  · refine ⟨bindUnivObjAtom b χ, bindUnivObjAtom_noFreeBinders b hnfb,
      by rwa [bindUnivObjAtom_preds], ?_, ?_, by rwa [bindUnivObjAtom_noms], ?_, ?_⟩
    · intro c hcm
      have hs := bindUnivObjAtom_consSet_subset b χ hcm
      exact ⟨(hc hs.1).1.resolve_right hs.2, (hc hs.1).2⟩
    · intro a ham
      have hs := bindUnivObjAtom_fvars_subset b χ ham
      exact ⟨(hf hs.1).1.resolve_right hs.2, (hf hs.1).2⟩
    · intro M t v hL
      exact (sat_bindUnivObjAtom hb χ).mpr fun o ↦ hl M t v o hL
    · intro M t v hsat hR
      have h1 := (sat_bindUnivObjAtom hb χ).mp hsat (evalObjAtom M v b)
      exact hr M t v ((sat_withObjAtom_self M t v b χ).mp h1) hR

/-- Dual eliminator for an object atom `b` when `b ∉ BranchObjAtoms R`, via `bindExObjAtom`. -/
lemma biasedInterp_elim_objAtom_right [DecidableEq Cons] {L R : Set (Form Pred Cons Nom)}
    {b : ObjAtom Cons} (hb : b.isFreeOrCons = true) {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ BranchCons L ∩ (BranchCons R ∪ b.consSet))
    (hf : χ.fvars ⊆ BranchFVars L ∩ (BranchFVars R ∪ b.fvarSet))
    (hn : χ.noms ⊆ BranchNoms L ∩ BranchNoms R)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame) (o : M.frame.Obj),
      Sat (M.withObjAtom b o) t (v.withObjAtom b o) χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  by_cases hmem : b ∈ BranchObjAtoms R
  · have hbc : b.consSet ⊆ BranchCons R := by
      intro c hcm; cases b with
      | fvar _ | bvar _ => simp at hcm
      | cons c₀ => simp only [ObjAtom.consSet_cons, Set.mem_singleton_iff] at hcm
                   exact hcm ▸ mem_branchObjAtoms_cons.mp hmem
    have hbf : b.fvarSet ⊆ BranchFVars R := by
      intro a ham; cases b with
      | cons _ | bvar _ => simp at ham
      | fvar a₀ => simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at ham
                   exact ham ▸ mem_branchObjAtoms_fvar.mp hmem
    refine ⟨χ, hnfb, hp,
      hc.trans (Set.inter_subset_inter_right _ (Set.union_subset Set.Subset.rfl hbc)),
      hf.trans (Set.inter_subset_inter_right _ (Set.union_subset Set.Subset.rfl hbf)),
      hn, hl, fun M t v hsat hR ↦ ?_⟩
    exact hr M t v (evalObjAtom M v b) ((sat_withObjAtom_self M t v b χ).mpr hsat) hR
  · refine ⟨bindExObjAtom b χ, bindExObjAtom_noFreeBinders b hnfb,
      by rwa [bindExObjAtom_preds], ?_, ?_, by rwa [bindExObjAtom_noms], ?_, ?_⟩
    · intro c hcm
      have hs := bindExObjAtom_consSet_subset b χ hcm
      exact ⟨(hc hs.1).1, (hc hs.1).2.resolve_right hs.2⟩
    · intro a ham
      have hs := bindExObjAtom_fvars_subset b χ ham
      exact ⟨(hf hs.1).1, (hf hs.1).2.resolve_right hs.2⟩
    · intro M t v hL
      exact (sat_bindExObjAtom hb χ).mpr
        ⟨evalObjAtom M v b, (sat_withObjAtom_self M t v b χ).mpr (hl M t v hL)⟩
    · intro M t v hsat hR
      rcases (sat_bindExObjAtom hb χ).mp hsat with ⟨o, ho⟩
      exact hr M t v o ho hR

/-- Eliminate nominal `j` from a left-side interpolant when `j ∉ BranchNoms L`, via
`bindUnivNom`. -/
lemma biasedInterp_elim_nom_left [DecidableEq Nom] {L R : Set (Form Pred Cons Nom)}
    {j : Nom} {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ BranchCons L ∩ BranchCons R)
    (hf : χ.fvars ⊆ BranchFVars L ∩ BranchFVars R)
    (hn : χ.noms ⊆ insert j (BranchNoms L) ∩ BranchNoms R)
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame) (s : M.frame.Time),
      (∀ γ ∈ L, Sat M t v γ) → Sat (M.withNom j s) t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame),
      Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  by_cases hmem : j ∈ BranchNoms L
  · refine ⟨χ, hnfb, hp, hc, hf,
      hn.trans (Set.inter_subset_inter_left _ (Set.insert_subset hmem Set.Subset.rfl)),
      fun M t v hL ↦ (sat_withNom_self M t v j χ).mp (hl M t v (M.interpNom j) hL), hr⟩
  · refine ⟨bindUnivNom j χ, bindUnivNom_noFreeBinders j hnfb,
      by rwa [bindUnivNom_preds], by rwa [bindUnivNom_consSet], by rwa [bindUnivNom_fvars],
      ?_, ?_, ?_⟩
    · intro k hk
      have hs := bindUnivNom_noms_subset j χ hk
      exact ⟨(hn hs.1).1.resolve_left hs.2, (hn hs.1).2⟩
    · intro M t v hL
      exact (sat_bindUnivNom j χ).mpr fun s ↦ hl M t v s hL
    · intro M t v hsat hR
      have h1 := (sat_bindUnivNom j χ).mp hsat (M.interpNom j)
      exact hr M t v ((sat_withNom_self M t v j χ).mp h1) hR

/-- Dual eliminator for nominal `j` when `j ∉ BranchNoms R`, via `bindExNom`. -/
lemma biasedInterp_elim_nom_right [DecidableEq Nom] {L R : Set (Form Pred Cons Nom)}
    {j : Nom} {χ : Form Pred Cons Nom}
    (hnfb : χ.NoFreeBinders)
    (hp : χ.preds ⊆ BranchPreds L ∩ BranchPreds R)
    (hc : χ.consSet ⊆ BranchCons L ∩ BranchCons R)
    (hf : χ.fvars ⊆ BranchFVars L ∩ BranchFVars R)
    (hn : χ.noms ⊆ BranchNoms L ∩ insert j (BranchNoms R))
    (hl : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ)
    (hr : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame) (s : M.frame.Time),
      Sat (M.withNom j s) t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)) :
    ∃ χ', IsBiasedInterp.{u, v, w, u₁, u₂} L R χ' := by
  by_cases hmem : j ∈ BranchNoms R
  · refine ⟨χ, hnfb, hp, hc, hf,
      hn.trans (Set.inter_subset_inter_right _ (Set.insert_subset hmem Set.Subset.rfl)),
      hl, fun M t v hsat hR ↦
        hr M t v (M.interpNom j) ((sat_withNom_self M t v j χ).mpr hsat) hR⟩
  · refine ⟨bindExNom j χ, bindExNom_noFreeBinders j hnfb,
      by rwa [bindExNom_preds], by rwa [bindExNom_consSet], by rwa [bindExNom_fvars],
      ?_, ?_, ?_⟩
    · intro k hk
      have hs := bindExNom_noms_subset j χ hk
      exact ⟨(hn hs.1).1, (hn hs.1).2.resolve_left hs.2⟩
    · intro M t v hL
      exact (sat_bindExNom j χ).mpr ⟨M.interpNom j, (sat_withNom_self M t v j χ).mpr (hl M t v hL)⟩
    · intro M t v hsat hR
      rcases (sat_bindExNom j χ).mp hsat with ⟨s, hs⟩
      exact hr M t v s hs hR

end Eliminators

end Papers.arxiv_2412_01484
