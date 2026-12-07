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

public import Papers.arxiv_2412_01484.SubstSemantics
public import Papers.arxiv_2412_01484.SymbolOccurrences

/-!
# Russell's Equivalence, Definable World Quantifiers, and Barcan Formula

This module proves Russell's reduction equivalence, defines the global
existential and universal world quantifiers $\mathsf{E}_x$ and $\mathsf{A}_x$ inside
$\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$ (repairing the nominal-binding step in
Theorem 10, `main.tex:811`), and proves the validity of the Barcan formula
(Figure 3(c), `main.tex:465-492`).

## Main declarations

- `Papers.arxiv_2412_01484.sat_russell_lambdaIota`: Russell's reduction equivalence.
- `Papers.arxiv_2412_01484.Form.exWorld`, `Papers.arxiv_2412_01484.Form.univWorld`: definable
  existential and universal world quantifiers preserving `preds`, `consSet`, `fvars`, and `noms`.
- `Papers.arxiv_2412_01484.sat_exWorld`, `Papers.arxiv_2412_01484.sat_univWorld`: exact
  semantic characterizations of `exWorld` and `univWorld`.
- `Papers.arxiv_2412_01484.valid_barcan`: validity of the Barcan formula.

## Source correspondence

- `main.tex`: Russell's equivalence.
- `main.tex`: Barcan formula validity.
- `main.tex`: nominal binding in
  tableau interpolation repaired via `exWorld` and `univWorld`.

## Formalization Notes

- Theorem 10 (`main.tex:811`) attempts to bind eliminated nominals in
  `(\texttt{L}\,{\imath_2^t}')`, `(\texttt{R}\,{\imath_2^t}')`, `(\texttt{L}\,\neg{@\imath^t})`,
  and `(\texttt{R}\,\neg{@\imath^t})` via $\downarrow_{\bm{x}}$, which fixes $\bm{x}$ to the
  evaluation world rather than quantifying over worlds; `Form.univWorld` and `Form.exWorld` provide
  the faithful hybrid-definable quantifiers.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section WorldQuantifiers

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Russell's reduction equivalence:
$(\lambda x\,\psi)(\iota y\,\varphi) \leftrightarrow
\exists x\,(\forall y\,(\varphi \leftrightarrow y = x) \land \psi)$
whenever $x \neq y$ and $x$ does not occur freely in $\varphi$. -/
theorem sat_russell_lambdaIota {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {x y : ℕ}
    {ψ φ : Form Pred Cons Nom} (hne : x ≠ y) (hfx : x ∉ φ.freeBVars) :
    Sat M t v (.lambdaIota x ψ y φ) ↔
      Sat M t v (.ex x (.and (.all y (.iff φ (.eq (.bvar y) (.bvar x)))) ψ)) := by
  simp only [sat_lambdaIota, sat_ex, sat_and, sat_all, sat_iff, sat_eq,
    evalObjAtom_bvar, Assignment.updateBVar_bvarVal_self,
    Assignment.updateBVar_bvarVal_of_ne _ hne]
  have hcoinc (o o' : M.frame.Obj) :
      Sat M t ((v.updateBVar x o).updateBVar y o') φ ↔ Sat M t (v.updateBVar y o') φ := by
    rw [Assignment.updateBVar_comm _ hne]
    refine sat_coincidence (fun z hz ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    have hzx : z ≠ x := fun h ↦ hfx (h ▸ hz)
    by_cases hzy : z = y
    · subst hzy; simp [hzx]
    · simp [hzy, hzx]
  constructor
  · rintro ⟨o, hφ, hψ, hu⟩
    refine ⟨o, fun o' ↦ ?_, hψ⟩
    rw [hcoinc o o']
    exact ⟨fun ho' ↦ hu o' ho', fun h ↦ h ▸ hφ⟩
  · rintro ⟨o, hall, hψ⟩
    have ho : Sat M t (v.updateBVar y o) φ := (hcoinc o o).mp ((hall o).mpr rfl)
    exact ⟨o, ho, hψ, fun o' ho' ↦ (hall o').mp ((hcoinc o o').mpr ho')⟩

/-- First fresh tense variable index outside `insert x β.allTVars`. -/
noncomputable def Form.freshTVar1 (x : ℕ) (β : Form Pred Cons Nom) : ℕ :=
  Classical.choose (β.finite_allTVars.insert x).exists_notMem

lemma Form.freshTVar1_notMem (x : ℕ) (β : Form Pred Cons Nom) :
    Form.freshTVar1 x β ∉ insert x β.allTVars :=
  Classical.choose_spec (β.finite_allTVars.insert x).exists_notMem

/-- Second fresh tense variable index outside `insert (Form.freshTVar1 x β) (insert x β.allTVars)`.
-/
noncomputable def Form.freshTVar2 (x : ℕ) (β : Form Pred Cons Nom) : ℕ :=
  Classical.choose ((β.finite_allTVars.insert x).insert (Form.freshTVar1 x β)).exists_notMem

lemma Form.freshTVar2_notMem (x : ℕ) (β : Form Pred Cons Nom) :
    Form.freshTVar2 x β ∉ insert (Form.freshTVar1 x β) (insert x β.allTVars) :=
  Classical.choose_spec ((β.finite_allTVars.insert x).insert (Form.freshTVar1 x β)).exists_notMem

/-- Definable existential quantifier over time instances in $\FOHTL$:
$\mathsf{E}_x\,\beta \coloneqq
\downarrow_w (@_w \beta[x/w] \lor \neg\downarrow_z \iota x (@_w \beta \lor z))$
for fresh $w, z \notin \{x\} \cup \mathrm{TVAR}(\beta)$. -/
noncomputable def Form.exWorld (x : ℕ) (β : Form Pred Cons Nom) : Form Pred Cons Nom :=
  let w := Form.freshTVar1 x β
  let z := Form.freshTVar2 x β
  .down w (.or (.atAtom (.tvar w) (β.substTVar x (.tvar w)))
    (.neg (.down z (.tenseIota x (.or (.atAtom (.tvar w) β) (.tenseAtom (.tvar z)))))))

/-- Definable universal quantifier over time instances
$\mathsf{A}_x\,\beta \coloneqq \neg\mathsf{E}_x(\neg\beta)$. -/
noncomputable def Form.univWorld (x : ℕ) (β : Form Pred Cons Nom) : Form Pred Cons Nom :=
  .neg (Form.exWorld x (.neg β))

lemma Form.exWorld_def (x : ℕ) (β : Form Pred Cons Nom) :
    Form.exWorld x β =
      .down (Form.freshTVar1 x β)
        (.or (.atAtom (.tvar (Form.freshTVar1 x β))
            (β.substTVar x (.tvar (Form.freshTVar1 x β))))
          (.neg (.down (Form.freshTVar2 x β)
            (.tenseIota x (.or (.atAtom (.tvar (Form.freshTVar1 x β)) β)
              (.tenseAtom (.tvar (Form.freshTVar2 x β)))))))) := by rfl

lemma Form.univWorld_def (x : ℕ) (β : Form Pred Cons Nom) :
    Form.univWorld x β = .neg (Form.exWorld x (.neg β)) := by rfl

private lemma freeTVars_substTVar_tvar_subset (x w : ℕ) (β : Form Pred Cons Nom) :
    (β.substTVar x (.tvar w)).freeTVars ⊆ insert w (β.freeTVars \ {x}) := by
  induction β with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a =>
    cases a with
    | nom _ => simp
    | tvar y =>
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
  | tenseIota y φ ih | down y φ ih =>
    by_cases hy : y = x
    · subst hy
      intro a ha
      simp only [Form.substTVar_tenseIota, Form.substTVar_down, ↓reduceIte,
        Form.freeTVars_tenseIota, Form.freeTVars_down] at ha ⊢
      exact Set.mem_insert_of_mem _ ⟨ha, ha.2⟩
    · simp only [Form.substTVar_tenseIota, Form.substTVar_down, hy, ↓reduceIte,
        Form.freeTVars_tenseIota, Form.freeTVars_down]
      intro a ha
      rcases ih ha.1 with rfl | hb
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨hb.1, ha.2⟩, hb.2⟩
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih =>
    simpa only [Form.substTVar_neg, Form.substTVar_future, Form.substTVar_past,
      Form.substTVar_ex, Form.substTVar_lambdaAtom, Form.freeTVars_neg, Form.freeTVars_future,
      Form.freeTVars_past, Form.freeTVars_ex, Form.freeTVars_lambdaAtom] using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ =>
    intro a ha
    simp only [Form.substTVar_and, Form.substTVar_lambdaIota, Form.freeTVars_and,
      Form.freeTVars_lambdaIota, Set.mem_union] at ha
    simp only [Form.freeTVars_and, Form.freeTVars_lambdaIota]
    rcases ha with h1 | h2
    · rcases ih₁ h1 with rfl | hb
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨.inl hb.1, hb.2⟩
    · rcases ih₂ h2 with rfl | hb
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨.inr hb.1, hb.2⟩
  | atAtom a _ ih =>
    intro a' ha'
    simp only [Form.substTVar_atAtom, Form.freeTVars_atAtom, Set.mem_union] at ha'
    simp only [Form.freeTVars_atAtom]
    rcases ha' with h1 | h2
    · cases a with
      | nom _ => simp at h1
      | tvar y =>
        by_cases hy : y = x
        · subst hy
          simp only [TenseAtom.substTVar_tvar_self, TenseAtom.tvarSet_tvar,
            Set.mem_singleton_iff] at h1
          exact h1 ▸ Set.mem_insert _ _
        · simp only [TenseAtom.substTVar_tvar_of_ne hy, TenseAtom.tvarSet_tvar,
            Set.mem_singleton_iff] at h1
          subst h1
          exact Set.mem_insert_of_mem _ ⟨.inl (by simp), hy⟩
    · rcases ih h2 with rfl | hb
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨.inr hb.1, hb.2⟩
  | atIota y θ φ ih₁ ih₂ =>
    by_cases hy : y = x
    · subst hy
      intro a ha
      simp only [Form.substTVar_atIota, ↓reduceIte, Form.freeTVars_atIota,
        Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at ha
      simp only [Form.freeTVars_atIota]
      rcases ha with ⟨h1, hax⟩ | h2
      · exact Set.mem_insert_of_mem _ ⟨.inl ⟨h1, hax⟩, hax⟩
      · rcases ih₂ h2 with rfl | hb
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨.inr hb.1, hb.2⟩
    · intro a ha
      simp only [Form.substTVar_atIota, hy, ↓reduceIte, Form.freeTVars_atIota,
        Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at ha
      simp only [Form.freeTVars_atIota]
      rcases ha with ⟨h1, hay⟩ | h2
      · rcases ih₁ h1 with rfl | hb
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨.inl ⟨hb.1, hay⟩, hb.2⟩
      · rcases ih₂ h2 with rfl | hb
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨.inr hb.1, hb.2⟩

section WorldQuantifierLemmas

variable (x : ℕ) (β : Form Pred Cons Nom)

@[simp] lemma freeBVars_exWorld : (Form.exWorld x β).freeBVars = β.freeBVars := by
  simp [Form.exWorld, Form.freeBVars_substTVar]

@[simp] lemma freeBVars_univWorld : (Form.univWorld x β).freeBVars = β.freeBVars := by
  simp [Form.univWorld]

lemma freeTVars_exWorld_subset : (Form.exWorld x β).freeTVars ⊆ β.freeTVars \ {x} := by
  dsimp only [Form.exWorld]
  set w := Form.freshTVar1 x β
  set z := Form.freshTVar2 x β
  have hsub := freeTVars_substTVar_tvar_subset x w β
  intro y hy
  simp only [Form.freeTVars_down, Form.freeTVars_or, Form.freeTVars_atAtom,
    Form.freeTVars_neg, Form.freeTVars_tenseIota, Form.freeTVars_tenseAtom,
    TenseAtom.tvarSet_tvar, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff] at hy
  rcases hy with ⟨hleft | hright, hyw⟩
  · rcases hleft with rfl | hsub_mem
    · exact absurd rfl hyw
    · rcases hsub hsub_mem with rfl | hb
      · exact absurd rfl hyw
      · exact hb
  · rcases hright with ⟨⟨hbody, hyx⟩, hyz⟩
    rcases hbody with (rfl | hβ) | rfl
    · exact absurd rfl hyw
    · exact ⟨hβ, hyx⟩
    · exact absurd rfl hyz

lemma freeTVars_univWorld_subset : (Form.univWorld x β).freeTVars ⊆ β.freeTVars \ {x} := by
  rw [Form.univWorld_def, Form.freeTVars_neg]
  simpa only [Form.freeTVars_neg] using freeTVars_exWorld_subset x (.neg β)

lemma NoFreeBinders.exWorld {x : ℕ} {β : Form Pred Cons Nom}
    (hb : β.freeBVars = ∅) (ht : β.freeTVars ⊆ {x}) :
    (Form.exWorld x β).NoFreeBinders := by
  rw [Form.noFreeBinders_iff]
  refine ⟨by rw [freeBVars_exWorld, hb], ?_⟩
  have hsub := freeTVars_exWorld_subset x β
  rw [Set.sdiff_eq_empty.mpr ht] at hsub
  exact Set.eq_empty_of_subset hsub rfl

lemma NoFreeBinders.univWorld {x : ℕ} {β : Form Pred Cons Nom}
    (hb : β.freeBVars = ∅) (ht : β.freeTVars ⊆ {x}) :
    (Form.univWorld x β).NoFreeBinders := by
  rw [Form.univWorld_def, Form.noFreeBinders_iff, Form.freeBVars_neg, Form.freeTVars_neg]
  exact (Form.noFreeBinders_iff _).mp
    (NoFreeBinders.exWorld (by simpa only [Form.freeBVars_neg] using hb)
      (by simpa only [Form.freeTVars_neg] using ht))

@[simp] lemma preds_exWorld : (Form.exWorld x β).preds = β.preds := by
  simp [Form.exWorld]

@[simp] lemma preds_univWorld : (Form.univWorld x β).preds = β.preds := by
  simp [Form.univWorld]

@[simp] lemma consSet_exWorld : (Form.exWorld x β).consSet = β.consSet := by
  simp [Form.exWorld]

@[simp] lemma consSet_univWorld : (Form.univWorld x β).consSet = β.consSet := by
  simp [Form.univWorld]

@[simp] lemma fvars_exWorld : (Form.exWorld x β).fvars = β.fvars := by
  simp [Form.exWorld]

@[simp] lemma fvars_univWorld : (Form.univWorld x β).fvars = β.fvars := by
  simp [Form.univWorld]

@[simp] lemma noms_exWorld : (Form.exWorld x β).noms = β.noms := by
  dsimp only [Form.exWorld]
  simp only [Form.noms_down, Form.noms_or, Form.noms_atAtom, Form.noms_neg,
    Form.noms_tenseIota, Form.noms_tenseAtom, TenseAtom.nomSet_tvar,
    Set.empty_union, Set.union_empty]
  have hsub := Form.noms_substTVar_subset x (.tvar (Form.freshTVar1 x β)) β
  simp only [TenseAtom.nomSet_tvar, Set.union_empty] at hsub
  exact Set.Subset.antisymm (Set.union_subset hsub Set.Subset.rfl) Set.subset_union_right

@[simp] lemma noms_univWorld : (Form.univWorld x β).noms = β.noms := by
  simp [Form.univWorld]

theorem sat_exWorld {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} (x : ℕ) (β : Form Pred Cons Nom) :
    Sat M t v (Form.exWorld x β) ↔ ∃ s : M.frame.Time, Sat M t (v.updateTVar x s) β := by
  dsimp only [Form.exWorld]
  set w := Form.freshTVar1 x β
  set z := Form.freshTVar2 x β
  have hw_spec : w ∉ insert x β.allTVars := Form.freshTVar1_notMem x β
  have hz_spec : z ∉ insert w (insert x β.allTVars) := Form.freshTVar2_notMem x β
  have hwx : w ≠ x := fun h ↦ hw_spec (h ▸ Set.mem_insert _ _)
  have hwβ : w ∉ β.allTVars := fun h ↦ hw_spec (Set.mem_insert_of_mem _ h)
  have hzw : z ≠ w := fun h ↦ hz_spec (h ▸ Set.mem_insert _ _)
  have hzx : z ≠ x := fun h ↦ hz_spec (Set.mem_insert_of_mem _ (h ▸ Set.mem_insert _ _))
  have hzβ : z ∉ β.allTVars :=
    fun h ↦ hz_spec (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
  have hw_free : w ∉ β.freeTVars := fun h ↦ hwβ (Form.freeTVars_subset_allTVars β h)
  have hz_free : z ∉ β.freeTVars := fun h ↦ hzβ (Form.freeTVars_subset_allTVars β h)
  simp only [sat_down, sat_or, sat_atAtom, evalTenseAtom_tvar, Assignment.updateTVar_tvarVal_self,
    sat_neg, sat_tenseIota, sat_tenseAtom, Assignment.updateTVar_tvarVal_of_ne _ hzw.symm,
    Assignment.updateTVar_tvarVal_of_ne _ hzx, Assignment.updateTVar_tvarVal_of_ne _ hwx]
  have hleft : Sat M t (v.updateTVar w t) (β.substTVar x (.tvar w)) ↔
      Sat M t (v.updateTVar x t) β := by
    have hdisj : ∀ y ∈ (TenseAtom.tvar w : TenseAtom Nom).tvarSet, y ∉ β.allTVars := by
      intro y hy hm
      rw [TenseAtom.tvarSet_tvar, Set.mem_singleton_iff] at hy
      exact hwβ (hy ▸ hm)
    rw [sat_substTVar hdisj]
    simp only [evalTenseAtom_tvar, Assignment.updateTVar_tvarVal_self]
    rw [Assignment.updateTVar_comm _ hwx]
    exact sat_updateTVar_of_notMem hw_free
  have hbody (s : M.frame.Time) :
      Sat M t (((v.updateTVar w t).updateTVar z t).updateTVar x s) β ↔
        Sat M t (v.updateTVar x s) β := by
    rw [Assignment.updateTVar_comm _ hzx, sat_updateTVar_of_notMem hz_free,
      Assignment.updateTVar_comm _ hwx, sat_updateTVar_of_notMem hw_free]
  rw [hleft]
  constructor
  · rintro (h | hnot)
    · exact ⟨t, h⟩
    · simp only [hbody, or_true, true_and, not_forall] at hnot
      rcases hnot with ⟨s, himp⟩
      push Not at himp
      rcases himp with ⟨hs | rfl, hst⟩
      · exact ⟨s, hs⟩
      · exact absurd rfl hst
  · rintro ⟨s, hsat⟩
    by_cases hst : s = t
    · exact .inl (hst ▸ hsat)
    · right
      simp only [hbody, or_true, true_and, not_forall]
      exact ⟨s, .inl hsat, hst⟩

theorem sat_univWorld {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} (x : ℕ) (β : Form Pred Cons Nom) :
    Sat M t v (Form.univWorld x β) ↔ ∀ s : M.frame.Time, Sat M t (v.updateTVar x s) β := by
  simp [Form.univWorld, sat_exWorld]

end WorldQuantifierLemmas

/-- Validity of the Barcan formula (Figure 3(c), `main.tex:465-492`):
$\mathsf{F}(\exists x\,\varphi) \to \exists x\,\mathsf{F}\varphi$. -/
theorem valid_barcan (x : ℕ) (φ : Form Pred Cons Nom) :
    Valid.{u, v, w, u₁, u₂} ((Form.future (.ex x φ)).imp (.ex x (.future φ))) := by
  rw [valid_iff]
  intro M v t
  simp only [sat_imp, sat_future, sat_ex]
  rintro ⟨s, hts, o, hs⟩
  exact ⟨o, s, hts, hs⟩

end WorldQuantifiers

end Papers.arxiv_2412_01484
