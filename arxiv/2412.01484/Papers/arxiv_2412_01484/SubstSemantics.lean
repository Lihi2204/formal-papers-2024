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

public import Papers.arxiv_2412_01484.Coincidence
public import Papers.arxiv_2412_01484.PartialReplacement

/-!
# Semantic Substitution Lemmas and Partial Replacements

This module proves the semantic Substitution Lemma for bound
object variables and tense variables, semantic invariance under partial replacement `IsObjRepl`
and uniform object replacement `replaceObjAtom`, and nominal-to-tvar/nominal replacement
equivalences needed for tableau soundness, completeness, and interpolation.

## Main declarations

- `Papers.arxiv_2412_01484.sat_substBVar`,
  `Papers.arxiv_2412_01484.sat_substBVar_of_isFreeOrCons`: Substitution Lemma for `BVAR`.
- `Papers.arxiv_2412_01484.sat_substTVar`,
  `Papers.arxiv_2412_01484.sat_substTVar_nom`: Substitution Lemma for `TVAR`.
- `Papers.arxiv_2412_01484.sat_isObjRepl`: semantic invariance under `(RR)`.
- `Papers.arxiv_2412_01484.sat_replaceObjAtom_bvar`,
  `Papers.arxiv_2412_01484.sat_substNom_tvar`: binding free atoms/nominals by `BVAR`/`TVAR`.

## Source correspondence

- `main.tex`: substitution lemma.

## Formalization Notes

- Lemma 2 (`main.tex:527-530`) omits `CONS` (`b ∈ FVAR ∪ CONS`), though later proofs instantiate
  it for constants as well; `sat_substBVar_of_isFreeOrCons` covers all `FVAR ∪ CONS`.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section SubstSemantics

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-! ### Substitution Lemmas and Partial Replacements -/

private lemma evalObjAtom_substBVar (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (x : ℕ) (η a : ObjAtom Cons) :
    evalObjAtom M v (a.substBVar x η) =
      evalObjAtom M (v.updateBVar x (evalObjAtom M v η)) a := by
  cases a with
  | fvar _ | cons _ => simp
  | bvar y => by_cases hy : y = x <;> simp [hy]

private lemma evalTenseAtom_substTVar (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (x : ℕ) (ξ a : TenseAtom Nom) :
    evalTenseAtom M v (a.substTVar x ξ) =
      evalTenseAtom M (v.updateTVar x (evalTenseAtom M v ξ)) a := by
  cases a with
  | nom _ => simp
  | tvar y => by_cases hy : y = x <;> simp [hy]

/-- Substitution Lemma for bound object variables (Lemma 2, `main.tex:527-530`, part 1):
under capture-avoidance (`∀ z ∈ η.bvarSet, z ∉ φ.allBVars`), substituting `η` for `x` equals
updating `x` to `evalObjAtom M v η`. -/
theorem sat_substBVar {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} {x : ℕ} {η : ObjAtom Cons} {φ : Form Pred Cons Nom}
    (hfresh : ∀ z ∈ η.bvarSet, z ∉ φ.allBVars) :
    Sat M t v (φ.substBVar x η) ↔ Sat M t (v.updateBVar x (evalObjAtom M v η)) φ := by
  induction φ generalizing t v with
  | bot => simp
  | pred P args =>
    simp only [Form.substBVar_pred, sat_pred]
    have hargs : (fun i ↦ evalObjAtom M v ((args i).substBVar x η)) =
        (fun i ↦ evalObjAtom M (v.updateBVar x (evalObjAtom M v η)) (args i)) := by
      funext i; exact evalObjAtom_substBVar M v x η (args i)
    rw [hargs]
  | eq η₁ η₂ =>
    simp only [Form.substBVar_eq, sat_eq, evalObjAtom_substBVar]
  | tenseAtom ξ => simp
  | tenseIota z φ ih =>
    simp only [Form.allBVars_tenseIota] at hfresh
    simp only [Form.substBVar_tenseIota, sat_tenseIota]
    have hsub (s : M.frame.Time) :
        Sat M s (v.updateTVar z s) (φ.substBVar x η) ↔
          Sat M s ((v.updateBVar x (evalObjAtom M v η)).updateTVar z s) φ := by
      rw [Assignment.updateBVar_updateTVar, ← evalObjAtom_updateTVar M v z s η]
      exact ih (v := v.updateTVar z s) hfresh
    exact and_congr (hsub t) (forall_congr' fun s ↦ imp_congr (hsub s) Iff.rfl)
  | neg φ ih =>
    simp only [Form.allBVars_neg] at hfresh
    simp only [Form.substBVar_neg, sat_neg]
    exact not_congr (ih hfresh)
  | and φ ψ ih₁ ih₂ =>
    simp only [Form.allBVars_and] at hfresh
    simp only [Form.substBVar_and, sat_and]
    exact and_congr
      (ih₁ (fun z hz hm ↦ hfresh z hz (.inl hm)))
      (ih₂ (fun z hz hm ↦ hfresh z hz (.inr hm)))
  | future φ ih =>
    simp only [Form.allBVars_future] at hfresh
    simp only [Form.substBVar_future, sat_future]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | past φ ih =>
    simp only [Form.allBVars_past] at hfresh
    simp only [Form.substBVar_past, sat_past]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | ex y φ ih =>
    simp only [Form.allBVars_ex] at hfresh
    by_cases hy : y = x
    · subst hy
      simp only [Form.substBVar_ex, ↓reduceIte, sat_ex]
      refine exists_congr fun o ↦ ?_
      rw [Assignment.updateBVar_updateBVar_self]
    · simp only [Form.substBVar_ex, hy, ↓reduceIte, sat_ex]
      refine exists_congr fun o ↦ ?_
      have hne : ∀ z ∈ η.bvarSet, z ≠ y :=
        fun z hz hzy ↦ hfresh z hz (by subst hzy; exact Set.mem_insert _ _)
      have hev : evalObjAtom M (v.updateBVar y o) η = evalObjAtom M v η :=
        evalObjAtom_coincidence M (fun z hz ↦ by simp [hne z hz]) (fun _ _ ↦ by simp)
      rw [ih (fun z hz hm ↦ hfresh z hz (Set.mem_insert_of_mem y hm)), hev,
        Assignment.updateBVar_comm v hy]
  | lambdaAtom y ψ η' ih =>
    simp only [Form.allBVars_lambdaAtom] at hfresh
    simp only [Form.substBVar_lambdaAtom, sat_lambdaAtom, evalObjAtom_substBVar]
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte]
      rw [Assignment.updateBVar_updateBVar_self]
    · simp only [hy, ↓reduceIte]
      have hne : ∀ z ∈ η.bvarSet, z ≠ y :=
        fun z hz hzy ↦ hfresh z hz (by subst hzy; exact Set.mem_insert _ _)
      have hev : evalObjAtom M
          (v.updateBVar y (evalObjAtom M (v.updateBVar x (evalObjAtom M v η)) η'))
          η = evalObjAtom M v η :=
        evalObjAtom_coincidence M (fun z hz ↦ by simp [hne z hz]) (fun _ _ ↦ by simp)
      rw [ih (fun z hz hm ↦ hfresh z hz (Set.mem_insert_of_mem y (.inl hm))), hev,
        Assignment.updateBVar_comm v hy]
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.allBVars_lambdaIota] at hfresh
    simp only [Form.substBVar_lambdaIota, sat_lambdaIota]
    have hneY : ∀ w ∈ η.bvarSet, w ≠ y :=
      fun w hw hwy ↦ hfresh w hw (by subst hwy; exact Set.mem_insert _ _)
    have hneZ : ∀ w ∈ η.bvarSet, w ≠ z :=
      fun w hw hwz ↦ hfresh w hw (by subst hwz; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hφ (o : M.frame.Obj) :
        Sat M t (v.updateBVar z o) (if z = x then φ else φ.substBVar x η) ↔
          Sat M t ((v.updateBVar x (evalObjAtom M v η)).updateBVar z o) φ := by
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte]; rw [Assignment.updateBVar_updateBVar_self]
      · simp only [hzx, ↓reduceIte]
        have hev : evalObjAtom M (v.updateBVar z o) η = evalObjAtom M v η :=
          evalObjAtom_coincidence M (fun w hw ↦ by simp [hneZ w hw]) (fun _ _ ↦ by simp)
        rw [ih₂ (fun w hw hm ↦ hfresh w hw
          (Set.mem_insert_of_mem y (Set.mem_insert_of_mem z (.inr hm)))),
          hev, Assignment.updateBVar_comm v hzx]
    have hψ (o : M.frame.Obj) :
        Sat M t (v.updateBVar y o) (if y = x then ψ else ψ.substBVar x η) ↔
          Sat M t ((v.updateBVar x (evalObjAtom M v η)).updateBVar y o) ψ := by
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; rw [Assignment.updateBVar_updateBVar_self]
      · simp only [hyx, ↓reduceIte]
        have hev : evalObjAtom M (v.updateBVar y o) η = evalObjAtom M v η :=
          evalObjAtom_coincidence M (fun w hw ↦ by simp [hneY w hw]) (fun _ _ ↦ by simp)
        rw [ih₁ (fun w hw hm ↦ hfresh w hw
          (Set.mem_insert_of_mem y (Set.mem_insert_of_mem z (.inl hm)))),
          hev, Assignment.updateBVar_comm v hyx]
    exact exists_congr fun o ↦ and_congr (hφ o)
      (and_congr (hψ o) (forall_congr' fun o' ↦ imp_congr (hφ o') Iff.rfl))
  | atAtom ξ φ ih =>
    simp only [Form.allBVars_atAtom] at hfresh
    simp only [Form.substBVar_atAtom, sat_atAtom, evalTenseAtom_updateBVar]
    exact ih hfresh
  | atIota z θ φ ih₁ ih₂ =>
    simp only [Form.allBVars_atIota] at hfresh
    simp only [Form.substBVar_atIota, sat_atIota]
    have hθ (s : M.frame.Time) :
        Sat M s v (.tenseIota z (θ.substBVar x η)) ↔
          Sat M s (v.updateBVar x (evalObjAtom M v η)) (.tenseIota z θ) := by
      simp only [sat_tenseIota]
      have h1 (r : M.frame.Time) :
          Sat M r (v.updateTVar z r) (θ.substBVar x η) ↔
            Sat M r ((v.updateBVar x (evalObjAtom M v η)).updateTVar z r) θ := by
        rw [Assignment.updateBVar_updateTVar, ← evalObjAtom_updateTVar M v z r η]
        exact ih₁ (v := v.updateTVar z r) (fun w hw hm ↦ hfresh w hw (.inl hm))
      exact and_congr (h1 s) (forall_congr' fun r ↦ imp_congr (h1 r) Iff.rfl)
    exact exists_congr fun s ↦ and_congr (hθ s)
      (ih₂ (fun w hw hm ↦ hfresh w hw (.inr hm)))
  | down z φ ih =>
    simp only [Form.allBVars_down] at hfresh
    simp only [Form.substBVar_down, sat_down]
    rw [Assignment.updateBVar_updateTVar, ← evalObjAtom_updateTVar M v z t η]
    exact ih hfresh

lemma sat_substBVar_of_isFreeOrCons {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {x : ℕ} {η : ObjAtom Cons}
    (hη : η.isFreeOrCons = true) (φ : Form Pred Cons Nom) :
    Sat M t v (φ.substBVar x η) ↔ Sat M t (v.updateBVar x (evalObjAtom M v η)) φ :=
  sat_substBVar fun z hz _ ↦ by cases η <;> simp at hη hz

/-- Substitution Lemma for tense variables (Lemma 2, `main.tex:527-530`, part 2):
under capture-avoidance (`∀ y ∈ ξ.tvarSet, y ∉ φ.allTVars`), substituting `ξ` for `x` equals
updating `x` to `evalTenseAtom M v ξ`. -/
theorem sat_substTVar {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} {x : ℕ} {ξ : TenseAtom Nom} {φ : Form Pred Cons Nom}
    (hfresh : ∀ y ∈ ξ.tvarSet, y ∉ φ.allTVars) :
    Sat M t v (φ.substTVar x ξ) ↔ Sat M t (v.updateTVar x (evalTenseAtom M v ξ)) φ := by
  induction φ generalizing t v with
  | bot => simp
  | pred _ _ | eq _ _ => simp
  | tenseAtom a => simp [evalTenseAtom_substTVar]
  | tenseIota y φ ih =>
    simp only [Form.allTVars_tenseIota] at hfresh
    by_cases hy : y = x
    · subst hy
      simp only [Form.substTVar_tenseIota, ↓reduceIte, sat_tenseIota]
      have h1 (s : M.frame.Time) :
          Sat M s (v.updateTVar y s) φ ↔
            Sat M s ((v.updateTVar y (evalTenseAtom M v ξ)).updateTVar y s) φ := by
        rw [Assignment.updateTVar_updateTVar_self]
      exact and_congr (h1 t) (forall_congr' fun s ↦ imp_congr (h1 s) Iff.rfl)
    · simp only [Form.substTVar_tenseIota, hy, ↓reduceIte, sat_tenseIota]
      have hne : ∀ w ∈ ξ.tvarSet, w ≠ y :=
        fun w hw hwy ↦ hfresh w hw (by subst hwy; exact Set.mem_insert _ _)
      have h1 (s : M.frame.Time) :
          Sat M s (v.updateTVar y s) (φ.substTVar x ξ) ↔
            Sat M s ((v.updateTVar x (evalTenseAtom M v ξ)).updateTVar y s) φ := by
        have hev : evalTenseAtom M (v.updateTVar y s) ξ = evalTenseAtom M v ξ :=
          evalTenseAtom_coincidence M fun w hw ↦ by simp [hne w hw]
        rw [ih (fun w hw hm ↦ hfresh w hw (Set.mem_insert_of_mem y hm)), hev,
          Assignment.updateTVar_comm v hy]
      exact and_congr (h1 t) (forall_congr' fun s ↦ imp_congr (h1 s) Iff.rfl)
  | neg φ ih =>
    simp only [Form.allTVars_neg] at hfresh
    simp only [Form.substTVar_neg, sat_neg]
    exact not_congr (ih hfresh)
  | and φ ψ ih₁ ih₂ =>
    simp only [Form.allTVars_and] at hfresh
    simp only [Form.substTVar_and, sat_and]
    exact and_congr
      (ih₁ (fun y hy hm ↦ hfresh y hy (.inl hm)))
      (ih₂ (fun y hy hm ↦ hfresh y hy (.inr hm)))
  | future φ ih =>
    simp only [Form.allTVars_future] at hfresh
    simp only [Form.substTVar_future, sat_future]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | past φ ih =>
    simp only [Form.allTVars_past] at hfresh
    simp only [Form.substTVar_past, sat_past]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | ex y φ ih =>
    simp only [Form.allTVars_ex] at hfresh
    simp only [Form.substTVar_ex, sat_ex]
    refine exists_congr fun o ↦ ?_
    rw [← Assignment.updateBVar_updateTVar, ← evalTenseAtom_updateBVar M v y o ξ]
    exact ih hfresh
  | lambdaAtom y ψ η ih =>
    simp only [Form.allTVars_lambdaAtom] at hfresh
    simp only [Form.substTVar_lambdaAtom, sat_lambdaAtom, evalObjAtom_updateTVar]
    rw [← Assignment.updateBVar_updateTVar,
      ← evalTenseAtom_updateBVar M v y (evalObjAtom M v η) ξ]
    exact ih hfresh
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.allTVars_lambdaIota] at hfresh
    simp only [Form.substTVar_lambdaIota, sat_lambdaIota]
    have hφ (o : M.frame.Obj) :
        Sat M t (v.updateBVar z o) (φ.substTVar x ξ) ↔
          Sat M t ((v.updateTVar x (evalTenseAtom M v ξ)).updateBVar z o) φ := by
      rw [← Assignment.updateBVar_updateTVar, ← evalTenseAtom_updateBVar M v z o ξ]
      exact ih₂ (fun w hw hm ↦ hfresh w hw (.inr hm))
    have hψ (o : M.frame.Obj) :
        Sat M t (v.updateBVar y o) (ψ.substTVar x ξ) ↔
          Sat M t ((v.updateTVar x (evalTenseAtom M v ξ)).updateBVar y o) ψ := by
      rw [← Assignment.updateBVar_updateTVar, ← evalTenseAtom_updateBVar M v y o ξ]
      exact ih₁ (fun w hw hm ↦ hfresh w hw (.inl hm))
    exact exists_congr fun o ↦ and_congr (hφ o)
      (and_congr (hψ o) (forall_congr' fun o' ↦ imp_congr (hφ o') Iff.rfl))
  | atAtom a φ ih =>
    simp only [Form.allTVars_atAtom] at hfresh
    simp only [Form.substTVar_atAtom, sat_atAtom, evalTenseAtom_substTVar]
    exact ih (fun y hy hm ↦ hfresh y hy (.inr hm))
  | atIota y θ φ ih₁ ih₂ =>
    simp only [Form.allTVars_atIota] at hfresh
    simp only [Form.substTVar_atIota, sat_atIota]
    have hθ (s : M.frame.Time) :
        Sat M s v (.tenseIota y (if y = x then θ else θ.substTVar x ξ)) ↔
          Sat M s (v.updateTVar x (evalTenseAtom M v ξ)) (.tenseIota y θ) := by
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte, sat_tenseIota]
        have h1 (r : M.frame.Time) :
            Sat M r (v.updateTVar y r) θ ↔
              Sat M r ((v.updateTVar y (evalTenseAtom M v ξ)).updateTVar y r) θ := by
          rw [Assignment.updateTVar_updateTVar_self]
        exact and_congr (h1 s) (forall_congr' fun r ↦ imp_congr (h1 r) Iff.rfl)
      · simp only [hy, ↓reduceIte, sat_tenseIota]
        have hne : ∀ w ∈ ξ.tvarSet, w ≠ y :=
          fun w hw hwy ↦ hfresh w hw (by subst hwy; exact Set.mem_insert _ _)
        have h1 (r : M.frame.Time) :
            Sat M r (v.updateTVar y r) (θ.substTVar x ξ) ↔
              Sat M r ((v.updateTVar x (evalTenseAtom M v ξ)).updateTVar y r) θ := by
          have hev : evalTenseAtom M (v.updateTVar y r) ξ = evalTenseAtom M v ξ :=
            evalTenseAtom_coincidence M fun w hw ↦ by simp [hne w hw]
          rw [ih₁ (fun w hw hm ↦ hfresh w hw (Set.mem_insert_of_mem y (.inl hm))), hev,
            Assignment.updateTVar_comm v hy]
        exact and_congr (h1 s) (forall_congr' fun r ↦ imp_congr (h1 r) Iff.rfl)
    exact exists_congr fun s ↦ and_congr (hθ s)
      (ih₂ (fun w hw hm ↦ hfresh w hw (Set.mem_insert_of_mem y (.inr hm))))
  | down y φ ih =>
    simp only [Form.allTVars_down] at hfresh
    by_cases hy : y = x
    · subst hy; simp only [Form.substTVar_down, ↓reduceIte, sat_down]
      rw [Assignment.updateTVar_updateTVar_self]
    · simp only [Form.substTVar_down, hy, ↓reduceIte, sat_down]
      have hne : ∀ w ∈ ξ.tvarSet, w ≠ y :=
        fun w hw hwy ↦ hfresh w hw (by subst hwy; exact Set.mem_insert _ _)
      have hev : evalTenseAtom M (v.updateTVar y t) ξ = evalTenseAtom M v ξ :=
        evalTenseAtom_coincidence M fun w hw ↦ by simp [hne w hw]
      rw [ih (fun w hw hm ↦ hfresh w hw (Set.mem_insert_of_mem y hm)), hev,
        Assignment.updateTVar_comm v hy]

lemma sat_substTVar_nom {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} (x : ℕ) (j : Nom) (φ : Form Pred Cons Nom) :
    Sat M t v (φ.substTVar x (.nom j)) ↔ Sat M t (v.updateTVar x (M.interpNom j)) φ := by
  rw [← evalTenseAtom_nom M v j]
  refine sat_substTVar fun _ h _ ↦ ?_
  rw [TenseAtom.tvarSet_nom] at h
  exact h

/-- Semantic invariance under partial object replacement `IsObjRepl` when `src` and `tgt` have
equal denotation. -/
theorem sat_isObjRepl {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true)
    (heq : evalObjAtom M v src = evalObjAtom M v tgt)
    {φ φ' : Form Pred Cons Nom} (hr : Form.IsObjRepl src tgt φ φ') :
    Sat M t v φ ↔ Sat M t v φ' := by
  have hAt : ∀ (w : Assignment M.frame), evalObjAtom M w src = evalObjAtom M w tgt →
      ∀ a a' : ObjAtom Cons, a' = a ∨ (a = src ∧ a' = tgt) →
        evalObjAtom M w a = evalObjAtom M w a' := by
    intro w hweq a a' h; rcases h with rfl | ⟨rfl, rfl⟩
    · rfl
    · exact hweq
  induction hr generalizing t v with
  | bot => simp
  | @pred _ P args args' hargs =>
    simp only [sat_pred]
    have hfun : (fun i ↦ evalObjAtom M v (args i)) = (fun i ↦ evalObjAtom M v (args' i)) :=
      funext fun i ↦ hAt v heq _ _ (hargs i)
    rw [hfun]
  | eq h₁ h₂ => simp only [sat_eq, hAt v heq _ _ h₁, hAt v heq _ _ h₂]
  | tenseAtom _ => simp
  | tenseIota x _ ih =>
    simp only [sat_tenseIota]
    have h1 (s : M.frame.Time) :
        evalObjAtom M (v.updateTVar x s) src = evalObjAtom M (v.updateTVar x s) tgt := by
      simp [heq]
    exact and_congr (ih (h1 t)) (forall_congr' fun s ↦ imp_congr (ih (h1 s)) Iff.rfl)
  | neg _ ih => simp only [sat_neg]; exact not_congr (ih heq)
  | and _ _ ih₁ ih₂ => simp only [sat_and]; exact and_congr (ih₁ heq) (ih₂ heq)
  | future _ ih =>
    simp only [sat_future]; exact exists_congr fun s ↦ and_congr Iff.rfl (ih heq)
  | past _ ih =>
    simp only [sat_past]; exact exists_congr fun s ↦ and_congr Iff.rfl (ih heq)
  | ex x _ ih =>
    simp only [sat_ex]
    refine exists_congr fun o ↦ ih ?_
    rwa [evalObjAtom_updateBVar_of_isFreeOrCons M v x o hsrc,
      evalObjAtom_updateBVar_of_isFreeOrCons M v x o htgt]
  | lambdaAtom x _ hη ih =>
    simp only [sat_lambdaAtom, hAt v heq _ _ hη]
    refine ih ?_
    rw [evalObjAtom_updateBVar_of_isFreeOrCons M v _ _ hsrc,
      evalObjAtom_updateBVar_of_isFreeOrCons M v _ _ htgt]; exact heq
  | lambdaIota x y _ _ ih₁ ih₂ =>
    simp only [sat_lambdaIota]
    have h1 (o : M.frame.Obj) : Sat M t (v.updateBVar y o) _ ↔ Sat M t (v.updateBVar y o) _ :=
      ih₂ (by rwa [evalObjAtom_updateBVar_of_isFreeOrCons M v y o hsrc,
        evalObjAtom_updateBVar_of_isFreeOrCons M v y o htgt])
    have h2 (o : M.frame.Obj) : Sat M t (v.updateBVar x o) _ ↔ Sat M t (v.updateBVar x o) _ :=
      ih₁ (by rwa [evalObjAtom_updateBVar_of_isFreeOrCons M v x o hsrc,
        evalObjAtom_updateBVar_of_isFreeOrCons M v x o htgt])
    exact exists_congr fun o ↦ and_congr (h1 o)
      (and_congr (h2 o) (forall_congr' fun o' ↦ imp_congr (h1 o') Iff.rfl))
  | atAtom _ _ ih => simp only [sat_atAtom]; exact ih heq
  | atIota x _ _ ih₁ ih₂ =>
    simp only [sat_atIota, sat_tenseIota]
    have h1 (s : M.frame.Time) :
        evalObjAtom M (v.updateTVar x s) src = evalObjAtom M (v.updateTVar x s) tgt := by
      simp [heq]
    exact exists_congr fun s ↦ and_congr
      (and_congr (ih₁ (h1 s)) (forall_congr' fun r ↦ imp_congr (ih₁ (h1 r)) Iff.rfl)) (ih₂ heq)
  | down x _ ih =>
    simp only [sat_down]
    exact ih (by simp [heq])

lemma sat_replaceObjAtom_of_eq [DecidableEq Cons]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {src tgt : ObjAtom Cons} (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true)
    (heq : evalObjAtom M v src = evalObjAtom M v tgt) (φ : Form Pred Cons Nom) :
    Sat M t v (φ.replaceObjAtom src tgt) ↔ Sat M t v φ :=
  (sat_isObjRepl hsrc htgt heq (Form.isObjRepl_replaceObjAtom src tgt φ)).symm

/-- Replacing `src` (`FVAR ∪ CONS`) by a fresh bound variable `.bvar x` and assigning `x` to
`evalObjAtom M v src` preserves satisfaction. -/
theorem sat_replaceObjAtom_bvar [DecidableEq Cons]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {src : ObjAtom Cons} (hsrc : src.isFreeOrCons = true) {x : ℕ} (φ : Form Pred Cons Nom)
    (hfresh : x ∉ φ.allBVars) :
    Sat M t (v.updateBVar x (evalObjAtom M v src)) (φ.replaceObjAtom src (.bvar x)) ↔
      Sat M t v φ := by
  have hAt : ∀ (w : Assignment M.frame) (a : ObjAtom Cons), x ∉ a.bvarSet →
      evalObjAtom M (w.updateBVar x (evalObjAtom M w src)) (a.replace src (.bvar x)) =
        evalObjAtom M w a := by
    intro w a ha
    by_cases he : a = src
    · subst he; simp
    · rw [ObjAtom.replace_of_ne he]
      cases a with
      | fvar _ | cons _ => simp
      | bvar y =>
        have hyx : y ≠ x := fun h ↦ ha (by simp [h])
        simp [hyx]
  have hUpT : ∀ (w : Assignment M.frame) (z : ℕ) (s : M.frame.Time),
      evalObjAtom M (w.updateTVar z s) src = evalObjAtom M w src := by
    intro w z s; simp
  induction φ generalizing t v with
  | bot => simp
  | pred P args =>
    simp only [Form.allBVars_pred, Set.mem_iUnion, not_exists] at hfresh
    simp only [Form.replaceObjAtom_pred, sat_pred]
    have hargs : (fun i ↦ evalObjAtom M (v.updateBVar x (evalObjAtom M v src))
        ((args i).replace src (.bvar x))) = (fun i ↦ evalObjAtom M v (args i)) := by
      funext i; exact hAt v (args i) (hfresh i)
    rw [hargs]
  | eq η₁ η₂ =>
    simp only [Form.allBVars_eq, Set.mem_union, not_or] at hfresh
    simp only [Form.replaceObjAtom_eq, sat_eq, hAt v η₁ hfresh.1, hAt v η₂ hfresh.2]
  | tenseAtom _ => simp
  | tenseIota z φ ih =>
    simp only [Form.allBVars_tenseIota] at hfresh
    simp only [Form.replaceObjAtom_tenseIota, sat_tenseIota]
    have hsub (s : M.frame.Time) :
        Sat M s ((v.updateBVar x (evalObjAtom M v src)).updateTVar z s)
          (φ.replaceObjAtom src (.bvar x)) ↔ Sat M s (v.updateTVar z s) φ := by
      rw [Assignment.updateBVar_updateTVar, ← hUpT v z s]
      exact ih (v := v.updateTVar z s) hfresh
    exact and_congr (hsub t) (forall_congr' fun s ↦ imp_congr (hsub s) Iff.rfl)
  | neg φ ih =>
    simp only [Form.allBVars_neg] at hfresh
    simp only [Form.replaceObjAtom_neg, sat_neg]
    exact not_congr (ih hfresh)
  | and φ ψ ih₁ ih₂ =>
    simp only [Form.allBVars_and] at hfresh
    simp only [Form.replaceObjAtom_and, sat_and]
    exact and_congr (ih₁ fun hx ↦ hfresh (.inl hx)) (ih₂ fun hx ↦ hfresh (.inr hx))
  | future φ ih =>
    simp only [Form.allBVars_future] at hfresh
    simp only [Form.replaceObjAtom_future, sat_future]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | past φ ih =>
    simp only [Form.allBVars_past] at hfresh
    simp only [Form.replaceObjAtom_past, sat_past]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | ex y φ ih =>
    simp only [Form.allBVars_ex] at hfresh
    simp only [Form.replaceObjAtom_ex, sat_ex]
    have hyx : y ≠ x := fun h ↦ hfresh (h ▸ Set.mem_insert _ _)
    refine exists_congr fun o ↦ ?_
    rw [Assignment.updateBVar_comm _ hyx.symm,
      ← evalObjAtom_updateBVar_of_isFreeOrCons M v y o hsrc]
    exact ih fun hx ↦ hfresh (Set.mem_insert_of_mem _ hx)
  | lambdaAtom y ψ η ih =>
    simp only [Form.allBVars_lambdaAtom] at hfresh
    simp only [Form.replaceObjAtom_lambdaAtom, sat_lambdaAtom,
      hAt v η (fun hx ↦ hfresh (Set.mem_insert_of_mem _ (.inr hx)))]
    have hyx : y ≠ x := fun h ↦ hfresh (h ▸ Set.mem_insert _ _)
    rw [Assignment.updateBVar_comm _ hyx.symm,
      ← evalObjAtom_updateBVar_of_isFreeOrCons M v y (evalObjAtom M v η) hsrc]
    exact ih fun hx ↦ hfresh (Set.mem_insert_of_mem _ (.inl hx))
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.allBVars_lambdaIota] at hfresh
    simp only [Form.replaceObjAtom_lambdaIota, sat_lambdaIota]
    have hyx : y ≠ x := fun h ↦ hfresh (h ▸ Set.mem_insert _ _)
    have hzx : z ≠ x :=
      fun h ↦ hfresh (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hφ (o : M.frame.Obj) :
        Sat M t ((v.updateBVar x (evalObjAtom M v src)).updateBVar z o)
          (φ.replaceObjAtom src (.bvar x)) ↔ Sat M t (v.updateBVar z o) φ := by
      rw [Assignment.updateBVar_comm _ hzx.symm,
        ← evalObjAtom_updateBVar_of_isFreeOrCons M v z o hsrc]
      exact ih₂ fun hx ↦ hfresh (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (.inr hx)))
    have hψ (o : M.frame.Obj) :
        Sat M t ((v.updateBVar x (evalObjAtom M v src)).updateBVar y o)
          (ψ.replaceObjAtom src (.bvar x)) ↔ Sat M t (v.updateBVar y o) ψ := by
      rw [Assignment.updateBVar_comm _ hyx.symm,
        ← evalObjAtom_updateBVar_of_isFreeOrCons M v y o hsrc]
      exact ih₁ fun hx ↦ hfresh (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (.inl hx)))
    exact exists_congr fun o ↦ and_congr (hφ o)
      (and_congr (hψ o) (forall_congr' fun o' ↦ imp_congr (hφ o') Iff.rfl))
  | atAtom ξ φ ih =>
    simp only [Form.allBVars_atAtom] at hfresh
    simp only [Form.replaceObjAtom_atAtom, sat_atAtom]
    have hξ : evalTenseAtom M (v.updateBVar x (evalObjAtom M v src)) ξ = evalTenseAtom M v ξ := by
      cases ξ <;> simp
    rw [hξ]
    exact ih hfresh
  | atIota z θ φ ih₁ ih₂ =>
    simp only [Form.allBVars_atIota] at hfresh
    simp only [Form.replaceObjAtom_atIota, sat_atIota]
    have hθ (s : M.frame.Time) :
        Sat M s (v.updateBVar x (evalObjAtom M v src))
          (.tenseIota z (θ.replaceObjAtom src (.bvar x))) ↔
          Sat M s v (.tenseIota z θ) := by
      simp only [sat_tenseIota]
      have h1 (r : M.frame.Time) :
          Sat M r ((v.updateBVar x (evalObjAtom M v src)).updateTVar z r)
            (θ.replaceObjAtom src (.bvar x)) ↔ Sat M r (v.updateTVar z r) θ := by
        rw [Assignment.updateBVar_updateTVar, ← hUpT v z r]
        exact ih₁ (v := v.updateTVar z r) fun hx ↦ hfresh (.inl hx)
      exact and_congr (h1 s) (forall_congr' fun r ↦ imp_congr (h1 r) Iff.rfl)
    exact exists_congr fun s ↦ and_congr (hθ s) (ih₂ fun hx ↦ hfresh (.inr hx))
  | down z φ ih =>
    simp only [Form.allBVars_down] at hfresh
    simp only [Form.replaceObjAtom_down, sat_down]
    rw [Assignment.updateBVar_updateTVar, ← hUpT v z t]
    exact ih hfresh

/-- Replacing nominal `j` by a fresh tense variable `.tvar x` and assigning `x` to `M.interpNom j`
preserves satisfaction. -/
theorem sat_substNom_tvar [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    (j : Nom) {x : ℕ} (φ : Form Pred Cons Nom) (hfresh : x ∉ φ.allTVars) :
    Sat M t (v.updateTVar x (M.interpNom j)) (φ.substNom j (.tvar x)) ↔ Sat M t v φ := by
  have hAt : ∀ (w : Assignment M.frame) (a : TenseAtom Nom), x ∉ a.tvarSet →
      evalTenseAtom M (w.updateTVar x (M.interpNom j)) (a.substNom j (.tvar x)) =
        evalTenseAtom M w a := by
    intro w a ha; cases a with
    | tvar y =>
      have hyx : y ≠ x := fun h ↦ ha (by simp [h])
      simp [hyx]
    | nom k => by_cases hk : k = j <;> simp [hk]
  induction φ generalizing t v with
  | bot => simp
  | pred _ _ | eq _ _ =>
    simp only [Form.substNom_pred, Form.substNom_eq]
    refine sat_coincidence (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun y hy ↦ ?_)
    simp at hy
  | tenseAtom a =>
    simp only [Form.allTVars_tenseAtom] at hfresh
    simp only [Form.substNom_tenseAtom, sat_tenseAtom, hAt v a hfresh]
  | tenseIota y φ ih =>
    simp only [Form.allTVars_tenseIota] at hfresh
    simp only [Form.substNom_tenseIota, sat_tenseIota]
    have hyx : y ≠ x := fun h ↦ hfresh (h ▸ Set.mem_insert _ _)
    have h1 (s : M.frame.Time) :
        Sat M s ((v.updateTVar x (M.interpNom j)).updateTVar y s) (φ.substNom j (.tvar x)) ↔
          Sat M s (v.updateTVar y s) φ := by
      rw [Assignment.updateTVar_comm _ hyx.symm]
      exact ih (v := v.updateTVar y s) fun hx ↦ hfresh (Set.mem_insert_of_mem _ hx)
    exact and_congr (h1 t) (forall_congr' fun s ↦ imp_congr (h1 s) Iff.rfl)
  | neg φ ih =>
    simp only [Form.allTVars_neg] at hfresh
    simp only [Form.substNom_neg, sat_neg]
    exact not_congr (ih hfresh)
  | and φ ψ ih₁ ih₂ =>
    simp only [Form.allTVars_and] at hfresh
    simp only [Form.substNom_and, sat_and]
    exact and_congr (ih₁ fun hx ↦ hfresh (.inl hx)) (ih₂ fun hx ↦ hfresh (.inr hx))
  | future φ ih =>
    simp only [Form.allTVars_future] at hfresh
    simp only [Form.substNom_future, sat_future]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | past φ ih =>
    simp only [Form.allTVars_past] at hfresh
    simp only [Form.substNom_past, sat_past]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hfresh)
  | ex y φ ih =>
    simp only [Form.allTVars_ex] at hfresh
    simp only [Form.substNom_ex, sat_ex]
    refine exists_congr fun o ↦ ?_
    rw [← Assignment.updateBVar_updateTVar]
    exact ih hfresh
  | lambdaAtom y ψ η ih =>
    simp only [Form.allTVars_lambdaAtom] at hfresh
    simp only [Form.substNom_lambdaAtom, sat_lambdaAtom]
    have hη : evalObjAtom M (v.updateTVar x (M.interpNom j)) η = evalObjAtom M v η := by
      cases η <;> simp
    rw [hη, ← Assignment.updateBVar_updateTVar]
    exact ih hfresh
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.allTVars_lambdaIota] at hfresh
    simp only [Form.substNom_lambdaIota, sat_lambdaIota]
    have h1 (o : M.frame.Obj) :
        Sat M t ((v.updateTVar x (M.interpNom j)).updateBVar z o) (φ.substNom j (.tvar x)) ↔
          Sat M t (v.updateBVar z o) φ := by
      rw [← Assignment.updateBVar_updateTVar]
      exact ih₂ fun hx ↦ hfresh (.inr hx)
    have h2 (o : M.frame.Obj) :
        Sat M t ((v.updateTVar x (M.interpNom j)).updateBVar y o) (ψ.substNom j (.tvar x)) ↔
          Sat M t (v.updateBVar y o) ψ := by
      rw [← Assignment.updateBVar_updateTVar]
      exact ih₁ fun hx ↦ hfresh (.inl hx)
    exact exists_congr fun o ↦ and_congr (h1 o)
      (and_congr (h2 o) (forall_congr' fun o' ↦ imp_congr (h1 o') Iff.rfl))
  | atAtom a φ ih =>
    simp only [Form.allTVars_atAtom] at hfresh
    simp only [Form.substNom_atAtom, sat_atAtom, hAt v a fun hx ↦ hfresh (.inl hx)]
    exact ih fun hx ↦ hfresh (.inr hx)
  | atIota y θ φ ih₁ ih₂ =>
    simp only [Form.allTVars_atIota] at hfresh
    simp only [Form.substNom_atIota, sat_atIota]
    have hyx : y ≠ x := fun h ↦ hfresh (h ▸ Set.mem_insert _ _)
    have hθ (s : M.frame.Time) :
        Sat M s (v.updateTVar x (M.interpNom j)) (.tenseIota y (θ.substNom j (.tvar x))) ↔
          Sat M s v (.tenseIota y θ) := by
      simp only [sat_tenseIota]
      have h1 (r : M.frame.Time) :
          Sat M r ((v.updateTVar x (M.interpNom j)).updateTVar y r) (θ.substNom j (.tvar x)) ↔
            Sat M r (v.updateTVar y r) θ := by
        rw [Assignment.updateTVar_comm _ hyx.symm]
        exact ih₁ (v := v.updateTVar y r) fun hx ↦ hfresh (Set.mem_insert_of_mem _ (.inl hx))
      exact and_congr (h1 s) (forall_congr' fun r ↦ imp_congr (h1 r) Iff.rfl)
    exact exists_congr fun s ↦ and_congr (hθ s)
      (ih₂ fun hx ↦ hfresh (Set.mem_insert_of_mem _ (.inr hx)))
  | down y φ ih =>
    simp only [Form.allTVars_down] at hfresh
    simp only [Form.substNom_down, sat_down]
    have hyx : y ≠ x := fun h ↦ hfresh (h ▸ Set.mem_insert _ _)
    rw [Assignment.updateTVar_comm _ hyx.symm]
    exact ih fun hx ↦ hfresh (Set.mem_insert_of_mem _ hx)

/-- Replacing nominal `j` by a closed tense atom `ξ` (`ξ.tvarSet = ∅`) with equal denotation
preserves satisfaction. -/
theorem sat_substNom_of_eq [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time} {v : Assignment M.frame}
    {j : Nom} {ξ : TenseAtom Nom} (hξ : ξ.tvarSet = ∅)
    (heq : M.interpNom j = evalTenseAtom M v ξ) (φ : Form Pred Cons Nom) :
    Sat M t v (φ.substNom j ξ) ↔ Sat M t v φ := by
  have hAt : ∀ (w : Assignment M.frame), M.interpNom j = evalTenseAtom M w ξ →
      ∀ a : TenseAtom Nom, evalTenseAtom M w (a.substNom j ξ) = evalTenseAtom M w a := by
    intro w hweq a; cases a with
    | tvar _ => simp
    | nom k => by_cases hk : k = j <;> simp [hk, hweq]
  have hUpB : ∀ (w : Assignment M.frame) (x : ℕ) (o : M.frame.Obj),
      evalTenseAtom M (w.updateBVar x o) ξ = evalTenseAtom M w ξ := by
    intro w x o; cases ξ <;> simp
  induction φ generalizing t v with
  | bot => simp
  | pred _ _ | eq _ _ => simp
  | tenseAtom a => simp [hAt v heq a]
  | tenseIota y φ ih =>
    simp only [Form.substNom_tenseIota, sat_tenseIota]
    have h1 (s : M.frame.Time) :
        Sat M s (v.updateTVar y s) (φ.substNom j ξ) ↔ Sat M s (v.updateTVar y s) φ :=
      ih (heq.trans (evalTenseAtom_updateTVar_of_empty M v y s hξ).symm)
    exact and_congr (h1 t) (forall_congr' fun s ↦ imp_congr (h1 s) Iff.rfl)
  | neg φ ih => simp only [Form.substNom_neg, sat_neg]; exact not_congr (ih heq)
  | and φ ψ ih₁ ih₂ => simp only [Form.substNom_and, sat_and]; exact and_congr (ih₁ heq) (ih₂ heq)
  | future φ ih =>
    simp only [Form.substNom_future, sat_future]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih heq)
  | past φ ih =>
    simp only [Form.substNom_past, sat_past]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih heq)
  | ex y φ ih =>
    simp only [Form.substNom_ex, sat_ex]
    exact exists_congr fun o ↦ ih (heq.trans (hUpB v y o).symm)
  | lambdaAtom y ψ η ih =>
    simp only [Form.substNom_lambdaAtom, sat_lambdaAtom]
    exact ih (heq.trans (hUpB v y _).symm)
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.substNom_lambdaIota, sat_lambdaIota]
    exact exists_congr fun o ↦ and_congr (ih₂ (heq.trans (hUpB v z o).symm))
      (and_congr (ih₁ (heq.trans (hUpB v y o).symm))
        (forall_congr' fun o' ↦ imp_congr (ih₂ (heq.trans (hUpB v z o').symm)) Iff.rfl))
  | atAtom a φ ih =>
    simp only [Form.substNom_atAtom, sat_atAtom, hAt v heq a]
    exact ih heq
  | atIota y θ φ ih₁ ih₂ =>
    simp only [Form.substNom_atIota, sat_atIota, sat_tenseIota]
    have h1 (s r : M.frame.Time) :
        Sat M r (v.updateTVar y s) (θ.substNom j ξ) ↔ Sat M r (v.updateTVar y s) θ :=
      ih₁ (heq.trans (evalTenseAtom_updateTVar_of_empty M v y s hξ).symm)
    exact exists_congr fun s ↦ and_congr
      (and_congr (h1 s s) (forall_congr' fun r ↦ imp_congr (h1 r r) Iff.rfl)) (ih₂ heq)
  | down y φ ih =>
    simp only [Form.substNom_down, sat_down]
    exact ih (heq.trans (evalTenseAtom_updateTVar_of_empty M v y t hξ).symm)

end SubstSemantics

end Papers.arxiv_2412_01484
