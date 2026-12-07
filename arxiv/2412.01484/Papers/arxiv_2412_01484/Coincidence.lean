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

public import Papers.arxiv_2412_01484.Semantics

/-!
# Coincidence, Model-Coincidence, and Universe Lifting

This module proves the Coincidence Lemma, model-coincidence for
non-logical symbols, invariance under nominal/constant/variable updates outside symbol sets, and
universe lifting for validity (`valid_ulift`).

## Main declarations

- `Papers.arxiv_2412_01484.sat_coincidence`: Coincidence Lemma.
- `Papers.arxiv_2412_01484.sat_model_coincidence`: model agreement on occurring symbols.
- `Papers.arxiv_2412_01484.sat_withNom_of_notMem`,
  `Papers.arxiv_2412_01484.sat_withCons_of_notMem`: fresh nominal/constant independence.
- `Papers.arxiv_2412_01484.valid_ulift`: validity transfers downward across universe lifts.

## Source correspondence

- `main.tex`: coincidence lemma.

## Formalization Notes

- Lemma 1 (`main.tex:522-525`) omits free `BVAR`s in its statement for arbitrary `Form`, though the
  induction requires agreement on `freeBVars`; `sat_coincidence` includes `freeBVars` explicitly
  and agrees with the paper statement on `NoFreeBinders` formulas.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂ u₃ u₄

section Coincidence

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-! ### Coincidence and Model-Coincidence Lemmas -/

lemma evalObjAtom_coincidence (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    {v₁ v₂ : Assignment M.frame} {η : ObjAtom Cons}
    (hb : ∀ x ∈ η.bvarSet, v₁.bvarVal x = v₂.bvarVal x)
    (hf : ∀ a ∈ η.fvarSet, v₁.fvarVal a = v₂.fvarVal a) :
    evalObjAtom M v₁ η = evalObjAtom M v₂ η := by
  cases M
  cases η with
  | fvar a => simp [hf a (by simp)]
  | cons _ => simp
  | bvar x => simp [hb x (by simp)]

lemma evalTenseAtom_coincidence (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    {v₁ v₂ : Assignment M.frame} {ξ : TenseAtom Nom}
    (ht : ∀ x ∈ ξ.tvarSet, v₁.tvarVal x = v₂.tvarVal x) :
    evalTenseAtom M v₁ ξ = evalTenseAtom M v₂ ξ := by
  cases M
  cases ξ with
  | tvar x => simp [ht x (by simp)]
  | nom _ => simp

/-- Coincidence Lemma: if two assignments agree on all free object
and tense variables of $\varphi$, then they satisfy $\varphi$ at the same worlds. -/
theorem sat_coincidence {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v₁ v₂ : Assignment M.frame} {φ : Form Pred Cons Nom}
    (hb : ∀ x ∈ φ.freeBVars, v₁.bvarVal x = v₂.bvarVal x)
    (hf : ∀ a ∈ φ.fvars, v₁.fvarVal a = v₂.fvarVal a)
    (ht : ∀ x ∈ φ.freeTVars, v₁.tvarVal x = v₂.tvarVal x) :
    Sat M t v₁ φ ↔ Sat M t v₂ φ := by
  induction φ generalizing t v₁ v₂ with
  | bot => simp
  | pred P args =>
    simp only [Form.freeBVars_pred, Form.fvars_pred, Set.mem_iUnion] at hb hf
    simp only [sat_pred]
    have hargs : (fun i ↦ evalObjAtom M v₁ (args i)) = (fun i ↦ evalObjAtom M v₂ (args i)) := by
      funext i
      exact evalObjAtom_coincidence M (fun x hx ↦ hb x ⟨i, hx⟩) (fun a ha ↦ hf a ⟨i, ha⟩)
    rw [hargs]
  | eq η₁ η₂ =>
    simp only [Form.freeBVars_eq, Form.fvars_eq, Set.mem_union] at hb hf
    simp only [sat_eq]
    rw [evalObjAtom_coincidence M (fun x hx ↦ hb x (.inl hx)) (fun a ha ↦ hf a (.inl ha)),
      evalObjAtom_coincidence M (fun x hx ↦ hb x (.inr hx)) (fun a ha ↦ hf a (.inr ha))]
  | tenseAtom ξ =>
    simp only [Form.freeTVars_tenseAtom] at ht
    simp only [sat_tenseAtom]
    rw [evalTenseAtom_coincidence M ht]
  | tenseIota x φ ih =>
    simp only [Form.freeBVars_tenseIota, Form.fvars_tenseIota, Form.freeTVars_tenseIota,
      Set.mem_sdiff, Set.mem_singleton_iff] at hb hf ht
    simp only [sat_tenseIota]
    have hsub (s : M.frame.Time) :
        Sat M s (v₁.updateTVar x s) φ ↔ Sat M s (v₂.updateTVar x s) φ := by
      refine ih (fun z hz ↦ by simp [hb z hz]) (fun a ha ↦ by simp [hf a ha]) (fun y hy ↦ ?_)
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, ht y ⟨hy, hyx⟩]
    exact and_congr (hsub t) (forall_congr' fun s ↦ imp_congr (hsub s) Iff.rfl)
  | neg φ ih =>
    simp only [Form.freeBVars_neg, Form.fvars_neg, Form.freeTVars_neg] at hb hf ht
    simp only [sat_neg]
    exact not_congr (ih hb hf ht)
  | and φ ψ ih₁ ih₂ =>
    simp only [Form.freeBVars_and, Form.fvars_and, Form.freeTVars_and, Set.mem_union] at hb hf ht
    simp only [sat_and]
    exact and_congr
      (ih₁ (fun x hx ↦ hb x (.inl hx)) (fun a ha ↦ hf a (.inl ha)) (fun y hy ↦ ht y (.inl hy)))
      (ih₂ (fun x hx ↦ hb x (.inr hx)) (fun a ha ↦ hf a (.inr ha)) (fun y hy ↦ ht y (.inr hy)))
  | future φ ih =>
    simp only [Form.freeBVars_future, Form.fvars_future, Form.freeTVars_future] at hb hf ht
    simp only [sat_future]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hb hf ht)
  | past φ ih =>
    simp only [Form.freeBVars_past, Form.fvars_past, Form.freeTVars_past] at hb hf ht
    simp only [sat_past]
    exact exists_congr fun s ↦ and_congr Iff.rfl (ih hb hf ht)
  | ex x φ ih =>
    simp only [Form.freeBVars_ex, Form.fvars_ex, Form.freeTVars_ex,
      Set.mem_sdiff, Set.mem_singleton_iff] at hb hf ht
    simp only [sat_ex]
    refine exists_congr fun o ↦
      ih (fun z hz ↦ ?_) (fun a ha ↦ by simp [hf a ha]) (fun y hy ↦ by simp [ht y hy])
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, hb z ⟨hz, hzx⟩]
  | lambdaAtom x ψ η ih =>
    simp only [Form.freeBVars_lambdaAtom, Form.fvars_lambdaAtom, Form.freeTVars_lambdaAtom,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hb hf ht
    simp only [sat_lambdaAtom]
    rw [evalObjAtom_coincidence M (fun z hz ↦ hb z (.inr hz)) (fun a ha ↦ hf a (.inr ha))]
    refine ih (fun z hz ↦ ?_) (fun a ha ↦ by simp [hf a (.inl ha)])
      (fun y hy ↦ by simp [ht y hy])
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, hb z (.inl ⟨hz, hzx⟩)]
  | lambdaIota x ψ y φ ih₁ ih₂ =>
    simp only [Form.freeBVars_lambdaIota, Form.fvars_lambdaIota, Form.freeTVars_lambdaIota,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hb hf ht
    simp only [sat_lambdaIota]
    have hφ (o : M.frame.Obj) :
        Sat M t (v₁.updateBVar y o) φ ↔ Sat M t (v₂.updateBVar y o) φ := by
      refine ih₂ (fun z hz ↦ ?_) (fun a ha ↦ by simp [hf a (.inr ha)])
        (fun w hw ↦ by simp [ht w (.inr hw)])
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [hzy, hb z (.inr ⟨hz, hzy⟩)]
    have hψ (o : M.frame.Obj) :
        Sat M t (v₁.updateBVar x o) ψ ↔ Sat M t (v₂.updateBVar x o) ψ := by
      refine ih₁ (fun z hz ↦ ?_) (fun a ha ↦ by simp [hf a (.inl ha)])
        (fun w hw ↦ by simp [ht w (.inl hw)])
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hb z (.inl ⟨hz, hzx⟩)]
    exact exists_congr fun o ↦ and_congr (hφ o)
      (and_congr (hψ o) (forall_congr' fun o' ↦ imp_congr (hφ o') Iff.rfl))
  | atAtom ξ φ ih =>
    simp only [Form.freeBVars_atAtom, Form.fvars_atAtom, Form.freeTVars_atAtom,
      Set.mem_union] at hb hf ht
    simp only [sat_atAtom]
    rw [evalTenseAtom_coincidence M (fun y hy ↦ ht y (.inl hy))]
    exact ih hb hf (fun y hy ↦ ht y (.inr hy))
  | atIota x θ φ ih₁ ih₂ =>
    simp only [Form.freeBVars_atIota, Form.fvars_atIota, Form.freeTVars_atIota,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hb hf ht
    simp only [sat_atIota, sat_tenseIota]
    refine exists_congr fun s ↦ and_congr ?_
      (ih₂ (fun z hz ↦ hb z (.inr hz)) (fun a ha ↦ hf a (.inr ha)) (fun y hy ↦ ht y (.inr hy)))
    have hθ (r : M.frame.Time) :
        Sat M r (v₁.updateTVar x r) θ ↔ Sat M r (v₂.updateTVar x r) θ := by
      refine ih₁ (fun z hz ↦ by simp [hb z (.inl hz)]) (fun a ha ↦ by simp [hf a (.inl ha)])
        (fun y hy ↦ ?_)
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, ht y (.inl ⟨hy, hyx⟩)]
    exact and_congr (hθ s) (forall_congr' fun r ↦ imp_congr (hθ r) Iff.rfl)
  | down x φ ih =>
    simp only [Form.freeBVars_down, Form.fvars_down, Form.freeTVars_down,
      Set.mem_sdiff, Set.mem_singleton_iff] at hb hf ht
    simp only [sat_down]
    refine ih (fun z hz ↦ by simp [hb z hz]) (fun a ha ↦ by simp [hf a ha]) (fun y hy ↦ ?_)
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, ht y ⟨hy, hyx⟩]

/-- Models with the same underlying frame that agree on all non-logical symbols occurring in
$\varphi$ satisfy $\varphi$ at the exact same worlds and assignments. -/
theorem sat_model_coincidence {F : TenseFrame.{u₁, u₂}}
    {iN₁ iN₂ : Nom → F.Time} {iC₁ iC₂ : Cons → F.Obj}
    {iP₁ iP₂ : ∀ {n}, Pred n → F.Time → Set (Fin n → F.Obj)}
    {t : F.Time} {v : Assignment F} {φ : Form Pred Cons Nom}
    (hn : ∀ j ∈ φ.noms, iN₁ j = iN₂ j)
    (hc : ∀ c ∈ φ.consSet, iC₁ c = iC₂ c)
    (hp : ∀ n (P : Pred n), (⟨n, P⟩ : Σ m, Pred m) ∈ φ.preds → ∀ s, iP₁ P s = iP₂ P s) :
    Sat ⟨F, iN₁, iC₁, iP₁⟩ t v φ ↔ Sat ⟨F, iN₂, iC₂, iP₂⟩ t v φ := by
  let M₁ : TenseModel Pred Cons Nom := ⟨F, iN₁, iC₁, iP₁⟩
  let M₂ : TenseModel Pred Cons Nom := ⟨F, iN₂, iC₂, iP₂⟩
  have hObj : ∀ (w : Assignment F) (η : ObjAtom Cons),
      (∀ c ∈ η.consSet, iC₁ c = iC₂ c) → evalObjAtom M₁ w η = evalObjAtom M₂ w η := by
    intro w η hη; cases η with
    | fvar _ | bvar _ => simp
    | cons c => simp [M₁, M₂, hη c (by simp)]
  have hTense : ∀ (w : Assignment F) (ξ : TenseAtom Nom),
      (∀ j ∈ ξ.nomSet, iN₁ j = iN₂ j) → evalTenseAtom M₁ w ξ = evalTenseAtom M₂ w ξ := by
    intro w ξ hξ; cases ξ with
    | tvar _ => simp
    | nom j => simp [M₁, M₂, hξ j (by simp)]
  induction φ generalizing t v with
  | bot => simp
  | pred P args =>
    simp only [Form.consSet_pred, Form.preds_pred, Set.mem_iUnion] at hc hp
    simp only [sat_pred]
    have hp' := hp _ P (Set.mem_singleton _) t
    have hargs : (fun i ↦ evalObjAtom M₁ v (args i)) = (fun i ↦ evalObjAtom M₂ v (args i)) := by
      funext i; exact hObj v (args i) (fun c hc' ↦ hc c ⟨i, hc'⟩)
    change (fun i ↦ evalObjAtom M₁ v (args i)) ∈ iP₁ P t ↔
      (fun i ↦ evalObjAtom M₂ v (args i)) ∈ iP₂ P t
    rw [hargs, hp']
  | eq η₁ η₂ =>
    simp only [Form.consSet_eq, Set.mem_union] at hc
    simp only [sat_eq]
    rw [hObj v η₁ (fun c hc' ↦ hc c (.inl hc')), hObj v η₂ (fun c hc' ↦ hc c (.inr hc'))]
  | tenseAtom ξ =>
    simp only [Form.noms_tenseAtom] at hn
    simp only [sat_tenseAtom]; rw [hTense v ξ hn]
  | tenseIota x φ ih =>
    simp only [Form.noms_tenseIota, Form.consSet_tenseIota, Form.preds_tenseIota] at hn hc hp
    simp only [sat_tenseIota]
    exact and_congr (ih hn hc hp) (forall_congr' fun s ↦ imp_congr (ih hn hc hp) Iff.rfl)
  | neg φ ih =>
    simp only [Form.noms_neg, Form.consSet_neg, Form.preds_neg] at hn hc hp
    simp only [sat_neg]; exact not_congr (ih hn hc hp)
  | and φ ψ ih₁ ih₂ =>
    simp only [Form.noms_and, Form.consSet_and, Form.preds_and, Set.mem_union] at hn hc hp
    simp only [sat_and]
    exact and_congr
      (ih₁ (fun j hj ↦ hn j (.inl hj)) (fun c hc' ↦ hc c (.inl hc'))
        (fun n P hP ↦ hp n P (.inl hP)))
      (ih₂ (fun j hj ↦ hn j (.inr hj)) (fun c hc' ↦ hc c (.inr hc'))
        (fun n P hP ↦ hp n P (.inr hP)))
  | future φ ih =>
    simp only [Form.noms_future, Form.consSet_future, Form.preds_future] at hn hc hp
    simp only [sat_future]; exact exists_congr fun s ↦ and_congr Iff.rfl (ih hn hc hp)
  | past φ ih =>
    simp only [Form.noms_past, Form.consSet_past, Form.preds_past] at hn hc hp
    simp only [sat_past]; exact exists_congr fun s ↦ and_congr Iff.rfl (ih hn hc hp)
  | ex x φ ih =>
    simp only [Form.noms_ex, Form.consSet_ex, Form.preds_ex] at hn hc hp
    simp only [sat_ex]; exact exists_congr fun o ↦ ih hn hc hp
  | lambdaAtom x ψ η ih =>
    simp only [Form.noms_lambdaAtom, Form.consSet_lambdaAtom, Form.preds_lambdaAtom,
      Set.mem_union] at hn hc hp
    simp only [sat_lambdaAtom]
    rw [hObj v η (fun c hc' ↦ hc c (.inr hc'))]
    exact ih hn (fun c hc' ↦ hc c (.inl hc')) hp
  | lambdaIota x ψ y φ ih₁ ih₂ =>
    simp only [Form.noms_lambdaIota, Form.consSet_lambdaIota, Form.preds_lambdaIota,
      Set.mem_union] at hn hc hp
    simp only [sat_lambdaIota]
    have hφ (o : F.Obj) : Sat M₁ t (v.updateBVar y o) φ ↔ Sat M₂ t (v.updateBVar y o) φ :=
      ih₂ (fun j hj ↦ hn j (.inr hj)) (fun c hc' ↦ hc c (.inr hc'))
        (fun n P hP ↦ hp n P (.inr hP))
    have hψ (o : F.Obj) : Sat M₁ t (v.updateBVar x o) ψ ↔ Sat M₂ t (v.updateBVar x o) ψ :=
      ih₁ (fun j hj ↦ hn j (.inl hj)) (fun c hc' ↦ hc c (.inl hc'))
        (fun n P hP ↦ hp n P (.inl hP))
    exact exists_congr fun o ↦ and_congr (hφ o)
      (and_congr (hψ o) (forall_congr' fun o' ↦ imp_congr (hφ o') Iff.rfl))
  | atAtom ξ φ ih =>
    simp only [Form.noms_atAtom, Form.consSet_atAtom, Form.preds_atAtom, Set.mem_union] at hn hc hp
    simp only [sat_atAtom]
    rw [hTense v ξ (fun j hj ↦ hn j (.inl hj))]
    exact ih (fun j hj ↦ hn j (.inr hj)) hc hp
  | atIota x θ φ ih₁ ih₂ =>
    simp only [Form.noms_atIota, Form.consSet_atIota, Form.preds_atIota, Set.mem_union] at hn hc hp
    simp only [sat_atIota, sat_tenseIota]
    have hθ (s : F.Time) :
        (Sat M₁ s (v.updateTVar x s) θ ∧ ∀ r, Sat M₁ r (v.updateTVar x r) θ → r = s) ↔
          (Sat M₂ s (v.updateTVar x s) θ ∧ ∀ r, Sat M₂ r (v.updateTVar x r) θ → r = s) := by
      have h1 (r : F.Time) (w : Assignment F) : Sat M₁ r w θ ↔ Sat M₂ r w θ :=
        ih₁ (fun j hj ↦ hn j (.inl hj)) (fun c hc' ↦ hc c (.inl hc'))
          (fun n P hP ↦ hp n P (.inl hP))
      exact and_congr (h1 s _) (forall_congr' fun r ↦ imp_congr (h1 r _) Iff.rfl)
    exact exists_congr fun s ↦ and_congr (hθ s)
      (ih₂ (fun j hj ↦ hn j (.inr hj)) (fun c hc' ↦ hc c (.inr hc'))
        (fun n P hP ↦ hp n P (.inr hP)))
  | down x φ ih =>
    simp only [Form.noms_down, Form.consSet_down, Form.preds_down] at hn hc hp
    simp only [sat_down]; exact ih hn hc hp

lemma sat_withNom_of_notMem [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {j : Nom} {s t : M.frame.Time}
    {v : Assignment M.frame} {φ : Form Pred Cons Nom} (hj : j ∉ φ.noms) :
    Sat (M.withNom j s) t v φ ↔ Sat M t v φ := by
  refine sat_model_coincidence (F := M.frame) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have hne : k ≠ j := fun h ↦ hj (h ▸ hk)
  exact TenseModel.withNom_interpNom_of_ne M hne s

lemma sat_withCons_of_notMem [DecidableEq Cons]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {c : Cons} {o : M.frame.Obj}
    {t : M.frame.Time} {v : Assignment M.frame} {φ : Form Pred Cons Nom} (hc : c ∉ φ.consSet) :
    Sat (M.withCons c o) t v φ ↔ Sat M t v φ := by
  refine sat_model_coincidence (F := M.frame) (fun _ _ ↦ rfl) (fun d hd ↦ ?_) (fun _ _ _ _ ↦ rfl)
  have hne : d ≠ c := fun h ↦ hc (h ▸ hd)
  exact TenseModel.withCons_interpCons_of_ne M hne o

lemma sat_updateFVar_of_notMem {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {a : ℕ} {o : M.frame.Obj} {t : M.frame.Time} {v : Assignment M.frame}
    {φ : Form Pred Cons Nom} (ha : a ∉ φ.fvars) :
    Sat M t (v.updateFVar a o) φ ↔ Sat M t v φ := by
  refine sat_coincidence (fun _ _ ↦ by simp) (fun b hb ↦ ?_) (fun _ _ ↦ by simp)
  have hne : b ≠ a := fun h ↦ ha (h ▸ hb)
  simp [hne]

lemma sat_updateBVar_of_notMem {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {x : ℕ} {o : M.frame.Obj} {t : M.frame.Time} {v : Assignment M.frame}
    {φ : Form Pred Cons Nom} (hx : x ∉ φ.freeBVars) :
    Sat M t (v.updateBVar x o) φ ↔ Sat M t v φ := by
  refine sat_coincidence (fun y hy ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
  simp [hne]

lemma sat_updateTVar_of_notMem {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {x : ℕ} {s : M.frame.Time} {t : M.frame.Time} {v : Assignment M.frame}
    {φ : Form Pred Cons Nom} (hx : x ∉ φ.freeTVars) :
    Sat M t (v.updateTVar x s) φ ↔ Sat M t v φ := by
  refine sat_coincidence (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun y hy ↦ ?_)
  have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
  simp [hne]

/-! ### Universe Lifting -/

private def liftAssignment {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) : Assignment (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).frame where
  tvarVal x := ULift.up (v.tvarVal x)
  fvarVal a := ULift.up (v.fvarVal a)
  bvarVal x := ULift.up (v.bvarVal x)

private lemma liftAssignment_updateBVar {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) (x : ℕ) (o : M.frame.Obj) :
    (liftAssignment.{u, v, w, u₁, u₂, u₃, u₄} (M := M) v).updateBVar x
        (M.upObj.{u, v, w, u₁, u₂, u₃, u₄} o) =
      liftAssignment (M := M) (v.updateBVar x o) := by
  ext y
  · rw [Assignment.updateBVar_tvarVal]; simp [liftAssignment]
  · rw [Assignment.updateBVar_fvarVal]; simp [liftAssignment]
  · by_cases hy : y = x
    · subst hy
      rw [Assignment.updateBVar_bvarVal_self]
      dsimp only [liftAssignment]
      rw [Assignment.updateBVar_bvarVal_self]
    · rw [Assignment.updateBVar_bvarVal_of_ne _ hy]
      dsimp only [liftAssignment]
      rw [Assignment.updateBVar_bvarVal_of_ne _ hy]

private lemma liftAssignment_updateTVar {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) (x : ℕ) (s : M.frame.Time) :
    (liftAssignment.{u, v, w, u₁, u₂, u₃, u₄} (M := M) v).updateTVar x
        (M.upTime.{u, v, w, u₁, u₂, u₃, u₄} s) =
      liftAssignment (M := M) (v.updateTVar x s) := by
  ext y
  · by_cases hy : y = x
    · subst hy
      rw [Assignment.updateTVar_tvarVal_self]
      dsimp only [liftAssignment]
      rw [Assignment.updateTVar_tvarVal_self]
    · rw [Assignment.updateTVar_tvarVal_of_ne _ hy]
      dsimp only [liftAssignment]
      rw [Assignment.updateTVar_tvarVal_of_ne _ hy]
  · rw [Assignment.updateTVar_fvarVal]; simp [liftAssignment]
  · rw [Assignment.updateTVar_bvarVal]; simp [liftAssignment]

private lemma evalObjAtom_ulift {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) (η : ObjAtom Cons) :
    evalObjAtom (M.ulift.{u, v, w, u₁, u₂, u₃, u₄})
        (liftAssignment.{u, v, w, u₁, u₂, u₃, u₄} (M := M) v) η =
      M.upObj.{u, v, w, u₁, u₂, u₃, u₄} (evalObjAtom M v η) := by
  cases η with
  | fvar a => rw [evalObjAtom_fvar, evalObjAtom_fvar]; rfl
  | cons c => rw [evalObjAtom_cons, evalObjAtom_cons, TenseModel.ulift_interpCons]
  | bvar x => rw [evalObjAtom_bvar, evalObjAtom_bvar]; rfl

private lemma evalTenseAtom_ulift {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) (ξ : TenseAtom Nom) :
    evalTenseAtom (M.ulift.{u, v, w, u₁, u₂, u₃, u₄})
        (liftAssignment.{u, v, w, u₁, u₂, u₃, u₄} (M := M) v) ξ =
      M.upTime.{u, v, w, u₁, u₂, u₃, u₄} (evalTenseAtom M v ξ) := by
  cases ξ with
  | tvar x => rw [evalTenseAtom_tvar, evalTenseAtom_tvar]; rfl
  | nom j => rw [evalTenseAtom_nom, evalTenseAtom_nom, TenseModel.ulift_interpNom]

private lemma sat_ulift {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} (φ : Form Pred Cons Nom) :
    Sat (M.ulift.{u, v, w, u₁, u₂, u₃, u₄})
      (M.upTime.{u, v, w, u₁, u₂, u₃, u₄} t)
      (liftAssignment.{u, v, w, u₁, u₂, u₃, u₄} (M := M) v) φ ↔ Sat M t v φ := by
  induction φ generalizing t v with
  | bot => simp
  | pred P args =>
    simp only [sat_pred, TenseModel.mem_ulift_interpPred]
    have hfun : (fun i ↦ (evalObjAtom (M.ulift.{u, v, w, u₁, u₂, u₃, u₄})
        (liftAssignment.{u, v, w, u₁, u₂, u₃, u₄} (M := M) v) (args i)).down) =
        (fun i ↦ evalObjAtom M v (args i)) := by
      funext i; rw [evalObjAtom_ulift]
    rw [hfun]
  | eq η₁ η₂ =>
    rw [sat_eq, sat_eq, evalObjAtom_ulift, evalObjAtom_ulift]
    exact ULift.up_inj
  | tenseAtom ξ =>
    rw [sat_tenseAtom, sat_tenseAtom, evalTenseAtom_ulift]
    exact ULift.up_inj
  | tenseIota x φ ih =>
    rw [sat_tenseIota, sat_tenseIota, liftAssignment_updateTVar]
    refine and_congr ih ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
    · apply ULift.up_inj.mp
      exact h (M.upTime s) ((liftAssignment_updateTVar v x s).symm ▸ ih.mpr hs)
    · rcases s with ⟨s⟩
      exact congrArg ULift.up (h s (ih.mp (liftAssignment_updateTVar v x s ▸ hs)))
  | neg φ ih => simp only [sat_neg]; exact not_congr ih
  | and φ ψ ih₁ ih₂ => simp only [sat_and]; exact and_congr ih₁ ih₂
  | future φ ih =>
    simp only [sat_future, TenseModel.ulift_frame]
    exact ⟨fun ⟨⟨s⟩, hp, hs⟩ ↦ ⟨s, hp, ih.mp hs⟩,
      fun ⟨s, hp, hs⟩ ↦ ⟨M.upTime s, hp, ih.mpr hs⟩⟩
  | past φ ih =>
    simp only [sat_past, TenseModel.ulift_frame]
    exact ⟨fun ⟨⟨s⟩, hp, hs⟩ ↦ ⟨s, hp, ih.mp hs⟩,
      fun ⟨s, hp, hs⟩ ↦ ⟨M.upTime s, hp, ih.mpr hs⟩⟩
  | ex x φ ih =>
    simp only [sat_ex]
    exact ⟨fun ⟨⟨o⟩, ho⟩ ↦ ⟨o, ih.mp (liftAssignment_updateBVar v x o ▸ ho)⟩,
      fun ⟨o, ho⟩ ↦ ⟨M.upObj o, (liftAssignment_updateBVar v x o).symm ▸ ih.mpr ho⟩⟩
  | lambdaAtom x ψ η ih =>
    rw [sat_lambdaAtom, sat_lambdaAtom, evalObjAtom_ulift, liftAssignment_updateBVar]
    exact ih
  | lambdaIota x ψ y φ ih₁ ih₂ =>
    simp only [sat_lambdaIota]
    constructor
    · rintro ⟨⟨o⟩, hφ, hψ, hu⟩
      refine ⟨o, ih₂.mp (liftAssignment_updateBVar v y o ▸ hφ),
        ih₁.mp (liftAssignment_updateBVar v x o ▸ hψ), fun o' ho' ↦ ?_⟩
      exact ULift.up_inj.mp
        (hu (M.upObj o') ((liftAssignment_updateBVar v y o').symm ▸ ih₂.mpr ho'))
    · rintro ⟨o, hφ, hψ, hu⟩
      refine ⟨M.upObj o, (liftAssignment_updateBVar v y o).symm ▸ ih₂.mpr hφ,
        (liftAssignment_updateBVar v x o).symm ▸ ih₁.mpr hψ, ?_⟩
      rintro ⟨o'⟩ ho'
      exact congrArg ULift.up (hu o' (ih₂.mp (liftAssignment_updateBVar v y o' ▸ ho')))
  | atAtom ξ φ ih =>
    rw [sat_atAtom, sat_atAtom, evalTenseAtom_ulift]
    exact ih
  | atIota x θ φ ih₁ ih₂ =>
    simp only [sat_atIota, sat_tenseIota]
    constructor
    · rintro ⟨⟨s⟩, ⟨hθ1, hθ2⟩, hφ⟩
      refine ⟨s, ⟨ih₁.mp (liftAssignment_updateTVar v x s ▸ hθ1), fun r hr ↦ ?_⟩, ih₂.mp hφ⟩
      exact ULift.up_inj.mp
        (hθ2 (M.upTime r) ((liftAssignment_updateTVar v x r).symm ▸ ih₁.mpr hr))
    · rintro ⟨s, ⟨hθ1, hθ2⟩, hφ⟩
      refine ⟨M.upTime s, ⟨(liftAssignment_updateTVar v x s).symm ▸ ih₁.mpr hθ1, ?_⟩, ih₂.mpr hφ⟩
      rintro ⟨r⟩ hr
      exact congrArg ULift.up (hθ2 r (ih₁.mp (liftAssignment_updateTVar v x r ▸ hr)))
  | down x φ ih =>
    rw [sat_down, sat_down, liftAssignment_updateTVar]
    exact ih

/-- Validity at higher universes implies validity at lower universes. -/
theorem valid_ulift {φ : Form Pred Cons Nom}
    (h : Valid.{u, v, w, max u₁ u₃, max u₂ u₄} φ) : Valid.{u, v, w, u₁, u₂} φ := by
  rw [valid_iff] at h ⊢
  exact fun M v t ↦ (sat_ulift φ).mp (h M.ulift (liftAssignment v) (M.upTime t))

end Coincidence

end Papers.arxiv_2412_01484
