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

public import Papers.arxiv_2412_01484.Renaming

import Mathlib.Data.Set.Finite.Lattice

/-!
# Alpha-Renaming Operations on Closed Tableaux (Free Object Variables)

This module defines depth-indexed closed tableaux and proves free object variable alpha-renaming
(`ClosedTab.renameFVar`) for closed tableaux over finite-parameter branches via a two-step
collision-free swap.

## Main declarations

- `Papers.arxiv_2412_01484.ClosedTab.renameFVar`: fresh free object variable alpha-renaming
  for closed tableaux.

## Source correspondence

- `main.tex`: fresh-variable hygiene
  and alpha-renaming for tableau proofs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-! ### Alpha-Renaming and Branch Monotonicity for Closed Tableaux -/

section AlphaRenaming

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Depth-indexed closed tableau witness used for collision-free two-step alpha-renaming. -/
inductive ClosedTabDepth (v : CalculusVariant) : ℕ → Set (Form Pred Cons Nom) → Prop
  | closed (n : ℕ) (B : Set (Form Pred Cons Nom)) : .bot ∈ B → ClosedTabDepth v n B
  | step (n : ℕ) (B : Set (Form Pred Cons Nom)) (cs : List (Set (Form Pred Cons Nom))) :
      RuleStep v B cs → (∀ C ∈ cs, ClosedTabDepth v n (B ∪ C)) → ClosedTabDepth v (n + 1) B

lemma ClosedTabDepth.of_le {v : CalculusVariant} {n m : ℕ} (hnm : n ≤ m)
    {B : Set (Form Pred Cons Nom)} (h : ClosedTabDepth v n B) : ClosedTabDepth v m B := by
  induction h generalizing m with
  | closed _ B hbot => exact .closed m B hbot
  | step n B cs hstep _ ih =>
    cases m with
    | zero => exact absurd hnm (Nat.not_succ_le_zero n)
    | succ k => exact .step k B cs hstep fun C hC ↦ ih C hC (Nat.le_of_succ_le_succ hnm)

lemma closedTabDepth_to_closedTab {v : CalculusVariant} {n : ℕ}
    {B : Set (Form Pred Cons Nom)} (h : ClosedTabDepth v n B) : ClosedTab v B := by
  induction h with
  | closed _ B hbot => exact .closed B hbot
  | step _ B cs hstep _ ih => exact .step B cs hstep ih

lemma closedTab_to_closedTabDepth {v : CalculusVariant}
    {B : Set (Form Pred Cons Nom)} (h : ClosedTab v B) : ∃ n, ClosedTabDepth v n B := by
  induction h with
  | closed B hbot => exact ⟨0, .closed 0 B hbot⟩
  | step B cs hstep _ ih =>
    have hmem : ∀ C, C ∈ cs → ∃ n, ClosedTabDepth v n (B ∪ C) := fun C hC ↦ ih C hC
    have hlist : ∀ l : List (Set (Form Pred Cons Nom)),
        (∀ C ∈ l, ∃ n, ClosedTabDepth v n (B ∪ C)) →
        ∃ m : ℕ, ∀ C ∈ l, ClosedTabDepth v m (B ∪ C) := by
      intro l hl
      induction l with
      | nil => exact ⟨0, fun _ h ↦ by cases h⟩
      | cons C l ihl =>
        rcases hl C (by simp) with ⟨n, hn⟩
        rcases ihl fun D hD ↦ hl D (by simp [hD]) with ⟨m, hm⟩
        refine ⟨max n m, fun D hD ↦ ?_⟩
        rw [List.mem_cons] at hD
        rcases hD with rfl | hDl
        · exact hn.of_le (le_max_left n m)
        · exact (hm D hDl).of_le (le_max_right n m)
    rcases hlist cs hmem with ⟨m, hm⟩
    exact ⟨m + 1, .step m B cs hstep hm⟩

lemma Form.substBVar_of_notMem {x : ℕ} (b₁ b₂ : ObjAtom Cons) {φ : Form Pred Cons Nom}
    (hx : x ∉ φ.freeBVars) : φ.substBVar x b₁ = φ.substBVar x b₂ := by
  have hAt : ∀ η : ObjAtom Cons, x ∉ η.bvarSet → η.substBVar x b₁ = η.substBVar x b₂ := by
    intro η hη; cases η with
    | fvar a => rw [ObjAtom.substBVar_fvar, ObjAtom.substBVar_fvar]
    | cons c => rw [ObjAtom.substBVar_cons, ObjAtom.substBVar_cons]
    | bvar y =>
      have hy : y ≠ x := fun h ↦ hη (by simp [h])
      simp [hy]
  induction φ with
  | bot => rw [Form.substBVar_bot, Form.substBVar_bot]
  | tenseAtom ξ => rw [Form.substBVar_tenseAtom, Form.substBVar_tenseAtom]
  | pred P args =>
    simp only [Form.freeBVars_pred, Set.mem_iUnion, not_exists] at hx
    simp only [Form.substBVar_pred, Form.pred.injEq, heq_eq_eq, true_and]
    funext i; exact hAt (args i) (hx i)
  | eq η₁ η₂ =>
    simp only [Form.freeBVars_eq, Set.mem_union, not_or] at hx
    simp only [Form.substBVar_eq, hAt η₁ hx.1, hAt η₂ hx.2]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp only [Form.freeBVars_tenseIota, Form.freeBVars_neg, Form.freeBVars_future,
      Form.freeBVars_past, Form.freeBVars_atAtom, Form.freeBVars_down] at hx
    simp only [Form.substBVar_tenseIota, Form.substBVar_neg, Form.substBVar_future,
      Form.substBVar_past, Form.substBVar_atAtom, Form.substBVar_down, ih hx]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.freeBVars_and, Form.freeBVars_atIota, Set.mem_union, not_or] at hx
    simp only [Form.substBVar_and, Form.substBVar_atIota, ih₁ hx.1, ih₂ hx.2]
  | ex y ψ ih =>
    by_cases hy : y = x
    · simp [hy]
    · simp only [Form.freeBVars_ex, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hx
      have hxψ : x ∉ ψ.freeBVars := fun hm ↦ hy (hx hm).symm
      simp [hy, ih hxψ]
  | lambdaAtom y ψ η ih =>
    simp only [Form.freeBVars_lambdaAtom, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, not_or, not_and, not_not] at hx
    by_cases hy : y = x
    · simp [hy, hAt η hx.2]
    · have hxψ : x ∉ ψ.freeBVars := fun hm ↦ hy (hx.1 hm).symm
      simp [hy, ih hxψ, hAt η hx.2]
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.freeBVars_lambdaIota, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, not_or, not_and, not_not] at hx
    by_cases hy : y = x <;> by_cases hz : z = x
    · simp [hy, hz]
    · have hxφ : x ∉ φ.freeBVars := fun hm ↦ hz (hx.2 hm).symm
      simp [hy, hz, ih₂ hxφ]
    · have hxψ : x ∉ ψ.freeBVars := fun hm ↦ hy (hx.1 hm).symm
      simp [hy, hz, ih₁ hxψ]
    · have hxψ : x ∉ ψ.freeBVars := fun hm ↦ hy (hx.1 hm).symm
      have hxφ : x ∉ φ.freeBVars := fun hm ↦ hz (hx.2 hm).symm
      simp [hy, hz, ih₁ hxψ, ih₂ hxφ]

lemma Form.substTVar_of_notMem {x : ℕ} (ξ₁ ξ₂ : TenseAtom Nom) {φ : Form Pred Cons Nom}
    (hx : x ∉ φ.freeTVars) : φ.substTVar x ξ₁ = φ.substTVar x ξ₂ := by
  have hAt : ∀ a : TenseAtom Nom, x ∉ a.tvarSet → a.substTVar x ξ₁ = a.substTVar x ξ₂ := by
    intro a ha; cases a with
    | nom j => rw [TenseAtom.substTVar_nom, TenseAtom.substTVar_nom]
    | tvar y =>
      have hy : y ≠ x := fun h ↦ ha (by simp [h])
      simp [hy]
  induction φ with
  | bot => rw [Form.substTVar_bot, Form.substTVar_bot]
  | pred P args => rw [Form.substTVar_pred, Form.substTVar_pred]
  | eq η₁ η₂ => rw [Form.substTVar_eq, Form.substTVar_eq]
  | tenseAtom a =>
    simp only [Form.freeTVars_tenseAtom] at hx
    simp only [Form.substTVar_tenseAtom, hAt a hx]
  | tenseIota y φ ih =>
    by_cases hy : y = x
    · simp [hy]
    · simp only [Form.freeTVars_tenseIota, Set.mem_sdiff, Set.mem_singleton_iff,
        not_and, not_not] at hx
      have hxφ : x ∉ φ.freeTVars := fun hm ↦ hy (hx hm).symm
      simp [hy, ih hxφ]
  | down y φ ih =>
    by_cases hy : y = x
    · simp [hy]
    · simp only [Form.freeTVars_down, Set.mem_sdiff, Set.mem_singleton_iff,
        not_and, not_not] at hx
      have hxφ : x ∉ φ.freeTVars := fun hm ↦ hy (hx hm).symm
      simp [hy, ih hxφ]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih =>
    simp only [Form.freeTVars_neg, Form.freeTVars_future, Form.freeTVars_past,
      Form.freeTVars_ex, Form.freeTVars_lambdaAtom] at hx
    simp only [Form.substTVar_neg, Form.substTVar_future, Form.substTVar_past,
      Form.substTVar_ex, Form.substTVar_lambdaAtom, ih hx]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ =>
    simp only [Form.freeTVars_and, Form.freeTVars_lambdaIota, Set.mem_union, not_or] at hx
    simp only [Form.substTVar_and, Form.substTVar_lambdaIota, ih₁ hx.1, ih₂ hx.2]
  | atAtom a φ ih =>
    simp only [Form.freeTVars_atAtom, Set.mem_union, not_or] at hx
    simp only [Form.substTVar_atAtom, hAt a hx.1, ih hx.2]
  | atIota y θ φ ih₁ ih₂ =>
    simp only [Form.freeTVars_atIota, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      not_or, not_and, not_not] at hx
    by_cases hy : y = x
    · simp [hy, ih₂ hx.2]
    · have hxθ : x ∉ θ.freeTVars := fun hm ↦ hy (hx.1 hm).symm
      simp [hy, ih₁ hxθ, ih₂ hx.2]

lemma Form.fvar_mem_fvars_substBVar {x c : ℕ} {φ : Form Pred Cons Nom}
    (hx : x ∈ φ.freeBVars) : c ∈ (φ.substBVar x (.fvar c)).fvars := by
  have hAt : ∀ η : ObjAtom Cons, x ∈ η.bvarSet → c ∈ (η.substBVar x (.fvar c)).fvarSet := by
    intro η hη; cases η with
    | fvar _ | cons _ => simp at hη
    | bvar y =>
      simp only [ObjAtom.bvarSet_bvar, Set.mem_singleton_iff] at hη
      subst hη; simp
  induction φ with
  | bot | tenseAtom _ => simp at hx
  | pred P args =>
    simp only [Form.freeBVars_pred, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    rw [Form.substBVar_pred, Form.fvars_pred]
    exact Set.mem_iUnion.mpr ⟨i, hAt (args i) hi⟩
  | eq η₁ η₂ =>
    simp only [Form.freeBVars_eq, Set.mem_union] at hx
    simp only [Form.substBVar_eq, Form.fvars_eq, Set.mem_union]
    rcases hx with h1 | h2
    · exact .inl (hAt η₁ h1)
    · exact .inr (hAt η₂ h2)
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp only [Form.freeBVars_tenseIota, Form.freeBVars_neg, Form.freeBVars_future,
      Form.freeBVars_past, Form.freeBVars_atAtom, Form.freeBVars_down] at hx
    simp only [Form.substBVar_tenseIota, Form.substBVar_neg, Form.substBVar_future,
      Form.substBVar_past, Form.substBVar_atAtom, Form.substBVar_down,
      Form.fvars_tenseIota, Form.fvars_neg, Form.fvars_future, Form.fvars_past,
      Form.fvars_atAtom, Form.fvars_down]
    exact ih hx
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.freeBVars_and, Form.freeBVars_atIota, Set.mem_union] at hx
    simp only [Form.substBVar_and, Form.substBVar_atIota, Form.fvars_and,
      Form.fvars_atIota, Set.mem_union]
    rcases hx with h1 | h2
    · exact .inl (ih₁ h1)
    · exact .inr (ih₂ h2)
  | ex y ψ ih =>
    simp only [Form.freeBVars_ex, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    have hne : y ≠ x := Ne.symm hx.2
    simp only [Form.substBVar_ex, hne, ↓reduceIte, Form.fvars_ex]
    exact ih hx.1
  | lambdaAtom y ψ η ih =>
    simp only [Form.freeBVars_lambdaAtom, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff] at hx
    simp only [Form.substBVar_lambdaAtom, Form.fvars_lambdaAtom, Set.mem_union]
    rcases hx with ⟨h1, hne⟩ | h2
    · have hy : y ≠ x := Ne.symm hne
      simp only [hy, ↓reduceIte]
      exact .inl (ih h1)
    · exact .inr (hAt η h2)
  | lambdaIota y ψ z φ ih₁ ih₂ =>
    simp only [Form.freeBVars_lambdaIota, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff] at hx
    simp only [Form.substBVar_lambdaIota, Form.fvars_lambdaIota, Set.mem_union]
    rcases hx with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · have hy : y ≠ x := Ne.symm hne
      simp only [hy, ↓reduceIte]
      exact .inl (ih₁ h1)
    · have hz : z ≠ x := Ne.symm hne
      simp only [hz, ↓reduceIte]
      exact .inr (ih₂ h2)

private lemma ruleStep_fvar_all_nonclash {v : CalculusVariant} (a a' : ℕ)
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) (ha' : a' ∉ BranchFVars B)
    (hCs : ∀ C ∈ cs, a' ∉ BranchFVars C) :
    RuleStep v ((fun φ ↦ Form.renameFVar a a' φ) '' B)
      (cs.map (fun C ↦ (fun φ ↦ Form.renameFVar a a' φ) '' C)) := by
  have hmem {φ : Form Pred Cons Nom} (hφ : φ ∈ B) :
      φ.renameFVar a a' ∈ (fun ψ ↦ Form.renameFVar a a' ψ) '' B := ⟨φ, hφ, rfl⟩
  have hmemObj {b : ObjAtom Cons} (hb : b ∈ BranchObjAtoms B) :
      b.renameFVar a a' ∈ BranchObjAtoms ((fun φ ↦ Form.renameFVar a a' φ) '' B) :=
    mem_branchObjAtoms_image_renameFVar a a' B hb
  have hmap2 (φ₁ φ₂ : Form Pred Cons Nom) :
      [{φ₁.renameFVar a a', φ₂.renameFVar a a'}] =
        [{φ₁, φ₂}].map (fun C ↦ (fun ψ ↦ Form.renameFVar a a' ψ) '' C) := by
    simp only [List.map_cons, List.map_nil, Set.image_insert_eq, Set.image_singleton]
  have hmap3 (C₁ C₂ C₃ : Set (Form Pred Cons Nom)) :
      [(fun ψ ↦ Form.renameFVar a a' ψ) '' C₁,
       (fun ψ ↦ Form.renameFVar a a' ψ) '' C₂,
       (fun ψ ↦ Form.renameFVar a a' ψ) '' C₃] =
        [C₁, C₂, C₃].map (fun C ↦ (fun ψ ↦ Form.renameFVar a a' ψ) '' C) := by
    simp only [List.map_cons, List.map_nil]
  cases h with
  | close φ h₁ h₂ =>
    have h₁' := hmem h₁
    have h₂' := hmem h₂
    rw [Form.renameFVar_neg] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_bot] using
      RuleStep.close v _ (φ.renameFVar a a') h₁' h₂'
  | closeAt j hat h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_bot] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_bot] using
      RuleStep.closeAt v _ j hat h₁'
  | negElim j φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_neg] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_neg, Form.renameFVar_atNom] using
      RuleStep.negElim v _ j (φ.renameFVar a a') h₁'
  | negNeg j φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_neg] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_atNom] using
      RuleStep.negNeg v _ j (φ.renameFVar a a') h₁'
  | conj j φ ψ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_and] at h₁'
    rw [← hmap2]
    simpa only [Form.renameFVar_atNom] using
      RuleStep.conj v _ j (φ.renameFVar a a') (ψ.renameFVar a a') h₁'
  | negConj j φ ψ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_and] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_neg, Form.renameFVar_atNom] using
      RuleStep.negConj v _ j (φ.renameFVar a a') (ψ.renameFVar a a') h₁'
  | ex j x c φ h₁ hc =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_ex] at h₁'
    by_cases hca' : c ≠ a' ∨ c = a
    · have hfresh := notMem_branchFVars_image_renameFVar hc ha' hca'
      have hst := RuleStep.ex v _ j x (if c = a then a' else c) (φ.renameFVar a a') h₁' hfresh
      have hsub : (φ.renameFVar a a').substBVar x (.fvar (if c = a then a' else c)) =
          (φ.substBVar x (.fvar c)).renameFVar a a' := by
        rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_eq]
      simpa only [List.map_cons, List.map_nil, Set.image_singleton,
        Form.renameFVar_atNom, hsub] using hst
    · push Not at hca'
      rcases hca' with ⟨rfl, hca⟩
      have hna'C := hCs _ List.mem_cons_self
      have ha_fresh : a ∉ BranchFVars ((fun ψ ↦ Form.renameFVar a c ψ) '' B) :=
        notMem_branchFVars_image_renameFVar_self hca B
      have hst := RuleStep.ex v _ j x a (φ.renameFVar a c) h₁' ha_fresh
      have hsub1 : (φ.substBVar x (.fvar c)).renameFVar a c =
          (φ.renameFVar a c).substBVar x (.fvar c) := by
        rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_of_ne hca c]
      have hnx : x ∉ φ.freeBVars := fun hx ↦ hna'C <| mem_branchFVars_iff.mpr
        ⟨.atNom j (φ.substBVar x (.fvar c)), by simp, by
          change c ∈ (Form.atAtom (.nom j) (φ.substBVar x (.fvar c))).fvars
          rw [Form.fvars_atAtom]
          exact Form.fvar_mem_fvars_substBVar hx⟩
      have hsub2 : (φ.renameFVar a c).substBVar x (.fvar a) =
          (φ.renameFVar a c).substBVar x (.fvar c) :=
        Form.substBVar_of_notMem (.fvar a) (.fvar c) (by rwa [Form.freeBVars_renameFVar])
      simpa only [List.map_cons, List.map_nil, Set.image_singleton,
        Form.renameFVar_atNom, hsub1, ← hsub2] using hst
  | negEx j x b φ h₁ hb =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_ex] at h₁'
    have hst := RuleStep.negEx v _ j x (b.renameFVar a a') (φ.renameFVar a a') h₁' (hmemObj hb)
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_neg,
      Form.renameFVar_atNom, ← Form.substBVar_renameFVar] using hst
  | future j i φ h₁ hi =>
    have hfresh : i ∉ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_future] at h₁'
    rw [← hmap2]
    simpa only [Form.renameFVar_atNom, Form.renameFVar_future, Form.renameFVar_tenseAtom] using
      RuleStep.future v _ j i (φ.renameFVar a a') h₁' hfresh
  | negFuture j₁ j₂ φ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_future] at h₁'
    have h₂' := hmem h₂
    rw [Form.renameFVar_atNom, Form.renameFVar_future, Form.renameFVar_tenseAtom] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_neg, Form.renameFVar_atNom] using
      RuleStep.negFuture v _ j₁ j₂ (φ.renameFVar a a') h₁' h₂'
  | past j i φ h₁ hi =>
    have hfresh : i ∉ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_past] at h₁'
    rw [← hmap2]
    simpa only [Form.renameFVar_atNom, Form.renameFVar_future, Form.renameFVar_tenseAtom] using
      RuleStep.past v _ j i (φ.renameFVar a a') h₁' hfresh
  | negPast j₁ j₂ φ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_past] at h₁'
    have h₂' := hmem h₂
    rw [Form.renameFVar_atNom, Form.renameFVar_future, Form.renameFVar_tenseAtom] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_neg, Form.renameFVar_atNom] using
      RuleStep.negPast v _ j₁ j₂ (φ.renameFVar a a') h₁' h₂'
  | gl j₁ j₂ φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_atNom] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_atNom] using
      RuleStep.gl v _ j₁ j₂ (φ.renameFVar a a') h₁'
  | negGl j₁ j₂ φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_atNom] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_neg, Form.renameFVar_atNom] using
      RuleStep.negGl v _ j₁ j₂ (φ.renameFVar a a') h₁'
  | refJ j hj =>
    have hj' : j ∈ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_atNom, Form.renameFVar_tenseAtom] using RuleStep.refJ v _ j hj'
  | nomRule j₁ j₂ φ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_tenseAtom] at h₁'
    have h₂' := hmem h₂
    rw [Form.renameFVar_atNom] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_atNom] using
      RuleStep.nomRule v _ j₁ j₂ (φ.renameFVar a a') h₁' h₂'
  | bridge j₁ j₂ j₃ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_tenseAtom] at h₁'
    have h₂' := hmem h₂
    rw [Form.renameFVar_atNom, Form.renameFVar_future, Form.renameFVar_tenseAtom] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_atNom, Form.renameFVar_future, Form.renameFVar_tenseAtom] using
      RuleStep.bridge v _ j₁ j₂ j₃ h₁' h₂'
  | down j x φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_down] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_atNom, ← Form.substTVar_renameFVar] using
      RuleStep.down v _ j x (φ.renameFVar a a') h₁'
  | negDown j x φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_down] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_neg, Form.renameFVar_atNom, ← Form.substTVar_renameFVar] using
      RuleStep.negDown v _ j x (φ.renameFVar a a') h₁'
  | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_eq] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_eq] using
      RuleStep.eqRule v _ j (b₁.renameFVar a a') (b₂.renameFVar a a') h₁'
        (by rw [ObjAtom.isFreeOrCons_renameFVar]; exact hb₁)
        (by rw [ObjAtom.isFreeOrCons_renameFVar]; exact hb₂)
  | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_eq] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_neq] using
      RuleStep.negEq v _ j (b₁.renameFVar a a') (b₂.renameFVar a a') h₁'
        (by rw [ObjAtom.isFreeOrCons_renameFVar]; exact hb₁)
        (by rw [ObjAtom.isFreeOrCons_renameFVar]; exact hb₂)
  | iota1O j x y c ψ φ h₁ hc =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_lambdaIota] at h₁'
    by_cases hca' : c ≠ a' ∨ c = a
    · have hfresh := notMem_branchFVars_image_renameFVar hc ha' hca'
      have hst := RuleStep.iota1O v _ j x y (if c = a then a' else c)
        (ψ.renameFVar a a') (φ.renameFVar a a') h₁' hfresh
      have hsub1 : (φ.renameFVar a a').substBVar y (.fvar (if c = a then a' else c)) =
          (φ.substBVar y (.fvar c)).renameFVar a a' := by
        rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_eq]
      have hsub2 : (ψ.renameFVar a a').substBVar x (.fvar (if c = a then a' else c)) =
          (ψ.substBVar x (.fvar c)).renameFVar a a' := by
        rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_eq]
      rw [← hmap2]
      simpa only [Form.renameFVar_atNom, hsub1, hsub2] using hst
    · push Not at hca'
      rcases hca' with ⟨rfl, hca⟩
      have hna'C := hCs _ List.mem_cons_self
      have hny : y ∉ φ.freeBVars := fun hy ↦ hna'C <| mem_branchFVars_iff.mpr
        ⟨.atNom j (φ.substBVar y (.fvar c)), by simp, by
          change c ∈ (Form.atAtom (.nom j) (φ.substBVar y (.fvar c))).fvars
          rw [Form.fvars_atAtom]
          exact Form.fvar_mem_fvars_substBVar hy⟩
      have hnx : x ∉ ψ.freeBVars := fun hx ↦ hna'C <| mem_branchFVars_iff.mpr
        ⟨.atNom j (ψ.substBVar x (.fvar c)), by simp, by
          change c ∈ (Form.atAtom (.nom j) (ψ.substBVar x (.fvar c))).fvars
          rw [Form.fvars_atAtom]
          exact Form.fvar_mem_fvars_substBVar hx⟩
      have ha_fresh : a ∉ BranchFVars ((fun χ ↦ Form.renameFVar a c χ) '' B) :=
        notMem_branchFVars_image_renameFVar_self hca B
      have hst := RuleStep.iota1O v _ j x y a (ψ.renameFVar a c) (φ.renameFVar a c) h₁' ha_fresh
      have hsub1 : (φ.substBVar y (.fvar c)).renameFVar a c =
          (φ.renameFVar a c).substBVar y (.fvar c) := by
        rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_of_ne hca c]
      have hsub2 : (ψ.substBVar x (.fvar c)).renameFVar a c =
          (ψ.renameFVar a c).substBVar x (.fvar c) := by
        rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_of_ne hca c]
      have hsub1' : (φ.renameFVar a c).substBVar y (.fvar a) =
          (φ.renameFVar a c).substBVar y (.fvar c) :=
        Form.substBVar_of_notMem (.fvar a) (.fvar c) (by rwa [Form.freeBVars_renameFVar])
      have hsub2' : (ψ.renameFVar a c).substBVar x (.fvar a) =
          (ψ.renameFVar a c).substBVar x (.fvar c) :=
        Form.substBVar_of_notMem (.fvar a) (.fvar c) (by rwa [Form.freeBVars_renameFVar])
      rw [← hmap2]
      simpa only [Form.renameFVar_atNom, hsub1, hsub2, ← hsub1', ← hsub2'] using hst
  | iota2O j x y b₁ b₂ ψ φ hv h₁ h₂ hb₁ h₃ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_lambdaIota] at h₁'
    have h₂' := hmem h₂
    rw [Form.renameFVar_atNom, Form.substBVar_renameFVar] at h₂'
    have h₃' := hmem h₃
    rw [Form.renameFVar_atNom, Form.substBVar_renameFVar] at h₃'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_eq] using
      RuleStep.iota2O v _ j x y (b₁.renameFVar a a') (b₂.renameFVar a a')
        (ψ.renameFVar a a') (φ.renameFVar a a') hv h₁' h₂' (hmemObj hb₁) h₃' (hmemObj hb₂)
  | iota2OPrime j x y b₁ b₂ ψ φ hv h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_lambdaIota] at h₁'
    have hst := RuleStep.iota2OPrime v _ j x y (b₁.renameFVar a a') (b₂.renameFVar a a')
      (ψ.renameFVar a a') (φ.renameFVar a a') hv h₁' (hmemObj hb₁) (hmemObj hb₂)
    rw [← hmap3]
    simpa only [Set.image_singleton, Form.renameFVar_neg, Form.renameFVar_atNom,
      Form.renameFVar_eq, ← Form.substBVar_renameFVar] using hst
  | negIotaO j x y c b ψ φ h₁ hb hc =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_lambdaIota] at h₁'
    have hna'C := hCs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hca' : c ≠ a' ∨ c = a := by
      by_cases hca : c = a
      · exact .inr hca
      · refine .inl fun hce ↦ hna'C ?_
        subst hce
        exact mem_branchFVars_iff.mpr ⟨.neq (.fvar c) b, by simp, by simp⟩
    have hfresh := notMem_branchFVars_image_renameFVar hc ha' hca'
    have hst := RuleStep.negIotaO v _ j x y (if c = a then a' else c) (b.renameFVar a a')
      (ψ.renameFVar a a') (φ.renameFVar a a') h₁' (hmemObj hb) hfresh
    have hsub1 : (ψ.renameFVar a a').substBVar x (b.renameFVar a a') =
        (ψ.substBVar x b).renameFVar a a' := (Form.substBVar_renameFVar a a' x b ψ).symm
    have hsub2 : (φ.renameFVar a a').substBVar y (b.renameFVar a a') =
        (φ.substBVar y b).renameFVar a a' := (Form.substBVar_renameFVar a a' y b φ).symm
    have hsub3 : (φ.renameFVar a a').substBVar y (.fvar (if c = a then a' else c)) =
        (φ.substBVar y (.fvar c)).renameFVar a a' := by
      rw [Form.substBVar_renameFVar, ObjAtom.renameFVar_fvar_eq]
    rw [← hmap3]
    simpa only [Set.image_singleton, Set.image_insert_eq, Form.renameFVar_neg,
      Form.renameFVar_atNom, Form.renameFVar_neq, ObjAtom.renameFVar_fvar_eq,
      hsub1, hsub2, hsub3] using hst
  | iota1T j x φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_tenseIota] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_atNom, ← Form.substTVar_renameFVar] using
      RuleStep.iota1T v _ j x (φ.renameFVar a a') h₁'
  | iota2T j₁ j₂ x φ hv h₁ h₂ hj₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_tenseIota] at h₁'
    have h₂' := hmem h₂
    rw [Form.renameFVar_atNom, Form.substTVar_renameFVar] at h₂'
    have hj₂' : j₂ ∈ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.renameFVar_atNom, Form.renameFVar_tenseAtom] using
      RuleStep.iota2T v _ j₁ j₂ x (φ.renameFVar a a') hv h₁' h₂' hj₂'
  | iota2TPrime j₁ j₂ x φ hv h₁ hj₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_tenseIota] at h₁'
    have hj₂' : j₂ ∈ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_neg,
      Form.renameFVar_atNom, Form.renameFVar_tenseAtom, ← Form.substTVar_renameFVar] using
      RuleStep.iota2TPrime v _ j₁ j₂ x (φ.renameFVar a a') hv h₁' hj₂'
  | negIotaT j i x φ h₁ hi =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_tenseIota] at h₁'
    have hfresh : i ∉ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Set.image_insert_eq,
      Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_tenseAtom,
      ← Form.substTVar_renameFVar] using
      RuleStep.negIotaT v _ j i x (φ.renameFVar a a') h₁' hfresh
  | atIotaT j i x φ ψ h₁ hi =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_atIota] at h₁'
    have hfresh : i ∉ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    rw [← hmap2]
    simpa only [Form.renameFVar_atNom, Form.renameFVar_tenseIota] using
      RuleStep.atIotaT v _ j i x (φ.renameFVar a a') (ψ.renameFVar a a') h₁' hfresh
  | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_atIota] at h₁'
    have hj₂' : j₂ ∈ BranchNoms ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) := by
      rwa [branchNoms_image_renameFVar]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_neg,
      Form.renameFVar_atNom, Form.renameFVar_tenseIota] using
      RuleStep.negAtIotaT v _ j₁ j₂ x (φ.renameFVar a a') (ψ.renameFVar a a') h₁' hj₂'
  | lambdaRule j x b ψ h₁ hb =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_atNom, Form.renameFVar_lambdaAtom] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_atNom,
      ← Form.substBVar_renameFVar] using
      RuleStep.lambdaRule v _ j x (b.renameFVar a a') (ψ.renameFVar a a') h₁' (hmemObj hb)
  | negLambda j x b ψ h₁ hb =>
    have h₁' := hmem h₁
    rw [Form.renameFVar_neg, Form.renameFVar_atNom, Form.renameFVar_lambdaAtom] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_neg,
      Form.renameFVar_atNom, ← Form.substBVar_renameFVar] using
      RuleStep.negLambda v _ j x (b.renameFVar a a') (ψ.renameFVar a a') h₁' (hmemObj hb)
  | refObj b hb =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_eq] using
      RuleStep.refObj v _ (b.renameFVar a a') (hmemObj hb)
  | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
    have h₂' := hmem h₂
    rw [Form.renameFVar_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton] using
      RuleStep.replRule v _ (b₁.renameFVar a a') (b₂.renameFVar a a')
        (φ.renameFVar a a') (φ'.renameFVar a a') (hmem h₁) h₂'
        (hmemObj hb₁) (hmemObj hb₂) (hrepl.renameFVar a a')
  | ned c hc =>
    have hna'C := hCs _ List.mem_cons_self
    have hca' : c ≠ a' ∨ c = a := by
      by_cases hca : c = a
      · exact .inr hca
      · refine .inl fun hce ↦ hna'C ?_
        subst hce
        exact mem_branchFVars_iff.mpr ⟨.eq (.fvar c) (.fvar c), by simp, by simp⟩
    have hfresh := notMem_branchFVars_image_renameFVar hc ha' hca'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_eq,
      ObjAtom.renameFVar_fvar_eq] using RuleStep.ned v _ (if c = a then a' else c) hfresh
  | cut φ hv =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.renameFVar_neg] using
      RuleStep.cut v ((fun ψ ↦ Form.renameFVar a a' ψ) '' B) (φ.renameFVar a a') hv

private lemma ruleStep_fvar_swap_fresh {v : CalculusVariant} (a' c : ℕ)
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) (ha' : a' ∉ BranchFVars B) (hcB : c ∉ BranchFVars B)
    (hcC : ∀ C ∈ cs, c ∉ BranchFVars C) :
    RuleStep v B (cs.map (fun C ↦ (fun φ ↦ Form.renameFVar a' c φ) '' C)) := by
  have hst := ruleStep_fvar_all_nonclash a' c h hcB hcC
  rwa [set_image_renameFVar_eq_self c ha'] at hst

lemma closedTabDepth_renameFVar_aux :
    ∀ (n : ℕ) {v : CalculusVariant} (a a' : ℕ) {B : Set (Form Pred Cons Nom)},
      ClosedTabDepth v n B → (BranchFVars B).Finite → a' ∉ BranchFVars B →
      ClosedTabDepth v n ((fun φ ↦ Form.renameFVar a a' φ) '' B)
  | n, v, a, a', B, .closed _ _ hbot, _, _ =>
    .closed n _ ⟨.bot, hbot, Form.renameFVar_bot a a'⟩
  | n + 1, v, a, a', B, .step _ _ cs hstep hsub, hFin, ha' => by
    classical
    have hcs_fin : ∀ C ∈ cs, C.Finite := fun C hC ↦ by
      cases hstep <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hC <;>
        first
        | (subst hC; first
            | exact Set.finite_singleton _
            | exact Set.Finite.insert _ (Set.finite_singleton _))
        | (rcases hC with rfl | rfl <;> first
            | exact Set.finite_singleton _
            | exact Set.Finite.insert _ (Set.finite_singleton _))
        | (rcases hC with rfl | rfl | rfl <;> first
            | exact Set.finite_singleton _
            | exact Set.Finite.insert _ (Set.finite_singleton _))
    have hfinCs : (⋃ C ∈ cs, BranchFVars C).Finite :=
      Set.Finite.biUnion cs.finite_toSet fun C hC ↦ finite_branchFVars_of_finite (hcs_fin C hC)
    have hfinU (C : Set (Form Pred Cons Nom)) (hC : C ∈ cs) : (BranchFVars (B ∪ C)).Finite := by
      rw [branchFVars_union]
      exact hFin.union (finite_branchFVars_of_finite (hcs_fin C hC))
    by_cases havoid : ∀ C ∈ cs, a' ∉ BranchFVars C
    · refine .step n _ _ (ruleStep_fvar_all_nonclash a a' hstep ha' havoid) ?_
      intro D hD
      rw [List.mem_map] at hD
      rcases hD with ⟨C, hC, rfl⟩
      rw [← Set.image_union]
      have ha'BC : a' ∉ BranchFVars (B ∪ C) := fun hm ↦ by
        rw [branchFVars_union] at hm
        rcases hm with hm | hm
        · exact ha' hm
        · exact havoid C hC hm
      exact closedTabDepth_renameFVar_aux n a a' (hsub C hC) (hfinU C hC) ha'BC
    · have hEx : ∃ c : ℕ, c ∉ insert a (insert a' (BranchFVars B ∪ ⋃ C ∈ cs, BranchFVars C)) :=
        (((hFin.union hfinCs).insert a').insert a).exists_notMem
      rcases hEx with ⟨c, hc⟩
      have hcB : c ∉ BranchFVars B := fun hm ↦ hc (by simp [hm])
      have hcC : ∀ C ∈ cs, c ∉ BranchFVars C := fun C hC hm ↦
        hc (by simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]; right; right; right
               exact ⟨C, hC, hm⟩)
      have hca' : c ≠ a' := fun h ↦ hc (by simp [h])
      let cs' := cs.map (fun C ↦ (fun φ ↦ Form.renameFVar a' c φ) '' C)
      have hstep' : RuleStep v B cs' := ruleStep_fvar_swap_fresh a' c hstep ha' hcB hcC
      have havoid' : ∀ C' ∈ cs', a' ∉ BranchFVars C' := by
        intro C' hC'
        rw [List.mem_map] at hC'
        rcases hC' with ⟨C, _, rfl⟩
        exact notMem_branchFVars_image_renameFVar_self hca' C
      have hsub' : ∀ C' ∈ cs', ClosedTabDepth v n (B ∪ C') := by
        intro C' hC'
        rw [List.mem_map] at hC'
        rcases hC' with ⟨C, hC, rfl⟩
        have hcBC : c ∉ BranchFVars (B ∪ C) := fun hm ↦ by
          rw [branchFVars_union] at hm
          rcases hm with hm | hm
          · exact hcB hm
          · exact hcC C hC hm
        have hren := closedTabDepth_renameFVar_aux n a' c (hsub C hC) (hfinU C hC) hcBC
        rw [Set.image_union, set_image_renameFVar_eq_self c ha'] at hren
        exact hren
      refine .step n _ _ (ruleStep_fvar_all_nonclash a a' hstep' ha' havoid') ?_
      intro D hD
      rw [List.mem_map] at hD
      rcases hD with ⟨C', hC', rfl⟩
      rw [← Set.image_union]
      have ha'BC' : a' ∉ BranchFVars (B ∪ C') := fun hm ↦ by
        rw [branchFVars_union] at hm
        rcases hm with hm | hm
        · exact ha' hm
        · exact havoid' C' hC' hm
      have hfin' : (BranchFVars (B ∪ C')).Finite := by
        rcases List.mem_map.mp hC' with ⟨C, hC, rfl⟩
        have hBFC : (BranchFVars ((fun φ ↦ Form.renameFVar a' c φ) '' C)).Finite := by
          have hsubC : BranchFVars ((fun φ ↦ Form.renameFVar a' c φ) '' C) ⊆
              insert c (BranchFVars C \ {a'}) := branchFVars_image_renameFVar_subset a' c C
          exact ((hfinCs.subset (Set.subset_iUnion₂ C hC)).sdiff.insert c).subset hsubC
        rw [branchFVars_union]; exact hFin.union hBFC
      exact closedTabDepth_renameFVar_aux n a a' (hsub' C' hC') hfin' ha'BC'

/-- Alpha-renaming a free object variable `a` to any fresh variable `a' ∉ BranchFVars B` preserves
closed tableaux whenever `BranchFVars B` is finite. -/
theorem ClosedTab.renameFVar {v : CalculusVariant} (a a' : ℕ)
    {B : Set (Form Pred Cons Nom)} (h : ClosedTab v B)
    (hFin : (BranchFVars B).Finite) (ha' : a' ∉ BranchFVars B) :
    ClosedTab v ((fun φ ↦ Form.renameFVar a a' φ) '' B) := by
  rcases closedTab_to_closedTabDepth h with ⟨n, hn⟩
  exact closedTabDepth_to_closedTab (closedTabDepth_renameFVar_aux n a a' hn hFin ha')

end AlphaRenaming

end Papers.arxiv_2412_01484
