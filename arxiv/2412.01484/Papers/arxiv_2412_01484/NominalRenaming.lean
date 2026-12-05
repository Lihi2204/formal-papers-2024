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

public import Papers.arxiv_2412_01484.AlphaRenaming

import Mathlib.Data.Set.Finite.Lattice

/-!
# Nominal Alpha-Renaming and Branch Weakening for Closed Tableaux

This module proves nominal alpha-renaming (`ClosedTab.substNom`) and branch monotonicity/weakening
(`ClosedTab.mono`) for closed tableaux over branches with finitely many free object variables and
finitely many nominals.

## Main declarations

- `Papers.arxiv_2412_01484.Form.nom_mem_noms_substTVar`: nominal insertion under tense-variable
  substitution.
- `Papers.arxiv_2412_01484.ClosedTab.substNom`: fresh nominal alpha-renaming for closed tableaux.
- `Papers.arxiv_2412_01484.ClosedTab.mono`: branch weakening for closed tableaux (requires an
  infinite supply of nominals `Infinite Nom` to avoid fresh-nominal collisions).

## Source correspondence

- `main.tex`: nominal hygiene and branch monotonicity for derived tableau rules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

section NominalRenamingAndWeakening

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

lemma Form.nom_mem_noms_substTVar (x : ℕ) (k : Nom) (φ : Form Pred Cons Nom)
    (hx : x ∈ φ.freeTVars) : k ∈ (φ.substTVar x (.nom k)).noms := by
  have hAt : ∀ a : TenseAtom Nom, x ∈ a.tvarSet → k ∈ (a.substTVar x (.nom k)).nomSet := by
    intro a ha; cases a with
    | nom _ => simp at ha
    | tvar y =>
      simp only [TenseAtom.tvarSet_tvar, Set.mem_singleton_iff] at ha
      subst ha; simp
  induction φ with
  | bot | pred _ _ | eq _ _ => simp at hx
  | tenseAtom a =>
    rw [Form.freeTVars_tenseAtom] at hx
    rw [Form.substTVar_tenseAtom, Form.noms_tenseAtom]
    exact hAt a hx
  | tenseIota y _ ih =>
    simp only [Form.freeTVars_tenseIota, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    have hne : y ≠ x := Ne.symm hx.2
    simp only [Form.substTVar_tenseIota, hne, ↓reduceIte, Form.noms_tenseIota]
    exact ih hx.1
  | down y _ ih =>
    simp only [Form.freeTVars_down, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    have hne : y ≠ x := Ne.symm hx.2
    simp only [Form.substTVar_down, hne, ↓reduceIte, Form.noms_down]
    exact ih hx.1
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih =>
    simp only [Form.freeTVars_neg, Form.freeTVars_future, Form.freeTVars_past, Form.freeTVars_ex,
      Form.freeTVars_lambdaAtom] at hx
    simp only [Form.substTVar_neg, Form.substTVar_future, Form.substTVar_past, Form.substTVar_ex,
      Form.substTVar_lambdaAtom, Form.noms_neg, Form.noms_future, Form.noms_past, Form.noms_ex,
      Form.noms_lambdaAtom]
    exact ih hx
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ =>
    simp only [Form.freeTVars_and, Form.freeTVars_lambdaIota, Set.mem_union] at hx
    simp only [Form.substTVar_and, Form.substTVar_lambdaIota, Form.noms_and,
      Form.noms_lambdaIota, Set.mem_union]
    rcases hx with h1 | h2
    · exact .inl (ih₁ h1)
    · exact .inr (ih₂ h2)
  | atAtom a _ ih =>
    simp only [Form.freeTVars_atAtom, Set.mem_union] at hx
    simp only [Form.substTVar_atAtom, Form.noms_atAtom, Set.mem_union]
    rcases hx with h1 | h2
    · exact .inl (hAt a h1)
    · exact .inr (ih h2)
  | atIota y _ _ ih₁ ih₂ =>
    simp only [Form.freeTVars_atIota, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff] at hx
    simp only [Form.substTVar_atIota, Form.noms_atIota, Set.mem_union]
    rcases hx with ⟨h1, hne⟩ | h2
    · have hy : y ≠ x := Ne.symm hne
      simp only [hy, ↓reduceIte]
      exact .inl (ih₁ h1)
    · exact .inr (ih₂ h2)

lemma ruleStep_finite_conclusions {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
    {cs : List (Set (Form Pred Cons Nom))} (h : RuleStep v B cs) :
    ∀ C ∈ cs, C.Finite := fun C hC ↦ by
  cases h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hC <;>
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

private lemma TenseAtom.substNom_nom_eq [DecidableEq Nom] (i i' k : Nom) :
    (TenseAtom.nom k).substNom i (.nom i') = .nom (if k = i then i' else k) := by
  by_cases hk : k = i <;> simp [hk]

private lemma ruleStep_nom_all_nonclash [DecidableEq Nom] {v : CalculusVariant} (i i' : Nom)
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) (hi' : i' ∉ BranchNoms B)
    (hCs : ∀ C ∈ cs, i' ∉ BranchNoms C) :
    RuleStep v ((fun φ ↦ Form.substNom i (.nom i') φ) '' B)
      (cs.map (fun C ↦ (fun φ ↦ Form.substNom i (.nom i') φ) '' C)) := by
  have hmem {φ : Form Pred Cons Nom} (hφ : φ ∈ B) :
      φ.substNom i (.nom i') ∈ (fun ψ ↦ Form.substNom i (.nom i') ψ) '' B := ⟨φ, hφ, rfl⟩
  have hmemObj {b : ObjAtom Cons} (hb : b ∈ BranchObjAtoms B) :
      b ∈ BranchObjAtoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) := by
    rwa [branchObjAtoms_image_substNom]
  have hmemNom {j : Nom} (hj : j ∈ BranchNoms B) :
      (if j = i then i' else j) ∈ BranchNoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) :=
    mem_branchNoms_image_substNom i i' j B hj
  have hmap2 (φ₁ φ₂ : Form Pred Cons Nom) :
      [{φ₁.substNom i (.nom i'), φ₂.substNom i (.nom i')}] =
        [{φ₁, φ₂}].map (fun C ↦ (fun ψ ↦ Form.substNom i (.nom i') ψ) '' C) := by
    simp only [List.map_cons, List.map_nil, Set.image_insert_eq, Set.image_singleton]
  have hmap3 (C₁ C₂ C₃ : Set (Form Pred Cons Nom)) :
      [(fun ψ ↦ Form.substNom i (.nom i') ψ) '' C₁,
       (fun ψ ↦ Form.substNom i (.nom i') ψ) '' C₂,
       (fun ψ ↦ Form.substNom i (.nom i') ψ) '' C₃] =
        [C₁, C₂, C₃].map (fun C ↦ (fun ψ ↦ Form.substNom i (.nom i') ψ) '' C) := by
    simp only [List.map_cons, List.map_nil]
  cases h with
  | close φ h₁ h₂ =>
    have h₁' := hmem h₁
    have h₂' := hmem h₂
    rw [Form.substNom_neg] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_bot] using
      RuleStep.close v _ (φ.substNom i (.nom i')) h₁' h₂'
  | closeAt j hat h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_bot] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_bot] using
      RuleStep.closeAt v _ (if j = i then i' else j) hat h₁'
  | negElim j φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_neg] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.negElim v _ (if j = i then i' else j) (φ.substNom i (.nom i')) h₁'
  | negNeg j φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_neg] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.negNeg v _ (if j = i then i' else j) (φ.substNom i (.nom i')) h₁'
  | conj j φ ψ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_and] at h₁'
    rw [← hmap2]
    simpa only [Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.conj v _ (if j = i then i' else j) (φ.substNom i (.nom i'))
        (ψ.substNom i (.nom i')) h₁'
  | negConj j φ ψ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_and] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.negConj v _ (if j = i then i' else j) (φ.substNom i (.nom i'))
        (ψ.substNom i (.nom i')) h₁'
  | ex j x c φ h₁ hc =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_ex] at h₁'
    have hfresh : c ∉ BranchFVars ((fun ψ ↦ Form.substNom i (.nom i') ψ) '' B) := by
      rwa [branchFVars_image_substNom]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq, ← Form.substBVar_substNom] using
      RuleStep.ex v _ (if j = i then i' else j) x c (φ.substNom i (.nom i')) h₁' hfresh
  | negEx j x b φ h₁ hb =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_ex] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      ← Form.substBVar_substNom] using
      RuleStep.negEx v _ (if j = i then i' else j) x b (φ.substNom i (.nom i')) h₁' (hmemObj hb)
  | future j k φ h₁ hk =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_future] at h₁'
    by_cases hki' : k ≠ i' ∨ k = i
    · have hfresh := notMem_branchNoms_image_substNom hk hi' hki'
      rw [← hmap2]
      simpa only [Form.substNom_atAtom, Form.substNom_future, Form.substNom_tenseAtom,
        TenseAtom.substNom_nom_eq] using
        RuleStep.future v _ (if j = i then i' else j) (if k = i then i' else k)
          (φ.substNom i (.nom i')) h₁' hfresh
    · push Not at hki'
      rcases hki' with ⟨rfl, hki⟩
      have hni'C := hCs _ List.mem_cons_self
      exact absurd (mem_branchNoms_iff.mpr
        ⟨.atNom j (.future (.tenseAtom (.nom k))), by simp, by simp⟩) hni'C
  | negFuture j₁ j₂ φ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_future] at h₁'
    have h₂' := hmem h₂
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_future,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.negFuture v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂)
        (φ.substNom i (.nom i')) h₁' h₂'
  | past j k φ h₁ hk =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_past] at h₁'
    by_cases hki' : k ≠ i' ∨ k = i
    · have hfresh := notMem_branchNoms_image_substNom hk hi' hki'
      rw [← hmap2]
      simpa only [Form.substNom_atAtom, Form.substNom_future, Form.substNom_tenseAtom,
        TenseAtom.substNom_nom_eq] using
        RuleStep.past v _ (if j = i then i' else j) (if k = i then i' else k)
          (φ.substNom i (.nom i')) h₁' hfresh
    · push Not at hki'
      rcases hki' with ⟨rfl, hki⟩
      have hni'C := hCs _ List.mem_cons_self
      exact absurd (mem_branchNoms_iff.mpr
        ⟨.atNom k (.future (.tenseAtom (.nom j))), by simp, by simp⟩) hni'C
  | negPast j₁ j₂ φ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_past] at h₁'
    have h₂' := hmem h₂
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_future,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.negPast v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂)
        (φ.substNom i (.nom i')) h₁' h₂'
  | gl j₁ j₂ φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.gl v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂)
        (φ.substNom i (.nom i')) h₁'
  | negGl j₁ j₂ φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.negGl v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂)
        (φ.substNom i (.nom i')) h₁'
  | refJ j hj =>
    have hst := RuleStep.refJ v _ (if j = i then i' else j) (hmemNom hj)
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_atAtom,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] using hst
  | nomRule j₁ j₂ φ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] at h₁'
    have h₂' := hmem h₂
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.nomRule v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂)
        (φ.substNom i (.nom i')) h₁' h₂'
  | bridge j₁ j₂ j₃ h₁ h₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] at h₁'
    have h₂' := hmem h₂
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_future,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_atAtom,
      Form.substNom_future, Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.bridge v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂)
        (if j₃ = i then i' else j₃) h₁' h₂'
  | down j x φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_down] at h₁'
    have hsub : (φ.substNom i (.nom i')).substTVar x (.nom (if j = i then i' else j)) =
        (φ.substTVar x (.nom j)).substNom i (.nom i') := by
      rw [Form.substTVar_substNom, TenseAtom.substNom_nom_eq]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq, hsub] using
      RuleStep.down v _ (if j = i then i' else j) x (φ.substNom i (.nom i')) h₁'
  | negDown j x φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_down] at h₁'
    have hsub : (φ.substNom i (.nom i')).substTVar x (.nom (if j = i then i' else j)) =
        (φ.substTVar x (.nom j)).substNom i (.nom i') := by
      rw [Form.substTVar_substNom, TenseAtom.substNom_nom_eq]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq, hsub] using
      RuleStep.negDown v _ (if j = i then i' else j) x (φ.substNom i (.nom i')) h₁'
  | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_eq] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_eq] using
      RuleStep.eqRule v _ (if j = i then i' else j) b₁ b₂ h₁' hb₁ hb₂
  | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_eq] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_neq] using
      RuleStep.negEq v _ (if j = i then i' else j) b₁ b₂ h₁' hb₁ hb₂
  | iota1O j x y c ψ φ h₁ hc =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_lambdaIota] at h₁'
    have hfresh : c ∉ BranchFVars ((fun ψ ↦ Form.substNom i (.nom i') ψ) '' B) := by
      rwa [branchFVars_image_substNom]
    rw [← hmap2]
    simpa only [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, ← Form.substBVar_substNom] using
      RuleStep.iota1O v _ (if j = i then i' else j) x y c (ψ.substNom i (.nom i'))
        (φ.substNom i (.nom i')) h₁' hfresh
  | iota2O j x y b₁ b₂ ψ φ hv h₁ h₂ hb₁ h₃ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_lambdaIota] at h₁'
    have h₂' := hmem h₂
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substBVar_substNom] at h₂'
    have h₃' := hmem h₃
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substBVar_substNom] at h₃'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_eq] using
      RuleStep.iota2O v _ (if j = i then i' else j) x y b₁ b₂ (ψ.substNom i (.nom i'))
        (φ.substNom i (.nom i')) hv h₁' h₂' (hmemObj hb₁) h₃' (hmemObj hb₂)
  | iota2OPrime j x y b₁ b₂ ψ φ hv h₁ hb₁ hb₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_lambdaIota] at h₁'
    have hst := RuleStep.iota2OPrime v _ (if j = i then i' else j) x y b₁ b₂
      (ψ.substNom i (.nom i')) (φ.substNom i (.nom i')) hv h₁' (hmemObj hb₁) (hmemObj hb₂)
    rw [← hmap3]
    simpa only [Set.image_singleton, Form.substNom_neg, Form.substNom_atAtom,
      TenseAtom.substNom_nom_eq, Form.substNom_eq, ← Form.substBVar_substNom] using hst
  | negIotaO j x y c b ψ φ h₁ hb hc =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_lambdaIota] at h₁'
    have hfresh : c ∉ BranchFVars ((fun ψ ↦ Form.substNom i (.nom i') ψ) '' B) := by
      rwa [branchFVars_image_substNom]
    have hst := RuleStep.negIotaO v _ (if j = i then i' else j) x y c b
      (ψ.substNom i (.nom i')) (φ.substNom i (.nom i')) h₁' (hmemObj hb) hfresh
    rw [← hmap3]
    simpa only [Set.image_singleton, Set.image_insert_eq, Form.substNom_neg, Form.substNom_atAtom,
      TenseAtom.substNom_nom_eq, Form.substNom_neq, ← Form.substBVar_substNom] using hst
  | iota1T j x φ h₁ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_tenseIota] at h₁'
    have hsub : (φ.substNom i (.nom i')).substTVar x (.nom (if j = i then i' else j)) =
        (φ.substTVar x (.nom j)).substNom i (.nom i') := by
      rw [Form.substTVar_substNom, TenseAtom.substNom_nom_eq]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq, hsub] using
      RuleStep.iota1T v _ (if j = i then i' else j) x (φ.substNom i (.nom i')) h₁'
  | iota2T j₁ j₂ x φ hv h₁ h₂ hj₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_tenseIota] at h₁'
    have h₂' := hmem h₂
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substTVar_substNom, TenseAtom.substNom_nom_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_atAtom,
      Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq] using
      RuleStep.iota2T v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂) x
        (φ.substNom i (.nom i')) hv h₁' h₂' (hmemNom hj₂)
  | iota2TPrime j₁ j₂ x φ hv h₁ hj₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_tenseIota] at h₁'
    have hsub : (φ.substNom i (.nom i')).substTVar x (.nom (if j₂ = i then i' else j₂)) =
        (φ.substTVar x (.nom j₂)).substNom i (.nom i') := by
      rw [Form.substTVar_substNom, TenseAtom.substNom_nom_eq]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_neg,
      Form.substNom_atAtom, Form.substNom_tenseAtom, TenseAtom.substNom_nom_eq, hsub] using
      RuleStep.iota2TPrime v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂) x
        (φ.substNom i (.nom i')) hv h₁' (hmemNom hj₂)
  | negIotaT j k x φ h₁ hk =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_tenseIota] at h₁'
    by_cases hki' : k ≠ i' ∨ k = i
    · have hfresh := notMem_branchNoms_image_substNom hk hi' hki'
      have hsub1 : (φ.substNom i (.nom i')).substTVar x (.nom (if j = i then i' else j)) =
          (φ.substTVar x (.nom j)).substNom i (.nom i') := by
        rw [Form.substTVar_substNom, TenseAtom.substNom_nom_eq]
      have hsub2 : (φ.substNom i (.nom i')).substTVar x (.nom (if k = i then i' else k)) =
          (φ.substTVar x (.nom k)).substNom i (.nom i') := by
        rw [Form.substTVar_substNom, TenseAtom.substNom_nom_eq]
      simpa only [List.map_cons, List.map_nil, Set.image_singleton, Set.image_insert_eq,
        Form.substNom_neg, Form.substNom_atAtom, Form.substNom_tenseAtom,
        TenseAtom.substNom_nom_eq, hsub1, hsub2] using
        RuleStep.negIotaT v _ (if j = i then i' else j) (if k = i then i' else k) x
          (φ.substNom i (.nom i')) h₁' hfresh
    · push Not at hki'
      rcases hki' with ⟨rfl, hki⟩
      have hni'C := hCs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact absurd (mem_branchNoms_iff.mpr
        ⟨.neg (.atNom j (.tenseAtom (.nom k))), by simp, by simp⟩) hni'C
  | atIotaT j k x φ ψ h₁ hk =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_atIota] at h₁'
    by_cases hki' : k ≠ i' ∨ k = i
    · have hfresh := notMem_branchNoms_image_substNom hk hi' hki'
      rw [← hmap2]
      simpa only [Form.substNom_atAtom, Form.substNom_tenseIota, TenseAtom.substNom_nom_eq] using
        RuleStep.atIotaT v _ (if j = i then i' else j) (if k = i then i' else k) x
          (φ.substNom i (.nom i')) (ψ.substNom i (.nom i')) h₁' hfresh
    · push Not at hki'
      rcases hki' with ⟨rfl, hki⟩
      have hni'C := hCs _ List.mem_cons_self
      exact absurd (mem_branchNoms_iff.mpr ⟨.atNom k (.tenseIota x φ), by simp, by simp⟩) hni'C
  | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_atIota] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_neg,
      Form.substNom_atAtom, Form.substNom_tenseIota, TenseAtom.substNom_nom_eq] using
      RuleStep.negAtIotaT v _ (if j₁ = i then i' else j₁) (if j₂ = i then i' else j₂) x
        (φ.substNom i (.nom i')) (ψ.substNom i (.nom i')) h₁' (hmemNom hj₂)
  | lambdaRule j x b ψ h₁ hb =>
    have h₁' := hmem h₁
    rw [Form.substNom_atAtom, TenseAtom.substNom_nom_eq, Form.substNom_lambdaAtom] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_atAtom,
      TenseAtom.substNom_nom_eq, ← Form.substBVar_substNom] using
      RuleStep.lambdaRule v _ (if j = i then i' else j) x b (ψ.substNom i (.nom i'))
        h₁' (hmemObj hb)
  | negLambda j x b ψ h₁ hb =>
    have h₁' := hmem h₁
    rw [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_eq,
      Form.substNom_lambdaAtom] at h₁'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_neg,
      Form.substNom_atAtom, TenseAtom.substNom_nom_eq, ← Form.substBVar_substNom] using
      RuleStep.negLambda v _ (if j = i then i' else j) x b (ψ.substNom i (.nom i'))
        h₁' (hmemObj hb)
  | refObj b hb =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_eq] using
      RuleStep.refObj v _ b (hmemObj hb)
  | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
    have h₂' := hmem h₂
    rw [Form.substNom_eq] at h₂'
    simpa only [List.map_cons, List.map_nil, Set.image_singleton] using
      RuleStep.replRule v _ b₁ b₂ (φ.substNom i (.nom i')) (φ'.substNom i (.nom i'))
        (hmem h₁) h₂' (hmemObj hb₁) (hmemObj hb₂) (hrepl.substNom i i')
  | ned a ha =>
    have hfresh : a ∉ BranchFVars ((fun ψ ↦ Form.substNom i (.nom i') ψ) '' B) := by
      rwa [branchFVars_image_substNom]
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_eq] using
      RuleStep.ned v _ a hfresh
  | cut φ hv =>
    simpa only [List.map_cons, List.map_nil, Set.image_singleton, Form.substNom_neg] using
      RuleStep.cut v ((fun ψ ↦ Form.substNom i (.nom i') ψ) '' B) (φ.substNom i (.nom i')) hv

private lemma ruleStep_nom_swap_fresh [DecidableEq Nom] {v : CalculusVariant} (i' k : Nom)
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) (hi' : i' ∉ BranchNoms B) (hkB : k ∉ BranchNoms B)
    (hkC : ∀ C ∈ cs, k ∉ BranchNoms C) :
    RuleStep v B (cs.map (fun C ↦ (fun φ ↦ Form.substNom i' (.nom k) φ) '' C)) := by
  have hst := ruleStep_nom_all_nonclash i' k h hkB hkC
  rwa [set_image_substNom_eq_self k hi'] at hst

private lemma closedTabDepth_substNom_aux [DecidableEq Nom] [Infinite Nom] :
    ∀ (n : ℕ) {v : CalculusVariant} (i i' : Nom) {B : Set (Form Pred Cons Nom)},
      ClosedTabDepth v n B → (BranchNoms B).Finite → i' ∉ BranchNoms B →
      ClosedTabDepth v n ((fun φ ↦ Form.substNom i (.nom i') φ) '' B)
  | n, v, i, i', B, .closed _ _ hbot, _, _ =>
    .closed n _ ⟨.bot, hbot, Form.substNom_bot (.nom i') i⟩
  | n + 1, v, i, i', B, .step _ _ cs hstep hsub, hFin, hi' => by
    have hcs_fin := ruleStep_finite_conclusions hstep
    have hfinCs : (⋃ C ∈ cs, BranchNoms C).Finite :=
      Set.Finite.biUnion cs.finite_toSet fun C hC ↦ finite_branchNoms_of_finite (hcs_fin C hC)
    have hfinU (C : Set (Form Pred Cons Nom)) (hC : C ∈ cs) : (BranchNoms (B ∪ C)).Finite := by
      rw [branchNoms_union]
      exact hFin.union (finite_branchNoms_of_finite (hcs_fin C hC))
    by_cases havoid : ∀ C ∈ cs, i' ∉ BranchNoms C
    · refine .step n _ _ (ruleStep_nom_all_nonclash i i' hstep hi' havoid) ?_
      intro D hD
      rw [List.mem_map] at hD
      rcases hD with ⟨C, hC, rfl⟩
      rw [← Set.image_union]
      have hi'BC : i' ∉ BranchNoms (B ∪ C) := fun hm ↦ by
        rw [branchNoms_union] at hm
        rcases hm with hm | hm
        · exact hi' hm
        · exact havoid C hC hm
      exact closedTabDepth_substNom_aux n i i' (hsub C hC) (hfinU C hC) hi'BC
    · have hEx : ∃ k : Nom, k ∉ insert i (insert i' (BranchNoms B ∪ ⋃ C ∈ cs, BranchNoms C)) :=
        Infinite.exists_notMem_finset ((hFin.union hfinCs).insert i' |>.insert i).toFinset |>.imp
          fun k hk hm ↦ hk (by simpa using hm)
      rcases hEx with ⟨k, hk⟩
      have hkB : k ∉ BranchNoms B := fun hm ↦ hk (by simp [hm])
      have hkC : ∀ C ∈ cs, k ∉ BranchNoms C := fun C hC hm ↦
        hk (by simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]; right; right; right
               exact ⟨C, hC, hm⟩)
      have hki' : k ≠ i' := fun h ↦ hk (by simp [h])
      let cs' := cs.map (fun C ↦ (fun φ ↦ Form.substNom i' (.nom k) φ) '' C)
      have hstep' : RuleStep v B cs' := ruleStep_nom_swap_fresh i' k hstep hi' hkB hkC
      have havoid' : ∀ C' ∈ cs', i' ∉ BranchNoms C' := by
        intro C' hC'
        rw [List.mem_map] at hC'
        rcases hC' with ⟨C, _, rfl⟩
        exact notMem_branchNoms_image_substNom_self hki' C
      have hsub' : ∀ C' ∈ cs', ClosedTabDepth v n (B ∪ C') := by
        intro C' hC'
        rw [List.mem_map] at hC'
        rcases hC' with ⟨C, hC, rfl⟩
        have hkBC : k ∉ BranchNoms (B ∪ C) := fun hm ↦ by
          rw [branchNoms_union] at hm
          rcases hm with hm | hm
          · exact hkB hm
          · exact hkC C hC hm
        have hren := closedTabDepth_substNom_aux n i' k (hsub C hC) (hfinU C hC) hkBC
        rw [Set.image_union, set_image_substNom_eq_self k hi'] at hren
        exact hren
      refine .step n _ _ (ruleStep_nom_all_nonclash i i' hstep' hi' havoid') ?_
      intro D hD
      rw [List.mem_map] at hD
      rcases hD with ⟨C', hC', rfl⟩
      rw [← Set.image_union]
      have hi'BC' : i' ∉ BranchNoms (B ∪ C') := fun hm ↦ by
        rw [branchNoms_union] at hm
        rcases hm with hm | hm
        · exact hi' hm
        · exact havoid' C' hC' hm
      have hfin' : (BranchNoms (B ∪ C')).Finite := by
        rcases List.mem_map.mp hC' with ⟨C, hC, rfl⟩
        have hBNC : (BranchNoms ((fun φ ↦ Form.substNom i' (.nom k) φ) '' C)).Finite := by
          have hsubC : BranchNoms ((fun φ ↦ Form.substNom i' (.nom k) φ) '' C) ⊆
              insert k (BranchNoms C \ {i'}) := branchNoms_image_substNom_subset i' k C
          exact ((hfinCs.subset (Set.subset_iUnion₂ C hC)).sdiff.insert k).subset hsubC
        rw [branchNoms_union]; exact hFin.union hBNC
      exact closedTabDepth_substNom_aux n i i' (hsub' C' hC') hfin' hi'BC'

/-- Alpha-renaming a nominal `i` to any fresh nominal `i' ∉ BranchNoms B` preserves closed tableaux
whenever `BranchNoms B` is finite and `Nom` is infinite. -/
theorem ClosedTab.substNom [DecidableEq Nom] [Infinite Nom] {v : CalculusVariant} (i i' : Nom)
    {B : Set (Form Pred Cons Nom)} (h : ClosedTab v B)
    (hFin : (BranchNoms B).Finite) (hi' : i' ∉ BranchNoms B) :
    ClosedTab v ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) := by
  rcases closedTab_to_closedTabDepth h with ⟨n, hn⟩
  exact closedTabDepth_to_closedTab (closedTabDepth_substNom_aux n i i' hn hFin hi')

private lemma closedTabDepth_mono_aux [Infinite Nom] :
    ∀ (n : ℕ) {v : CalculusVariant} {B B' : Set (Form Pred Cons Nom)},
      B ⊆ B' → (BranchFVars B').Finite → (BranchNoms B').Finite →
      ClosedTabDepth v n B → ClosedTabDepth v n B'
  | n, v, B, B', hsub, _, _, .closed _ _ hbot => .closed n B' (hsub hbot)
  | n + 1, v, B, B', hsub, hFinF, hFinN, .step _ _ cs hstep hch => by
    classical
    have hfinB_F : (BranchFVars B).Finite := hFinF.subset (branchFVars_mono hsub)
    have hfinB_N : (BranchNoms B).Finite := hFinN.subset (branchNoms_mono hsub)
    have hmemObj : ∀ {b : ObjAtom Cons}, b ∈ BranchObjAtoms B → b ∈ BranchObjAtoms B' :=
      fun hb ↦ branchObjAtoms_mono hsub hb
    have hmemNom : ∀ {j : Nom}, j ∈ BranchNoms B → j ∈ BranchNoms B' :=
      fun hj ↦ branchNoms_mono hsub hj
    have childMono (C : Set (Form Pred Cons Nom)) (hC : C ∈ cs) (hCfin : C.Finite) :
        ClosedTabDepth v n (B' ∪ C) := by
      have hFinFC : (BranchFVars (B' ∪ C)).Finite := by
        rw [branchFVars_union]; exact hFinF.union (finite_branchFVars_of_finite hCfin)
      have hFinNC : (BranchNoms (B' ∪ C)).Finite := by
        rw [branchNoms_union]; exact hFinN.union (finite_branchNoms_of_finite hCfin)
      exact closedTabDepth_mono_aux n (Set.union_subset_union_left C hsub) hFinFC hFinNC (hch C hC)
    have childFVarSwap (a : ℕ) (haB : a ∉ BranchFVars B) (C : Set (Form Pred Cons Nom))
        (hC : C ∈ cs) (hCfin : C.Finite) :
        ∃ a', a' ∉ BranchFVars B' ∧
          a' ∉ BranchFVars B ∪ BranchFVars C ∧
          ClosedTabDepth v n (B' ∪ ((fun φ ↦ Form.renameFVar a a' φ) '' C)) := by
      have hFinC := finite_branchFVars_of_finite hCfin
      rcases (hFinF.union hFinC).exists_notMem with ⟨a', ha'⟩
      have ha'B' : a' ∉ BranchFVars B' := fun hm ↦ ha' (.inl hm)
      have ha'C : a' ∉ BranchFVars C := fun hm ↦ ha' (.inr hm)
      have ha'B : a' ∉ BranchFVars B := fun hm ↦ ha'B' (branchFVars_mono hsub hm)
      have ha'BC : a' ∉ BranchFVars (B ∪ C) := by
        rw [branchFVars_union]; rintro (hm | hm) <;> [exact ha'B hm; exact ha'C hm]
      have hFinBC : (BranchFVars (B ∪ C)).Finite := by
        rw [branchFVars_union]; exact hfinB_F.union hFinC
      have hren := closedTabDepth_renameFVar_aux n a a' (hch C hC) hFinBC ha'BC
      rw [Set.image_union, set_image_renameFVar_eq_self a' haB] at hren
      have hFinFC : (BranchFVars (B' ∪ ((fun φ ↦ Form.renameFVar a a' φ) '' C))).Finite := by
        rw [branchFVars_union]
        exact hFinF.union (finite_branchFVars_of_finite (hCfin.image _))
      have hFinNC : (BranchNoms (B' ∪ ((fun φ ↦ Form.renameFVar a a' φ) '' C))).Finite := by
        rw [branchNoms_union]
        exact hFinN.union (finite_branchNoms_of_finite (hCfin.image _))
      refine ⟨a', ha'B', fun hm ↦ hm.elim ha'B ha'C,
        closedTabDepth_mono_aux n (Set.union_subset_union_left _ hsub) hFinFC hFinNC hren⟩
    have childNomSwap (i : Nom) (hiB : i ∉ BranchNoms B) (C : Set (Form Pred Cons Nom))
        (hC : C ∈ cs) (hCfin : C.Finite) :
        ∃ i', i' ∉ BranchNoms B' ∧
          ClosedTabDepth v n (B' ∪ ((fun φ ↦ Form.substNom i (.nom i') φ) '' C)) := by
      have hFinC := finite_branchNoms_of_finite hCfin
      rcases Infinite.exists_notMem_finset (hFinN.union hFinC).toFinset with ⟨i', hi'⟩
      have hi's : i' ∉ BranchNoms B' ∪ BranchNoms C := fun hm ↦ hi' (by simpa using hm)
      have hi'B' : i' ∉ BranchNoms B' := fun hm ↦ hi's (.inl hm)
      have hi'C : i' ∉ BranchNoms C := fun hm ↦ hi's (.inr hm)
      have hi'B : i' ∉ BranchNoms B := fun hm ↦ hi'B' (branchNoms_mono hsub hm)
      have hi'BC : i' ∉ BranchNoms (B ∪ C) := by
        rw [branchNoms_union]; rintro (hm | hm) <;> [exact hi'B hm; exact hi'C hm]
      have hFinBC : (BranchNoms (B ∪ C)).Finite := by
        rw [branchNoms_union]; exact hfinB_N.union hFinC
      have hren := closedTabDepth_substNom_aux n i i' (hch C hC) hFinBC hi'BC
      rw [Set.image_union, set_image_substNom_eq_self i' hiB] at hren
      have hFinFC : (BranchFVars (B' ∪ ((fun φ ↦ Form.substNom i (.nom i') φ) '' C))).Finite := by
        rw [branchFVars_union]
        exact hFinF.union (finite_branchFVars_of_finite (hCfin.image _))
      have hFinNC : (BranchNoms (B' ∪ ((fun φ ↦ Form.substNom i (.nom i') φ) '' C))).Finite := by
        rw [branchNoms_union]
        exact hFinN.union (finite_branchNoms_of_finite (hCfin.image _))
      exact ⟨i', hi'B',
        closedTabDepth_mono_aux n (Set.union_subset_union_left _ hsub) hFinFC hFinNC hren⟩
    cases hstep with
    | close φ h₁ h₂ =>
      refine .step n B' _ (.close v B' φ (hsub h₁) (hsub h₂)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | closeAt j hat h₁ =>
      refine .step n B' _ (.closeAt v B' j hat (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | negElim j φ h₁ =>
      refine .step n B' _ (.negElim v B' j φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | negNeg j φ h₁ =>
      refine .step n B' _ (.negNeg v B' j φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | conj j φ ψ h₁ =>
      refine .step n B' _ (.conj v B' j φ ψ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.Finite.insert _ (Set.finite_singleton _))
    | negConj j φ ψ h₁ =>
      refine .step n B' _ (.negConj v B' j φ ψ (hsub h₁)) fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)
    | ex j x a φ h₁ ha =>
      rcases childFVarSwap a ha _ List.mem_cons_self (Set.finite_singleton _) with
        ⟨a', ha'B', _, hren⟩
      have hna : a ∉ φ.fvars := fun hm ↦
        ha (mem_branchFVars_iff.mpr ⟨.atNom j (.ex x φ), h₁, by simp [hm]⟩)
      have hsub1 : (φ.substBVar x (.fvar a)).renameFVar a a' = φ.substBVar x (.fvar a') := by
        rw [Form.substBVar_renameFVar, Form.renameFVar_of_notMem a' hna,
          ObjAtom.renameFVar_fvar_self]
      rw [Set.image_singleton, Form.renameFVar_atNom, hsub1] at hren
      refine .step n B' _ (.ex v B' j x a' φ (hsub h₁) ha'B') fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC; exact hren
    | negEx j x b φ h₁ hb =>
      refine .step n B' _ (.negEx v B' j x b φ (hsub h₁) (hmemObj hb)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | future j i φ h₁ hi =>
      rcases childNomSwap i hi _ List.mem_cons_self
          (Set.Finite.insert _ (Set.finite_singleton _)) with ⟨i', hi'B', hren⟩
      have hni : i ∉ φ.noms := fun hm ↦
        hi (mem_branchNoms_iff.mpr ⟨.atNom j (.future φ), h₁, by simp [hm]⟩)
      have hji : j ≠ i := fun hje ↦
        hi (mem_branchNoms_iff.mpr ⟨.atNom j (.future φ), h₁, by subst hje; simp⟩)
      rw [Set.image_insert_eq, Set.image_singleton, Form.substNom_atAtom,
        TenseAtom.substNom_nom_of_ne hji, Form.substNom_future, Form.substNom_tenseAtom,
        TenseAtom.substNom_nom_self, Form.substNom_atAtom, TenseAtom.substNom_nom_self,
        Form.substNom_of_notMem (.nom i') hni] at hren
      refine .step n B' _ (.future v B' j i' φ (hsub h₁) hi'B') fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC; exact hren
    | negFuture j₁ j₂ φ h₁ h₂ =>
      refine .step n B' _ (.negFuture v B' j₁ j₂ φ (hsub h₁) (hsub h₂)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | past j i φ h₁ hi =>
      rcases childNomSwap i hi _ List.mem_cons_self
          (Set.Finite.insert _ (Set.finite_singleton _)) with ⟨i', hi'B', hren⟩
      have hni : i ∉ φ.noms := fun hm ↦
        hi (mem_branchNoms_iff.mpr ⟨.atNom j (.past φ), h₁, by simp [hm]⟩)
      have hji : j ≠ i := fun hje ↦
        hi (mem_branchNoms_iff.mpr ⟨.atNom j (.past φ), h₁, by subst hje; simp⟩)
      rw [Set.image_insert_eq, Set.image_singleton, Form.substNom_atAtom,
        TenseAtom.substNom_nom_self, Form.substNom_future, Form.substNom_tenseAtom,
        TenseAtom.substNom_nom_of_ne hji, Form.substNom_atAtom, TenseAtom.substNom_nom_self,
        Form.substNom_of_notMem (.nom i') hni] at hren
      refine .step n B' _ (.past v B' j i' φ (hsub h₁) hi'B') fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC; exact hren
    | negPast j₁ j₂ φ h₁ h₂ =>
      refine .step n B' _ (.negPast v B' j₁ j₂ φ (hsub h₁) (hsub h₂)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | gl j₁ j₂ φ h₁ =>
      refine .step n B' _ (.gl v B' j₁ j₂ φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | negGl j₁ j₂ φ h₁ =>
      refine .step n B' _ (.negGl v B' j₁ j₂ φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | refJ j hj =>
      refine .step n B' _ (.refJ v B' j (hmemNom hj)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | nomRule j₁ j₂ φ h₁ h₂ =>
      refine .step n B' _ (.nomRule v B' j₁ j₂ φ (hsub h₁) (hsub h₂)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | bridge j₁ j₂ j₃ h₁ h₂ =>
      refine .step n B' _ (.bridge v B' j₁ j₂ j₃ (hsub h₁) (hsub h₂)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | down j x φ h₁ =>
      refine .step n B' _ (.down v B' j x φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | negDown j x φ h₁ =>
      refine .step n B' _ (.negDown v B' j x φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
      refine .step n B' _ (.eqRule v B' j b₁ b₂ (hsub h₁) hb₁ hb₂) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
      refine .step n B' _ (.negEq v B' j b₁ b₂ (hsub h₁) hb₁ hb₂) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | iota1O j x y a ψ φ h₁ ha =>
      rcases childFVarSwap a ha _ List.mem_cons_self
          (Set.Finite.insert _ (Set.finite_singleton _)) with ⟨a', ha'B', _, hren⟩
      have hnaφ : a ∉ φ.fvars := fun hm ↦
        ha (mem_branchFVars_iff.mpr ⟨.atNom j (.lambdaIota x ψ y φ), h₁, by simp [hm]⟩)
      have hnaψ : a ∉ ψ.fvars := fun hm ↦
        ha (mem_branchFVars_iff.mpr ⟨.atNom j (.lambdaIota x ψ y φ), h₁, by simp [hm]⟩)
      have hsub1 : (φ.substBVar y (.fvar a)).renameFVar a a' = φ.substBVar y (.fvar a') := by
        rw [Form.substBVar_renameFVar, Form.renameFVar_of_notMem a' hnaφ,
          ObjAtom.renameFVar_fvar_self]
      have hsub2 : (ψ.substBVar x (.fvar a)).renameFVar a a' = ψ.substBVar x (.fvar a') := by
        rw [Form.substBVar_renameFVar, Form.renameFVar_of_notMem a' hnaψ,
          ObjAtom.renameFVar_fvar_self]
      rw [Set.image_insert_eq, Set.image_singleton, Form.renameFVar_atNom,
        Form.renameFVar_atNom, hsub1, hsub2] at hren
      refine .step n B' _ (.iota1O v B' j x y a' ψ φ (hsub h₁) ha'B') fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC; exact hren
    | iota2O j x y b₁ b₂ ψ φ hv h₁ h₂ hb₁ h₃ hb₂ =>
      refine .step n B' _ (.iota2O v B' j x y b₁ b₂ ψ φ hv (hsub h₁) (hsub h₂)
        (hmemObj hb₁) (hsub h₃) (hmemObj hb₂)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | iota2OPrime j x y b₁ b₂ ψ φ hv h₁ hb₁ hb₂ =>
      refine .step n B' _ (.iota2OPrime v B' j x y b₁ b₂ ψ φ hv (hsub h₁)
        (hmemObj hb₁) (hmemObj hb₂)) fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)
    | negIotaO j x y a b ψ φ h₁ hb ha =>
      rcases childFVarSwap a ha {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}
          (by simp) (Set.Finite.insert _ (Set.finite_singleton _)) with ⟨a', ha'B', _, hren⟩
      have hnaφ : a ∉ φ.fvars := fun hm ↦
        ha (mem_branchFVars_iff.mpr ⟨.neg (.atNom j (.lambdaIota x ψ y φ)), h₁, by simp [hm]⟩)
      have hnab : a ∉ b.fvarSet := by
        intro hm
        apply ha
        cases b with
        | cons _ | bvar _ => simp at hm
        | fvar d =>
          simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at hm
          subst hm
          exact mem_branchObjAtoms_fvar.mp hb
      have hsub1 : (φ.substBVar y (.fvar a)).renameFVar a a' = φ.substBVar y (.fvar a') := by
        rw [Form.substBVar_renameFVar, Form.renameFVar_of_notMem a' hnaφ,
          ObjAtom.renameFVar_fvar_self]
      rw [Set.image_insert_eq, Set.image_singleton, Form.renameFVar_atNom, hsub1,
        Form.renameFVar_neq, ObjAtom.renameFVar_fvar_self,
        ObjAtom.renameFVar_of_notMem a' hnab] at hren
      refine .step n B' _ (.negIotaO v B' j x y a' b ψ φ (hsub h₁) (hmemObj hb) ha'B')
        fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact hren
    | iota1T j x φ h₁ =>
      refine .step n B' _ (.iota1T v B' j x φ (hsub h₁)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | iota2T j₁ j₂ x φ hv h₁ h₂ hj₂ =>
      refine .step n B' _ (.iota2T v B' j₁ j₂ x φ hv (hsub h₁) (hsub h₂) (hmemNom hj₂))
        fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | iota2TPrime j₁ j₂ x φ hv h₁ hj₂ =>
      refine .step n B' _ (.iota2TPrime v B' j₁ j₂ x φ hv (hsub h₁) (hmemNom hj₂)) fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)
    | negIotaT j i x φ h₁ hi =>
      rcases childNomSwap i hi
          {.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))}
          (by simp) (Set.Finite.insert _ (Set.finite_singleton _)) with ⟨i', hi'B', hren⟩
      have hniφ : i ∉ φ.noms := fun hm ↦
        hi (mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseIota x φ)), h₁, by simp [hm]⟩)
      have hji : j ≠ i := fun hje ↦
        hi (mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseIota x φ)), h₁, by subst hje; simp⟩)
      have hsub1 : (φ.substTVar x (.nom i)).substNom i (.nom i') = φ.substTVar x (.nom i') := by
        rw [Form.substTVar_substNom, Form.substNom_of_notMem (.nom i') hniφ,
          TenseAtom.substNom_nom_self]
      rw [Set.image_insert_eq, Set.image_singleton, Form.substNom_atAtom,
        TenseAtom.substNom_nom_self, hsub1, Form.substNom_neg, Form.substNom_atAtom,
        TenseAtom.substNom_nom_of_ne hji, Form.substNom_tenseAtom,
        TenseAtom.substNom_nom_self] at hren
      refine .step n B' _ (.negIotaT v B' j i' x φ (hsub h₁) hi'B') fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact hren
    | atIotaT j i x φ ψ h₁ hi =>
      rcases childNomSwap i hi _ List.mem_cons_self
          (Set.Finite.insert _ (Set.finite_singleton _)) with ⟨i', hi'B', hren⟩
      have hniφ : i ∉ φ.noms := fun hm ↦
        hi (mem_branchNoms_iff.mpr ⟨.atNom j (.atIota x φ ψ), h₁, by simp [hm]⟩)
      have hniψ : i ∉ ψ.noms := fun hm ↦
        hi (mem_branchNoms_iff.mpr ⟨.atNom j (.atIota x φ ψ), h₁, by simp [hm]⟩)
      rw [Set.image_insert_eq, Set.image_singleton, Form.substNom_atAtom,
        TenseAtom.substNom_nom_self, Form.substNom_tenseIota,
        Form.substNom_of_notMem (.nom i') hniφ, Form.substNom_atAtom,
        TenseAtom.substNom_nom_self, Form.substNom_of_notMem (.nom i') hniψ] at hren
      refine .step n B' _ (.atIotaT v B' j i' x φ ψ (hsub h₁) hi'B') fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC; exact hren
    | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
      refine .step n B' _ (.negAtIotaT v B' j₁ j₂ x φ ψ (hsub h₁) (hmemNom hj₂)) fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)
    | lambdaRule j x b ψ h₁ hb =>
      refine .step n B' _ (.lambdaRule v B' j x b ψ (hsub h₁) (hmemObj hb)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | negLambda j x b ψ h₁ hb =>
      refine .step n B' _ (.negLambda v B' j x b ψ (hsub h₁) (hmemObj hb)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | refObj b hb =>
      refine .step n B' _ (.refObj v B' b (hmemObj hb)) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
      refine .step n B' _ (.replRule v B' b₁ b₂ φ φ' (hsub h₁) (hsub h₂)
        (hmemObj hb₁) (hmemObj hb₂) hrepl) fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC
      exact childMono _ List.mem_cons_self (Set.finite_singleton _)
    | ned a ha =>
      rcases childFVarSwap a ha _ List.mem_cons_self (Set.finite_singleton _) with
        ⟨a', ha'B', _, hren⟩
      rw [Set.image_singleton, Form.renameFVar_eq, ObjAtom.renameFVar_fvar_self] at hren
      refine .step n B' _ (.ned v B' a' ha'B') fun C hC ↦ ?_
      rw [List.mem_singleton] at hC; subst hC; exact hren
    | cut φ hv =>
      refine .step n B' _ (.cut v B' φ hv) fun C hC ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact childMono _ (by simp) (Set.finite_singleton _)
      · exact childMono _ (by simp) (Set.finite_singleton _)

/-- Branch monotonicity (weakening) for closed tableaux: any closed tableau from `B` yields a
closed tableau from any superset `B' ⊇ B` with finitely many free variables and nominals
(assuming `Nom` is infinite). -/
theorem ClosedTab.mono [Infinite Nom] {v : CalculusVariant} {B B' : Set (Form Pred Cons Nom)}
    (hsub : B ⊆ B') (hFinF : (BranchFVars B').Finite) (hFinN : (BranchNoms B').Finite)
    (h : ClosedTab v B) : ClosedTab v B' := by
  rcases closedTab_to_closedTabDepth h with ⟨n, hn⟩
  exact closedTabDepth_to_closedTab (closedTabDepth_mono_aux n hsub hFinF hFinN hn)

end NominalRenamingAndWeakening

end Papers.arxiv_2412_01484
