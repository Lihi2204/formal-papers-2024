module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Agent-Knowledge Logic for
   Alternative Epistemic Logic", arXiv:2405.13398, https://arxiv.org/abs/2405.13398, DOI:
   https://doi.org/10.4204/EPTCS.415.10. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13398.Tableau

/-!
# Soundness and Non-Vacuity of $\mathbf{T}_{\mathrm{AK}}$

This module proves the soundness of the tableau calculus $\mathbf{T}_{\mathrm{AK}}$ (`main.tex:674`)
and establishes a non-vacuity witness demonstrating that valid AK formulas are provable in
$\mathbf{T}_{\mathrm{AK}}$.
-/

namespace Papers.arxiv_2405_13398

public section

universe u v uA uK wA wK

/-! ### Nominal-Update Helpers -/

private abbrev updateNomA {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    [DecidableEq NomA] (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (b : NomA) (x : M.WorldA) : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK where
  WorldA := M.WorldA
  WorldK := M.WorldK
  nonemptyA := M.nonemptyA
  nonemptyK := M.nonemptyK
  relA := M.relA
  relK := M.relK
  valA := M.valA
  valK := M.valK
  nomValA := fun a => if a = b then x else M.nomValA a
  nomValK := M.nomValK

private abbrev updateNomK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    [DecidableEq NomK] (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (l : NomK) (y : M.WorldK) : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK where
  WorldA := M.WorldA
  WorldK := M.WorldK
  nonemptyA := M.nonemptyA
  nonemptyK := M.nonemptyK
  relA := M.relA
  relK := M.relK
  valA := M.valA
  valK := M.valK
  nomValA := M.nomValA
  nomValK := fun k => if k = l then y else M.nomValK k

private theorem satisfies_updateNomA_of_not_occurs
    {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK} [DecidableEq NomA]
    (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (b : NomA) (x₀ : M.WorldA) (φ : AKTabFormula PropA PropK NomA NomK)
    (h : ¬ φ.nomAOccurs b) (p : M.WorldA × M.WorldK) :
    AKTabFormula.Satisfies (updateNomA M b x₀) p φ ↔ AKTabFormula.Satisfies M p φ := by
  induction φ generalizing p with
  | varA _ =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.satisfies_varA (updateNomA M b x₀) x y, AKTabFormula.satisfies_varA]
  | varK _ =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.satisfies_varK (updateNomA M b x₀) x y, AKTabFormula.satisfies_varK]
  | nomK _ =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.satisfies_nomK (updateNomA M b x₀) x y, AKTabFormula.satisfies_nomK]
  | nomA a =>
    rcases p with ⟨x, y⟩
    have hne : a ≠ b := fun hEq => h (by simp [hEq])
    rw [AKTabFormula.satisfies_nomA (updateNomA M b x₀) x y, AKTabFormula.satisfies_nomA]
    simp [updateNomA, hne]
  | neg ψ ih =>
    rw [AKTabFormula.nomAOccurs_neg] at h
    rw [AKTabFormula.satisfies_neg (updateNomA M b x₀) p, AKTabFormula.satisfies_neg, ih h p]
  | and ψ χ ih₁ ih₂ =>
    rw [AKTabFormula.nomAOccurs_and, not_or] at h
    rw [AKTabFormula.satisfies_and (updateNomA M b x₀) p, AKTabFormula.satisfies_and,
      ih₁ h.1 p, ih₂ h.2 p]
  | or ψ χ ih₁ ih₂ =>
    rw [AKTabFormula.nomAOccurs_or, not_or] at h
    rw [AKTabFormula.satisfies_or (updateNomA M b x₀) p, AKTabFormula.satisfies_or,
      ih₁ h.1 p, ih₂ h.2 p]
  | boxA ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomAOccurs_boxA] at h
    rw [AKTabFormula.satisfies_boxA (updateNomA M b x₀) x y, AKTabFormula.satisfies_boxA]
    exact forall₂_congr fun x' _ => ih h (x', y)
  | boxK ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomAOccurs_boxK] at h
    rw [AKTabFormula.satisfies_boxK (updateNomA M b x₀) x y, AKTabFormula.satisfies_boxK]
    exact forall₂_congr fun y' _ => ih h (x, y')
  | diaA ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomAOccurs_diaA] at h
    rw [AKTabFormula.satisfies_diaA (updateNomA M b x₀) x y, AKTabFormula.satisfies_diaA]
    exact exists_congr fun x' => and_congr_right fun _ => ih h (x', y)
  | diaK ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomAOccurs_diaK] at h
    rw [AKTabFormula.satisfies_diaK (updateNomA M b x₀) x y, AKTabFormula.satisfies_diaK]
    exact exists_congr fun y' => and_congr_right fun _ => ih h (x, y')
  | atA a ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomAOccurs_atA, not_or] at h
    have hne : a ≠ b := fun hEq => h.1 hEq.symm
    rw [AKTabFormula.satisfies_atA (updateNomA M b x₀) x y, AKTabFormula.satisfies_atA]
    have hval : (updateNomA M b x₀).nomValA a = M.nomValA a := by simp [updateNomA, hne]
    rw [hval]
    exact ih h.2 (M.nomValA a, y)
  | atK k ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomAOccurs_atK] at h
    rw [AKTabFormula.satisfies_atK (updateNomA M b x₀) x y, AKTabFormula.satisfies_atK]
    exact ih h (x, M.nomValK k)

private theorem satisfies_updateNomK_of_not_occurs
    {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK} [DecidableEq NomK]
    (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (l : NomK) (y₀ : M.WorldK) (φ : AKTabFormula PropA PropK NomA NomK)
    (h : ¬ φ.nomKOccurs l) (p : M.WorldA × M.WorldK) :
    AKTabFormula.Satisfies (updateNomK M l y₀) p φ ↔ AKTabFormula.Satisfies M p φ := by
  induction φ generalizing p with
  | varA _ =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.satisfies_varA (updateNomK M l y₀) x y, AKTabFormula.satisfies_varA]
  | varK _ =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.satisfies_varK (updateNomK M l y₀) x y, AKTabFormula.satisfies_varK]
  | nomA _ =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.satisfies_nomA (updateNomK M l y₀) x y, AKTabFormula.satisfies_nomA]
  | nomK k =>
    rcases p with ⟨x, y⟩
    have hne : k ≠ l := fun hEq => h (by simp [hEq])
    rw [AKTabFormula.satisfies_nomK (updateNomK M l y₀) x y, AKTabFormula.satisfies_nomK]
    simp [updateNomK, hne]
  | neg ψ ih =>
    rw [AKTabFormula.nomKOccurs_neg] at h
    rw [AKTabFormula.satisfies_neg (updateNomK M l y₀) p, AKTabFormula.satisfies_neg, ih h p]
  | and ψ χ ih₁ ih₂ =>
    rw [AKTabFormula.nomKOccurs_and, not_or] at h
    rw [AKTabFormula.satisfies_and (updateNomK M l y₀) p, AKTabFormula.satisfies_and,
      ih₁ h.1 p, ih₂ h.2 p]
  | or ψ χ ih₁ ih₂ =>
    rw [AKTabFormula.nomKOccurs_or, not_or] at h
    rw [AKTabFormula.satisfies_or (updateNomK M l y₀) p, AKTabFormula.satisfies_or,
      ih₁ h.1 p, ih₂ h.2 p]
  | boxA ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomKOccurs_boxA] at h
    rw [AKTabFormula.satisfies_boxA (updateNomK M l y₀) x y, AKTabFormula.satisfies_boxA]
    exact forall₂_congr fun x' _ => ih h (x', y)
  | boxK ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomKOccurs_boxK] at h
    rw [AKTabFormula.satisfies_boxK (updateNomK M l y₀) x y, AKTabFormula.satisfies_boxK]
    exact forall₂_congr fun y' _ => ih h (x, y')
  | diaA ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomKOccurs_diaA] at h
    rw [AKTabFormula.satisfies_diaA (updateNomK M l y₀) x y, AKTabFormula.satisfies_diaA]
    exact exists_congr fun x' => and_congr_right fun _ => ih h (x', y)
  | diaK ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomKOccurs_diaK] at h
    rw [AKTabFormula.satisfies_diaK (updateNomK M l y₀) x y, AKTabFormula.satisfies_diaK]
    exact exists_congr fun y' => and_congr_right fun _ => ih h (x, y')
  | atA a ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomKOccurs_atA] at h
    rw [AKTabFormula.satisfies_atA (updateNomK M l y₀) x y, AKTabFormula.satisfies_atA]
    exact ih h (M.nomValA a, y)
  | atK k ψ ih =>
    rcases p with ⟨x, y⟩
    rw [AKTabFormula.nomKOccurs_atK, not_or] at h
    have hne : k ≠ l := fun hEq => h.1 hEq.symm
    rw [AKTabFormula.satisfies_atK (updateNomK M l y₀) x y, AKTabFormula.satisfies_atK]
    have hval : (updateNomK M l y₀).nomValK k = M.nomValK k := by simp [updateNomK, hne]
    rw [hval]
    exact ih h.2 (x, M.nomValK k)

/-! ### Single-Step Soundness and Soundness of $\mathbf{T}_{\mathrm{AK}}$ -/

private theorem rule_preserves_sat
    {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (hist : List (TableauEntry PropA PropK NomA NomK))
    (past : List (RuleKind PropA PropK NomA NomK))
    (r : RuleKind PropA PropK NomA NomK)
    (hsat : ∀ e ∈ hist, e.formula.Satisfies M)
    (hprem : r.PremisesValid hist past) :
    ∃ (b : Bool) (added : List (TableauEntry PropA PropK NomA NomK))
      (M' : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK),
      r.childEntries b = some added ∧ ∀ e ∈ hist ++ added, e.formula.Satisfies M' := by
  classical
  cases r with
  | refA a k =>
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · simp [PrefixedFormula.satisfies_iff]
  | refK a k =>
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · simp [PrefixedFormula.satisfies_iff]
  | negNeg a k φ =>
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have h := hsat _ hprem
      simpa [PrefixedFormula.satisfies_iff] using h
  | and a k φ ψ =>
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    have h := hsat _ hprem
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_and] at h
    rcases he with he | rfl | rfl
    · exact hsat e he
    · rw [PrefixedFormula.satisfies_iff]; exact h.1
    · rw [PrefixedFormula.satisfies_iff]; exact h.2
  | or a k φ ψ =>
    have h := hsat _ hprem
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_or] at h
    rcases h with h1 | h2
    · refine ⟨false, _, M, rfl, fun e he => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hsat e he
      · rw [PrefixedFormula.satisfies_iff]; exact h1
    · refine ⟨true, _, M, rfl, fun e he => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hsat e he
      · rw [PrefixedFormula.satisfies_iff]; exact h2
  | diaA a k φ b =>
    rcases hprem with ⟨hmem, _, hfresh⟩
    rw [nomAOccursInEntries_iff] at hfresh
    have hdia := hsat _ hmem
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_diaA] at hdia
    rcases hdia with ⟨x', hrel, hφ⟩
    have hne_a : a ≠ b := fun hEq =>
      hfresh ⟨_, hmem, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl hEq.symm)⟩
    have hnot_φ : ¬ φ.nomAOccurs b := fun hocc =>
      hfresh ⟨_, hmem, (PrefixedFormula.nomAOccurs_iff _ _).2
        (Or.inr ((AKTabFormula.nomAOccurs_diaA _ _).2 hocc))⟩
    refine ⟨false, _, updateNomA M b x', rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · have hne_e : e.formula.nomA ≠ b := fun hEq =>
        hfresh ⟨e, he, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl hEq.symm)⟩
      have hnot_e : ¬ e.formula.body.nomAOccurs b := fun hocc =>
        hfresh ⟨e, he, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inr hocc)⟩
      have hsat_e := (PrefixedFormula.satisfies_iff M e.formula).1 (hsat e he)
      have h1 := (satisfies_updateNomA_of_not_occurs M b x' e.formula.body hnot_e
        (M.nomValA e.formula.nomA, M.nomValK e.formula.nomK)).2 hsat_e
      rw [PrefixedFormula.satisfies_iff]
      have hvalA : (updateNomA M b x').nomValA e.formula.nomA = M.nomValA e.formula.nomA := by
        simp [updateNomA, hne_e]
      change AKTabFormula.Satisfies (updateNomA M b x')
        ((updateNomA M b x').nomValA e.formula.nomA, M.nomValK e.formula.nomK) e.formula.body
      rw [hvalA]
      exact h1
    · rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_diaA (updateNomA M b x')]
      refine ⟨x', ?_, ?_⟩
      · change ((updateNomA M b x').nomValA a, x') ∈ M.relA (M.nomValK k)
        have hvalA : (updateNomA M b x').nomValA a = M.nomValA a := by simp [updateNomA, hne_a]
        rw [hvalA]
        exact hrel
      · exact (AKTabFormula.satisfies_nomA (updateNomA M b x') x' (M.nomValK k) b).2
          (by simp [updateNomA])
    · have h1 := (satisfies_updateNomA_of_not_occurs M b x' φ hnot_φ (x', M.nomValK k)).2 hφ
      rw [PrefixedFormula.satisfies_iff]
      change AKTabFormula.Satisfies (updateNomA M b x')
        ((updateNomA M b x').nomValA b, M.nomValK k) φ
      have hvalB : (updateNomA M b x').nomValA b = x' := by simp [updateNomA]
      rw [hvalB]
      exact h1
  | diaK a k φ l =>
    rcases hprem with ⟨hmem, _, hfresh⟩
    rw [nomKOccursInEntries_iff] at hfresh
    have hdia := hsat _ hmem
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_diaK] at hdia
    rcases hdia with ⟨y', hrel, hφ⟩
    have hne_k : k ≠ l := fun hEq =>
      hfresh ⟨_, hmem, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inl hEq.symm)⟩
    have hnot_φ : ¬ φ.nomKOccurs l := fun hocc =>
      hfresh ⟨_, hmem, (PrefixedFormula.nomKOccurs_iff _ _).2
        (Or.inr ((AKTabFormula.nomKOccurs_diaK _ _).2 hocc))⟩
    refine ⟨false, _, updateNomK M l y', rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · have hne_e : e.formula.nomK ≠ l := fun hEq =>
        hfresh ⟨e, he, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inl hEq.symm)⟩
      have hnot_e : ¬ e.formula.body.nomKOccurs l := fun hocc =>
        hfresh ⟨e, he, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inr hocc)⟩
      have hsat_e := (PrefixedFormula.satisfies_iff M e.formula).1 (hsat e he)
      have h1 := (satisfies_updateNomK_of_not_occurs M l y' e.formula.body hnot_e
        (M.nomValA e.formula.nomA, M.nomValK e.formula.nomK)).2 hsat_e
      rw [PrefixedFormula.satisfies_iff]
      have hvalK : (updateNomK M l y').nomValK e.formula.nomK = M.nomValK e.formula.nomK := by
        simp [updateNomK, hne_e]
      change AKTabFormula.Satisfies (updateNomK M l y')
        (M.nomValA e.formula.nomA, (updateNomK M l y').nomValK e.formula.nomK) e.formula.body
      rw [hvalK]
      exact h1
    · rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_diaK (updateNomK M l y')]
      refine ⟨y', ?_, ?_⟩
      · change ((updateNomK M l y').nomValK k, y') ∈ M.relK (M.nomValA a)
        have hvalK : (updateNomK M l y').nomValK k = M.nomValK k := by simp [updateNomK, hne_k]
        rw [hvalK]
        exact hrel
      · exact (AKTabFormula.satisfies_nomK (updateNomK M l y') (M.nomValA a) y' l).2
          (by simp [updateNomK])
    · have h1 := (satisfies_updateNomK_of_not_occurs M l y' φ hnot_φ (M.nomValA a, y')).2 hφ
      rw [PrefixedFormula.satisfies_iff]
      change AKTabFormula.Satisfies (updateNomK M l y')
        (M.nomValA a, (updateNomK M l y').nomValK l) φ
      have hvalL : (updateNomK M l y').nomValK l = y' := by simp [updateNomK]
      rw [hvalL]
      exact h1
  | boxA a b k φ =>
    rcases hprem with ⟨hbox, hacc⟩
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have ha := hsat _ hacc
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_diaA] at ha
      rcases ha with ⟨x', hrel, hx'⟩
      rw [AKTabFormula.satisfies_nomA] at hx'
      subst hx'
      have hb := hsat _ hbox
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_boxA] at hb
      rw [PrefixedFormula.satisfies_iff]
      exact hb (M.nomValA b) hrel
  | boxK a k l φ =>
    rcases hprem with ⟨hbox, hacc⟩
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have ha := hsat _ hacc
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_diaK] at ha
      rcases ha with ⟨y', hrel, hy'⟩
      rw [AKTabFormula.satisfies_nomK] at hy'
      subst hy'
      have hb := hsat _ hbox
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_boxK] at hb
      rw [PrefixedFormula.satisfies_iff]
      exact hb (M.nomValK l) hrel
  | atA a b k φ =>
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have h := hsat _ hprem
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_atA] at h
      rw [PrefixedFormula.satisfies_iff]
      exact h
  | atK a k l φ =>
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have h := hsat _ hprem
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_atK] at h
      rw [PrefixedFormula.satisfies_iff]
      exact h
  | idA a b k φ =>
    rcases hprem with ⟨hφ, heq⟩
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have h1 := hsat _ heq
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_nomA] at h1
      have h2 := hsat _ hφ
      rw [PrefixedFormula.satisfies_iff] at h2 ⊢
      rwa [← h1]
  | idK a k l φ =>
    rcases hprem with ⟨hφ, heq⟩
    refine ⟨false, _, M, rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsat e he
    · have h1 := hsat _ heq
      rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_nomK] at h1
      have h2 := hsat _ hφ
      rw [PrefixedFormula.satisfies_iff] at h2 ⊢
      rwa [← h1]

private theorem not_setClosed_of_satisfiable
    {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (M : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK)
    (S : Set (PrefixedFormula PropA PropK NomA NomK))
    (hsat : ∀ pf ∈ S, pf.Satisfies M) : ¬ SetClosed S := by
  rw [setClosed_iff]
  rintro (⟨a, k, l, p, h1, h2⟩ | ⟨a, b, k, p, h1, h2⟩ |
    ⟨a, b, k, l, h1, h2⟩ | ⟨a, b, k, l, h1, h2⟩)
  · have s1 := hsat _ h1; have s2 := hsat _ h2
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_varA] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_varA] at s2
    exact s2 s1
  · have s1 := hsat _ h1; have s2 := hsat _ h2
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_varK] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_varK] at s2
    exact s2 s1
  · have s1 := hsat _ h1; have s2 := hsat _ h2
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_nomA] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_nomA] at s2
    exact s2 s1
  · have s1 := hsat _ h1; have s2 := hsat _ h2
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_nomK] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_nomK] at s2
    exact s2 s1

private theorem pathState_entries_mono
    {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (root : PrefixedFormula PropA PropK NomA NomK)
    (ruleAt : List Bool → Option (RuleKind PropA PropK NomA NomK))
    (β : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n)
    {histM histN pastM pastN}
    (hm : pathState root ruleAt (Tableau.revPrefix β m) = some (histM, pastM))
    (hn : pathState root ruleAt (Tableau.revPrefix β n) = some (histN, pastN)) :
    ∀ e ∈ histM, e ∈ histN := by
  induction hmn generalizing histN pastN with
  | refl =>
    rw [hm] at hn
    rcases Option.some.inj hn with ⟨rfl, _⟩
    exact fun _ h => h
  | @step k hmk ih =>
    rw [Tableau.revPrefix_succ, pathState_cons] at hn
    split at hn
    · cases hn
    · rename_i histK pastK hk
      split at hn
      · cases hn
      · rename_i r hr
        split at hn
        · cases hn
        · rename_i added hc
          rcases Option.some.inj hn with ⟨rfl, _⟩
          intro e he
          exact List.mem_append_left added (ih hk e he)

/-- **Soundness of $\mathbf{T}_{\mathrm{AK}}$** (`main.tex:674`): every formula provable in
$\mathbf{T}_{\mathrm{AK}}$ is valid across all AK models. -/
theorem soundness_tableauAK {PropA : Type u} {PropK : Type v} {NomA : Type uA} {NomK : Type uK}
    (φ : AKFormula PropA PropK NomA NomK) (hProv : Provable φ) :
    ValidAK.{u, v, uA, uK, wA, wK} φ := by
  classical
  rw [provable_iff] at hProv
  rcases hProv with ⟨a, k, hfreshA, hfreshK, T, hClosed⟩
  rw [validAK_iff]
  intro M x y
  by_contra hnot
  let root : PrefixedFormula PropA PropK NomA NomK := ⟨a, k, toNNFNeg φ⟩
  let M₀ : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK :=
    updateNomK (updateNomA M a x) k y
  have hroot_sat : root.Satisfies M₀ := by
    have h1 : AKTabFormula.Satisfies M (x, y) (toNNFNeg φ) :=
      ((satisfies_toNNF_and_neg M φ).2 (x, y)).2 hnot
    have hnotA : ¬ (toNNFNeg φ).nomAOccurs a := by
      rwa [(nomOccurs_toNNF_and_neg φ).1.2 a]
    have hnotK : ¬ (toNNFNeg φ).nomKOccurs k := by
      rwa [(nomOccurs_toNNF_and_neg φ).2.2 k]
    have h2 := (satisfies_updateNomA_of_not_occurs M a x (toNNFNeg φ) hnotA (x, y)).2 h1
    have h3 := (satisfies_updateNomK_of_not_occurs (updateNomA M a x) k y
      (toNNFNeg φ) hnotK (x, y)).2 h2
    rw [PrefixedFormula.satisfies_iff]
    change AKTabFormula.Satisfies M₀ (M₀.nomValA a, M₀.nomValK k) (toNNFNeg φ)
    have hvA : M₀.nomValA a = x := by simp [M₀, updateNomK, updateNomA]
    have hvK : M₀.nomValK k = y := by simp [M₀, updateNomK]
    rw [hvA, hvK]
    exact h3
  let SatNode : List Bool → Prop := fun p =>
    ∃ hist past, ∃ M' : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK,
      pathState root T.ruleAt p = some (hist, past) ∧ ∀ e ∈ hist, e.formula.Satisfies M'
  have hno_leaf : ∀ p, SatNode p → T.ruleAt p ≠ none := by
    rintro p ⟨hist, past, M', hst, hsat⟩ hnone
    have hLeaf : T.IsLeaf p := (Tableau.isLeaf_iff T p).2 ⟨by rw [hst]; rfl, hnone⟩
    have hcl := (Tableau.Branch.isClosed_iff _).1
      ((Tableau.isClosed_iff T).1 hClosed (Tableau.Branch.finite p hLeaf))
    apply not_setClosed_of_satisfiable M' (Tableau.Branch.finite p hLeaf).formulas _ hcl
    rintro pf hpf
    rw [Tableau.Branch.mem_formulas_iff] at hpf
    rcases hpf with ⟨e, he, rfl⟩
    rw [Tableau.Branch.mem_entries_finite] at he
    rcases he with ⟨hist', past', hst', he⟩
    rw [hst] at hst'
    rcases Option.some.inj hst' with ⟨rfl, _⟩
    exact hsat e he
  have hstep : ∀ p, SatNode p → ∃ b : Bool, SatNode (b :: p) := by
    rintro p hp
    have hne := hno_leaf p hp
    rcases hp with ⟨hist, past, M', hst, hsat⟩
    cases hr : T.ruleAt p with
    | none => exact absurd hr hne
    | some r =>
      have happ := T.step_valid p hist past r hst hr
      rw [RuleKind.applicable_iff] at happ
      rcases rule_preserves_sat M' hist past r hsat happ.2.1 with
        ⟨b, added, M'', hch, hsat'⟩
      refine ⟨b, hist ++ added, past ++ [r], M'', ?_, hsat'⟩
      simp [pathState_cons, hst, hr, hch]
  have hnil : SatNode [] := ⟨[⟨root, false⟩], [], M₀, rfl, by simpa using hroot_sat⟩
  let seq : ℕ → {p : List Bool // SatNode p} :=
    Nat.rec ⟨[], hnil⟩ fun _ cur =>
      let b := Classical.choose (hstep cur.1 cur.2)
      ⟨b :: cur.1, Classical.choose_spec (hstep cur.1 cur.2)⟩
  let β : ℕ → Bool := fun n => Classical.choose (hstep (seq n).1 (seq n).2)
  have hseq_eq : ∀ n, (seq n).1 = Tableau.revPrefix β n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Tableau.revPrefix_succ, ← ih]
  have hInf : ∀ n, (pathState root T.ruleAt (Tableau.revPrefix β n)).isSome := by
    intro n
    rcases (seq n).2 with ⟨hist, past, _, hst, _⟩
    rw [← hseq_eq n]
    simp [hst]
  let Θ : T.Branch := Tableau.Branch.infinite β hInf
  have hcl := (Tableau.isClosed_iff T).1 hClosed Θ
  have hcontrad : ∀ pf₁ pf₂, pf₁ ∈ Θ.formulas → pf₂ ∈ Θ.formulas →
      ∃ M' : AKModel.{u, v, uA, uK, wA, wK} PropA PropK NomA NomK,
        pf₁.Satisfies M' ∧ pf₂.Satisfies M' := by
    rintro pf₁ pf₂ h1 h2
    rw [Tableau.Branch.mem_formulas_iff] at h1 h2
    rcases h1 with ⟨e₁, he₁, rfl⟩
    rcases h2 with ⟨e₂, he₂, rfl⟩
    rw [Tableau.Branch.mem_entries_infinite] at he₁ he₂
    rcases he₁ with ⟨n₁, h₁, p₁, hst₁, he₁⟩
    rcases he₂ with ⟨n₂, h₂, p₂, hst₂, he₂⟩
    let N := max n₁ n₂
    rcases (seq N).2 with ⟨histN, pastN, MN, hstN, hsatN⟩
    rw [hseq_eq N] at hstN
    exact ⟨MN,
      hsatN e₁ (pathState_entries_mono root T.ruleAt β (le_max_left n₁ n₂) hst₁ hstN e₁ he₁),
      hsatN e₂ (pathState_entries_mono root T.ruleAt β (le_max_right n₁ n₂) hst₂ hstN e₂ he₂)⟩
  rw [Tableau.Branch.isClosed_iff, setClosed_iff] at hcl
  rcases hcl with ⟨a', k', l', p', h1, h2⟩ | ⟨a', b', k', p', h1, h2⟩ |
    ⟨a', b', k', l', h1, h2⟩ | ⟨a', b', k', l', h1, h2⟩
  · rcases hcontrad _ _ h1 h2 with ⟨M', s1, s2⟩
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_varA] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_varA] at s2
    exact s2 s1
  · rcases hcontrad _ _ h1 h2 with ⟨M', s1, s2⟩
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_varK] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_varK] at s2
    exact s2 s1
  · rcases hcontrad _ _ h1 h2 with ⟨M', s1, s2⟩
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_nomA] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_nomA] at s2
    exact s2 s1
  · rcases hcontrad _ _ h1 h2 with ⟨M', s1, s2⟩
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_nomK] at s1
    rw [PrefixedFormula.satisfies_iff, AKTabFormula.satisfies_neg,
      AKTabFormula.satisfies_nomK] at s2
    exact s2 s1

/-! ### Non-Vacuity Witness: Provability of $p_A \to p_A$ in $\mathbf{T}_{\mathrm{AK}}$ -/

/-- Non-vacuity witness for `Provable`: the tautology $p_A \to p_A$ (over $\mathbb{N}$) has an
explicit closed $\mathbf{T}_{\mathrm{AK}}$-tableau using rule $[\land]$ and closure (i). -/
theorem provable_varA_imp_self :
    Provable ((AKFormula.varA (0 : ℕ)).imp (.varA 0) : AKFormula ℕ ℕ ℕ ℕ) := by
  rw [provable_iff]
  refine ⟨0, 0, by simp [AKFormula.imp_def], by simp [AKFormula.imp_def], ?_⟩
  let root : PrefixedFormula ℕ ℕ ℕ ℕ := ⟨0, 0, .and (.varA 0) (.neg (.varA 0))⟩
  have hroot : toNNFNeg ((AKFormula.varA (0 : ℕ)).imp (.varA 0) : AKFormula ℕ ℕ ℕ ℕ) =
      .and (.varA 0) (.neg (.varA 0)) := by
    simp [AKFormula.imp_def]
  rw [hroot]
  let ruleAt : List Bool → Option (RuleKind ℕ ℕ ℕ ℕ)
    | [] => some (.and 0 0 (.varA 0) (.neg (.varA 0)))
    | _ => none
  have hnone_ge2 : ∀ b b' rest, pathState root ruleAt (b :: b' :: rest) = none := by
    intro b b' rest
    rw [pathState_cons]
    cases pathState root ruleAt (b' :: rest) with
    | none => rfl
    | some st => rfl
  have hclosed_step1 : SetClosed (entriesFormulaSet
      [⟨root, false⟩, ⟨⟨0, 0, .varA 0⟩, false⟩, ⟨⟨0, 0, .neg (.varA 0)⟩, false⟩]) := by
    rw [setClosed_iff]
    left
    refine ⟨0, 0, 0, 0, ?_, ?_⟩ <;> simp [mem_entriesFormulaSet_iff]
  have hopen_root : ¬ SetClosed (entriesFormulaSet [⟨root, false⟩]) := by
    rw [setClosed_iff]
    rintro (⟨a, k, l, p, h1, _⟩ | ⟨a, b, k, p, h1, _⟩ |
      ⟨a, b, k, l, h1, _⟩ | ⟨a, b, k, l, h1, _⟩) <;>
      simp [mem_entriesFormulaSet_iff, root] at h1
  let T : Tableau root :=
    { ruleAt := ruleAt
      root_freshA := by simp [root]
      root_freshK := by simp [root]
      step_valid := by
        intro p hist past r hst hr
        cases p with
        | nil =>
          simp only [pathState_nil] at hst
          rcases Option.some.inj hst with ⟨rfl, rfl⟩
          simp only [ruleAt] at hr
          rcases Option.some.inj hr with rfl
          rw [RuleKind.applicable_iff, RuleKind.addsNew_iff]
          refine ⟨hopen_root, by simp [root], ?_⟩
          intro b c hc
          cases b
          · simp only [RuleKind.childEntries_and_false, Option.some.injEq] at hc
            subst hc
            refine ⟨⟨⟨0, 0, .varA 0⟩, false⟩, by simp, ?_⟩
            simp [mem_entriesFormulaSet_iff, root]
          · simp at hc
        | cons _ _ =>
          simp [ruleAt] at hr
      leaf_stopped := by
        intro p hist past hst hr
        cases p with
        | nil => simp [ruleAt] at hr
        | cons b rest =>
          cases rest with
          | nil =>
            cases b with
            | false =>
              simp only [pathState_cons, pathState_nil, ruleAt,
                RuleKind.childEntries_and_false] at hst
              rcases Option.some.inj hst with ⟨rfl, rfl⟩
              exact Or.inl hclosed_step1
            | true =>
              simp [pathState_cons, ruleAt] at hst
          | cons b' rest' =>
            rw [hnone_ge2 b b' rest'] at hst
            cases hst }
  refine ⟨T, ?_⟩
  rw [Tableau.isClosed_iff]
  intro Θ
  cases Θ with
  | finite p hLeaf =>
    rw [Tableau.isLeaf_iff] at hLeaf
    cases p with
    | nil =>
      have := hLeaf.2
      simp [T, ruleAt] at this
    | cons b rest =>
      cases rest with
      | nil =>
        cases b with
        | false =>
          rw [Tableau.Branch.isClosed_iff]
          apply setClosed_mono _ hclosed_step1
          rintro pf hpf
          rw [mem_entriesFormulaSet_iff] at hpf
          rcases hpf with ⟨e, he, rfl⟩
          rw [Tableau.Branch.mem_formulas_iff]
          refine ⟨e, ?_, rfl⟩
          rw [Tableau.Branch.mem_entries_finite]
          exact ⟨[⟨root, false⟩, ⟨⟨0, 0, .varA 0⟩, false⟩, ⟨⟨0, 0, .neg (.varA 0)⟩, false⟩],
            [.and 0 0 (.varA 0) (.neg (.varA 0))], rfl, he⟩
        | true =>
          have := hLeaf.1
          simp [T, pathState_cons, ruleAt] at this
      | cons b' rest' =>
        have hsome := hLeaf.1
        change (pathState root ruleAt (b :: b' :: rest')).isSome = true at hsome
        rw [hnone_ge2 b b' rest'] at hsome
        cases hsome
  | infinite β hInf =>
    have h2 := hInf 2
    change (pathState root ruleAt (β 1 :: β 0 :: [])).isSome = true at h2
    rw [hnone_ge2 (β 1) (β 0) []] at h2
    cases h2

end

end Papers.arxiv_2405_13398
