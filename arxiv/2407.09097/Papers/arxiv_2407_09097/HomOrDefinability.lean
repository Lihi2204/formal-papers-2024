module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.LFPRelativization
import CslibFrontier.Computability.Complexity.ImmermanVardi
import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint.Definability
import CslibFrontier.Logics.FirstOrder.Operator.Definability.Finite
import Mathlib.Tactic.FinCases

/-!
# Definability and Tractability of the Tractable OR-Construction (Lemma 3.11 & Corollary 3.12)

This module proves:
- **Corollary 3.12 (`cor_hom_or_definable`)**: `FO(LFP)`-definability of `CSP(OR_T[A₁, A₂])` from
  `FO(LFP)`-definability of `CSP(A₁)` and `CSP(A₂)`.
- **Lemma 3.11 (`lem_hom_or_tractable`)**: tractability (`∈ P`) of `CSP(OR_T[A₁, A₂])` when
  `CSP(A₁)` and `CSP(A₂)` are tractable, derived from Corollary 3.12 via the Immerman–Vardi
  theorem (`Cslib.Logic.FO.Ordered.lfpDefinable_iff_encodedLanguage_mem_P`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Cslib.Complexity

private def orLeftLHom (L₁ L₂ : Language.{0, 0}) [L₁.IsRelational] : L₁ →ᴸ orLang L₁ L₂ where
  onFunction {_} f := isEmptyElim f
  onRelation {_} R := OrRel.left R

private def orRightLHom (L₁ L₂ : Language.{0, 0}) [L₂.IsRelational] : L₂ →ᴸ orLang L₁ L₂ where
  onFunction {_} f := isEmptyElim f
  onRelation {_} R := OrRel.right R

private theorem isLeftVert_lfpDefinable {L₁ L₂ : Language.{0, 0}}
    (v₁ : Vocabulary L₁) :
    Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦ IsLeftVert (L₁ := L₁) (L₂ := L₂) M (v 0)) := by
  have hrel : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        ∃ i : Fin v₁.count, ∃ t : Fin (v₁.symbol i).1 → M,
          RelMap (L := orLang L₁ L₂) (OrRel.left (v₁.symbol i).2) t ∧ ∃ j, t j = v 0) := by
    refine Operator.PolarityDefinable.iEx fun i ↦ ?_
    refine Operator.PolarityDefinable.exs ?_
    have hAtom : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
        (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
        (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Fin 1 ⊕ Fin (v₁.symbol i).1 → M) ↦
          RelMap (L := orLang L₁ L₂) (OrRel.left (v₁.symbol i).2) (v ∘ Sum.inr)) :=
      (Operator.PolarityDefinable.ofFO
        (Relations.formula (L := Ordered.language (orLang L₁ L₂))
          (Sum.inl (OrRel.left (v₁.symbol i).2))
          (fun j : Fin (v₁.symbol i).1 ↦ Term.var (Sum.inr j)))).congr fun M v ↦ by
            simp only [Relations.formula, Relations.boundedFormula, Formula.Realize,
              Function.comp_def]
            rfl
    refine hAtom.conj ?_
    refine Operator.PolarityDefinable.iEx fun j ↦
      (Operator.PolarityDefinable.equal (.var (Sum.inr j)) (.var (Sum.inl 0)))
  have hsep : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        ∃ w : M, RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![v 0, w]) :=
    Operator.Definable.ex ((Operator.Definable.relation₂ (L := Ordered.language (orLang L₁ L₂))
      (policy := LFP.policy) (M := fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type))
      (I := fun _ ↦ LFP.interpretation) (ρ := fun _ ↦ Operator.RelEnv.empty)
      (Sum.inl OrRel.sep) (some (0 : Fin 1)) (none : Option (Fin 1))).congr fun _ _ ↦ Iff.rfl)
  refine (hrel.toDefinable.disj hsep).congr fun M v ↦ ?_
  rw [isLeftVert_iff]
  refine or_congr ⟨fun ⟨i, t, ht, hj⟩ ↦ ⟨(v₁.symbol i).1, (v₁.symbol i).2, t, ht, hj⟩, ?_⟩ Iff.rfl
  rintro ⟨r, R₁, t, ht, hj⟩
  refine ⟨v₁.symbol.symm ⟨r, R₁⟩, ?_⟩
  suffices ∀ (s : Σ k, L₁.Relations k) (hs : v₁.symbol (v₁.symbol.symm ⟨r, R₁⟩) = s)
      (u : Fin s.1 → M),
      RelMap (L := orLang L₁ L₂) (OrRel.left s.2) u → (∃ j, u j = v 0) →
      ∃ t' : Fin (v₁.symbol (v₁.symbol.symm ⟨r, R₁⟩)).1 → M,
        RelMap (L := orLang L₁ L₂) (OrRel.left (v₁.symbol (v₁.symbol.symm ⟨r, R₁⟩)).2) t' ∧
          ∃ j, t' j = v 0 from
    this ⟨r, R₁⟩ (v₁.symbol.apply_symm_apply ⟨r, R₁⟩) t ht hj
  rintro s rfl u hu hju
  exact ⟨u, hu, hju⟩

private theorem isRightVert_lfpDefinable {L₁ L₂ : Language.{0, 0}}
    (v₂ : Vocabulary L₂) :
    Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦ IsRightVert (L₁ := L₁) (L₂ := L₂) M (v 0)) := by
  have hrel : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        ∃ i : Fin v₂.count, ∃ t : Fin (v₂.symbol i).1 → M,
          RelMap (L := orLang L₁ L₂) (OrRel.right (v₂.symbol i).2) t ∧ ∃ j, t j = v 0) := by
    refine Operator.PolarityDefinable.iEx fun i ↦ ?_
    refine Operator.PolarityDefinable.exs ?_
    have hAtom : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
        (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
        (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Fin 1 ⊕ Fin (v₂.symbol i).1 → M) ↦
          RelMap (L := orLang L₁ L₂) (OrRel.right (v₂.symbol i).2) (v ∘ Sum.inr)) :=
      (Operator.PolarityDefinable.ofFO
        (Relations.formula (L := Ordered.language (orLang L₁ L₂))
          (Sum.inl (OrRel.right (v₂.symbol i).2))
          (fun j : Fin (v₂.symbol i).1 ↦ Term.var (Sum.inr j)))).congr fun M v ↦ by
            simp only [Relations.formula, Relations.boundedFormula, Formula.Realize,
              Function.comp_def]
            rfl
    refine hAtom.conj ?_
    refine Operator.PolarityDefinable.iEx fun j ↦
      (Operator.PolarityDefinable.equal (.var (Sum.inr j)) (.var (Sum.inl 0)))
  have hsep : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        ∃ w : M, RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![w, v 0]) :=
    Operator.Definable.ex ((Operator.Definable.relation₂ (L := Ordered.language (orLang L₁ L₂))
      (policy := LFP.policy) (M := fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type))
      (I := fun _ ↦ LFP.interpretation) (ρ := fun _ ↦ Operator.RelEnv.empty)
      (Sum.inl OrRel.sep) (none : Option (Fin 1)) (some (0 : Fin 1))).congr fun _ _ ↦ Iff.rfl)
  refine (hrel.toDefinable.disj hsep).congr fun M v ↦ ?_
  rw [isRightVert_iff]
  refine or_congr ⟨fun ⟨i, t, ht, hj⟩ ↦ ⟨(v₂.symbol i).1, (v₂.symbol i).2, t, ht, hj⟩, ?_⟩ Iff.rfl
  rintro ⟨r, R₂, t, ht, hj⟩
  refine ⟨v₂.symbol.symm ⟨r, R₂⟩, ?_⟩
  suffices ∀ (s : Σ k, L₂.Relations k) (hs : v₂.symbol (v₂.symbol.symm ⟨r, R₂⟩) = s)
      (u : Fin s.1 → M),
      RelMap (L := orLang L₁ L₂) (OrRel.right s.2) u → (∃ j, u j = v 0) →
      ∃ t' : Fin (v₂.symbol (v₂.symbol.symm ⟨r, R₂⟩)).1 → M,
        RelMap (L := orLang L₁ L₂) (OrRel.right (v₂.symbol (v₂.symbol.symm ⟨r, R₂⟩)).2) t' ∧
          ∃ j, t' j = v 0 from
    this ⟨r, R₂⟩ (v₂.symbol.apply_symm_apply ⟨r, R₂⟩) t ht hj
  rintro s rfl u hu hju
  exact ⟨u, hu, hju⟩

private theorem orAdj_lfpDefinable {L₁ L₂ : Language.{0, 0}}
    (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂) :
    Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦ orAdj (L₁ := L₁) (L₂ := L₂) M (v 0) (v 1)) := by
  have h1 : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦
        ∃ i : Fin v₁.count, ∃ t : Fin (v₁.symbol i).1 → M,
          RelMap (L := orLang L₁ L₂) (OrRel.left (v₁.symbol i).2) t ∧
            (∃ j₁, t j₁ = v 0) ∧ (∃ j₂, t j₂ = v 1)) := by
    refine Operator.PolarityDefinable.iEx fun i ↦ Operator.PolarityDefinable.exs ?_
    have hAtom : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
        (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
        (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Fin 2 ⊕ Fin (v₁.symbol i).1 → M) ↦
          RelMap (L := orLang L₁ L₂) (OrRel.left (v₁.symbol i).2) (v ∘ Sum.inr)) :=
      (Operator.PolarityDefinable.ofFO
        (Relations.formula (L := Ordered.language (orLang L₁ L₂))
          (Sum.inl (OrRel.left (v₁.symbol i).2))
          (fun j : Fin (v₁.symbol i).1 ↦ Term.var (Sum.inr j)))).congr fun M v ↦ by
            simp only [Relations.formula, Relations.boundedFormula, Formula.Realize,
              Function.comp_def]
            rfl
    refine hAtom.conj ?_
    exact (Operator.PolarityDefinable.iEx fun j₁ ↦
      Operator.PolarityDefinable.equal (.var (Sum.inr j₁)) (.var (Sum.inl 0))).conj
      (Operator.PolarityDefinable.iEx fun j₂ ↦
        Operator.PolarityDefinable.equal (.var (Sum.inr j₂)) (.var (Sum.inl 1)))
  have h2 : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦
        ∃ i : Fin v₂.count, ∃ t : Fin (v₂.symbol i).1 → M,
          RelMap (L := orLang L₁ L₂) (OrRel.right (v₂.symbol i).2) t ∧
            (∃ j₁, t j₁ = v 0) ∧ (∃ j₂, t j₂ = v 1)) := by
    refine Operator.PolarityDefinable.iEx fun i ↦ Operator.PolarityDefinable.exs ?_
    have hAtom : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
        (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
        (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Fin 2 ⊕ Fin (v₂.symbol i).1 → M) ↦
          RelMap (L := orLang L₁ L₂) (OrRel.right (v₂.symbol i).2) (v ∘ Sum.inr)) :=
      (Operator.PolarityDefinable.ofFO
        (Relations.formula (L := Ordered.language (orLang L₁ L₂))
          (Sum.inl (OrRel.right (v₂.symbol i).2))
          (fun j : Fin (v₂.symbol i).1 ↦ Term.var (Sum.inr j)))).congr fun M v ↦ by
            simp only [Relations.formula, Relations.boundedFormula, Formula.Realize,
              Function.comp_def]
            rfl
    refine hAtom.conj ?_
    exact (Operator.PolarityDefinable.iEx fun j₁ ↦
      Operator.PolarityDefinable.equal (.var (Sum.inr j₁)) (.var (Sum.inl 0))).conj
      (Operator.PolarityDefinable.iEx fun j₂ ↦
        Operator.PolarityDefinable.equal (.var (Sum.inr j₂)) (.var (Sum.inl 1)))
  have h3 := Operator.Definable.relation₂ (L := Ordered.language (orLang L₁ L₂))
    (policy := LFP.policy) (M := fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type))
    (I := fun _ ↦ LFP.interpretation) (ρ := fun _ ↦ Operator.RelEnv.empty)
    (Sum.inl OrRel.sep) (0 : Fin 2) 1
  have h4 := Operator.Definable.relation₂ (L := Ordered.language (orLang L₁ L₂))
    (policy := LFP.policy) (M := fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type))
    (I := fun _ ↦ LFP.interpretation) (ρ := fun _ ↦ Operator.RelEnv.empty)
    (Sum.inl OrRel.sep) (1 : Fin 2) 0
  refine (h1.toDefinable.disj (h2.toDefinable.disj (h3.disj h4))).congr fun M v ↦ ?_
  rw [orAdj_iff]
  refine or_congr ⟨fun ⟨i, t, ht, h⟩ ↦ ⟨(v₁.symbol i).1, (v₁.symbol i).2, t, ht, h⟩, ?_⟩
    (or_congr ⟨fun ⟨i, t, ht, h⟩ ↦ ⟨(v₂.symbol i).1, (v₂.symbol i).2, t, ht, h⟩, ?_⟩ Iff.rfl)
  · rintro ⟨r, R₁, t, ht, h⟩
    refine ⟨v₁.symbol.symm ⟨r, R₁⟩, ?_⟩
    suffices ∀ (s : Σ k, L₁.Relations k) (hs : v₁.symbol (v₁.symbol.symm ⟨r, R₁⟩) = s)
        (u : Fin s.1 → M),
        RelMap (L := orLang L₁ L₂) (OrRel.left s.2) u →
        ((∃ j₁, u j₁ = v 0) ∧ (∃ j₂, u j₂ = v 1)) →
        ∃ t' : Fin (v₁.symbol (v₁.symbol.symm ⟨r, R₁⟩)).1 → M,
          RelMap (L := orLang L₁ L₂) (OrRel.left (v₁.symbol (v₁.symbol.symm ⟨r, R₁⟩)).2) t' ∧
            (∃ j₁, t' j₁ = v 0) ∧ (∃ j₂, t' j₂ = v 1) from
      this ⟨r, R₁⟩ (v₁.symbol.apply_symm_apply ⟨r, R₁⟩) t ht h
    rintro s rfl u hu hju
    exact ⟨u, hu, hju⟩
  · rintro ⟨r, R₂, t, ht, h⟩
    refine ⟨v₂.symbol.symm ⟨r, R₂⟩, ?_⟩
    suffices ∀ (s : Σ k, L₂.Relations k) (hs : v₂.symbol (v₂.symbol.symm ⟨r, R₂⟩) = s)
        (u : Fin s.1 → M),
        RelMap (L := orLang L₁ L₂) (OrRel.right s.2) u →
        ((∃ j₁, u j₁ = v 0) ∧ (∃ j₂, u j₂ = v 1)) →
        ∃ t' : Fin (v₂.symbol (v₂.symbol.symm ⟨r, R₂⟩)).1 → M,
          RelMap (L := orLang L₁ L₂) (OrRel.right (v₂.symbol (v₂.symbol.symm ⟨r, R₂⟩)).2) t' ∧
            (∃ j₁, t' j₁ = v 0) ∧ (∃ j₂, t' j₂ = v 1) from
      this ⟨r, R₂⟩ (v₂.symbol.apply_symm_apply ⟨r, R₂⟩) t ht h
    rintro s rfl u hu hju
    exact ⟨u, hu, hju⟩

private theorem orConn_lfpDefinable {L₁ L₂ : Language.{0, 0}}
    (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂) :
    Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦ orConn (L₁ := L₁) (L₂ := L₂) M (v 0) (v 1)) := by
  let F (M : Ordered.Structure (orLang L₁ L₂)) (_ : Fin 2 → M) :
      Set (Fin 2 → M) →o Set (Fin 2 → M) :=
    { toFun := fun R ↦
        {q | q 0 = q 1 ∨ ∃ z : M, ![q 0, z] ∈ R ∧ orAdj (L₁ := L₁) (L₂ := L₂) M z (q 1)}
      monotone' := fun R₁ R₂ hR q hq ↦ by
        rcases hq with h | ⟨z, hz, hadj⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, hR hz, hadj⟩ }
  obtain ⟨φAdj, hwfAdj, hφAdj⟩ := orAdj_lfpDefinable v₁ v₂
  have hlfp : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦ (v ∘ ![0, 1]) ∈ (F M v).lfp) := by
    refine LFP.definable_lfp_vars F ![0, 1] ?_
    let J := (M : Ordered.Structure (orLang L₁ L₂)) × Set (Fin 2 → M)
    let ρ' : ∀ j : J, Operator.RelEnv [2] j.1 :=
      fun j ↦ Operator.RelEnv.cons j.2 Operator.RelEnv.empty
    refine (Operator.PolarityDefinable.equal (.var (Sum.inr 0)) (.var (Sum.inr 1))).disj ?_
    refine Operator.PolarityDefinable.ex ?_
    have hrel : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
        LFP.headMark true (fun j : J ↦ (j.1 : Type)) (fun _ ↦ LFP.interpretation) ρ'
        (fun j (v : Option (Fin 2 ⊕ Fin 2) → j.1) ↦ ![v (some (Sum.inr 0)), v none] ∈ j.2) := by
      refine ⟨.rel .here ![.var (some (Sum.inr 0)), .var none], rfl, rfl, fun j v ↦ ?_⟩
      simp only [Operator.Formula.realize_rel, ρ', Operator.RelEnv.cons]
      have ht : (fun k : Fin 2 ↦
          ((![.var (some (Sum.inr 0)), .var none] : Fin 2 →
            (Ordered.language (orLang L₁ L₂)).Term _) k).realize v) =
          ![v (some (Sum.inr 0)), v none] := by funext k; fin_cases k <;> rfl
      rw [ht]
    have hadj : Operator.PolarityDefinable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
        LFP.headMark true (fun j : J ↦ (j.1 : Type)) (fun _ ↦ LFP.interpretation) ρ'
        (fun j (v : Option (Fin 2 ⊕ Fin 2) → j.1) ↦
          orAdj (L₁ := L₁) (L₂ := L₂) j.1 (v none) (v (some (Sum.inr 1)))) :=
      definable_empty_to_polarity ⟨φAdj.relabel ![none, some (Sum.inr 1)], by simp [hwfAdj],
        fun j v ↦ by rw [Operator.Formula.realize_relabel, hφAdj]; rfl⟩
    exact hrel.conj hadj
  refine hlfp.congr fun M v ↦ ?_
  have hcomp : (v ∘ ![0, 1]) = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
  rw [hcomp, orConn_iff]
  constructor
  · intro hmem
    have hpre : F M v {q | Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) M) (q 0) (q 1)} ⊆
        {q | Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) M) (q 0) (q 1)} := by
      rintro q (heq | ⟨z, hz, hadj⟩)
      · change Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) M) (q 0) (q 1)
        rw [heq]
      · exact hz.tail hadj
    have hveq : ![v 0, v 1] = v := by funext k; fin_cases k <;> rfl
    exact (F M v).lfp_le hpre (hveq ▸ hmem)
  · intro hconn
    suffices ∀ y : M, Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) M) (v 0) y →
        ![v 0, y] ∈ (F M v).lfp from this (v 1) hconn
    intro y hy
    induction hy with
    | refl => rw [← (F M v).map_lfp]; exact Or.inl rfl
    | tail _ hadj ih => rw [← (F M v).map_lfp]; exact Or.inr ⟨_, ih, hadj⟩

private theorem csp_on_subset_lfpDefinable {L_src L_tgt : Language.{0, 0}}
    [L_tgt.IsRelational] [IsEmpty (L_tgt.Relations 0)]
    (v_tgt : Vocabulary L_tgt) (g : L_tgt →ᴸ L_src)
    (A : Type) [Finite A] [L_tgt.Structure A]
    (hA : Ordered.LFPDefinable (cspOrderedQuery L_tgt A))
    (P : ∀ M : Ordered.Structure L_src, M → Set M)
    (hP : Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty) (fun M (v : Fin 2 → M) ↦ v 1 ∈ P M (v 0))) :
    Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        let _ : L_tgt.Structure {u : M // u ∈ P M (v 0)} :=
          { funMap := fun fn ↦ isEmptyElim fn
            RelMap := fun R t ↦ RelMap (M := M) (g.onRelation R) (fun j ↦ (t j).val) }
        InCSP L_tgt A {u : M // u ∈ P M (v 0)}) := by
  obtain ⟨φP, hwfP, hφP⟩ := hP
  have hcard0 : Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦ ∀ u : M, u ∉ P M (v 0)) := by
    refine Operator.Definable.all ?_
    exact (Operator.Definable.of_formula (φP.relabel ![some 0, none]) (by simp [hwfP])).neg.congr
      fun M v ↦ by rw [Operator.Formula.realize_relabel, hφP]; rfl
  have hcard1 : Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        ∃ w : M, w ∈ P M (v 0) ∧ (∀ u : M, u ∈ P M (v 0) → u = w) ∧
          ∃ a : A, ∀ i : Fin v_tgt.count,
            RelMap (M := M) (g.onRelation (v_tgt.symbol i).2) (fun _ ↦ w) →
              RelMap (M := A) (v_tgt.symbol i).2 (fun _ ↦ a)) := by
    refine Operator.Definable.ex ?_
    have hwP : Operator.Definable (L := Ordered.language L_src) LFP.policy
        (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Option (Fin 1) → M) ↦ v none ∈ P M (v (some 0))) :=
      ⟨φP.relabel ![some 0, none], by simp [hwfP],
        fun M v ↦ by rw [Operator.Formula.realize_relabel, hφP]; rfl⟩
    have huniq : Operator.Definable (L := Ordered.language L_src) LFP.policy
        (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Option (Fin 1) → M) ↦ ∀ u : M, u ∈ P M (v (some 0)) → u = v none) := by
      refine Operator.Definable.all ?_
      exact (Operator.Definable.of_formula (φP.relabel ![some (some 0), none])
        (by simp [hwfP])).imp (Operator.Definable.var_eq none (some none)) |>.congr fun M v ↦ by
          rw [Operator.Formula.realize_relabel, hφP]; rfl
    have hhom1 : Operator.PolarityDefinable (L := Ordered.language L_src) LFP.policy
        (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) true
        (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Option (Fin 1) → M) ↦
          ∃ a : A, ∀ i : Fin v_tgt.count,
            RelMap (M := M) (g.onRelation (v_tgt.symbol i).2) (fun _ ↦ v none) →
              RelMap (M := A) (v_tgt.symbol i).2 (fun _ ↦ a)) := by
      refine Operator.PolarityDefinable.iEx fun a ↦ Operator.PolarityDefinable.iAll fun i ↦ ?_
      exact (Operator.PolarityDefinable.ofFO
        (Relations.formula (L := Ordered.language L_src)
          (Sum.inl (g.onRelation (v_tgt.symbol i).2)) (fun _ ↦ .var none))).imp
        (Operator.PolarityDefinable.constant (RelMap (M := A) (v_tgt.symbol i).2 (fun _ ↦ a)))
    exact hwP.conj (huniq.conj hhom1.toDefinable)
  have hcard2 := lfpDefinable_subset_relativize g P ⟨φP, hwfP, hφP⟩ hA
  refine (hcard0.disj (hcard1.disj hcard2)).congr fun M v ↦ ?_
  let _ : L_tgt.Structure {u : M // u ∈ P M (v 0)} :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun R t ↦ RelMap (M := M) (g.onRelation R) (fun j ↦ (t j).val) }
  let S := setFinset (P M (v 0))
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card := by omega
  constructor
  · rintro (h0 | ⟨w, hwP, huniq, a, ha⟩ | ⟨h2, hmem⟩)
    · rw [inCSP_iff]
      refine ⟨{ toFun := fun u ↦ False.elim (h0 u.1 u.2)
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R t _ ↦ ?_ }⟩
      cases r with
      | zero => exact isEmptyElim R
      | succ r => exact False.elim (h0 (t 0).1 (t 0).2)
    · rw [inCSP_iff]
      refine ⟨{ toFun := fun _ ↦ a
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R t ht ↦ ?_ }⟩
      have ht_eq : (fun j ↦ (t j).val) = fun _ ↦ w := funext fun j ↦ huniq (t j).1 (t j).2
      let i := v_tgt.symbol.symm ⟨r, R⟩
      have hsym : v_tgt.symbol i = ⟨r, R⟩ := v_tgt.symbol.apply_symm_apply ⟨r, R⟩
      change RelMap (M := M) (g.onRelation R) (fun j ↦ (t j).val) at ht
      rw [ht_eq] at ht
      suffices ∀ (s : Σ k, L_tgt.Relations k) (hs : v_tgt.symbol i = s),
          RelMap (M := M) (g.onRelation s.2) (fun _ ↦ w) →
          RelMap (M := A) s.2 (fun _ ↦ a) from this ⟨r, R⟩ hsym ht
      rintro s rfl hsM
      exact ha i hsM
    · rw [mem_cspOrderedQuery] at hmem
      let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let eSub : inducedOrdStruct g M S h2 ≃[L_tgt] {u : M // u ∈ P M (v 0)} :=
        { toFun := fun j ↦ ⟨(e j).val, mem_setFinset.mp (e j).2⟩
          invFun := fun u ↦ e.symm ⟨u.1, mem_setFinset.mpr u.2⟩
          left_inv := fun j ↦ e.symm_apply_apply j
          right_inv := fun u ↦ by
            dsimp only
            exact Subtype.ext (congrArg (Subtype.val : S → Fin M.size)
              (e.apply_symm_apply ⟨u.1, mem_setFinset.mpr u.2⟩))
          map_fun' := fun fn ↦ isEmptyElim fn
          map_rel' := fun _ _ ↦ Iff.rfl }
      exact (inCSP_iff_of_equiv eSub).mp hmem
  · intro hCSP
    rcases hcard_cases with h0 | h1 | h2
    · left
      intro u hu
      have hne : S.Nonempty := ⟨u, mem_setFinset.mpr hu⟩
      exact absurd h0 (Finset.card_pos.mpr hne).ne'
    · right; left
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hwP : w ∈ P M (v 0) := by
        have : w ∈ S := by rw [hw]; simp
        exact mem_setFinset.mp this
      have huniq : ∀ u : M, u ∈ P M (v 0) → u = w := fun u hu ↦ by
        have : u ∈ S := mem_setFinset.mpr hu
        rw [hw, Finset.mem_singleton] at this; exact this
      obtain ⟨f⟩ := inCSP_iff.mp hCSP
      refine ⟨w, hwP, huniq, f ⟨w, hwP⟩, fun i hi ↦ ?_⟩
      exact f.map_rel' (v_tgt.symbol i).2 (fun _ ↦ ⟨w, hwP⟩) hi
    · right; right
      refine ⟨h2, ?_⟩
      rw [mem_cspOrderedQuery]
      let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let eSub : inducedOrdStruct g M S h2 ≃[L_tgt] {u : M // u ∈ P M (v 0)} :=
        { toFun := fun j ↦ ⟨(e j).val, mem_setFinset.mp (e j).2⟩
          invFun := fun u ↦ e.symm ⟨u.1, mem_setFinset.mpr u.2⟩
          left_inv := fun j ↦ e.symm_apply_apply j
          right_inv := fun u ↦ by
            dsimp only
            exact Subtype.ext (congrArg (Subtype.val : S → Fin M.size)
              (e.apply_symm_apply ⟨u.1, mem_setFinset.mpr u.2⟩))
          map_fun' := fun fn ↦ isEmptyElim fn
          map_rel' := fun _ _ ↦ Iff.rfl }
      exact (inCSP_iff_of_equiv eSub).mpr hCSP

/-- **Corollary 3.12 (`cor:hom-or-definable`)**: If `CSP(A₁)` and `CSP(A₂)` are `FO(LFP)`-definable
over finite relational vocabularies, then `CSP(OR_T[A₁, A₂])` is `FO(LFP)`-definable. -/
theorem cor_hom_or_definable {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂)
    (A₁ A₂ : Type) [Finite A₁] [Finite A₂]
    [L₁.Structure A₁] [L₂.Structure A₂]
    (h₁ : Ordered.LFPDefinable (cspOrderedQuery L₁ A₁))
    (h₂ : Ordered.LFPDefinable (cspOrderedQuery L₂ A₂)) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    Ordered.LFPDefinable (cspOrderedQuery (orLang L₁ L₂) (OrElem A₁ A₂)) := by
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  have hL := isLeftVert_lfpDefinable (L₂ := L₂) v₁
  have hR := isRightVert_lfpDefinable (L₁ := L₁) v₂
  have hC := orConn_lfpDefinable v₁ v₂
  have hNoBoth : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (_ : Empty → M) ↦
        ∀ x : M, ¬ (IsLeftVert (L₁ := L₁) (L₂ := L₂) M x ∧
          IsRightVert (L₁ := L₁) (L₂ := L₂) M x)) := by
    refine Operator.Definable.all ?_
    exact ((hL.relabel (fun _ : Fin 1 ↦ (none : Option Empty))).conj
      (hR.relabel (fun _ : Fin 1 ↦ (none : Option Empty)))).neg
  have hPL : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦
        orConn (L₁ := L₁) (L₂ := L₂) M (v 0) (v 1) ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) M (v 1)) :=
    hC.conj (hL.relabel (fun _ : Fin 1 ↦ (1 : Fin 2)))
  have hPR : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 2 → M) ↦
        orConn (L₁ := L₁) (L₂ := L₂) M (v 0) (v 1) ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) M (v 1)) :=
    hC.conj (hR.relabel (fun _ : Fin 1 ↦ (1 : Fin 2)))
  have hCSPL := csp_on_subset_lfpDefinable v₁ (orLeftLHom L₁ L₂) A₁ h₁
    (fun M p ↦ {u | orConn (L₁ := L₁) (L₂ := L₂) M p u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) M u})
    hPL
  have hCSPR := csp_on_subset_lfpDefinable v₂ (orRightLHom L₁ L₂) A₂ h₂
    (fun M p ↦ {u | orConn (L₁ := L₁) (L₂ := L₂) M p u ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) M u})
    hPR
  have hComp : Operator.Definable (L := Ordered.language (orLang L₁ L₂)) LFP.policy
      (fun M : Ordered.Structure (orLang L₁ L₂) ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (_ : Empty → M) ↦
        ∀ v : M,
          (let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
              {u : M | orConn (L₁ := L₁) (L₂ := L₂) M v u ∧
                IsLeftVert (L₁ := L₁) (L₂ := L₂) M u}
           InCSP L₁ A₁ {u : M // orConn (L₁ := L₁) (L₂ := L₂) M v u ∧
              IsLeftVert (L₁ := L₁) (L₂ := L₂) M u}) ∨
          (let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
              {u : M | orConn (L₁ := L₁) (L₂ := L₂) M v u ∧
                IsRightVert (L₁ := L₁) (L₂ := L₂) M u}
           InCSP L₂ A₂ {u : M // orConn (L₁ := L₁) (L₂ := L₂) M v u ∧
              IsRightVert (L₁ := L₁) (L₂ := L₂) M u})) := by
    refine Operator.Definable.all ?_
    exact (hCSPL.relabel (fun _ : Fin 1 ↦ (none : Option Empty))).disj
      (hCSPR.relabel (fun _ : Fin 1 ↦ (none : Option Empty)))
  obtain ⟨φ, hwf, hφ⟩ := hNoBoth.conj hComp
  refine ⟨⟨φ, hwf⟩, fun M ↦ ?_⟩
  rw [mem_cspOrderedQuery]
  exact (orTractable_inCSP_iff_components (L₁ := L₁) (L₂ := L₂) (A₁ := A₁) (A₂ := A₂)
    (C := M)).trans (hφ M Empty.elim).symm

/-- **Lemma 3.11 (`lem:hom-or-tractable`)**: If `CSP(A₁)` and `CSP(A₂)` are tractable (`∈ P`),
then `CSP(OR_T[A₁, A₂])` is tractable (`∈ P`). -/
theorem lem_hom_or_tractable {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂)
    (A₁ A₂ : Type) [Finite A₁] [Finite A₂]
    [L₁.Structure A₁] [L₂.Structure A₂]
    (h₁ : (cspOrderedQuery L₁ A₁).encodedLanguage v₁ ∈ P encStructure)
    (h₂ : (cspOrderedQuery L₂ A₂).encodedLanguage v₂ ∈ P encStructure) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    (cspOrderedQuery (orLang L₁ L₂) (OrElem A₁ A₂)).encodedLanguage (orVocabulary v₁ v₂) ∈
      P encStructure := by
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  rw [← Ordered.lfpDefinable_iff_encodedLanguage_mem_P] at h₁ h₂ ⊢
  exact cor_hom_or_definable v₁ v₂ A₁ A₂ h₁ h₂

end Papers.arxiv_2407_09097
