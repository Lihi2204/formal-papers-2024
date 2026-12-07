module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt and David Pym,
   "Base-extension Semantics for S5 Modal Logic", arXiv:2403.19431 (v3),
   https://arxiv.org/abs/2403.19431v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19431.Countermodel

/-!
# Soundness of Multi-Agent $S5$ Base-Extension Semantics

This module formalizes Section 5 (Theorem 5.4, *Soundness*) of Timo Eckhardt and David Pym,
*Base-extension Semantics for S5 Modal Logic* (`arXiv:2403.19431v3`), proving the world-base
Truth Lemma (`s5Supports_worldBase_iff`), soundness of multi-agent $S5$ base-extension validity
over any infinite atom type `P` (`s5Proof_of_s5BValid`), the full soundness and completeness
equivalence (`s5BValid_iff_s5Proof`), sharpness counterexamples over all finite atom types
(`not_soundness_of_unit`, `not_soundness_of_finite`), and compiling counterexamples to both the
literal and consistency-guarded inductive relations of Appendix Step (iii)
(`not_isModalRel_appendixStepIIIRel`, `not_truth_lemma_appendixStepIIIRelGuarded`).

## Main declarations

- `Papers.arxiv_2403_19431.BaseExtension.s5Supports_worldBase_iff`,
  `Papers.arxiv_2403_19431.BaseExtension.s5Proof_of_s5BValid`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_iff_s5Proof`.
- `Papers.arxiv_2403_19431.BaseExtension.not_soundness_of_unit`,
  `Papers.arxiv_2403_19431.BaseExtension.not_soundness_of_finite`.
- `Papers.arxiv_2403_19431.BaseExtension.appendixStepIIIRel`,
  `Papers.arxiv_2403_19431.BaseExtension.not_isModalRel_appendixStepIIIRel`,
  `Papers.arxiv_2403_19431.BaseExtension.appendixStepIIIRelGuarded`,
  `Papers.arxiv_2403_19431.BaseExtension.not_truth_lemma_appendixStepIIIRelGuarded`.

## Source correspondence

Corresponds to `S5-igpl_1_.tex` (`arXiv:2403.19431v3`):

- Section 5, Theorem 5.4 (Soundness, `lines 917–940`) & Appendix Steps (v)–(vi)
  (`lines 1340–1342, 1446–1459`): `s5Supports_worldBase_iff`, `s5Proof_of_s5BValid`,
  `s5BValid_iff_s5Proof`.

## Formalization Notes

1. Theorem 5.4 (`line 917`) omits the atom-set cardinality hypothesis from its statement while
   Appendix Step (i) (`line 1344`) assumes infinitely many atomic formulas. `s5Proof_of_s5BValid`
   and `s5BValid_iff_s5Proof` make `[Infinite P]` explicit; `not_soundness_of_unit` and
   `not_soundness_of_finite` prove sharpness across all `[Finite P]`.
2. See `README.md#formalization-notes` for the documented discrepancies in Appendix Step (iii)
   (`lines 1366–1386`) and Step (ii) (`line 1359`) of `S5-igpl_1_.tex`, witnessed here by
   `not_isModalRel_appendixStepIIIRel` and `not_truth_lemma_appendixStepIIIRelGuarded`.
-/

public section

namespace Papers.arxiv_2403_19431

namespace BaseExtension

open EpistemicModal

universe u v

/-! ### Truth Lemma, Soundness, and Finite Sharpness -/

section Soundness

variable {A : Type v} {P : Type u}

/-- Truth Lemma: for every epistemic formula `ψ` and world `w : Fin n`, `ψ` holds in
`S5Supports (countermodelRel M φ f)` at `worldBase M φ f w` iff `ψ` is satisfied at world `w` in
`cellModel M φ f`. -/
theorem s5Supports_worldBase_iff {n : ℕ} {M : MultiModel A P (Fin n)} (hM : M.frame.IsS5Frame)
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (ψ : EpistemicFormula A P) (w : Fin n) :
    S5Supports (countermodelRel M φ f) (worldBase M φ f w) ψ ↔
      ψ.Satisfies (cellModel M φ f) w := by
  have hRel := isS5ModalRelFamily_countermodelRel hM φ f
  induction ψ generalizing w with
  | var p => simp [s5Supports_var, closure_worldBase]
  | bot => exact ⟨fun h ↦ False.elim (isConsistent_worldBase M φ f w h), False.elim⟩
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [(isMaxCon_worldBase M φ f w).s5Supports_imp_iff hRel.toIsModalRelFamily,
      EpistemicFormula.satisfies_imp]
    exact imp_congr (ih₁ w) (ih₂ w)
  | know a ψ ih =>
    simp only [s5Supports_know, EpistemicFormula.satisfies_know]
    refine ⟨fun h v hwv ↦ (ih v).mp (h (worldBase M φ f v)
      ((mem_countermodelRel_worldBase_iff hM φ f a w (worldBase M φ f v)).mpr
        ⟨v, hwv, rfl⟩)), fun h C hrel ↦ ?_⟩
    obtain ⟨v, hwv, rfl⟩ := (mem_countermodelRel_worldBase_iff hM φ f a w C).mp hrel
    exact (ih v).mpr (h v hwv)

/-- Soundness of base-extension semantics: over an infinite atom type `P`, every formula
`φ : EpistemicFormula A P` valid in multi-agent $S5$ base-extension semantics is provable in the
multi-agent $S5$ Hilbert proof system. -/
theorem s5Proof_of_s5BValid [Infinite P] {φ : EpistemicFormula A P} (hv : S5BValid φ) :
    S5Proof φ := by
  by_contra hnp
  obtain ⟨n, M, w, hM, hnSat⟩ := exists_finite_s5_countermodel hnp
  obtain ⟨f⟩ := exists_cellEmbedding (A := A) n φ
  have hRel := isS5ModalRelFamily_countermodelRel hM φ f
  have hSup : S5Supports (countermodelRel M φ f) (worldBase M φ f w) φ :=
    hv (countermodelRel M φ f) hRel (worldBase M φ f w)
  have hSatCell : φ.Satisfies (cellModel M φ f) w :=
    (s5Supports_worldBase_iff hM φ f φ w).mp hSup
  exact hnSat ((satisfies_cellModel_iff M φ f w).mp hSatCell)

/-- Soundness and Completeness equivalence for multi-agent $S5$ base-extension semantics over any
infinite atom type `P` and arbitrary agent type `A`. -/
theorem s5BValid_iff_s5Proof [Infinite P] {φ : EpistemicFormula A P} :
    S5BValid φ ↔ S5Proof φ := ⟨s5Proof_of_s5BValid, s5Proof_s5BValid⟩

/-- Sharpness of `[Infinite P]` for soundness on `P = Unit`: `¬ var ()` is valid in $S5$
base-extension semantics yet unprovable in `S5`. -/
theorem not_soundness_of_unit :
    S5BValid ((EpistemicFormula.var ()).neg : EpistemicFormula A Unit) ∧
      ¬ S5Proof ((EpistemicFormula.var ()).neg : EpistemicFormula A Unit) := by
  refine ⟨fun _ _ B C _ hvar ↦ ?_, fun hp ↦ ?_⟩
  · intro _
    exact hvar
  · let M : MultiModel A Unit Unit := ⟨⟨fun _ ↦ Set.univ⟩, fun _ ↦ Set.univ⟩
    have hS5 : M.frame.IsS5Frame := fun _ ↦
      ⟨SetRel.isRefl_univ, SetRel.isTrans_univ,
        @SetRel.isEuclidean_of_isSymm_of_isTrans Unit Set.univ
          SetRel.isSymm_univ SetRel.isTrans_univ⟩
    exact hp.sound Unit M hS5 () trivial

private lemma s5Supports_and_iff {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B : Base P} (hMax : IsMaxCon B) {φ ψ : EpistemicFormula A P} :
    S5Supports R B (φ.and ψ) ↔ S5Supports R B φ ∧ S5Supports R B ψ := by
  rw [EpistemicFormula.and_def, hMax.s5Supports_neg_iff hR, hMax.s5Supports_imp_iff hR,
    hMax.s5Supports_neg_iff hR]
  tauto

private lemma s5Supports_foldr_and_iff {R : A → SetRel (Base P) (Base P)}
    (hR : IsModalRelFamily R) {B : Base P} (hMax : IsMaxCon B) (l : List P) :
    S5Supports R B
        (l.foldr (fun p acc ↦ (EpistemicFormula.var p).and acc) EpistemicFormula.top) ↔
      ∀ p ∈ l, p ∈ closure B := by
  induction l with
  | nil => simp [s5Supports_top]
  | cons a t ih =>
    rw [List.foldr_cons, s5Supports_and_iff hR hMax, s5Supports_var, ih]
    simp

/-- Over any finite atom type `P`, soundness of base-extension validity into `S5Proof` fails
(`¬ ∀ φ, S5BValid φ → S5Proof φ`): the negation of the conjunction of all atoms is base-extension
valid yet unprovable in `S5`. -/
theorem not_soundness_of_finite [Finite P] :
    ∃ φ : EpistemicFormula A P, S5BValid φ ∧ ¬ S5Proof φ := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let allAtoms : List P := (Finset.univ : Finset P).toList
  let conjAll : EpistemicFormula A P :=
    allAtoms.foldr (fun p acc ↦ (EpistemicFormula.var p).and acc) EpistemicFormula.top
  refine ⟨conjAll.neg, ?_, fun hp ↦ ?_⟩
  · rw [s5BValid_iff_forall_isMaxCon]
    intro R hR B hMax
    rw [hMax.s5Supports_neg_iff hR.toIsModalRelFamily,
      s5Supports_foldr_and_iff hR.toIsModalRelFamily hMax]
    intro hall
    exact hMax.isConsistent fun p ↦ hall p (Finset.mem_toList.mpr (Finset.mem_univ p))
  · let M : MultiModel A P Unit := ⟨⟨fun _ ↦ Set.univ⟩, fun _ ↦ Set.univ⟩
    have hS5 : M.frame.IsS5Frame := fun _ ↦
      ⟨SetRel.isRefl_univ, SetRel.isTrans_univ,
        @SetRel.isEuclidean_of_isSymm_of_isTrans Unit Set.univ
          SetRel.isSymm_univ SetRel.isTrans_univ⟩
    have hsat : conjAll.neg.Satisfies M () := hp.sound Unit M hS5 ()
    refine hsat ?_
    have hfold : ∀ l : List P,
        (l.foldr (fun p acc ↦ (EpistemicFormula.var p).and acc)
          EpistemicFormula.top).Satisfies M () := by
      intro l
      induction l with
      | nil => simp [EpistemicFormula.top_def]
      | cons a t ih =>
        rw [List.foldr_cons, EpistemicFormula.satisfies_and]
        exact ⟨trivial, ih⟩
    exact hfold allAtoms

/-! ### Counterexamples to Inductive Candidate Relations on Bases -/

/-- Literal inductive relation on `Base P` generated from a finite `S5`-model `M` and `worldBase`
map $w \mapsto \mathscr{B}_w$ via world accessibility, inconsistent-pair saturation,
unique/multi-maxcon downward lifting, and an unguarded no-pair clause, closed under reflexivity,
transitivity, and Euclideanness. -/
inductive appendixStepIIIRel {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (a : A) : Base P → Base P → Prop
  /-- World-accessibility transfer `(w, v) ∈ R_a ↦ (worldBase w, worldBase v)`. -/
  | world (w v : Fin n) : (w, v) ∈ M.frame.rel a →
      appendixStepIIIRel M φ f a (worldBase M φ f w) (worldBase M φ f v)
  /-- Saturation across all pairs of inconsistent bases. -/
  | incon (B C : Base P) : IsInconsistent B → IsInconsistent C →
      appendixStepIIIRel M φ f a B C
  /-- Sub-bases with unique maximally consistent supersets `worldBase w` and `worldBase v`. -/
  | unique (B C : Base P) (w v : Fin n) :
      (∃! M₁ : Base P, B ⊂ M₁ ∧ IsMaxCon M₁) →
      (∃! M₂ : Base P, C ⊂ M₂ ∧ IsMaxCon M₂) →
      B ⊂ worldBase M φ f w → C ⊂ worldBase M φ f v →
      (w, v) ∈ M.frame.rel a → appendixStepIIIRel M φ f a B C
  /-- Literal multi-maxcon sub-base clause with `worldBase v ⊃ B`. -/
  | multi (B C : Base P) (w v : Fin n) :
      worldBase M φ f w ⊃ B → worldBase M φ f v ⊃ B → (w, v) ∈ M.frame.rel a →
      (∃ B' : Base P, B ⊂ B' ∧ IsMaxCon B' ∧ B' ≠ worldBase M φ f w) →
      (∃ C' : Base P, C ⊂ C' ∧ IsMaxCon C' ∧ C' ≠ worldBase M φ f v) →
      appendixStepIIIRel M φ f a B C
  /-- Unguarded no-pair clause relating consistent `B` to `C` whenever no `(w, v)` covers `(B, C)`.
  -/
  | noPair (B C : Base P) : IsConsistent B →
      (¬ ∃ w v : Fin n, B ⊆ worldBase M φ f w ∧ C ⊆ worldBase M φ f v) →
      appendixStepIIIRel M φ f a B C
  /-- Reflexive closure. -/
  | refl (B : Base P) : appendixStepIIIRel M φ f a B B
  /-- Transitive closure. -/
  | trans (B C D : Base P) : appendixStepIIIRel M φ f a B C →
      appendixStepIIIRel M φ f a C D → appendixStepIIIRel M φ f a B D
  /-- Euclidean closure. -/
  | euc (B C D : Base P) : appendixStepIIIRel M φ f a B C →
      appendixStepIIIRel M φ f a B D → appendixStepIIIRel M φ f a C D

/-- Compiling counterexample showing that the unguarded `noPair` clause in `appendixStepIIIRel`
violates `IsModalRel.consistent_rel` on a genuine `2`-world `S5`-model over `ℕ` by relating `∅` to
the inconsistent base `Set.univ`. -/
theorem not_isModalRel_appendixStepIIIRel :
    ∃ (M : MultiModel Unit ℕ (Fin 2)) (φ : EpistemicFormula Unit ℕ)
      (f : (Fin 2 → Bool) × ℕ ↪ (φ.varSetᶜ : Set ℕ)),
      M.frame.IsS5Frame ∧
        ¬ IsModalRel {p : Base ℕ × Base ℕ | appendixStepIIIRel M φ f () p.1 p.2} := by
  let M : MultiModel Unit ℕ (Fin 2) := ⟨⟨fun _ ↦ SetRel.id⟩, fun _ ↦ {0}⟩
  have hS5 : M.frame.IsS5Frame := fun _ ↦
    ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩,
      SetRel.isEuclidean_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂⟩
  let φ : EpistemicFormula Unit ℕ := .var 0
  obtain ⟨f⟩ := exists_cellEmbedding (A := Unit) 2 φ
  refine ⟨M, φ, f, hS5, fun hMod ↦ ?_⟩
  have hrel : ((∅ : Base ℕ), (Set.univ : Base ℕ)) ∈
      ({p : Base ℕ × Base ℕ | appendixStepIIIRel M φ f () p.1 p.2} :
        SetRel (Base ℕ) (Base ℕ)) := by
    refine appendixStepIIIRel.noPair ∅ Set.univ isConsistent_empty ?_
    rintro ⟨_, v, _, hUv⟩
    exact not_isConsistent_univ ((isConsistent_worldBase M φ f v).subset hUv)
  exact hMod.consistent_rel ∅ isConsistent_empty Set.univ hrel isInconsistent_univ

/-- Consistency-guarded variant of `appendixStepIIIRel` repairing `worldBase v ⊃ C` in `multi` and
requiring `IsConsistent C` in `noPair`. -/
inductive appendixStepIIIRelGuarded {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (a : A) : Base P → Base P → Prop
  /-- World-accessibility transfer `(w, v) ∈ R_a ↦ (worldBase w, worldBase v)`. -/
  | world (w v : Fin n) : (w, v) ∈ M.frame.rel a →
      appendixStepIIIRelGuarded M φ f a (worldBase M φ f w) (worldBase M φ f v)
  /-- Saturation across all pairs of inconsistent bases. -/
  | incon (B C : Base P) : IsInconsistent B → IsInconsistent C →
      appendixStepIIIRelGuarded M φ f a B C
  /-- Sub-bases with unique maximally consistent supersets `worldBase w` and `worldBase v`. -/
  | unique (B C : Base P) (w v : Fin n) :
      (∃! M₁ : Base P, B ⊂ M₁ ∧ IsMaxCon M₁) →
      (∃! M₂ : Base P, C ⊂ M₂ ∧ IsMaxCon M₂) →
      B ⊂ worldBase M φ f w → C ⊂ worldBase M φ f v →
      (w, v) ∈ M.frame.rel a → appendixStepIIIRelGuarded M φ f a B C
  /-- Repaired multi-maxcon sub-base clause with `worldBase v ⊃ C`. -/
  | multi (B C : Base P) (w v : Fin n) :
      worldBase M φ f w ⊃ B → worldBase M φ f v ⊃ C → (w, v) ∈ M.frame.rel a →
      (∃ B' : Base P, B ⊂ B' ∧ IsMaxCon B' ∧ B' ≠ worldBase M φ f w) →
      (∃ C' : Base P, C ⊂ C' ∧ IsMaxCon C' ∧ C' ≠ worldBase M φ f v) →
      appendixStepIIIRelGuarded M φ f a B C
  /-- Consistency-guarded no-pair clause relating consistent `B, C` when no `(w, v)` covers both.
  -/
  | noPair (B C : Base P) : IsConsistent B → IsConsistent C →
      (¬ ∃ w v : Fin n, B ⊆ worldBase M φ f w ∧ C ⊆ worldBase M φ f v) →
      appendixStepIIIRelGuarded M φ f a B C
  /-- Reflexive closure. -/
  | refl (B : Base P) : appendixStepIIIRelGuarded M φ f a B B
  /-- Transitive closure. -/
  | trans (B C D : Base P) : appendixStepIIIRelGuarded M φ f a B C →
      appendixStepIIIRelGuarded M φ f a C D → appendixStepIIIRelGuarded M φ f a B D
  /-- Euclidean closure. -/
  | euc (B C D : Base P) : appendixStepIIIRelGuarded M φ f a B C →
      appendixStepIIIRelGuarded M φ f a B D → appendixStepIIIRelGuarded M φ f a C D

/-- Even with `worldBase v ⊃ C` in `multi` and `IsConsistent C` in `noPair`, `noPair` combined with
`trans` collapses non-accessible world-bases `(worldBase 0, worldBase 1)` through an outside
consistent base `D`, refuting world-base truth equivalence for `K_a (.var 0)` on a discrete
`2`-world `S5`-model over `ℕ`. -/
theorem not_truth_lemma_appendixStepIIIRelGuarded :
    ∃ (M : MultiModel Unit ℕ (Fin 2)) (φ ψ : EpistemicFormula Unit ℕ)
      (f : (Fin 2 → Bool) × ℕ ↪ (φ.varSetᶜ : Set ℕ)),
      M.frame.IsS5Frame ∧
        ψ.Satisfies (cellModel M φ f) 0 ∧
        ¬ S5Supports (fun a ↦ {p | appendixStepIIIRelGuarded M φ f a p.1 p.2})
            (worldBase M φ f 0) ψ := by
  let M : MultiModel Unit ℕ (Fin 2) := ⟨⟨fun _ ↦ SetRel.id⟩, fun _ ↦ {0}⟩
  have hS5 : M.frame.IsS5Frame := fun _ ↦
    ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩,
      SetRel.isEuclidean_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂⟩
  let φ : EpistemicFormula Unit ℕ := .var 0
  obtain ⟨f⟩ := exists_cellEmbedding (A := Unit) 2 φ
  let D : Base ℕ := {r | ∃ u : Fin 2, r = ⟨∅, freshAtom f u⟩}
  have hDcons : IsConsistent D := by
    refine isConsistent_iff_exists_not_mem_closure.mpr ⟨0, fun h0 ↦ ?_⟩
    have hcl : closure D ⊆ {p : ℕ | ∃ u : Fin 2, p = freshAtom f u} :=
      closure_subset_of_isClosedUnder (by rintro _ ⟨u, rfl⟩ _; exact ⟨u, rfl⟩)
    obtain ⟨u, hu⟩ := hcl h0
    exact freshAtom_notMem_varSet f u (by simp [φ, ← hu])
  have hDnot : ∀ u : Fin 2, ¬ (D ⊆ worldBase M φ f u) := fun u hsub ↦ by
    have hmem : freshAtom f u ∈ closure (worldBase M φ f u) :=
      mem_closure_of_axiom (hsub ⟨u, rfl⟩)
    exact freshAtom_notMem_worldVal_self M φ f u (by simpa using hmem)
  have h0D : appendixStepIIIRelGuarded M φ f () (worldBase M φ f 0) D :=
    .noPair _ _ (isConsistent_worldBase M φ f 0) hDcons fun ⟨_, v, _, hDv⟩ ↦ hDnot v hDv
  have hD1 : appendixStepIIIRelGuarded M φ f () D (worldBase M φ f 1) :=
    .noPair _ _ hDcons (isConsistent_worldBase M φ f 1) fun ⟨w, _, hDw, _⟩ ↦ hDnot w hDw
  have h01 : appendixStepIIIRelGuarded M φ f () (worldBase M φ f 0) (worldBase M φ f 1) :=
    .trans _ _ _ h0D hD1
  refine ⟨M, φ, .know () (.var 0), f, hS5, ?_, fun hsup ↦ ?_⟩
  · intro v hv
    change ((0 : Fin 2), v) ∈ (SetRel.id : SetRel (Fin 2) (Fin 2)) at hv
    subst hv
    have h0mem : (0 : ℕ) ∈ φ.varSet := by simp [φ]
    rw [EpistemicFormula.satisfies_var, mem_cellModel_val_of_varSet M φ f h0mem]
    rfl
  · have h1 : (0 : ℕ) ∈ closure (worldBase M φ f 1) := hsup (worldBase M φ f 1) h01
    have h0mem : (0 : ℕ) ∈ φ.varSet := by simp [φ]
    rw [closure_worldBase, mem_worldVal_iff, mem_cellModel_val_of_varSet M φ f h0mem] at h1
    change (1 : Fin 2) = 0 at h1
    exact absurd (congrArg Fin.val h1) (by decide)

end Soundness

end BaseExtension

end Papers.arxiv_2403_19431
