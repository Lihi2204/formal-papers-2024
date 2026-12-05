module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16133.ProofSystem
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Consistency, Maximal Consistency, and $\exists$-Saturated Lindenbaum Extensions

This module formalizes local syntactic derivability $T \vdash_{\mathsf{FOL\BOX}} A$,
$\mathsf{FOL\BOX}$-consistency, maximal $\mathsf{FOL\BOX}$-consistent sets, $\exists$-saturated
sets, the canonical world carrier $\mathcal{MC}$, Zorn's-lemma maximal consistent extension, the
modal diamond consistency lemma, and transfinite well-ordered Henkin-Lindenbaum extension to
$\exists$-saturated maximal $\mathsf{FOL\BOX}$-consistent sets.

## Main declarations

- `Papers.arxiv_2406_16133.impChain`, `Derives`: iterated implication and local syntactic
  derivability from hypotheses via Modus Ponens over $\mathsf{FOL\BOX}$ theses.
- `Papers.arxiv_2406_16133.Consistent`, `IsMaxConsistent`, `IsExistsSaturated`: syntactic
  consistency, maximal consistency, and $\exists$-saturation.
- `Papers.arxiv_2406_16133.MC`: the type $\mathcal{MC}$ of $\exists$-saturated maximal
  $\mathsf{FOL\BOX}$-consistent sets.
- `Papers.arxiv_2406_16133.exists_maxConsistent`: every consistent set extends to a maximal
  consistent set satisfying `(\Gamma_\vdash)`, `(\Gamma_\neg)`, and `(\Gamma_\to)`.
- `Papers.arxiv_2406_16133.consistent_boxPreimage_insert`: if $\Gamma$ is consistent and
  $\POS A \in \Gamma$, then $\{B \colon \BOX B \in \Gamma\} \cup \{A\}$ is consistent.
- `Papers.arxiv_2406_16133.exists_saturated_maxConsistent`: sharp transfinite Henkin-Lindenbaum
  extension to an $\exists$-saturated maximal $\mathsf{FOL\BOX}$-consistent set when the formula
  cardinality does not exceed `#Var` and strictly fewer than `#Var` variables occur
  $\forall\BOX$-free in the hypothesis set.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v1`): Section 4 (definitions of
  consistency, maximal consistency, $\exists$-saturation, and $\mathcal{MC}$;
  `\label{lemmaconsistentset1}`, and
  `\label{lemmaconsistentset2}`). Verified under standard Lean axioms.

## Formalization Notes

- `\label{lemmaconsistentset1}` (`main.tex` lines 176–183) states that *every*
  $\mathsf{FOL\BOX}$-consistent set extends in the same variable set `Var` to an
  $\exists$-saturated maximal consistent set $\Gamma$. Without unused witness variables in `Var`
  (when `#(freeVarsSet T) = #Var` or `#(ModalFOFormula L Var) > #Var`), such an extension in the
  fixed language need not exist; see `Papers/arxiv_2406_16133/Errata.lean` and
  `README.md#formalization-notes` for compiling counterexamples and
  `exists_saturated_maxConsistent` here for the sharp repair.
-/

public section

namespace Papers.arxiv_2406_16133

open FirstOrder FirstOrder.Language IsThesis Cardinal

universe u v w₀

section DerivabilityAndConsistency

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Right-associated iterated implication $B_1 \to (B_2 \to \dots \to A)$. -/
def impChain : List (ModalFOFormula L Var) → ModalFOFormula L Var → ModalFOFormula L Var
  | [], A => A
  | B :: Bs, A => B.imp (impChain Bs A)

@[simp]
theorem impChain_nil (A : ModalFOFormula L Var) : impChain [] A = A := by rfl

@[simp]
theorem impChain_cons (B : ModalFOFormula L Var) (Bs : List (ModalFOFormula L Var))
    (A : ModalFOFormula L Var) : impChain (B :: Bs) A = B.imp (impChain Bs A) := by rfl

theorem impChain_append (l₁ l₂ : List (ModalFOFormula L Var)) (A : ModalFOFormula L Var) :
    impChain (l₁ ++ l₂) A = impChain l₁ (impChain l₂ A) := by
  induction l₁ with
  | nil => rfl
  | cons B l₁ ih => simp [ih]

/-- Local syntactic consequence $T \vdash_{\mathsf{FOL\BOX}} A$: closure of hypotheses in `T`
and theses of $\mathsf{FOL\BOX}$ under Modus Ponens. -/
inductive Derives (T : Set (ModalFOFormula L Var)) : ModalFOFormula L Var → Prop where
  /-- Hypothesis rule: every member of `T` is derivable. -/
  | hyp {A : ModalFOFormula L Var} : A ∈ T → Derives T A
  /-- Thesis inclusion: every thesis of $\mathsf{FOL\BOX}$ is derivable. -/
  | thesis {A : ModalFOFormula L Var} : IsThesis A → Derives T A
  /-- Modus Ponens under `T`. -/
  | mp {A B : ModalFOFormula L Var} : Derives T (A.imp B) → Derives T A → Derives T B

theorem Derives.mono {T₁ T₂ : Set (ModalFOFormula L Var)} (hsub : T₁ ⊆ T₂)
    {A : ModalFOFormula L Var} (h : Derives T₁ A) : Derives T₂ A := by
  induction h with
  | hyp hm => exact .hyp (hsub hm)
  | thesis ht => exact .thesis ht
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

@[simp]
theorem derives_empty_iff {A : ModalFOFormula L Var} :
    Derives (∅ : Set (ModalFOFormula L Var)) A ↔ IsThesis A := by
  refine ⟨fun h ↦ ?_, Derives.thesis⟩
  induction h with
  | hyp hm => exact False.elim hm
  | thesis ht => exact ht
  | mp _ _ ih1 ih2 => exact ih1.mp ih2

/-- Syntactic deduction theorem for $\mathsf{FOL\BOX}$. -/
theorem derives_insert_iff {T : Set (ModalFOFormula L Var)} {A B : ModalFOFormula L Var} :
    Derives (insert A T) B ↔ Derives T (A.imp B) := by
  constructor
  · intro h
    induction h with
    | @hyp C hm =>
      rcases Set.mem_insert_iff.mp hm with rfl | hC
      · exact .thesis (imp_refl C)
      · exact .mp (.thesis (imp_wk C A)) (.hyp hC)
    | @thesis C ht =>
      exact .mp (.thesis (imp_wk C A)) (.thesis ht)
    | @mp X Y _ _ ih1 ih2 =>
      have hs : IsThesis ((A.imp (X.imp Y)).imp ((A.imp X).imp (A.imp Y))) :=
        axTaut fun v ↦ by
          rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
            ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
            ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp]
          cases A.propEval v <;> cases X.propEval v <;> cases Y.propEval v <;> rfl
      exact .mp (.mp (.thesis hs) ih1) ih2
  · intro h
    exact .mp (h.mono (Set.subset_insert A T)) (.hyp (Set.mem_insert A T))

theorem derives_of_finset {T : Set (ModalFOFormula L Var)} {A : ModalFOFormula L Var}
    (h : Derives T A) :
    ∃ s : Finset (ModalFOFormula L Var), (s : Set (ModalFOFormula L Var)) ⊆ T ∧
      Derives (s : Set (ModalFOFormula L Var)) A := by
  classical
  induction h with
  | @hyp B hm =>
    exact ⟨{B}, by simp [hm], .hyp (by simp)⟩
  | thesis ht =>
    exact ⟨∅, by simp, .thesis ht⟩
  | mp _ _ ih1 ih2 =>
    rcases ih1 with ⟨s₁, hs₁, hd₁⟩
    rcases ih2 with ⟨s₂, hs₂, hd₂⟩
    refine ⟨s₁ ∪ s₂, ?_, .mp (hd₁.mono ?_) (hd₂.mono ?_)⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs₁ hs₂
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right

theorem derives_iff_exists_impChain {T : Set (ModalFOFormula L Var)} {A : ModalFOFormula L Var} :
    Derives T A ↔
      ∃ l : List (ModalFOFormula L Var), (∀ B ∈ l, B ∈ T) ∧ IsThesis (impChain l A) := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, hd⟩ := derives_of_finset h
    have hcoe : (s : Set (ModalFOFormula L Var)) = { B | B ∈ s.toList } := by
      ext B; simp
    rw [hcoe] at hd
    suffices hlist : ∀ (l : List (ModalFOFormula L Var)) (X : ModalFOFormula L Var),
        Derives { B | B ∈ l } X → IsThesis (impChain l.reverse X) by
      refine ⟨s.toList.reverse, fun B hB ↦ hs (Finset.mem_toList.mp (List.mem_reverse.mp hB)),
        hlist s.toList A hd⟩
    intro l
    induction l with
    | nil =>
      intro X hdX
      have hemp : ({ B : ModalFOFormula L Var | B ∈ ([] : List _) }) = ∅ := by ext; simp
      rw [hemp, derives_empty_iff] at hdX
      exact hdX
    | cons B l ih =>
      intro X hdX
      have hins : ({ C : ModalFOFormula L Var | C ∈ B :: l }) =
          insert B { C | C ∈ l } := by ext; simp
      rw [hins, derives_insert_iff] at hdX
      have hih := ih (B.imp X) hdX
      rwa [List.reverse_cons, impChain_append, impChain_cons, impChain_nil]
  · rintro ⟨l, hl, ht⟩
    suffices hpeel : ∀ l : List (ModalFOFormula L Var),
        (∀ B ∈ l, B ∈ T) → Derives T (impChain l A) → Derives T A by
      exact hpeel l hl (.thesis ht)
    intro l
    induction l with
    | nil => intro _ hd; exact hd
    | cons B l ih =>
      intro hl hd
      exact ih (fun C hC ↦ hl C (List.mem_cons_of_mem B hC))
        (.mp hd (.hyp (hl B List.mem_cons_self)))

/-- A set `T` of formulas is $\mathsf{FOL\BOX}$-consistent if there is no formula `A` such
that both `A` and `¬ A` are derivable from `T`. -/
def Consistent (T : Set (ModalFOFormula L Var)) : Prop :=
  ¬ ∃ A : ModalFOFormula L Var, Derives T A ∧ Derives T A.neg

theorem consistent_def (T : Set (ModalFOFormula L Var)) :
    Consistent T = ¬ ∃ A : ModalFOFormula L Var, Derives T A ∧ Derives T A.neg := by rfl

theorem Consistent.subset {T₁ T₂ : Set (ModalFOFormula L Var)} (hsub : T₁ ⊆ T₂)
    (h2 : Consistent T₂) : Consistent T₁ :=
  fun ⟨A, hd1, hd2⟩ ↦ h2 ⟨A, hd1.mono hsub, hd2.mono hsub⟩

theorem Consistent.of_finset {T : Set (ModalFOFormula L Var)}
    (hfin : ∀ s : Finset (ModalFOFormula L Var),
      (s : Set (ModalFOFormula L Var)) ⊆ T → Consistent (s : Set (ModalFOFormula L Var))) :
    Consistent T := by
  classical
  rintro ⟨A, hd1, hd2⟩
  obtain ⟨s₁, hs₁, h1⟩ := derives_of_finset hd1
  obtain ⟨s₂, hs₂, h2⟩ := derives_of_finset hd2
  refine hfin (s₁ ∪ s₂) (by rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂) ⟨A, ?_, ?_⟩
  · exact h1.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  · exact h2.mono (by rw [Finset.coe_union]; exact Set.subset_union_right)

theorem derives_of_inconsistent {T : Set (ModalFOFormula L Var)} (hinc : ¬ Consistent T)
    (B : ModalFOFormula L Var) : Derives T B := by
  rw [consistent_def, Classical.not_not] at hinc
  obtain ⟨A, hA, hnA⟩ := hinc
  exact .mp (.mp (.thesis (exfalso A B)) hA) hnA

theorem consistent_insert_iff {T : Set (ModalFOFormula L Var)} {A : ModalFOFormula L Var} :
    Consistent (insert A T) ↔ ¬ Derives T A.neg := by
  constructor
  · intro hcons hneg
    exact hcons ⟨A, .hyp (Set.mem_insert A T), hneg.mono (Set.subset_insert A T)⟩
  · intro hnneg ⟨B, hB, hnB⟩
    rw [derives_insert_iff] at hB hnB
    have hcontra : IsThesis ((A.imp B).imp ((A.imp B.neg).imp A.neg)) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_neg, ModalFOFormula.propEval_neg]
        cases A.propEval v <;> cases B.propEval v <;> rfl
    exact hnneg (.mp (.mp (.thesis hcontra) hB) hnB)

theorem consistent_insert_neg_iff {T : Set (ModalFOFormula L Var)} {A : ModalFOFormula L Var} :
    Consistent (insert A.neg T) ↔ ¬ Derives T A := by
  rw [consistent_insert_iff]
  exact ⟨fun hn hd ↦ hn (.mp (.thesis (dni A)) hd),
    fun hn hd ↦ hn (.mp (.thesis (dne A)) hd)⟩

theorem consistent_empty [Nonempty Var] :
    Consistent (∅ : Set (ModalFOFormula L Var)) := by
  let x₀ : Var := Classical.arbitrary Var
  by_contra hinc
  have hbot : Derives (∅ : Set (ModalFOFormula L Var)) (ModalFOFormula.botWith x₀) :=
    derives_of_inconsistent hinc _
  exact not_isThesis_botWith x₀ (derives_empty_iff.mp hbot)

/-- A set $\Gamma$ is maximal $\mathsf{FOL\BOX}$-consistent if it is consistent and has no proper
consistent superset. -/
def IsMaxConsistent (Γ : Set (ModalFOFormula L Var)) : Prop :=
  Consistent Γ ∧ ∀ Δ : Set (ModalFOFormula L Var), Consistent Δ → Γ ⊆ Δ → Δ ⊆ Γ

theorem isMaxConsistent_def (Γ : Set (ModalFOFormula L Var)) :
    IsMaxConsistent Γ =
      (Consistent Γ ∧ ∀ Δ : Set (ModalFOFormula L Var), Consistent Δ → Γ ⊆ Δ → Δ ⊆ Γ) := by rfl

/-- Zorn's-lemma Lindenbaum extension: every $\mathsf{FOL\BOX}$-consistent set extends to a maximal
$\mathsf{FOL\BOX}$-consistent set. -/
theorem exists_maxConsistent {T : Set (ModalFOFormula L Var)} (hT : Consistent T) :
    ∃ Γ : Set (ModalFOFormula L Var), T ⊆ Γ ∧ IsMaxConsistent Γ := by
  let S : Set (Set (ModalFOFormula L Var)) := { Δ | Consistent Δ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ z ∈ c, z ⊆ ub := by
    intro c hc hch ⟨z₀, hz₀⟩
    refine ⟨⋃₀ c, ?_, fun z hz ↦ Set.subset_sUnion_of_mem hz⟩
    refine Consistent.of_finset fun s hs ↦ ?_
    have hex : ∃ z ∈ c, (s : Set (ModalFOFormula L Var)) ⊆ z := by
      classical
      induction s using Finset.induction with
      | empty => exact ⟨z₀, hz₀, by simp⟩
      | @insert a t _ ih =>
        obtain ⟨z₁, hz₁, ht⟩ := ih (Set.Subset.trans (by simp) hs)
        have ha : a ∈ ⋃₀ c := hs (by simp)
        obtain ⟨z₂, hz₂, haz₂⟩ := Set.mem_sUnion.mp ha
        rcases hch.total hz₁ hz₂ with h12 | h21
        · refine ⟨z₂, hz₂, ?_⟩
          rw [Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨haz₂, Set.Subset.trans ht h12⟩
        · refine ⟨z₁, hz₁, ?_⟩
          rw [Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨h21 haz₂, ht⟩
    obtain ⟨z, hz, hsz⟩ := hex
    exact (hc hz).subset hsz
  obtain ⟨Γ, hTΓ, hmax⟩ := zorn_subset_nonempty S hchain T hT
  exact ⟨Γ, hTΓ, hmax.prop, fun Δ hΔ hΓΔ ↦ hmax.eq_of_ge hΔ hΓΔ ▸ Set.Subset.rfl⟩

/-- Maximal consistent sets are deductively closed. -/
theorem IsMaxConsistent.mem_of_derives {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    {A : ModalFOFormula L Var} (hd : Derives Γ A) : A ∈ Γ := by
  have hcons : Consistent (insert A Γ) :=
    consistent_insert_iff.mpr fun hneg ↦ hΓ.1 ⟨A, hd, hneg⟩
  exact hΓ.2 (insert A Γ) hcons (Set.subset_insert A Γ) (Set.mem_insert A Γ)

/-- Property `(\Gamma_\vdash)`: $\mathsf{FOL\BOX} \subseteq \Gamma$ for maximal consistent
$\Gamma$. -/
theorem IsMaxConsistent.mem_of_isThesis {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    {A : ModalFOFormula L Var} (h : IsThesis A) : A ∈ Γ :=
  hΓ.mem_of_derives (.thesis h)

/-- Property `(\Gamma_\neg)`: $A \in \Gamma \iff \neg A \notin \Gamma$ for maximal consistent
$\Gamma$. -/
theorem IsMaxConsistent.mem_iff_neg_not_mem {Γ : Set (ModalFOFormula L Var)}
    (hΓ : IsMaxConsistent Γ) (A : ModalFOFormula L Var) :
    A ∈ Γ ↔ A.neg ∉ Γ := by
  constructor
  · intro hA hnA
    exact hΓ.1 ⟨A, .hyp hA, .hyp hnA⟩
  · intro hnA
    by_contra hA
    have hncons : ¬ Consistent (insert A Γ) :=
      fun hc ↦ hA (hΓ.2 (insert A Γ) hc (Set.subset_insert A Γ) (Set.mem_insert A Γ))
    rw [consistent_insert_iff, Classical.not_not] at hncons
    exact hnA (hΓ.mem_of_derives hncons)

/-- Property `(\Gamma_\to)`: $(A \to B) \in \Gamma \iff (A \notin \Gamma \lor B \in \Gamma)$ for
maximal consistent $\Gamma$. -/
theorem IsMaxConsistent.imp_mem_iff {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    (A B : ModalFOFormula L Var) :
    (A.imp B) ∈ Γ ↔ A ∉ Γ ∨ B ∈ Γ := by
  constructor
  · intro himp
    by_cases hA : A ∈ Γ
    · exact Or.inr (hΓ.mem_of_derives (.mp (.hyp himp) (.hyp hA)))
    · exact Or.inl hA
  · rintro (hA | hB)
    · have hnA : A.neg ∈ Γ := by
        by_contra hn
        exact hA ((hΓ.mem_iff_neg_not_mem A).mpr hn)
      have ht : IsThesis (A.neg.imp (A.imp B)) :=
        axTaut fun v ↦ by
          rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_neg,
            ModalFOFormula.propEval_imp]
          cases A.propEval v <;> cases B.propEval v <;> rfl
      exact hΓ.mem_of_derives (.mp (.thesis ht) (.hyp hnA))
    · exact hΓ.mem_of_derives (.mp (.thesis (imp_wk B A)) (.hyp hB))

theorem IsMaxConsistent.or_mem_iff {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    (A B : ModalFOFormula L Var) :
    (A.or B) ∈ Γ ↔ A ∈ Γ ∨ B ∈ Γ := by
  rw [ModalFOFormula.or_def, hΓ.imp_mem_iff, ← hΓ.mem_iff_neg_not_mem]

theorem IsMaxConsistent.and_mem_iff {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    (A B : ModalFOFormula L Var) :
    (A.and B) ∈ Γ ↔ A ∈ Γ ∧ B ∈ Γ := by
  rw [ModalFOFormula.and_def]
  have h1 : (A.imp B.neg).neg ∈ Γ ↔ (A.imp B.neg) ∉ Γ := by
    constructor
    · intro hn hm; exact ((hΓ.mem_iff_neg_not_mem _).mp hm) hn
    · intro hnm
      by_contra hn
      exact hnm ((hΓ.mem_iff_neg_not_mem _).mpr hn)
  rw [h1, hΓ.imp_mem_iff, hΓ.mem_iff_neg_not_mem B]
  tauto

theorem IsMaxConsistent.iff_mem_iff {Γ : Set (ModalFOFormula L Var)} (hΓ : IsMaxConsistent Γ)
    (A B : ModalFOFormula L Var) :
    (A.iff B) ∈ Γ ↔ (A ∈ Γ ↔ B ∈ Γ) := by
  rw [ModalFOFormula.iff_def, hΓ.and_mem_iff, hΓ.imp_mem_iff, hΓ.imp_mem_iff]
  tauto

private lemma isThesis_impChain_mono (l : List (ModalFOFormula L Var))
    {A B : ModalFOFormula L Var} (h : IsThesis (A.imp B)) :
    IsThesis ((impChain l A).imp (impChain l B)) := by
  induction l with
  | nil => exact h
  | cons C l ih =>
    have ht : IsThesis (((impChain l A).imp (impChain l B)).imp
        ((C.imp (impChain l A)).imp (C.imp (impChain l B)))) :=
      axTaut fun v ↦ by
        rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp,
          ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp]
        cases C.propEval v <;> cases (impChain l A).propEval v <;>
          cases (impChain l B).propEval v <;> rfl
    exact ht.mp ih

private lemma isThesis_box_imp_impChain_box (l : List (ModalFOFormula L Var))
    (A : ModalFOFormula L Var) :
    IsThesis ((impChain l A).box.imp (impChain (l.map ModalFOFormula.box) A.box)) := by
  induction l with
  | nil => exact imp_refl A.box
  | cons C l ih =>
    exact (axK C (impChain l A)).imp_trans (isThesis_impChain_mono [C.box] ih)

private lemma isThesis_box_impChain (l : List (ModalFOFormula L Var))
    {A : ModalFOFormula L Var} (h : IsThesis (impChain l A)) :
    IsThesis (impChain (l.map ModalFOFormula.box) A.box) :=
  (isThesis_box_imp_impChain_box l A).mp (rg h)

/-- Modal diamond consistency lemma: if $\Gamma$ is $\mathsf{FOL\BOX}$-consistent and
$\POS A \in \Gamma$, then $\{B \colon \BOX B \in \Gamma\} \cup \{A\}$ is also
$\mathsf{FOL\BOX}$-consistent. -/
theorem consistent_boxPreimage_insert {Γ : Set (ModalFOFormula L Var)}
    {A : ModalFOFormula L Var} (hΓ : Consistent Γ) (hA : A.dia ∈ Γ) :
    Consistent ({ B : ModalFOFormula L Var | B.box ∈ Γ } ∪ {A}) := by
  rw [Set.union_singleton]
  refine consistent_insert_iff.mpr fun hd ↦ ?_
  obtain ⟨l, hl, ht⟩ := derives_iff_exists_impChain.mp hd
  have hbox : IsThesis (impChain (l.map ModalFOFormula.box) A.neg.box) :=
    isThesis_box_impChain l ht
  have hdBox : Derives Γ A.neg.box := by
    refine derives_iff_exists_impChain.mpr ⟨l.map ModalFOFormula.box, ?_, hbox⟩
    intro C hC
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
    exact hl B hB
  have hdNegBox : Derives Γ A.neg.box.neg := by
    rw [ModalFOFormula.dia_def] at hA
    exact .hyp hA
  exact hΓ ⟨A.neg.box, hdBox, hdNegBox⟩

end DerivabilityAndConsistency

section SaturationAndHenkinLindenbaum

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- A set $\Gamma$ of formulas is $\exists$-saturated if every negated universal formula
$\neg \forall x A \in \Gamma$ is witnessed by $\neg A(y/x) \in \Gamma$ for some substitutable
variable `y`. -/
def IsExistsSaturated (Γ : Set (ModalFOFormula L Var)) : Prop :=
  ∀ (x : Var) (A : ModalFOFormula L Var),
    (A.all x).neg ∈ Γ → ∃ y : Var, A.IsSubstitutable y x ∧ (A.substFree y x).neg ∈ Γ

theorem isExistsSaturated_def (Γ : Set (ModalFOFormula L Var)) :
    IsExistsSaturated Γ = ∀ (x : Var) (A : ModalFOFormula L Var),
      (A.all x).neg ∈ Γ → ∃ y : Var, A.IsSubstitutable y x ∧ (A.substFree y x).neg ∈ Γ := by rfl

/-- The family $\mathcal{MC}$ of all $\exists$-saturated maximal $\mathsf{FOL\BOX}$-consistent
sets of formulas. -/
abbrev MC (L : FirstOrder.Language.{u, v}) (Var : Type w₀) : Type (max v w₀) :=
  { Γ : Set (ModalFOFormula L Var) // IsMaxConsistent Γ ∧ IsExistsSaturated Γ }

/-- Set of all variables having a $\forall\BOX$-free occurrence in at least one formula of `T`. -/
def freeVarsSet (T : Set (ModalFOFormula L Var)) : Set Var :=
  { x : Var | ∃ φ ∈ T, φ.hasFreeOcc x }

theorem mem_freeVarsSet_iff {T : Set (ModalFOFormula L Var)} {x : Var} :
    x ∈ freeVarsSet T ↔ ∃ φ ∈ T, φ.hasFreeOcc x := Iff.rfl

private lemma all_impChain_dist (y : Var) (l : List (ModalFOFormula L Var))
    (X : ModalFOFormula L Var) (hl : ∀ ψ ∈ l, ¬ ψ.hasFreeOcc y) :
    IsThesis (((impChain l X).all y).imp (impChain l (X.all y))) := by
  induction l with
  | nil => exact imp_refl (X.all y)
  | cons ψ l ih =>
    have h1 : IsThesis (((ψ.imp (impChain l X)).all y).imp (ψ.imp ((impChain l X).all y))) :=
      axAll2 (hl ψ List.mem_cons_self)
    have h2 : IsThesis ((ψ.imp ((impChain l X).all y)).imp (ψ.imp (impChain l (X.all y)))) :=
      isThesis_impChain_mono [ψ] (ih fun C hC ↦ hl C (List.mem_cons_of_mem ψ hC))
    exact h1.imp_trans h2

/-- Adding a fresh Henkin witness $\neg B(y/x)$ for $\neg \forall x B \in \Gamma$ preserves
consistency whenever `y` does not occur in `B` and has no $\forall\BOX$-free occurrence in
$\Gamma$. -/
theorem consistent_insert_henkin_witness {Γ : Set (ModalFOFormula L Var)} {x y : Var}
    {B : ModalFOFormula L Var} (hΓ : Consistent Γ) (hex : (B.all x).neg ∈ Γ)
    (hyB : ¬ B.occurs y) (hyΓ : ∀ ψ ∈ Γ, ¬ ψ.hasFreeOcc y) :
    Consistent (insert (B.substFree y x).neg Γ) := by
  refine consistent_insert_neg_iff.mpr fun hd ↦ ?_
  obtain ⟨l, hl, ht⟩ := derives_iff_exists_impChain.mp hd
  have hall : IsThesis (impChain l ((B.substFree y x).all y)) :=
    (all_impChain_dist y l (B.substFree y x) fun ψ hψ ↦ hyΓ ψ (hl ψ hψ)).mp (all_gen y ht)
  have hyFree : ¬ B.hasFreeOcc y := fun h ↦ hyB (ModalFOFormula.occurs_of_hasFreeOcc h)
  have hsub : B.IsSubstitutable y x := ModalFOFormula.isSubstitutable_of_not_occurs hyB
  have hren : IsThesis (((B.substFree y x).all y).imp (B.all x)) :=
    all_substFree_imp_all hyFree hsub
  have hdAll : Derives Γ (B.all x) :=
    derives_iff_exists_impChain.mpr ⟨l, hl, (isThesis_impChain_mono l hren).mp hall⟩
  exact hΓ ⟨B.all x, hdAll, .hyp hex⟩

private lemma mk_iUnion_finset_lt {I : Type w₀} {c : Cardinal.{w₀}} (hc : ℵ₀ ≤ c)
    (hI : #I < c) (F : I → Finset Var) :
    #(↥(⋃ j : I, (F j : Set Var))) < c := by
  let S : Set Var := ⋃ j : I, (F j : Set Var)
  have hle : #S ≤ #(Σ j : I, ↥(F j)) := by
    refine mk_le_of_surjective (f := fun p : (Σ j : I, ↥(F j)) ↦
      ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩) ?_
    rintro ⟨x, hx⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨j, ⟨x, hj⟩⟩, rfl⟩
  cases fintypeOrInfinite I with
  | inl _ =>
    have : Finite (Σ j : I, ↥(F j)) := inferInstance
    exact hle.trans_lt ((lt_aleph0_of_finite _).trans_le hc)
  | inr _ =>
    have hinj : #(Σ j : I, ↥(F j)) ≤ #(I × ULift.{w₀, 0} ℕ) := by
      refine mk_le_of_injective (f := fun p : (Σ j : I, ↥(F j)) ↦
        (p.1, ULift.up ((Fintype.equivFin ↥(F p.1) p.2).1))) ?_
      rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ heq
      have hj : j₁ = j₂ := congrArg Prod.fst heq
      subst hj
      have hfin : (Fintype.equivFin ↥(F j₁) x₁).1 = (Fintype.equivFin ↥(F j₁) x₂).1 :=
        congrArg (ULift.down ∘ Prod.snd) heq
      have hx : x₁ = x₂ := (Fintype.equivFin ↥(F j₁)).injective (Fin.ext hfin)
      subst hx
      rfl
    have hprod : #(I × ULift.{w₀, 0} ℕ) = #I := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_uLift, mk_nat, Cardinal.lift_aleph0]
      exact Cardinal.mul_eq_left (aleph0_le_mk I) (aleph0_le_mk I) aleph0_ne_zero
    exact (hle.trans (hinj.trans_eq hprod)).trans_lt hI

private noncomputable def henkinChoice (U : Set (ModalFOFormula L Var))
    (ψ : ModalFOFormula L Var) : Finset (ModalFOFormula L Var) :=
  let : DecidableEq (ModalFOFormula L Var) := Classical.decEq _
  let : Decidable (Consistent (insert ψ U)) := Classical.propDecidable _
  if Consistent (insert ψ U) then
    match ψ with
    | .neg (.all x B) =>
      let : Decidable (∃ y, y ∉ freeVarsSet U ∪ (B.allVars : Set Var)) :=
        Classical.propDecidable _
      if hne : ∃ y, y ∉ freeVarsSet U ∪ (B.allVars : Set Var) then
        {ModalFOFormula.neg (.all x B), (B.substFree (Classical.choose hne) x).neg}
      else
        {ModalFOFormula.neg (.all x B)}
    | ψ => {ψ}
  else
    ∅

private lemma henkinChoice_consistent {U : Set (ModalFOFormula L Var)} (hU : Consistent U)
    (ψ : ModalFOFormula L Var)
    (hforb : ∀ B : ModalFOFormula L Var,
      ∃ y, y ∉ freeVarsSet U ∪ (B.allVars : Set Var)) :
    Consistent (U ∪ (henkinChoice U ψ : Set (ModalFOFormula L Var))) := by
  classical
  unfold henkinChoice
  by_cases hci : Consistent (insert ψ U)
  · simp only [hci, ↓reduceIte]
    cases ψ with
    | rel R xs => simpa [Set.union_singleton] using hci
    | equal a b => simpa [Set.union_singleton] using hci
    | imp A B => simpa [Set.union_singleton] using hci
    | all x A => simpa [Set.union_singleton] using hci
    | box A => simpa [Set.union_singleton] using hci
    | neg φ =>
      cases φ with
      | rel R xs => simpa [Set.union_singleton] using hci
      | equal a b => simpa [Set.union_singleton] using hci
      | neg A => simpa [Set.union_singleton] using hci
      | imp A B => simpa [Set.union_singleton] using hci
      | box A => simpa [Set.union_singleton] using hci
      | all x B =>
        have hne := hforb B
        simp only [hne, ↓reduceDIte]
        let y := Classical.choose hne
        have hy : y ∉ freeVarsSet U ∪ (B.allVars : Set Var) := Classical.choose_spec hne
        have hyU : ∀ χ ∈ U, ¬ χ.hasFreeOcc y := fun χ hχ hocc ↦ hy (Or.inl ⟨χ, hχ, hocc⟩)
        have hyB : ¬ B.occurs y :=
          fun hocc ↦ hy (Or.inr (Finset.mem_coe.mpr
            ((ModalFOFormula.mem_allVars_iff y B).mpr hocc)))
        have hyψ : ¬ (B.all x).neg.hasFreeOcc y := by
          rw [ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_all]
          exact fun ⟨_, hocc⟩ ↦ hyB (ModalFOFormula.occurs_of_hasFreeOcc hocc)
        have hcons2 : Consistent (insert (B.substFree y x).neg (insert (B.all x).neg U)) := by
          refine consistent_insert_henkin_witness hci (Set.mem_insert _ _) hyB ?_
          intro χ hχ
          rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
          · exact hyψ
          · exact hyU χ hχ'
        refine hcons2.subset ?_
        intro χ hχ
        rcases hχ with hUχ | hfin
        · exact Or.inr (Or.inr hUχ)
        · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hfin
          rcases hfin with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
  · simp only [hci, ↓reduceIte]
    simpa using hU

private lemma self_mem_henkinChoice {U : Set (ModalFOFormula L Var)} {ψ : ModalFOFormula L Var}
    (hci : Consistent (insert ψ U)) :
    ψ ∈ (henkinChoice U ψ : Set (ModalFOFormula L Var)) := by
  classical
  unfold henkinChoice
  simp only [hci, ↓reduceIte]
  cases ψ with
  | neg φ =>
    cases φ with
    | all x B =>
      by_cases hne : ∃ y, y ∉ freeVarsSet U ∪ (B.allVars : Set Var)
      · simp only [hne, ↓reduceDIte, Finset.mem_coe, Finset.mem_insert, true_or]
      · simp only [hne, ↓reduceDIte, Finset.mem_coe, Finset.mem_singleton]
    | _ => simp
  | _ => simp

private lemma witness_mem_henkinChoice {U : Set (ModalFOFormula L Var)} {x : Var}
    {B : ModalFOFormula L Var} (hci : Consistent (insert (B.all x).neg U))
    (hne : ∃ y, y ∉ freeVarsSet U ∪ (B.allVars : Set Var)) :
    (B.substFree (Classical.choose hne) x).neg ∈
      (henkinChoice U (B.all x).neg : Set (ModalFOFormula L Var)) := by
  classical
  unfold henkinChoice
  simp only [hci, ↓reduceIte, hne, ↓reduceDIte, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, or_true]

/-- Repaired Henkin-Lindenbaum extension: for an infinite variable type `Var`, if the cardinality
of formulas does not exceed `#Var` and strictly fewer than `#Var` variables occur $\forall\BOX$-free
in a $\mathsf{FOL\BOX}$-consistent set `T`, then `T` extends to an $\exists$-saturated maximal
$\mathsf{FOL\BOX}$-consistent set $\Gamma \in \mathcal{MC}$. -/
theorem exists_saturated_maxConsistent [Infinite Var]
    (hcard : #(ModalFOFormula L Var) ≤ Cardinal.lift.{v} (#Var))
    {T : Set (ModalFOFormula L Var)} (hT : Consistent T)
    (hfree : #(↥(freeVarsSet T)) < #Var) :
    ∃ Γ : Set (ModalFOFormula L Var),
      T ⊆ Γ ∧ IsMaxConsistent Γ ∧ IsExistsSaturated Γ := by
  classical
  have hc : ℵ₀ ≤ #Var := aleph0_le_mk Var
  have hinj : Cardinal.lift.{max v w₀, w₀} (#Var) ≤
      Cardinal.lift.{w₀, max v w₀} #(ModalFOFormula L Var) :=
    Cardinal.lift_mk_le_lift_mk_of_injective
      (f := fun x : Var ↦ (ModalFOFormula.equal x x : ModalFOFormula L Var))
      fun x y h ↦ by injection h
  have hcard' : Cardinal.lift.{w₀, max v w₀} #(ModalFOFormula L Var) ≤
      Cardinal.lift.{max v w₀, w₀} (#Var) := by
    rw [Cardinal.lift_id'.{w₀, max v w₀}, Cardinal.lift_umax.{w₀, v}]
    exact hcard
  obtain ⟨enumSymm⟩ := Cardinal.lift_mk_eq.mp (le_antisymm hcard' hinj)
  let enum : Var ≃ ModalFOFormula L Var := enumSymm.symm
  obtain ⟨linOrd, wfLT, hord⟩ := exists_ord_eq_type_lt Var
  let _ : LinearOrder Var := linOrd
  let _ : WellFoundedLT Var := wfLT
  let stepFn : (i : Var) → ((j : Var) → j < i → Finset (ModalFOFormula L Var)) →
      Finset (ModalFOFormula L Var) :=
    fun i prev ↦
      henkinChoice
        (T ∪ ⋃ (j : { j : Var // j < i }), (prev j.1 j.2 : Set (ModalFOFormula L Var)))
        (enum i)
  let henkinStep : Var → Finset (ModalFOFormula L Var) :=
    WellFounded.fix wellFounded_lt stepFn
  let Ult : Var → Set (ModalFOFormula L Var) :=
    fun i ↦ T ∪ ⋃ (j : { j : Var // j < i }), (henkinStep j.1 : Set (ModalFOFormula L Var))
  have henkinStep_eq : ∀ i : Var, henkinStep i = henkinChoice (Ult i) (enum i) :=
    fun i ↦ WellFounded.fix_eq wellFounded_lt stepFn i
  let Ule : Var → Set (ModalFOFormula L Var) :=
    fun i ↦ Ult i ∪ (henkinStep i : Set (ModalFOFormula L Var))
  have hUlt_sub_Ule : ∀ {j i : Var}, j < i → Ule j ⊆ Ult i := by
    intro j i hji φ hφ
    rcases hφ with (hTφ | hlt) | hstep
    · exact Or.inl hTφ
    · obtain ⟨⟨k, hkj⟩, hk⟩ := Set.mem_iUnion.mp hlt
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, lt_trans hkj hji⟩, hk⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hstep⟩)
  have hUle_mono : ∀ {j i : Var}, j ≤ i → Ule j ⊆ Ule i := by
    intro j i hji
    rcases lt_or_eq_of_le hji with hlt | rfl
    · exact Set.Subset.trans (hUlt_sub_Ule hlt) Set.subset_union_left
    · exact Set.Subset.rfl
  have hforb_nonempty : ∀ (i : Var) (B : ModalFOFormula L Var),
      ∃ y, y ∉ freeVarsSet (Ult i) ∪ (B.allVars : Set Var) := by
    intro i B
    let F : { j : Var // j < i } → Finset Var :=
      fun j ↦ (henkinStep j.1).biUnion ModalFOFormula.freeVars
    have hsub : freeVarsSet (Ult i) ⊆
        freeVarsSet T ∪ ⋃ j : { j : Var // j < i }, (F j : Set Var) := by
      intro z ⟨φ, hφ, hocc⟩
      rcases hφ with hTφ | hlt
      · exact Or.inl ⟨φ, hTφ, hocc⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hlt
        refine Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨φ, Finset.mem_coe.mp hj, (ModalFOFormula.mem_freeVars_iff z φ).mpr hocc⟩)
    have hI : #({ j : Var // j < i }) < #Var := mk_Iio_lt i hord
    have hFlt : #(↥(⋃ j : { j : Var // j < i }, (F j : Set Var))) < #Var :=
      mk_iUnion_finset_lt hc hI F
    have hUlt_lt : #(↥(freeVarsSet (Ult i))) < #Var :=
      (mk_subtype_mono hsub).trans_lt
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hc hfree hFlt))
    have hB_lt : #(↥(B.allVars : Set Var)) < #Var :=
      (lt_aleph0_of_finite _).trans_le hc
    have hforb_lt : #(↥(freeVarsSet (Ult i) ∪ (B.allVars : Set Var))) < #Var :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hc hUlt_lt hB_lt)
    have hcompl_card :
        #(↥((freeVarsSet (Ult i) ∪ (B.allVars : Set Var))ᶜ)) = #Var :=
      mk_compl_of_infinite _ hforb_lt
    have hne : ((freeVarsSet (Ult i) ∪ (B.allVars : Set Var))ᶜ).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← mk_ne_zero_iff, hcompl_card]
      exact (aleph0_pos.trans_le hc).ne'
    exact hne
  have hcons_Ult : ∀ i : Var, (∀ j < i, Consistent (Ule j)) → Consistent (Ult i) := by
    intro i ih
    refine Consistent.of_finset fun s hs ↦ ?_
    let t := s.filter (· ∉ T)
    by_cases ht : t.Nonempty
    · have hidx : ∀ φ ∈ t, ∃ j : Var, j < i ∧ φ ∈ (henkinStep j : Set _) := by
        intro φ hφ
        have hmem : φ ∈ Ult i := hs (Finset.filter_subset _ s hφ)
        have hnT : φ ∉ T := (Finset.mem_filter.mp hφ).2
        rcases hmem with hTφ | hlt
        · exact False.elim (hnT hTφ)
        · obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.mp hlt
          exact ⟨j, hji, hj⟩
      choose idx hidx_lt hidx_mem using fun (φ : ↥t) ↦ hidx φ.1 φ.2
      have ht_coe : Nonempty ↥t := ht.coe_sort
      let img : Finset Var := Finset.univ.image idx
      have himg_ne : img.Nonempty := ⟨idx (Classical.arbitrary ↥t),
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      let jmax : Var := img.max' himg_ne
      have hjmax_lt : jmax < i := by
        obtain ⟨φ₀, _, heq⟩ := Finset.mem_image.mp (Finset.max'_mem img himg_ne)
        change idx φ₀ = jmax at heq
        rw [← heq]
        exact hidx_lt φ₀
      have hsub_jmax : (s : Set (ModalFOFormula L Var)) ⊆ Ule jmax := by
        intro φ hφ
        by_cases hφT : φ ∈ T
        · exact Or.inl (Or.inl hφT)
        · have hφt : φ ∈ t := Finset.mem_filter.mpr ⟨hφ, hφT⟩
          have hle : idx ⟨φ, hφt⟩ ≤ jmax :=
            Finset.le_max' img _ (Finset.mem_image.mpr ⟨⟨φ, hφt⟩, Finset.mem_univ _, rfl⟩)
          exact hUle_mono hle (Or.inr (hidx_mem ⟨φ, hφt⟩))
      exact (ih jmax hjmax_lt).subset hsub_jmax
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      have hsubT : (s : Set (ModalFOFormula L Var)) ⊆ T := by
        intro φ hφ
        by_contra hnT
        have hmem : φ ∈ t := Finset.mem_filter.mpr ⟨hφ, hnT⟩
        rw [ht] at hmem
        exact Finset.notMem_empty φ hmem
      exact hT.subset hsubT
  have hcons_Ule : ∀ i : Var, Consistent (Ule i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      change Consistent (Ult i ∪ (henkinStep i : Set _))
      rw [henkinStep_eq i]
      exact henkinChoice_consistent (hcons_Ult i ih) (enum i) (hforb_nonempty i)
  let Γ : Set (ModalFOFormula L Var) :=
    T ∪ ⋃ i : Var, (henkinStep i : Set (ModalFOFormula L Var))
  have hUlt_sub_Γ : ∀ i : Var, Ult i ⊆ Γ := by
    intro i φ hφ
    rcases hφ with hTφ | hlt
    · exact Or.inl hTφ
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hlt
      exact Or.inr (Set.mem_iUnion.mpr ⟨j.1, hj⟩)
  have hcons_Γ : Consistent Γ := by
    refine Consistent.of_finset fun s hs ↦ ?_
    let t := s.filter (· ∉ T)
    by_cases ht : t.Nonempty
    · have hidx : ∀ φ ∈ t, ∃ i : Var, φ ∈ (henkinStep i : Set _) := by
        intro φ hφ
        have hmem : φ ∈ Γ := hs (Finset.filter_subset _ s hφ)
        have hnT : φ ∉ T := (Finset.mem_filter.mp hφ).2
        rcases hmem with hTφ | hi
        · exact False.elim (hnT hTφ)
        · exact Set.mem_iUnion.mp hi
      choose idx hidx_mem using fun (φ : ↥t) ↦ hidx φ.1 φ.2
      have ht_coe : Nonempty ↥t := ht.coe_sort
      let img : Finset Var := Finset.univ.image idx
      have himg_ne : img.Nonempty := ⟨idx (Classical.arbitrary ↥t),
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      let imax : Var := img.max' himg_ne
      have hsub_imax : (s : Set (ModalFOFormula L Var)) ⊆ Ule imax := by
        intro φ hφ
        by_cases hφT : φ ∈ T
        · exact Or.inl (Or.inl hφT)
        · have hφt : φ ∈ t := Finset.mem_filter.mpr ⟨hφ, hφT⟩
          have hle : idx ⟨φ, hφt⟩ ≤ imax :=
            Finset.le_max' img _ (Finset.mem_image.mpr ⟨⟨φ, hφt⟩, Finset.mem_univ _, rfl⟩)
          exact hUle_mono hle (Or.inr (hidx_mem ⟨φ, hφt⟩))
      exact (hcons_Ule imax).subset hsub_imax
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      have hsubT : (s : Set (ModalFOFormula L Var)) ⊆ T := by
        intro φ hφ
        by_contra hnT
        have hmem : φ ∈ t := Finset.mem_filter.mpr ⟨hφ, hnT⟩
        rw [ht] at hmem
        exact Finset.notMem_empty φ hmem
      exact hT.subset hsubT
  have hmax_Γ : IsMaxConsistent Γ := by
    refine ⟨hcons_Γ, fun Δ hΔ hΓΔ ψ hψΔ ↦ ?_⟩
    let i := enum.symm ψ
    have hi : enum i = ψ := enum.apply_symm_apply ψ
    have hcons_ins : Consistent (insert (enum i) (Ult i)) := by
      refine hΔ.subset ?_
      rw [hi, Set.insert_subset_iff]
      exact ⟨hψΔ, Set.Subset.trans (hUlt_sub_Γ i) hΓΔ⟩
    have hstep_mem : enum i ∈ (henkinStep i : Set (ModalFOFormula L Var)) := by
      rw [henkinStep_eq i]
      exact self_mem_henkinChoice hcons_ins
    exact hi ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hstep_mem⟩)
  have hsat_Γ : IsExistsSaturated Γ := by
    intro x B hex
    let i := enum.symm (B.all x).neg
    have hi : enum i = (B.all x).neg := enum.apply_symm_apply _
    have hcons_ins : Consistent (insert (B.all x).neg (Ult i)) := by
      refine hcons_Γ.subset ?_
      rw [Set.insert_subset_iff]
      exact ⟨hex, hUlt_sub_Γ i⟩
    have hne := hforb_nonempty i B
    let y := Classical.choose hne
    have hy : y ∉ freeVarsSet (Ult i) ∪ (B.allVars : Set Var) :=
      Classical.choose_spec hne
    have hyB : ¬ B.occurs y :=
      fun hocc ↦ hy (Or.inr (Finset.mem_coe.mpr
        ((ModalFOFormula.mem_allVars_iff y B).mpr hocc)))
    refine ⟨y, ModalFOFormula.isSubstitutable_of_not_occurs hyB, ?_⟩
    have hstep_mem : (B.substFree y x).neg ∈ (henkinStep i : Set (ModalFOFormula L Var)) := by
      rw [henkinStep_eq i, hi]
      exact witness_mem_henkinChoice hcons_ins hne
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, hstep_mem⟩)
  exact ⟨Γ, Set.subset_union_left, hmax_Γ, hsat_Γ⟩

end SaturationAndHenkinLindenbaum

end Papers.arxiv_2406_16133
