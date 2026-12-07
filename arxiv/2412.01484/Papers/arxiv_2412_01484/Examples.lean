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

import Mathlib.Tactic.FinCases

/-!
# The Bald King of France Model Example

This module formalizes Example 1 and its accompanying figure from Section 2 of Indrzejczak and
Zawidzki (`arXiv:2412.01484v1`).

## Main declarations

- `Papers.arxiv_2412_01484.BaldPred`, `Papers.arxiv_2412_01484.baldKingModel`,
  `Papers.arxiv_2412_01484.baldKingAssignment`: the 5-world, 2-object tense model of the
  Russellian "bald king of France" example.
- `Papers.arxiv_2412_01484.baldKing_sat_at`, `Papers.arxiv_2412_01484.baldKing_not_sat_at`,
  `Papers.arxiv_2412_01484.baldKing_neg_body_sat_at`,
  `Papers.arxiv_2412_01484.baldKing_tense_claims`: verified truth values across worlds.

## Source correspondence

- `main.tex`:
  bald king of France tense model and evaluation claims.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

section BaldKingExample

/-- Unary predicate symbols `B` ("is bald") and `K` ("is king of France") for
Example 1 (`main.tex:273`). -/
inductive BaldPred : ℕ → Type
  | B : BaldPred 1
  | K : BaldPred 1
  deriving DecidableEq

/-- Temporal precedence relation for Example 1 (`main.tex:273`) and Figure 1 (`main.tex:285`). -/
def baldKingPrec : SetRel (Fin 5) (Fin 5) :=
  {(0, 1), (0, 2), (2, 3), (3, 1), (3, 4)}

/-- Predicate interpretation $\mathcal{I}$ in Example 1 (`main.tex:273`). -/
def baldKingInterpPred : ∀ {n : ℕ}, BaldPred n → Fin 5 → Set (Fin n → Fin 2)
  | _, .B, 0 => ∅
  | _, .B, 1 => {tup | tup 0 = 0}
  | _, .B, 2 => Set.univ
  | _, .B, 3 => Set.univ
  | _, .B, 4 => {tup | tup 0 = 1}
  | _, .K, 0 => {tup | tup 0 = 0}
  | _, .K, 1 => {tup | tup 0 = 0}
  | _, .K, 2 => ∅
  | _, .K, 3 => Set.univ
  | _, .K, 4 => {tup | tup 0 = 1}

/-- Tense frame $\mathcal{F} = (\mathcal{T}, \prec, \mathcal{D})$ for Example 1 (`main.tex:273`)
with $\mathcal{T} = \{\bm{t}_0,\dots,\bm{t}_4\}$ and $\mathcal{D} = \{o_1,o_2\}$. -/
@[expose] def baldKingFrame : TenseFrame.{0, 0} where
  Time := Fin 5
  prec := baldKingPrec
  Obj := Fin 2
  nonemptyTime := ⟨(0 : Fin 5)⟩
  nonemptyObj := ⟨(0 : Fin 2)⟩

/-- Tense model $\mathcal{M}$ for Example 1 (`main.tex:273`). -/
@[expose] def baldKingModel : TenseModel.{0, 0, 0, 0, 0} BaldPred Empty Unit where
  frame := baldKingFrame
  interpNom _ := (0 : Fin 5)
  interpCons c := c.elim
  interpPred := baldKingInterpPred

/-- Constant assignment mapping every object variable to $o_1$ (`0`) and every tense variable to
$\bm{t}_0$ (`0`). -/
def baldKingAssignment : Assignment baldKingFrame where
  tvarVal _ := (0 : Fin 5)
  fvarVal _ := (0 : Fin 2)
  bvarVal _ := (0 : Fin 2)

/-- Sentence $(\lambda x\, B(x))(\iota y\, K(y))$: "the king of France is bald". -/
def baldKingFormula : Form BaldPred Empty Unit :=
  .lambdaIota 0 (.pred .B (fun _ ↦ .bvar 0)) 1 (.pred .K (fun _ ↦ .bvar 1))

/-- Narrow-scope negation $(\lambda x\, \neg B(x))(\iota y\, K(y))$: "the king of France is not
bald". -/
def baldKingNegBodyFormula : Form BaldPred Empty Unit :=
  .lambdaIota 0 (.neg (.pred .B (fun _ ↦ .bvar 0))) 1 (.pred .K (fun _ ↦ .bvar 1))

private lemma baldKing_sat_K (t : Fin 5) (o : Fin 2) :
    Sat baldKingModel t (baldKingAssignment.updateBVar 1 o) (.pred .K (fun _ ↦ .bvar 1)) ↔
      (t = 0 ∧ o = 0) ∨ (t = 1 ∧ o = 0) ∨ t = 3 ∨ (t = 4 ∧ o = 1) := by
  have h1 := sat_pred baldKingModel t (baldKingAssignment.updateBVar 1 o) .K (fun _ ↦ .bvar 1)
  have hev : evalObjAtom baldKingModel (baldKingAssignment.updateBVar 1 o) (.bvar 1) = o := by
    rw [evalObjAtom_bvar baldKingModel (baldKingAssignment.updateBVar 1 o) 1]
    exact Assignment.updateBVar_bvarVal_self baldKingAssignment 1 o
  have h2 : (fun _ : Fin 1 ↦ evalObjAtom baldKingModel
      (baldKingAssignment.updateBVar 1 o) (.bvar 1)) ∈ baldKingModel.interpPred .K t ↔
      (fun _ : Fin 1 ↦ o) ∈ baldKingInterpPred .K t := by
    rw [hev]; rfl
  rw [h1, h2]
  fin_cases t <;> fin_cases o <;> simp [baldKingInterpPred]

private lemma baldKing_sat_B (t : Fin 5) (o : Fin 2) :
    Sat baldKingModel t (baldKingAssignment.updateBVar 0 o) (.pred .B (fun _ ↦ .bvar 0)) ↔
      (t = 1 ∧ o = 0) ∨ t = 2 ∨ t = 3 ∨ (t = 4 ∧ o = 1) := by
  have h1 := sat_pred baldKingModel t (baldKingAssignment.updateBVar 0 o) .B (fun _ ↦ .bvar 0)
  have hev : evalObjAtom baldKingModel (baldKingAssignment.updateBVar 0 o) (.bvar 0) = o := by
    rw [evalObjAtom_bvar baldKingModel (baldKingAssignment.updateBVar 0 o) 0]
    exact Assignment.updateBVar_bvarVal_self baldKingAssignment 0 o
  have h2 : (fun _ : Fin 1 ↦ evalObjAtom baldKingModel
      (baldKingAssignment.updateBVar 0 o) (.bvar 0)) ∈ baldKingModel.interpPred .B t ↔
      (fun _ : Fin 1 ↦ o) ∈ baldKingInterpPred .B t := by
    rw [hev]; rfl
  rw [h1, h2]
  fin_cases t <;> fin_cases o <;> simp [baldKingInterpPred]

private lemma baldKing_sat_neg_B (t : Fin 5) (o : Fin 2) :
    Sat baldKingModel t (baldKingAssignment.updateBVar 0 o)
        (.neg (.pred .B (fun _ ↦ .bvar 0))) ↔
      ¬ ((t = 1 ∧ o = 0) ∨ t = 2 ∨ t = 3 ∨ (t = 4 ∧ o = 1)) := by
  rw [sat_neg baldKingModel t (baldKingAssignment.updateBVar 0 o) (.pred .B (fun _ ↦ .bvar 0)),
    baldKing_sat_B]

private lemma mem_baldKingPrec_iff (t s : Fin 5) :
    (t, s) ∈ baldKingModel.frame.prec ↔
      (t = 0 ∧ s = 1) ∨ (t = 0 ∧ s = 2) ∨ (t = 2 ∧ s = 3) ∨
        (t = 3 ∧ s = 1) ∨ (t = 3 ∧ s = 4) := by
  change (t, s) ∈ baldKingPrec ↔ _
  simp only [baldKingPrec, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]

/-- In Example 1 (`main.tex:273`), $(\lambda x\, B(x))(\iota y\, K(y))$ is satisfied at
$\bm{t}_1$ (for $o_1$) and $\bm{t}_4$ (for $o_2$), and false at $\bm{t}_0$, $\bm{t}_2$, and
$\bm{t}_3$. -/
theorem baldKing_sat_iff (t : Fin 5) :
    Sat baldKingModel t baldKingAssignment baldKingFormula ↔ t = 1 ∨ t = 4 := by
  have hsat : Sat baldKingModel t baldKingAssignment baldKingFormula ↔
      ∃ o : Fin 2,
        Sat baldKingModel t (baldKingAssignment.updateBVar 1 o) (.pred .K (fun _ ↦ .bvar 1)) ∧
          Sat baldKingModel t (baldKingAssignment.updateBVar 0 o) (.pred .B (fun _ ↦ .bvar 0)) ∧
          ∀ o' : Fin 2,
            Sat baldKingModel t (baldKingAssignment.updateBVar 1 o')
              (.pred .K (fun _ ↦ .bvar 1)) → o' = o :=
    sat_lambdaIota baldKingModel t baldKingAssignment 0 1 _ _
  rw [hsat]
  simp only [baldKing_sat_K, baldKing_sat_B]
  fin_cases t
  · constructor
    · rintro ⟨o, hK, hB, _⟩; fin_cases o <;> simp at hK hB
    · intro h; rcases h with h | h <;> cases h
  · refine ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨(0 : Fin 2), ?_⟩⟩; decide
  · constructor
    · rintro ⟨o, hK, _⟩; fin_cases o <;> simp at hK
    · intro h; rcases h with h | h <;> cases h
  · constructor
    · rintro ⟨o, _, _, huniq⟩
      have h0 : (0 : Fin 2) = o := huniq 0 (by decide)
      have h1 : (1 : Fin 2) = o := huniq 1 (by decide)
      exact absurd (h0.trans h1.symm) (by decide)
    · intro h; rcases h with h | h <;> cases h
  · refine ⟨fun _ ↦ .inr rfl, fun _ ↦ ⟨(1 : Fin 2), ?_⟩⟩; decide

/-- Positive instances of Example 1 (`main.tex:273`) at $\bm{t}_1$ and $\bm{t}_4$. -/
theorem baldKing_sat_at :
    Sat baldKingModel (1 : Fin 5) baldKingAssignment baldKingFormula ∧
      Sat baldKingModel (4 : Fin 5) baldKingAssignment baldKingFormula := by
  exact ⟨(baldKing_sat_iff 1).mpr (.inl rfl), (baldKing_sat_iff 4).mpr (.inr rfl)⟩

/-- Negative instances of Example 1 (`main.tex:273`) at $\bm{t}_0$, $\bm{t}_2$, and $\bm{t}_3$. -/
theorem baldKing_not_sat_at :
    Sat baldKingModel (0 : Fin 5) baldKingAssignment (.neg baldKingFormula) ∧
      Sat baldKingModel (2 : Fin 5) baldKingAssignment (.neg baldKingFormula) ∧
      Sat baldKingModel (3 : Fin 5) baldKingAssignment (.neg baldKingFormula) := by
  have h0 := sat_neg baldKingModel (0 : Fin 5) baldKingAssignment baldKingFormula
  have h2 := sat_neg baldKingModel (2 : Fin 5) baldKingAssignment baldKingFormula
  have h3 := sat_neg baldKingModel (3 : Fin 5) baldKingAssignment baldKingFormula
  rw [h0, h2, h3, baldKing_sat_iff, baldKing_sat_iff, baldKing_sat_iff]
  decide

/-- Narrow-scope negation $(\lambda x\, \neg B(x))(\iota y\, K(y))$ in Example 1 (`main.tex:273`) is
satisfied exclusively at $\bm{t}_0$. -/
theorem baldKing_neg_body_iff (t : Fin 5) :
    Sat baldKingModel t baldKingAssignment baldKingNegBodyFormula ↔ t = 0 := by
  have hsat : Sat baldKingModel t baldKingAssignment baldKingNegBodyFormula ↔
      ∃ o : Fin 2,
        Sat baldKingModel t (baldKingAssignment.updateBVar 1 o) (.pred .K (fun _ ↦ .bvar 1)) ∧
          Sat baldKingModel t (baldKingAssignment.updateBVar 0 o)
            (.neg (.pred .B (fun _ ↦ .bvar 0))) ∧
          ∀ o' : Fin 2,
            Sat baldKingModel t (baldKingAssignment.updateBVar 1 o')
              (.pred .K (fun _ ↦ .bvar 1)) → o' = o :=
    sat_lambdaIota baldKingModel t baldKingAssignment 0 1 _ _
  rw [hsat]
  simp only [baldKing_sat_K, baldKing_sat_neg_B]
  fin_cases t
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨(0 : Fin 2), ?_⟩⟩; decide
  · constructor
    · rintro ⟨o, hK, hB, _⟩; fin_cases o <;> simp at hK hB
    · intro h; cases h
  · constructor
    · rintro ⟨o, hK, _⟩; fin_cases o <;> simp at hK
    · intro h; cases h
  · constructor
    · rintro ⟨o, _, _, huniq⟩
      have h0 : (0 : Fin 2) = o := huniq 0 (by decide)
      have h1 : (1 : Fin 2) = o := huniq 1 (by decide)
      exact absurd (h0.trans h1.symm) (by decide)
    · intro h; cases h
  · constructor
    · rintro ⟨o, hK, hB, _⟩; fin_cases o <;> simp at hK hB
    · intro h; cases h

/-- Narrow-scope negation $(\lambda x\, \neg B(x))(\iota y\, K(y))$ holds at $\bm{t}_0$ and fails
at $\bm{t}_2$ and $\bm{t}_3$. -/
theorem baldKing_neg_body_sat_at :
    Sat baldKingModel (0 : Fin 5) baldKingAssignment baldKingNegBodyFormula ∧
      ¬ Sat baldKingModel (2 : Fin 5) baldKingAssignment baldKingNegBodyFormula ∧
      ¬ Sat baldKingModel (3 : Fin 5) baldKingAssignment baldKingNegBodyFormula := by
  refine ⟨(baldKing_neg_body_iff 0).mpr rfl, ?_, ?_⟩
  · rw [baldKing_neg_body_iff]; decide
  · rw [baldKing_neg_body_iff]; decide

/-- Tense assertions of Example 1 (`main.tex:273`):
$\mathsf{F}(\lambda x\, B(x))(\iota y\, K(y))$ holds at $\bm{t}_0$ and fails at $\bm{t}_2$, while
$\mathsf{G}(\lambda x\, B(x))(\iota y\, K(y))$ holds at $\bm{t}_3$. -/
theorem baldKing_tense_claims :
    Sat baldKingModel (0 : Fin 5) baldKingAssignment (.future baldKingFormula) ∧
      Sat baldKingModel (3 : Fin 5) baldKingAssignment (.going baldKingFormula) ∧
      ¬ Sat baldKingModel (2 : Fin 5) baldKingAssignment (.future baldKingFormula) := by
  have hfut0 : Sat baldKingModel (0 : Fin 5) baldKingAssignment (.future baldKingFormula) ↔
      ∃ s : Fin 5, ((0 : Fin 5), s) ∈ baldKingModel.frame.prec ∧
        Sat baldKingModel s baldKingAssignment baldKingFormula :=
    sat_future baldKingModel (0 : Fin 5) baldKingAssignment baldKingFormula
  have hgo3 : Sat baldKingModel (3 : Fin 5) baldKingAssignment (.going baldKingFormula) ↔
      ∀ s : Fin 5, ((3 : Fin 5), s) ∈ baldKingModel.frame.prec →
        Sat baldKingModel s baldKingAssignment baldKingFormula :=
    sat_going baldKingModel (3 : Fin 5) baldKingAssignment baldKingFormula
  have hfut2 : Sat baldKingModel (2 : Fin 5) baldKingAssignment (.future baldKingFormula) ↔
      ∃ s : Fin 5, ((2 : Fin 5), s) ∈ baldKingModel.frame.prec ∧
        Sat baldKingModel s baldKingAssignment baldKingFormula :=
    sat_future baldKingModel (2 : Fin 5) baldKingAssignment baldKingFormula
  rw [hfut0, hgo3, hfut2]
  simp only [baldKing_sat_iff, mem_baldKingPrec_iff]
  refine ⟨⟨(1 : Fin 5), by decide⟩, fun s hs ↦ ?_, ?_⟩
  · rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · cases h
    · cases h
    · cases h
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨s, hs, hs2⟩
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases h
    · cases h
    · exact absurd hs2 (by decide)
    · cases h
    · cases h

end BaldKingExample

end Papers.arxiv_2412_01484
