module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01712.Semantics
public import Papers.arxiv_2412_01712.Calculus
import Mathlib.Data.Multiset.Basic

/-!
# Soundness Refutation (Theorem 1) and Soundness of the 28-Rule Sound Fragment

This module formalizes the semantic analysis of Theorem 1 (`Soundness`, `main.tex:570-572`)
of Indrzejczak and Petrukhin (`arXiv:2412.01712`).

In both strong Kleene (`K₃`) and weak Kleene (`K₃^w`) neutral free semantics, the full
bisequent calculus of Figures 1–5 is **not** sound: three primitive rules are unsound,
namely `(| ⇒ =)` (`idSubst`, `main.tex:468-471`), `(| ι ⇒ 1)` (`ddPi1`, `main.tex:512-514`),
and `(| ι ⇒ 2)` (`ddPi2`, `main.tex:525-528`). Conversely, all four axiomatic schemas and
all remaining 28 inference rules are sound in both `K₃` and `K₃^w`.

## Main definitions

- `DerivableSoundH`, `DerivableSound`: the 28-rule sound fragment of `DerivableH`
  obtained by omitting the three unsound rules `idSubst`, `ddPi1`, and `ddPi2`.

## Main results

- `not_sound_idSubst`, `not_sound_ddPi1`, `not_sound_ddPi2`: concrete 1-step derivations
  whose conclusions are falsified on explicit `NeutralStructure` countermodels.
- `not_soundness`: **Refutation of Theorem 1 (`main.tex:570-572`)** in both `K₃` and `K₃^w`.
- `soundness_soundFragment`: every bisequent derivable in the 28-rule sound fragment is
  valid in both `K₃` and `K₃^w`.
-/

public section

namespace Papers.arxiv_2412_01712

open Cslib.Logic.Kleene

/-! ### Countermodels and refutation of Theorem 1 (`main.tex:570-572`) -/

/-- Neutral structure with empty existence domain `I(E) = ∅`. -/
def emptyDomStructure : NeutralStructure where
  existsSet := ∅
  eqRel _ _ := False
  eqRel_left h := False.elim h
  eqRel_right h := False.elim h
  eqRel_refl h := False.elim h
  eqRel_symm h := False.elim h
  eqRel_trans h _ := False.elim h
  pred _ _ _ := False
  pred_mem h := False.elim h
  pred_congr _ h := False.elim h

/-- Neutral structure with `I(E) = {0, 1}`, diagonal identity, and `I(P₀) = {0, 1}`
(so `ιx P₀(x)` fails uniqueness and is non-denoting). -/
def twoElemTruePredStructure : NeutralStructure where
  existsSet := {0, 1}
  eqRel a b := a ∈ ({0, 1} : Set ℕ) ∧ a = b
  eqRel_left h := h.1
  eqRel_right h := h.2 ▸ h.1
  eqRel_refl h := ⟨h, rfl⟩
  eqRel_symm h := ⟨h.2 ▸ h.1, h.2.symm⟩
  eqRel_trans h₁ h₂ := ⟨h₁.1, h₁.2.trans h₂.2⟩
  pred k p ts := k = 1 ∧ p = 0 ∧ ∀ i, ts i ∈ ({0, 1} : Set ℕ)
  pred_mem h i := h.2.2 i
  pred_congr hcongr h := by
    refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
    rw [← (hcongr i).2]
    exact h.2.2 i

/-- Witness bisequent showing unsoundness of `(| ⇒ =)` (`idSubst`, `main.tex:468-471`):
`⇒ P₀(1) | 0 = 1, P₀(0) ⇒`. -/
@[expose]
def idSubstCounterexample : Bisequent :=
  ⟨0, .pred 1 0 (fun _ ↦ .param 1) ::ₘ 0,
   .eq (.param 0) (.param 1) ::ₘ .pred 1 0 (fun _ ↦ .param 0) ::ₘ 0, 0⟩

/-- `idSubstCounterexample` is derivable in 1 step of `(| ⇒ =)` from three axioms. -/
theorem derivable_idSubstCounterexample (v : KleeneVariant) :
    DerivableH v 1 idSubstCounterexample :=
  .idSubst (A := .pred 1 0 (fun _ ↦ .bvar 0)) (t := .param 0) (s := .param 1) (sym := false)
    trivial
    (.ax (Or.inr (Or.inr (Or.inl ⟨.eq (.param 0) (.param 1), trivial, by simp, by simp⟩))))
    (.ax (Or.inr (Or.inr (Or.inl ⟨.pred 1 0 (fun _ ↦ .param 0), trivial, by simp, by simp⟩))))
    (.ax (Or.inr (Or.inl ⟨.pred 1 0 (fun _ ↦ .param 1), trivial, by simp, by simp⟩)))

/-- Unsoundness of `(| ⇒ =)` (`idSubst`): `idSubstCounterexample` is derivable in 1 step
yet invalid in both `K₃` and `K₃^w` (falsified on `emptyDomStructure`). -/
theorem not_sound_idSubst (v : KleeneVariant) :
    Derivable v idSubstCounterexample ∧ ¬ Valid v idSubstCounterexample := by
  refine ⟨⟨1, derivable_idSubstCounterexample v⟩, fun hval ↦ ?_⟩
  have hsat := hval emptyDomStructure
  rcases hsat with ⟨γ, hγ, _⟩ | ⟨δ, hδ, hvalδ⟩ | ⟨π, hπ, hvalπ⟩ | ⟨σ, hσ, _⟩
  · simp [idSubstCounterexample] at hγ
  · simp only [idSubstCounterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hδ
    subst hδ
    have hu : eval v emptyDomStructure (.pred 1 0 (fun _ ↦ .param 1)) = .unknown := by
      simp [eval_eq, evalAux_pred, evalTerm_param, emptyDomStructure]
    rw [hu] at hvalδ; cases hvalδ
  · simp only [idSubstCounterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hπ
    rcases hπ with rfl | rfl
    · have hu : eval v emptyDomStructure (.eq (.param 0) (.param 1)) = .unknown := by
        simp [eval_eq, evalAux_eq, evalTerm_param, emptyDomStructure]
      rw [hu] at hvalπ; cases hvalπ
    · have hu : eval v emptyDomStructure (.pred 1 0 (fun _ ↦ .param 0)) = .unknown := by
        simp [eval_eq, evalAux_pred, evalTerm_param, emptyDomStructure]
      rw [hu] at hvalπ; cases hvalπ
  · simp [idSubstCounterexample] at hσ

/-- Witness bisequent showing unsoundness of `(| ι ⇒ 1)` (`ddPi1`, `main.tex:512-514`):
`E 0 ⇒ P₀(0) | 0 = ιx P₀(x) ⇒`. -/
@[expose]
def ddPi1Counterexample : Bisequent :=
  ⟨.existsE (.param 0) ::ₘ 0,
   .pred 1 0 (fun _ ↦ .param 0) ::ₘ 0,
   .eq (.param 0) (.iota (.pred 1 0 (fun _ ↦ .bvar 0))) ::ₘ 0, 0⟩

/-- `ddPi1Counterexample` is derivable in 1 step of `(| ι ⇒ 1)` from Axiom 4. -/
theorem derivable_ddPi1Counterexample (v : KleeneVariant) :
    DerivableH v 1 ddPi1Counterexample := by
  refine .ddPi1 (φ := .pred 1 0 (fun _ ↦ .bvar 0)) (c := 0)
    (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    (.ax (Or.inr (Or.inr (Or.inr ⟨.pred 1 0 (fun _ ↦ .param 0), trivial, ?_, by simp, ?_⟩))))
  · intro t ht
    simp only [Formula.atomArgs_pred, List.mem_ofFn] at ht
    rcases ht with ⟨i, rfl⟩
    simp
  · simp

/-- Unsoundness of `(| ι ⇒ 1)` (`ddPi1`): `ddPi1Counterexample` is derivable in 1 step
yet invalid in both `K₃` and `K₃^w` (falsified on `emptyPredStructure`). -/
theorem not_sound_ddPi1 (v : KleeneVariant) :
    Derivable v ddPi1Counterexample ∧ ¬ Valid v ddPi1Counterexample := by
  classical
  refine ⟨⟨1, derivable_ddPi1Counterexample v⟩, fun hval ↦ ?_⟩
  have hsat := hval emptyPredStructure
  rcases hsat with ⟨γ, hγ, hvalγ⟩ | ⟨δ, hδ, hvalδ⟩ | ⟨π, hπ, hvalπ⟩ | ⟨σ, hσ, _⟩
  · simp only [ddPi1Counterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hγ
    subst hγ
    have ht : eval v emptyPredStructure (.existsE (.param 0)) = .true := by
      simp [eval_eq, evalAux_existsE, evalTerm_param]
    exact hvalγ ht
  · simp only [ddPi1Counterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hδ
    subst hδ
    have hf : eval v emptyPredStructure (.pred 1 0 (fun _ ↦ .param 0)) = .false := by
      simp [eval_eq, evalAux_pred, evalTerm_param]
    rw [hf] at hvalδ; cases hvalδ
  · simp only [ddPi1Counterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hπ
    subst hπ
    have hno : ¬ ∃ a, DenotesDD v emptyPredStructure (.pred 1 0 (fun _ ↦ .bvar 0)) a := by
      rintro ⟨a, ha, htrue, _⟩
      simp only [emptyPredStructure_existsSet, Set.mem_singleton_iff] at ha
      subst ha
      simp [evalBase_eq, evalBaseAux_pred] at htrue
    have hu : eval v emptyPredStructure
        (.eq (.param 0) (.iota (.pred 1 0 (fun _ ↦ .bvar 0)))) = .unknown := by
      have h0mem : (0 : ℕ) ∈ emptyPredStructure.existsSet := rfl
      simp only [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota, h0mem, ↓reduceIte,
        hno, ↓reduceDIte]
    rw [hu] at hvalπ; cases hvalπ
  · simp [ddPi1Counterexample] at hσ

/-- Witness bisequent showing unsoundness of `(| ι ⇒ 2)` (`ddPi2`, `main.tex:525-528`):
`E 0, E 1 ⇒ 0 = 1 | P₀(0), 1 = ιx P₀(x) ⇒`. -/
@[expose]
def ddPi2Counterexample : Bisequent :=
  ⟨.existsE (.param 0) ::ₘ .existsE (.param 1) ::ₘ 0,
   .eq (.param 0) (.param 1) ::ₘ 0,
   .pred 1 0 (fun _ ↦ .param 0) ::ₘ .eq (.param 1) (.iota (.pred 1 0 (fun _ ↦ .bvar 0))) ::ₘ 0,
   0⟩

/-- `ddPi2Counterexample` is derivable in 1 step of `(| ι ⇒ 2)` from two Axiom 4 instances. -/
theorem derivable_ddPi2Counterexample (v : KleeneVariant) :
    DerivableH v 1 ddPi2Counterexample := by
  refine .ddPi2 (φ := .pred 1 0 (fun _ ↦ .bvar 0)) (b := 0) (c := 1)
    (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    (.ax (Or.inr (Or.inr (Or.inr ⟨.pred 1 0 (fun _ ↦ .param 0), trivial, ?_, ?_, by simp⟩))))
    (.ax (Or.inr (Or.inr (Or.inr ⟨.eq (.param 0) (.param 1), trivial, ?_, by simp, by simp⟩))))
  · intro t ht
    simp only [Formula.atomArgs_pred, List.mem_ofFn] at ht
    rcases ht with ⟨i, rfl⟩
    simp
  · simp
  · intro t ht
    simp only [Formula.atomArgs_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp

/-- Unsoundness of `(| ι ⇒ 2)` (`ddPi2`): `ddPi2Counterexample` is derivable in 1 step
yet invalid in both `K₃` and `K₃^w` (falsified on `twoElemTruePredStructure`). -/
theorem not_sound_ddPi2 (v : KleeneVariant) :
    Derivable v ddPi2Counterexample ∧ ¬ Valid v ddPi2Counterexample := by
  classical
  refine ⟨⟨1, derivable_ddPi2Counterexample v⟩, fun hval ↦ ?_⟩
  have hsat := hval twoElemTruePredStructure
  rcases hsat with ⟨γ, hγ, hvalγ⟩ | ⟨δ, hδ, hvalδ⟩ | ⟨π, hπ, hvalπ⟩ | ⟨σ, hσ, _⟩
  · simp only [ddPi2Counterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hγ
    rcases hγ with rfl | rfl
    · exact hvalγ (by simp [eval_eq, evalAux_existsE, evalTerm_param, twoElemTruePredStructure])
    · exact hvalγ (by simp [eval_eq, evalAux_existsE, evalTerm_param, twoElemTruePredStructure])
  · simp only [ddPi2Counterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hδ
    subst hδ
    have hf : eval v twoElemTruePredStructure (.eq (.param 0) (.param 1)) = .false := by
      simp [eval_eq, evalAux_eq, evalTerm_param, twoElemTruePredStructure]
    rw [hf] at hvalδ; cases hvalδ
  · simp only [ddPi2Counterexample, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hπ
    rcases hπ with rfl | rfl
    · have ht : eval v twoElemTruePredStructure (.pred 1 0 (fun _ ↦ .param 0)) = .true := by
        simp [eval_eq, evalAux_pred, evalTerm_param, twoElemTruePredStructure]
      rw [ht] at hvalπ; cases hvalπ
    · have hno : ¬ ∃ a, DenotesDD v twoElemTruePredStructure (.pred 1 0 (fun _ ↦ .bvar 0)) a := by
        rintro ⟨a, ha, _, huniq⟩
        simp only [twoElemTruePredStructure, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl
        · have hf := huniq 1 (by simp [twoElemTruePredStructure])
            (by simp [twoElemTruePredStructure])
          simp [evalBase_eq, evalBaseAux_pred, twoElemTruePredStructure] at hf
        · have hf := huniq 0 (by simp [twoElemTruePredStructure])
            (by simp [twoElemTruePredStructure])
          simp [evalBase_eq, evalBaseAux_pred, twoElemTruePredStructure] at hf
      have hu : eval v twoElemTruePredStructure
          (.eq (.param 1) (.iota (.pred 1 0 (fun _ ↦ .bvar 0)))) = .unknown := by
        have h1mem : (1 : ℕ) ∈ twoElemTruePredStructure.existsSet := by
          simp [twoElemTruePredStructure]
        simp only [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota, h1mem, ↓reduceIte,
          hno, ↓reduceDIte]
      rw [hu] at hvalπ; cases hvalπ
  · simp [ddPi2Counterexample] at hσ

/-- **Refutation of Theorem 1 (Soundness, `main.tex:570-572`)**:
for both strong Kleene (`K₃`) and weak Kleene (`K₃^w`), the full bisequent calculus
`Derivable v` is NOT sound with respect to `Valid v`. -/
theorem not_soundness (v : KleeneVariant) : ¬ (∀ B, Derivable v B → Valid v B) := by
  intro hsound
  exact (not_sound_ddPi1 v).2 (hsound _ (not_sound_ddPi1 v).1)

/-! ### The 28-rule sound fragment and its soundness theorem -/

/-- Height-bounded derivability in the 28-rule sound fragment of the bisequent calculus
(all 4 axioms and all rules of Figures 1–5 except the three unsound rules
`idSubst`, `ddPi1`, and `ddPi2`). -/
inductive DerivableSoundH (v : KleeneVariant) : ℕ → Bisequent → Prop
  | ax {B : Bisequent} : IsAxiom B → DerivableSoundH v 0 B
  | negGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableSoundH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨.neg φ ::ₘ Γ, Δ, Λ, Θ⟩
  | negDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableSoundH v n ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .neg φ ::ₘ Δ, Λ, Θ⟩
  | negPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableSoundH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, .neg φ ::ₘ Λ, Θ⟩
  | negSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableSoundH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, .neg φ ::ₘ Θ⟩
  | andGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableSoundH v n ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨.and φ ψ ::ₘ Γ, Δ, Λ, Θ⟩
  | andDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableSoundH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, ψ ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .and φ ψ ::ₘ Δ, Λ, Θ⟩
  | andPiStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableSoundH v n ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩
  | andSigmaStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableSoundH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, .and φ ψ ::ₘ Θ⟩
  | andPiWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableSoundH v n ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩
  | andSigmaWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableSoundH v n ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, .and φ ψ ::ₘ Θ⟩
  | impSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableSoundH v n ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, .imp φ ψ ::ₘ Θ⟩
  | impPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableSoundH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, Δ, ψ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, .imp φ ψ ::ₘ Λ, Θ⟩
  | impDeltaStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableSoundH v n ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩
  | impGammaStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableSoundH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨ψ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩
  | impDeltaWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableSoundH v n ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩
  | impGammaWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableSoundH v n ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩
  | allDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {a : ℕ} :
      Bisequent.Fresh a ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨.existsE (.param a) ::ₘ Γ, φ.openParam a ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩
  | allSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {a : ℕ} :
      Bisequent.Fresh a ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, φ.openParam a ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩
  | allGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {b : ℕ} :
      .existsE (.param b) ∈ Γ →
      .all φ ∈ Γ →
      DerivableSoundH v n ⟨φ.openParam b ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | allPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {b : ℕ} :
      .existsE (.param b) ∈ Γ →
      .all φ ∈ Λ →
      DerivableSoundH v n ⟨Γ, Δ, φ.openParam b ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | existsGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} {t : ClosedTerm} :
      A.IsRegularAtom →
      A ∈ Γ →
      t ∈ A.atomArgs →
      DerivableSoundH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | existsSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} {t : ClosedTerm} :
      A.IsRegularAtom →
      A ∈ Θ →
      t ∈ A.atomArgs →
      DerivableSoundH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | existsPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} :
      A.IsRegularAtom →
      (∀ t ∈ A.atomArgs, .existsE t ∈ Γ) →
      DerivableSoundH v n ⟨A ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, A ::ₘ Λ, Θ⟩
  | existsDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} :
      A.IsRegularAtom →
      (∀ t ∈ A.atomArgs, .existsE t ∈ Γ) →
      DerivableSoundH v n ⟨Γ, Δ, Λ, A ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, A ::ₘ Δ, Λ, Θ⟩
  | eTr1 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm} :
      DerivableSoundH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, .existsE t ::ₘ Λ, Θ⟩
  | eTr2 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm} :
      DerivableSoundH v n ⟨Γ, Δ, Λ, .existsE t ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .existsE t ::ₘ Δ, Λ, Θ⟩
  | idRefl {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm} :
      .existsE t ∈ Γ →
      DerivableSoundH v n ⟨.eq t t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | eIota {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {a : ℕ} :
      .existsE (.iota φ) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨.eq (.param a) (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddGamma1 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {c : ℕ} :
      .eq (.param c) (.iota φ) ∈ Γ →
      .existsE (.param c) ∈ Γ →
      DerivableSoundH v n ⟨(φ.openParam c).toFormula ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddGamma2 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {b c : ℕ} :
      .eq (.param c) (.iota φ) ∈ Γ →
      .existsE (.param b) ∈ Γ →
      .existsE (.param c) ∈ Γ →
      DerivableSoundH v n ⟨Γ, Δ, Λ, (φ.openParam b).toFormula ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨.eq (.param b) (.param c) ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {a c : ℕ} :
      .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨Γ, Δ, Λ, (φ.openParam c).toFormula ::ₘ Θ⟩ →
      DerivableSoundH v n ⟨.existsE (.param a) ::ₘ (φ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
        .eq (.param a) (.param c) ::ₘ Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩
  | ddDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {a c : ℕ} :
      .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨Γ, (φ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩ →
      DerivableSoundH v n ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
        (φ.openParam a).toFormula ::ₘ Λ, Θ⟩ →
      DerivableSoundH v (n + 1) ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩

/-- Unbounded derivability in the 28-rule sound fragment. -/
@[expose]
def DerivableSound (v : KleeneVariant) (B : Bisequent) : Prop :=
  ∃ n, DerivableSoundH v n B

/-- Every derivation in the sound fragment embeds directly into the full calculus. -/
theorem DerivableSoundH.toDerivableH {v : KleeneVariant} {n : ℕ} {B : Bisequent}
    (h : DerivableSoundH v n B) : DerivableH v n B := by
  induction h with
  | ax hax => exact .ax hax
  | negGamma _ ih => exact .negGamma ih
  | negDelta _ ih => exact .negDelta ih
  | negPi _ ih => exact .negPi ih
  | negSigma _ ih => exact .negSigma ih
  | andGamma _ ih => exact .andGamma ih
  | andDelta _ _ ih₁ ih₂ => exact .andDelta ih₁ ih₂
  | andPiStrong hv _ ih => exact .andPiStrong hv ih
  | andSigmaStrong hv _ _ ih₁ ih₂ => exact .andSigmaStrong hv ih₁ ih₂
  | andPiWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .andPiWeak hv ih₁ ih₂ ih₃
  | andSigmaWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .andSigmaWeak hv ih₁ ih₂ ih₃
  | impSigma _ ih => exact .impSigma ih
  | impPi _ _ ih₁ ih₂ => exact .impPi ih₁ ih₂
  | impDeltaStrong hv _ ih => exact .impDeltaStrong hv ih
  | impGammaStrong hv _ _ ih₁ ih₂ => exact .impGammaStrong hv ih₁ ih₂
  | impDeltaWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .impDeltaWeak hv ih₁ ih₂ ih₃
  | impGammaWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .impGammaWeak hv ih₁ ih₂ ih₃
  | allDelta hf _ ih => exact .allDelta hf ih
  | allSigma hf _ ih => exact .allSigma hf ih
  | allGamma hE hA _ ih => exact .allGamma hE hA ih
  | allPi hE hA _ ih => exact .allPi hE hA ih
  | existsGamma hR hA ht _ ih => exact .existsGamma hR hA ht ih
  | existsSigma hR hA ht _ ih => exact .existsSigma hR hA ht ih
  | existsPi hR hE _ ih => exact .existsPi hR hE ih
  | existsDelta hR hE _ ih => exact .existsDelta hR hE ih
  | eTr1 _ ih => exact .eTr1 ih
  | eTr2 _ ih => exact .eTr2 ih
  | idRefl hE _ ih => exact .idRefl hE ih
  | eIota hE hf _ ih => exact .eIota hE hf ih
  | ddGamma1 hEq hEc _ ih => exact .ddGamma1 hEq hEc ih
  | ddGamma2 hEq hEb hEc _ _ ih₁ ih₂ => exact .ddGamma2 hEq hEb hEc ih₁ ih₂
  | ddSigma hEc hf _ _ ih₁ ih₂ => exact .ddSigma hEc hf ih₁ ih₂
  | ddDelta hEc hf _ _ ih₁ ih₂ => exact .ddDelta hEc hf ih₁ ih₂

/-- Non-vacuity: the sound fragment and the full calculus both admit valid derivations. -/
theorem nonvacuous_derivableSound (v : KleeneVariant) :
    ∃ B, DerivableSound v B ∧ Derivable v B ∧ Valid v B := by
  let B : Bisequent := ⟨.existsE (.param 0) ::ₘ 0, .existsE (.param 0) ::ₘ 0, 0, 0⟩
  have hS : DerivableSound v B :=
    ⟨0, .ax (Or.inr (Or.inl ⟨.existsE (.param 0), trivial, by simp [B], by simp [B]⟩))⟩
  refine ⟨B, hS, ⟨hS.choose, hS.choose_spec.toDerivableH⟩, fun M ↦ ?_⟩
  by_cases h : eval v M (.existsE (.param 0)) = .true
  · exact Or.inr (Or.inl ⟨_, by simp [B], h⟩)
  · exact Or.inl ⟨_, by simp [B], h⟩

private theorem not_satisfies_iff {v : KleeneVariant} {M : NeutralStructure} {B : Bisequent} :
    ¬ Satisfies v M B ↔
      (∀ γ ∈ B.gamma, eval v M γ = .true) ∧
      (∀ δ ∈ B.delta, eval v M δ ≠ .true) ∧
      (∀ π ∈ B.pi, eval v M π ≠ .false) ∧
      (∀ σ ∈ B.sigma, eval v M σ = .false) := by
  rw [satisfies_iff]
  push Not
  rfl

private theorem falsify {v : KleeneVariant} {M : NeutralStructure} {B : Bisequent}
    (hsat : Satisfies v M B)
    (hΓ : ∀ γ ∈ B.gamma, eval v M γ = .true)
    (hΔ : ∀ δ ∈ B.delta, eval v M δ ≠ .true)
    (hΛ : ∀ π ∈ B.pi, eval v M π ≠ .false)
    (hΘ : ∀ σ ∈ B.sigma, eval v M σ = .false) : False :=
  (not_satisfies_iff.mpr ⟨hΓ, hΔ, hΛ, hΘ⟩) hsat

private theorem eval_existsE_eq_true_iff {v : KleeneVariant} {M : NeutralStructure}
    {t : ClosedTerm} :
    eval v M (.existsE t) = .true ↔ (evalTerm v M Fin.elim0 t).isSome := by
  simp only [eval_eq, evalAux_existsE]
  cases h : (evalTerm v M Fin.elim0 t).isSome <;> simp

private theorem eval_existsE_param_eq_true_iff {v : KleeneVariant} {M : NeutralStructure} {a : ℕ} :
    eval v M (.existsE (.param a)) = .true ↔ a ∈ M.existsSet := by
  classical
  simp only [eval_existsE_eq_true_iff, evalTerm_param]
  split_ifs with h <;> simp [h]

private theorem eval_predOrEq_ne_unknown {v : KleeneVariant} {M : NeutralStructure} {A : Sentence}
    (hpe : IsPredOrEq A) (hE : ∀ t ∈ A.atomArgs, eval v M (.existsE t) = .true) :
    eval v M A ≠ .unknown := by
  classical
  cases A with
  | pred k p ts =>
      have hall : ∀ i, (evalTerm v M Fin.elim0 (ts i)).isSome := fun i ↦
        eval_existsE_eq_true_iff.mp (hE (ts i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
      simp only [eval_eq, evalAux_pred]
      split_ifs <;> simp
  | eq t₁ t₂ =>
      have h1 : (evalTerm v M Fin.elim0 t₁).isSome :=
        eval_existsE_eq_true_iff.mp (hE t₁ (by simp))
      have h2 : (evalTerm v M Fin.elim0 t₂).isSome :=
        eval_existsE_eq_true_iff.mp (hE t₂ (by simp))
      rw [Option.isSome_iff_exists] at h1 h2
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
      simp only [eval_eq, evalAux_eq, ha, hb]
      split_ifs <;> simp
  | _ => exact False.elim hpe

private theorem eval_regularAtom_arg_exists {v : KleeneVariant} {M : NeutralStructure}
    {A : Sentence} {t : ClosedTerm}
    (hR : A.IsRegularAtom) (ht : t ∈ A.atomArgs) (hne : eval v M A ≠ .unknown) :
    eval v M (.existsE t) = .true := by
  classical
  rw [eval_existsE_eq_true_iff]
  cases A with
  | pred k p ts =>
      simp only [Formula.atomArgs_pred, List.mem_ofFn] at ht
      rcases ht with ⟨i, rfl⟩
      by_contra hn
      have hnotall : ¬ ∀ j, (evalTerm v M Fin.elim0 (ts j)).isSome := fun hall ↦ hn (hall i)
      simp only [eval_eq, evalAux_pred, hnotall, ↓reduceDIte] at hne
      exact hne rfl
  | eq t₁ t₂ =>
      simp only [Formula.atomArgs_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
      cases h1 : evalTerm v M Fin.elim0 t₁ <;> cases h2 : evalTerm v M Fin.elim0 t₂ <;>
        simp [eval_eq, evalAux_eq, h1, h2] at hne
      rcases ht with rfl | rfl <;> simp [h1, h2]
  | _ => exact False.elim hR

private theorem isRegularAtom_to_isPredOrEq {A : Sentence} (hR : A.IsRegularAtom) :
    IsPredOrEq A := by
  cases A with
  | pred _ _ _ => trivial
  | eq _ _ => trivial
  | _ => exact False.elim hR

private theorem eval_openParam_eq (v : KleeneVariant) (M : NeutralStructure) (φ : Formula 1)
    (b : ℕ) :
    eval v M (φ.openParam b) = evalAux v M (Fin.cases b Fin.elim0) φ := by
  have hfin : (Fin.cases b (Fin.elim0 : Fin 0 → ℕ)) = fun _ : Fin 1 ↦ b := by
    funext i; match i with | ⟨0, _⟩ => rfl
  rw [hfin]
  exact evalAux_bind_param v M Fin.elim0 (fun _ ↦ b) φ

private theorem mem_params_of_mem_gamma {x : ℕ} {φ : Sentence} {B : Bisequent}
    (hφ : φ ∈ B.gamma) (hx : x ∈ φ.params) : x ∈ B.params := by
  by_contra hn; exact (Bisequent.fresh_iff_not_mem_params.mpr hn).1 φ hφ hx

private theorem mem_params_of_mem_delta {x : ℕ} {φ : Sentence} {B : Bisequent}
    (hφ : φ ∈ B.delta) (hx : x ∈ φ.params) : x ∈ B.params := by
  by_contra hn; exact (Bisequent.fresh_iff_not_mem_params.mpr hn).2.1 φ hφ hx

private theorem mem_params_of_mem_pi {x : ℕ} {φ : Sentence} {B : Bisequent}
    (hφ : φ ∈ B.pi) (hx : x ∈ φ.params) : x ∈ B.params := by
  by_contra hn; exact (Bisequent.fresh_iff_not_mem_params.mpr hn).2.2.1 φ hφ hx

private theorem mem_params_of_mem_sigma {x : ℕ} {φ : Sentence} {B : Bisequent}
    (hφ : φ ∈ B.sigma) (hx : x ∈ φ.params) : x ∈ B.params := by
  by_contra hn; exact (Bisequent.fresh_iff_not_mem_params.mpr hn).2.2.2 φ hφ hx

private theorem baseFormula_mapParam_id {n : ℕ} (φ : BaseFormula n) :
    φ.mapParam id = φ := by
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.mapParam_pred]
      congr 1; funext i; cases ts i <;> rfl
  | existsE t => cases t <;> rfl
  | eq t₁ t₂ => cases t₁ <;> cases t₂ <;> rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

private theorem eval_pullback_eq_of_fix {v : KleeneVariant} {M : NeutralStructure} {f : ℕ → ℕ}
    (hf : Function.Surjective f) {φ : Sentence} (hfix : ∀ x ∈ φ.params, f x = x) :
    eval v (M.pullback f) φ = eval v M φ := by
  rw [eval_pullback v M hf φ]
  have hid : φ.mapParam f = φ := by
    conv_rhs => rw [← Formula.mapParam_id φ]
    exact Formula.mapParam_congr hfix
  rw [hid]

/-- Soundness of the 28-rule sound fragment (`DerivableSoundH`) in both `K₃` and `K₃^w`. -/
theorem soundness_soundFragmentH (v : KleeneVariant) {n : ℕ} {B : Bisequent}
    (h : DerivableSoundH v n B) : Valid v B := by
  classical
  induction h with
  | ax hax =>
      intro M
      by_contra hns
      rw [not_satisfies_iff] at hns
      rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      rcases hax with ⟨φ, _, h1, h2⟩ | ⟨φ, _, h1, h2⟩ | ⟨φ, _, h1, h2⟩ | ⟨φ, hpe, hall, h1, h2⟩
      · have h1' := hΓ φ h1; have h2' := hΘ φ h2; rw [h1'] at h2'; cases h2'
      · exact hΔ φ h2 (hΓ φ h1)
      · exact hΛ φ h1 (hΘ φ h2)
      · have hnu := eval_predOrEq_ne_unknown hpe (fun t ht ↦ hΓ _ (hall t ht))
        have hnt := hΔ φ h1
        have hnf := hΛ φ h2
        cases hv : eval v M φ <;> simp [hv] at hnu hnt hnf
  | @negGamma _ Γ Δ Λ Θ φ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hneg : (eval v M φ)ᶜ = .true := hΓ _ (Multiset.mem_cons_self _ _)
      have hφ : eval v M φ = .false := by
        cases hv : eval v M φ with
        | true => rw [hv] at hneg; cases hneg
        | false => rfl
        | unknown => rw [hv] at hneg; cases hneg
      exact falsify (ih M) (fun γ hγ ↦ hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ
        (fun σ hσ ↦ (Multiset.mem_cons.mp hσ).elim (fun heq ↦ heq ▸ hφ) (fun hσ' ↦ hΘ σ hσ'))
  | @negDelta _ Γ Δ Λ Θ φ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hneg : (eval v M φ)ᶜ ≠ .true := hΔ _ (Multiset.mem_cons_self _ _)
      have hφ : eval v M φ ≠ .false := by
        intro hf; rw [hf] at hneg; exact hneg rfl
      exact falsify (ih M) hΓ (fun δ hδ ↦ hΔ δ (Multiset.mem_cons_of_mem hδ))
        (fun π hπ ↦ (Multiset.mem_cons.mp hπ).elim (fun heq ↦ heq ▸ hφ) (fun hπ' ↦ hΛ π hπ')) hΘ
  | @negPi _ Γ Δ Λ Θ φ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hneg : (eval v M φ)ᶜ ≠ .false := hΛ _ (Multiset.mem_cons_self _ _)
      have hφ : eval v M φ ≠ .true := by
        intro ht; rw [ht] at hneg; exact hneg rfl
      exact falsify (ih M) hΓ
        (fun δ hδ ↦ (Multiset.mem_cons.mp hδ).elim (fun heq ↦ heq ▸ hφ) (fun hδ' ↦ hΔ δ hδ'))
        (fun π hπ ↦ hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
  | @negSigma _ Γ Δ Λ Θ φ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hneg : (eval v M φ)ᶜ = .false := hΘ _ (Multiset.mem_cons_self _ _)
      have hφ : eval v M φ = .true := by
        cases hv : eval v M φ with
        | true => rfl
        | false => rw [hv] at hneg; cases hneg
        | unknown => rw [hv] at hneg; cases hneg
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hφ) (fun hγ' ↦ hΓ γ hγ'))
        hΔ hΛ (fun σ hσ ↦ hΘ σ (Multiset.mem_cons_of_mem hσ))
  | @andGamma _ Γ Δ Λ Θ φ ψ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hand : kleeneAnd v (eval v M φ) (eval v M ψ) = .true :=
        hΓ _ (Multiset.mem_cons_self _ _)
      have hboth : eval v M φ = .true ∧ eval v M ψ = .true := by
        cases v <;> cases h1 : eval _ M φ <;> cases h2 : eval _ M ψ <;>
          simp [h1, h2] at hand ⊢
      exact falsify (ih M) (fun γ hγ ↦ by
        rcases Multiset.mem_cons.mp hγ with rfl | hγ
        · exact hboth.1
        · rcases Multiset.mem_cons.mp hγ with rfl | hγ
          · exact hboth.2
          · exact hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ hΘ
  | @andDelta _ Γ Δ Λ Θ φ ψ _ _ ih₁ ih₂ =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hand : kleeneAnd v (eval v M φ) (eval v M ψ) ≠ .true :=
        hΔ _ (Multiset.mem_cons_self _ _)
      have hor : eval v M φ ≠ .true ∨ eval v M ψ ≠ .true := by
        cases v <;> cases h1 : eval _ M φ <;> cases h2 : eval _ M ψ <;>
          simp [h1, h2] at hand ⊢
      rcases hor with hφ | hψ
      · exact falsify (ih₁ M) hΓ (fun δ hδ ↦ by
          rcases Multiset.mem_cons.mp hδ with rfl | hδ
          · exact hφ
          · exact hΔ δ (Multiset.mem_cons_of_mem hδ)) hΛ hΘ
      · exact falsify (ih₂ M) hΓ (fun δ hδ ↦ by
          rcases Multiset.mem_cons.mp hδ with rfl | hδ
          · exact hψ
          · exact hΔ δ (Multiset.mem_cons_of_mem hδ)) hΛ hΘ
  | @andPiStrong _ Γ Δ Λ Θ φ ψ hv _ ih =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hand : eval .strong M φ ⊓ eval .strong M ψ ≠ .false :=
        hΛ _ (Multiset.mem_cons_self _ _)
      have hboth : eval .strong M φ ≠ .false ∧ eval .strong M ψ ≠ .false := by
        cases h1 : eval .strong M φ <;> cases h2 : eval .strong M ψ <;> simp [h1, h2] at hand ⊢
      exact falsify (ih M) hΓ hΔ (fun π hπ ↦ by
        rcases Multiset.mem_cons.mp hπ with rfl | hπ
        · exact hboth.1
        · rcases Multiset.mem_cons.mp hπ with rfl | hπ
          · exact hboth.2
          · exact hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
  | @andSigmaStrong _ Γ Δ Λ Θ φ ψ hv _ _ ih₁ ih₂ =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hand : eval .strong M φ ⊓ eval .strong M ψ = .false :=
        hΘ _ (Multiset.mem_cons_self _ _)
      have hor : eval .strong M φ = .false ∨ eval .strong M ψ = .false := by
        cases h1 : eval .strong M φ <;> cases h2 : eval .strong M ψ <;> simp [h1, h2] at hand ⊢
      rcases hor with hφ | hψ
      · exact falsify (ih₁ M) hΓ hΔ hΛ (fun σ hσ ↦ by
          rcases Multiset.mem_cons.mp hσ with rfl | hσ
          · exact hφ
          · exact hΘ σ (Multiset.mem_cons_of_mem hσ))
      · exact falsify (ih₂ M) hΓ hΔ hΛ (fun σ hσ ↦ by
          rcases Multiset.mem_cons.mp hσ with rfl | hσ
          · exact hψ
          · exact hΘ σ (Multiset.mem_cons_of_mem hσ))
  | @andPiWeak _ Γ Δ Λ Θ φ ψ hv _ _ _ ih₁ ih₂ ih₃ =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hand : weakAnd (eval .weak M φ) (eval .weak M ψ) ≠ .false :=
        hΛ _ (Multiset.mem_cons_self _ _)
      have hcases : (eval .weak M φ ≠ .false ∧ eval .weak M ψ ≠ .false) ∨
          (eval .weak M φ ≠ .true ∧ eval .weak M φ ≠ .false) ∨
          (eval .weak M ψ ≠ .true ∧ eval .weak M ψ ≠ .false) := by
        cases h1 : eval .weak M φ <;> cases h2 : eval .weak M ψ <;>
          simp [h1, h2] at hand ⊢
      rcases hcases with ⟨hφ, hψ⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact falsify (ih₁ M) hΓ hΔ (fun π hπ ↦ by
          rcases Multiset.mem_cons.mp hπ with rfl | hπ
          · exact hφ
          · rcases Multiset.mem_cons.mp hπ with rfl | hπ
            · exact hψ
            · exact hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
      · exact falsify (ih₂ M) hΓ
          (fun δ hδ ↦ (Multiset.mem_cons.mp hδ).elim (fun heq ↦ heq ▸ h1) (fun hδ ↦ hΔ δ hδ))
          (fun π hπ ↦ by
            rcases Multiset.mem_cons.mp hπ with rfl | hπ
            · exact h2
            · exact hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
      · exact falsify (ih₃ M) hΓ
          (fun δ hδ ↦ (Multiset.mem_cons.mp hδ).elim (fun heq ↦ heq ▸ h1) (fun hδ ↦ hΔ δ hδ))
          (fun π hπ ↦ by
            rcases Multiset.mem_cons.mp hπ with rfl | hπ
            · exact h2
            · exact hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
  | @andSigmaWeak _ Γ Δ Λ Θ φ ψ hv _ _ _ ih₁ ih₂ ih₃ =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hand : weakAnd (eval .weak M φ) (eval .weak M ψ) = .false :=
        hΘ _ (Multiset.mem_cons_self _ _)
      have hcases : (eval .weak M φ = .false ∧ eval .weak M ψ = .false) ∨
          (eval .weak M φ = .true ∧ eval .weak M ψ = .false) ∨
          (eval .weak M ψ = .true ∧ eval .weak M φ = .false) := by
        cases h1 : eval .weak M φ <;> cases h2 : eval .weak M ψ <;>
          simp [h1, h2] at hand ⊢
      rcases hcases with ⟨hφ, hψ⟩ | ⟨hφ, hψ⟩ | ⟨hψ, hφ⟩
      · exact falsify (ih₁ M) hΓ hΔ hΛ (fun σ hσ ↦ by
          rcases Multiset.mem_cons.mp hσ with rfl | hσ
          · exact hφ
          · rcases Multiset.mem_cons.mp hσ with rfl | hσ
            · exact hψ
            · exact hΘ σ (Multiset.mem_cons_of_mem hσ))
      · exact falsify (ih₂ M)
          (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hφ) (fun hγ ↦ hΓ γ hγ))
          hΔ hΛ (fun σ hσ ↦ by
            rcases Multiset.mem_cons.mp hσ with rfl | hσ
            · exact hψ
            · exact hΘ σ (Multiset.mem_cons_of_mem hσ))
      · exact falsify (ih₃ M)
          (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hψ) (fun hγ ↦ hΓ γ hγ))
          hΔ hΛ (fun σ hσ ↦ by
            rcases Multiset.mem_cons.mp hσ with rfl | hσ
            · exact hφ
            · exact hΘ σ (Multiset.mem_cons_of_mem hσ))
  | @impSigma _ Γ Δ Λ Θ φ ψ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have himp : kleeneImp v (eval v M φ) (eval v M ψ) = .false :=
        hΘ _ (Multiset.mem_cons_self _ _)
      have hboth : eval v M φ = .true ∧ eval v M ψ = .false := by
        cases v <;> cases h1 : eval _ M φ <;> cases h2 : eval _ M ψ <;>
          simp [h1, h2] at himp ⊢
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hboth.1) (fun hγ ↦ hΓ γ hγ))
        hΔ hΛ (fun σ hσ ↦ by
          rcases Multiset.mem_cons.mp hσ with rfl | hσ
          · exact hboth.2
          · exact hΘ σ (Multiset.mem_cons_of_mem hσ))
  | @impPi _ Γ Δ Λ Θ φ ψ _ _ ih₁ ih₂ =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have himp : kleeneImp v (eval v M φ) (eval v M ψ) ≠ .false :=
        hΛ _ (Multiset.mem_cons_self _ _)
      have hor : eval v M φ ≠ .true ∨ eval v M ψ ≠ .false := by
        cases v <;> cases h1 : eval _ M φ <;> cases h2 : eval _ M ψ <;>
          simp [h1, h2] at himp ⊢
      rcases hor with hφ | hψ
      · exact falsify (ih₁ M) hΓ
          (fun δ hδ ↦ (Multiset.mem_cons.mp hδ).elim (fun heq ↦ heq ▸ hφ) (fun hδ ↦ hΔ δ hδ))
          (fun π hπ ↦ hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
      · exact falsify (ih₂ M) hΓ hΔ
          (fun π hπ ↦ by
            rcases Multiset.mem_cons.mp hπ with rfl | hπ
            · exact hψ
            · exact hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
  | @impDeltaStrong _ Γ Δ Λ Θ φ ψ hv _ ih =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have himp : (eval .strong M φ)ᶜ ⊔ eval .strong M ψ ≠ .true :=
        hΔ _ (Multiset.mem_cons_self _ _)
      have hboth : eval .strong M ψ ≠ .true ∧ eval .strong M φ ≠ .false := by
        cases h1 : eval .strong M φ <;> cases h2 : eval .strong M ψ <;> simp [h1, h2] at himp ⊢
      exact falsify (ih M) hΓ
        (fun δ hδ ↦ by
          rcases Multiset.mem_cons.mp hδ with rfl | hδ
          · exact hboth.1
          · exact hΔ δ (Multiset.mem_cons_of_mem hδ))
        (fun π hπ ↦ (Multiset.mem_cons.mp hπ).elim (fun heq ↦ heq ▸ hboth.2) (fun hπ ↦ hΛ π hπ))
        hΘ
  | @impGammaStrong _ Γ Δ Λ Θ φ ψ hv _ _ ih₁ ih₂ =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have himp : (eval .strong M φ)ᶜ ⊔ eval .strong M ψ = .true :=
        hΓ _ (Multiset.mem_cons_self _ _)
      have hor : eval .strong M φ = .false ∨ eval .strong M ψ = .true := by
        cases h1 : eval .strong M φ <;> cases h2 : eval .strong M ψ <;> simp [h1, h2] at himp ⊢
      rcases hor with hφ | hψ
      · exact falsify (ih₁ M) (fun γ hγ ↦ hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ
          (fun σ hσ ↦ (Multiset.mem_cons.mp hσ).elim (fun heq ↦ heq ▸ hφ) (fun hσ ↦ hΘ σ hσ))
      · exact falsify (ih₂ M)
          (fun γ hγ ↦ by
            rcases Multiset.mem_cons.mp hγ with rfl | hγ
            · exact hψ
            · exact hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ hΘ
  | @impDeltaWeak _ Γ Δ Λ Θ φ ψ hv _ _ _ ih₁ ih₂ ih₃ =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have himp : weakImp (eval .weak M φ) (eval .weak M ψ) ≠ .true :=
        hΔ _ (Multiset.mem_cons_self _ _)
      have hcases : (eval .weak M ψ ≠ .true ∧ eval .weak M φ ≠ .false) ∨
          (eval .weak M φ ≠ .true ∧ eval .weak M φ ≠ .false) ∨
          (eval .weak M ψ ≠ .true ∧ eval .weak M ψ ≠ .false) := by
        cases h1 : eval .weak M φ <;> cases h2 : eval .weak M ψ <;>
          simp [h1, h2] at himp ⊢
      rcases hcases with ⟨hψ, hφ⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact falsify (ih₁ M) hΓ
          (fun δ hδ ↦ by
            rcases Multiset.mem_cons.mp hδ with rfl | hδ
            · exact hψ
            · exact hΔ δ (Multiset.mem_cons_of_mem hδ))
          (fun π hπ ↦ (Multiset.mem_cons.mp hπ).elim (fun heq ↦ heq ▸ hφ) (fun hπ ↦ hΛ π hπ)) hΘ
      · exact falsify (ih₂ M) hΓ
          (fun δ hδ ↦ by
            rcases Multiset.mem_cons.mp hδ with rfl | hδ
            · exact h1
            · exact hΔ δ (Multiset.mem_cons_of_mem hδ))
          (fun π hπ ↦ (Multiset.mem_cons.mp hπ).elim (fun heq ↦ heq ▸ h2) (fun hπ ↦ hΛ π hπ)) hΘ
      · exact falsify (ih₃ M) hΓ
          (fun δ hδ ↦ by
            rcases Multiset.mem_cons.mp hδ with rfl | hδ
            · exact h1
            · exact hΔ δ (Multiset.mem_cons_of_mem hδ))
          (fun π hπ ↦ (Multiset.mem_cons.mp hπ).elim (fun heq ↦ heq ▸ h2) (fun hπ ↦ hΛ π hπ)) hΘ
  | @impGammaWeak _ Γ Δ Λ Θ φ ψ hv _ _ _ ih₁ ih₂ ih₃ =>
      subst hv; intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have himp : weakImp (eval .weak M φ) (eval .weak M ψ) = .true :=
        hΓ _ (Multiset.mem_cons_self _ _)
      have hcases : (eval .weak M φ = .true ∧ eval .weak M ψ = .true) ∨
          (eval .weak M φ = .false ∧ eval .weak M ψ = .false) ∨
          (eval .weak M ψ = .true ∧ eval .weak M φ = .false) := by
        cases h1 : eval .weak M φ <;> cases h2 : eval .weak M ψ <;>
          simp [h1, h2] at himp ⊢
      rcases hcases with ⟨hφ, hψ⟩ | ⟨hφ, hψ⟩ | ⟨hψ, hφ⟩
      · exact falsify (ih₁ M) (fun γ hγ ↦ by
          rcases Multiset.mem_cons.mp hγ with rfl | hγ
          · exact hφ
          · rcases Multiset.mem_cons.mp hγ with rfl | hγ
            · exact hψ
            · exact hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ hΘ
      · exact falsify (ih₂ M) (fun γ hγ ↦ hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ
          (fun σ hσ ↦ by
            rcases Multiset.mem_cons.mp hσ with rfl | hσ
            · exact hφ
            · rcases Multiset.mem_cons.mp hσ with rfl | hσ
              · exact hψ
              · exact hΘ σ hσ)
      · exact falsify (ih₃ M)
          (fun γ hγ ↦ by
            rcases Multiset.mem_cons.mp hγ with rfl | hγ
            · exact hψ
            · exact hΓ γ (Multiset.mem_cons_of_mem hγ)) hΔ hΛ
          (fun σ hσ ↦ (Multiset.mem_cons.mp hσ).elim (fun heq ↦ heq ▸ hφ) (fun hσ ↦ hΘ σ hσ))
  | @allDelta _ Γ Δ Λ Θ φ a hfr _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hall : evalAll (fun t ↦ evalAux v M (Fin.cases t Fin.elim0) φ) M.existsSet ≠ .true :=
        hΔ _ (Multiset.mem_cons_self _ _)
      rw [ne_eq, evalAll_eq_true_iff] at hall; push Not at hall
      rcases hall with ⟨b, hb, hφb⟩
      let B₀ : Bisequent := ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩
      obtain ⟨f, hfsurj, hffix, hfa⟩ := exists_surj_fixing B₀.params
        (Bisequent.fresh_iff_not_mem_params.mp hfr) b
      have hparB : ∀ ψ, ψ ∈ Γ ∨ ψ ∈ Δ ∨ ψ ∈ Λ ∨ ψ ∈ Θ →
          eval v (M.pullback f) ψ = eval v M ψ := by
        intro ψ hψ
        refine eval_pullback_eq_of_fix hfsurj (fun x hx ↦ hffix x ?_)
        rcases hψ with h | h | h | h
        · exact mem_params_of_mem_gamma (B := B₀) h hx
        · exact mem_params_of_mem_delta (B := B₀) (Multiset.mem_cons_of_mem h) hx
        · exact mem_params_of_mem_pi (B := B₀) h hx
        · exact mem_params_of_mem_sigma (B := B₀) h hx
      have hEa : eval v (M.pullback f) (.existsE (.param a)) = .true := by
        rw [eval_existsE_param_eq_true_iff]
        change f a ∈ M.existsSet; rwa [hfa]
      have hφa : eval v (M.pullback f) (φ.openParam a) ≠ .true := by
        rw [eval_pullback v M hfsurj, Formula.mapParam_openParam, hfa]
        have hφfix : φ.mapParam f = φ := by
          conv_rhs => rw [← Formula.mapParam_id φ]
          refine Formula.mapParam_congr (fun x hx ↦ hffix x ?_)
          exact mem_params_of_mem_delta (B := B₀) (Multiset.mem_cons_self _ _) (by simpa using hx)
        rw [hφfix, eval_openParam_eq]
        exact hφb
      exact falsify (ih (M.pullback f))
        (fun γ hγ ↦ by
          rcases Multiset.mem_cons.mp hγ with rfl | hγ
          · exact hEa
          · rw [hparB γ (Or.inl hγ)]; exact hΓ γ hγ)
        (fun δ hδ ↦ by
          rcases Multiset.mem_cons.mp hδ with rfl | hδ
          · exact hφa
          · rw [hparB δ (Or.inr (Or.inl hδ))]; exact hΔ δ (Multiset.mem_cons_of_mem hδ))
        (fun π hπ ↦ by rw [hparB π (Or.inr (Or.inr (Or.inl hπ)))]; exact hΛ π hπ)
        (fun σ hσ ↦ by rw [hparB σ (Or.inr (Or.inr (Or.inr hσ)))]; exact hΘ σ hσ)
  | @allSigma _ Γ Δ Λ Θ φ a hfr _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hall : evalAll (fun t ↦ evalAux v M (Fin.cases t Fin.elim0) φ) M.existsSet = .false :=
        hΘ _ (Multiset.mem_cons_self _ _)
      rw [evalAll_eq_false_iff] at hall
      rcases hall with ⟨b, hb, hφb⟩
      let B₀ : Bisequent := ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩
      obtain ⟨f, hfsurj, hffix, hfa⟩ := exists_surj_fixing B₀.params
        (Bisequent.fresh_iff_not_mem_params.mp hfr) b
      have hparB : ∀ ψ, ψ ∈ Γ ∨ ψ ∈ Δ ∨ ψ ∈ Λ ∨ ψ ∈ Θ →
          eval v (M.pullback f) ψ = eval v M ψ := by
        intro ψ hψ
        refine eval_pullback_eq_of_fix hfsurj (fun x hx ↦ hffix x ?_)
        rcases hψ with h | h | h | h
        · exact mem_params_of_mem_gamma (B := B₀) h hx
        · exact mem_params_of_mem_delta (B := B₀) h hx
        · exact mem_params_of_mem_pi (B := B₀) h hx
        · exact mem_params_of_mem_sigma (B := B₀) (Multiset.mem_cons_of_mem h) hx
      have hEa : eval v (M.pullback f) (.existsE (.param a)) = .true := by
        rw [eval_existsE_param_eq_true_iff]
        change f a ∈ M.existsSet; rwa [hfa]
      have hφa : eval v (M.pullback f) (φ.openParam a) = .false := by
        rw [eval_pullback v M hfsurj, Formula.mapParam_openParam, hfa]
        have hφfix : φ.mapParam f = φ := by
          conv_rhs => rw [← Formula.mapParam_id φ]
          refine Formula.mapParam_congr (fun x hx ↦ hffix x ?_)
          exact mem_params_of_mem_sigma (B := B₀) (Multiset.mem_cons_self _ _) (by simpa using hx)
        rw [hφfix, eval_openParam_eq]
        exact hφb
      exact falsify (ih (M.pullback f))
        (fun γ hγ ↦ by
          rcases Multiset.mem_cons.mp hγ with rfl | hγ
          · exact hEa
          · rw [hparB γ (Or.inl hγ)]; exact hΓ γ hγ)
        (fun δ hδ ↦ by rw [hparB δ (Or.inr (Or.inl hδ))]; exact hΔ δ hδ)
        (fun π hπ ↦ by rw [hparB π (Or.inr (Or.inr (Or.inl hπ)))]; exact hΛ π hπ)
        (fun σ hσ ↦ by
          rcases Multiset.mem_cons.mp hσ with rfl | hσ
          · exact hφa
          · rw [hparB σ (Or.inr (Or.inr (Or.inr hσ)))]; exact hΘ σ (Multiset.mem_cons_of_mem hσ))
  | @allGamma _ Γ Δ Λ Θ φ b hEb hAll _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hb : b ∈ M.existsSet := eval_existsE_param_eq_true_iff.mp (hΓ _ hEb)
      have hall := evalAll_eq_true_iff.mp (hΓ _ hAll) b hb
      have hφb : eval v M (φ.openParam b) = .true := by rw [eval_openParam_eq]; exact hall
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hφb) (fun hγ ↦ hΓ γ hγ))
        hΔ hΛ hΘ
  | @allPi _ Γ Δ Λ Θ φ b hEb hAll _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hb : b ∈ M.existsSet := eval_existsE_param_eq_true_iff.mp (hΓ _ hEb)
      have hall := hΛ _ hAll
      have hφb : eval v M (φ.openParam b) ≠ .false := by
        rw [eval_openParam_eq]
        intro hf
        exact hall (evalAll_eq_false_iff.mpr ⟨b, hb, hf⟩)
      exact falsify (ih M) hΓ hΔ
        (fun π hπ ↦ (Multiset.mem_cons.mp hπ).elim (fun heq ↦ heq ▸ hφb) (fun hπ ↦ hΛ π hπ)) hΘ
  | @existsGamma _ Γ Δ Λ Θ A t hR hA ht _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hEt : eval v M (.existsE t) = .true :=
        eval_regularAtom_arg_exists hR ht (by rw [hΓ A hA]; simp)
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hEt) (fun hγ ↦ hΓ γ hγ))
        hΔ hΛ hΘ
  | @existsSigma _ Γ Δ Λ Θ A t hR hA ht _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hEt : eval v M (.existsE t) = .true :=
        eval_regularAtom_arg_exists hR ht (by rw [hΘ A hA]; simp)
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hEt) (fun hγ ↦ hΓ γ hγ))
        hΔ hΛ hΘ
  | @existsPi _ Γ Δ Λ Θ A hR hE _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hnu := eval_predOrEq_ne_unknown (isRegularAtom_to_isPredOrEq hR)
        (fun t ht ↦ hΓ _ (hE t ht))
      have hnf := hΛ A (Multiset.mem_cons_self _ _)
      have htA : eval v M A = .true := by
        cases hv : eval v M A <;> simp [hv] at hnu hnf ⊢
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ htA) (fun hγ ↦ hΓ γ hγ))
        hΔ (fun π hπ ↦ hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
  | @existsDelta _ Γ Δ Λ Θ A hR hE _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hnu := eval_predOrEq_ne_unknown (isRegularAtom_to_isPredOrEq hR)
        (fun t ht ↦ hΓ _ (hE t ht))
      have hnt := hΔ A (Multiset.mem_cons_self _ _)
      have hfA : eval v M A = .false := by
        cases hv : eval v M A <;> simp [hv] at hnu hnt ⊢
      exact falsify (ih M) hΓ (fun δ hδ ↦ hΔ δ (Multiset.mem_cons_of_mem hδ)) hΛ
        (fun σ hσ ↦ (Multiset.mem_cons.mp hσ).elim (fun heq ↦ heq ▸ hfA) (fun hσ ↦ hΘ σ hσ))
  | @eTr1 _ Γ Δ Λ Θ t _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hnf := hΛ (.existsE t) (Multiset.mem_cons_self _ _)
      have ht : eval v M (.existsE t) = .true := by
        simp only [eval_eq, evalAux_existsE] at hnf ⊢
        split_ifs at hnf ⊢ <;> simp at hnf ⊢
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ ht) (fun hγ ↦ hΓ γ hγ))
        hΔ (fun π hπ ↦ hΛ π (Multiset.mem_cons_of_mem hπ)) hΘ
  | @eTr2 _ Γ Δ Λ Θ t _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hnt := hΔ (.existsE t) (Multiset.mem_cons_self _ _)
      have hf : eval v M (.existsE t) = .false := by
        simp only [eval_eq, evalAux_existsE] at hnt ⊢
        split_ifs at hnt ⊢ <;> simp at hnt ⊢
      exact falsify (ih M) hΓ (fun δ hδ ↦ hΔ δ (Multiset.mem_cons_of_mem hδ)) hΛ
        (fun σ hσ ↦ (Multiset.mem_cons.mp hσ).elim (fun heq ↦ heq ▸ hf) (fun hσ ↦ hΘ σ hσ))
  | @idRefl _ Γ Δ Λ Θ t hEt _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hs := eval_existsE_eq_true_iff.mp (hΓ _ hEt)
      rw [Option.isSome_iff_exists] at hs
      rcases hs with ⟨a, ha⟩
      have hmem := evalTerm_mem_existsSet ha
      have heq : eval v M (.eq t t) = .true := by
        simp [eval_eq, evalAux_eq, ha, M.eqRel_refl hmem]
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun h ↦ h ▸ heq) (fun hγ ↦ hΓ γ hγ))
        hΔ hΛ hΘ
  | @eIota _ Γ Δ Λ Θ φ a hEd hfr _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hsome := eval_existsE_eq_true_iff.mp (hΓ _ hEd)
      have hex : ∃ b, DenotesDD v M φ b := by
        simp only [evalTerm_iota] at hsome
        split_ifs at hsome with h
        · exact h
        · simp at hsome
      rcases hex with ⟨b, hb⟩
      let B₀ : Bisequent := ⟨Γ, Δ, Λ, Θ⟩
      obtain ⟨f, hfsurj, hffix, hfa⟩ := exists_surj_fixing B₀.params
        (Bisequent.fresh_iff_not_mem_params.mp hfr) b
      have hparB : ∀ ψ, ψ ∈ Γ ∨ ψ ∈ Δ ∨ ψ ∈ Λ ∨ ψ ∈ Θ →
          eval v (M.pullback f) ψ = eval v M ψ := by
        intro ψ hψ
        refine eval_pullback_eq_of_fix hfsurj (fun x hx ↦ hffix x ?_)
        rcases hψ with h | h | h | h
        · exact mem_params_of_mem_gamma (B := B₀) h hx
        · exact mem_params_of_mem_delta (B := B₀) h hx
        · exact mem_params_of_mem_pi (B := B₀) h hx
        · exact mem_params_of_mem_sigma (B := B₀) h hx
      have hφfix : φ.mapParam f = φ := by
        conv_rhs => rw [← baseFormula_mapParam_id φ]
        refine BaseFormula.mapParam_congr (fun x hx ↦ hffix x ?_)
        exact mem_params_of_mem_gamma (B := B₀) hEd (by simpa using hx)
      have hEq : eval v (M.pullback f) (.eq (.param a) (.iota φ)) = .true := by
        rw [eval_pullback v M hfsurj]
        simp only [Formula.mapParam_eq, Term.mapParam_param, Term.mapParam_iota, hfa, hφfix]
        have hex' : ∃ d, DenotesDD v M φ d := ⟨b, hb⟩
        have hrel : M.eqRel b hex'.choose := denotesDD_eqRel hb hex'.choose_spec
        simp [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota, hb.1, hex', hrel]
      exact falsify (ih (M.pullback f))
        (fun γ hγ ↦ by
          rcases Multiset.mem_cons.mp hγ with rfl | hγ
          · exact hEq
          · rw [hparB γ (Or.inl hγ)]; exact hΓ γ hγ)
        (fun δ hδ ↦ by rw [hparB δ (Or.inr (Or.inl hδ))]; exact hΔ δ hδ)
        (fun π hπ ↦ by rw [hparB π (Or.inr (Or.inr (Or.inl hπ)))]; exact hΛ π hπ)
        (fun σ hσ ↦ by rw [hparB σ (Or.inr (Or.inr (Or.inr hσ)))]; exact hΘ σ hσ)
  | @ddGamma1 _ Γ Δ Λ Θ φ c hEq _ _ ih =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have heqT := hΓ _ hEq
      have hden : DenotesDD v M φ c := by
        simp only [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota] at heqT
        split_ifs at heqT with hc hex
        · dsimp only at heqT
          split_ifs at heqT with hrel
          · exact denotesDD_congr hex.choose_spec (M.eqRel_symm hrel)
      have hφc : eval v M (φ.openParam c).toFormula = .true := by
        rw [eval_toFormula]; exact hden.2.1
      exact falsify (ih M)
        (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hφc) (fun hγ ↦ hΓ γ hγ))
        hΔ hΛ hΘ
  | @ddGamma2 _ Γ Δ Λ Θ φ b c hEq hEb _ _ _ ih₁ ih₂ =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have heqT := hΓ _ hEq
      have hb : b ∈ M.existsSet := eval_existsE_param_eq_true_iff.mp (hΓ _ hEb)
      have hden : DenotesDD v M φ c := by
        simp only [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota] at heqT
        split_ifs at heqT with hc hex
        · dsimp only at heqT
          split_ifs at heqT with hrel
          · exact denotesDD_congr hex.choose_spec (M.eqRel_symm hrel)
      by_cases hbc : M.eqRel b c
      · have hEqbc : eval v M (.eq (.param b) (.param c)) = .true := by
          simp [eval_eq, evalAux_eq, evalTerm_param, hb, hden.1, hbc]
        exact falsify (ih₂ M)
          (fun γ hγ ↦ (Multiset.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hEqbc) (fun hγ ↦ hΓ γ hγ))
          hΔ hΛ hΘ
      · have hφb : eval v M (φ.openParam b).toFormula = .false := by
          rw [eval_toFormula]
          exact hden.2.2 b hb (fun hcb ↦ hbc (M.eqRel_symm hcb))
        exact falsify (ih₁ M) hΓ hΔ hΛ
          (fun σ hσ ↦ (Multiset.mem_cons.mp hσ).elim (fun heq ↦ heq ▸ hφb) (fun hσ ↦ hΘ σ hσ))
  | @ddSigma _ Γ Δ Λ Θ φ a c hEc hfr _ _ _ ih₂ =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have heqF := hΘ _ (Multiset.mem_cons_self _ _)
      have hc : c ∈ M.existsSet := eval_existsE_param_eq_true_iff.mp (hΓ _ hEc)
      have hex : ∃ d, DenotesDD v M φ d ∧ ¬ M.eqRel d c := by
        simp only [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota, hc, ↓reduceIte] at heqF
        split_ifs at heqF with h
        · dsimp only at heqF
          split_ifs at heqF with hrel
          exact ⟨h.choose, h.choose_spec, fun hdc ↦ hrel (M.eqRel_symm hdc)⟩
      rcases hex with ⟨d, hd, hndc⟩
      let B₀ : Bisequent := ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩
      obtain ⟨f, hfsurj, hffix, hfa⟩ := exists_surj_fixing B₀.params
        (Bisequent.fresh_iff_not_mem_params.mp hfr) d
      have hparB : ∀ ψ, ψ ∈ Γ ∨ ψ ∈ Δ ∨ ψ ∈ Λ ∨ ψ ∈ Θ →
          eval v (M.pullback f) ψ = eval v M ψ := by
        intro ψ hψ
        refine eval_pullback_eq_of_fix hfsurj (fun x hx ↦ hffix x ?_)
        rcases hψ with h | h | h | h
        · exact mem_params_of_mem_gamma (B := B₀) h hx
        · exact mem_params_of_mem_delta (B := B₀) h hx
        · exact mem_params_of_mem_pi (B := B₀) h hx
        · exact mem_params_of_mem_sigma (B := B₀) (Multiset.mem_cons_of_mem h) hx
      have hfc : f c = c :=
        hffix c (mem_params_of_mem_sigma (B := B₀) (Multiset.mem_cons_self _ _) (by simp))
      have hφfix : φ.mapParam f = φ := by
        conv_rhs => rw [← baseFormula_mapParam_id φ]
        refine BaseFormula.mapParam_congr (fun x hx ↦ hffix x ?_)
        exact mem_params_of_mem_sigma (B := B₀) (Multiset.mem_cons_self _ _) (by simp [hx])
      have hEa : eval v (M.pullback f) (.existsE (.param a)) = .true := by
        rw [eval_existsE_param_eq_true_iff]
        change f a ∈ M.existsSet; rw [hfa]; exact hd.1
      have hφa : eval v (M.pullback f) (φ.openParam a).toFormula = .true := by
        rw [eval_pullback v M hfsurj, BaseFormula.mapParam_toFormula,
          BaseFormula.mapParam_openParam, hfa, hφfix, eval_toFormula]
        exact hd.2.1
      have hEqac : eval v (M.pullback f) (.eq (.param a) (.param c)) = .false := by
        rw [eval_pullback v M hfsurj]
        simp [hfa, hfc, eval_eq, evalAux_eq, evalTerm_param, hd.1, hc, hndc]
      exact falsify (ih₂ (M.pullback f))
        (fun γ hγ ↦ by
          rcases Multiset.mem_cons.mp hγ with rfl | hγ
          · exact hEa
          · rcases Multiset.mem_cons.mp hγ with rfl | hγ
            · exact hφa
            · rw [hparB γ (Or.inl hγ)]; exact hΓ γ hγ)
        (fun δ hδ ↦ by rw [hparB δ (Or.inr (Or.inl hδ))]; exact hΔ δ hδ)
        (fun π hπ ↦ by rw [hparB π (Or.inr (Or.inr (Or.inl hπ)))]; exact hΛ π hπ)
        (fun σ hσ ↦ by
          rcases Multiset.mem_cons.mp hσ with rfl | hσ
          · exact hEqac
          · rw [hparB σ (Or.inr (Or.inr (Or.inr hσ)))]; exact hΘ σ (Multiset.mem_cons_of_mem hσ))
  | @ddDelta _ Γ Δ Λ Θ φ a c hEc hfr _ _ ih₁ ih₂ =>
      intro M; by_contra hns
      rw [not_satisfies_iff] at hns; rcases hns with ⟨hΓ, hΔ, hΛ, hΘ⟩
      have hc : c ∈ M.existsSet := eval_existsE_param_eq_true_iff.mp (hΓ _ hEc)
      have hnotT := hΔ _ (Multiset.mem_cons_self _ _)
      have hnotDen : ¬ DenotesDD v M φ c := by
        intro hden
        have hex : ∃ d, DenotesDD v M φ d := ⟨c, hden⟩
        have hrel := denotesDD_eqRel hden hex.choose_spec
        exact hnotT (by simp [eval_eq, evalAux_eq, evalTerm_param, evalTerm_iota, hc, hex, hrel])
      by_cases hφc : evalBase v M (φ.openParam c) = .true
      · have hex : ∃ d ∈ M.existsSet, ¬ M.eqRel c d ∧ evalBase v M (φ.openParam d) ≠ .false := by
          by_contra hall; push Not at hall
          exact hnotDen ⟨hc, hφc, hall⟩
        rcases hex with ⟨d, hd, hncd, hφd⟩
        let B₀ : Bisequent := ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩
        obtain ⟨f, hfsurj, hffix, hfa⟩ := exists_surj_fixing B₀.params
          (Bisequent.fresh_iff_not_mem_params.mp hfr) d
        have hparB : ∀ ψ, ψ ∈ Γ ∨ ψ ∈ Δ ∨ ψ ∈ Λ ∨ ψ ∈ Θ →
            eval v (M.pullback f) ψ = eval v M ψ := by
          intro ψ hψ
          refine eval_pullback_eq_of_fix hfsurj (fun x hx ↦ hffix x ?_)
          rcases hψ with h | h | h | h
          · exact mem_params_of_mem_gamma (B := B₀) h hx
          · exact mem_params_of_mem_delta (B := B₀) (Multiset.mem_cons_of_mem h) hx
          · exact mem_params_of_mem_pi (B := B₀) h hx
          · exact mem_params_of_mem_sigma (B := B₀) h hx
        have hfc : f c = c :=
          hffix c (mem_params_of_mem_delta (B := B₀) (Multiset.mem_cons_self _ _) (by simp))
        have hφfix : φ.mapParam f = φ := by
          conv_rhs => rw [← baseFormula_mapParam_id φ]
          refine BaseFormula.mapParam_congr (fun x hx ↦ hffix x ?_)
          exact mem_params_of_mem_delta (B := B₀) (Multiset.mem_cons_self _ _) (by simp [hx])
        have hEa : eval v (M.pullback f) (.existsE (.param a)) = .true := by
          rw [eval_existsE_param_eq_true_iff]
          change f a ∈ M.existsSet; rwa [hfa]
        have hEqac : eval v (M.pullback f) (.eq (.param a) (.param c)) ≠ .true := by
          rw [eval_pullback v M hfsurj]
          have hndc : ¬ M.eqRel d c := fun h ↦ hncd (M.eqRel_symm h)
          simp [hfa, hfc, eval_eq, evalAux_eq, evalTerm_param, hd, hc, hndc]
        have hφa : eval v (M.pullback f) (φ.openParam a).toFormula ≠ .false := by
          rw [eval_pullback v M hfsurj, BaseFormula.mapParam_toFormula,
            BaseFormula.mapParam_openParam, hfa, hφfix, eval_toFormula]
          exact hφd
        exact falsify (ih₂ (M.pullback f))
          (fun γ hγ ↦ by
            rcases Multiset.mem_cons.mp hγ with rfl | hγ
            · exact hEa
            · rw [hparB γ (Or.inl hγ)]; exact hΓ γ hγ)
          (fun δ hδ ↦ by
            rcases Multiset.mem_cons.mp hδ with rfl | hδ
            · exact hEqac
            · rw [hparB δ (Or.inr (Or.inl hδ))]; exact hΔ δ (Multiset.mem_cons_of_mem hδ))
          (fun π hπ ↦ by
            rcases Multiset.mem_cons.mp hπ with rfl | hπ
            · exact hφa
            · rw [hparB π (Or.inr (Or.inr (Or.inl hπ)))]; exact hΛ π hπ)
          (fun σ hσ ↦ by rw [hparB σ (Or.inr (Or.inr (Or.inr hσ)))]; exact hΘ σ hσ)
      · have hφc' : eval v M (φ.openParam c).toFormula ≠ .true := by
          rwa [eval_toFormula]
        exact falsify (ih₁ M) hΓ
          (fun δ hδ ↦ by
            rcases Multiset.mem_cons.mp hδ with rfl | hδ
            · exact hφc'
            · exact hΔ δ (Multiset.mem_cons_of_mem hδ)) hΛ hΘ

/-- **Soundness of the 28-rule sound fragment**: every bisequent derivable in
`DerivableSound v` is valid in `v` (both `K₃` and `K₃^w`). -/
theorem soundness_soundFragment (v : KleeneVariant) {B : Bisequent}
    (h : DerivableSound v B) : Valid v B :=
  let ⟨_, d⟩ := h; soundness_soundFragmentH v d

end Papers.arxiv_2412_01712

end
