module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2409_06975.NormalForm

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Positive Closure Properties of `L(RDFAwtl)`

This module formalizes the complementation and left-quotient closure results of Section 3 from
František Mráz and Friedrich Otto, *Repetitive Finite Automata With Translucent Letters*
(`arXiv:2409.06975`):

* Proposition `PropClosCompl`: closure of `L(RDFAwtl)` under complementation (`Lᶜ`).
* Lemma `LemFirstLetter`: effective conversion of an `RDFAwtl` into an equivalent `RDFAwtl` that
  always reads the first letter of any nonempty input in its first step.
* Corollary `CorClosureLeftQuotient`: closure of `L(RDFAwtl)` under left quotient `w ⁻¹ L`.

## Main results

* `isRDFAwtlLang_compl` (Proposition `PropClosCompl`).
* `RNFAwtl.exists_readFirst` (Lemma `LemFirstLetter`).
* `isRDFAwtlLang_leftQuotient` (Corollary `CorClosureLeftQuotient`).
-/

public section

namespace Papers.arxiv_2409_06975

universe u v

/-! ### Proposition 18 (`PropClosCompl`): Closure of `L(RDFAwtl)` under complementation -/

namespace RNFAwtl

variable {α : Type u} {Q : Type v}

/-- Every terminating deterministic `RNFAwtl` reaches either `.accept` or `.reject` from every
configuration. -/
theorem steps_accept_or_reject_of_terminating {A : RNFAwtl α Q} (ht : A.IsTerminating)
    (c : Config α Q) : A.Steps c .accept ∨ A.Steps c .reject := by
  rw [isTerminating_iff] at ht
  induction c using ht.induction with
  | h c ih =>
    cases c with
    | accept => exact Or.inl .refl
    | reject => exact Or.inr .refl
    | running q w =>
      obtain ⟨c', hstep⟩ := A.exists_step_running q w
      rcases ih c' hstep with hacc | hrej
      · exact Or.inl (Relation.ReflTransGen.head hstep hacc)
      · exact Or.inr (Relation.ReflTransGen.head hstep hrej)

/-- In a deterministic `RNFAwtl`, no configuration can reach both `.accept` and `.reject`. -/
theorem not_steps_accept_and_reject {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c : Config α Q} (hacc : A.Steps c .accept) (hrej : A.Steps c .reject) : False := by
  induction hacc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases hrej using Relation.ReflTransGen.head_induction_on with
    | head hs _ => cases hs
  | head h1 _ ih =>
    cases hrej using Relation.ReflTransGen.head_induction_on with
    | refl => cases h1
    | head h2 hr2 =>
      rw [h1.deterministic hdet h2] at ih
      exact ih hr2

/-- Complement construction for a terminating deterministic `RNFAwtl` (Proposition `PropClosCompl`,
`main.tex:1001-1026`): adds an accepting sink `none : Option Q` with `τ(none) = ∅`. -/
noncomputable def complementRaw (A : RNFAwtl α Q) : RNFAwtl α (Option Q) where
  tau
    | none => ∅
    | some q => A.tau q
  start := Option.some '' A.start
  step s a := by
    classical
    exact match s with
      | none => {none}
      | some q =>
        if a ∈ A.tau q then ∅
        else if (A.step q a).Nonempty then Option.some '' A.step q a
        else {none}
  endStep s := by
    classical
    exact match s with
      | none => .accept
      | some q =>
        match A.endStep q with
        | .accept => .states ∅
        | .states S => if S.Nonempty then .states (Option.some '' S) else .states {none}
  step_eq_empty_of_mem_tau s a ha := by
    classical
    cases s with
    | none => exact ha.elim
    | some q => simp [ha]

/-- `complementRaw` preserves determinism. -/
theorem complementRaw_isDeterministic {A : RNFAwtl α Q} (hdet : A.IsDeterministic) :
    A.complementRaw.IsDeterministic := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.start_singleton
    exact ⟨some q₀, by simp [complementRaw, hq₀]⟩
  · intro s a x hx y hy
    cases s with
    | none => exact Set.subsingleton_singleton hx hy
    | some q =>
      simp only [complementRaw] at hx hy
      split_ifs at hx hy
      · exact hx.elim
      · obtain ⟨p₁, hp₁, rfl⟩ := hx
        obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.step_subsingleton q a hp₁ hp₂]
      · exact Set.subsingleton_singleton hx hy
  · intro s S hend x hx y hy
    cases s with
    | none => simp [complementRaw] at hend
    | some q =>
      simp only [complementRaw] at hend
      cases hend₀ : A.endStep q with
      | accept =>
        rw [hend₀] at hend; cases hend; exact hx.elim
      | states S₀ =>
        rw [hend₀] at hend
        dsimp only at hend
        split_ifs at hend
        · cases hend
          obtain ⟨p₁, hp₁, rfl⟩ := hx
          obtain ⟨p₂, hp₂, rfl⟩ := hy
          rw [hdet.endStep_subsingleton q S₀ hend₀ hp₁ hp₂]
        · cases hend
          exact Set.subsingleton_singleton hx hy

private theorem complementRaw_none_accepts (A : RNFAwtl α Q) (w : List α) :
    A.complementRaw.Steps (.running none w) .accept := by
  induction w with
  | nil => exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)
  | cons a ws ih =>
    have hstep : A.complementRaw.Step (.running none (a :: ws)) (.running none ws) :=
      .read (u := []) rfl (fun _ h => nomatch h) (by simp [complementRaw])
        (by simp [complementRaw])
    exact Relation.ReflTransGen.head hstep ih

private theorem complementRaw_steps_of_steps (A : RNFAwtl α Q) {q : Q} {w : List α} :
    (A.Steps (.running q w) .accept → A.complementRaw.Steps (.running (some q) w) .reject) ∧
    (A.Steps (.running q w) .reject → A.complementRaw.Steps (.running (some q) w) .accept) := by
  classical
  have hboth : ∀ c₁ c₂, A.Steps c₁ c₂ →
      ∀ q₁ u, c₁ = .running q₁ u →
        (c₂ = .accept → A.complementRaw.Steps (.running (some q₁) u) .reject) ∧
        (c₂ = .reject → A.complementRaw.Steps (.running (some q₁) u) .accept) := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro q₁ u heq
      exact ⟨fun h2 => (by rw [heq] at h2; cases h2), fun h2 => (by rw [heq] at h2; cases h2)⟩
    | head hstep hrest ih =>
      intro q₁ u heq; subst heq
      cases hstep with
      | @read _ q' _ x y a hw hx ha hq' =>
        have hstepB : A.complementRaw.Step (.running (some q₁) u)
            (.running (some q') (x ++ y)) :=
          .read hw hx ha (by
            have hne : (A.step q₁ a).Nonempty := ⟨q', hq'⟩
            simp only [complementRaw, ha, hne, ↓reduceIte]
            exact ⟨q', hq', rfl⟩)
        obtain ⟨ih1, ih2⟩ := ih q' (x ++ y) rfl
        exact ⟨fun h2 => Relation.ReflTransGen.head hstepB (ih1 h2),
          fun h2 => Relation.ReflTransGen.head hstepB (ih2 h2)⟩
      | @rejectLetter _ _ x y a hw hx ha hemp =>
        have hstepB : A.complementRaw.Step (.running (some q₁) u) (.running none (x ++ y)) :=
          .read hw hx ha (by
            have hnotne : ¬ (A.step q₁ a).Nonempty := by rw [hemp]; exact Set.not_nonempty_empty
            simp only [complementRaw, ha, hnotne, ↓reduceIte]
            rfl)
        exact ⟨fun h2 => absurd (h2 ▸ hrest) A.not_steps_reject_accept,
          fun _ => Relation.ReflTransGen.head hstepB (A.complementRaw_none_accepts _)⟩
      | accept hw hend =>
        have hstepB : A.complementRaw.Step (.running (some q₁) u) .reject :=
          .rejectEnd hw (by simp [complementRaw, hend])
        have hnotrej : ¬ A.Steps .accept .reject := by
          intro hr
          cases hr using Relation.ReflTransGen.head_induction_on with
          | head hs _ => cases hs
        exact ⟨fun _ => Relation.ReflTransGen.single hstepB,
          fun h2 => absurd (h2 ▸ hrest) hnotrej⟩
      | rejectEnd hw hend =>
        have hstepB : A.complementRaw.Step (.running (some q₁) u) (.running none u) :=
          .repeatEnd (S := {none}) hw
            (by
              have hnotne : ¬ (∅ : Set Q).Nonempty := Set.not_nonempty_empty
              simp only [complementRaw, hend, hnotne, ↓reduceIte])
            rfl
        exact ⟨fun h2 => absurd (h2 ▸ hrest) A.not_steps_reject_accept,
          fun _ => Relation.ReflTransGen.head hstepB (A.complementRaw_none_accepts _)⟩
      | @repeatEnd _ q' _ S hw hend hq' =>
        have hstepB : A.complementRaw.Step (.running (some q₁) u) (.running (some q') u) :=
          .repeatEnd (S := Option.some '' S) hw
            (by
              have hne : S.Nonempty := ⟨q', hq'⟩
              simp only [complementRaw, hend, hne, ↓reduceIte])
            ⟨q', hq', rfl⟩
        obtain ⟨ih1, ih2⟩ := ih q' u rfl
        exact ⟨fun h2 => Relation.ReflTransGen.head hstepB (ih1 h2),
          fun h2 => Relation.ReflTransGen.head hstepB (ih2 h2)⟩
  exact ⟨fun h => (hboth _ _ h q w rfl).1 rfl, fun h => (hboth _ _ h q w rfl).2 rfl⟩

/-- For a terminating deterministic `RNFAwtl`, `A.complementRaw` accepts `A.languageᶜ`. -/
theorem complementRaw_language {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    (ht : A.IsTerminating) : A.complementRaw.language = A.languageᶜ := by
  obtain ⟨q₀, hstart⟩ := hdet.start_singleton
  have hdetB := A.complementRaw_isDeterministic hdet
  ext w
  change w ∈ A.complementRaw.language ↔ ¬ (w ∈ A.language)
  rw [mem_language_iff, mem_language_iff]
  change (∃ s ∈ Option.some '' A.start, A.complementRaw.Steps (.running s w) .accept) ↔
    ¬ ∃ q ∈ A.start, A.Steps (.running q w) .accept
  rw [hstart]
  simp only [Set.image_singleton, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro haccB haccA
    have hrejB := (A.complementRaw_steps_of_steps (q := q₀) (w := w)).1 haccA
    exact A.complementRaw.not_steps_accept_and_reject hdetB haccB hrejB
  · intro hnotA
    rcases A.steps_accept_or_reject_of_terminating ht (.running q₀ w) with haccA | hrejA
    · exact absurd haccA hnotA
    · exact (A.complementRaw_steps_of_steps (q := q₀) (w := w)).2 hrejA

end RNFAwtl

/-- Proposition `PropClosCompl` (`main.tex:996-998`): `L(RDFAwtl)` is closed under
complementation. -/
theorem isRDFAwtlLang_compl {α : Type u} {L : Language α} (h : IsRDFAwtlLang L) :
    IsRDFAwtlLang Lᶜ := by
  classical
  rw [isRDFAwtlLang_iff] at h
  obtain ⟨Q, _, A, hdet, rfl⟩ := h
  have hdet1 := A.toNoInf_isDeterministic hdet
  have ht1 := A.toNoInf_isTerminating
  have hlang : A.toNoInf.complementRaw.language = A.languageᶜ := by
    rw [RNFAwtl.complementRaw_language hdet1 ht1, A.toNoInf_language]
  rw [← hlang]
  exact isRDFAwtlLang_of_finite A.toNoInf.complementRaw
    (RNFAwtl.complementRaw_isDeterministic hdet1)

/-! ### Lemma 19 (`LemFirstLetter`) and Corollary 20 (`CorClosureLeftQuotient`) -/

namespace RNFAwtl

variable {α : Type u} {Q : Type v}

/-- Stage 1 for Lemma `LemFirstLetter`: given an `RNFAwtl` `C` in normal form (terminating and
accepting only on empty tape), add a rejecting drain state `none` so every rejecting computation
also deletes the entire tape, and every transition from any state `s` with `a ∈ τ(s)` stays
inside running states (never halts on a nonempty word). -/
private noncomputable def toTotalOnNonempty (C : RNFAwtl α Q) : RNFAwtl α (Option Q) where
  tau
    | none => ∅
    | some q => C.tau q
  start := Option.some '' C.start
  step s a := by
    classical
    exact match s with
      | none => {none}
      | some q =>
        if a ∈ C.tau q then ∅
        else if (C.step q a).Nonempty then Option.some '' C.step q a
        else {none}
  endStep s := by
    classical
    exact match s with
      | none => .states ∅
      | some q =>
        match C.endStep q with
        | .accept => .accept
        | .states S => if S.Nonempty then .states (Option.some '' S) else .states {none}
  step_eq_empty_of_mem_tau s a ha := by
    classical
    cases s with
    | none => exact ha.elim
    | some q => simp [ha]

private theorem toTotalOnNonempty_isDeterministic {C : RNFAwtl α Q} (hdet : C.IsDeterministic) :
    C.toTotalOnNonempty.IsDeterministic := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.start_singleton
    exact ⟨some q₀, by simp [toTotalOnNonempty, hq₀]⟩
  · intro s a x hx y hy
    cases s with
    | none => exact Set.subsingleton_singleton hx hy
    | some q =>
      simp only [toTotalOnNonempty] at hx hy
      split_ifs at hx hy
      · exact hx.elim
      · obtain ⟨p₁, hp₁, rfl⟩ := hx
        obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.step_subsingleton q a hp₁ hp₂]
      · exact Set.subsingleton_singleton hx hy
  · intro s S hend x hx y hy
    cases s with
    | none => simp only [toTotalOnNonempty] at hend; cases hend; exact hx.elim
    | some q =>
      simp only [toTotalOnNonempty] at hend
      cases hend₀ : C.endStep q with
      | accept => rw [hend₀] at hend; cases hend
      | states S₀ =>
        rw [hend₀] at hend
        dsimp only at hend
        split_ifs at hend
        · cases hend
          obtain ⟨p₁, hp₁, rfl⟩ := hx
          obtain ⟨p₂, hp₂, rfl⟩ := hy
          rw [hdet.endStep_subsingleton q S₀ hend₀ hp₁ hp₂]
        · cases hend
          exact Set.subsingleton_singleton hx hy

private theorem toTotalOnNonempty_isTerminating {C : RNFAwtl α Q} (ht : C.IsTerminating) :
    C.toTotalOnNonempty.IsTerminating := by
  classical
  rw [isTerminating_iff] at ht ⊢
  have hacc_none : ∀ w : List α,
      Acc (fun c₂ c₁ => C.toTotalOnNonempty.Step c₁ c₂) (.running none w) := by
    intro w
    induction w with
    | nil =>
      refine ⟨_, fun c₂ hs => ?_⟩
      cases hs with
      | read hw _ _ _ => simp at hw
      | rejectLetter hw _ _ _ => simp at hw
      | accept _ hend => simp [toTotalOnNonempty] at hend
      | rejectEnd _ _ => exact ⟨_, fun _ h => by cases h⟩
      | repeatEnd _ hend hq' => simp only [toTotalOnNonempty] at hend; cases hend; exact hq'.elim
    | cons a ws ih =>
      refine ⟨_, fun c₂ hs => ?_⟩
      cases hs with
      | @read _ s' _ u v b hw hu _ hs' =>
        have hu0 : u = [] := by
          cases u with | nil => rfl | cons d _ => exact (hu d List.mem_cons_self).elim
        subst hu0
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hs'eq : s' = none := hs'
        subst hs'eq
        exact ih
      | rejectLetter _ _ _ hemp => simp [toTotalOnNonempty] at hemp
      | accept hw _ => exact (hw a List.mem_cons_self).elim
      | rejectEnd hw _ => exact (hw a List.mem_cons_self).elim
      | repeatEnd hw _ _ => exact (hw a List.mem_cons_self).elim
  have hacc_some : ∀ c : Config α Q,
      Acc (fun c₂ c₁ => C.Step c₁ c₂) c →
      ∀ q w, c = .running q w →
        Acc (fun c₂ c₁ => C.toTotalOnNonempty.Step c₁ c₂) (.running (some q) w) := by
    intro c hacc
    induction hacc with
    | intro x _ ih =>
      intro q w hx; subst hx
      refine ⟨_, fun c₂ hs => ?_⟩
      cases hs with
      | @read _ s' _ u v a hw hu ha hs' =>
        have ha' : a ∉ C.tau q := ha
        simp only [toTotalOnNonempty, ha', ↓reduceIte] at hs'
        split_ifs at hs' with hne
        · obtain ⟨q', hq', rfl⟩ := hs'
          exact ih (.running q' (u ++ v)) (.read hw hu ha hq') q' (u ++ v) rfl
        · have hs'eq : s' = none := hs'
          subst hs'eq
          exact hacc_none (u ++ v)
      | rejectLetter _ _ _ _ => exact ⟨_, fun _ h => by cases h⟩
      | accept _ _ => exact ⟨_, fun _ h => by cases h⟩
      | rejectEnd _ _ => exact ⟨_, fun _ h => by cases h⟩
      | @repeatEnd _ s' _ S hw hend hs' =>
        simp only [toTotalOnNonempty] at hend
        cases hend₀ : C.endStep q with
        | accept => rw [hend₀] at hend; cases hend
        | states S₀ =>
          rw [hend₀] at hend
          dsimp only at hend
          split_ifs at hend with hne
          · cases hend
            obtain ⟨q', hq', rfl⟩ := hs'
            exact ih (.running q' w) (.repeatEnd hw hend₀ hq') q' w rfl
          · cases hend
            have hs'eq : s' = none := hs'
            subst hs'eq
            exact hacc_none w
  refine ⟨fun c => ?_⟩
  cases c with
  | accept => exact ⟨_, fun _ h => by cases h⟩
  | reject => exact ⟨_, fun _ h => by cases h⟩
  | running s w =>
    cases s with
    | none => exact hacc_none w
    | some q => exact hacc_some (.running q w) (ht.apply _) q w rfl

private theorem toTotalOnNonempty_none_not_accept (C : RNFAwtl α Q) (w : List α) :
    ¬ C.toTotalOnNonempty.Steps (.running none w) .accept := by
  intro h
  have hinv : ∀ c₁ c₂, C.toTotalOnNonempty.Steps c₁ c₂ →
      ∀ u, c₁ = .running none u → c₂ ≠ .accept := by
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => intro u h1 h2; rw [h1] at h2; cases h2
    | head h1 hr ih =>
      intro u heq; subst heq
      cases h1 with
      | read _ _ _ hs' =>
        have hnone : _ = none := hs'
        exact ih _ (by rw [hnone])
      | rejectLetter _ _ _ _ =>
        intro h2; exact C.toTotalOnNonempty.not_steps_reject_accept (h2 ▸ hr)
      | accept _ hend => simp [toTotalOnNonempty] at hend
      | rejectEnd _ _ =>
        intro h2; exact C.toTotalOnNonempty.not_steps_reject_accept (h2 ▸ hr)
      | repeatEnd _ hend hs' => simp only [toTotalOnNonempty] at hend; cases hend; exact hs'.elim
  exact hinv _ _ h w rfl rfl

private theorem toTotalOnNonempty_language (C : RNFAwtl α Q) :
    C.toTotalOnNonempty.language = C.language := by
  classical
  have hsome : ∀ q w,
      C.toTotalOnNonempty.Steps (.running (some q) w) .accept ↔ C.Steps (.running q w) .accept := by
    intro q w
    constructor
    · intro h
      have hb : ∀ c₁ c₂, C.toTotalOnNonempty.Steps c₁ c₂ →
          ∀ q₁ u, c₁ = .running (some q₁) u → c₂ = .accept → C.Steps (.running q₁ u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ u heq h2; subst heq
          cases h1 with
          | @read _ s' _ x y a hw hx ha hs' =>
            have ha' : a ∉ C.tau q₁ := ha
            simp only [toTotalOnNonempty, ha', ↓reduceIte] at hs'
            split_ifs at hs' with hne
            · obtain ⟨q', hq', rfl⟩ := hs'
              exact Relation.ReflTransGen.head (.read hw hx ha hq') (ih q' (x ++ y) rfl h2)
            · have hs'eq : s' = none := hs'
              subst hs'eq
              exact absurd (h2 ▸ hr) (C.toTotalOnNonempty_none_not_accept _)
          | rejectLetter _ _ _ _ =>
            exact absurd (h2 ▸ hr) C.toTotalOnNonempty.not_steps_reject_accept
          | accept hw hend =>
            simp only [toTotalOnNonempty] at hend
            cases hend₀ : C.endStep q₁ with
            | accept => exact Relation.ReflTransGen.single (.accept hw hend₀)
            | states S₀ =>
              rw [hend₀] at hend; dsimp only at hend; split_ifs at hend
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) C.toTotalOnNonempty.not_steps_reject_accept
          | @repeatEnd _ s' _ S hw hend hs' =>
            simp only [toTotalOnNonempty] at hend
            cases hend₀ : C.endStep q₁ with
            | accept => rw [hend₀] at hend; cases hend
            | states S₀ =>
              rw [hend₀] at hend
              dsimp only at hend
              split_ifs at hend with hne
              · cases hend
                obtain ⟨q', hq', rfl⟩ := hs'
                exact Relation.ReflTransGen.head (.repeatEnd hw hend₀ hq') (ih q' u rfl h2)
              · cases hend
                have hs'eq : s' = none := hs'
                subst hs'eq
                exact absurd (h2 ▸ hr) (C.toTotalOnNonempty_none_not_accept _)
      exact hb _ _ h q w rfl rfl
    · intro h
      have hf : ∀ c₁ c₂, C.Steps c₁ c₂ →
          ∀ q₁ u, c₁ = .running q₁ u → c₂ = .accept →
            C.toTotalOnNonempty.Steps (.running (some q₁) u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ u heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y a hw hx ha hq' =>
            have hstep' : C.toTotalOnNonempty.Step (.running (some q₁) u)
                (.running (some q') (x ++ y)) :=
              .read hw hx ha (by
                have hne : (C.step q₁ a).Nonempty := ⟨q', hq'⟩
                simp only [toTotalOnNonempty, ha, hne, ↓reduceIte]
                exact ⟨q', hq', rfl⟩)
            exact Relation.ReflTransGen.head hstep' (ih q' (x ++ y) rfl h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) C.not_steps_reject_accept
          | accept hw hend =>
            exact Relation.ReflTransGen.single (.accept hw (by simp [toTotalOnNonempty, hend]))
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) C.not_steps_reject_accept
          | @repeatEnd _ q' _ S hw hend hq' =>
            have hstep' : C.toTotalOnNonempty.Step (.running (some q₁) u) (.running (some q') u) :=
              .repeatEnd (S := Option.some '' S) hw
                (by
                  have hne : S.Nonempty := ⟨q', hq'⟩
                  simp only [toTotalOnNonempty, hend, hne, ↓reduceIte])
                ⟨q', hq', rfl⟩
            exact Relation.ReflTransGen.head hstep' (ih q' u rfl h2)
      exact hf _ _ h q w rfl rfl
  ext w
  simp only [mem_language_iff, toTotalOnNonempty, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, hs⟩; exact ⟨q₀, hq₀, (hsome q₀ w).mp hs⟩
  · rintro ⟨q₀, hq₀, hs⟩; exact ⟨some q₀, ⟨q₀, hq₀, rfl⟩, (hsome q₀ w).mpr hs⟩

private theorem toTotalOnNonempty_step_nonempty (C : RNFAwtl α Q) (s : Option Q) (a : α)
    (ha : a ∉ C.toTotalOnNonempty.tau s) : (C.toTotalOnNonempty.step s a).Nonempty := by
  classical
  cases s with
  | none => exact ⟨none, rfl⟩
  | some q =>
    have ha' : a ∉ C.tau q := ha
    simp only [toTotalOnNonempty, ha', ↓reduceIte]
    split_ifs with hne
    · obtain ⟨q', hq'⟩ := hne; exact ⟨some q', q', hq', rfl⟩
    · exact ⟨none, rfl⟩

private theorem toTotalOnNonempty_endStep_of_mem_tau {C : RNFAwtl α Q}
    (hacc : C.AcceptsOnlyOnEmpty) {s : Option Q} {a : α}
    (ha : a ∈ C.toTotalOnNonempty.tau s) :
    ∃ S, C.toTotalOnNonempty.endStep s = .states S ∧ S.Nonempty := by
  classical
  rw [acceptsOnlyOnEmpty_iff] at hacc
  cases s with
  | none => exact ha.elim
  | some q =>
    cases hend : C.endStep q with
    | accept =>
      have hbad : C.Step (.running q [a]) .accept :=
        .accept (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ha) hend
      cases hacc q [a] hbad
    | states S₀ =>
      simp only [toTotalOnNonempty, hend]
      split_ifs with hne
      · obtain ⟨q', hq'⟩ := hne
        exact ⟨Option.some '' S₀, rfl, some q', q', hq', rfl⟩
      · exact ⟨{none}, rfl, none, rfl⟩

/-- State type for Lemma `LemFirstLetter`: fresh start state `init`, original states `orig`, and
buffered-first-letter states `hold s a`. -/
inductive ReadFirstState (α : Type u) (Q : Type v) : Type (max u v) where
  /-- Fresh initial state (`τ = ∅`), never re-entered. -/
  | init
  /-- Original state `s` of the normalized automaton. -/
  | orig (s : Q)
  /-- State `s` holding an unread first letter `a ∈ τ(s)`. -/
  | hold (s : Q) (a : α)
deriving DecidableEq

instance [Finite α] [Finite Q] : Finite (ReadFirstState α Q) := by
  have e : ReadFirstState α Q ≃ Unit ⊕ Q ⊕ (Q × α) :=
    { toFun
        | .init => .inl ()
        | .orig s => .inr (.inl s)
        | .hold s a => .inr (.inr (s, a))
      invFun
        | .inl () => .init
        | .inr (.inl s) => .orig s
        | .inr (.inr (s, a)) => .hold s a
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with ⟨⟩ | s | ⟨s, a⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- Stage 2 for Lemma `LemFirstLetter` (`main.tex:1062-1087`): given a deterministic `D` (from
`toTotalOnNonempty`) with start state `s₀`, construct an equivalent `RDFAwtl` that always reads the
first letter of any nonempty input in its first step. -/
private noncomputable def buildReadFirst (D : RNFAwtl α Q) (s₀ : Q) :
    RNFAwtl α (ReadFirstState α Q) where
  tau
    | .init => ∅
    | .orig s => D.tau s
    | .hold s _ => D.tau s
  start := {.init}
  step st b := by
    classical
    exact match st with
      | .init => if b ∈ D.tau s₀ then {.hold s₀ b} else ReadFirstState.orig '' D.step s₀ b
      | .orig s => ReadFirstState.orig '' D.step s b
      | .hold s a =>
        if b ∈ D.tau s then ∅
        else
          {st' | ∃ s' ∈ D.step s b,
            (a ∈ D.tau s' ∧ st' = .hold s' a) ∨
            (a ∉ D.tau s' ∧ ∃ s'' ∈ D.step s' a, st' = .orig s'')}
  endStep st := by
    classical
    exact match st with
      | .init => EndAction.map .orig (D.endStep s₀)
      | .orig s => EndAction.map .orig (D.endStep s)
      | .hold s a =>
        match D.endStep s with
        | .accept => .states ∅
        | .states S =>
          .states {st' | ∃ s' ∈ S,
            (a ∈ D.tau s' ∧ st' = .hold s' a) ∨
            (a ∉ D.tau s' ∧ ∃ s'' ∈ D.step s' a, st' = .orig s'')}
  step_eq_empty_of_mem_tau st b hb := by
    classical
    cases st with
    | init => exact hb.elim
    | orig s => simp [D.step_eq_empty_of_mem_tau s b hb]
    | hold s a => simp [hb]

private theorem buildReadFirst_isDeterministic {D : RNFAwtl α Q} (hdet : D.IsDeterministic)
    (s₀ : Q) : (buildReadFirst D s₀).IsDeterministic := by
  classical
  refine ⟨⟨.init, rfl⟩, fun st b x hx y hy => ?_, fun st S hend x hx y hy => ?_⟩
  · cases st with
    | init =>
      simp only [buildReadFirst] at hx hy
      split_ifs at hx hy
      · exact Set.subsingleton_singleton hx hy
      · obtain ⟨p₁, hp₁, rfl⟩ := hx
        obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.step_subsingleton s₀ b hp₁ hp₂]
    | orig s =>
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [hdet.step_subsingleton s b hp₁ hp₂]
    | hold s a =>
      simp only [buildReadFirst] at hx hy
      split_ifs at hx hy
      · exact hx.elim
      · obtain ⟨s₁', hs₁', h1⟩ := hx
        obtain ⟨s₂', hs₂', h2⟩ := hy
        have hse : s₁' = s₂' := hdet.step_subsingleton s b hs₁' hs₂'
        subst hse
        rcases h1 with ⟨ha1, rfl⟩ | ⟨hna1, s₁'', hs₁'', rfl⟩ <;>
          rcases h2 with ⟨ha2, rfl⟩ | ⟨hna2, s₂'', hs₂'', rfl⟩
        · rfl
        · exact absurd ha1 hna2
        · exact absurd ha2 hna1
        · rw [hdet.step_subsingleton s₁' a hs₁'' hs₂'']
  · cases st with
    | init =>
      simp only [buildReadFirst] at hend
      cases hend₀ : D.endStep s₀ with
      | accept => rw [hend₀] at hend; cases hend
      | states S₀ =>
        rw [hend₀, EndAction.map_states] at hend; cases hend
        obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.endStep_subsingleton s₀ S₀ hend₀ hp₁ hp₂]
    | orig s =>
      simp only [buildReadFirst] at hend
      cases hend₀ : D.endStep s with
      | accept => rw [hend₀] at hend; cases hend
      | states S₀ =>
        rw [hend₀, EndAction.map_states] at hend; cases hend
        obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.endStep_subsingleton s S₀ hend₀ hp₁ hp₂]
    | hold s a =>
      simp only [buildReadFirst] at hend
      cases hend₀ : D.endStep s with
      | accept => rw [hend₀] at hend; cases hend; exact hx.elim
      | states S₀ =>
        rw [hend₀] at hend; cases hend
        obtain ⟨s₁', hs₁', h1⟩ := hx; obtain ⟨s₂', hs₂', h2⟩ := hy
        have hse : s₁' = s₂' := hdet.endStep_subsingleton s S₀ hend₀ hs₁' hs₂'
        subst hse
        rcases h1 with ⟨ha1, rfl⟩ | ⟨hna1, s₁'', hs₁'', rfl⟩ <;>
          rcases h2 with ⟨ha2, rfl⟩ | ⟨hna2, s₂'', hs₂'', rfl⟩
        · rfl
        · exact absurd ha1 hna2
        · exact absurd ha2 hna1
        · rw [hdet.step_subsingleton s₁' a hs₁'' hs₂'']

private theorem buildReadFirst_orig_iff (D : RNFAwtl α Q) (s₀ s : Q) (w : List α) :
    (buildReadFirst D s₀).Steps (.running (.orig s) w) .accept ↔
      D.Steps (.running s w) .accept := by
  constructor
  · intro h
    have hb : ∀ c₁ c₂, (buildReadFirst D s₀).Steps c₁ c₂ →
        ∀ q u, c₁ = .running (.orig q) u → c₂ = .accept → D.Steps (.running q u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q u heq h2; subst heq
        cases h1 with
        | read hw hu ha hs' =>
          obtain ⟨q', hq', rfl⟩ := hs'
          exact Relation.ReflTransGen.head (.read hw hu ha hq') (ih q' _ rfl h2)
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hr) (buildReadFirst D s₀).not_steps_reject_accept
        | accept hw hend =>
          simp only [buildReadFirst] at hend
          cases hend₀ : D.endStep q with
          | accept => exact Relation.ReflTransGen.single (.accept hw hend₀)
          | states _ => rw [hend₀, EndAction.map_states] at hend; cases hend
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) (buildReadFirst D s₀).not_steps_reject_accept
        | repeatEnd hw hend hs' =>
          simp only [buildReadFirst] at hend
          cases hend₀ : D.endStep q with
          | accept => rw [hend₀] at hend; cases hend
          | states S₀ =>
            rw [hend₀, EndAction.map_states] at hend; cases hend
            obtain ⟨q', hq', rfl⟩ := hs'
            exact Relation.ReflTransGen.head (.repeatEnd hw hend₀ hq') (ih q' u rfl h2)
    exact hb _ _ h s w rfl rfl
  · intro h
    have hf : ∀ c₁ c₂, D.Steps c₁ c₂ →
        ∀ q u, c₁ = .running q u → c₂ = .accept →
          (buildReadFirst D s₀).Steps (.running (.orig q) u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q u heq h2; subst heq
        cases h1 with
        | read hw hu ha hq' =>
          exact Relation.ReflTransGen.head (.read hw hu ha ⟨_, hq', rfl⟩) (ih _ _ rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) D.not_steps_reject_accept
        | accept hw hend =>
          exact Relation.ReflTransGen.single (.accept hw (by simp [buildReadFirst, hend]))
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) D.not_steps_reject_accept
        | repeatEnd hw hend hq' =>
          exact Relation.ReflTransGen.head
            (.repeatEnd (S := ReadFirstState.orig '' _) hw (by simp [buildReadFirst, hend])
              ⟨_, hq', rfl⟩)
            (ih _ _ rfl h2)
    exact hf _ _ h s w rfl rfl

private theorem buildReadFirst_hold_iff {D : RNFAwtl α Q} (hdet : D.IsDeterministic)
    (ht : D.IsTerminating) (hstep_ne : ∀ s b, b ∉ D.tau s → (D.step s b).Nonempty)
    (hend_ne : ∀ s a, a ∈ D.tau s → ∃ S, D.endStep s = .states S ∧ S.Nonempty)
    (s₀ : Q) :
    ∀ s a w, a ∈ D.tau s →
      ((buildReadFirst D s₀).Steps (.running (.hold s a) w) .accept ↔
        D.Steps (.running s (a :: w)) .accept) := by
  classical
  rw [isTerminating_iff] at ht
  have hdetB := buildReadFirst_isDeterministic hdet s₀
  have hwf : ∀ c : Config α Q,
      ∀ s a w, c = .running s (a :: w) → a ∈ D.tau s →
        ((buildReadFirst D s₀).Steps (.running (.hold s a) w) .accept ↔
          D.Steps (.running s (a :: w)) .accept) := by
    intro c
    induction c using ht.induction with
    | h c ih =>
      intro s a w hc ha; subst hc
      rcases exists_split_or_all_mem (D.tau s) w with hw_tau | ⟨u, b, v, hw, hu, hb⟩
      · -- All letters of `w` (and `a`) are in `D.tau s`, so `endStep s` fires!
        obtain ⟨S, hend, s', hs'⟩ := hend_ne s a ha
        have haw_tau : ∀ x ∈ a :: w, x ∈ D.tau s := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxw
          · exact ha
          · exact hw_tau x hxw
        have hstepD : D.Step (.running s (a :: w)) (.running s' (a :: w)) :=
          .repeatEnd haw_tau hend hs'
        rw [D.steps_accept_iff_of_step hdet hstepD]
        let S_hold : Set (ReadFirstState α Q) :=
          {st' | ∃ s' ∈ S,
            (a ∈ D.tau s' ∧ st' = .hold s' a) ∨
            (a ∉ D.tau s' ∧ ∃ s'' ∈ D.step s' a, st' = .orig s'')}
        by_cases ha' : a ∈ D.tau s'
        · have hstepB : (buildReadFirst D s₀).Step (.running (.hold s a) w)
              (.running (.hold s' a) w) :=
            .repeatEnd (S := S_hold) hw_tau (by simp [buildReadFirst, hend, S_hold])
              ⟨s', hs', Or.inl ⟨ha', rfl⟩⟩
          rw [(buildReadFirst D s₀).steps_accept_iff_of_step hdetB hstepB]
          exact ih (.running s' (a :: w)) hstepD s' a w rfl ha'
        · obtain ⟨s'', hs''⟩ := hstep_ne s' a ha'
          have hstepD2 : D.Step (.running s' (a :: w)) (.running s'' w) :=
            .read (u := []) rfl (fun _ h => nomatch h) ha' hs''
          have hstepB : (buildReadFirst D s₀).Step (.running (.hold s a) w)
              (.running (.orig s'') w) :=
            .repeatEnd (S := S_hold) hw_tau (by simp [buildReadFirst, hend, S_hold])
              ⟨s', hs', Or.inr ⟨ha', s'', hs'', rfl⟩⟩
          rw [D.steps_accept_iff_of_step hdet hstepD2,
            (buildReadFirst D s₀).steps_accept_iff_of_step hdetB hstepB,
            buildReadFirst_orig_iff]
      · -- `w = u ++ b :: v` with `u ∈ (D.tau s)*` and `b ∉ D.tau s`
        obtain ⟨s', hs'⟩ := hstep_ne s b hb
        have hstepD : D.Step (.running s (a :: w)) (.running s' (a :: (u ++ v))) := by
          have haw : a :: w = (a :: u) ++ b :: v := by rw [hw]; rfl
          have hau : ∀ x ∈ a :: u, x ∈ D.tau s := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxu
            · exact ha
            · exact hu x hxu
          simpa using RNFAwtl.Step.read haw hau hb hs'
        rw [D.steps_accept_iff_of_step hdet hstepD]
        by_cases ha' : a ∈ D.tau s'
        · have hstepB : (buildReadFirst D s₀).Step (.running (.hold s a) w)
              (.running (.hold s' a) (u ++ v)) :=
            .read hw hu hb (by simp only [buildReadFirst, hb, ↓reduceIte]; exact ⟨s', hs',
              Or.inl ⟨ha', rfl⟩⟩)
          rw [(buildReadFirst D s₀).steps_accept_iff_of_step hdetB hstepB]
          exact ih (.running s' (a :: (u ++ v))) hstepD s' a (u ++ v) rfl ha'
        · obtain ⟨s'', hs''⟩ := hstep_ne s' a ha'
          have hstepD2 : D.Step (.running s' (a :: (u ++ v))) (.running s'' (u ++ v)) :=
            .read (u := []) rfl (fun _ h => nomatch h) ha' hs''
          have hstepB : (buildReadFirst D s₀).Step (.running (.hold s a) w)
              (.running (.orig s'') (u ++ v)) :=
            .read hw hu hb
              (by simp only [buildReadFirst, hb, ↓reduceIte]; exact ⟨s', hs', Or.inr ⟨ha', s'',
                hs'', rfl⟩⟩)
          rw [D.steps_accept_iff_of_step hdet hstepD2,
            (buildReadFirst D s₀).steps_accept_iff_of_step hdetB hstepB,
            buildReadFirst_orig_iff]
  intro s a w ha
  exact hwf (.running s (a :: w)) s a w rfl ha

private theorem buildReadFirst_language {D : RNFAwtl α Q} (hdet : D.IsDeterministic)
    (ht : D.IsTerminating) (hstep_ne : ∀ s b, b ∉ D.tau s → (D.step s b).Nonempty)
    (hend_ne : ∀ s a, a ∈ D.tau s → ∃ S, D.endStep s = .states S ∧ S.Nonempty)
    {s₀ : Q} (hs₀ : D.start = {s₀}) :
    (buildReadFirst D s₀).language = D.language := by
  classical
  have hdetB := buildReadFirst_isDeterministic hdet s₀
  ext w
  simp only [mem_language_iff, buildReadFirst, hs₀, Set.mem_singleton_iff, exists_eq_left]
  change (buildReadFirst D s₀).Steps (.running .init w) .accept ↔ D.Steps (.running s₀ w) .accept
  cases w with
  | nil =>
    cases hend : D.endStep s₀ with
    | accept =>
      exact ⟨fun _ => Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) hend),
        fun _ => Relation.ReflTransGen.single
          (.accept (fun _ h => nomatch h) (by simp [buildReadFirst, hend]))⟩
    | states S =>
      rcases Set.eq_empty_or_nonempty S with rfl | ⟨s', hs'⟩
      · have h1 : (buildReadFirst D s₀).Step (.running .init []) .reject :=
          .rejectEnd (fun _ h => nomatch h) (by simp [buildReadFirst, hend])
        have h2 : D.Step (.running s₀ []) .reject := .rejectEnd (fun _ h => nomatch h) hend
        rw [(buildReadFirst D s₀).steps_accept_iff_of_step hdetB h1,
          D.steps_accept_iff_of_step hdet h2]
        simp [(buildReadFirst D s₀).not_steps_reject_accept, D.not_steps_reject_accept]
      · have h1 : (buildReadFirst D s₀).Step (.running .init []) (.running (.orig s') []) :=
          .repeatEnd (S := ReadFirstState.orig '' S) (fun _ h => nomatch h)
            (by simp [buildReadFirst, hend]) ⟨s', hs', rfl⟩
        have h2 : D.Step (.running s₀ []) (.running s' []) :=
          .repeatEnd (fun _ h => nomatch h) hend hs'
        rw [(buildReadFirst D s₀).steps_accept_iff_of_step hdetB h1,
          D.steps_accept_iff_of_step hdet h2, buildReadFirst_orig_iff]
  | cons a ws =>
    by_cases ha : a ∈ D.tau s₀
    · have h1 : (buildReadFirst D s₀).Step (.running .init (a :: ws)) (.running (.hold s₀ a) ws) :=
        .read (u := []) rfl (fun _ h => nomatch h) (by simp [buildReadFirst])
          (by simp [buildReadFirst, ha])
      rw [(buildReadFirst D s₀).steps_accept_iff_of_step hdetB h1]
      exact buildReadFirst_hold_iff hdet ht hstep_ne hend_ne s₀ s₀ a ws ha
    · obtain ⟨s', hs'⟩ := hstep_ne s₀ a ha
      have h1 : (buildReadFirst D s₀).Step (.running .init (a :: ws)) (.running (.orig s') ws) :=
        .read (u := []) rfl (fun _ h => nomatch h) (by simp [buildReadFirst])
          (by simp only [buildReadFirst, ha, ↓reduceIte]; exact ⟨s', hs', rfl⟩)
      have h2 : D.Step (.running s₀ (a :: ws)) (.running s' ws) :=
        .read (u := []) rfl (fun _ h => nomatch h) ha hs'
      rw [(buildReadFirst D s₀).steps_accept_iff_of_step hdetB h1,
        D.steps_accept_iff_of_step hdet h2, buildReadFirst_orig_iff]

/-- Lemma `LemFirstLetter` (`main.tex:1048-1051`): every finite `RDFAwtl` `A` over a finite
alphabet `α` can be converted into an equivalent `RDFAwtl` `B` whose start state `q₀` has
`τ_B(q₀) = ∅` and a defined transition `δ_B(q₀, a) = {q_a}` on every letter `a : α`, so `B`
always reads and deletes the very first letter of every nonempty input in its first step. -/
theorem exists_readFirst [Finite α] [Finite Q] (A : RNFAwtl α Q) (hdet : A.IsDeterministic) :
    ∃ (Q' : Type (max u v)) (_ : Finite Q') (B : RNFAwtl α Q') (q₀ : Q'),
      B.IsDeterministic ∧ B.start = {q₀} ∧ B.tau q₀ = ∅ ∧
      (∀ a : α, (B.step q₀ a).Nonempty) ∧ B.language = A.language := by
  classical
  obtain ⟨Q₁, _, C, hlangC, htC, haccC, hdetC_of⟩ := A.exists_normalForm
  have hdetC : C.IsDeterministic := hdetC_of hdet
  let D := C.toTotalOnNonempty
  have hdetD : D.IsDeterministic := toTotalOnNonempty_isDeterministic hdetC
  have htD : D.IsTerminating := toTotalOnNonempty_isTerminating htC
  obtain ⟨s₀, hs₀⟩ := hdetD.start_singleton
  let B := buildReadFirst D s₀
  refine ⟨ReadFirstState α (Option Q₁), inferInstance, B, .init,
    buildReadFirst_isDeterministic hdetD s₀, rfl, rfl, fun a => ?_, ?_⟩
  · simp only [B, buildReadFirst]
    split_ifs with ha
    · exact ⟨.hold s₀ a, rfl⟩
    · obtain ⟨s', hs'⟩ := toTotalOnNonempty_step_nonempty C s₀ a ha
      exact ⟨.orig s', s', hs', rfl⟩
  · rw [buildReadFirst_language hdetD htD (toTotalOnNonempty_step_nonempty C)
      (fun s a ha => toTotalOnNonempty_endStep_of_mem_tau haccC ha) hs₀,
      toTotalOnNonempty_language, hlangC]

end RNFAwtl

/-- Closure of `L(RDFAwtl)` under single-letter left quotient `[a] ⁻¹ L`. -/
theorem isRDFAwtlLang_leftQuotient_singleton {α : Type u} [Finite α] {L : Language α}
    (h : IsRDFAwtlLang L) (a : α) : IsRDFAwtlLang (L.leftQuotient [a]) := by
  rw [isRDFAwtlLang_iff] at h
  obtain ⟨Q, _, A, hdet, rfl⟩ := h
  obtain ⟨Q', hFin', B, q₀, hdetB, hs0, htau0, hstep_ne, hlangB⟩ := A.exists_readFirst hdet
  obtain ⟨q_a, hqa⟩ := hstep_ne a
  let Ba : RNFAwtl α Q' :=
    { tau := B.tau
      start := {q_a}
      step := B.step
      endStep := B.endStep
      step_eq_empty_of_mem_tau := B.step_eq_empty_of_mem_tau }
  have hdetBa : Ba.IsDeterministic :=
    ⟨⟨q_a, rfl⟩, hdetB.step_subsingleton, hdetB.endStep_subsingleton⟩
  have hsteps_eq : ∀ c₁ c₂, Ba.Steps c₁ c₂ ↔ B.Steps c₁ c₂ := by
    intro c₁ c₂
    have h1 : ∀ x y, Ba.Step x y ↔ B.Step x y := by
      intro x y
      constructor <;> (intro hs; cases hs with
        | read hw hu ha hq' => exact .read hw hu ha hq'
        | rejectLetter hw hu ha hemp => exact .rejectLetter hw hu ha hemp
        | accept hw hend => exact .accept hw hend
        | rejectEnd hw hend => exact .rejectEnd hw hend
        | repeatEnd hw hend hq' => exact .repeatEnd hw hend hq')
    constructor
    · intro hs
      induction hs with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ((h1 _ _).mp h)
    · intro hs
      induction hs with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ((h1 _ _).mpr h)
  have hlang : Ba.language = A.language.leftQuotient [a] := by
    rw [← hlangB]
    ext w
    rw [Language.mem_leftQuotient, RNFAwtl.mem_language_iff, RNFAwtl.mem_language_iff, hs0]
    change (∃ q ∈ ({q_a} : Set Q'), Ba.Steps (.running q w) .accept) ↔
      ∃ q ∈ ({q₀} : Set Q'), B.Steps (.running q (a :: w)) .accept
    simp only [Set.mem_singleton_iff, exists_eq_left, hsteps_eq]
    have hstep : B.Step (.running q₀ (a :: w)) (.running q_a w) :=
      .read (u := []) rfl (fun _ h => nomatch h) (by rw [htau0]; exact id) hqa
    rw [B.steps_accept_iff_of_step hdetB hstep]
  rw [← hlang]
  exact isRDFAwtlLang_of_finite Ba hdetBa

/-- Corollary `CorClosureLeftQuotient` (`main.tex:1115-1118`): `L(RDFAwtl)` is closed under
left quotient `w ⁻¹ L` with respect to any single word `w`. -/
theorem isRDFAwtlLang_leftQuotient {α : Type u} [Finite α] {L : Language α}
    (h : IsRDFAwtlLang L) (w : List α) : IsRDFAwtlLang (L.leftQuotient w) := by
  induction w generalizing L with
  | nil =>
    have hnil : L.leftQuotient [] = L := by
      ext u; simp
    rwa [hnil]
  | cons a ws ih =>
    have hcons : L.leftQuotient (a :: ws) = (L.leftQuotient [a]).leftQuotient ws := by
      ext u; simp [Language.mem_leftQuotient]
    rw [hcons]
    exact ih (isRDFAwtlLang_leftQuotient_singleton h a)

end Papers.arxiv_2409_06975

end
