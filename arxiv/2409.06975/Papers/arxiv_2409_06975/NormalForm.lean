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

public import Papers.arxiv_2409_06975.BasicConstructions

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Set
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Normal Forms for `RNFAwtl`, Equivalence with `NFAwtl`, and `NROWJFA` Simulation

This module formalizes Lemma `LemNFnrNFAwtl`, Theorem `ThmRNFAwtl`
(`L(RNFAwtl) = L(NFAwtl)`), and the simulation of `(N)ROWJFA` by `nr-(D/N)FAwtl`
(inclusion halves of Theorem `ThmnrNFA` (c)–(d)) from František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

## Main definitions

* `Papers.arxiv_2409_06975.RNFAwtl.IsTerminating`,
  `Papers.arxiv_2409_06975.RNFAwtl.AcceptsOnlyOnEmpty`
* `Papers.arxiv_2409_06975.RNFAwtl.toNoInf`,
  `Papers.arxiv_2409_06975.RNFAwtl.toCompleteDelete`,
  `Papers.arxiv_2409_06975.RNFAwtl.toNormalForm` (Lemma `LemNFnrNFAwtl`)
* `Papers.arxiv_2409_06975.RNFAwtl.toNFAwtl` (Theorem `ThmRNFAwtl`)
* `Papers.arxiv_2409_06975.NROWJFA.toNRNFAwtl`

## Main results

* `RNFAwtl.exists_normalForm` (Lemma `LemNFnrNFAwtl`).
* `isRNFAwtlLang_iff_isNFAwtlLang` (Theorem `ThmRNFAwtl`).
* `isROWJFALang_subset_isNRDFAwtlLang`, `isNROWJFALang_subset_isNRNFAwtlLang`.
-/

public section

namespace Papers.arxiv_2409_06975

universe u v

/-! ### Lemma 13 (`LemNFnrNFAwtl`): Normal form without infinite computations and with complete
input deletion -/

namespace RNFAwtl

variable {α : Type u} {Q : Type v}

/-- An `RNFAwtl` never enters an infinite computation (well-foundedness of the reverse step
relation). -/
def IsTerminating (A : RNFAwtl α Q) : Prop :=
  WellFounded (fun c₂ c₁ => A.Step c₁ c₂)

/-- Characterization of `RNFAwtl.IsTerminating`. -/
theorem isTerminating_iff (A : RNFAwtl α Q) :
    A.IsTerminating ↔ WellFounded (fun c₂ c₁ => A.Step c₁ c₂) := Iff.rfl

/-- A terminating `RNFAwtl` admits no infinite computation sequence. -/
theorem IsTerminating.not_exists_infinite {A : RNFAwtl α Q} (ht : A.IsTerminating) :
    ¬ ∃ f : ℕ → Config α Q, ∀ n, A.Step (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hacc : ∀ c, Acc (fun c₂ c₁ => A.Step c₁ c₂) c →
      ∀ (g : ℕ → Config α Q), g 0 = c → (∀ n, A.Step (g n) (g (n + 1))) → False := by
    intro c ha
    induction ha with
    | intro x _ ih =>
      intro g hg0 hg
      exact ih (g 1) (hg0 ▸ hg 0) (fun n => g (n + 1)) rfl (fun n => hg (n + 1))
  exact hacc (f 0) (ht.apply (f 0)) f rfl hf

/-- An `RNFAwtl` accepts only after reading and deleting its entire input word. -/
def AcceptsOnlyOnEmpty (A : RNFAwtl α Q) : Prop :=
  ∀ q w, A.Step (.running q w) .accept → w = []

/-- Characterization of `RNFAwtl.AcceptsOnlyOnEmpty`. -/
theorem acceptsOnlyOnEmpty_iff (A : RNFAwtl α Q) :
    A.AcceptsOnlyOnEmpty ↔ ∀ q w, A.Step (.running q w) .accept → w = [] := Iff.rfl

/-- Stage 1 of Lemma `LemNFnrNFAwtl` (`main.tex:780-793`): record states visited at `◁` since
the last letter deletion to eliminate infinite computations. -/
def toNoInf [DecidableEq Q] (A : RNFAwtl α Q) : RNFAwtl α (Q × Finset Q) where
  tau p := A.tau p.1
  start := {p | p.1 ∈ A.start ∧ p.2 = ∅}
  step p a := {p' | p'.1 ∈ A.step p.1 a ∧ p'.2 = ∅}
  endStep p :=
    match A.endStep p.1 with
    | .accept => .accept
    | .states S => .states {p' | p'.1 ∈ S ∧ p.1 ∉ p.2 ∧ p'.2 = insert p.1 p.2}
  step_eq_empty_of_mem_tau p a ha := by
    ext p'
    simp [A.step_eq_empty_of_mem_tau p.1 a ha]

/-- Measure proving termination (and bounding step count) for `A.toNoInf`. -/
def toNoInfMeasure [Fintype Q] : Config α (Q × Finset Q) → ℕ
  | .running p w => (w.length + 1) * (Fintype.card Q + 1) + (Fintype.card Q - p.2.card) + 1
  | .accept => 0
  | .reject => 0

/-- Explicit formula for `toNoInfMeasure` on a running configuration. -/
theorem toNoInfMeasure_running [Fintype Q] (p : Q × Finset Q) (w : List α) :
    toNoInfMeasure (.running p w) =
      (w.length + 1) * (Fintype.card Q + 1) + (Fintype.card Q - p.2.card) + 1 := by
  rfl

/-- Every single step of `A.toNoInf` strictly decreases `toNoInfMeasure`. -/
theorem toNoInf_step_measure_lt [Fintype Q] [DecidableEq Q] (A : RNFAwtl α Q)
    {c₁ c₂ : Config α (Q × Finset Q)} (h : A.toNoInf.Step c₁ c₂) :
    toNoInfMeasure c₂ < toNoInfMeasure c₁ := by
  cases h with
  | @read p p' _ u v ch hw _ _ hp' =>
    have hcard : p.2.card ≤ Fintype.card Q := Finset.card_le_univ _
    simp only [toNoInfMeasure, hw, List.length_append, List.length_cons]
    have hp2 : p'.2 = ∅ := hp'.2
    rw [hp2, Finset.card_empty]
    have hmul : (u.length + (v.length + 1) + 1) * (Fintype.card Q + 1) =
        (u.length + v.length + 1) * (Fintype.card Q + 1) + (Fintype.card Q + 1) := by
      have h1 : u.length + (v.length + 1) + 1 = (u.length + v.length + 1) + 1 := by omega
      rw [h1, Nat.add_mul, Nat.one_mul]
    omega
  | rejectLetter _ _ _ _ => simp [toNoInfMeasure]
  | accept _ _ => simp [toNoInfMeasure]
  | rejectEnd _ _ => simp [toNoInfMeasure]
  | @repeatEnd p p' w S _ hend hp' =>
    simp only [toNoInf] at hend
    cases hend₀ : A.endStep p.1 with
    | accept => rw [hend₀] at hend; cases hend
    | states S₀ =>
      rw [hend₀] at hend
      cases hend
      obtain ⟨_, hnotmem, hS'⟩ := hp'
      have hlt : p.2.card < Fintype.card Q := by
        have hss : p.2 ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq =>
          hnotmem (heq ▸ Finset.mem_univ p.1)
        exact Finset.card_lt_card hss
      simp only [toNoInfMeasure, hS', Finset.card_insert_of_notMem hnotmem]
      omega

/-- `A.toNoInf` never gets into an infinite computation. -/
theorem toNoInf_isTerminating [Finite Q] [DecidableEq Q] (A : RNFAwtl α Q) :
    A.toNoInf.IsTerminating := by
  have : Fintype Q := Fintype.ofFinite Q
  exact Subrelation.wf (fun h => A.toNoInf_step_measure_lt h) (measure toNoInfMeasure).wf

/-- `A.toNoInf` preserves determinism. -/
theorem toNoInf_isDeterministic [DecidableEq Q] {A : RNFAwtl α Q} (hdet : A.IsDeterministic) :
    A.toNoInf.IsDeterministic := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.start_singleton
    refine ⟨(q₀, ∅), ?_⟩
    ext ⟨q, S⟩
    simp [toNoInf, hq₀]
  · intro p a x hx y hy
    ext
    · exact hdet.step_subsingleton p.1 a hx.1 hy.1
    · rw [hx.2, hy.2]
  · intro p S hend x hx y hy
    simp only [toNoInf] at hend
    cases hend₀ : A.endStep p.1 with
    | accept => rw [hend₀] at hend; cases hend
    | states S₀ =>
      rw [hend₀] at hend
      cases hend
      ext
      · exact hdet.endStep_subsingleton p.1 S₀ hend₀ hx.1 hy.1
      · rw [hx.2.2, hy.2.2]

private def projNoInf : Config α (Q × Finset Q) → Config α Q
  | .running p w => .running p.1 w
  | .accept => .accept
  | .reject => .reject

private theorem toNoInf_step_proj [DecidableEq Q] (A : RNFAwtl α Q)
    {c₁ c₂ : Config α (Q × Finset Q)} (h : A.toNoInf.Step c₁ c₂) :
    c₂ = .reject ∨ A.Step (projNoInf c₁) (projNoInf c₂) := by
  cases h with
  | read hw hu ha hq' => exact Or.inr (.read hw hu ha hq'.1)
  | rejectLetter _ _ _ _ => exact Or.inl rfl
  | accept hw hend =>
    simp only [toNoInf] at hend
    cases hend₀ : A.endStep _ with
    | accept => exact Or.inr (.accept hw hend₀)
    | states _ => rw [hend₀] at hend; cases hend
  | rejectEnd _ _ => exact Or.inl rfl
  | repeatEnd hw hend hp' =>
    simp only [toNoInf] at hend
    cases hend₀ : A.endStep _ with
    | accept => rw [hend₀] at hend; cases hend
    | states S₀ =>
      rw [hend₀] at hend; cases hend
      exact Or.inr (.repeatEnd hw hend₀ hp'.1)

private inductive StepsN (A : RNFAwtl α Q) : ℕ → Config α Q → Config α Q → Prop where
  | refl (c : Config α Q) : StepsN A 0 c c
  | head {n : ℕ} {c₁ c₂ c₃ : Config α Q} :
      A.Step c₁ c₂ → StepsN A n c₂ c₃ → StepsN A (n + 1) c₁ c₃

private theorem steps_iff_exists_stepsN (A : RNFAwtl α Q) (c₁ c₂ : Config α Q) :
    A.Steps c₁ c₂ ↔ ∃ n, StepsN A n c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .head hs hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl => exact .refl
    | head hs _ ih => exact Relation.ReflTransGen.head hs ih

private theorem lift_minimal_toNoInf [DecidableEq Q] (A : RNFAwtl α Q) :
    ∀ n q w (S : Finset Q),
      StepsN A n (.running q w) .accept →
      (∀ m < n, ∀ r ∈ S, ¬ StepsN A m (.running r w) .accept) →
      (∀ r ∈ S, ¬ StepsN A n (.running r w) .accept) →
      A.toNoInf.Steps (.running (q, S) w) .accept := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q w S hrun hlt hle
    cases hrun with
    | head hstep hrest =>
      rename_i m c₂
      cases hstep with
      | @read _ q' _ u v a hw hu ha hq' =>
        have hex : ∃ k, StepsN A k (.running q' (u ++ v)) .accept := ⟨m, hrest⟩
        classical
        let k := Nat.find hex
        have hk : StepsN A k (.running q' (u ++ v)) .accept := Nat.find_spec hex
        have hkle : k ≤ m := Nat.find_min' hex hrest
        have hstep' : A.toNoInf.Step (.running (q, S) w) (.running (q', ∅) (u ++ v)) :=
          .read hw hu ha ⟨hq', rfl⟩
        exact Relation.ReflTransGen.head hstep'
          (ih k (by omega) q' (u ++ v) ∅ hk (fun _ _ _ hr => nomatch hr) (fun _ hr => nomatch hr))
      | rejectLetter _ _ _ _ =>
        exact absurd ((A.steps_iff_exists_stepsN _ _).mpr ⟨m, hrest⟩) A.not_steps_reject_accept
      | accept hw hend =>
        exact Relation.ReflTransGen.single (.accept hw (by simp [toNoInf, hend]))
      | rejectEnd _ _ =>
        exact absurd ((A.steps_iff_exists_stepsN _ _).mpr ⟨m, hrest⟩) A.not_steps_reject_accept
      | @repeatEnd _ q' _ S₀ hw hend hq' =>
        have hq_not_mem : q ∉ S := fun hqS => hle q hqS (.head (.repeatEnd hw hend hq') hrest)
        have hstep' : A.toNoInf.Step (.running (q, S) w) (.running (q', insert q S) w) :=
          .repeatEnd (S := {p' | p'.1 ∈ S₀ ∧ q ∉ S ∧ p'.2 = insert q S}) hw
            (by simp [toNoInf, hend]) ⟨hq', hq_not_mem, rfl⟩
        by_cases hshorter : ∃ k ≤ m, StepsN A k (.running q w) .accept
        · obtain ⟨k, hkm, hkq⟩ := hshorter
          exact ih k (by omega) q w S hkq
            (fun j hj r hr => hlt j (by omega) r hr)
            (fun r hr => hlt k (by omega) r hr)
        · push Not at hshorter
          refine Relation.ReflTransGen.head hstep' (ih m (by omega) q' w (insert q S) hrest ?_ ?_)
          · intro j hj r hr
            rcases Finset.mem_insert.mp hr with rfl | hrS
            · exact hshorter j (by omega)
            · exact hlt j (by omega) r hrS
          · intro r hr
            rcases Finset.mem_insert.mp hr with rfl | hrS
            · exact hshorter m le_rfl
            · exact hlt m (by omega) r hrS

/-- Stage 1 preserves the accepted language: `L(A.toNoInf) = L(A)`. -/
theorem toNoInf_language [DecidableEq Q] (A : RNFAwtl α Q) : A.toNoInf.language = A.language := by
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨⟨q₀, S₀⟩, ⟨hq₀, _⟩, hsteps⟩
    refine ⟨q₀, hq₀, ?_⟩
    have hproj : ∀ c₁ c₂, A.toNoInf.Steps c₁ c₂ → c₂ = .accept →
        A.Steps (projNoInf c₁) .accept := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro h2; subst h2; exact .refl
      | head hs hr ih =>
        intro h2
        rcases A.toNoInf_step_proj hs with rfl | hsA
        · exact absurd (h2 ▸ hr) A.toNoInf.not_steps_reject_accept
        · exact Relation.ReflTransGen.head hsA (ih h2)
    exact hproj _ _ hsteps rfl
  · rintro ⟨q₀, hq₀, hsteps⟩
    obtain ⟨n, hn⟩ := (A.steps_iff_exists_stepsN _ _).mp hsteps
    exact ⟨(q₀, ∅), ⟨hq₀, rfl⟩,
      A.lift_minimal_toNoInf n q₀ w ∅ hn (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)⟩

/-- Stage 2 of Lemma `LemNFnrNFAwtl` (`main.tex:795-814`): add a draining state `none` (`q_e`)
with `τ(q_e) = ∅`, `δ(q_e, a) = {q_e}`, `δ(q_e, ◁) = Accept`, and redirect all accepting
sentinel transitions to `{q_e}`. -/
def toCompleteDelete (A : RNFAwtl α Q) : RNFAwtl α (Option Q) where
  tau
    | some q => A.tau q
    | none => ∅
  start := Option.some '' A.start
  step
    | some q, a => Option.some '' A.step q a
    | none, _ => {none}
  endStep
    | some q =>
      match A.endStep q with
      | .accept => .states {none}
      | .states S => .states (Option.some '' S)
    | none => .accept
  step_eq_empty_of_mem_tau s a ha := by
    cases s with
    | some q => simp [A.step_eq_empty_of_mem_tau q a ha]
    | none => exact ha.elim

/-- `A.toCompleteDelete` accepts only when the remaining tape is empty. -/
theorem toCompleteDelete_acceptsOnlyOnEmpty (A : RNFAwtl α Q) :
    A.toCompleteDelete.AcceptsOnlyOnEmpty := by
  intro s w hstep
  cases hstep with
  | accept hw hend =>
    cases s with
    | some q =>
      simp only [toCompleteDelete] at hend
      cases hq : A.endStep q <;> rw [hq] at hend <;> cases hend
    | none =>
      cases w with
      | nil => rfl
      | cons a _ => exact (hw a List.mem_cons_self).elim

/-- `toCompleteDelete` preserves determinism. -/
theorem toCompleteDelete_isDeterministic {A : RNFAwtl α Q} (hdet : A.IsDeterministic) :
    A.toCompleteDelete.IsDeterministic := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.start_singleton
    exact ⟨some q₀, by simp [toCompleteDelete, hq₀]⟩
  · intro s a x hx y hy
    cases s with
    | some q =>
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [hdet.step_subsingleton q a hp₁ hp₂]
    | none => exact Set.subsingleton_singleton hx hy
  · intro s S hend x hx y hy
    cases s with
    | some q =>
      simp only [toCompleteDelete] at hend
      cases hend₀ : A.endStep q with
      | accept =>
        rw [hend₀] at hend; cases hend
        exact Set.subsingleton_singleton hx hy
      | states S₀ =>
        rw [hend₀] at hend; cases hend
        obtain ⟨p₁, hp₁, rfl⟩ := hx
        obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.endStep_subsingleton q S₀ hend₀ hp₁ hp₂]
    | none => simp [toCompleteDelete] at hend

private theorem toCompleteDelete_none_steps (A : RNFAwtl α Q) (w : List α) :
    A.toCompleteDelete.Steps (.running none w) .accept := by
  induction w with
  | nil => exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)
  | cons a ws ih =>
    exact Relation.ReflTransGen.head
      (.read (u := []) rfl (fun _ h => nomatch h) (by simp [toCompleteDelete]) rfl) ih

/-- `A.toCompleteDelete` accepts the exact same language as `A`. -/
theorem toCompleteDelete_language (A : RNFAwtl α Q) :
    A.toCompleteDelete.language = A.language := by
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨s₀, ⟨q₀, hq₀, rfl⟩, hsteps⟩
    refine ⟨q₀, hq₀, ?_⟩
    have hback : ∀ c₁ c₂, A.toCompleteDelete.Steps c₁ c₂ →
        ∀ q u, c₁ = .running (some q) u → c₂ = .accept → A.Steps (.running q u) .accept := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head hs hr ih =>
        intro q u h1 h2
        subst h1
        cases hs with
        | read hw hu ha hs' =>
          obtain ⟨q', hq', rfl⟩ := hs'
          exact Relation.ReflTransGen.head (.read hw hu ha hq') (ih q' _ rfl h2)
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hr) A.toCompleteDelete.not_steps_reject_accept
        | accept _ hend =>
          simp only [toCompleteDelete] at hend
          cases hq : A.endStep q <;> rw [hq] at hend <;> cases hend
        | rejectEnd _ _ =>
          exact absurd (h2 ▸ hr) A.toCompleteDelete.not_steps_reject_accept
        | repeatEnd hw hend hs' =>
          simp only [toCompleteDelete] at hend
          cases hend₀ : A.endStep q with
          | accept =>
            exact Relation.ReflTransGen.single (.accept hw hend₀)
          | states S₀ =>
            rw [hend₀] at hend; cases hend
            obtain ⟨q', hq', rfl⟩ := hs'
            exact Relation.ReflTransGen.head (.repeatEnd hw hend₀ hq') (ih q' _ rfl h2)
    exact hback _ _ hsteps q₀ w rfl rfl
  · rintro ⟨q₀, hq₀, hsteps⟩
    refine ⟨some q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    have hfwd : ∀ c₁ c₂, A.Steps c₁ c₂ →
        ∀ q u, c₁ = .running q u → c₂ = .accept →
        A.toCompleteDelete.Steps (.running (some q) u) .accept := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head hs hr ih =>
        intro q u h1 h2
        subst h1
        cases hs with
        | read hw hu ha hq' =>
          exact Relation.ReflTransGen.head (.read hw hu ha ⟨_, hq', rfl⟩) (ih _ _ rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
        | accept hw hend =>
          exact Relation.ReflTransGen.head
            (.repeatEnd (S := {none}) hw (by simp [toCompleteDelete, hend]) rfl)
            (A.toCompleteDelete_none_steps u)
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
        | repeatEnd hw hend hq' =>
          exact Relation.ReflTransGen.head
            (.repeatEnd (S := Option.some '' _) hw (by simp [toCompleteDelete, hend])
              ⟨_, hq', rfl⟩)
            (ih _ _ rfl h2)
    exact hfwd _ _ hsteps q₀ w rfl rfl

/-- `toCompleteDelete` preserves termination. -/
theorem toCompleteDelete_isTerminating {A : RNFAwtl α Q} (ht : A.IsTerminating) :
    A.toCompleteDelete.IsTerminating := by
  have hacc_none : ∀ w, Acc (fun c₂ c₁ => A.toCompleteDelete.Step c₁ c₂) (.running none w) := by
    intro w
    induction w with
    | nil =>
      refine ⟨_, fun c₂ hs => ?_⟩
      cases hs with
      | @read _ _ _ u _ _ hw _ _ _ => simp at hw
      | @rejectLetter _ _ u _ _ hw _ _ _ => simp at hw
      | accept _ _ => exact ⟨_, fun _ h => absurd h (A.toCompleteDelete.not_step_accept _)⟩
      | rejectEnd _ hend => simp [toCompleteDelete] at hend
      | repeatEnd _ hend _ => simp [toCompleteDelete] at hend
    | cons a ws ih =>
      refine ⟨_, fun c₂ hs => ?_⟩
      cases hs with
      | @read _ s' _ u v ch hw hu ha hs' =>
        have hu0 : u = [] := by
          cases u with
          | nil => rfl
          | cons b _ => exact (hu b List.mem_cons_self).elim
        subst hu0
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hs'eq : s' = none := hs'
        subst hs'eq
        simpa using ih
      | rejectLetter _ _ _ hstep => simp [toCompleteDelete] at hstep
      | accept hw _ => exact (hw a List.mem_cons_self).elim
      | rejectEnd hw _ => exact (hw a List.mem_cons_self).elim
      | repeatEnd hw _ _ => exact (hw a List.mem_cons_self).elim
  have hacc_some : ∀ c, Acc (fun c₂ c₁ => A.Step c₁ c₂) c →
      ∀ q w, c = .running q w →
      Acc (fun c₂ c₁ => A.toCompleteDelete.Step c₁ c₂) (.running (some q) w) := by
    intro c ha
    induction ha with
    | intro x _ ih =>
      intro q w hx
      subst hx
      refine ⟨_, fun c₂ hs => ?_⟩
      cases hs with
      | read hw hu ha hs' =>
        obtain ⟨q', hq', rfl⟩ := hs'
        exact ih (.running q' _) (.read hw hu ha hq') q' _ rfl
      | rejectLetter _ _ _ _ =>
        exact ⟨_, fun _ h => absurd h (A.toCompleteDelete.not_step_reject _)⟩
      | accept _ hend =>
        simp only [toCompleteDelete] at hend
        cases hq : A.endStep q <;> rw [hq] at hend <;> cases hend
      | rejectEnd _ _ =>
        exact ⟨_, fun _ h => absurd h (A.toCompleteDelete.not_step_reject _)⟩
      | repeatEnd hw hend hs' =>
        simp only [toCompleteDelete] at hend
        cases hend₀ : A.endStep q with
        | accept =>
          rw [hend₀] at hend; cases hend
          have hs'eq : _ = none := hs'
          subst hs'eq
          exact hacc_none w
        | states S₀ =>
          rw [hend₀] at hend; cases hend
          obtain ⟨q', hq', rfl⟩ := hs'
          exact ih (.running q' w) (.repeatEnd hw hend₀ hq') q' w rfl
  refine ⟨fun c => ?_⟩
  cases c with
  | running s w =>
    cases s with
    | some q => exact hacc_some (.running q w) (ht.apply _) q w rfl
    | none => exact hacc_none w
  | accept => exact ⟨_, fun _ h => absurd h (A.toCompleteDelete.not_step_accept _)⟩
  | reject => exact ⟨_, fun _ h => absurd h (A.toCompleteDelete.not_step_reject _)⟩

/-- Combined normal form for Lemma `LemNFnrNFAwtl`: eliminates infinite computations and
enforces complete input deletion before acceptance. -/
def toNormalForm [DecidableEq Q] (A : RNFAwtl α Q) : RNFAwtl α (Option (Q × Finset Q)) :=
  A.toNoInf.toCompleteDelete

/-- Lemma `LemNFnrNFAwtl` (`main.tex:816-821`): every finite `RNFAwtl` `A` can be converted into
an equivalent `RNFAwtl` `C` that never enters an infinite computation and accepts only after
reading and deleting its entire input, preserving determinism. -/
theorem exists_normalForm [Finite Q] (A : RNFAwtl α Q) :
    ∃ (Q' : Type v) (_ : Fintype Q') (C : RNFAwtl α Q'),
      C.language = A.language ∧ C.IsTerminating ∧ C.AcceptsOnlyOnEmpty ∧
      (A.IsDeterministic → C.IsDeterministic) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨Option (Q × Finset Q), inferInstance, A.toNormalForm, ?_, ?_, ?_, ?_⟩
  · rw [toNormalForm, toCompleteDelete_language, toNoInf_language]
  · exact toCompleteDelete_isTerminating A.toNoInf_isTerminating
  · exact toCompleteDelete_acceptsOnlyOnEmpty _
  · intro hdet
    exact toCompleteDelete_isDeterministic (toNoInf_isDeterministic hdet)

end RNFAwtl

/-! ### Theorem 14 (`ThmRNFAwtl`): `L(RNFAwtl) = L(NFAwtl)` -/

namespace RNFAwtl

variable {α : Type u} {Q : Type v}

/-- Single sentinel-transition step on state-alphabet pairs `(q, Γ) ∈ Q × Set α`, restricting
the active letter set `Γ` to `Γ ∩ τ(q)` whenever `q' ∈ δ(q, ◁)`. -/
inductive SentinelStep (A : RNFAwtl α Q) : (Q × Set α) → (Q × Set α) → Prop where
  /-- Apply `q' ∈ δ(q, ◁)` and intersect the allowed alphabet `Γ` with `τ(q)`. -/
  | step {q q' : Q} {S : Set Q} {Γ : Set α}
      (hend : A.endStep q = .states S) (hq' : q' ∈ S) :
      SentinelStep A (q, Γ) (q', Γ ∩ A.tau q)

/-- Reflexive-transitive closure of `SentinelStep`, tracking arbitrary finite chains of `◁`-steps
in an `RNFAwtl`. -/
abbrev SentinelReach (A : RNFAwtl α Q) : (Q × Set α) → (Q × Set α) → Prop :=
  Relation.ReflTransGen A.SentinelStep

private theorem sentinelReach_subset {A : RNFAwtl α Q} {p₁ p₂ : Q × Set α}
    (h : A.SentinelReach p₁ p₂) : p₂.2 ⊆ p₁.2 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hs ih =>
    cases hs
    exact Set.inter_subset_left.trans ih

private theorem sentinelReach_to_steps {A : RNFAwtl α Q} {p₁ p₂ : Q × Set α}
    (h : A.SentinelReach p₁ p₂) {w : List α} (hw : ∀ x ∈ w, x ∈ p₂.2) :
    A.Steps (.running p₁.1 w) (.running p₂.1 w) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    cases hbc with
    | @step r r' S Δ hend hr' =>
      have hwΔ : ∀ x ∈ w, x ∈ Δ := fun x hx => (hw x hx).1
      have hwτ : ∀ x ∈ w, x ∈ A.tau r := fun x hx => (hw x hx).2
      exact (ih hwΔ).tail (.repeatEnd hwτ hend hr')

/-- Convert any `RNFAwtl` `A` into an equivalent `NFAwtl` over `Q × Set α` (Theorem
`ThmRNFAwtl`, `main.tex:839-888`, taking the reflexive-transitive closure of `◁`-steps so
arbitrary finite chains of sentinel transitions are contracted faithfully). -/
def toNFAwtl (A : RNFAwtl α Q) : NFAwtl α (Q × Set α) where
  tau p := A.tau p.1 ∩ p.2
  start := {p | ∃ q ∈ A.start, A.SentinelReach (q, Set.univ) p}
  accept := {p | A.endStep p.1 = .accept}
  step p a :=
    {p'' | a ∈ p.2 ∧ ∃ q' ∈ A.step p.1 a, A.SentinelReach (q', p.2) p''}
  step_eq_empty_of_mem_tau p a ha := by
    ext p''
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ q' hq'
    have hemp := A.step_eq_empty_of_mem_tau p.1 a ha.1
    rw [hemp] at hq'
    exact hq'.elim

private theorem toNFAwtl_sound (A : RNFAwtl α Q) {q : Q} {Γ : Set α} {w : List α}
    (h : A.toNFAwtl.Steps (.running (q, Γ) w) .accept) :
    (∀ x ∈ w, x ∈ Γ) ∧ A.Steps (.running q w) .accept := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing q Γ w with
  | ind n ih =>
    cases h using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      cases hstep with
      | @read _ p'' _ u v a hw hu ha hp'' =>
        obtain ⟨haΓ, q', hq', hreach⟩ := hp''
        have hlen : (u ++ v).length < n := by
          rw [← hn, hw]; simp
        obtain ⟨huvΓ'', hsteps''⟩ := ih _ hlen hrest rfl
        have hreach_sub : p''.2 ⊆ Γ := sentinelReach_subset hreach
        have hwΓ : ∀ x ∈ w, x ∈ Γ := by
          intro x hx
          rw [hw] at hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with hxu | rfl | hxv
          · exact (hu x hxu).2
          · exact haΓ
          · exact hreach_sub (huvΓ'' x (List.mem_append_right u hxv))
        have haτ : a ∉ A.tau q := fun h => ha ⟨h, haΓ⟩
        have hstepA : A.Step (.running q w) (.running q' (u ++ v)) :=
          .read hw (fun x hx => (hu x hx).1) haτ hq'
        have hsent : A.Steps (.running q' (u ++ v)) (.running p''.1 (u ++ v)) :=
          sentinelReach_to_steps hreach huvΓ''
        exact ⟨hwΓ, (Relation.ReflTransGen.head hstepA hsent).trans hsteps''⟩
      | rejectLetter _ _ _ _ =>
        exact absurd hrest A.toNFAwtl.not_steps_reject_accept
      | accept hw hf =>
        exact ⟨fun x hx => (hw x hx).2,
          Relation.ReflTransGen.single (.accept (fun x hx => (hw x hx).1) hf)⟩
      | rejectEnd _ _ =>
        exact absurd hrest A.toNFAwtl.not_steps_reject_accept

private theorem toNFAwtl_complete (A : RNFAwtl α Q) :
    ∀ n q w (Γ : Set α),
      StepsN A n (.running q w) .accept →
      (∀ x ∈ w, x ∈ Γ) →
      ∃ p, A.SentinelReach (q, Γ) p ∧ A.toNFAwtl.Steps (.running p w) .accept := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q w Γ hrun hwΓ
    cases hrun with
    | head hstep hrest =>
      rename_i m c₂
      cases hstep with
      | @read _ q' _ u v a hw hu ha hq' =>
        have huvΓ : ∀ x ∈ u ++ v, x ∈ Γ := by
          intro x hx
          apply hwΓ
          rw [hw]
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        obtain ⟨p'', hreach'', hsteps''⟩ := ih m (by omega) q' (u ++ v) Γ hrest huvΓ
        have haΓ : a ∈ Γ := hwΓ a (by rw [hw]; simp)
        have hstepB : A.toNFAwtl.Step (.running (q, Γ) w) (.running p'' (u ++ v)) :=
          .read hw (fun x hx => ⟨hu x hx, hwΓ x (by rw [hw]; simp [hx])⟩)
            (fun h => ha h.1) ⟨haΓ, q', hq', hreach''⟩
        exact ⟨(q, Γ), .refl, Relation.ReflTransGen.head hstepB hsteps''⟩
      | rejectLetter _ _ _ _ =>
        exact absurd ((A.steps_iff_exists_stepsN _ _).mpr ⟨m, hrest⟩) A.not_steps_reject_accept
      | accept hw hend =>
        refine ⟨(q, Γ), .refl, Relation.ReflTransGen.single (.accept ?_ hend)⟩
        exact fun x hx => ⟨hw x hx, hwΓ x hx⟩
      | rejectEnd _ _ =>
        exact absurd ((A.steps_iff_exists_stepsN _ _).mpr ⟨m, hrest⟩) A.not_steps_reject_accept
      | @repeatEnd _ q' _ _ hw hend hq' =>
        have hw' : ∀ x ∈ w, x ∈ Γ ∩ A.tau q := fun x hx => ⟨hwΓ x hx, hw x hx⟩
        obtain ⟨p, hreach, hsteps⟩ := ih m (by omega) q' w (Γ ∩ A.tau q) hrest hw'
        exact ⟨p, Relation.ReflTransGen.head (.step hend hq') hreach, hsteps⟩

/-- Theorem `ThmRNFAwtl` (`main.tex:825-888`, construction level): `L(A.toNFAwtl) = L(A)`. -/
theorem toNFAwtl_language (A : RNFAwtl α Q) : A.toNFAwtl.language = A.language := by
  ext w
  simp only [NFAwtl.mem_language_iff, RNFAwtl.mem_language_iff]
  constructor
  · rintro ⟨⟨q₁, Γ₁⟩, ⟨q₀, hq₀, hreach⟩, hsteps⟩
    obtain ⟨hwΓ₁, hsteps₁⟩ := A.toNFAwtl_sound hsteps
    exact ⟨q₀, hq₀, (sentinelReach_to_steps hreach hwΓ₁).trans hsteps₁⟩
  · rintro ⟨q₀, hq₀, hsteps⟩
    obtain ⟨n, hn⟩ := (A.steps_iff_exists_stepsN _ _).mp hsteps
    obtain ⟨p, hreach, hstepsB⟩ :=
      A.toNFAwtl_complete n q₀ w Set.univ hn (fun _ _ => Set.mem_univ _)
    exact ⟨p, ⟨q₀, hq₀, hreach⟩, hstepsB⟩

end RNFAwtl

/-- Theorem `ThmRNFAwtl` (`main.tex:825-827`): `L(RNFAwtl) = L(NFAwtl)` for every finite
alphabet `α`. -/
theorem isRNFAwtlLang_iff_isNFAwtlLang {α : Type u} [Finite α] (L : Language α) :
    IsRNFAwtlLang L ↔ IsNFAwtlLang L := by
  refine ⟨fun h => ?_, isNFAwtlLang_subset_isRNFAwtlLang⟩
  rw [isRNFAwtlLang_iff] at h
  obtain ⟨Q, _, A, rfl⟩ := h
  rw [← A.toNFAwtl_language]
  exact isNFAwtlLang_of_finite A.toNFAwtl

/-! ### Simulating `NROWJFA` (`ROWJFA`) by `nr-NFAwtl` (`nr-DFAwtl`) (Theorem `ThmnrNFA` (c)–(d)) -/

/-- State type for simulating an `NROWJFA` on `Q` by an `nr-NFAwtl`. -/
inductive ROWJFASimState (Q : Type v) : Type v where
  /-- Normal state `q`: `NRConfig.running u (.orig q) v` represents `(q, v ++ u)`. -/
  | orig (q : Q)
  /-- Wrap-around state after hitting `◁` with all of `v` skipped; scans `u ++ v` from left. -/
  | wrap (q : Q)
  /-- Empty-tape check state (`τ = ∅`, `δ(·, a) = ∅`, `δ(·, ◁) = Accept`). -/
  | emptyCheck (q : Q)
deriving DecidableEq

instance {Q : Type v} [Finite Q] : Finite (ROWJFASimState Q) := by
  have e : ROWJFASimState Q ≃ Q ⊕ Q ⊕ Q :=
    { toFun
        | .orig q => .inl q
        | .wrap q => .inr (.inl q)
        | .emptyCheck q => .inr (.inr q)
      invFun
        | .inl q => .orig q
        | .inr (.inl q) => .wrap q
        | .inr (.inr q) => .emptyCheck q
      left_inv s := by cases s <;> rfl
      right_inv s := by rcases s with _ | _ | _ <;> rfl }
  exact Finite.of_equiv _ e.symm

namespace NROWJFA

variable {α : Type u} {Q : Type v}

/-- Simulate an `NROWJFA` `J` by an `nr-NFAwtl` over `ROWJFASimState Q`, preserving determinism
(used for Theorem `ThmnrNFA` (c)–(d)). -/
noncomputable def toNRNFAwtl (J : NROWJFA α Q) : NRNFAwtl α (ROWJFASimState Q) where
  tau
    | .orig q => (J.readable q)ᶜ
    | .wrap q => (J.readable q)ᶜ
    | .emptyCheck _ => ∅
  start := ROWJFASimState.orig '' J.start
  step
    | .orig q, a => ROWJFASimState.orig '' J.step q a
    | .wrap q, a => ROWJFASimState.orig '' J.step q a
    | .emptyCheck _, _ => ∅
  endStep
    | .orig q => .states {.wrap q}
    | .wrap q => by
      classical
      exact if q ∈ J.accept then .states {.emptyCheck q} else .states ∅
    | .emptyCheck _ => .accept
  step_eq_empty_of_mem_tau s a ha := by
    cases s with
    | orig q =>
      have hemp : J.step q a = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp ((J.mem_readable_iff q a).not.mp ha)
      simp [hemp]
    | wrap q =>
      have hemp : J.step q a = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp ((J.mem_readable_iff q a).not.mp ha)
      simp [hemp]
    | emptyCheck _ => exact ha.elim

/-- `NROWJFA.toNRNFAwtl` preserves determinism. -/
theorem toNRNFAwtl_isDeterministic {J : NROWJFA α Q} (hdet : J.IsDeterministic) :
    J.toNRNFAwtl.IsDeterministic := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.start_singleton
    exact ⟨.orig q₀, by simp [toNRNFAwtl, hq₀]⟩
  · intro s a x hx y hy
    cases s with
    | orig q | wrap q =>
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [hdet.step_subsingleton q a hp₁ hp₂]
    | emptyCheck _ => exact hx.elim
  · intro s S hend x hx y hy
    cases s with
    | orig q =>
      simp only [toNRNFAwtl] at hend; cases hend
      exact Set.subsingleton_singleton hx hy
    | wrap q =>
      simp only [toNRNFAwtl] at hend
      split_ifs at hend with hf <;> cases hend
      · exact Set.subsingleton_singleton hx hy
      · exact hx.elim
    | emptyCheck _ => simp [toNRNFAwtl] at hend

private theorem toNRNFAwtl_sound (J : NROWJFA α Q) :
    ∀ c₁ c₂, J.toNRNFAwtl.Steps c₁ c₂ → c₂ = .accept →
      (∀ u q v, c₁ = .running u (.orig q) v →
        ∃ qf ∈ J.accept, J.Steps (q, v ++ u) (qf, [])) ∧
      (∀ q w, c₁ = .running [] (.wrap q) w →
        ∃ qf ∈ J.accept, J.Steps (q, w) (qf, [])) ∧
      (∀ q w, c₁ = .running [] (.emptyCheck q) w →
        q ∈ J.accept → w = []) := by
  classical
  intro c₁ c₂ h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro h2; subst h2
    exact ⟨(fun _ _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | @head a b hstep hrest ih =>
    intro h2
    obtain ⟨ihOrig, ihWrap, ihEmpty⟩ := ih h2
    refine ⟨?_, ?_, ?_⟩
    · intro u q v haeq; subst haeq
      cases hstep with
      | @read _ s' _ _ x y ch hv hx _ hs' =>
        obtain ⟨q', hq', rfl⟩ := hs'
        obtain ⟨qf, hqf, hJ⟩ := ihOrig (u ++ x) q' y rfl
        have hstepJ : J.Step (q, v ++ u) (q', y ++ (u ++ x)) := by
          have heq : v ++ u = x ++ ch :: (y ++ u) := by rw [hv]; simp [List.append_assoc]
          simpa [List.append_assoc] using NROWJFA.Step.jump heq hx hq'
        exact ⟨qf, hqf, Relation.ReflTransGen.head hstepJ hJ⟩
      | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hrest) J.toNRNFAwtl.not_steps_reject_accept
      | accept _ hend => simp [toNRNFAwtl] at hend
      | rejectEnd _ _ => exact absurd (h2 ▸ hrest) J.toNRNFAwtl.not_steps_reject_accept
      | repeatEnd hv hend hs' =>
        simp only [toNRNFAwtl] at hend; cases hend
        have hseq : _ = ROWJFASimState.wrap q := hs'
        subst hseq
        obtain ⟨qf, hqf, hJ⟩ := ihWrap q (u ++ v) rfl
        generalize hw_eq : u ++ v = w₀ at hJ
        cases hJ using Relation.ReflTransGen.head_induction_on with
        | refl =>
          have hvu : v ++ u = [] := by
            simp only [List.append_eq_nil_iff] at hw_eq ⊢
            exact ⟨hw_eq.2, hw_eq.1⟩
          rw [hvu]
          exact ⟨q, hqf, .refl⟩
        | head hJ1 hJrest =>
          cases hJ1 with
          | @jump _ q' _ x₁ y₁ ch huv hx₁ hq' =>
            have huv' : u ++ v = x₁ ++ ch :: y₁ := hw_eq.trans huv
            have hch_read : ch ∈ J.readable q := (J.mem_readable_iff q ch).mpr ⟨q', hq'⟩
            have hlen : x₁.length < u.length := by
              by_contra hge
              have hle : u.length ≤ x₁.length := Nat.le_of_not_lt hge
              have hch_mem_v : ch ∈ v := by
                have hidx : (u ++ v)[x₁.length]? = some ch := by
                  rw [huv']; simp
                rw [List.getElem?_append_right hle] at hidx
                exact List.mem_of_getElem? hidx
              exact hv ch hch_mem_v hch_read
            have hu_eq : u = x₁ ++ ch :: u.drop (x₁.length + 1) := by
              have htake : u.take x₁.length = x₁ := by
                have := congrArg (List.take x₁.length) huv'
                rw [List.take_append_of_le_length (Nat.le_of_lt hlen)] at this
                simpa using this
              have hget : u[x₁.length]? = some ch := by
                have hidx : (u ++ v)[x₁.length]? = some ch := by rw [huv']; simp
                rwa [List.getElem?_append_left hlen] at hidx
              have hdrop := List.drop_eq_getElem_cons (l := u) (i := x₁.length) hlen
              have hget' : u[x₁.length] = ch :=
                Option.some.inj (by rwa [List.getElem?_eq_getElem hlen] at hget)
              rw [hget'] at hdrop
              calc u = u.take x₁.length ++ u.drop x₁.length := (List.take_append_drop _ _).symm
                _ = x₁ ++ ch :: u.drop (x₁.length + 1) := by rw [htake, hdrop]
            have hy₁_eq : y₁ = u.drop (x₁.length + 1) ++ v := by
              rw [hu_eq, List.append_assoc, List.cons_append] at huv'
              exact (List.cons.inj (List.append_cancel_left huv')).2.symm
            have hstepJ : J.Step (q, v ++ u) (q', y₁ ++ x₁) := by
              have heq : v ++ u = (v ++ x₁) ++ ch :: u.drop (x₁.length + 1) := by
                conv_lhs => rw [hu_eq]
                rw [List.append_assoc]
              have hskip : ∀ c ∈ v ++ x₁, c ∉ J.readable q := by
                intro c hc
                rcases List.mem_append.mp hc with hcv | hcx
                · exact hv c hcv
                · exact hx₁ c hcx
              simpa [hy₁_eq, List.append_assoc] using NROWJFA.Step.jump heq hskip hq'
            exact ⟨qf, hqf, Relation.ReflTransGen.head hstepJ hJrest⟩
    · intro q w haeq; subst haeq
      cases hstep with
      | @read _ s' _ _ x y ch hw hx _ hs' =>
        obtain ⟨q', hq', rfl⟩ := hs'
        obtain ⟨qf, hqf, hJ⟩ := ihOrig ([] ++ x) q' y rfl
        have hstepJ : J.Step (q, w) (q', y ++ ([] ++ x)) := by
          simpa using NROWJFA.Step.jump hw hx hq'
        exact ⟨qf, hqf, Relation.ReflTransGen.head hstepJ hJ⟩
      | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hrest) J.toNRNFAwtl.not_steps_reject_accept
      | accept _ hend =>
        simp only [toNRNFAwtl] at hend
        split_ifs at hend
      | rejectEnd _ _ => exact absurd (h2 ▸ hrest) J.toNRNFAwtl.not_steps_reject_accept
      | repeatEnd hw hend hs' =>
        simp only [toNRNFAwtl] at hend
        split_ifs at hend with hqf
        · cases hend
          have hseq : _ = ROWJFASimState.emptyCheck q := hs'
          subst hseq
          have hw0 : w = [] := by simpa using ihEmpty q ([] ++ w) rfl hqf
          subst hw0
          exact ⟨q, hqf, .refl⟩
        · cases hend; exact hs'.elim
    · intro q w haeq hqf; subst haeq
      cases hstep with
      | read _ _ _ hs' => simp [toNRNFAwtl] at hs'
      | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hrest) J.toNRNFAwtl.not_steps_reject_accept
      | accept hw _ =>
        cases w with
        | nil => rfl
        | cons a _ => exact (hw a List.mem_cons_self).elim
      | rejectEnd _ _ => exact absurd (h2 ▸ hrest) J.toNRNFAwtl.not_steps_reject_accept
      | repeatEnd _ hend _ => simp [toNRNFAwtl] at hend

private theorem toNRNFAwtl_complete (J : NROWJFA α Q) :
    ∀ c₁ c₂, J.Steps c₁ c₂ →
      ∀ q u v qf, c₁ = (q, v ++ u) → c₂ = (qf, []) → qf ∈ J.accept →
      J.toNRNFAwtl.Steps (.running u (.orig q) v) .accept := by
  classical
  intro c₁ c₂ h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q u v qf h1 h2 hqf
    rw [h1] at h2
    have hqq : q = qf := (Prod.mk.inj h2).1
    have hvu : v ++ u = [] := (Prod.mk.inj h2).2
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hvu
    subst hqq
    have hs1 : J.toNRNFAwtl.Step (.running [] (.orig q) []) (.running [] (.wrap q) []) :=
      .repeatEnd (fun _ h => nomatch h) rfl rfl
    have hs2 : J.toNRNFAwtl.Step (.running [] (.wrap q) []) (.running [] (.emptyCheck q) []) :=
      .repeatEnd (S := {ROWJFASimState.emptyCheck q}) (fun _ h => nomatch h)
        (by simp [toNRNFAwtl, hqf]) rfl
    have hs3 : J.toNRNFAwtl.Step (.running [] (.emptyCheck q) []) .accept :=
      .accept (fun _ h => nomatch h) rfl
    exact Relation.ReflTransGen.head hs1
      (Relation.ReflTransGen.head hs2 (Relation.ReflTransGen.single hs3))
  | @head a b hstep hrest ih =>
    intro q u v qf h1 h2 hqf
    subst h1
    cases hstep with
    | @jump _ q' _ x y ch hvu hx hq' =>
      by_cases hlt : x.length < v.length
      · have hv_eq : v = x ++ ch :: v.drop (x.length + 1) := by
          have htake : v.take x.length = x := by
            have := congrArg (List.take x.length) hvu
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
            simpa using this
          have hget : v[x.length]? = some ch := by
            have hidx : (v ++ u)[x.length]? = some ch := by rw [hvu]; simp
            rwa [List.getElem?_append_left hlt] at hidx
          have hdrop := List.drop_eq_getElem_cons (l := v) (i := x.length) hlt
          have hget' : v[x.length] = ch :=
            Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hget)
          rw [hget'] at hdrop
          calc v = v.take x.length ++ v.drop x.length := (List.take_append_drop _ _).symm
            _ = x ++ ch :: v.drop (x.length + 1) := by rw [htake, hdrop]
        have hy_eq : y = v.drop (x.length + 1) ++ u := by
          rw [hv_eq, List.append_assoc, List.cons_append] at hvu
          exact (List.cons.inj (List.append_cancel_left hvu)).2.symm
        have hs1 : J.toNRNFAwtl.Step (.running u (.orig q) v)
            (.running (u ++ x) (.orig q') (v.drop (x.length + 1))) :=
          .read hv_eq hx (fun h => h ((J.mem_readable_iff q ch).mpr ⟨q', hq'⟩)) ⟨q', hq', rfl⟩
        have htail := ih q' (u ++ x) (v.drop (x.length + 1)) qf
          (by rw [hy_eq, List.append_assoc]) h2 hqf
        exact Relation.ReflTransGen.head hs1 htail
      · have hle : v.length ≤ x.length := Nat.le_of_not_lt hlt
        have hv_skip : ∀ c ∈ v, c ∈ J.toNRNFAwtl.tau (.orig q) := by
          intro c hc
          have hcx : c ∈ x := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            have hidx : (v ++ u)[i]? = some v[i] := by
              rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
            rw [hvu, List.getElem?_append_left (lt_of_lt_of_le hi hle)] at hidx
            exact List.mem_of_getElem? hidx
          exact hx c hcx
        have hs1 : J.toNRNFAwtl.Step (.running u (.orig q) v) (.running [] (.wrap q) (u ++ v)) :=
          .repeatEnd hv_skip rfl rfl
        have hx_eq : x = v ++ x.drop v.length := by
          have htake : x.take v.length = v := by
            have := congrArg (List.take v.length) hvu
            rw [List.take_append_of_le_length hle] at this
            simpa using this.symm
          calc x = x.take v.length ++ x.drop v.length := (List.take_append_drop _ _).symm
            _ = v ++ x.drop v.length := by rw [htake]
        have hu_eq : u = x.drop v.length ++ ch :: y := by
          rw [hx_eq, List.append_assoc] at hvu
          exact List.append_cancel_left hvu
        have hs2 : J.toNRNFAwtl.Step (.running [] (.wrap q) (u ++ v))
            (.running ([] ++ x.drop v.length) (.orig q') (y ++ v)) :=
          .read (by rw [hu_eq, List.append_assoc, List.cons_append])
            (fun c hc => hx c (by rw [hx_eq]; exact List.mem_append_right _ hc))
            (fun h => h ((J.mem_readable_iff q ch).mpr ⟨q', hq'⟩)) ⟨q', hq', rfl⟩
        have htail := ih q' ([] ++ x.drop v.length) (y ++ v) qf
          (by rw [List.nil_append, List.append_assoc, ← hx_eq]) h2 hqf
        exact Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2 htail)

/-- `J.toNRNFAwtl` accepts the exact same language as `J`. -/
theorem toNRNFAwtl_language (J : NROWJFA α Q) : J.toNRNFAwtl.language = J.language := by
  ext w
  simp only [NRNFAwtl.mem_language_iff, NROWJFA.mem_language_iff]
  constructor
  · rintro ⟨s₀, ⟨q₀, hq₀, rfl⟩, hsteps⟩
    obtain ⟨qf, hqf, hJ⟩ := (J.toNRNFAwtl_sound _ _ hsteps rfl).1 [] q₀ w rfl
    exact ⟨q₀, hq₀, qf, hqf, by simpa using hJ⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hJ⟩
    exact ⟨.orig q₀, ⟨q₀, hq₀, rfl⟩, J.toNRNFAwtl_complete _ _ hJ q₀ [] w qf (by simp) rfl hqf⟩

end NROWJFA

/-- Inclusion half of Theorem `ThmnrNFA` (d): `L(NROWJFA) ⊆ L(nr-NFAwtl)`. -/
theorem isNROWJFALang_subset_isNRNFAwtlLang {α : Type u} {L : Language α}
    (h : IsNROWJFALang L) : IsNRNFAwtlLang L := by
  rw [isNROWJFALang_iff] at h
  obtain ⟨Q, _, J, rfl⟩ := h
  rw [← J.toNRNFAwtl_language]
  exact isNRNFAwtlLang_of_finite J.toNRNFAwtl

/-- Inclusion half of Theorem `ThmnrNFA` (c): `L(ROWJFA) ⊆ L(nr-DFAwtl)`. -/
theorem isROWJFALang_subset_isNRDFAwtlLang {α : Type u} {L : Language α}
    (h : IsROWJFALang L) : IsNRDFAwtlLang L := by
  rw [isROWJFALang_iff] at h
  obtain ⟨Q, _, J, hdet, rfl⟩ := h
  rw [← J.toNRNFAwtl_language]
  exact isNRDFAwtlLang_of_finite J.toNRNFAwtl (J.toNRNFAwtl_isDeterministic hdet)

end Papers.arxiv_2409_06975

end
